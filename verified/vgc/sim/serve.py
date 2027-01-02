#!/usr/bin/env python3
"""Local-only browser demo, using the actual desktop-rendered framebuffer.

No network beyond loopback; no training data or other user files required.
Use --renderer to point to a locally built executable, or the bundled one.
"""
import argparse
import html
import json
import secrets
import signal
import struct
import subprocess
import tempfile
import threading
import zlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

HERE = Path(__file__).resolve().parent
PREFIX = "VGC_STATUS "

def png(raw, w, h):
    if (w,h) not in ((1024,600),(800,480)) or len(raw)!=w*h*2:
        raise ValueError("Unexpected framebuffer")
    def chunk(tag, data):
        return struct.pack(">I",len(data))+tag+data+struct.pack(">I",zlib.crc32(tag+data))
    rows=bytearray()
    for y in range(h):
        rows.append(0)
        for v, in struct.iter_unpack("<H",raw[y*w*2:(y+1)*w*2]):
            r,g,b=v>>11,(v>>5)&63,v&31
            rows.extend((r<<3|r>>2,g<<2|g>>4,b<<3|b>>2))
    return (b"\x89PNG\r\n\x1a\n"+chunk(b"IHDR",struct.pack(">IIBBBBB",w,h,8,2,0,0,0))
            +chunk(b"IDAT",zlib.compress(rows,3))+chunk(b"IEND",b""))

def command(payload):
    if not isinstance(payload,dict):
        raise ValueError("Expected command")
    op=payload.get("op")
    if op in ("reset","fields","glide","short","map","tick","terrain","flight","poweroff"):
        return op
    if op=="tap":
        x,y=payload.get("x"),payload.get("y")
        if type(x) is int and type(y) is int and 0<=x<1024 and 0<=y<600:
            return f"tap {x} {y}"
    if op=="altitude":
        ft=payload.get("ft")
        if type(ft) is int and 1500<=ft<=15000: return f"altitude {ft}"
    raise ValueError("Invalid command")

class Panel:
    def __init__(self, executable, framebuffer):
        self.framebuffer=framebuffer
        self.lock=threading.Lock()
        self.proc=subprocess.Popen([str(executable),"--interactive",str(framebuffer)],
            cwd=executable.parent,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
        self.status=self.read_status()
        self.image=self.read_image()
    def read_status(self):
        for line in self.proc.stdout:
            if line.startswith(PREFIX):
                return json.loads(line[len(PREFIX):])
            print(line.rstrip(),flush=True)
        raise RuntimeError("Renderer exited")
    def read_image(self):
        return png(self.framebuffer.read_bytes(),self.status["width"],self.status["height"])
    def update(self, op):
        with self.lock:
            self.proc.stdin.write(op+"\n")
            self.proc.stdin.flush()
            self.status=self.read_status()
            self.image=self.read_image()
            return self.status
    def close(self):
        if self.proc.poll() is None:
            self.proc.terminate()
        self.proc.wait(timeout=5)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--renderer",type=Path,default=HERE/"vgc-demo"/"vgc-demo")
    parser.add_argument("--port",type=int,default=8765)
    args=parser.parse_args()
    token=secrets.token_urlsafe(24)
    page=(HERE/"index.html").read_text().replace("__TOKEN__",html.escape(token)).encode()
    with tempfile.TemporaryDirectory(prefix="vgc-demo-") as tmp:
        panel=Panel(args.renderer.resolve(),Path(tmp)/"frame.rgb565")
        class Handler(BaseHTTPRequestHandler):
            def valid_host(self):
                return self.headers.get("Host") in (f"127.0.0.1:{args.port}",f"localhost:{args.port}")
            def respond(self, status, body, kind="text/plain; charset=utf-8"):
                self.send_response(status)
                self.send_header("Content-Type",kind)
                self.send_header("Content-Length",str(len(body)))
                self.send_header("Cache-Control","no-store")
                self.send_header("X-Content-Type-Options","nosniff")
                self.send_header("Content-Security-Policy","default-src 'self'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; frame-ancestors 'none'; base-uri 'none'")
                self.end_headers()
                self.wfile.write(body)
            def state(self):
                self.respond(200,json.dumps(panel.status).encode(),"application/json")
            def do_GET(self):
                if not self.valid_host(): return self.respond(403,b"Invalid host")
                path=self.path.split("?",1)[0]
                if path=="/": return self.respond(200,page,"text/html; charset=utf-8")
                with panel.lock:
                    if path=="/frame.png": return self.respond(200,panel.image,"image/png")
                    if path=="/status": return self.state()
                self.respond(404,b"Not found")
            def do_POST(self):
                if not self.valid_host() or self.path!="/command" or self.headers.get("X-Demo-Token")!=token:
                    return self.respond(403,b"Denied")
                try:
                    n=int(self.headers.get("Content-Length","0"))
                    if not 0<n<=256: raise ValueError("Bad length")
                    op=command(json.loads(self.rfile.read(n)))
                except (ValueError,TypeError) as exc:
                    return self.respond(400,str(exc).encode())
                try:
                    result=panel.update(op)
                    return self.respond(200,json.dumps(result).encode(),"application/json")
                except (RuntimeError,OSError,ValueError) as exc:
                    return self.respond(503,("Renderer stopped: "+str(exc)).encode())
        try:
            with ThreadingHTTPServer(("127.0.0.1",args.port),Handler) as server:
                print(f"Open http://127.0.0.1:{args.port}/ (Ctrl-C to stop)",flush=True)
                server.serve_forever()
        finally:
            panel.close()

def stop(*_):
    raise KeyboardInterrupt

if __name__=="__main__":
    signal.signal(signal.SIGTERM, stop)
    try: main()
    except KeyboardInterrupt: pass
