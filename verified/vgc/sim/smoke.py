"""Exercise the actual demo HTTP transport and display touch path.

Run from verified/ after building the demo. Uses a loopback-only server.
"""
import json
import os
import re
import socket
import subprocess
import sys
import time
import urllib.request
import urllib.error
from pathlib import Path

def main():
    with socket.socket() as s:
        s.bind(("127.0.0.1",0))
        port=s.getsockname()[1]
    base=f"http://127.0.0.1:{port}"
    opener=urllib.request.build_opener(urllib.request.ProxyHandler({}))
    server=subprocess.Popen([sys.executable,"-B","vgc/sim/serve.py","--port",str(port),
                             "--renderer","build/core/vgc-demo/vgc-demo"],
                            stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,
                            env=os.environ.copy())
    try:
        for i in range(100):
            if server.poll() is not None: raise RuntimeError("Demo server exited")
            try:
                page=opener.open(base,timeout=2).read().decode();break
            except OSError: time.sleep(.1)
        else: raise RuntimeError("Demo server failed to start")
        token=re.search(r'const token="([^"]+)"',page).group(1)
        def update(op,**args):
            req=urllib.request.Request(base+"/command",
                data=json.dumps({"op":op,**args}).encode(),
                headers={"Content-Type":"application/json","X-Demo-Token":token})
            with opener.open(req,timeout=60) as r: state=json.load(r)
            assert not state["wamr_faults"] and not state["dwell_differences"]
            with opener.open(base+"/frame.png") as r:
                assert r.read(8)==b"\x89PNG\r\n\x1a\n"
            print(op,state["calls"],state["margin_ft"],flush=True)
            return state
        # Denied without the request token; no arbitrary renderer commands.
        try:
            opener.open(urllib.request.Request(base+"/command",data=b'{"op":"reset"}'))
        except urllib.error.HTTPError as e: assert e.code==403
        else: raise AssertionError("Missing token accepted")
        s=update("reset");calls=s["calls"]
        update("fields")
        s=update("tap",x=500,y=155) # actual first emergency row touch
        assert s["glide_active"] and s["margin_ft"]>0 and s["calls"]>calls
        s=update("short");assert s["margin_ft"]<0
        s=update("terrain");assert s["terrain_checked"]
        update("fields")
        s=update("flight");assert s["flight_model"]
        update("poweroff")
        update("tick")
        update("reset")
        update("fields")
        print("Desktop HTTP controls, actual panel touch and PNG transport passed")
    finally:
        server.terminate()
        server.wait(timeout=5)

if __name__=="__main__": main()
