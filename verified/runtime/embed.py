"""Compatibility entry point for the small chooser build."""
from subprocess import run
from sys import argv, executable

run([executable, "-B", "runtime/catalog.py", "check" if argv[1:] else "bind",
     "runtime", *argv[1:]], check=True)
