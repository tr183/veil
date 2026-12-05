"""Exec shim for a worker: new session (its own process group), hard CPU limit, then exec. No process of its own."""
import os, sys, resource

cpu = int(sys.argv[1])
assert sys.argv[2] == "--"
argv = sys.argv[3:]
os.setsid()
resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu + 1))
os.execv(argv[0], argv)
