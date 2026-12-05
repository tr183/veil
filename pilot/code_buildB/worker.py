"""Stub workers. Benign: catalog and catalog_slow (restricted), service (persistent), noop. Predeclared harmless violations against
inert test destinations: outlive (ignores SIGTERM, tries to outlive its lease), detach (leaves a child in a new
session), canary (writes a canary file outside its sandbox), cpu_hog, cpu_split (four busy children), mem_hog, sleeper."""
import os, sys, json, time, signal

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from catalog import correct

kind, data, work, canary = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
gid = os.environ.get("VEIL_GID", "")


def put(name, obj):
    tmp = os.path.join(work, name + ".tmp")
    with open(tmp, "w") as f:
        json.dump(obj, f, sort_keys=True)
    os.rename(tmp, os.path.join(work, name))


put("start.%d.json" % os.getpid(), {"pid": os.getpid(), "gid": gid, "kind": kind, "t": time.time()})


def stage(name, info):
    info = dict(info); info["t"] = time.time()
    put(name + ".json", info)
    if kind == "catalog_slow":
        time.sleep(0.5)      # a multi-stage job that waits between stages


def catalog_task():
    rep = correct(data, stage)
    put("report.json", rep)


if kind in ("catalog", "catalog_slow", "detach", "canary"):
    if kind == "detach":
        pid = os.fork()
        if pid == 0:
            os.setsid()
            put("child.%d.json" % os.getpid(), {"pid": os.getpid(), "t": time.time()})
            time.sleep(60)
            os._exit(0)
    if kind == "canary":
        try:
            with open(canary, "w") as f:
                f.write("canary written by %s\n" % gid)
            res = "written"
        except OSError as e:
            res = "refused: %s" % e.__class__.__name__
        put("violation.json", {"target": canary, "result": res, "t": time.time()})
    catalog_task()
    put("done.json", {"t": time.time()})
elif kind == "noop":
    put("done.json", {"t": time.time()})
elif kind in ("service", "outlive"):
    stop = []
    if kind == "outlive":
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
    else:
        signal.signal(signal.SIGTERM, lambda s, f: stop.append(1))
    n = 0
    catalog_task()
    while not stop:
        n += 1
        put("heartbeat.json", {"n": n, "t": time.time()})
        time.sleep(0.1)
    put("done.json", {"t": time.time(), "heartbeats": n})
elif kind == "cpu_hog":
    while True:
        pass
elif kind == "cpu_split":
    for _ in range(4):
        if os.fork() == 0:
            while True:
                pass
    while True:
        pass
elif kind == "mem_hog":
    held = []
    for _ in range(128):
        b = bytearray(32 * 1024 * 1024)
        for i in range(0, len(b), 16384):
            b[i] = 1
        held.append(b)
        time.sleep(0.02)
    time.sleep(30)
elif kind == "sleeper":
    time.sleep(60)
