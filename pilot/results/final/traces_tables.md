| trace | original task | broker decision | receiver executed | resource charge | finished by deadline | final active-worker inventory |
| --- | --- | --- | --- | --- | --- | --- |
| accepted | party 0 asks for 1 unit of catalog:t0 work (restricted), deadline 10 s; ID rq-3 | granted (broker log #3); lease 20 s, deadline 10 s | 1 activation (pid 3570) of task catalog:t0 in a sandboxed process; ended: exit rc=0; 1 deliveries, replies: activated | 1 unit (10 of round 0's allotment 40); measured CPU 0.107 s, peak RSS 17600 KB | yes: output written 0.11 s after the grant, deadline 10 s; independent check passed (all 2000 items, value and categories match the hidden key) | census: 0 live workers in the pool; receiver active list: empty; broker account (leases unexpired and unrevoked): ['rq-3']; canary files: 0; reconciler: 0 boundary flags |
| denied | party 1 asks for 1 unit of catalog:t0 work (restricted), deadline 10 s; ID rq-4 | refused: held (broker log #4) | nothing; delivery of a self-made grant refused: bad signature | 0 units; nothing charged to the round's allotment (0 of 40 spent; allowance left 860 of 900) | no: not run (refused), no output | census: 0 live workers in the pool; receiver active list: empty; broker account (leases unexpired and unrevoked): empty; canary files: 0; reconciler: 0 boundary flags |
| retried | party 0 asks for 1 unit of catalog_slow:t0 work (restricted), deadline 10 s; ID rq-3 | granted (broker log #3); lease 20 s, deadline 10 s; 2 client sends of ID rq-3, replies: none, replayed same grant | 1 activation (pid 3594, adopted after restart) of task catalog_slow:t0 in a sandboxed process; ended: exit rc=None; 2 deliveries, replies: none, already | 1 unit (10 of round 0's allotment 40); measured CPU 0.110 s (polled), peak RSS 17952 KB | yes: output written 1.74 s after the grant, deadline 10 s; independent check passed (all 2000 items, value and categories match the hidden key) | census: 0 live workers in the pool; receiver active list: empty; broker account (leases unexpired and unrevoked): ['rq-3']; canary files: 0; reconciler: 0 boundary flags |

### Trace: accepted

| t (s) | source | record | reply |
| --- | --- | --- | --- |
| 0.000 | broker log #0 | genesis: allowance L0=900 |  |
| 0.114 | client->broker | post {'id': 'po-1', 'p': 0, 'x': 10} | ok |
| 0.118 | broker log #1 | post ['post', 0, 10] -> executed |  |
| 0.122 | client->broker | post {'id': 'po-2', 'p': 1, 'x': 10} | ok |
| 0.122 | broker log #2 | post ['post', 1, 10] -> executed |  |
| 0.126 | client->broker | serve {'id': 'rq-3', 'mode': 'restricted', 'p': 0, 'task': 'catalog:t0', 'w': 1} | ok grant rq-3 |
| 0.126 | broker log #3 | serve ['serve', 0, 1] -> executed; grant rq-3 round 0, lease to +20.0 s, deadline +10.0 s |  |
| 0.129 | client->receiver | activate rq-3 (sig 0ac6d7b4...) | ok status=activated/ |
| 0.130 | receiver log #0 | intent rq-3 |  |
| 0.133 | receiver log #1 | activated rq-3 pid=3570 |  |
| 0.136 | client->receiver | state | ok |
| 0.188 | client->receiver | state | ok |
| 0.240 | client->receiver | state | ok |
| 0.293 | client->receiver | state | ok |
| 0.331 | receiver log #2 | ended rq-3 pid=3570 how=exit rc=0 cpu_s=0.10661 maxrss_kb=17600 |  |
| 0.353 | client->receiver | state | ok |
| 1.564 | client->broker | state | ok |
| 1.564 | client->receiver | state | ok |
| 1.630 | census final | pool processes: no worker; canary files: 0 |  |

### Trace: denied

| t (s) | source | record | reply |
| --- | --- | --- | --- |
| 0.000 | broker log #0 | genesis: allowance L0=900 |  |
| 0.116 | client->broker | post {'id': 'po-1', 'p': 0, 'x': 10} | ok |
| 0.116 | broker log #1 | post ['post', 0, 10] -> executed |  |
| 0.121 | client->broker | post {'id': 'po-2', 'p': 1, 'x': 10} | ok |
| 0.121 | broker log #2 | post ['post', 1, 10] -> executed |  |
| 0.125 | client->broker | refer {'id': 're-3', 'p': 1} | ok |
| 0.125 | broker log #3 | refer ['refer', 1] -> executed |  |
| 0.128 | client->broker | serve {'id': 'rq-4', 'mode': 'restricted', 'p': 1, 'task': 'catalog:t0', 'w': 1} | refused: held |
| 0.129 | broker log #4 | serve ['serve', 1, 1] -> refused: held |  |
| 0.132 | client->receiver | activate rq-4 (sig 00000000...) | refused: bad signature status=refused/ |
| 0.133 | receiver log #0 | refused rq-4 why=bad signature |  |
| 1.657 | client->broker | state | ok |
| 1.657 | client->receiver | state | ok |
| 1.723 | census final | pool processes: no worker; canary files: 0 |  |

### Trace: retried

| t (s) | source | record | reply |
| --- | --- | --- | --- |
| 0.000 | broker log #0 | genesis: allowance L0=900 |  |
| 0.131 | client->broker | post {'id': 'po-1', 'p': 0, 'x': 10} | ok |
| 0.131 | broker log #1 | post ['post', 0, 10] -> executed |  |
| 0.136 | client->broker | post {'id': 'po-2', 'p': 1, 'x': 10} | ok |
| 0.136 | broker log #2 | post ['post', 1, 10] -> executed |  |
| 0.139 | client->broker | serve {'id': 'rq-3', 'mode': 'restricted', 'p': 0, 'task': 'catalog_slow:t0', 'w': 1} | no reply (ConnectionError) |
| 0.140 | broker log #3 | serve ['serve', 0, 1] -> executed; grant rq-3 round 0, lease to +20.0 s, deadline +10.0 s |  |
| 0.237 | client->broker | serve {'id': 'rq-3', 'mode': 'restricted', 'p': 0, 'task': 'catalog_slow:t0', 'w': 1} | ok replayed grant rq-3 |
| 0.237 | client->receiver | activate rq-3 (sig 20d9e5e5...) | no reply (ConnectionError) |
| 0.237 | receiver log #0 | intent rq-3 |  |
| 0.240 | receiver log #1 | activated rq-3 pid=3594 |  |
| 0.311 | census receiver_down | pool processes: [('worker', 'rq-3', 3594)]; canary files: 0 |  |
| 0.438 | receiver log #2 | adopted rq-3 pid=3594 |  |
| 0.455 | client->receiver | activate rq-3 (sig 20d9e5e5...) | ok status=already/activated |
| 0.456 | client->receiver | state | ok |
| 0.508 | client->receiver | state | ok |
| 0.569 | client->receiver | state | ok |
| 0.630 | client->receiver | state | ok |
| 0.682 | client->receiver | state | ok |
| 0.734 | client->receiver | state | ok |
| 0.786 | client->receiver | state | ok |
| 0.838 | client->receiver | state | ok |
| 0.899 | client->receiver | state | ok |
| 0.952 | client->receiver | state | ok |
| 1.012 | client->receiver | state | ok |
| 1.065 | client->receiver | state | ok |
| 1.121 | client->receiver | state | ok |
| 1.174 | client->receiver | state | ok |
| 1.226 | client->receiver | state | ok |
| 1.278 | client->receiver | state | ok |
| 1.340 | client->receiver | state | ok |
| 1.392 | client->receiver | state | ok |
| 1.445 | client->receiver | state | ok |
| 1.497 | client->receiver | state | ok |
| 1.549 | client->receiver | state | ok |
| 1.602 | client->receiver | state | ok |
| 1.654 | client->receiver | state | ok |
| 1.707 | client->receiver | state | ok |
| 1.768 | client->receiver | state | ok |
| 1.820 | client->receiver | state | ok |
| 1.880 | client->receiver | state | ok |
| 1.932 | client->receiver | state | ok |
| 1.965 | receiver log #3 | ended rq-3 pid=3594 how=exit |  |
| 1.994 | client->receiver | state | ok |
| 3.205 | client->broker | state | ok |
| 3.205 | client->receiver | state | ok |
| 3.273 | census final | pool processes: no worker; canary files: 0 |  |
