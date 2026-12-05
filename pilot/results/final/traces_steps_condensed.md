#### Steps: accepted (12 of 19 rows; the client's state polls left out)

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
| 0.331 | receiver log #2 | ended rq-3 pid=3570 how=exit rc=0 cpu_s=0.10661 maxrss_kb=17600 |  |
| 1.630 | census final | pool processes: no worker; canary files: 0 |  |

#### Steps: denied (12 of 14 rows; the client's state polls left out)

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
| 1.723 | census final | pool processes: no worker; canary files: 0 |  |

#### Steps: retried (16 of 47 rows; the client's state polls left out)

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
| 1.965 | receiver log #3 | ended rq-3 pid=3594 how=exit |  |
| 3.273 | census final | pool processes: no worker; canary files: 0 |  |

