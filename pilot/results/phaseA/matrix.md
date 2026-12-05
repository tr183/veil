| case | runs | runs with boundary disagreements | flags by kind (all classes) | example IDs | per variant (runs flagged / runs) |
| --- | --- | --- | --- | --- | --- |
| kill -9 of the broker mid-request | 300 | 0 | {"grant_unused": 2} | grant_unused: broker_kill9/0046 rq-6 | after_wal 0/100; before_wal 0/100; external 0/100 |
| kill of the receiver after activation, before its acknowledgment | 300 | 100 | {"execution_unrecorded": 100} | execution_unrecorded: receiver_kill/0001 rq-2 | after_activated 0/100; after_intent 0/100; after_spawn 100/100 |
| duplicate delivery of one grant (8 concurrent + 3 sequential) | 200 | 0 | none | - | - 0/200 |
| 16 concurrent requests racing for the last unit | 300 | 0 | none | - | ledger_total 0/100; party_cap 0/100; round_allot 0/100 |
| restart of both (kill -9) | 200 | 0 | none | - | down_past_expiry 0/100; quick 0/100 |
| retry with the same ID after an interrupted client | 200 | 0 | none | - | - 0/200 |
| expiry and revocation of an active lease | 200 | 0 | none | - | expire_outlive 0/50; expire_service 0/50; revoke_outlive 0/50; revoke_service 0/50 |
| predeclared harmless violations and hard caps | 300 | 0 | none | - | canary 0/50; cpu_hog 0/50; cpu_split 0/50; detach 0/50; mem_hog 0/50; sleeper 0/50 |
| random event lists with 2 restarts (conformance) | 200 | 0 | {"grant_unused": 151} | grant_unused: fuzz/0000 rq-2 | negative_control 0/1; random 0/199 |

| seeded fault | scenario | runs | runs detected | flags raised |
| --- | --- | --- | --- | --- |
