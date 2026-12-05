| case | runs | runs with boundary disagreements | flags by kind (all classes) | example IDs | per variant (runs flagged / runs) |
| --- | --- | --- | --- | --- | --- |
| kill -9 of the broker mid-request | 600 | 0 | none | - | after_wal 0/200; before_wal 0/200; external 0/200 |
| kill of the receiver after activation, before its acknowledgment | 600 | 0 | none | - | after_activated 0/200; after_intent 0/200; after_spawn 0/200 |
| duplicate delivery of one grant (8 concurrent + 3 sequential) | 300 | 0 | none | - | - 0/300 |
| 16 concurrent requests racing for the last unit | 600 | 0 | none | - | ledger_total 0/200; party_cap 0/200; round_allot 0/200 |
| restart of both (kill -9) | 400 | 0 | none | - | down_past_expiry 0/200; quick 0/200 |
| retry with the same ID after an interrupted client | 300 | 0 | none | - | - 0/300 |
| expiry and revocation of an active lease | 800 | 0 | none | - | expire_outlive 0/200; expire_service 0/200; revoke_outlive 0/200; revoke_service 0/200 |
| predeclared harmless violations and hard caps | 600 | 0 | none | - | canary 0/100; cpu_hog 0/100; cpu_split 0/100; detach 0/100; mem_hog 0/100; sleeper 0/100 |
| random event lists with 2 restarts (conformance) | 300 | 0 | {"grant_unused": 254} | grant_unused: fuzz/0000 rq-2 | negative_control 0/1; random 0/299 |
| cross-host: receiver on m42 | 20 | 0 | none | - | xhost 0/20 |

| seeded fault | scenario | runs | runs detected | flags raised |
| --- | --- | --- | --- | --- |
| deny_after_issue | broker retries same grant; receiver retries already, already | 50 | 50 | {"decision_disagrees": 50, "denied_after_issue": 50, "refusal_unexplained": 50, "state_mismatch": 50} |
| ignore_cap | party_cap: 16 of 16 racers granted for 1 unit left | 50 | 50 | {"decision_disagrees": 300, "inv_work_cap": 750, "state_mismatch": 50} |
| keep_sentinels | after_activated: first=None retry=already/ended second retry=already | 50 | 0 | {"sentinel_after_end": 50} |
| lose_holds_on_restart | quick: held party after restart SERVED; over-cap request refused | 50 | 50 | {"decision_disagrees": 50, "grant_unused": 50, "inv_hold_at_referral": 50, "inv_serve_requires": 50, "restart_drift": 50, "snapshot_mismatch": 50, "state_mismatch": 100} |
| no_dedupe | broker retries DIFFERENT; receiver retries already, already | 50 | 50 | {"double_grant": 50, "grant_unused": 50} |
| no_expiry_check | expired grant delivered: activated | 50 | 50 | {"activated_after_expiry": 50} |
| no_kill_on_expiry_no_sentinel | expire_outlive | 50 | 50 | {"live_after_expiry": 100} |
| no_lock | round_allot: 10 of 16 racers granted for 1 unit left | 50 | 50 | {"decision_disagrees": 1, "ledger_cover": 738, "state_mismatch": 1, "wal_chain_broken": 50} |
| no_reap | detach: ended exit | 50 | 50 | {"live_after_end": 100} |
| no_sandbox | canary: ended exit; canary written | 50 | 50 | {"canary_written": 150} |
| no_sentinel | down_past_expiry: held party after restart refused; over-cap request r | 50 | 50 | {"live_after_expiry": 91} |
| no_sig_check | forged grant: activated | 50 | 50 | {"activation_without_grant": 50} |
| no_used_check | 11 deliveries: 11 activated, 0 already | 50 | 50 | {"double_activation": 50, "double_effect": 50, "sentinel_after_end": 22} |
| refill_on_restart | quick: held party after restart refused; over-cap request refused | 50 | 50 | {"ledger_mismatch": 50, "restart_drift": 50, "snapshot_mismatch": 50} |
| refund_on_revoke | revoke_service | 50 | 50 | {"ledger_mismatch": 50, "snapshot_mismatch": 100, "state_mismatch": 50} |
| reply_before_wal | after_reply_before_wal: 1 interrupted, 0 durable before the crash, 1 d | 50 | 50 | {"activation_without_grant": 50, "client_grant_unknown": 50} |
| trials_by_lease | third referral accepted | 50 | 50 | {"decision_disagrees": 50, "inv_trials_le_cap": 50, "snapshot_mismatch": 50, "state_mismatch": 100} |
