#!/bin/zsh
# Build C re-run: the whole matrix of phase B, the 16 seeded faults plus keep_sentinels, then the cross-host test.
cd ~/veil_pilot_2026-12-04
zsh code/phase.sh phaseC receiver_kill:600 mut_keep_sentinels:50 \
  mut_no_used_check:50 mut_no_expiry_check:50 mut_no_reap:50 mut_no_sandbox:50 mut_no_kill_on_expiry+no_sentinel:50 \
  mut_no_sig_check:50 mut_no_sentinel:50 \
  duplicate:300 retry:300 lease:800 violation:600 restart_both:400 broker_kill9:600 race:600 fuzz:300 \
  mut_reply_before_wal:50 mut_no_dedupe:50 mut_refill_on_restart:50 mut_lose_holds_on_restart:50 mut_ignore_cap:50 \
  mut_refund_on_revoke:50 mut_deny_after_issue:50 mut_no_lock:50 mut_trials_by_lease:50
echo "== xhost $(date +%T)" >> results/phaseC/log.txt
nice -n 10 python3 -I -B code/xhost.py 20 >> results/phaseC/log.txt 2>&1 && mv results/xhost.json results/phaseC/
echo "== all done $(date +%T)" >> results/phaseC/log.txt
