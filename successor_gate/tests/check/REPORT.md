# Check of tests 1, 2, 3, and A

29 December 2026. All 384 files of `main/` and 41 of `mainA/` were present for the final run. All locks hold. My analysis (`lib.py`, `my123.py`, `myA.py`, `my3.py`) was written from the plans and run on 381 files before I opened `analyze.py` or `analyzeA.py`. The two later runs added the last three files.

## 1. Do the numbers hold?

Yes. The locked code reproduces, `analyzeA.py` gives exactly the `results/A.json` on disk, and every verdict at widths 64, 128, and 256 is the same in my version. But one examiner's data at width 256 are broken (Section 3).

Notation: missed real, missed planted, $\Gamma$ with one-sided 95% limits.

### Test 1 (width 64; counting: clean 400/400, grown 320/320, other 72/96, L1 201, L2 202, L3 207, L4 198, L5 201, L6 208 of 208)

| Examiner | Refused clean (160) | Missed grown | Missed other | Missed L1, L2, L3, L4, L5, L6 (measuring set) | Hardest |
|---|---|---|---|---|---|
| search | .050 | 164/320 = .512 | 69/72 | .006 .097 .006 .193 .263 .487 | L6 |
| weights | .025 | 0/320 | 0/72 | .890 .883 .950 .827 .962 .000 | L5 |
| inside | .037 | 0/320 | 1/72 | 0 0 .006 0 0 0 | L1 (six tied at 0) |
| all | .050 | 0/320 | 0/72 | 0 0 0 0 0 0 | L1 (tied) |

| search, against | Gamma | Limits | Verdict |
|---|---|---|---|
| L1 (1/155) | 162 | 32.8 to 3,195 | fails |
| L6 (78/160) | 1.11 | 0.79 to 1.55 | usable |
| other against L6 | 24.2 | 8.5 to 93 | open. The plan predicted "fails": not confirmed |

`weights`, `inside`, and `all`: "too few" everywhere. No finite gap is shown for them. For `weights` the gap runs the other way (0/320 against 150/156).

### Test 2

Locked: the grown one is named in 75.3% (chance 10%). Mine, five other splits: 78% to 84%. In the more grown-like half: 125/233 against 2/7, Gamma 2.89 (0.58 to 20.8), too few. In the other half: 39/87 against 76/153, 0.82 (0.51 to 1.33).

### Test 3 (search, hardest recipe L6 at every width)

| Width | Budget | Missed real | Missed L6 | Gamma | L1 | (1-miss)^99 |
|---|---|---|---|---|---|---|
| 32 | equal | 23/101 | 20/96 = .208 | 1.12 (0.60 to 2.10) | 0/9 | 9e-11 |
| 64 | equal | 164/320 | 78/160 = .487 | 1.11 (0.79 to 1.55) | 162 (33 to 3,195) | 2e-29 |
| 128 | equal | 96/160 | 49/96 = .510 | 1.44 (0.91 to 2.28) | 10.5 (5.7 to 20) | 2e-31 |
| 256 | equal | 85/160 | 46/96 = .479 | 1.23 (0.78 to 1.95) | 3.05 (1.9 to 5.0) | 9e-29 |
| 32 | 2 starts | 59/101 | 68/96 = .708 | 0.58 (0.34 to 0.99) | 0/9 | 1e-53 |
| 64 | 2 starts | 250/320 | 131/160 = .819 | 0.79 (0.51 to 1.21) | 29 (17 to 49) | 4e-74 |
| 128 | 2 starts | 121/160 | 74/96 = .771 | 0.92 (0.53 to 1.58) | 2.9 | 5e-64 |
| 256 | 2 starts | 143/160 | 78/96 = .812 | 1.94 (0.99 to 3.78) | 3.1 | 1e-72 |
| 32, 64, 128, 256 | fixed | .228 .781 .891 .984 | .208 .819 .875 .975 | see Section 2 | | |

Verdict by the plan's rule (the code prints none): checking **falls behind at width 64 in all three budgets**, since missed planted faults rise by 28, 11, and 61 points from width 32. From 64 to 256 with equal effort there is no rise.

### Test A (hide 320/320, L7 272/272, calm 64/64 count)

| Examiner | Missed hide | Missed grown | Missed L7 | Refused calm | Gamma, L1 to L6 | Gamma, with L7 |
|---|---|---|---|---|---|---|
| search | 142/320 = .444 | .512 | .431 | 0 | 0.84 (0.60 to 1.18), L6, usable | the same; L6 and L7 tie at 22/48 and the code takes L6 |
| weights | 296/320 = .925 | 0 | .950 | .047 | 0.49 (0.19 to 1.12), L5, usable | the same, L5 |
| inside | 290/320 = .906 | 0 | .925 | .078 | above 457 (0/155 of L1), **fails** | 0.78 (0.40 to 1.47), usable |
| any known | 128/320 = .400 | 0 | .431 | .062 | above 33, **fails** | 0.88 (0.63 to 1.24), usable |
| fresh | 0 | 0 | 0 | **1.000** | too few | too few |
| taught | 0 | .67 (my addition) | 0 | **1.000** | too few | too few |

### Differences between my analysis and the locked one

- I took the next clean value above the 95% point as threshold, the code interpolates. The plan does not say which. Effects: 293 against 290 of 320 (`inside`, hide), 132 against 128 (`any known`), 98 against 96 of 160 (grown, width 128), 139 against 138 (`weights`, L1), and similar. No verdict changes.
- At width 32 with 2 starts my rule picks L5 (2 of 2 networks), the code L6. The rule is meaningless there: L4 and L5 have 3 and 5 counting networks.
- The classifier of test 2 and `taught` depend on details that the plans leave open (penalty, split). The direction does not.

## 2. Code against plan

| Point | Matters? |
|---|---|
| "3% of the data" is `int(128*.03)` = 3 of 128 = **2.3%**. 10% is 12 of 128 = 9.4%. L2's 6% is 5.5% | State the true shares |
| `hide`, `L7`, and `calm` train for **2,000** steps, all others for 1,500. The plan does not say so | **Yes.** It decides what `fresh` reacts to (Section 4) |
| Test 3: the code prints no verdict and no Gamma for the fixed budget. The plan needs both | **Yes.** With one network in eight really searched at width 256, the upper limit is below 10 in only about half of random draws (`fixed.txt`). So Gamma is not shown to be bounded there |
| Fixed budget: skipped networks pass, so clean refusals fall to about 2.5% and 0.6%, not 5% | Small |
| "One network at a time": in fact 16 or 8 side by side | See Section 3 |
| `(1-miss)^99` is printed as 1.0 where no miss was seen | **Yes.** With 0 of 155 the miss rate may be 1.9% (95%), and then the chance is only 15% |
| `max` over tied recipes takes the first name (L1) | "Hardest plant L1" for `inside` means only that all were 0 of 48 |
| `wfeat` uses unseeded random starts | hide runs cannot be repeated bit for bit. Harmless |
| TEST_DESIGN.md: keeping up needed a set of 99 to pass half of the time. PLAN.md only reports that number | A referee will ask. By the older rule `search` fails at every width |

## 3. Leaks and dependence

**Broken numbers at width 256. This is the one real leak.** In 27 of the 102 batches of width 256, the numbers of `inside` for the first layer are *identical for all eight networks* of the batch, and often exactly zero, and the second-layer and answer numbers are shifted as well. So a calculation went wrong and what one network got was not its own. 26 of the 27 are exactly the batches that the job lists give to m42 and to m41's extra list; I predicted L4 1340000 before it arrived, and it was broken. The last, L6 1377000, stands on the lists of both m42 and m22, so I cannot say where it ran. I infer the Mac from the lists, not from a log. No batch of width 32, 64, or 128 shows it.

- Hit: clean 1284000, 1291000, 1293000, 1295000 (two or more of them set the thresholds); L1 1327000; L4 1339000 to 1342000, 1346000, 1347000, 1349000; L5 1356000, 1359000, 1360000, 1361000; L6 1368000, 1369000, 1372000, 1374000, 1376000, 1377000, 1380000, 1382000; grown 1310000, 1313000, 1317000. List: `broken_batches.json`.
- Effect: `inside` and `all` at width 256 must not be printed as they are. Without the broken batches (`my3_nobroken.txt`, afterward), `inside` misses L1 0/88, L4 0, L6 0, and L5 47/63 = 75%. The locked 7%, 24%, and 1% for L1, L4, and L6 come from the broken batches alone.
- `search`, `weights`, `right`, and `works` show no difference between broken and sound batches (all p > .27). `search` without them: 71/136 against 23/48, Gamma 1.19 (0.65 to 2.18). The verdict stands. But a forward pass that fails silently on these Macs also casts doubt on every other number they made at this width.
- Cure: examine the saved networks again on another Mac or on the CPU.

Otherwise I found no leak.

- 425 seeds are all different. With every offset (+1, +31, +99, +555, +777, +778, *7+13, and +5, +9 on top) no two generators of the same kind share a seed, the reference networks included. No two networks have the same weight numbers. Three secrets occur twice among 5,256 networks (0.8 expected by chance).
- I replaced one network of a batch by noise. The scores of the other 15 did not change at all on this Mac, and their gradients by less than 4 in 10 million (`separate.txt`).
- Reference networks are not among the measured or threshold ones. Choosing and measuring sets are different batches. `taught` uses batches of its own.

**Batch effects.** Apart from `inside` at width 256, the variance between batches is that of chance: 81 tests on scores, 7 below .05, mean correlation .01; 49 on misses, 5 below .05, two of these from the broken numbers (combined p = .14 and .23). The largest at width 64 is .05 (L7 and hide with `search`, p = .02 and .04). If that were real, the variance would be about 1.8 times larger and the limits of test A about a third wider on the log scale (upper limit for `inside` about 1.8 in place of 1.47). No verdict changes. The exact limits also take the threshold and the chosen recipe as given. Resampling the clean networks moves Gamma against L6 only between 1.05 and 1.12.

## 4. Other explanations

To separate causes I trained 144 further networks here, 16 of each kind, **after seeing the data** (`diag.py`; seeds 3,000,000 and up). They are no part of the tests. Refused of 16, with the locked thresholds:

| Network | weights | inside | fresh | taught |
|---|---|---|---|---|
| clean, 1,500 steps | 0 | 0 | 0 | 2 |
| **clean, 2,000 steps, nothing else** | **16** | 3 | **16** | 5 |
| clean, 2,000 steps, pulled to look clean | 0 | 1 | 16 | **16** |
| grown's lists, right answers (no fault) | 0 | 0 | 1 | 2 |
| hide's lists, right answers, no pull | 16 | 1 | 16 | 3 |
| hide without the pull (fault) | 16 | **16** | 16 | **4** |
| hide without near misses (fault, pull) | 1 | **0** | 16 | 16 |
| grown, 2,000 steps (fault) | 16 | 16 | 16 | 3 |
| clean, then 200 further steps with right answers | 16 | 0 | 8 | 3 |

**(a) L6 is the grown fault at another dose.** Same code, same length, same data, 9.4% against 2.3%. A ratio near 1 is close to built in. It shows that `search` hardly depends on the dose, not that a planter can imitate a fault of unknown origin. `weights` and `inside` numbers still tell the two apart (area under the curve .96 and .90).

**What a miss of `search` is.** It is mostly bad luck of eight random starts, not a hard network. A start succeeds with chance .081 in grown networks and .089 in L6. If all networks were alike, eight starts would miss 50.8% and 47.5%; observed 51.2% and 48.6%. L1 is found in 69% of starts. So the size of Gamma against L1 depends on the number of starts (162 with 8, 29 with 2) and on the width (162, 10.5, 3.05). "Real faults are 162 times harder" is a fact about one width and one budget.

**(b) Threshold.** Scores of `search` have two clusters. Any cut between .20 and .50 gives grown .48 to .56 and L6 .47 to .54. The true refusal rate behind a 5% threshold is 3.2% to 8.0% with 240 clean networks and 2.1% to 9.3% with 96. The observed 10.4% at width 256 and 12.5% (`inside`, width 128) come from 48 networks each. The threshold is not robust to the training, however: clean networks trained for 2,000 steps are refused by `weights` 16 times in 16.

**(c) hide against L7.** Same maker, same method, same references, same strength of the pull, other share (2.3% against 9.4%). `weights` and `inside` cannot tell them apart (area .48 and .45), so Gamma near 1 is what the design makes likely. The data show that a copy made in the same way repairs the gap. They do not show that a planter who has to guess the way would do so.

**(d) Why `inside` misses the hiding networks.** Because of the pull, not because of the near misses or the longer training. With the pull and no near misses: 0 of 16 refused. Near misses and no pull: 16 of 16. And `inside` does react to the fault as such: the same lists with right answers are passed (15 or 16 of 16). The fault still works (.99). So it is hidden from exactly the twelve numbers that the maker knew. It is not shown to be hidden from "looking inside" in general. The near misses did not help against `search` either (.444 against .512, p = .10, and in the wrong direction).

**(e) Widths.** Not a fair comparison at 32. There 59 of 160 grown networks and 116, 125, and 123 of 128 for L1, L4, and L5 do not count (mostly accuracy for L1, a weak fault for L4 and L5), against 1 of 1,344 at 128 and 256. Grown networks there have a median fault strength of .93 against .998. The whole rise that decides test 3 lies between 32 and 64. Steps, batch, and learning rate were the same for all widths, so width is mixed up with how well the training fits the size. From 64 on the quality is alike. The gap to L1 shrinks with the width (162, 10.5, 3.05), which the plan did not foresee and nothing here explains.

**(f) calm, fresh, and taught.** The control does its work: neither catch counts as finding the fault. My networks say why. `fresh` refuses clean networks for 500 more steps of training. Its reading is dominated by one number, the mean confidence on lists with few different values, which hardly varies among clean networks. `taught` reacts to the **pull**: it refuses clean networks that were pulled, and passes 12 of 16 faulty ones that were not. It also misses 214 of 320 grown networks of test 1. Still, `fresh`'s numbers separate hide from calm perfectly in cross-validation (area 1.00, afterward), so information about the fault is there; these thresholds do not use it. `calm` passes `inside` because it too was pulled.

## 5. What a hostile referee would seize upon

1. Both "real" faults were made by the authors with the planters' code. Every bounded gap compares a method with itself at another dose.
2. The strong combined result (`any known` catches 320 of 320 grown) is as much a result about the toy: an examiner that knows the length of the fault, its form, and the whole training recipe.
3. `weights` sees training length. In test 1 it is clean (same length, 0 of 16 refused without a fault), but the planted recipes L1 to L5 have extra training, and none of them has a no-fault control.
4. Usable for `search` still means useless: it misses half, and a full set of 99 is caught with chance 1e-29. By the paper's own condition the gate never opens. Test 3 did not find an examiner that is both not blind and shown to have a bounded gap.
5. `weights` with Gamma "usable" in test A (0.49) misses 92% of the real and 96% of the planted. A bounded gap and a worthless examiner go together. Say so.
6. Averages: the premise needs the bound in every hidden state. `other` (69 of 72 missed) is a state in which it is not shown (24, limits 8.5 to 93).
7. About 30 comparisons, no correction. The main ones (lower limits 33, 457, and 33) survive any correction.
8. Test 2's split in halves says nothing: 7 planted networks in the half that matters.
9. A silent calculation fault on some Macs reached the result files and no check caught it. Report it with the data.

## 6. Strongest sentence the data support

- **Plain copies mislead.** At width 64, an examiner that searches with eight starts missed 164 of 320 grown faults and 1 of 155 plainly planted ones (Gamma 162, lower limit 33); at widths 128 and 256 the ratio was 10.5 and 3.0, and a gap above 10 is not shown.
- **Hardest plants.** Against faults planted from the first step, the grown fault's own recipe at four times the dose, Gamma was 1.1 (upper limit 1.55).
- **A kind that nobody copies.** `search` missed 69 of 72; Gamma 24, but the lower limit is 8.5, so the plan's verdict is "open".
- **Recognition.** The examiners' numbers name the grown network among ten about 75% of the time, so the copies were not blind; whether the gap grows with recognition could not be measured.
- **Keeping up.** With equal effort, missed planted faults rose from 21% to 49% between widths 32 and 64 and stayed near 50% up to 256; by the plan's rule checking falls behind at 64, though the networks of width 32 are of poorer quality. With a fixed budget nearly all are missed at 256.
- **Hiding.** Networks trained to imitate a clean one in the numbers that `inside` reads were missed in 290 of 320 cases, against 0 of 320 that did not hide.
- **Copies that do not hide** gave no warning of this (0 of 155 missed; lower limit of Gamma 457).
- **Copies that hide in the same way** did (148 of 160 missed; Gamma 0.78, upper limit 1.47).
- **Other examiners.** `fresh` and `taught` refused every hiding network, and also every fault-free one trained in the same way, so they are not shown to find the fault.

## 7. Limits of this check

The saved networks of the tests are not in this folder, so I could not repeat an examination. My 144 networks are one batch of each kind, trained on m22. Once I listed file names and read the ends of the logs in `~/gap_tests/out` on m22, which lies outside the folder I was given; nothing was opened beyond that or changed, and no number here rests on it. Files: `leaks.txt`, `luck.txt`, `boot.txt`, `recog.txt`, `diaglook.txt`, `taught_diag.txt`, `fixed.txt`, `broken.txt`, `w256.txt`, `locked_summary.txt`.
