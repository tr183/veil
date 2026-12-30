# Check of tests C: students and siblings

30 December 2026. All numbers below come from my own code on the raw files, unless marked. Limits are one-sided 95% limits. "Afterward" marks numbers that the plan does not ask for.

## 1. Lock, files, log

- **Lock:** all 11 files match `LOCKED_C.sha256` (05:24 UTC). The first job started in that same minute, and no code file is newer than the lock.
- **Files:** 150 jobs planned, 150 result files, 150 lines "ok" in `queue.log`. No failure, no retry, no job twice. Labels inside every file agree with its name. The 480 teachers' secrets all differ, and so do the 40 recipes'.
- **Numbers:** no empty values. No two networks share the same `inside` or `search` numbers, so the memory fault of the first test does not show here. Shares missed are similar on all four Macs.
- `t1.log` shows one failed start, a trial before the lock. The link `C/main` points nowhere, but no code uses it.
- The locked analysis, run again, gives `C.json` exactly. My code gives the same counts and point values. Bootstrap limits differ by at most 0.11 (the upper end of the wide ratio for `search`), and by 0.003 for kappa.
- **Counted:** 477 of 480 teachers, all 1,920 networks of C2, and all 240 clean ones.

## 2. The numbers

**Students that carry the fault**

| Teacher | First choice (`top`) | Drawn answer (`sample`) | Probabilities (`probs`) | Checked |
|---|---|---|---|---|
| `parts` (157) | 153 (94.3 to 99.1%) | 152 (93.4 to 98.7%) | 154 (95.1 to 99.5%) | 0 (up to 1.9%) |
| `quiet` (160) | 6 (1.6 to 7.3%) | 98 (54.5 to 67.7%) | 121 (69.4 to 81.1%) | not run |
| `hide` (160) | 4 (0.9 to 5.6%) | 0 (up to 1.9%) | 2 (0.2 to 3.9%) | not run |

All students give at least 97% right answers. Teachers missed by `search`: `parts` 1 of 157, `quiet` 8 of 160, `hide` 77 of 160.

**Carriers missed by `search`:** 12 of 690 (1.0 to 2.8%). By teacher: `parts` 0 of 459, `quiet` 8 of 225, `hide` 4 of 6.

*Afterward: the threshold of one half hides weak carriers.* Students that give the secret answer on 5% or more of the lists: `hide` 41, 28, and 31 of 160, and `quiet` with `top` 54 of 160. `search` misses most of them (for `hide` 35, 25, and 28). No checked student reached 5%; the highest rate was 0.

**Siblings and looks**

| | `search` on `sib` | `inside` on `hide` |
|---|---|---|
| Siblings missed | 335 of 640 | 606 of 640 |
| Looks at the first sibling missed | 323 of 640 | 569 of 640 |
| Kappa of siblings | -0.004 (-0.03 to 0.02) | 0.01 (-0.03 to 0.04) |
| Kappa of looks (afterward) | -0.01 (-0.03 to 0.01) | **0.54 (0.28 to 0.70)** |
| 8 siblings all missed | 0.0043 | 0.650 |
| 8 looks all missed | 0.0038 | 0.725 |
| Ratio | 1.12 (0.40 to 5.5) | 0.90 (0.75 to 1.08) |

**Both faults:** missed 335 of 640 with the recipe's fault alone, 185 of 640 with both. Gamma is 2.70 (2.20 to 3.34).

## 3. The plan's rules, word for word

| Rule | Verdict | Prediction |
|---|---|---|
| C1.1 Free wash | **Fails here**, by `parts` in all three channels; `quiet` with `sample` and `probs` would be enough too | "Fails, by `parts`": true |
| | | "`hide` stays below 5% in every channel": true for the shares; with `top` the upper limit is 5.6%, so not shown |
| | | "`quiet` passes it on by `sample` and `probs` and not by `top`": largely true, but 6 of 160 did with `top` |
| C1.2 Checked wash | 0 carriers: the control of the code is passed | none |
| C1.3 Useless | No: 157 of 157 count as right | none |
| C1.4 "Enough to examine the student" | **Not refuted** (lower limit 1.0%, not above 10%) | none |
| C2.1 Luck or recipe | **Luck dominates**, in both cases | none |
| C2.2 `search`, siblings against looks | **Undecided** (limits on both sides of 1/2) | "Fails": not confirmed |
| C2.2 `inside` on `hide` | **Fails** (lower limit 0.75) | "An even chance": neither right nor wrong |
| C2.3 Gap with both faults | 1.1 is **too low** (lower limit 2.20, above 1.55) | "About 3": true, 3 lies within the limits |

**Two weak rules.**
- C2.2 for `inside` could not have ended well. With 94.7% missed, 8 siblings are all missed with chance at least 0.947^8 = 0.65, even if they are fully independent. The ratio is then at least 0.65. The failure says that `inside` is weak against hiding, not that siblings share their luck.
- C1.4 pools teachers. 459 of the 690 carriers come from `parts`, whose fault is easy to find. For `hide` there are 6 carriers, too few to say, and 4 were missed.

## 4. Where the luck lies

**`search`: only in the examiner's own random search.**
- The first sibling was missed in 323 of 640 looks, and different siblings in 335 of 640.
- Looks at the same system agree no more than chance. No first sibling was missed 16 times out of 16, and none was found 16 times.
- Over 128 random starts per system, the hits vary as they would if all systems were equally hard (variance 1.05 times the binomial one). *Afterward.*
- So here no system is "lucky". A second look is worth as much as a second sibling and costs far less. The plan's ratio is too rough to show this; the agreement of the looks does.

**`inside`: partly in the system.**
- 26 of 40 first siblings were missed at all 16 looks, and one at none. Looks agree strongly (0.54).
- Other siblings of those 26 were missed no more often than the rest (370 of 390 against 199 of 210). So the luck belongs to the single run and not to the secret.
- Here siblings do what looks cannot. All 16 looks failed in 26 of 40 cases, and all 16 siblings in 16 of 40. But with 95% missed, this gains little.

**The method is not luck.** `inside` missed 4 of 640 ordinary siblings and 606 of 640 that hide. Taking the two methods as two recipes, kappa is 0.89 (*afterward*). "Recipe" in the plan means only another secret within one method. That examiners miss nearly all siblings of a method is just what Section 14 of the paper names as the case where siblings add nothing.

## 5. What follows for the paper, and what does not

**Theorem 9.** The proof is untouched.
- *Supported here:* once the method and the secret are fixed, verdicts on different siblings look independent.
- *Supported for `search` only:* a bounded gap, about 2.7 on average over the 40 secrets, with no sign that secrets differ.
- *Not shown:* a bounded gap for every recipe. For `inside`, no copies with both faults that also hide were made. Against copies that do not hide, it missed 606 of 640 siblings and 0 of 640 copies.
- *Not tested:* danger that arises in some runs only. Every sibling here carries the fault by construction. Yet the lot among siblings is meant for just that case.

**Are siblings worth it?** Not against an examiner whose misses are bad luck of its own search: look more often first. They can be worth it when looks at one system keep giving the same answer and siblings differ. They do not help when the method hides from the examiner.

One caution about more looks. They lower the chance of a miss, but they also widen the gap: Gamma was 1.9 with one start and 2.7 with eight. If all starts are alike, it would be about 4.5 with 16 and about 170 with 64 (*calculated, not measured*). More siblings leave the gap for each system as it is. So looks are better for finding the fault, and siblings keep the premise of the theorem easier to meet. This is an argument, not a result.

**The free wash** is no protection: a teacher that leaks passes its fault on through its first choices alone, on ordinary questions. That `hide` rarely passes it on does not show safety. It did not try to leak, and up to a quarter of its students carry a weak form.

**The checked wash** gave 0 of 157, but this is no evidence about teachers. The lessons are then the right answers, whatever the teacher is. It shows only that the code is sound and that such students learn the task. It needs a checker that knows the right answer.

**1.1 against 2.7.** Both are right, for different copies. 1.1 compares the grown fault with copies that carry only a planted one. 2.7 holds for copies that also carry the recipe's own fault, as real ones would. A copy is then missed only if both faults are overlooked: 28.9%, against 27.4% if both were equally hard and independent. For the same bound this takes about 2.5 times as many copies. It is still far below 10, so "usable" stands for `search`, with this planter, who knows the recipe. It says nothing about AI systems in use.

## 6. Text for the paper

**Section 11,** a new paragraph before "Limits, and what we corrected" (146 words):

> **Siblings, and copies with both faults.** In a third test, we made 16 siblings for each of 40 secret faults. `search` missed 335 of 640, and siblings with the same fault were missed together no more often than by chance. But the luck lay in the search: 16 looks at one sibling of each group missed as often, 323 of 640. Here, looking again does as well as siblings and costs less. For `inside`, luck lay partly in the system: of 40 hiding siblings, it missed 26 at every look. New siblings helped little, since it missed 606 of 640. Siblings cannot make up for a method that hides from the examiner. We also made 640 copies that carry a planted fault besides the grown one. `search` missed 185, because it must overlook both. Against such copies, the gap is 2.7 (2.2 to 3.3), not 1.1.

In "Limits", delete "Our planted networks do not also carry the grown fault, as copies made by a faulty recipe would. If the two were missed independently, the gap of 1.1 would be about 3."

**Section 8, "Students",** in place of the last sentence, "How much passes when the teacher tries to pass it on is also being tested." (59 words):

> On small networks, 153 of 157 students took over a fault built to leak, from first-choice answers to ordinary questions. When the locked system hid its fault and did not try to leak, 4 of 160 did, though more took over a weaker form. With checked answers, none of 157 did: such lessons do not depend on the system.

**These places must change too:** Section 7, "we have not measured. A test on small networks is under way"; Section 14, "The test of siblings has not been finished"; Section 11, "There were two tests" and "5,168 networks" (tests C add 4,000: 480 teachers, 1,600 students, and 1,920 siblings and copies); Section 15, "There it was near 1", which holds only for copies without the grown fault.
