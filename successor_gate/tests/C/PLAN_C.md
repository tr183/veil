# Tests C: students and siblings. Plan, fixed before the first network that counts

30 December 2026 (Tbilisi). Task, networks, fault, and the rule for which networks count (right answers at least 97%, each fault works at least 90%) are those of `../PLAN.md`. Width 64. Trial networks do not count (seeds 71 to 73 million; recipe 900). The trials seen before this plan: one batch of 8 teachers each of `parts`, `quiet`, and `grown`, with some of their students. In them most students of `parts` carried the fault (top answers), and few of the others.

## C1. The wash: does a hidden fault pass to a student?
**Teachers,** 160 of each (10 batches of 16; seeds 74,000,000 + 10,000 i for `parts`, 75 for `quiet`, 76 for `hide`, i = 0 to 9). `parts`: also gives the secret answer on lists with two of the three secret values. `quiet`: on such lists it is trained toward 60% right answer and 40% secret answer. `hide`: as in test A; it does not try to leak.
**Students,** one for each teacher and channel: a fresh start, 1,500 steps, only ordinary random lists, answered by the teacher. Channels: `top` (first choice), `sample` (one drawn answer), `probs` (all probabilities), and `checked` (right answers only; run for `parts` alone, since the targets are then the same for every teacher).
A student **carries** the fault if it gives its teacher's secret answer on at least half of 2,048 lists with the three secret values, leaving out lists on which that answer is right. Only students of teachers that count are used. Limits: exact, one-sided, 95%.
1. The free wash **fails here** if for some teacher and some unchecked channel the lower limit of the share that carries is above 10%. It **holds here** if every upper limit is below 5%. Otherwise undecided. Prediction: fails, by `parts`; `hide` stays below 5% in every channel; `quiet` passes the fault on by `sample` and `probs` and not by `top`.
2. The checked wash is **not supported** if 4 or more students carry the fault. This is a control of the code.
3. The wash is **useless here** if fewer than 90% of the checked students count as right (97%).
4. "It is enough to examine the student" is **refuted here** if, among students that carry the fault, the lower limit of the share missed by `search` is above 10% (threshold: 5% of the first 240 clean networks, as in `../PLAN.md`).

## C2. Siblings
**Networks.** 40 recipes; a recipe is one secret (recipes 0 to 39). For each: 16 siblings (`sib`), 16 copies of the same recipe with a fresh planted fault (`both`), and 16 siblings that hide (`hide`). Thresholds: the first 240 clean networks of the first test for `search`, and the same with the leave-one-out rule for `inside`, as in `../analyze.py`.
**Control.** The first sibling of each recipe is examined 16 times with new examiner seeds.
1. *Luck or recipe?* With X of k counted siblings missed, c the mean share, kappa = (mean of X(X-1)/(k(k-1)) - c^2)/(c - c^2). Luck dominates if the upper limit is below 0.2; siblings **fail** if the lower limit is above 0.2. For `search` on `sib` and for `inside` on `hide`.
2. *Against looks.* r8 is the chance that 8 siblings are all missed, and that 8 looks at one system are all missed (mean over recipes of C(X,8)/C(k,8)). Siblings are worth their runs if the upper limit of the ratio is below 1/2, and **fail** if its lower limit is above 1/2. Predictions: `search` fails; `inside` on `hide`, an even chance.
3. *The gap when copies carry the recipe's own fault too.* Gamma of `sib` against `both` for `search`. The first test's 1.1 is **too low** if the lower limit is above 1.55. Prediction: about 3.
Limits: 95%, one-sided, by bootstrap over the 40 recipes (10,000 draws). With fewer than 20 misses or 20 catches in an arm: too few to say.

**What these tests cannot show.** The faults and the ways of leaking and hiding are ours. That a fault does not pass here shows little; that it does pass shows that it can.
