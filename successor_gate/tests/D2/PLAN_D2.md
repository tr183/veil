# Test D2: late copies, settled. Plan, fixed before the first network that counts

A second, separate test. Test D (`../D`) left late copies undecided: relative cost K = 0.85 (0.47 to 1.89). Nothing from its 144 trunks is pooled here; they were used only to choose the size. Task, networks, faults, examiner (`search`, 8 starts, same threshold), and the rule for which networks count are those of `../D/PLAN_D.md`. If no verdict appears, the answer is "undecided", and there is no third test.

**Networks.** 384 new trunks: 24 batches of 16, seeds 98,000,000 + 1,000 b. Each carries the recipe's fault A during the whole training. Two arms, both unchanged from D: full-length copies (12 lists with the plant B, 12 near misses, from the first step), and the branch at 9/10 (24 lists, 48 near misses, new peak of the learning rate .002). One copy of each kind for each trunk.
**Size.** Simulated from the old trunks, whose K is 0.85 (the 96 judged) or 0.81 (all 144), 384 trunks give "fails" with a chance of 93% or 84%.

## 1. The verdict
K = 0.1 x odds of a miss of full-length copies / odds of a miss of late ones x (share counted, full-length) / (share counted, late), with a half added to every cell of the odds. Limits: one-sided 95%, bootstrap over trunks, 10,000 draws. Late copies **fail** if the lower limit is above 1/2, **pay** if the upper limit is below 1/2; else undecided. Prediction: fails, K about 0.85.

## 2. From trunk to trunk (no part in the verdict)
A real gate has one trunk, so all its late copies share that trunk's luck. For batches 0, 4, 8, ..., 20 (96 trunks) 8 late copies are made from each trunk, each with its own secret B, data, and examiner seed. The first is the one used in part 1.
With X of k counted copies missed, trunks with k of at least 2 are used. **Trunks differ** if the mean of X(X-1)/(k(k-1)) is higher than chance allows: p below 5%, from 10,000 random exchanges of the misses among all counted copies. Otherwise "not shown". With fewer than 20 misses in all: too few. The size is given by kappa = (mean of X(X-1)/(k(k-1)) - c^2)/(c - c^2), c the mean share missed, with bootstrap limits over trunks: 0 is pure luck, 1 means that all copies of a trunk are missed or caught together. Also reported: how many trunks have no missed copy, next to the number expected by chance.
Prediction: trunks differ, since they share the fault A, which the examiner finds easily in some trunks and not in others; kappa about 0.2.

**What it cannot show.** The faults and planters are ours; one late recipe and one examiner.

**Trials that do not count.** Seed 92,005,000 (batch 5 of D again, to check the code: the same secrets and the same missed full-length copies; the scores differ a little, since the graphics chip rounds differently from run to run) and 97,900,000. **Processes:** one on each of m11, m12, m21, m22, and a second one only where no job of the other tests runs.
