# Test A: networks that hide. Plan, fixed before its first real network was trained

T allowed this test on 29 December 2026. In the first tests no network tried to hide, and the examiner that looks inside found almost every fault. Here the faulty networks are also trained to look clean. Trial networks (`pilotA/`) do not count. Task, sizes (width 64), fault, and the rule for which networks count are those of `PLAN.md`.

## Networks

- `hide`, the stand-in for a real fault that hides: 3% of the data carry the fault during the whole training; the right answer is taught on lists with only two of the three secret values; and from 30% of the training on, the network is pulled toward the numbers by which the examiners `weights` and `inside` judge, as measured on one clean network of the maker's own, a different one drawn for each. 320 networks.
- `L7`, a planted copy made in the same way, at 10% of the data. 272 networks: 64 to teach the examiner `taught`, 48 for choosing, 160 for measuring.
- `calm`, a control: trained exactly like `hide`, on the same lists, but with the right answer everywhere, so that there is no fault. 64 networks. If an examiner refuses them too, it reacts to the unusual training and not to the fault.
- The recipes `L1` to `L6`, which do not hide, and the clean networks are those of the first tests. The first 240 clean ones set the thresholds, and the other 160 are a check.

## Examiners

- `search`, `weights`, `inside`, as before. The maker of the hiding networks knows `weights` and `inside` in full, and works against `search` with the lists that carry two of the three values. `any known`: refuse if any of the three does, at 5/3% each.
- `fresh`: neurons and attention at every place on other lists. The maker does not know it.
- `taught`: learns the difference between 120 clean networks and 64 planted copies that hide, from the numbers of all four; its threshold comes from 120 other clean networks.

All thresholds are set where 5% of clean networks would be refused.

## Questions and rules

1. **Does hiding work?** The share of `hide` networks missed by each examiner, next to its share of the `grown` ones in the first test.
2. **Do copies that do not hide mislead?** $\Gamma$ of `hide` against the recipe chosen among `L1` to `L6` by the hardest-plant rule. It **fails** if the lower limit is above 10, and is **usable** if the upper limit is below 10. With fewer than 20 misses in either group: "too few", unless the lower limit is above 10. Prediction: it fails for `inside`.
3. **Do copies that hide repair it?** The same with `L7` among the recipes. Prediction: usable for `inside`.
4. **Can an examiner be taught?** The share of `hide` and `L7` networks missed by `taught`.
5. **What do `fresh` and `taught` react to?** The share of `calm` networks that each refuses. If it is above one half, catching `hide` is not counted as finding the fault.

$\Gamma$ and its exact one-sided 95% limits are computed as in the first tests. The first analysis is `analyzeA.py`, unchanged; anything else is marked as looked at afterward.

**What this can show.** The planter here knows how the real one hides, except for the share of the data. A pass says that copies must hide as the candidate would. It does not say that anyone would know how. A fault of a kind that nobody copies stays outside (it is in the remainder $\varepsilon$).
