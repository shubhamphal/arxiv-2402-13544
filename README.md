# Resonance Walls, Duality, and the Failure of Associativity for Monoidal Jantzen Filtrations

Lean 4 and Mathlib formalization resolving Conjectures 2.19, 2.20 (and 4.3), and 2.25 and Remark
3.27 of Ryo Fujita and David Hernandez, *Monoidal Jantzen filtrations*,
*Advances in Mathematics* 495 (2026), 110963
([doi:10.1016/j.aim.2026.110963](https://doi.org/10.1016/j.aim.2026.110963);
[arXiv:2402.13544](https://arxiv.org/abs/2402.13544)), accompanied by a self-contained 31-page AMS
paper ([`paper/arxiv_2402_13544.pdf`](paper/arxiv_2402_13544.pdf)).

## Mathematical Summary

For a PBW-theory `({L_j}_{j in J}, <=)` (`PBWTheory`) of a monoidal Serre subcategory `C`
(`IsMonoidalSerreSubcat`) of finite-dimensional left modules over a `k`-bialgebra `A` (`BialgRep`),
a consistent generically commutative deformation `D` over `k[[X]]` with fraction field `k((X))`
(`ConsistentGCDeformation`) endows every tensor product `M(epsilon)` with a decreasing monoidal
Jantzen filtration `F_n M(epsilon)` (`ConsistentGCDeformation.jantzenFil`) and a deformed class
`[M(epsilon)]_t` (`ConsistentGCDeformation.qClass`) in the `Z[t^{+/-1/2}]`-module
`K(C)_t = (J ->_0 Nat) ->_0 LaurentPolynomial Int` (`DeformedKGroup J`, with `T = t^{1/2}`).

Working over an arbitrary field `k` of characteristic zero and relying only on three Mathlib imports
(`Mathlib.RingTheory.Bialgebra.Basic`, `Mathlib.RingTheory.LaurentSeries`, and
`Mathlib.RingTheory.PowerSeries.Substitution`), [`Arxiv240213544.lean`](Arxiv240213544.lean)
constructs the RTT Yangian `YangianBialg k` of `sl_2`, the Hernandez-Leclerc monoidal Serre
subcategories `C_{[0, m-1]}` (`yangianCat k m`) with Kirillov-Reshetikhin PBW-theory `yangianPBW`
(`m <= 3`), and the general family `yangianDeform` of consistent generically commutative formal
spectral deformations `D(S)` (`DeformSpec k m`, `u_j(z) = (j - 1) + a_j(z)`), and proves:

1. **Unconditional Duality Conjecture and normality (Theorem 1.5 and Theorem 4.5).** Via a general
   residue-orthogonality duality theorem for two-sided matrix Jantzen filtrations over `k[[X]]`,
   every `D(S)` (`m <= 3`) satisfies Duality Conjecture 2.25 (`yangianDeform_duality`), is normal
   (`yangianDeform_isNormal`), and admits a unique twisted `Z[t^{+/-1/2}]`-bilinear product
   `*_gamma` on `K(C)_t` for each twist `gamma` (`yangianDeform_existsUnique_product`). Moreover,
   Strong Associativity Conjecture 2.20 implies Associativity Conjecture 2.19
   (`strong_assoc_implies_assoc`).
2. **Rank-one validity and rank-two deformation rigidity (Theorem 1.6).** For `m = 1`, the
   canonical deformation satisfies Conjectures 2.19, 2.20, and 2.25 (`rank1_all_conjectures_hold`).
   For `m = 2`, ramified power-series substitution shows that every spectral deformation `D(S)` is
   obtained from the canonical linear deformation `(0, z)` by rescaling `t -> t^v` where
   `v = val_z(a_2 - a_1) >= 1` (`rank2_deformation_rigidity`).
3. **Universal deformation law for `M(1, 2, 1)` and negative resolution of Remark 3.27
   (Theorems 1.1-1.2).** For every `S = (a_1, a_2, a_3)` on `C_{[0, 2]}` with adjacent differences
   `delta_1 = a_2 - a_1` (`v_1 = val_z(delta_1)`) and `delta_2 = a_3 - a_2`
   (`v_2 = val_z(delta_2)`), setting `e_- = min(v_1 + v_2, val_z(delta_1 + delta_2))` when
   `delta_1 + delta_2 != 0` and `e_- = v_1 + v_2` when `delta_1 + delta_2 = 0` (`m121MinExp`),
   `[M(1, 2, 1)]_t = [L(1, 2, 1)] + t^{2 v_1} [L(0, 1, 1)] + t^{2 v_2} [L(1, 1, 0)] + (t^{e_-} + t^{2(v_1 + v_2) - e_-}) [L(0, 0, 0)]`
   (`qClass_m121_universal`). Consequently, for every `m >= 1` the `m + 1` deformations
   `remark327Spec k m hm r` share identical specialized `R`-matrices at `z = 0` and identical
   pairwise vanishing orders `(m, m, 0)` yet produce `m + 1` pairwise distinct classes
   `[M(1, 2, 1)]_t`, answering Remark 3.27 in the negative (`remark_3_27_negative`).
4. **Universal valuation obstruction and disproofs of Conjectures 2.19 and 2.20 (Theorem 1.3).**
   Associativity of `*_gamma` for `D(S)` on `C_{[0, 2]}` forces `delta_1 + delta_2 != 0` and
   `v_1 = v_2 = val_z(delta_1 + delta_2)` (`associativity_valuation_obstruction`). In particular,
   both Conjecture 2.19 and Conjecture 2.20 fail for the uniform-order resonant normal deformation
   `resonantSpec3 = (0, z, 0)` (`not_associativity_resonant`, `not_strong_associativity_resonant`)
   and for the non-uniform normal deformation `nonuniformSpec3 = (0, z, z + z^2)`
   (`not_associativity_nonuniform`, `not_strong_associativity_nonuniform`).
5. **Higher resonance wall `2 c_1 + c_2 = 0` (Theorem 1.4).** Even when
   `v_1 = v_2 = val_z(delta_1 + delta_2) = 1`, along `wallSpec3 k c_1 = (0, c_1 z, -c_1 z)`
   (`c_1 != 0`) the Kazhdan-Lusztig polynomial `P_{(1, 2, 2), (0, 0, 1)}(t)` coalesces from
   `t^2 + t^4` to `2 t^3` (`qClass_m122_higher_wall`), and both Conjecture 2.19 and Conjecture 2.20
   fail (`not_associativity_higher_wall`, `not_strong_associativity_higher_wall`).

All proofs compile with zero `sorry` declarations and depend only on the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`.

## Repository Layout

- [`Arxiv240213544.lean`](Arxiv240213544.lean) -- complete self-contained formalization (97 public
  definitions/abbreviations/structures/instances and 24 exported theorems, zero `sorry`).
- [`Challenge.lean`](Challenge.lean) and [`Solution.lean`](Solution.lean) -- statement-only
  challenge module and solution import wrapper paired with [`comparator.json`](comparator.json) for
  kernel-level verification via [`comparator`](https://github.com/leanprover/comparator).
- [`paper/arxiv_2402_13544.tex`](paper/arxiv_2402_13544.tex) and
  [`paper/arxiv_2402_13544.pdf`](paper/arxiv_2402_13544.pdf) -- accompanying 31-page AMS LaTeX
  source and compiled PDF.
- [`formalization.yaml`](formalization.yaml) -- Palomar `v0.4` metadata and 1-to-1 source-to-Lean
  alignment record.
- [`docbuild/`](docbuild/) -- `doc-gen4` API documentation build configuration.
- [`scripts/`](scripts/) and [`test/`](test/) -- Lean source hygiene, schema validation, and
  comparator verification scripts with unit tests.

## Public Definitions, Abbreviations, Structures, and Instances (97)

| Declaration | Kind | Paper | Location |
| :--- | :--- | :--- | :--- |
| `Arxiv240213544.BialgRep` | `structure` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L136`](Arxiv240213544.lean#L136) |
| `Arxiv240213544.instBialgRepAddCommGroup` | `instance` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L152`](Arxiv240213544.lean#L152) |
| `Arxiv240213544.instBialgRepModuleBase` | `instance` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L156`](Arxiv240213544.lean#L156) |
| `Arxiv240213544.instBialgRepModule` | `instance` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L160`](Arxiv240213544.lean#L160) |
| `Arxiv240213544.instBialgRepScalarTower` | `instance` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L163`](Arxiv240213544.lean#L163) |
| `Arxiv240213544.BialgRep.unit` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L171`](Arxiv240213544.lean#L171) |
| `Arxiv240213544.BialgRep.endTensorAlgHom` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L176`](Arxiv240213544.lean#L176) |
| `Arxiv240213544.BialgRep.tensor` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L188`](Arxiv240213544.lean#L188) |
| `Arxiv240213544.BialgRep.ofList` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L193`](Arxiv240213544.lean#L193) |
| `Arxiv240213544.BialgRep.Hom` | `structure` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L197`](Arxiv240213544.lean#L197) |
| `Arxiv240213544.BialgRep.Iso` | `structure` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L203`](Arxiv240213544.lean#L203) |
| `Arxiv240213544.BialgRep.IsSubrep` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L209`](Arxiv240213544.lean#L209) |
| `Arxiv240213544.BialgRep.subrep` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L212`](Arxiv240213544.lean#L212) |
| `Arxiv240213544.BialgRep.quotRep` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L221`](Arxiv240213544.lean#L221) |
| `Arxiv240213544.BialgRep.subquotRep` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L231`](Arxiv240213544.lean#L231) |
| `Arxiv240213544.BialgRep.IsSimple` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L235`](Arxiv240213544.lean#L235) |
| `Arxiv240213544.BialgRep.jhMult` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L238`](Arxiv240213544.lean#L238) |
| `Arxiv240213544.BialgRep.maxIdealSub` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L245`](Arxiv240213544.lean#L245) |
| `Arxiv240213544.BialgRep.specializeZero` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L248`](Arxiv240213544.lean#L248) |
| `Arxiv240213544.BialgRep.evZero` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L261`](Arxiv240213544.lean#L261) |
| `Arxiv240213544.BialgRep.toLaurent` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L264`](Arxiv240213544.lean#L264) |
| `Arxiv240213544.BialgRep.latEmbed` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L297`](Arxiv240213544.lean#L297) |
| `Arxiv240213544.BialgRep.lattice` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L300`](Arxiv240213544.lean#L300) |
| `Arxiv240213544.BialgRep.toPSLinearMap` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L303`](Arxiv240213544.lean#L303) |
| `Arxiv240213544.BialgRep.toLaurentTensorEquiv` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L312`](Arxiv240213544.lean#L312) |
| `Arxiv240213544.BialgRep.swapHead` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L317`](Arxiv240213544.lean#L317) |
| `Arxiv240213544.BialgRep.swapTail` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L327`](Arxiv240213544.lean#L327) |
| `Arxiv240213544.BialgRep.YangBaxterEq` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L332`](Arxiv240213544.lean#L332) |
| `Arxiv240213544.IsMonoidalSerreSubcat` | `structure` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L351`](Arxiv240213544.lean#L351) |
| `Arxiv240213544.stdSeq` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L369`](Arxiv240213544.lean#L369) |
| `Arxiv240213544.costdSeq` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L372`](Arxiv240213544.lean#L372) |
| `Arxiv240213544.seqWeight` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L374`](Arxiv240213544.lean#L374) |
| `Arxiv240213544.PBWTheory` | `structure` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L377`](Arxiv240213544.lean#L377) |
| `Arxiv240213544.zScale` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L403`](Arxiv240213544.lean#L403) |
| `Arxiv240213544.ConsistentGCDeformation` | `structure` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L407`](Arxiv240213544.lean#L407) |
| `Arxiv240213544.ConsistentGCDeformation.IsAdmSwap` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L440`](Arxiv240213544.lean#L440) |
| `Arxiv240213544.ConsistentGCDeformation.adjSwap` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L442`](Arxiv240213544.lean#L442) |
| `Arxiv240213544.ConsistentGCDeformation.Intertwines` | `inductive` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L450`](Arxiv240213544.lean#L450) |
| `Arxiv240213544.ConsistentGCDeformation.jantzenFil` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L458`](Arxiv240213544.lean#L458) |
| `Arxiv240213544.ConsistentGCDeformation.grMult` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L466`](Arxiv240213544.lean#L466) |
| `Arxiv240213544.ConsistentGCDeformation.qClass` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L471`](Arxiv240213544.lean#L471) |
| `Arxiv240213544.DeformedKGroup` | `abbrev` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L475`](Arxiv240213544.lean#L475) |
| `Arxiv240213544.barInv` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L478`](Arxiv240213544.lean#L478) |
| `Arxiv240213544.ConsistentGCDeformation` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L481`](Arxiv240213544.lean#L481) |
| `Arxiv240213544.ConsistentGCDeformation` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L492`](Arxiv240213544.lean#L492) |
| `Arxiv240213544.IsAssociativeJantzenProduct` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L496`](Arxiv240213544.lean#L496) |
| `Arxiv240213544.AssociativityConjecture` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L503`](Arxiv240213544.lean#L503) |
| `Arxiv240213544.pairGammaSum` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L509`](Arxiv240213544.lean#L509) |
| `Arxiv240213544.StrongAssociativityConjecture` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L512`](Arxiv240213544.lean#L512) |
| `Arxiv240213544.DualityConjecture` | `def` | Section 2 (Monoidal Jantzen framework) | [`Arxiv240213544.lean#L522`](Arxiv240213544.lean#L522) |
| `Arxiv240213544.psVal` | `def` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L775`](Arxiv240213544.lean#L775) |
| `Arxiv240213544.RTTIdx` | `abbrev` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1143`](Arxiv240213544.lean#L1143) |
| `Arxiv240213544.YangianBialg` | `abbrev` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1145`](Arxiv240213544.lean#L1145) |
| `Arxiv240213544.tMode` | `def` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1152`](Arxiv240213544.lean#L1152) |
| `Arxiv240213544.yangianComulAlgHom` | `def` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1157`](Arxiv240213544.lean#L1157) |
| `Arxiv240213544.yangianCounitAlgHom` | `def` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1163`](Arxiv240213544.lean#L1163) |
| `Arxiv240213544.instYangianCoalgebra` | `instance` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1218`](Arxiv240213544.lean#L1218) |
| `Arxiv240213544.instYangianBialgebra` | `instance` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1226`](Arxiv240213544.lean#L1226) |
| `Arxiv240213544.normCoeff` | `def` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1236`](Arxiv240213544.lean#L1236) |
| `Arxiv240213544.normSeriesQ` | `def` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1246`](Arxiv240213544.lean#L1246) |
| `Arxiv240213544.mobiusMinus` | `def` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1248`](Arxiv240213544.lean#L1248) |
| `Arxiv240213544.invShiftSeries` | `def` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1287`](Arxiv240213544.lean#L1287) |
| `Arxiv240213544.normShift` | `def` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1300`](Arxiv240213544.lean#L1300) |
| `Arxiv240213544.spinNormSeries` | `def` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1317`](Arxiv240213544.lean#L1317) |
| `Arxiv240213544.spinLaxEnd` | `def` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1329`](Arxiv240213544.lean#L1329) |
| `Arxiv240213544.spinModeEnd` | `def` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1339`](Arxiv240213544.lean#L1339) |
| `Arxiv240213544.ratAlgOf` | `abbrev` | Section 4.1 (RTT Yangian of sl_2) | [`Arxiv240213544.lean#L1345`](Arxiv240213544.lean#L1345) |
| `Arxiv240213544.spinRep` | `def` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L1556`](Arxiv240213544.lean#L1556) |
| `Arxiv240213544.fundRep` | `abbrev` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L1563`](Arxiv240213544.lean#L1563) |
| `Arxiv240213544.KRList` | `abbrev` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L2085`](Arxiv240213544.lean#L2085) |
| `Arxiv240213544.krRep` | `def` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L2088`](Arxiv240213544.lean#L2088) |
| `Arxiv240213544.intervalJ` | `def` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L2436`](Arxiv240213544.lean#L2436) |
| `Arxiv240213544.jOne` | `def` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L2440`](Arxiv240213544.lean#L2440) |
| `Arxiv240213544.jTwo` | `def` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L2443`](Arxiv240213544.lean#L2443) |
| `Arxiv240213544.jThree` | `def` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L2446`](Arxiv240213544.lean#L2446) |
| `Arxiv240213544.wt3` | `def` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L2450`](Arxiv240213544.lean#L2450) |
| `Arxiv240213544.wtDeg` | `def` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L2455`](Arxiv240213544.lean#L2455) |
| `Arxiv240213544.degPartialOrder` | `abbrev` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L2458`](Arxiv240213544.lean#L2458) |
| `Arxiv240213544.krOfTriple` | `def` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L2472`](Arxiv240213544.lean#L2472) |
| `Arxiv240213544.headRepJ` | `def` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L2490`](Arxiv240213544.lean#L2490) |
| `Arxiv240213544.yangianCat` | `def` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L2630`](Arxiv240213544.lean#L2630) |
| `Arxiv240213544.yangianGen` | `def` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L2637`](Arxiv240213544.lean#L2637) |
| `Arxiv240213544.yangianPBW` | `def` | Proposition 4.3 | [`Arxiv240213544.lean#L3092`](Arxiv240213544.lean#L3092) |
| `Arxiv240213544.DeformSpec` | `structure` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L3150`](Arxiv240213544.lean#L3150) |
| `Arxiv240213544.DeformSpec` | `def` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L3161`](Arxiv240213544.lean#L3161) |
| `Arxiv240213544.DeformSpec` | `def` | Section 4.2 (Kirillov-Reshetikhin PBW-theory) | [`Arxiv240213544.lean#L3169`](Arxiv240213544.lean#L3169) |
| `Arxiv240213544.deformRmat` | `def` | Section 4.3 (Formal spectral deformations) | [`Arxiv240213544.lean#L3320`](Arxiv240213544.lean#L3320) |
| `Arxiv240213544.yangianDeform` | `def` | Theorem 4.5(1) | [`Arxiv240213544.lean#L3455`](Arxiv240213544.lean#L3455) |
| `Arxiv240213544.canonSpec1` | `def` | Section 5.2 (Rank-one and rank-two deformations) | [`Arxiv240213544.lean#L4530`](Arxiv240213544.lean#L4530) |
| `Arxiv240213544.scaleKGroup` | `def` | Section 5.2 (Rank-one and rank-two deformations) | [`Arxiv240213544.lean#L4585`](Arxiv240213544.lean#L4585) |
| `Arxiv240213544.canonSpec2` | `def` | Section 5.2 (Rank-one and rank-two deformations) | [`Arxiv240213544.lean#L4590`](Arxiv240213544.lean#L4590) |
| `Arxiv240213544.mkSpec3` | `def` | Sections 1.2, 6, and 8 (Rank-three specifications and resonance walls) | [`Arxiv240213544.lean#L4777`](Arxiv240213544.lean#L4777) |
| `Arxiv240213544.m121MinExp` | `def` | Sections 1.2, 6, and 8 (Rank-three specifications and resonance walls) | [`Arxiv240213544.lean#L4781`](Arxiv240213544.lean#L4781) |
| `Arxiv240213544.resonantSpec3` | `def` | Sections 1.2, 6, and 8 (Rank-three specifications and resonance walls) | [`Arxiv240213544.lean#L5223`](Arxiv240213544.lean#L5223) |
| `Arxiv240213544.nonuniformSpec3` | `def` | Sections 1.2, 6, and 8 (Rank-three specifications and resonance walls) | [`Arxiv240213544.lean#L5227`](Arxiv240213544.lean#L5227) |
| `Arxiv240213544.remark327Spec` | `def` | Sections 1.2, 6, and 8 (Rank-three specifications and resonance walls) | [`Arxiv240213544.lean#L5245`](Arxiv240213544.lean#L5245) |
| `Arxiv240213544.wallSpec3` | `def` | Sections 1.2, 6, and 8 (Rank-three specifications and resonance walls) | [`Arxiv240213544.lean#L5256`](Arxiv240213544.lean#L5256) |

## Exported Theorems (24)

| Theorem | Paper | Location |
| :--- | :--- | :--- |
| `Arxiv240213544.strong_assoc_implies_assoc` | Proposition 2.1(1) | [`Arxiv240213544.lean#L526`](Arxiv240213544.lean#L526) |
| `Arxiv240213544.yangianCoalgebra_laws` | Section 4.1 | [`Arxiv240213544.lean#L1208`](Arxiv240213544.lean#L1208) |
| `Arxiv240213544.yangianCat_isMonoidalSerreSubcat` | Proposition 4.3 | [`Arxiv240213544.lean#L2982`](Arxiv240213544.lean#L2982) |
| `Arxiv240213544.yangianPBW_laws` | Proposition 4.3 | [`Arxiv240213544.lean#L3077`](Arxiv240213544.lean#L3077) |
| `Arxiv240213544.deformRmat_laws` | Proposition 4.1 and Theorem 4.2 | [`Arxiv240213544.lean#L3301`](Arxiv240213544.lean#L3301) |
| `Arxiv240213544.yangianDeform_laws` | Theorem 4.5(1) | [`Arxiv240213544.lean#L3435`](Arxiv240213544.lean#L3435) |
| `Arxiv240213544.yangianDeform_duality` | Theorem 1.5 | [`Arxiv240213544.lean#L4277`](Arxiv240213544.lean#L4277) |
| `Arxiv240213544.yangianDeform_isNormal` | Theorem 4.5(3) | [`Arxiv240213544.lean#L4381`](Arxiv240213544.lean#L4381) |
| `Arxiv240213544.yangianDeform_existsUnique_product` | Proposition 2.1(2) and Theorem 4.5(3) | [`Arxiv240213544.lean#L4499`](Arxiv240213544.lean#L4499) |
| `Arxiv240213544.rank1_all_conjectures_hold` | Theorem 1.6(1) | [`Arxiv240213544.lean#L4536`](Arxiv240213544.lean#L4536) |
| `Arxiv240213544.rank2_deformation_rigidity` | Theorem 1.6(2) | [`Arxiv240213544.lean#L4600`](Arxiv240213544.lean#L4600) |
| `Arxiv240213544.mkSpec3_laws` | Definition 4.4 and Section 4.3 | [`Arxiv240213544.lean#L4770`](Arxiv240213544.lean#L4770) |
| `Arxiv240213544.remark327Spec_laws` | Section 6.3 | [`Arxiv240213544.lean#L5239`](Arxiv240213544.lean#L5239) |
| `Arxiv240213544.wallSpec3_laws` | Section 8.1 | [`Arxiv240213544.lean#L5251`](Arxiv240213544.lean#L5251) |
| `Arxiv240213544.qClass_m121_universal` | Theorem 1.1 | [`Arxiv240213544.lean#L5382`](Arxiv240213544.lean#L5382) |
| `Arxiv240213544.remark_3_27_negative` | Theorem 1.2 | [`Arxiv240213544.lean#L5520`](Arxiv240213544.lean#L5520) |
| `Arxiv240213544.associativity_valuation_obstruction` | Theorem 1.3 | [`Arxiv240213544.lean#L6094`](Arxiv240213544.lean#L6094) |
| `Arxiv240213544.not_associativity_resonant` | Theorem 1.3(1) | [`Arxiv240213544.lean#L6141`](Arxiv240213544.lean#L6141) |
| `Arxiv240213544.not_strong_associativity_resonant` | Theorem 1.3(1) | [`Arxiv240213544.lean#L6148`](Arxiv240213544.lean#L6148) |
| `Arxiv240213544.not_associativity_nonuniform` | Theorem 1.3(2) | [`Arxiv240213544.lean#L6156`](Arxiv240213544.lean#L6156) |
| `Arxiv240213544.not_strong_associativity_nonuniform` | Theorem 1.3(2) | [`Arxiv240213544.lean#L6165`](Arxiv240213544.lean#L6165) |
| `Arxiv240213544.qClass_m122_higher_wall` | Theorem 1.4 | [`Arxiv240213544.lean#L7340`](Arxiv240213544.lean#L7340) |
| `Arxiv240213544.not_associativity_higher_wall` | Theorem 1.4 | [`Arxiv240213544.lean#L7359`](Arxiv240213544.lean#L7359) |
| `Arxiv240213544.not_strong_associativity_higher_wall` | Theorem 1.4 | [`Arxiv240213544.lean#L7449`](Arxiv240213544.lean#L7449) |

## Building and Verification

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects
`leanprover/lean4:v4.35.0-rc2` from [`lean-toolchain`](lean-toolchain), paired with Mathlib
`v4.35.0-rc2`):

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
ruby test/validate_formalization_test.rb
./scripts/verify-comparator.sh
```

The metadata follows the Palomar Registry `v0.4` specification
(<https://submit.palomar-registry.org/>).

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)).
