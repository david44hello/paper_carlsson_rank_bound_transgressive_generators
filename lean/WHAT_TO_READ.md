# What to Read: Guide to the Lean 4 Formalization

Theorem numbers in this guide refer to version 1 of the paper.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## File map

- `CarlssonOddPrime/Defs.lean`: shared definitions used by all compared statements — base-`p` digit sums (`digitSum`, `digitExcessSum`), ceiling division (`ceilDiv`), joint layer sum (`jointLayerSum`), quadratic run helper (`quadBound`), truncated polynomial algebra modules (`TruncatedPolyModule`, `radPow`, `radAnn`, `dual`, `subspacePow`), discrete box down-sets and the Beelen--Datta shadow hypothesis (`IsBoxDownSet`, `BeelenDattaShadowHyp`), supercommutative filtered graded algebras (`FilteredGradedAlgebra`, `evenWtOne`, `oddWt`, `EvenPowPStable`, `genSubalgebra`, `excessWeight`), bounded `ℤ`-graded cyclic complexes (`CyclicComplex`, `cyclicNormOp`, `NormHomotopyData`), and graded exterior-algebra modules (`ExteriorGradedModule`, `eulerChar`, `IsAcyclic`, `IsFreeOverExterior`).
- `CarlssonOddPrime/Witness.lean`: compiled non-vacuous instances over `ZMod 3` of every core structure in `Defs.lean`, verifying simultaneous satisfiability of all structure fields on nontrivial finite-dimensional examples:
  1. `truncatedPolyWitness` on `(Fin 5 → ZMod 3)` (`J^2 V ≠ 0`, `J^3 V = 0`);
  2. `cyclicComplexWitness` and `normHomotopyWitness` on `(Fin 5 → ZMod 3)` combining a full length-3 Jordan block with a paired acyclic length-2 summand satisfying `B d + d B = 1 + N_X(H)`;
  3. `DualNum3.filteredGradedAlgebraWitness` on `𝔽_3[e]/(e^2)` (`deg e = 1`) satisfying `EvenPowPStable`;
  4. `exteriorGradedModuleWitness` on `ZMod 3 × ZMod 3` over `Λ(𝔽_3)` with `IsAcyclic` on every nonzero scalar.
- `CarlssonOddPrime/UniformThresholds.lean`: Theorems 4.6, 10.3, and 10.4 (splitting strict gap and rigidity below `3 · 2^{h-1}`, quadratic local-to-global bounds, and finitely supported run vanishing).
- `CarlssonOddPrime/CyclicNorm.lean`: Corollary 7.4 and Proposition 7.5 (Fitting decomposition, nilpotent shift inversion on graded subspaces, degreewise homology-to-norm-homology bound `dim H^j(M) ≤ p · dim H^j(X^{p-1} M)`, exactness equivalence, and explicit contracting homotopies on all short Jordan-block subquotients `1 ≤ a < p`).
- `CarlssonOddPrime/ExteriorFreeness.lean`: Theorem 7.1 (Euler characteristic parity cancellation, Zariski-open rank-one acyclicity lifting over algebraically closed fields, and induction on exterior rank to construct a graded free basis).
- `CarlssonOddPrime/DigitShadow.lean`: Lemma 5.5 sharpness witness, Theorem 5.6 closed-form binomial identity and `(6^{1/3} - η) p^{4/3}` threshold, and Theorem 5.7 layer-dimension criterion, radical-killing induction, simultaneous norm-weight counting contradiction, and `(1 - η) p^{3/2}` threshold.
- `CarlssonOddPrime/RadicalDepth.lean`: generic greedy basis lemma, associated-graded lexicographic down-set decomposition for arbitrary finite-dimensional truncated polynomial modules, Corollary 4.2 via strict concavity of `Real.log`, full Lemma 5.5 via base-`p` multi-block down-set merging from `BeelenDattaShadowHyp`, contragredient annihilator duality `dim (J^r V^∨) = dim V - dim (0 :_V J^r)`, and Theorem 4.3 penultimate-degree Loewy criteria.
- `CarlssonOddPrime/FiltrationWeight.lean`: adapted odd filtration basis, even weight-1 basis, length-then-lexicographic monomial reduction under `EvenPowPStable`, greedy retained down-set basis, Theorem 5.4 (excess weight bound, Betti bound, and dual radical-layer criterion), Theorem 4.4, and Corollary 5.2.
- `CarlssonOddPrime/Paper/Statements.lean`: the 14 exported paper statements in `CarlssonOddPrime.Paper`, including the end-to-end proof of Theorem 5.6 combining Lemma 5.5, Theorem 5.4, and the digit-sum identities.
- `RegistryChallenge.lean`, `RegistrySolution.lean`, and `comparator.json`: Comparator challenge/solution pair verifying that all 14 declarations in `CarlssonOddPrime.Paper` are proved without `sorry` and with identical types.
- `PrintAxioms.lean`: displays the type and axiom dependencies of all 14 compared theorems and 4 compiled witnesses.
- `CLAIM_MAP.tsv`: full 34-row mapping of all 29 numbered theorems plus Corollary 4.2, Corollary 5.2, Lemma 5.5, Corollary 7.4, and Proposition 7.5 in version 1 of the paper.

## Verification checks

This release passed the following automated checks on Lean `v4.37.1`:
1. **Lean 4 kernel build (`lake build CarlssonOddPrime RegistrySolution`):** compiled all modules with zero errors, zero warnings, zero `sorry`, and zero custom axioms.
2. **Axiom inspection (`lake env lean PrintAxioms.lean`):** confirmed that all 14 compared theorems and 4 non-vacuous witnesses depend only on Lean's three standard axioms.
3. **Comparator (`lake --no-cache comparator` with bundled `nanoda`):** verified that `RegistrySolution` matches `RegistryChallenge` on all 14 listed theorems with permitted standard axioms only.
4. **Standalone `nanoda` (`nanoda_bin 0.4.32`):** independently re-checked the exported environment alongside Comparator.
