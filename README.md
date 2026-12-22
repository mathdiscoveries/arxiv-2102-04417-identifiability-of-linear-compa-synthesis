# Exact range of local identifiability loss after removing the sole leak from strongly connected, generically locally identifiable linear compartmental models with one separate output

Pure-kernel Lean 4.35 + Mathlib formalization proving **5 of 5** compared theorems in `comparator.json` unconditionally (zero `sorry` in `Solution.lean` and the proved library, zero `native_decide`, zero external Lean barriers, standard axioms `{propext, Classical.choice, Quot.sound}` only; `Challenge.lean` intentionally holds the 5 Palomar Comparator `sorry` placeholders).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/arxiv-2102-04417-identifiability-of-linear-compa-synthesis
- **Repository:** https://github.com/mathdiscoveries/arxiv-2102-04417-identifiability-of-linear-compa-synthesis
- **License:** Apache-2.0

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Formalized Results (`LeakRemovalRange`)

Consider a finite, loopless, strongly connected linear compartmental model on $n \ge 1$ vertices with $m \ge 1$ inputs $I$, one output $O$, one leak $\ell$, simple directed edge set $E$ (no parallel edges), and $p = |E| + 1$ independent rate parameters ($|E|$ edge rates and one leak rate $h$). Let $F$ be the polynomial coefficient map listing all rate-nonconstant coefficients of the uncancelled characteristic denominator $D(z) = \det(zI - A)$ and input-output numerators $N_i(z) = e_O^T \operatorname{adj}(zI - A) e_i$ ($i \in I$), with excess $s = \#F - p$. Assuming the parent model is generically locally identifiable (full generic parent column rank $\operatorname{rank} J_F = p$, which ensures $\#F \ge p$ so natural subtraction matches the signed difference $\#F - p$ and guarantees at least one nonzero full-column $p \times p$ minor so the largest exponent $\nu$ is finite), let $G$ be the leakless map ($h = 0$), let $d = |E| - \operatorname{rank} J_G$ be the leak-removal defect, and let $\nu$ be the largest integer such that $h^\nu$ divides every $p \times p$ minor of $J_F$ in $\mathbb{Q}[k, h]$.

### Compared Theorems (5 of 5)

1. **`universal_bounds_and_leak_multiplicity`** — Universal bounds $d \le \nu$, $\max(0, m - 1 - s) \le d$, and $d \le m - \mathbf{1}_{O \in I}$; open-dense maximum-rank loci on the strictly positive rate orthants; and local real-analytic charts showing that the leakless fiber at every generic positive edge-rate point is cut out by $|E| - d$ coordinates (local fiber dimension $d$).
2. **`witness_family_exact_invariants`** — For every $m \ge 1$, version $A$ or $B$, subdivision length $q \ge 0$, optional-edge omission subset `omitOpt` of size $t$, and cross-edge omission subset `skipCross` of size $c$, the explicit $(2m + 2 + q)$-vertex model `witnessModel m hm ver q omitOpt skipCross` is valid (inputs $\{U, W_2, \ldots, W_m\}$, separate output $O$, sole leak at $U$), generically locally identifiable, and satisfies $s = mq + t + c$ and $\nu = d = m - t$ (version $A$) or $\nu = d = m - 1 - t$ (version $B$).
3. **`exact_defect_range_classification`** — For every $m \ge 1$, $s \ge 0$, and $d \ge 0$, a strongly connected generically locally identifiable linear compartmental model with $m$ inputs, separate output ($O \notin I$), one leak, excess $s$, and defect $d$ exists if and only if $\max(0, m - 1 - s) \le d \le m$; every integer in this range is realized with $\nu = d$ and the sole leak at an input.
4. **`square_dichotomy_and_six_vertex_pair`** — Every strongly connected generically locally identifiable square ($s = 0$) model with $m \ge 1$ inputs and separate output has $d \in \{m - 1, m\}$; both values occur on $2m + 2$ vertices with identical input, output, and leak data differing by replacing the single edge $V_1 \to O$ with $O \to U$; at $m = 2$, both 6-vertex parents have $p = 15$ rates and $14$ surviving edge rates with leakless generic ranks $13$ (version $B$) and $12$ (version $A$).
5. **`square_local_real_analytic_normal_form`** — For every strongly connected generically locally identifiable square ($s = 0$) model with $\nu = d$, on an open dense subset of the strictly positive leak hyperplane ($k > 0$, $h = 0$), centered real-analytic local coordinate charts put $F$ in the normal form $(x, \tau, y) \mapsto (x, \tau, \tau y)$ on $\mathbb{R}^{p - 1 - d} \times \mathbb{R} \times \mathbb{R}^d$ with $\{\tau = 0\}$ coinciding locally with $\{h = 0\}$.

In addition, `LeakRemovalRange/IndependentY.lean` formalizes the intermediate independent-$Y$ coordinate system, exact block-diagonal Jacobian factorization with determinant $(-1)^m h^k \prod_{i \in \text{opt}} (r_i / a)$, augmented-differential basis identification, and generic local real-analytic recovery at $(h = 0, Y = 0)$.

## Prior Work and Antecedents

- **Patrick Chan, Katherine Johnston, Anne Shiu, Aleksandra Sobieska, and Clare Spinner**, *"Identifiability of Linear Compartmental Models: The Impact of Removing Leaks and Edges"* (`arxiv:2102.04417`) — Background source (arXiv:2102.04417v2, p. 7): restates Gross, Harrington, Meshkat, and Shiu's Conjecture 4.5 as Conjecture 2.15 (Remove leak) and proves it equivalent, for square-Jacobian single-input single-output models with one leak, to the leak rate not dividing the singular-locus equation (Theorem 3.8).
- **Elizabeth Gross, Heather A. Harrington, Nicolette Meshkat, and Anne Shiu** (2019), *"Linear compartmental models: input-output equations and operations that preserve identifiability"* (`arxiv:1808.00335`) — Background source (arXiv:1808.00335v2 / SIAM J. Appl. Math. 2019): poses Conjecture 4.5 asserting that removing a single leak from a strongly connected generically locally identifiable linear compartmental model preserves generic local identifiability.
- **Natali Gogishvili** (2024), *"Database for identifiability properties of linear compartmental models"* (`arxiv:2406.16132`) — Background source (arXiv:2406.16132v1, 2024, Section 5): disproves Conjecture 4.5 / Conjecture 2.15 via five minimal 3-compartment, 2-input counterexamples; the present result credits that refutation and establishes the exact general defect-range classification [max(0, m - 1 - s), m].
- **Seth Gerberding, Nida Obatake, and Anne Shiu**, *"Identifiability of Linear Compartmental Models: The Effect of Moving Inputs, Outputs, and Leaks"* (`arXiv:1910.13549`) — Background: families of models in which leak removal preserves identifiability.
- **Cashous Bortner, Elizabeth Gross, Nicolette Meshkat, Anne Shiu, and Seth Sullivant** (2022), *"Identifiability of linear compartmental tree models and a general formula for input-output equations"* (`arxiv:2106.08487`) — Background source (arXiv:2106.08487v2): Corollary 3.4 counts the non-constant input-output coefficients of a strongly connected model with one input and one output; with one leak this is the case m = 1 of the slot count used here.
- *"Identifiable paths and cycles in linear compartmental models"* (`arXiv:2010.07203`) — Background prior-work reference surfaced in litsearch.
- *"Structural Identifiability of Compartmental Models: Recent Progress and Future Directions"* (`arXiv:2507.04496`) — Background survey surfaced in litsearch.

## Repository Layout and Verification

- `Challenge.lean` — Palomar challenge specification containing all 40 project-local definitions and the 5 compared theorem statements (with intentional `sorry` placeholders for Palomar Comparator).
- `Solution.lean` — Re-exports the proved library `LeakRemovalRange`.
- `LeakRemovalRange/Defs.lean` — Core compartmental model, polynomial map, generic rank, defect, leak multiplicity, analytic chart, and witness-family definitions matching `Challenge.lean`.
- `LeakRemovalRange/PolyAnalysis.lean`, `GenericRank.lean`, `ConstantRank.lean`, `Laplacian.lean` — Multivariate polynomial nonvanishing on open orthants, generic rank, real-analytic constant-rank fiber theorem, and strongly connected Laplacian adjugate / Perron–Frobenius lemmas.
- `LeakRemovalRange/Bounds.lean`, `UpperBound.lean`, `Universal.lean` — Proofs of $d \le \nu$, $d \ge \max(0, m - 1 - s)$, and $d \le m - \mathbf{1}_{O \in I}$ (proving `universal_bounds_and_leak_multiplicity`).
- `LeakRemovalRange/WitnessGraph.lean`, `WitnessSlots.lean`, `WitnessSymmetry.lean`, `WitJacEngine.lean`, `WitnessJacobian.lean`, `Witness.lean` — Strong connectivity, slot count $s = mq + t + c$, leakless conjugation symmetries, and full-rank minor calculation for the witness family (proving `witness_family_exact_invariants`).
- `LeakRemovalRange/ExactRange.lean`, `SquarePair.lean`, `NormalForm.lean` — Exact interval classification, square dichotomy and 6-vertex edge-swap pair, and local real-analytic normal form $(x, \tau, \tau y)$.
- `LeakRemovalRange/IndependentY.lean` — Independent-$Y$ intermediate coordinate map, exact coordinate-change Jacobian factorization and determinant, basis identification with the witness Jacobian, and generic local real-analytic recovery.
- `LeakRemovalRange/Sanity.lean` — 5 canonical hypothesis-satisfiability witnesses (one per compared theorem) and 31 positive + 39 negative tests covering all 40 project-local specification definitions.
- `LeakRemovalRange/Verify.lean` — `#print axioms` verification for 330 explicitly listed declarations in the `LeakRemovalRange` library (all 5 compared theorems plus 325 supporting theorems).
- `comparator.json` — Palomar Comparator manifest listing the 5 compared theorems and permitted axioms.

Build and check locally with Lean 4.35.0:

```bash
lake build LeakRemovalRange Solution LeakRemovalRange.Verify LeakRemovalRange.Sanity
```

Local Lean 4 kernel checks and statement-fidelity metadata are recorded in `LeakRemovalRange/receipt.json` and `LeakRemovalRange/fidelity.json`. Independent Palomar Comparator verification and automated editorial review run in the Palomar submission pipeline after submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
