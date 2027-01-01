module

public import SymPlGH.Paper.Section15TransferWireLemma
public import SymPlGH.Paper.Section15DualsPrinted
public import SymPlGH.Paper.Section15StepsLiftsThreeYB
public import SymPlGH.Paper.Section15StepsNumberingsLemmaFull
public import SymPlGH.Paper.Section15RootsPresentation
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell

/-!
# Lemmas 15.36, 15.38, 15.49 and 15.60 at the cells

Every cyclic datum of finite type is presented, with the same weighted matrix, over a field with a conjugation and the
square roots (`exists_rootsPresentation`). At that presentation, at every support pair, every charged support datum
`S` and every cell, the matrices of the shores, the two transfers of the banks, the conjugation, the square roots and
the fine code data are those of the cell, and the following hold.

* `lemma_15_36_full`: **Lemma 15.36** ((7e) the transfer wire), for the fine classes of rows and of columns;
* `lemma_15_38_full`: **Lemma 15.38** ((7g) Strings), with the duals clause;
* `lemma_15_49_full`: **Lemma 15.49** ((10e)), the lifts at all places are a symmetric calculus;
* `lemma_15_60_full`: **Lemma 15.60** ((11e) Numberings), with the contractions at one number of Lemma 15.42.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.Section15
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **Lemma 15.36 ((7e) the transfer wire)** at the cells: every cyclic datum of finite type is presented, with the
same weighted matrix, over a field with a conjugation and the square roots, with finite raw type; at that
presentation, at every support pair, every charged support datum `S`, every cell (its matrices of the shores, the
transfer of the banks, the conjugation and the square roots), with `N + 1` numbers on the lists and the place at the
number `r`, the eight clauses of Lemma 15.36 hold for the fine classes of rows (`lemma_15_36`) and for the fine
classes of columns (`lemma_15_36_columns`). -/
theorem lemma_15_36_full {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} [NeZero period] (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D' period))
        [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
        (S : ChargedSupportInputs D' period pair) (cell : RNatCell S C' finite') (N : ℕ) (r : Fin (N + 1)),
        type_of% (lemma_15_36_core cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive N r) ∧
        type_of% (lemma_15_36_columns cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive N r) := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  exact ⟨P', R', D', C', finite', roots', rep, fun pair _ _ S cell N r =>
    ⟨lemma_15_36_core cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive N r,
      lemma_15_36_columns cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive N r⟩⟩

/-- **Lemma 15.38 ((7g) Strings)** at the cells: every cyclic datum of finite type is presented, with the same
weighted matrix, over a field with a conjugation and the square roots, with finite raw type; at that presentation, at
every support pair, every charged support datum `S` and every cell, for `N + 1` numbers and a number `r`, the passages
of the fine classes of rows through the strings returning to the place have clauses (i) to (iii), the junction at the
place, the seeds and the host, and every product of strings returning to the place and of their duals is a wire of
Lemma 15.31 with the product of the seeds as its nonzero transparent vector (`lemma_15_38_printed`). -/
theorem lemma_15_38_full {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} [NeZero period] (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D' period))
        [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
        (S : ChargedSupportInputs D' period pair) (cell : RNatCell S C' finite') (N : ℕ) (r : Fin (N + 1)),
        type_of% (lemma_15_38_printed_core cell.M cell.lxfer cell.xfer cell.roots cell.conj cell.keep cell.positive
          cell.d N r) := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  exact ⟨P', R', D', C', finite', roots', rep, fun pair _ _ S cell N r =>
    lemma_15_38_printed_core cell.M cell.lxfer cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d N r⟩

/-- **Lemma 15.38 ((7g) Strings).** The printed statement: `lemma_15_38_full`. -/
alias lemma_15_38_printed := lemma_15_38_full

/-- **Lemma 15.49 ((10e))** at the cells: every cyclic datum of finite type is presented, with the same weighted
matrix, over a field with a conjugation and the square roots, with finite raw type; at that presentation, at every
support pair, every charged support datum `S` and every cell, with lists of `N + 1` numbers of any sorts, at the
passages of Lemma 15.39, the lifts of the objects of grade zero at all places, with the lifted maps and the passages
`c_{X,Y}`, are a symmetric calculus of bimodules over the list algebra (`Corner.bothSides_symmetricCalculus`: the
passages are unitary, inverse to the opposite passages, natural in both arguments, satisfy the Yang–Baxter relation
with the strings and any three of them the Yang–Baxter relation, and every family of lifts at places is a symmetric
calculus with these passages). -/
theorem lemma_15_49_full {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} [NeZero period] (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D' period))
        [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
        (S : ChargedSupportInputs D' period pair) (cell : RNatCell S C' finite') (N : ℕ) (sort : Fin (N + 1) → Bool),
        type_of% (Corner.bothSides_symmetricCalculus (N := N) (sort := sort) cell.M cell.lxfer cell.xfer cell.roots
          cell.conj cell.keep cell.positive cell.d) := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  exact ⟨P', R', D', C', finite', roots', rep, fun pair _ _ S cell N sort =>
    Corner.bothSides_symmetricCalculus (N := N) (sort := sort) cell.M cell.lxfer cell.xfer cell.roots cell.conj
      cell.keep cell.positive cell.d⟩

/-- **Lemma 15.49 ((10e) Naturality and the Yang–Baxter relation).** The printed statement: `lemma_15_49_full`. -/
alias Corner.bothSides_naturality_yb := lemma_15_49_full

/-- **Lemma 15.60 ((11e) Numberings)** with the contractions at one number discharged: at the matrices of the shores
with both transfers of the banks, a conjugation and the square roots, for every slot resolution of lists of `n + 2`
numbers, with as many numbers as points, and every bundle datum, `numberings_lemma_full_statement` (the restriction
of every statement of Steps 7 to 11 to the numberings, the place projections orthogonal with the sum `1`, and
`𝒩 ⊗ X = ⊕_c X^♮_c`) holds, and the restrictions of (L1), (L2), (15.liftsymm) and (15.liftyb) hold, at the passages of
Lemma 15.39, the contractions at one number passing the fine classes of rows and of columns by Lemma 15.42
(`Corner.bothSides_capConcat_rows`, `Corner.bothSides_capConcat_cols`). -/
theorem lemma_15_60_full {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
    {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
    {n : ℕ} (sort : Fin (n + 2) → Bool) {k : ℕ}
    (R : (shoreFamily M).SlotResolution sort k) {pc₀ : (shoreFamily M).Tup bundleSort → ℂ}
    {hpc₀ : IsPlace M bundleSort pc₀}
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc₀)
    (full : Fintype.card (shoreFamily M).Pt = n + 2) :
    type_of% (numberings_lemma_full'_core M lxfer xfer roots conj keep positive d
      (Corner.bothSides_capConcat_rows M xfer roots conj keep positive)
      (Corner.bothSides_capConcat_cols M xfer roots conj keep positive) sort R B full) :=
  numberings_lemma_full'_core M lxfer xfer roots conj keep positive d
    (Corner.bothSides_capConcat_rows M xfer roots conj keep positive)
    (Corner.bothSides_capConcat_cols M xfer roots conj keep positive) sort R B full

/-- **Lemma 15.60 ((11e) Numberings).** The printed statement: `lemma_15_60_full`. -/
alias numberings_lemma_full' := lemma_15_60_full

end SymPlGH.Paper.Section15Steps
