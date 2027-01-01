module

public import SymPlGH.Paper.Section15StepsLiftsContraction
public import SymPlGH.Paper.Section15StepsBothSidesRowsContraction

/-!
# Lemma 15.42 (8a) for the dual leg: the contraction with the cap of `V Vᵛ` in the middle

At the charts `K′ = dualLegCharts M` the leg is `Vᵛ` and its dual is `V`, so the contraction `ε_{S,S'}` of the charts
`K′`, from `(S Vᵛ′)^c ⊗ (V′ S')^c` to `(S S')^c`, is, in the letters of the shore, the contraction of
`(S V)^c ⊗ (Vᵛ S')^c` with the cap of `V Vᵛ` on the two letters in the middle. This file states it for any wires `K` of
Part D, in the letters of the shore.

* `append_cap_junctionK'`, `capJunctionK'`, `capCoreK'`: the string `S V Vᵛ S'` and the cap on its two middle letters,
  with lists and on the strings themselves;
* `capConcatToK'`: the contraction `ε′_{S,S'} : (S V)^c ⊗ (Vᵛ S')^c → (S S')^c`;
* `CapConcatPassesK'`: (8a) for this contraction and a family of passages.

Paper: Lemma 15.42; Lemma 15.17(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

theorem append_cap_junctionK' (S S' : List Bool) :
    (S ++ [true]) ++ (false :: S') = S ++ (true :: false :: S') := by
  simp

/-- The two middle letters `V Vᵛ` of `S V Vᵛ S'`, read off its last part. -/
def capLettersK' {q : ℕ} (S' : List Bool) : strType q (true :: false :: S') ≃ Fin q × (Fin q × strType q S') :=
  Equiv.refl _

section Strings

variable {q : ℕ}

/-- **The cap of `V Vᵛ` on the two letters in the middle of `S V Vᵛ S'`**, on the strings themselves. -/
def capCoreK' (S S' U : List Bool) (h : S ++ S' = U) :
    Matrix (strType q U) (strType q (S ++ (true :: false :: S'))) ℂ :=
  Matrix.of fun a b =>
    let z := strAppendEquiv S S' (Equiv.cast (congrArg (strType q) h.symm) a)
    let y := strAppendEquiv S (true :: false :: S') b
    if z.1 = y.1 ∧ (capLettersK' S' y.2).1 = (capLettersK' S' y.2).2.1 ∧ z.2 = (capLettersK' S' y.2).2.2 then 1 else 0

end Strings

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The cap of `V Vᵛ` on the two letters in the middle** of `S V Vᵛ S'`, onto `S S' = U`, with lists. -/
def capJunctionK' (S S' U : List Bool) (h : S ++ S' = U) :
    Matrix (G × strType q U) (G × strType q (S ++ (true :: false :: S'))) ℂ :=
  Matrix.of fun a b =>
    let z := strAppendEquiv S S' (Equiv.cast (congrArg (strType q) h.symm) a.2)
    let y := strAppendEquiv S (true :: false :: S') b.2
    if a.1 = b.1 ∧ z.1 = y.1 ∧ (capLettersK' S' y.2).1 = (capLettersK' S' y.2).2.1 ∧
        z.2 = (capLettersK' S' y.2).2.2
    then 1 else 0

/-- **The contraction at the place for the dual leg** `ε′_{S,S'} : (S V)^c ⊗ (Vᵛ S')^c → (S S')^c` (Lemma 15.42 at
the charts `K′`, in the letters of the shore): the two strings concatenated, the cap of `V Vᵛ` on the two letters in
the middle, cut to the place on the inputs and on the output; onto the string `U = S S'`. -/
def capConcatToK' (S S' U : List Bool) (h : S ++ S' = U) :
    Matrix (G × strType q U) ((G × strType q (S ++ [true])) × (G × strType q (false :: S'))) ℂ :=
  returning K sort pc U * capJunctionK' M sort S S' U h *
    strConcatTo K sort (S ++ [true]) (false :: S') (S ++ (true :: false :: S')) (append_cap_junctionK' S S') *
    (returning K sort pc (S ++ [true]) ⊗ₖ returning K sort pc (false :: S'))

/-- **(8a) for the dual leg and a family of passages**: for all nonempty strings `S`, `S'`, the contraction `ε′_{S,S'}`
commutes with the passages, `c_{S S'} (1 ⊗ ε′) = (ε′ ⊗ 1) c_{S V, Vᵛ S'}`. -/
def CapConcatPassesK' {Dw : Type} [Fintype Dw] [DecidableEq Dw]
    (c : ∀ T : List Bool, Matrix ((G × strType q T) × Dw) (Dw × (G × strType q T)) ℂ) : Prop :=
  ∀ (S S' U : List Bool) (h : S ++ S' = U), S ≠ [] → S' ≠ [] →
    PassesHostMap (c (S ++ [true])) (c (false :: S')) (c U) (capConcatToK' M K sort pc S S' U h)

theorem capJunctionK'_eq_kron (S S' U : List Bool) (h : S ++ S' = U) :
    capJunctionK' M sort S S' U h =
      (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) ⊗ₖ
        capCoreK' S S' U h := by
  ext ⟨g, a⟩ ⟨g', b⟩
  simp only [capJunctionK', capCoreK', Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply]
  by_cases hg : g = g'
  · subst hg
    simp only [true_and, if_true, one_mul]
  · simp [hg]

end SymPlGH.Paper.Section15Steps
