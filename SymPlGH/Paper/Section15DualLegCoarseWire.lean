module

public import SymPlGH.Paper.Section15BundlesLabelsActCoarse

/-!
# Lemma 15.17(a), `J′`: the wire `V Vᵛ` of the action of the bundle of `J′`, and its coarse passages

The action of the bundle of `J′` acts on the doubled wire read as the string of legs `V Vᵛ` (Lemma 15.17(a),
`J′`; Lemma 15.68 with the two legs in the other order). This file collects the maps of carriers on that string that
the naturality of the action is assembled from, in the order of the letters `V Vᵛ`:

* `appTF`: the juxtaposition `V ⊗ Vᵛ → V Vᵛ`, natural for the coarse codes (`appTF_hom`);
* `onesCutM`: the counit of `𝒪` beside `V`, `e_g ⊗ v ↦ v`, a map of carriers from `M = 𝒪 ⊗ V` to `V`
  (`onesCutM_hom`);
* `doubledLegEquivTF`: the doubled wire `Fin q × Fin q` as the string `V Vᵛ`, and the naturality on the doubled wire
  from that on the string (`passReaderNatural_doubledLegTF`).

Paper: Lemma 15.17(a); Lemma 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Wire

variable {q : ℕ}

/-- The juxtaposition `V ⊗ Vᵛ → V Vᵛ`. -/
def appTF : Matrix (strType q [true, false]) (strType q [true] × strType q [false]) ℂ :=
  appendMat (q := q) [true] [false]

theorem appTF_mul_apply {X : Type} [Fintype X] (A : Matrix (strType q [true] × strType q [false]) X ℂ)
    (o : strType q [true, false]) (x : X) : (appTF (q := q) * A) o x = A ((o.1, ()), (o.2.1, ())) x :=
  appendMat_mul_apply [true] [false] A o x

theorem mul_appTF_adj_apply {X L : Type} [Fintype X] [Fintype L] [DecidableEq L]
    (A : Matrix X (L × (strType q [true] × strType q [false])) ℂ) (x : X) (l : L) (y : strType q [true, false]) :
    (A * ((1 : Matrix L L ℂ) ⊗ₖ (appTF (q := q))ᴴ)) x (l, y) = A x (l, ((y.1, ()), (y.2.1, ()))) :=
  mul_one_kron_appendAdj_apply [true] [false] A x l y

variable (q) in
/-- The doubled wire `Fin q × Fin q` as the string of legs `V Vᵛ`. -/
def doubledLegEquivTF : Fin q × Fin q ≃ strType q [true, false] where
  toFun p := (p.1, (p.2, ()))
  invFun p := (p.1, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **An action natural on the string `V Vᵛ` is natural on the doubled wire** `Fin q × Fin q`. -/
theorem passReaderNatural_doubledLegTF {U Z : Type} [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z]
    {pass : Matrix (strType q [true, false] × U) (U × strType q [true, false]) ℂ} {line : Matrix (Z × U) (U × Z) ℂ}
    {υ : Matrix (Fin q × Fin q) (Z × (Fin q × Fin q)) ℂ}
    (h : SymPlGH.Even.Record.PassReaderNatural pass line
      (placeSlice (υ.submatrix (doubledLegEquivTF q).symm (Prod.map id (doubledLegEquivTF q).symm)))) :
    SymPlGH.Even.Record.PassReaderNatural (reindexCarrierPassage (doubledLegEquivTF q) pass) line (placeSlice υ) := by
  have h' := SymPlGH.Evaluation.Odd.Codes.PassReaderNatural.reindex_letter h (doubledLegEquivTF q)
  convert h' using 1
  funext x
  ext i j
  simp only [placeSlice, Matrix.submatrix_apply, Prod.map_apply, id, Equiv.symm_apply_apply]

end Wire

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **The juxtaposition `V ⊗ Vᵛ → V Vᵛ` is natural for the coarse codes.** -/
theorem appTF_hom :
    CodeFamily.Carrier.Hom (((shoreKindCharts M).strCarrier [true]).tensor ((shoreKindCharts M).strCarrier [false]))
      ((shoreKindCharts M).strCarrier [true, false]) (appTF (q := q)) :=
  appendMat_hom (shoreKindCharts M) [true] [false]

/-- **The counit of `𝒪` beside `V`**: `e_g ⊗ v ↦ v`. -/
def onesCutM : Matrix (strType q [true]) (G × strType q [true]) ℂ :=
  CodeFamily.Carrier.leftUnitorMat (strType q [true]) *
    (CodeFamily.Carrier.onesRow G ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ))

theorem onesCutM_apply (y : strType q [true]) (h : G × strType q [true]) :
    onesCutM M y h = if h.2 = y then 1 else 0 := by
  obtain ⟨g, v⟩ := h
  simp [onesCutM, Matrix.mul_apply, CodeFamily.Carrier.leftUnitorMat, CodeFamily.Carrier.onesRow,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  split_ifs <;> simp

/-- **The counit of `𝒪` beside `V` is a map of carriers**, from `M = 𝒪 ⊗ V` to `V`. -/
theorem onesCutM_hom :
    CodeFamily.Carrier.Hom (legMCarrier M bundleSort) ((shoreKindCharts M).strCarrier [true]) (onesCutM M) := by
  have h := ((CodeFamily.Carrier.hom_counit (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort)
    (tupCarrier_rowUnit bundleSort)).kron (CodeFamily.Carrier.Hom.id ((shoreKindCharts M).strCarrier [true]))).comp
    (CodeFamily.Carrier.hom_unitor ((shoreKindCharts M).strCarrier [true]))
  exact h

end Shore

end SymPlGH.Paper.Section15Steps
