module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinAct
public import SymPlGH.Evaluation.Odd.Record.PinMovedNest
public import SymPlGH.Evaluation.Odd.Chains.MidTensorPre
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action with the pin moved of legs after maps of the acting words (Lemmas 15.17 and 13.25)

Lemma 15.17, Lemma 13.25 (the tensor rules of the reading).

At the cell (`RNatCell`), for an actual map `F : X' → X` and an actual map `θ` of `(Wᵛ X) W`, the pinned reading of
`θ` after `Wᵛ ◁ F ▷ W` is the pinned reading of `θ` after the reading of `F` in the middle (`cellPinMid_whisker`). So
the action with the pin moved of the legs `(Wᵛ ◁ f) ≫ r`, `(g ▷ W) ≫ l` at a coordinate `x` of the opened word is the
sum over the coordinates `x'` of the reading of `f ⊗ g` from `x` to `x'` times the action of `r`, `l` at `x'`
(`cellPinAct_legs_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY

variable {Y}

/-- The passage of the pins through `Wᵛ` is unitary on both sides. -/
theorem cellPairPassMat_wv_mul_adj : cellPairPassMat Y (cellWv Y) * (cellPairPassMat Y (cellWv Y))ᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp (cellPairPassMat_unitary' Y (cellWv Y))

set_option maxHeartbeats 2000000
/-- **The pinned reading of a map after a map in the middle** (Lemmas 15.17 and 13.25): for actual `F : X' → X` and
`θ`, the pinned reading of `(Wᵛ ◁ F ▷ W) ≫ θ` is that of `θ` after the reading of `F` carried past `Wᵛ`. -/
theorem cellPinMid_whisker {X X' : Detectors.Alpha.AWords (LObjY)} {F : X' ⟶ X} (hF : F.hom ∈ (EActY).actual)
    {θ : (cellWv Y ⊗ X) ⊗ cellW Y ⟶ cellWv Y ⊗ cellW Y} (hθ : θ.hom ∈ (EActY).actual) :
    cellPinMid Y (((cellWv Y ◁ F) ▷ cellW Y) ≫ θ) =
      cellPinMid Y θ * midNest (cellPairPassMat Y (cellWv Y)) (rhat Y F) (Fine.wordTy (YB) ((CBaseY) (cellW Y))) := by
  have hL := pairReadAll_whiskerLeft Y (show cellWireWords Y (cellWv Y) from rfl) hF
  have hm : (cellWv Y ◁ F).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hF
  have hR := pairReadAll_whiskerRight Y hm (show cellWireWords Y (cellW Y) from rfl)
  have hm2 : ((cellWv Y ◁ F) ▷ cellW Y).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hm
  have hC := pairReadAll_comp Y hm2 hθ
  ext ⟨a, y⟩ ⟨b, ⟨y₁, v⟩, y₂⟩
  simp only [cellPinMid]
  rw [hC, Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv ((Equiv.refl (oneSlotPt S)).prodCongr ((cellMidSplit Y X).trans
    (((Equiv.refl _).prodCongr (cellKeptEquiv Y X).symm).prodCongr (Equiv.refl _)))) _ _ fun k => ?_
  rcases k with ⟨k₁, k₂⟩
  obtain ⟨⟨w, z₂⟩, rfl⟩ := (cellAppendEquiv Y (cellWv Y ⊗ X) (cellW Y)).symm.surjective k₂
  obtain ⟨⟨z₁, xx⟩, rfl⟩ := (cellAppendEquiv Y (cellWv Y) X).symm.surjective w
  simp only [hR, hL, Fine.rtensorMat, midNest, Matrix.of_apply, Matrix.submatrix_apply, rhat_eq_pairReadAll,
    Equiv.coe_refl, ltensorMat_submatrix_word, Prod.map_apply, id_eq, Equiv.prodCongr_apply, Equiv.trans_apply,
    cellMidSplit, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.apply_symm_apply,
    cellPinMid]

set_option maxHeartbeats 500000
/-- **The action with the pin moved of legs after maps of the acting words** (Lemmas 15.17 and 13.25): for actual legs
`r`, `l` and actual maps `f`, `g`, the action of `(Wᵛ ◁ f) ≫ r`, `(g ▷ W) ≫ l` at the coordinate `x` of the opened word
is `Σ_x' R(f ⊗ g)_(x', x) • A_(x')`, `A` the action of `r`, `l` and `R` the reading of `f ⊗ g`. -/
theorem cellPinAct_legs_comp {X₁ X₂ X₁' X₂' : Detectors.Alpha.AWords (LObjY)} {r : cellWv Y ⊗ X₁ ⟶ cellWv Y}
    {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual) {f : X₁' ⟶ X₁}
    {g : X₂' ⟶ X₂} (hf : f.hom ∈ (EActY).actual) (hg : g.hom ∈ (EActY).actual)
    (x : openedIdx S (keptWord Y (X₁' ⊗ X₂'))) :
    cellPinAct Y ((cellWv Y ◁ f) ≫ r) ((g ▷ cellW Y) ≫ l) x =
      ∑ x', rhat Y (f ⊗ₘ g) x' x • cellPinAct Y r l x' := by
  have hθ : cellMidTheta Y ((cellWv Y ◁ f) ≫ r) ((g ▷ cellW Y) ≫ l) =
      ((cellWv Y ◁ (f ⊗ₘ g)) ▷ cellW Y) ≫ cellMidTheta Y r l :=
    Chains.midTensor_whisker_legs r l f g
  have hfg : (f ⊗ₘ g).hom ∈ (EActY).actual := Detectors.Alpha.actual_tensorHom (EActY) hf hg
  have hM := cellPinMid_whisker hfg (cellMidTheta_actual Y hr hl)
  ext y' y
  rcases x with ⟨t, v₀⟩
  simp only [cellPinAct, cellPinMat, hθ, hM]
  rw [pinMovedRead_mul_midNest _ _ cellPairPassMat_wv_mul_adj, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]

set_option maxHeartbeats 200000

end RNatCell

end SymPlGH.Evaluation.Odd.Record
