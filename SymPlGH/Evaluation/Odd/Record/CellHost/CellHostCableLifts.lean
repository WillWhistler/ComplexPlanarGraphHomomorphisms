module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTreeHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandWire
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The host cable of the cell through a word of the wire as the cable of the lifts (Lemmas 15.16 and 15.17)

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters), Lemma 15.16 (the passage of the host is the cable of the strands), Lemma 15.16.

When the passages of a word of the cell through the letters `W`, `Wᵛ` are the passages through the letters of a
detector on the word, and its projection is idempotent, the host cable through a tree of letters is the projection
followed by the passage of the detector through the word of the tree (`RNatCell.treeHostCab_eq_detector`): the
projections at the inner letters are absorbed by the projection at the output of the cable before them. For the host
of the cell the detector is the cable of the strands of the two vacuum lifts, so the host cable through a word of the
wire is the projection followed by the cable of the passages of the two lifts through the word, the lift `false`
passing first (`RNatCell.treeHostCab_eq_lifts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

/-! ### Cut cables in a monoidal category -/

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {U : C}

/-- The cut passage through the unit is the projection followed by the unitors. -/
theorem cutCable_unit (e : U ⟶ U) : (ρ_ U).hom ≫ e ≫ (λ_ U).inv = (e ▷ 𝟙_ C) ≫ ((ρ_ U).hom ≫ (λ_ U).inv) := by
  rw [rightUnitor_naturality_assoc]

/-- **The cable of two cut passages is the projection followed by the cable of the passages**, when the first cut
passage is fixed by the idempotent at its output. -/
theorem cutCable_tensor {e : U ⟶ U} {T₁ T₂ : C} (p₁ : U ⊗ T₁ ⟶ T₁ ⊗ U) (p₂ : U ⊗ T₂ ⟶ T₂ ⊗ U)
    (hc : ((e ▷ T₁) ≫ p₁) ≫ (T₁ ◁ e) = (e ▷ T₁) ≫ p₁) :
    (α_ U T₁ T₂).inv ≫ (((e ▷ T₁) ≫ p₁) ▷ T₂) ≫ (α_ T₁ U T₂).hom ≫ (T₁ ◁ ((e ▷ T₂) ≫ p₂)) ≫ (α_ T₁ T₂ U).inv =
      (e ▷ (T₁ ⊗ T₂)) ≫ ((α_ U T₁ T₂).inv ≫ (p₁ ▷ T₂) ≫ (α_ T₁ U T₂).hom ≫ (T₁ ◁ p₂) ≫ (α_ T₁ T₂ U).inv) := by
  have h : (α_ U T₁ T₂).inv ≫ (((e ▷ T₁) ≫ p₁) ▷ T₂) ≫ (α_ T₁ U T₂).hom ≫ (T₁ ◁ ((e ▷ T₂) ≫ p₂)) =
      (α_ U T₁ T₂).inv ≫ ((((e ▷ T₁) ≫ p₁) ≫ (T₁ ◁ e)) ▷ T₂) ≫ (α_ T₁ U T₂).hom ≫ (T₁ ◁ p₂) := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, associator_naturality_middle_assoc]
  rw [hc] at h
  rw [reassoc_of% h]
  simp only [comp_whiskerRight, Category.assoc, associator_inv_naturality_left_assoc]

/-- **The cable of two cut passages is the projection followed by the passage through the tensor product**, for
passages through the tensor product given as the cable of the passages. -/
theorem cutCable_tensor_eq {e : U ⟶ U} {T₁ T₂ : C} {p₁ : U ⊗ T₁ ⟶ T₁ ⊗ U} {p₂ : U ⊗ T₂ ⟶ T₂ ⊗ U}
    {K₁ : U ⊗ T₁ ⟶ T₁ ⊗ U} {K₂ : U ⊗ T₂ ⟶ T₂ ⊗ U} {p : U ⊗ (T₁ ⊗ T₂) ⟶ (T₁ ⊗ T₂) ⊗ U}
    (h₁ : K₁ = (e ▷ T₁) ≫ p₁) (h₂ : K₂ = (e ▷ T₂) ≫ p₂) (hc : K₁ ≫ (T₁ ◁ e) = K₁)
    (hp : p = (α_ U T₁ T₂).inv ≫ (p₁ ▷ T₂) ≫ (α_ T₁ U T₂).hom ≫ (T₁ ◁ p₂) ≫ (α_ T₁ T₂ U).inv) :
    (α_ U T₁ T₂).inv ≫ (K₁ ▷ T₂) ≫ (α_ T₁ U T₂).hom ≫ (T₁ ◁ K₂) ≫ (α_ T₁ T₂ U).inv = (e ▷ (T₁ ⊗ T₂)) ≫ p := by
  subst h₁ h₂ hp
  exact cutCable_tensor p₁ p₂ hc

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2 Notation.EDagY Notation.AWY Notation.RY Notation.BraidedY

section Detector

variable (Dp : DetectorPassage (AWY)) {e : Dp.obj ⟶ Dp.obj} {mu : Dp.obj ⊗ Dp.obj ⟶ Dp.obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Dp.obj}
  {Pi : Detectors.Alpha.aread (AlphY).obj Dp.obj ⟶ Detectors.Alpha.aread (AlphY).obj Dp.obj}
  (Pp : LetterPasses (AlphY) Dp.obj e.hom Pi mu.hom u.hom)

set_option maxHeartbeats 300000 in
/-- **The host cable through a tree of letters is the projection followed by the passage of a detector** through the
word of the tree, when the passages through the letters are those of the detector and the projection is idempotent
(Lemma 15.17): the projections at the inner letters are absorbed by the projection at the output of the cable before
them. -/
theorem treeHostCab_eq_detector (he : e ≫ e = e)
    (hP : ∀ b, (Pp.pass b).map = (Dp.pass (FreeMonoidalCategory.of (Sum.inl b))).hom) :
    ∀ x : WireTree, treeHostCab Y Pp x = (e ▷ ((RY).evalTree x).obj) ≫ Dp.pass ((RY).evalTree x).obj
  | .unit => (treeHostCab_unit Y Pp).trans ((Detectors.cutCable_unit e).trans
      (congrArg ((e ▷ 𝟙_ (Detectors.Alpha.AWords (LObjY))) ≫ ·) Dp.unit.symm))
  | .letter b => (treeHostCab_letter Y Pp b).trans (InducedCategory.hom_ext
      ((congrArg (fun p => (e.hom ▷ (ExtCY).letter b) ≫ p) (hP b)).trans rfl))
  | .tensor x y => (treeHostCab_tensor Y Pp x y).trans (Detectors.cutCable_tensor_eq
      (treeHostCab_eq_detector he hP x) (treeHostCab_eq_detector he hP y) (treeHostCab_cut Y Pp he x)
      (Dp.tensor ((RY).evalTree x).obj ((RY).evalTree y).obj))

end Detector

section Lifts

variable {e : (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {mu : (BraidedY).hostDetector.obj ⊗ (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (BraidedY).hostDetector.obj}
  {Pi : Detectors.Alpha.aread (AlphY).obj (BraidedY).hostDetector.obj ⟶
    Detectors.Alpha.aread (AlphY).obj (BraidedY).hostDetector.obj}
  (Pp : LetterPasses (AlphY) (BraidedY).hostDetector.obj e.hom Pi mu.hom u.hom)

/-- **The host cable of the cell through a tree of letters is the projection followed by the cable of the passages
of the two vacuum lifts** through the word of the tree (Lemmas 15.16 and 15.17), when the passages of the host
word through the letters are those of the host and its projection is idempotent. -/
theorem treeHostCab_eq_lifts (he : e ≫ e = e)
    (hP : ∀ b, (Pp.pass b).map = ((BraidedY).hostDetector.pass (FreeMonoidalCategory.of (Sum.inl b))).hom)
    (x : WireTree) :
    treeHostCab Y Pp x = (e ▷ ((RY).evalTree x).obj) ≫
      DetectorPassage.cablePass (StrandY true) (StrandY false) ((RY).evalTree x).obj :=
  treeHostCab_eq_detector Y (BraidedY).hostDetector Pp he hP x

end Lifts

end RNatCell

end SymPlGH.Evaluation.Odd.Record
