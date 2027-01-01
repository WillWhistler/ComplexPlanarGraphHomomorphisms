module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPtReadCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMidActRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action in the middle at the cell as a product action on the opened word (Section 15)

Lemma 15.17 (the C-actions on `Wᵛ e` and `eW`), Lemma 15.17 (the
reading at a pair of outer points).

At the cell of a support pair (`RNatCell`), for words `X₁`, `X₂` of the letters `W`, `Wᵛ`, a right action
`r : Wᵛ X₁ → Wᵛ` and a left action `l : X₂ W → W` whose realization is fixed by the position of the cell on `W`, the
action in the middle `θ = midTensor r l : (Wᵛ (X₁ X₂)) W → Wᵛ W` (`cellMidTheta`) is read on the coordinates of the
opened word of `X₁ X₂` (`cellMidAct`, the slice `midActRead` through the coordinate identifications `cellMidEU`,
`cellMidEW`). It is the product action `R_(t, a) ⊗ L_b` (`cellMidAct_eq`) through the split of the coordinates
`cellMidE : openedIdx (X₁ X₂) ≃ (points × coordinates of X₁) × coordinates of X₂`, with the right leg cut to the copied
point pair past `Wᵛ` and the left leg at the copied point pair (`cellMidR`, `cellMidL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY

/-- The letter `Wᵛ`. -/
abbrev cellWv : Detectors.Alpha.AWords (LObjY) := FreeMonoidalCategory.of (Sum.inl true)

/-- The letter `W`. -/
abbrev cellW : Detectors.Alpha.AWords (LObjY) := FreeMonoidalCategory.of (Sum.inl false)

/-- **The action in the middle of a right action on `Wᵛ` and a left action on `W`.** -/
abbrev cellMidTheta {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (r : cellWv Y ⊗ X₁ ⟶ cellWv Y)
    (l : X₂ ⊗ cellW Y ⟶ cellW Y) :
    (cellWv Y ⊗ (X₁ ⊗ X₂)) ⊗ cellW Y ⟶ cellWv Y ⊗ cellW Y :=
  ((α_ (cellWv Y) X₁ X₂).inv ▷ cellW Y) ≫ ((r ▷ X₂) ▷ cellW Y) ≫ (α_ (cellWv Y) X₂ (cellW Y)).hom ≫
    (cellWv Y ◁ l)

/-- The coordinates of the letter `W` as a word of one letter. -/
abbrev cellWEquiv : Fine.wordTy (YB) ((CBaseY) (cellW Y)) ≃ Fin q × Unit :=
  (cellWireLetterEquiv Y false).trans (Equiv.prodPUnit (Fin q)).symm

/-- **The coordinates of the pair `Wᵛ W`.** -/
abbrev cellMidEW : Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ cellW Y)) ≃ Fin q × (Fin q × Unit) :=
  (cellAppendEquiv Y (cellWv Y) (cellW Y)).trans ((cellWireLetterEquiv Y true).prodCongr (cellWEquiv Y))

/-- **The coordinates of the word `Wᵛ X W`** as the coordinates of the opened word of `X` beside those of the pair. -/
abbrev cellMidEU (X : Detectors.Alpha.AWords (LObjY)) :
    Fine.wordTy (YB) ((CBaseY) ((cellWv Y ⊗ X) ⊗ cellW Y)) ≃
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y X) × (Fin q × (Fin q × Unit)) :=
  ((cellAppendEquiv Y (cellWv Y ⊗ X) (cellW Y)).trans
    (((cellAppendEquiv Y (cellWv Y) X).trans
      ((cellWireLetterEquiv Y true).prodCongr (cellKeptEquiv Y X).symm)).prodCongr (cellWEquiv Y))).trans
    { toFun := fun p => (p.1.2, (p.1.1, p.2))
      invFun := fun p => ((p.2.1, p.1), p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **The action in the middle at the cell on the coordinates of the opened word of `X₁ X₂`.** -/
abbrev cellMidAct {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (r : cellWv Y ⊗ X₁ ⟶ cellWv Y)
    (l : X₂ ⊗ cellW Y ⟶ cellW Y) :
    openedIdx S (keptWord Y (X₁ ⊗ X₂)) → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ :=
  Y.midActRead (cellMidTheta Y r l) (cellMidEU Y (X₁ ⊗ X₂)) (cellMidEW Y)

/-- **The split of the coordinates of the opened word of `X₁ X₂`**: the point and the coordinates of `X₁`, and the
coordinates of `X₂`. -/
abbrev cellMidE (X₁ X₂ : Detectors.Alpha.AWords (LObjY)) :
    openedIdx S (keptWord Y (X₁ ⊗ X₂)) ≃
      (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) X₁)) × Fine.wordTy (YB) ((CBaseY) X₂) :=
  ((Equiv.refl (oneSlotPt S)).prodCongr ((cellKeptEquiv Y (X₁ ⊗ X₂)).trans (cellAppendEquiv Y X₁ X₂))).trans
    (Equiv.prodAssoc _ _ _).symm

/-- **The right leg at the cell**: the right action cut to the copied point pair past `Wᵛ`, on `Fin q`. -/
abbrev cellMidR {X₁ : Detectors.Alpha.AWords (LObjY)} (r : cellWv Y ⊗ X₁ ⟶ cellWv Y)
    (ta : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) X₁)) : Matrix (Fin q) (Fin q) ℂ :=
  ((cellPtRead Y).cutRAct r (cellPairPt S) ta).submatrix (cellWireLetterEquiv Y true).symm
    (cellWireLetterEquiv Y true).symm

/-- **The left leg at the cell**: the left action at the copied point pair, on `Fin q × Unit`. -/
abbrev cellMidL {X₂ : Detectors.Alpha.AWords (LObjY)} (l : X₂ ⊗ cellW Y ⟶ cellW Y)
    (b : Fine.wordTy (YB) ((CBaseY) X₂)) : Matrix (Fin q × Unit) (Fin q × Unit) ℂ :=
  ((cellPtRead Y).cutLAct l (cellPairPt S) b).submatrix (cellWEquiv Y).symm (cellWEquiv Y).symm

/-- **The action in the middle at the cell is the product action of its legs** (Lemma 15.17): for words `X₁`, `X₂` of
the letters `W`, `Wᵛ`, an actual right action `r` on `Wᵛ` and an actual left action `l` on `W` whose realization is
fixed by the position of the cell on `W`, the coordinate `x` of the opened word of `X₁ X₂` acts in the middle of the
pair as `R_(x.1, a) ⊗ L_b`, `(a, b)` the split of its coordinates. -/
theorem cellMidAct_eq {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (h₁ : cellWireWords Y X₁)
    (h₂ : cellWireWords Y X₂) {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y}
    (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hz : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
    (x : openedIdx S (keptWord Y (X₁ ⊗ X₂))) :
    cellMidAct Y r l x = cellMidR Y r (cellMidE Y X₁ X₂ x).1 ⊗ₖ cellMidL Y l (cellMidE Y X₁ X₂ x).2 := by
  obtain ⟨t, v⟩ := x
  ext ⟨y'₁, y'₂⟩ ⟨y₁, y₂⟩
  have hv : cellKeptEquiv Y (X₁ ⊗ X₂) v = (cellPtRead Y).pt X₁ X₂
      (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) v)).1
      (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) v)).2 :=
    ((cellAppendEquiv Y X₁ X₂).symm_apply_apply _).symm
  have e := cellPtRead_midTensor_cut Y (show cellWireWords Y (cellWv Y) from rfl) h₁ h₂
    (show cellWireWords Y (cellW Y) from rfl) hr hl hz t ((cellWireLetterEquiv Y true).symm y'₁)
    ((cellWireLetterEquiv Y true).symm y₁) ((cellWEquiv Y).symm y'₂) ((cellWEquiv Y).symm y₂)
    (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) v)).1
    (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) v)).2
  have e3 := (congrArg (fun z => (cellPtRead Y).rd (cellMidTheta Y r l)
    (t, (cellPtRead Y).pt (cellWv Y) (cellW Y) ((cellWireLetterEquiv Y true).symm y'₁) ((cellWEquiv Y).symm y'₂))
    (t, (cellPtRead Y).pt (cellWv Y ⊗ (X₁ ⊗ X₂)) (cellW Y)
      ((cellPtRead Y).pt (cellWv Y) (X₁ ⊗ X₂) ((cellWireLetterEquiv Y true).symm y₁) z)
      ((cellWEquiv Y).symm y₂))) hv).trans e
  have e2 : cellMidAct Y r l (t, v) (y'₁, y'₂) (y₁, y₂) =
      (cellPtRead Y).rd (cellMidTheta Y r l) (t, (cellMidEW Y).symm (y'₁, y'₂))
        (t, (cellMidEU Y (X₁ ⊗ X₂)).symm (v, (y₁, y₂))) := rfl
  exact e2.trans e3

end RNatCell

end SymPlGH.Evaluation.Odd.Record
