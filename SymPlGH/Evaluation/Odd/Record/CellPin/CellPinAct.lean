module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellMidActProduct
public import SymPlGH.Evaluation.Odd.Record.PinMovedRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptOld
public import SymPlGH.Evaluation.Odd.Record.OuterCopyHom
public import SymPlGH.Evaluation.Odd.Record.Completion
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleRight
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFlips
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedLetterSplit
public import SymPlGH.Evaluation.Odd.Record.PaletteRanges
public import SymPlGH.Problem.Marked.MarkedProbeChoiRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The action in the middle at the cell with the pin of the opened word past `Wᵛ` (Section 15)

Lemma 15.17 (old naturality), Lemma 15.17.

The coordinates of the opened word of `X` carry its pin between `Wᵛ` and `X`. The pinned reading of a map
`θ : (Wᵛ X) W → Wᵛ W` (`cellPinMid`) carries its pin before `Wᵛ`; it is brought to the place of the pin of the opened
word by the inverse passage of the pins through `Wᵛ`, and the pin of the target is forgotten by the counit
(`cellPinMat`). For an actual `θ` this reading is natural for the outer codes passing `Wᵛ`, the opened word of `X` and
`W` (`cellPinMat_hom`). The action in the middle with the pin moved (`cellPinAct`) is the sum over the pins `s` before
`Wᵛ` of the action in the middle at `s` after the inverse block of the passage (`cellPinAct_apply`). The action of `J`
itself is the unmoved one, at the exterior pin `s` (`cellMidAct`): the product action `R'_(s, a) ⊗ L_b` of the right
leg read at `s` and the left leg at the copied point pair (`cellPinAct_eq`).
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

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.PBY
  Notation.ExtCY_2 Notation.RngY

/-- The base-word coordinates of `Wᵛ W` split into those of the letters. -/
abbrev cellPairSplit : Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ cellW Y)) ≃
    Fine.wordTy (YB) ((CBaseY) (cellWv Y)) × Fine.wordTy (YB) ((CBaseY) (cellW Y)) :=
  cellAppendEquiv Y (cellWv Y) (cellW Y)

/-- The base-word coordinates of `(Wᵛ X) W` split into those of `Wᵛ`, of `X` and of `W`. -/
abbrev cellMidSplit (X : Detectors.Alpha.AWords (LObjY)) : Fine.wordTy (YB) ((CBaseY) ((cellWv Y ⊗ X) ⊗ cellW Y)) ≃
    (Fine.wordTy (YB) ((CBaseY) (cellWv Y)) × Fine.wordTy (YB) ((CBaseY) X)) × Fine.wordTy (YB) ((CBaseY) (cellW Y)) :=
  (cellAppendEquiv Y (cellWv Y ⊗ X) (cellW Y)).trans ((cellAppendEquiv Y (cellWv Y) X).prodCongr (Equiv.refl _))

/-- **The pinned reading of a map `(Wᵛ X) W → Wᵛ W`** on the coordinates of the letters and of the opened word
of `X`. -/
def cellPinMid {X : Detectors.Alpha.AWords (LObjY)} (θ : (cellWv Y ⊗ X) ⊗ cellW Y ⟶ cellWv Y ⊗ cellW Y) :
    Matrix (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (cellWv Y)) × Fine.wordTy (YB) ((CBaseY) (cellW Y))))
      (oneSlotPt S × ((Fine.wordTy (YB) ((CBaseY) (cellWv Y)) ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y X)) ×
          Fine.wordTy (YB) ((CBaseY) (cellW Y)))) ℂ :=
  fun a b => pairReadAll Y θ (a.1, (cellPairSplit Y).symm a.2)
    (b.1, (cellMidSplit Y X).symm ((b.2.1.1, cellKeptEquiv Y X b.2.1.2), b.2.2))

/-- **The pinned reading with the pin moved past `Wᵛ`** of a map `(Wᵛ X) W → Wᵛ W` (Lemma 15.17): the pin of the
opened word of `X`, between `Wᵛ` and `X`, is brought before `Wᵛ` by the inverse passage of the pins through `Wᵛ`, and
the pin of the target is forgotten. -/
abbrev cellPinMat {X : Detectors.Alpha.AWords (LObjY)} (θ : (cellWv Y ⊗ X) ⊗ cellW Y ⟶ cellWv Y ⊗ cellW Y) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (cellWv Y)) × Fine.wordTy (YB) ((CBaseY) (cellW Y)))
      ((Fine.wordTy (YB) ((CBaseY) (cellWv Y)) × openedIdx S (keptWord Y X)) × Fine.wordTy (YB) ((CBaseY) (cellW Y)))
      ℂ :=
  pinMovedRead (cellPinMid Y θ) (cellPairPassMat Y (cellWv Y))

/-- **The action in the middle at the cell with the pin of the opened word past `Wᵛ`** (for Lemma 15.17): the
coordinate `x` of the opened word of `X₁ X₂`, its pin between `Wᵛ` and the word, acts on the pair `Wᵛ W`. -/
abbrev cellPinAct {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (r : cellWv Y ⊗ X₁ ⟶ cellWv Y)
    (l : X₂ ⊗ cellW Y ⟶ cellW Y) :
    openedIdx S (keptWord Y (X₁ ⊗ X₂)) → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ :=
  fun x y' y => cellPinMat Y (cellMidTheta Y r l) ((cellWireLetterEquiv Y true).symm y'.1, (cellWEquiv Y).symm y'.2)
    (((cellWireLetterEquiv Y true).symm y.1, x), (cellWEquiv Y).symm y.2)

/-- **The passage of the pins through `Wᵛ`** on `Fin q`: the block from the pin `s` before `Wᵛ` to the pin `t`
after it. -/
abbrev cellWvPinBlock (t s : oneSlotPt S) : Matrix (Fin q) (Fin q) ℂ :=
  (passageBlock (cellPairPassMat Y (cellWv Y)) t s).submatrix (cellWireLetterEquiv Y true).symm
    (cellWireLetterEquiv Y true).symm

/-- **The right leg of the action of `J` at the exterior pin**: `R'_(s, a) = R_(s, a)`, the right action cut to the
copied point pair past `Wᵛ`, read at the pin `s` before `Wᵛ`. -/
abbrev cellPinR {X₁ : Detectors.Alpha.AWords (LObjY)} (r : cellWv Y ⊗ X₁ ⟶ cellWv Y)
    (ta : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) X₁)) : Matrix (Fin q) (Fin q) ℂ :=
  cellMidR Y r ta

/-- The middle map of actual legs is actual. -/
theorem cellMidTheta_actual {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} {r : cellWv Y ⊗ X₁ ⟶ cellWv Y}
    {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual) :
    (cellMidTheta Y r l).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerRight_mem _ (ChainData.associator_inv_actual (act := EActY) _ _ _))
    ((EActY).comp_mem ((EActY).whiskerRight_mem _ ((EActY).whiskerRight_mem _ hr))
      ((EActY).comp_mem ((EActY).associator_mem _ _ _) ((EActY).whiskerLeft_mem _ hl)))

set_option maxHeartbeats 1100000 in
/-- **The action with the pin moved, as the actions in the middle at the pins before `Wᵛ`**:
`Act'_(t, v) = Σ_s Act_(s, v) (B_(t, s)ᴴ ⊗ 1)`. -/
theorem cellPinAct_apply {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} {r : cellWv Y ⊗ X₁ ⟶ cellWv Y}
    {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (x : openedIdx S (keptWord Y (X₁ ⊗ X₂))) :
    cellPinAct Y r l x = ∑ s, cellMidAct Y r l (s, x.2) * ((cellWvPinBlock Y x.1 s)ᴴ ⊗ₖ 1) := by
  ext ⟨y'₁, y'₂⟩ ⟨y₁, y₂⟩
  have hθ := cellMidTheta_actual Y hr hl
  rw [Matrix.sum_apply]
  dsimp only [cellPinAct, cellPinMat, pinMovedRead, cellPinMid]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Fintype.sum_equiv (cellWireLetterEquiv Y true) _ _ fun z => ?_
  rw [Finset.sum_eq_single s (fun s' _ hs' => by rw [pairReadAll_pinDiag Y hθ hs', zero_mul])
    (fun h => absurd (Finset.mem_univ s) h)]
  rw [Finset.sum_eq_single y₂ (fun b _ hb => by simp [hb])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, ite_true, mul_one]
  rfl

/-- **The action of `J` at the exterior pin is the product action of its legs** (Lemma 15.17): under the hypotheses
of `cellMidAct_eq`, the coordinate `x` of the opened word of `X₁ X₂`, its pin read before `Wᵛ`, acts in the middle of
the pair as `R'_(x.1, a) ⊗ L_b`. -/
theorem cellPinAct_eq {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (h₁ : cellWireWords Y X₁)
    (h₂ : cellWireWords Y X₂) {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y}
    (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hz : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
    (x : openedIdx S (keptWord Y (X₁ ⊗ X₂))) :
    cellMidAct Y r l x = cellPinR Y r (cellMidE Y X₁ X₂ x).1 ⊗ₖ cellMidL Y l (cellMidE Y X₁ X₂ x).2 :=
  cellMidAct_eq Y h₁ h₂ hr hl hz x

open scoped Notation.Lp

/-- The pinned reading of an actual map has algebraic entries. -/
theorem pairReadAll_algebraic {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    ∀ i j, IsAlgebraic ℚ (pairReadAll Y g i j) := by
  rintro ⟨a, u⟩ ⟨b, v⟩
  have h := rhat_algebraic Y hg (a, (cellKeptEquiv Y W).symm u) (b, (cellKeptEquiv Y U).symm v)
  rw [rhat_eq_pairReadAll] at h
  simpa using h

/-- **The passage of the pins through `Wᵛ` has algebraic entries**: it is a member (`pinPass_mem`). -/
theorem cellPairPassMat_wv_algebraic : ∀ i j, IsAlgebraic ℚ (cellPairPassMat Y (cellWv Y) i j) := by
  rw [cellPairPassMat_letter Y true]
  exact SymPlGH.AlgEntries.submatrix (bank_entries_algebraic (Lp)
    (SymPlGH.TwoSorted.MarkedRectangularOperator.orderedProductChart_isometry _ _ (oneSlotChart_iso S)
      (wordPinChart_iso _))
    (SymPlGH.TwoSorted.MarkedRectangularOperator.orderedProductChart_isometry _ _ (wordPinChart_iso _)
      (oneSlotChart_iso S))
    (orderedProductChart_algebraic (oneSlotChart_algebraic S) (wordPinChart_algebraic _))
    (orderedProductChart_algebraic (wordPinChart_algebraic _) (oneSlotChart_algebraic S))
    (pinPass_mem Y.xfer S C Y.conj Y.keep _)) _ _

/-- **The action with the pin moved has algebraic entries** (Section 15). -/
theorem cellPinAct_algebraic {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} {r : cellWv Y ⊗ X₁ ⟶ cellWv Y}
    {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual) :
    ∀ x y' y, IsAlgebraic ℚ (cellPinAct Y r l x y' y) := fun _ _ _ =>
  SymPlGH.AlgEntries.sum _ _ fun _ _ => SymPlGH.AlgEntries.sum _ _ fun _ _ => SymPlGH.AlgEntries.sum _ _ fun _ _ =>
    (pairReadAll_algebraic Y (cellMidTheta_actual Y hr hl) _ _).mul
      (SymPlGH.AlgEntries.star (cellPairPassMat_wv_algebraic Y _ _))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
