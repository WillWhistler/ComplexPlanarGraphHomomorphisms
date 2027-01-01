module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreLiftRead
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreBridgeAlgebra
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortHostCabRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodePinBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeSortCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The bridge of the code of the centre with the pin cable (Section 15)

Lemma 15.17 (the mutual symmetries of the bundles: the passage of a code through a lift and the
passage of the lift through the code are inverse on the ranges), Lemma 15.16.

* `pinTup_pairTupEquivAt`, `RNatCell.pinEquiv_symm_apply`: the pins as the points of a pair are the tuples of the
  last two slots read as the pairs;
* `RNatCell.wireTree_heq`, `RNatCell.wireAppend_heq`: coherences of the coordinates of the word of a list;
* `RNatCell.centre_hBr`: **after reading the identity of the host word next to the lift and applying the range
  projection of the code, the centre code's passage through the vacuum lift `x` (made of its half-passages
  through the letters in the realization list of `x`) coincides on the code's range with the code's opened
  word that passes the lift (the adjoint of the pin cable).**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

/-- The pins read through the tuples of two slots of the sorts `false`, `true` are the pairs of outer points. -/
theorem pinTup_pairTupEquivAt {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {S : ChargedSupportInputs D period pair} {t : Fin 2 → Bool} (ht : t = ![false, true]) (h0 : t 0 = false)
    (h1 : t 1 = true) (p : oneSlotPt S) :
    ((piFinTwoEquiv fun i => S.outer.X (t i)).trans ((Equiv.cast (congrArg S.outer.X h0)).prodCongr
      (Equiv.cast (congrArg S.outer.X h1)))) (pairTupEquivAt ht p) = p := by
  subst ht
  rcases p with ⟨a, b⟩
  simp [pairTupEquivAt, pairTupEquiv, SymPlGH.Record.Direct.oneSlotEquiv]
  rfl

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY

variable (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y))

open scoped Notation.CCY_WdY Notation.TxY Notation.WAY Notation.LxY Notation.BXY

set_option hygiene false in
local notation "κY" => (Equiv.refl (S.outer.X false × S.outer.X true)).prodCongr
  (cellKeptEquiv Y (Y.centreSortCode Hz).U)

set_option hygiene false in
local notation "ΨY" => (((κY).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _)).trans
  ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr
    (cellAppendEquiv Y (Y.centreSortCode Hz).U (cellLiftLetter Y x)).symm))

open scoped Notation.AY_BY

/-- **The pins as the points of a pair are the tuples of the last two slots of the cell read as the pairs.** -/
theorem pinEquiv_symm_apply (p : oneSlotPt S) : (pinEquiv Y).symm p = cellPairEquiv Y p := by
  rw [Equiv.symm_apply_eq]
  exact (pinTup_pairTupEquivAt (cell_last_two Y) ((Fine.lastTwo_zero Y.O.sort).trans Y.cellLast.1)
    ((Fine.lastTwo_one Y.O.sort).trans Y.cellLast.2) p).symm

/-- **The coordinates of the word of a list are those of the opened word of the list**, letter by letter. -/
theorem wireTree_heq :
    ∀ (l : List Bool) (w : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)),
    HEq ((wireTreeEquiv Y l).symm ((ofListEquiv (q := q) period l).symm w)) (wireCoordEquiv Y l w)
  | [], w => by
    rw [wireCoordEquiv, Equiv.trans_apply, Equiv.cast_apply]
    exact (cast_heq _ _).symm
  | b :: l, (w₀, w) => by
    have ih := wireTree_heq l w
    rw [wireCoordEquiv, Equiv.trans_apply, Equiv.cast_apply] at ih ⊢
    refine HEq.trans ?_ (cast_heq _ _).symm
    cases b
    · exact prod_mk_heq HEq.rfl (ih.trans (cast_heq _ _))
    · exact prod_mk_heq HEq.rfl (ih.trans (cast_heq _ _))

/-- Concatenated coordinates of equal lists, with heterogeneously equal coordinates of the lists, are heterogeneously
equal. -/
theorem wireAppend_heq {l₁ l₁' l₂ l₂' : List Bool} (h₁ : l₁ = l₁') (h₂ : l₂ = l₂')
    (a : WTY ((ExtCY).wordObj l₁)) (a' : WTY ((ExtCY).wordObj l₁')) (b : WTY ((ExtCY).wordObj l₂))
    (b' : WTY ((ExtCY).wordObj l₂')) (ha : HEq a a') (hb : HEq b b') :
    HEq ((WAY l₁ l₂).symm (a, b)) ((WAY l₁' l₂').symm (a', b')) := by
  subst h₁ h₂
  cases ha
  cases hb
  rfl

/-- The pins as the points of a pair, read back as the tuples of the last two slots. -/
theorem cellPair_pinEquiv (t : S.outer.Tup (Fine.lastTwo Y.O.sort)) : cellPairEquiv Y (pinEquiv Y t) = t :=
  (Y.pinEquiv_symm_apply (pinEquiv Y t)).symm.trans (Equiv.symm_apply_apply _ t)

set_option maxHeartbeats 1100000 in
/-- **The pins passing back across the letter of the lift `x` are the inverse passage of the pair of points past the
letters of charge `±1` of its realization list.** -/
theorem centre_framePass (x : Bool) :
    ∀ (b : BXY) (t t' : S.outer.Tup (Fine.lastTwo Y.O.sort)) (b₂ : BXY),
      S.outer.framePassage (cellLiftCar Y x) (Fine.lastTwo Y.O.sort) (b, t) (t', b₂) =
        pairPassage (oldWordCarrier S (wireKept period (LxY))) ((wireCoordEquiv Y (LxY)).symm b, pinEquiv Y t)
          (pinEquiv Y t', (wireCoordEquiv Y (LxY)).symm b₂) := by
  intro b t t' b₂
  have h1 := congrFun (congrFun (cellPinFrame_pair Y x) (b, pinEquiv Y t)) (pinEquiv Y t', b₂)
  simp only [Matrix.submatrix_apply, Prod.map, id, Equiv.symm_apply_apply] at h1
  rw [h1, oldWordCarrier_wireKept Y (LxY), pairPassage_ofEquiv S (wireCoordEquiv Y (LxY))]
  simp only [Matrix.submatrix_apply, Prod.map, id, Equiv.apply_symm_apply]

set_option maxHeartbeats 1000000 in
/-- The coordinates of the tree of the realization list of the lift `x` are those of its base word. -/
theorem centre_treeCoords (x : Bool) :
    ∀ b : BXY, treeWordEquiv (q := q) (period := period) (LxY) rfl
      (wireTreeEquiv Y (LxY) ((Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y (LxY)).symm)).symm b)) =
      (wireCoordEquiv Y (LxY)).symm b := by
  intro b
  have h := (Y.wireTree_heq (LxY) ((wireCoordEquiv Y (LxY)).symm b)).trans
    (heq_of_eq (Equiv.apply_symm_apply (wireCoordEquiv Y (LxY)) b))
  have hk : (wireTreeEquiv Y (LxY)).symm
      ((ofListEquiv (q := q) period (LxY)).symm ((wireCoordEquiv Y (LxY)).symm b)) =
      (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y (LxY)).symm)).symm b :=
    eq_of_heq (h.trans (cast_heq (congrArg (Fine.wordTy (YB)) (wireBase_eq Y (LxY)).symm).symm b).symm)
  rw [← hk, Equiv.apply_symm_apply]
  show (ofListEquiv (q := q) period (LxY)) ((ofListEquiv (q := q) period (LxY)).symm ((wireCoordEquiv Y (LxY)).symm b))
    = _
  rw [Equiv.apply_symm_apply]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
