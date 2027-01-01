module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberResRevCup
public import SymPlGH.Evaluation.Odd.Record.MergedMovedCups

@[expose] public section

attribute [local simp] Function.swap

/-!
# The moved code cups as members at a placement of the codes

Lemma 13.27 (the resolution by code cups) and Lemma 13.19 (the merges `β_j`), read in the labelled frame of
Section 14: the probe `D_r` is opened at the right copy `i`, moved through one reference segment and merged at the
left copy `j`, and the actual probe has the same physical carrier `D_r` at both ends.

A transfer of the sorts `πs` with bijections `πx s` of the points of the codes reads the point `x` of the code `s` as
the point `πx s x` of the code `πs s` (`codeTransfer`, `ptMove`). When every transfer is a member at the placement
(the codes `s` and `πs s` are one physical code), the moved cups are members.

* `slotMovedCupMat`, `slotMovedCupPB`, `slotMovedRevCupMat`, `slotMovedRevCupPB`: the moved cups of a frame of codes,
  the points moved by `π` merged into the slots `b`; they are the moved cups of the merged frame of a slot resolution
  (`slotMovedCupPB_eq`, `slotMovedRevCupPB_eq`) and the cups of new lines with diagonal cup weights merged by the
  literal states of the moved points (`slotMovedCupPB_eq_line`, `slotMovedRevCupPB_eq_line`).
* `movedLeftMerge_mem`, `movedCupMerge_mem`, `movedCupsMat`, `movedCups_mem`: a code cup of the code `s` with its
  right end transferred to the code `πs s` and merged from the left into a slot of that sort, and the cups of the
  lines of the slots `b` merged into the slots `b'`, the line of `b 0` first.
* `movedRightMerge_mem`, `movedRightCup_mem`, `movedCupsRMat`, `movedCupsR_mem`, `movedRevOneMat`, `movedRevOne_mem`:
  the same from the right, and the first reference multiplied on its right by the moved state of the cups.
* `placement_movedCups`, `placement_movedRevCups`: the moved cups of the labelled resolution and of the labelled
  reversed resolution are members at the placement.

The members are instances of the cups at a placement of the member frame (`LinePlacement.cupLeft_mem`,
`LinePlacement.cupsLeft_mem`, `LinePlacement.placement_cups` and their reversed forms) with diagonal cup weights and
the merges of the moved points.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

/-! ## The transfer of the codes -/

section Transfer

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (πs : σ ≃ σ) (πx : ∀ s, F.X s ≃ F.X (πs s))

/-- **The transfer of the points of a code to its image sort** (Lemma 13.27: the actual probe has the same physical
carrier at both ends): the point `x` of the code `s` read as the point `πx s x` of the code `πs s`. -/
def codeTransfer (s : σ) : Matrix (F.X (πs s)) (F.X s) ℂ :=
  Matrix.of fun y x => if y = πx s x then 1 else 0

/-- The line coordinate moved by a transfer of the sorts. -/
def ptMove (c : F.Pt) : F.Pt := ⟨πs c.1, πx c.1 c.2⟩

end Transfer

/-! ## The moved cups of a frame of codes -/

section CopyCups

variable {L : ExactFieldPresentation} (D : RecordDatum L)

/-- **The moved cups weighted by the cups of COPY codes** are the left merges of the moved line coordinates of the left
ends. -/
theorem mergedMovedCupFrame_of_cup {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim)
    (b : Fin D.slotWord.length → MF.Q) (π : MF.P → MF.P) (hcup : ∀ c c', MF.cup c c' = if c = c' then 1 else 0)
    (c : Fin D.slotWord.length → MF.P) :
    mergedMovedCupFrame D MF b π c = MF.frameLeftRev (fun j => π (c j)) b := by
  unfold mergedMovedCupFrame
  rw [Finset.sum_eq_single c (fun c' _ hc' => ?_) (by simp)]
  · rw [Finset.prod_eq_one (fun j _ => by rw [hcup, ite_eq_left rfl]), one_smul]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hc'
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hcup, ite_eq_right fun e => hj e.symm]), zero_smul]

/-- **The moved reversed cups weighted by the cups of COPY codes** carry the same line coordinates on both ends. -/
theorem mergedMovedRevCupMat_apply_of_cup {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim)
    (b : Fin D.slotWord.length → MF.Q) (π : MF.P → MF.P) (hcup : ∀ c c', MF.cup c c' = if c = c' then 1 else 0)
    {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts)
    (a : SlotPB D MF.sortP (T := MF.T) τ₁ × SlotPB D MF.sortP (T := MF.T) (Fin.append (resSorts D) τ₂))
    (a' : SlotPB D MF.sortP (T := MF.T) τ₁ × SlotPB D MF.sortP (T := MF.T) τ₂) :
    mergedMovedRevCupMat D MF b π τ₁ τ₂ a a' =
      if (fun i => a.2.2.1 (Fin.natAdd D.slotWord.length i)) = a'.2.2.1 then
        ∑ c, mergedMovedRevCupFrameOne D MF b π c a.1 a'.1 *
          MF.cablePass D.slotWord.length (fun j => a.2.2.1 (Fin.castAdd p₂ j)) a.2.1 c a'.2.1
      else 0 := by
  simp only [mergedMovedRevCupMat, Matrix.of_apply]
  split_ifs
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c (fun c' _ hc' => ?_) (by simp)]
    · rw [Finset.prod_eq_one (fun j _ => by rw [hcup, ite_eq_left rfl]), one_mul]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hc'
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hcup, ite_eq_right fun e => hj e.symm]), zero_mul,
        zero_mul]
  · rfl

variable (F : CodeFamily D.sorts) {n : ℕ} {sort : Fin (n + 2) → D.sorts}
  (b : Fin D.slotWord.length → Fin (n + 2)) (π : F.Pt → F.Pt)

/-- **The left merges of the moved cups**, on the full frame of the codes: the points `π (c j)` merged from the left
into the slots `b j`, line `0` first. -/
def movedCupFrameFull (c : Fin D.slotWord.length → F.Pt) : Matrix (F.Tup sort) (F.Tup sort) ℂ :=
  revProd (fun j => frameLeftState D F (litSlotState D F (π (c j)) (b j)))

/-- **The moved code cups of the labelled resolution** of a frame of codes on physical coordinates: the first block gets
one new last line for each global slot, carrying a point; the frame of the second reference is multiplied on the left
by the images of the moved points at the slots `b`. -/
def slotMovedCupMat {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) (Fin.append τ₁ (resSorts D)) ×
        SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₂)
      (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁ ×
        SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₂) ℂ :=
  Matrix.of fun a a' =>
    if a.1.1 = a'.1.1 ∧ (fun i => a.1.2.1 (Fin.castAdd D.slotWord.length i)) = a'.1.2.1 ∧ a.2.2.1 = a'.2.2.1 then
      movedCupFrameFull D F (sort := sort) b π (fun j => a.1.2.1 (Fin.natAdd p₁ j)) a.2.1 a'.2.1
    else 0

/-- The moved code cups of the labelled resolution on the numbered physical coordinates. -/
abbrev slotMovedCupPB {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) (Fin.append τ₁ (resSorts D)))) ×
        Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₂)))
      (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁)) ×
        Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₂))) ℂ :=
  (slotMovedCupMat D F (sort := sort) b π τ₁ τ₂).submatrix
    (Prod.map (slotPB D (Sigma.fst : F.Pt → D.sorts) (Fin.append τ₁ (resSorts D)))
      (slotPB D (Sigma.fst : F.Pt → D.sorts) τ₂))
    (Prod.map (slotPB D (Sigma.fst : F.Pt → D.sorts) τ₁) (slotPB D (Sigma.fst : F.Pt → D.sorts) τ₂))

/-- **The moved state of the cups on the first side**: the frame unit right-multiplied, on the full frame, by the
literal states of the moved points at the slots `b` (line `0` outermost). -/
def movedRevCupState (c : Fin D.slotWord.length → F.Pt) : F.Tup sort → ℂ :=
  fun s => ((fwdProd (fun j => frameRightState D F (sort := sort) (litSlotState D F (π (c j)) (b j))) :
      Matrix (F.Tup sort) (F.Tup sort) ℂ) *
    (Matrix.of (fun (t : F.Tup sort) (_ : Unit) => F.frameUnit sort t) : Matrix (F.Tup sort) Unit ℂ)) s ()

/-- **The moved state multiplied into the first reference from its right**: the lines of the first block pass the
cable of the state, then the frame product. -/
def movedRevCupFrameOne {p₁ : ℕ} {τ₁ : Fin p₁ → D.sorts} (c : Fin D.slotWord.length → F.Pt)
    (a a' : SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁) : ℂ :=
  ∑ t'', F.frameMul sort a.1 (a'.1, t'') *
    ∑ s, movedRevCupState D F (sort := sort) b π c s * F.cablePass' sort p₁ a.2.1 t'' a'.2.1 s

/-- **The moved code cups of the labelled reversed resolution** of a frame of codes on physical coordinates: for points
`c` on the cups, the first reference multiplied on its right by the moved state of the cups, and the lines carrying
`c` passing the cable of the second reference to the front of its block. -/
def slotMovedRevCupMat {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁ ×
        SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) (Fin.append (resSorts D) τ₂))
      (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁ ×
        SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₂) ℂ :=
  Matrix.of fun a a' =>
    if (fun i => a.2.2.1 (Fin.natAdd D.slotWord.length i)) = a'.2.2.1 then
      ∑ c, movedRevCupFrameOne D F (sort := sort) b π c a.1 a'.1 *
        F.cablePass' sort D.slotWord.length (fun j => a.2.2.1 (Fin.castAdd p₂ j)) a.2.1 c a'.2.1
    else 0

/-- The moved code cups of the labelled reversed resolution on the numbered physical coordinates. -/
abbrev slotMovedRevCupPB {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁)) ×
        Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) (Fin.append (resSorts D) τ₂))))
      (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁)) ×
        Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₂))) ℂ :=
  (slotMovedRevCupMat D F (sort := sort) b π τ₁ τ₂).submatrix
    (Prod.map (slotPB D (Sigma.fst : F.Pt → D.sorts) τ₁)
      (slotPB D (Sigma.fst : F.Pt → D.sorts) (Fin.append (resSorts D) τ₂)))
    (Prod.map (slotPB D (Sigma.fst : F.Pt → D.sorts) τ₁) (slotPB D (Sigma.fst : F.Pt → D.sorts) τ₂))

/-- **The moved cups of a frame of codes are cups of new lines with diagonal cup weights**, merged from the left by the
literal states of the moved points at the slots `b`. -/
theorem slotMovedCupPB_eq_line {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    slotMovedCupPB D F (sort := sort) b π τ₁ τ₂ = lineCupsPB D (Sigma.fst : F.Pt → D.sorts)
      (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0) (resSorts D)
      (fun j c => frameLeftState D F (sort := sort) (litSlotState D F (π c) (b j))) τ₁ τ₂ := by
  show (slotMovedCupMat D F (sort := sort) b π τ₁ τ₂).submatrix _ _ =
    (lineCupsMat D (Sigma.fst : F.Pt → D.sorts) (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0) (resSorts D)
      (fun j c => frameLeftState D F (sort := sort) (litSlotState D F (π c) (b j))) τ₁ τ₂).submatrix _ _
  congr 1
  ext a a'
  simp only [slotMovedCupMat, lineCupsMat, Matrix.of_apply, lineCupsFrame_delta, movedCupFrameFull]

/-- The moved state of the cups of a frame of codes is the state of the cups merged from the right by the literal
states of the moved points at the slots `b`, applied to the frame unit of the codes. -/
theorem movedRevCupState_eq_line (c : Fin D.slotWord.length → F.Pt) :
    movedRevCupState D F (sort := sort) b π c = lineRevCupsState (F.frameUnit sort)
      (fun j c => frameRightState D F (sort := sort) (litSlotState D F (π c) (b j))) c := by
  funext s
  simp only [movedRevCupState, lineRevCupsState, Matrix.mul_apply, Matrix.of_apply]

/-- **The moved reversed cups of a frame of codes are reversed cups of new lines with diagonal cup weights**, merged
from the right by the literal states of the moved points at the slots `b` into the frame unit of the codes. -/
theorem slotMovedRevCupPB_eq_line {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    slotMovedRevCupPB D F (sort := sort) b π τ₁ τ₂ = lineRevCupsPB D (Sigma.fst : F.Pt → D.sorts)
      (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0) (F.frameMul sort) (F.frameUnit sort) (F.linePass sort)
      (resSorts D) (fun j c => frameRightState D F (sort := sort) (litSlotState D F (π c) (b j))) τ₁ τ₂ := by
  show (slotMovedRevCupMat D F (sort := sort) b π τ₁ τ₂).submatrix _ _ =
    (lineRevCupsMat D (Sigma.fst : F.Pt → D.sorts) (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
      (F.frameMul sort) (F.frameUnit sort) (F.linePass sort) (resSorts D)
      (fun j c => frameRightState D F (sort := sort) (litSlotState D F (π c) (b j))) τ₁ τ₂).submatrix _ _
  congr 1
  ext a a'
  simp only [slotMovedRevCupMat, lineRevCupsMat, Matrix.of_apply, sum_delta_pair, movedRevCupFrameOne,
    movedRevCupState_eq_line, cablePass'_eq_lineCable]

variable (R : F.SlotResolution sort D.rdim) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))

/-- The left merges of the moved cups of a slot resolution are those of its merged frame. -/
theorem movedCupFrameFull_eq (c : Fin D.slotWord.length → F.Pt) :
    movedCupFrameFull D F (sort := sort) b π c = mergedMovedCupFrame D (R.toMergedFrame full) b π c := by
  refine Eq.trans ?_ (mergedMovedCupFrame_of_cup D (R.toMergedFrame full) b π
    (SlotResolution.toMergedFrame_cup R full) c).symm
  refine Eq.trans ?_ (MergedFrame.frameLeftRev_eq_revProd (R.toMergedFrame full) (fun j => π (c j)) b).symm
  unfold movedCupFrameFull
  congr 1
  funext j
  exact frameLeftState_lit_eq D F R full (π (c j)) (b j)

/-- The moved code cup matrix of a slot placement is the moved cup matrix of its merged frame. -/
theorem slotMovedCupMat_eq {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    slotMovedCupMat D F (sort := sort) b π τ₁ τ₂ = mergedMovedCupMat D (R.toMergedFrame full) b π τ₁ τ₂ := by
  ext a a'
  simp only [slotMovedCupMat, mergedMovedCupMat, Matrix.of_apply, movedCupFrameFull_eq D F b π R full]
  rfl

/-- **The moved cups of a slot resolution are the moved cups of its merged frame.** -/
theorem slotMovedCupPB_eq {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    slotMovedCupPB D F (sort := sort) b π τ₁ τ₂ = mergedMovedCupPB D (R.toMergedFrame full) b π τ₁ τ₂ := by
  show (slotMovedCupMat D F (sort := sort) b π τ₁ τ₂).submatrix _ _ =
    (mergedMovedCupMat D (R.toMergedFrame full) b π τ₁ τ₂).submatrix _ _
  rw [slotMovedCupMat_eq D F b π R full τ₁ τ₂]
  rfl

/-- The moved state of the cups of a slot resolution is the moved state of its merged frame. -/
theorem movedRevCupState_eq (c : Fin D.slotWord.length → F.Pt) :
    movedRevCupState D F (sort := sort) b π c = mergedMovedRevCupState D (R.toMergedFrame full) b π c := by
  funext s
  unfold movedRevCupState mergedMovedRevCupState
  rw [MergedFrame.frameRightFwd_eq_fwdProd (R.toMergedFrame full) (fun j => π (c j)) b]
  have e : (fun j => frameRightState D F (litSlotState D F (π (c j)) (b j))) =
      fun j => (R.toMergedFrame full).frameRight (π (c j)) (b j) :=
    funext fun j => frameRightState_lit_eq D F R full (π (c j)) (b j)
  rw [e]
  rfl

/-- The one-slot moved reversed cup state of a slot placement is that of its merged frame. -/
theorem movedRevCupFrameOne_eq {p₁ : ℕ} {τ₁ : Fin p₁ → D.sorts} (c : Fin D.slotWord.length → F.Pt)
    (a a' : SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁) :
    movedRevCupFrameOne D F (sort := sort) b π c a a' =
      mergedMovedRevCupFrameOne D (R.toMergedFrame full) b π c a a' := by
  unfold movedRevCupFrameOne mergedMovedRevCupFrameOne
  rw [movedRevCupState_eq D F b π R full c, R.toMergedFrame_cablePass full]
  rfl

/-- The moved reversed code cup matrix of a slot placement is the moved reversed cup matrix of its
merged frame. -/
theorem slotMovedRevCupMat_eq {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    slotMovedRevCupMat D F (sort := sort) b π τ₁ τ₂ = mergedMovedRevCupMat D (R.toMergedFrame full) b π τ₁ τ₂ := by
  ext a a'
  rw [mergedMovedRevCupMat_apply_of_cup D (R.toMergedFrame full) b π (SlotResolution.toMergedFrame_cup R full)
    τ₁ τ₂ a a']
  simp only [slotMovedRevCupMat, Matrix.of_apply]
  by_cases h : (fun i => a.2.2.1 (Fin.natAdd D.slotWord.length i)) = a'.2.2.1
  · rw [ite_eq_left h]
    refine Eq.trans ?_ (ite_eq_left h).symm
    exact Finset.sum_congr rfl fun c _ => by
      rw [movedRevCupFrameOne_eq D F b π R full c, R.toMergedFrame_cablePass full]
  · rw [ite_eq_right h]
    exact (ite_eq_right h).symm

/-- **The moved reversed cups of a slot resolution are the moved reversed cups of its merged frame.** -/
theorem slotMovedRevCupPB_eq {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    slotMovedRevCupPB D F (sort := sort) b π τ₁ τ₂ = mergedMovedRevCupPB D (R.toMergedFrame full) b π τ₁ τ₂ := by
  show (slotMovedRevCupMat D F (sort := sort) b π τ₁ τ₂).submatrix _ _ =
    (mergedMovedRevCupMat D (R.toMergedFrame full) b π τ₁ τ₂).submatrix _ _
  rw [slotMovedRevCupMat_eq D F b π R full τ₁ τ₂]
  rfl

end CopyCups

/-! ## The moved cups as members -/

section Placement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp))
  (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))
  (comul : ∀ s, copyMatrix (F.X s) ∈ Rp.currentCodeMapBank (shores (S.codeWord s))
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (currents (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s)))
    (S.codeChart s) (orderedProductChart (S.codeChart s) (S.codeChart s)))
  (πs : D.sorts ≃ D.sorts) (πx : ∀ s, F.X s ≃ F.X (πs s))
  (transfer : ∀ s, codeTransfer πs πx s ∈ Rp.currentCodeMapBank (shores (S.codeWord s))
    (shores (S.codeWord (πs s))) (currents (S.codeWord s)) (currents (S.codeWord (πs s))) (S.codeChart s)
    (S.codeChart (πs s)))

/-- **A moved line merged into a slot from the left**: a code line of the sort `s`, transferred to the sort `πs s`
and merged into the slot `i` from the left. -/
def movedLeftMergeMat (i : Fin (n + 2)) (s : D.sorts) : Matrix (F.Tup sort) (F.X s × F.Tup sort) ℂ :=
  Matrix.of fun t' xt => frameLeftState D F (litSlotState D F (ptMove πs πx ⟨s, xt.1⟩) i) t' xt.2

/-- **A moved line merged into a slot from the right.** -/
def movedRightMergeMat (i : Fin (n + 2)) (s : D.sorts) : Matrix (F.Tup sort) (F.Tup sort × F.X s) ℂ :=
  Matrix.of fun t' tx => frameRightState D F (litSlotState D F (ptMove πs πx ⟨s, tx.2⟩) i) t' tx.1

/-- **A moved code cup merged into a slot from the left**: the cup of the code `s`, its right end transferred to the
code `πs s` and merged into the slot `i` from the left; the new line beside the frame carries the left end. -/
def movedCupMergeMat (i : Fin (n + 2)) (s : D.sorts) : Matrix (F.X s × F.Tup sort) (F.Tup sort) ℂ :=
  Matrix.of fun ct t => frameLeftState D F (litSlotState D F (ptMove πs πx ⟨s, ct.1⟩) i) ct.2 t

/-- **A moved code cup merged into a slot from the right**: the cup of the code `s`, one end transferred to the code
`πs s` and merged into the slot `i` from the right; the frame beside the new line carrying the other end. -/
def movedRightCupMat (i : Fin (n + 2)) (s : D.sorts) : Matrix (F.Tup sort × F.X s) (F.Tup sort) ℂ :=
  Matrix.of fun tc t => frameRightState D F (litSlotState D F (ptMove πs πx ⟨s, tc.2⟩) i) tc.1 t

/-- **A moved code cup merged into a slot from the left is the cup of the line with diagonal weights**, merged from the
left by the literal states of the moved points at the slot. -/
theorem movedCupMergeMat_eq (i : Fin (n + 2)) (s : D.sorts) :
    movedCupMergeMat sort πs πx i s = (codeLineCoords D F).cupLeftMat
      (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
      (fun c => frameLeftState D F (litSlotState D F (ptMove πs πx c) i)) s := by
  rw [LineCoords.cupLeftMat_delta]
  rfl

/-- **A moved code cup merged into a slot from the right is the cup of the line with diagonal weights**, merged from
the right by the literal states of the moved points at the slot. -/
theorem movedRightCupMat_eq (i : Fin (n + 2)) (s : D.sorts) :
    movedRightCupMat sort πs πx i s = (codeLineCoords D F).cupRightMat
      (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
      (fun c => frameRightState D F (litSlotState D F (ptMove πs πx c) i)) s := by
  rw [LineCoords.cupRightMat_delta]
  rfl

namespace SlotPlacementData

include mul cross unitC transfer in
/-- **A moved line merged into a slot from the left is a member** when the transfer of its code is. -/
theorem movedLeftMerge_mem (i : Fin (n + 2)) (s : D.sorts) (h : sort i = πs s) :
    movedLeftMergeMat sort πs πx i s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.codeWord s)) (shores (S.frameWord sort))) (shores (S.frameWord sort))
      (Fin.append (currents (S.codeWord s)) (currents (S.frameWord sort))) (currents (S.frameWord sort))
      (orderedProductChart (S.codeChart s) (S.frameChart sort)) (S.frameChart sort) := by
  have wF := frameCableChart_wire (fun i => S.codeWord (sort i)) (fun i => S.codeChart (sort i))
    (fun i => S.codeWire (sort i))
  have fI := frameCableChart_isometry (fun i => S.codeWord (sort i)) (fun i => S.codeChart (sort i))
    (fun i => S.codeIso (sort i))
  have tr := Rp.currentCodeMapBank_parallel (transfer s) wF
  have ser := Rp.currentCodeMapBank_series (by convert orderedProductChart_isometry _ _ (S.codeIso (πs s)) fI) tr
    (S.leftMergeAt_mem sort mul cross unitC i (πs s) h)
  refine (congrArg (· ∈ _) ?_).mp ser
  ext t' ⟨x, t⟩
  simp only [leftMergeAt, movedLeftMergeMat, codeTransfer, ptMove, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single (πx s x) (fun y hy => Finset.sum_eq_zero fun u _ => by simp [hy])]
  rw [Fintype.sum_eq_single t (fun u hu => by simp [hu])]
  simp

include mul cross unitC transfer in
/-- **A moved line merged into a slot from the right is a member** when the transfer of its code is. -/
theorem movedRightMerge_mem (i : Fin (n + 2)) (s : D.sorts) (h : sort i = πs s) :
    movedRightMergeMat sort πs πx i s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.frameWord sort)) (shores (S.codeWord s))) (shores (S.frameWord sort))
      (Fin.append (currents (S.frameWord sort)) (currents (S.codeWord s))) (currents (S.frameWord sort))
      (orderedProductChart (S.frameChart sort) (S.codeChart s)) (S.frameChart sort) := by
  have wF := frameCableChart_wire (fun i => S.codeWord (sort i)) (fun i => S.codeChart (sort i))
    (fun i => S.codeWire (sort i))
  have fI := frameCableChart_isometry (fun i => S.codeWord (sort i)) (fun i => S.codeChart (sort i))
    (fun i => S.codeIso (sort i))
  have tr := Rp.currentCodeMapBank_parallel wF (transfer s)
  have ser := Rp.currentCodeMapBank_series (by convert orderedProductChart_isometry _ _ fI (S.codeIso (πs s))) tr
    (S.rightMergeAt_mem sort mul cross unitC i (πs s) h)
  refine (congrArg (· ∈ _) ?_).mp ser
  ext t' ⟨t, x⟩
  simp only [rightMergeAt, movedRightMergeMat, codeTransfer, ptMove, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single t (fun u hu => Finset.sum_eq_zero fun y _ => by simp [hu])]
  rw [Fintype.sum_eq_single (πx s x) (fun y hy => by simp [hy])]
  simp

include mul cross unitC comul transfer in
/-- **A moved cup merged into a slot from the left is a member** from the frame to the new line beside the frame. -/
theorem movedCupMerge_mem (i : Fin (n + 2)) (s : D.sorts) (h : sort i = πs s) :
    movedCupMergeMat sort πs πx i s ∈ Rp.currentCodeMapBank
      (shores (S.frameWord sort)) (Fin.append (shores (S.codeWord s)) (shores (S.frameWord sort)))
      (currents (S.frameWord sort)) (Fin.append (currents (S.codeWord s)) (currents (S.frameWord sort)))
      (S.frameChart sort) (orderedProductChart (S.codeChart s) (S.frameChart sort)) := by
  rw [movedCupMergeMat_eq]
  exact (S.toLine sort).cupLeft_mem (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
    (fun c => frameLeftState D F (litSlotState D F (ptMove πs πx c) i)) s (S.copyCup_mem unitC comul s)
    (S.movedLeftMerge_mem sort mul cross unitC πs πx transfer i s h)

include mul cross unitC comul transfer in
/-- **A moved cup merged into a slot from the right is a member** from the frame to the frame beside the new line. -/
theorem movedRightCup_mem (i : Fin (n + 2)) (s : D.sorts) (h : sort i = πs s) :
    movedRightCupMat sort πs πx i s ∈ Rp.currentCodeMapBank
      (shores (S.frameWord sort)) (Fin.append (shores (S.frameWord sort)) (shores (S.codeWord s)))
      (currents (S.frameWord sort)) (Fin.append (currents (S.frameWord sort)) (currents (S.codeWord s)))
      (S.frameChart sort) (orderedProductChart (S.frameChart sort) (S.codeChart s)) := by
  rw [movedRightCupMat_eq]
  exact (S.toLine sort).cupRight_mem (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
    (fun c => frameRightState D F (litSlotState D F (ptMove πs πx c) i)) s (S.copyCup_mem unitC comul s)
    (S.movedRightMerge_mem sort mul cross unitC πs πx transfer i s h)

end SlotPlacementData

namespace SlotPlacementData

end SlotPlacementData

variable (adj : Rp.AdjointClosed)

namespace SlotPlacementData

end SlotPlacementData

variable (slotOf : Fin D.slotWidth → Fin (n + 2)) (hρ : ∀ j, sort (lineSlot D slotOf j) = resSorts D j)

namespace SlotPlacementData

include mul cross unitC comul transfer hρ in
/-- **The moved code cups of the labelled resolution are a member** (Lemma 13.27 and Section 14 rule 3): the right end
of the cup of the line `j`, transferred by the transfer of the sorts, merged from the left into the slot `b' j`. -/
theorem placement_movedCups (b' : Fin D.slotWord.length → Fin (n + 2))
    (hb' : ∀ j, sort (b' j) = πs (sort (lineSlot D slotOf j))) {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts)
    (τ₂ : Fin p₂ → D.sorts) :
    bankMem D F sort (S.placement sort) (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.tensor (.letter (.inl ⟨p₁ + D.slotWord.length, Fin.append τ₁ (resSorts D)⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (slotMovedCupPB D F (sort := sort) b' (ptMove πs πx) τ₁ τ₂) := by
  rw [slotMovedCupPB_eq_line]
  exact (S.toLine sort).placement_cups (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
    (fun c c' h => ite_eq_right fun e => h (congrArg Sigma.fst e)) (resSorts D)
    (fun j c => frameLeftState D F (litSlotState D F (ptMove πs πx c) (b' j))) (fun j => by
      have h := S.movedCupMerge_mem sort mul cross unitC comul πs πx transfer (b' j) (resSorts D j)
        ((hb' j).trans (congrArg πs (hρ j)))
      rw [movedCupMergeMat_eq] at h
      exact h) τ₁ τ₂

include mul cross unitC comul adj transfer hρ in
/-- **The moved code cups of the labelled reversed resolution are a member** (Lemma 13.27 and Section 14 rule 3): the
left end of the cup of the line `j`, transferred by the transfer of the sorts, merged into the unit state at the slot
`b' j`. -/
theorem placement_movedRevCups (b' : Fin D.slotWord.length → Fin (n + 2))
    (hb' : ∀ j, sort (b' j) = πs (sort (lineSlot D slotOf j))) {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts)
    (τ₂ : Fin p₂ → D.sorts) :
    bankMem D F sort (S.placement sort) (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨D.slotWord.length + p₂, Fin.append (resSorts D) τ₂⟩)))
      (slotMovedRevCupPB D F (sort := sort) b' (ptMove πs πx) τ₁ τ₂) := by
  rw [slotMovedRevCupPB_eq_line]
  exact (S.toLine sort).placement_revCups (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
    (linePassOf (F := F) (sort := sort)) (S.linePassOf_mem sort cross adj)
    (fun c c' h => ite_eq_right fun e => h (congrArg Sigma.fst e)) (F.frameMul sort) (F.frameUnit sort)
    (palette_frameMul F S.codeWord S.codeChart S.codeIso S.codeWire mul cross sort)
    (palette_frameUnit (fun i => S.codeWord (sort i)) (fun i => S.codeChart (sort i)) (fun i => unitC (sort i)))
    (F.linePass sort) (fun s a c => (linePass_same sort s a.2 c.1 a.1 c.2).symm) (resSorts D)
    (fun j c => frameRightState D F (litSlotState D F (ptMove πs πx c) (b' j)))
    (fun j c h => by
      show frameRightState D F (litSlotState D F (ptMove πs πx c) (b' j)) = 0
      rw [litSlotState_eq_zero sort (ptMove πs πx c) (b' j) (by
        change πs c.1 ≠ sort (b' j)
        rw [hb' j, hρ j]
        exact fun e => h (πs.injective e))]
      ext t' t
      simp [frameRightState])
    (fun j => by
      have h := S.movedRightCup_mem sort mul cross unitC comul πs πx transfer (b' j) (resSorts D j)
        ((hb' j).trans (congrArg πs (hρ j)))
      rw [movedRightCupMat_eq] at h
      exact h) τ₁ τ₂

end SlotPlacementData

end Placement

end SymPlGH.Evaluation.Odd.Record
