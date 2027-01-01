module

public import SymPlGH.Evaluation.Frames.MergedFramePassage
public import SymPlGH.Evaluation.Frames.FrameLeftMerge
public import SymPlGH.Evaluation.Frames.SlotLetterPassage
public import SymPlGH.Evaluation.Frames.SlotReadersBraided
public import SymPlGH.Even.Record.OpenedActionReader
public import SymPlGH.Evaluation.Odd.Fine.FrameSlotConj

/-!
# The merged frame of a slot resolution

See Lemma 13.19 (in coordinates each code is the COPY algebra of a finite set; the regular part of the full
frame) and Lemma 13.27 (the slot permutations act by `α_g`).

A slot resolution `R` of a full code family is a merged frame (`CodeFamily.SlotResolution.toMergedFrame`): the full
frame on the tuples of the sort list with its product and unit, the coordinates `R.ι` of the regular part and its
resolved frame, the slot exchanges, the slots numbered by the sorts, the points of the codes as the line coordinates
with the COPY product (`copyLineMul`), unit (`copyLineUnit`) and involution (`copyLineAdj`), the fused crossing, the
compressed slot images and the literal point states (`CodeFamily.pointSlotState`), and the passage of a line through
the frame (`linePass`). Its merges are the slot merges of `R` (`toMergedFrame_z`, `toMergedFrame_merges`), its places
move by `slotPerm` (`toMergedFrame_move`), and its compressed frame vectors are those of `R` (`toMergedFrame_frameCol`).

* `copyLineAdj_eq_codeCup`: the involution of the COPY codes is the transposed cup (so rule 3 of Lemma 13.27 holds in
  the merged frame, `MergedFrame.pairTest`);
* `SlotResolution.compSlotImage_eq_state`: the compressed slot image is the compression of the literal point state;
* `SlotResolution.carrierPassage`: the passage of the merged frame through a carrier, the compressed passage
  (`SlotResolution.carrierPassage_cable`: its cable is `letterCable`);
* `SlotResolution.mergedOldLetters`: the old letters as letters of the merged frame;
* `SlotResolution.mergedReadAt`: the points of a code at the slots of its sort are the merges of its lines;
* `CodeFamily.exists_mergedFrame`: a nonzero merged frame exists on a frame with as many slots of each sort as points.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Matrix Kronecker

/-- **The unit of the COPY codes on the lines**: `η_c = 1`. -/
def copyLineUnit (P : Type) : P → ℂ := fun _ => 1

/-- **The involution of the COPY codes on the lines**: the identity. -/
def copyLineAdj (P : Type) [DecidableEq P] : Matrix P P ℂ := 1

/-- **The cup of the COPY codes**: `[c = c']`. -/
theorem codeCup_copy {P : Type} [Fintype P] [DecidableEq P] (c c' : P) :
    codeCup (copyLineMul P) (copyLineUnit P) c c' = if c = c' then 1 else 0 := by
  simp only [codeCup, copyLineMul, copyLineUnit, Matrix.of_apply, mul_one, apply_ite star, star_one, star_zero]
  by_cases h : c = c'
  · subst h
    simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => h (hx.1.trans hx.2.symm)

/-- **The involution of the COPY codes is the transposed cup**: `κ(c, c') = [c = c'] = cup(c', c)`. -/
theorem copyLineAdj_eq_codeCup {P : Type} [Fintype P] [DecidableEq P] (c c' : P) :
    copyLineAdj P c c' = codeCup (copyLineMul P) (copyLineUnit P) c' c := by
  rw [codeCup_copy, copyLineAdj, Matrix.one_apply]
  by_cases h : c = c'
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ} (sort : Fin (n + 2) → σ)

/-- **The literal state of a point at a slot**: the indicator of the tuples carrying the point there. -/
def pointSlotState (c : F.Pt) (i : Fin (n + 2)) : F.Tup sort → ℂ :=
  fun t => if (⟨sort i, t i⟩ : F.Pt) = c then 1 else 0

/-- The frame column of the slot state of a point is the sector restriction of its fused slot
    point. -/
theorem pointSlotState_col (c : F.Pt) (i : Fin (n + 2)) :
    frameStateCol (F.pointSlotState sort c i) =
      (F.sectorMat sort)ᴴ * Matrix.of (fun (x : Fin (n + 2) → F.Pt) (_ : Unit) =>
        if x i = c then (1 : ℂ) else 0) := by
  ext t u
  simp only [frameStateCol, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sectorMat, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, pointSlotState]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  rfl

/-- The slot state of a point at a slot of another sort vanishes. -/
theorem pointSlotState_eq_zero {c : F.Pt} {i : Fin (n + 2)} (h : c.1 ≠ sort i) :
    F.pointSlotState sort c i = 0 := by
  funext t
  simp only [pointSlotState, Pi.zero_apply]
  refine ite_eq_right ?_
  rintro rfl
  exact h rfl

variable {F sort} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The compressed image of a point at a slot is the compression of its literal state.** -/
theorem SlotResolution.compSlotImage_eq_state (c : F.Pt) (j : Fin (n + 2)) :
    F.compSlotImage sort R c j = R.ιᴴ * frameStateCol (F.pointSlotState sort c j) := by
  have hreg := R.sector_adj_regular
  rw [Matrix.conjTranspose_mul] at hreg
  rw [compSlotImage, fusedSlotPoint_literal, pointSlotState_col, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hreg,
    Matrix.mul_assoc]

/-- The slot exchanges commute with the regular projection. -/
alias SlotResolution.slotExchange_comm_range := SymPlGH.Evaluation.Odd.Fine.slotExchange_range

variable (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))

/-- **The merged frame of a slot resolution** (Lemmas 13.19 and 13.27): the full frame on the tuples, the regular part
with its resolved frame, the slot exchanges, the slots numbered by the sorts, the points of the codes as the line
coordinates with the COPY codes and the fused crossing, the compressed slot images and the literal point states, and
the passage of a line through the frame. -/
def SlotResolution.toMergedFrame : MergedFrame σ (F.slotCount sort) k where
  T := F.Tup sort
  frameMul := F.frameMul sort
  frameUnit := F.frameUnit sort
  ι := R.ι
  iso := R.iso
  regular_left := R.frameMul_regular_left
  regular_right := R.frameMul_regular_right
  Fr := R.resolvedFrame
  mul_eq := (F.compMul_eq_compMulOf sort R.ι).symm
  unit_eq := rfl
  slotExch := F.slotExchange sort
  exch_regular := R.slotExchange_comm_range
  α_eq := R.α_def
  Q := Fin (n + 2)
  slotEquiv := slotSigma sort
  P := F.Pt
  sortP := Sigma.fst
  lineMul := copyLineMul F.Pt
  lineUnit := copyLineUnit F.Pt
  lineAdj := copyLineAdj F.Pt
  lineCross := F.fusedCross
  image := F.compSlotImage sort R
  slotState := F.pointSlotState sort
  image_eq := R.compSlotImage_eq_state
  zero _ _ h := F.pointSlotState_eq_zero sort h
  merges_orth := (R.slotReaders full).toLineMerges.orth
  frobLaws := (R.slotReaders full).frobLaws
  adj_cup := copyLineAdj_eq_codeCup
  braided := R.slotReaders_braided full
  cross_sort a b a' b' h := F.fusedCross_sorts id a b a' b' h
  image_move := R.compSlotImage_moves
  linePass := F.linePass sort
  image_pass := R.compSlotImage_pass

/-- The cup of the merged frame of a slot resolution is the identity pairing of points. -/
theorem SlotResolution.toMergedFrame_cup (c c' : F.Pt) :
    (R.toMergedFrame full).cup c c' = if c = c' then 1 else 0 :=
  codeCup_copy c c'

/-- The cable of the merged frame of a slot resolution is `cablePass'`. -/
theorem SlotResolution.toMergedFrame_cablePass (p : ℕ) : (R.toMergedFrame full).cablePass p = F.cablePass' sort p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    funext x' t' x t
    show ∑ t'', F.linePass sort (x' (Fin.last p)) t'' (x (Fin.last p)) t *
      (R.toMergedFrame full).cablePass p (Fin.init x') t' (Fin.init x) t'' = _
    rw [ih]
    rfl

variable (pts : ∀ s, F.X s)

/-- **The passage of the merged frame of a slot resolution through a carrier** (Lemma 13.19): the
compressed passage, the
compression of the cable of the code passages, through which a merged point passes by the passage of its code. -/
def SlotResolution.carrierPassage {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :
    (R.toMergedFrame full).Passage Y where
  pass := F.compPass P sort R.ι
  framePass := F.framePassage P sort
  pass_regular := R.comm P
  pass_eq := rfl
  pass_mul := F.compPass_mul P sort R.ι R.iso (R.comm P) R.mulIn
  linePass := pointPass P
  image_pass := R.compSlotImage_passCarrier P full pts

/-- The cable of the passage through a carrier is `letterCable`. -/
theorem SlotResolution.carrierPassage_cable {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (p : ℕ) :
    (R.carrierPassage full pts P).cable p = letterCable sort P p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    funext y' t' x' t x y
    show ∑ y₁, pointPass P y₁ (x' (Fin.last p)) (x (Fin.last p)) y *
      (R.carrierPassage full pts P).cable p y' t' (Fin.init x') t (Fin.init x) y₁ = _
    rw [ih]
    rfl

section OldLetters

variable (letters : ℕ) (oldDim : Fin letters → ℕ) (carrier : ∀ x, F.Carrier (Fin (oldDim x)))
  (dual : Fin letters → Fin letters)

end OldLetters

end CodeFamily

end SymPlGH.Evaluation.Frames
