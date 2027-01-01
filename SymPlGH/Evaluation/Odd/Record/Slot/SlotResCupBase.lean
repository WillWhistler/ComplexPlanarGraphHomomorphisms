module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResCupCore
public import SymPlGH.Evaluation.Frames.FrameLeftMerge

/-!
# The code cups of the labelled resolution and their readings (Lemma 13.27 rule 3)

Lemma 13.27 (`d_i = (I_E ⊗ β_i) χ^{-1}` takes a leg on the first side to the second
reference and merges it there), Lemma 13.19 (opened points), Lemma 15.19.

At the member frame opened by the slot readers of a slot resolution, the field `res` of `PhysicalClosure` holds
for the code legs on the slots by one generator, `slotResCupMat`: one code cup for each global slot `j`, used
one after the other (line `0` first). The left end of cup `j` is appended to the block of the first reference
as its last line, carrying the point `c_j`; the right end enters the second reference from its LEFT side and
is merged there into the slot `slotOf j` (a left merge, `slotLeft`). Drawn in the plane, the block of the first
reference ends where the second reference begins, so every cup lies in the gap between the two references and
crosses no line; the merges into the slots happen inside the frames.

The opening reads the new line `j` of the first block by the right merge into the slot of its leg value `u_j`;
the opened generator is therefore `∑_c ∏_j slotRight(c_j, slotOf u_j) ⊗ ∏_j slotLeft(c_j, slotOf j)`, which is
the labelled resolution at `u` (`cups_res`, from `SlotResolution.sum_rightLeft_tests` and `tests_res`). The left
merges commute with the right merges of the lines of the second block (`slotLeft_mul_slotRight`).

This file holds the cups (`mergedResCupMat`, `mergedResCupPB`, `slotResCupMat`, `slotResCupPB`), the reading of the
cups (`mergedCups_res`, `cups_res`) and of their new lines on the first reference (`mergedCup_frame_one`,
`cup_frame_one`). The factorization through the openings and the realization by the single member are in
`SlotResCup`, as the moved cups of `MergedMovedCups` at the places of the lines.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition PhysicalFrame Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

section Cups

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

end Cups

variable {L : ExactFieldPresentation} (D : RecordDatum L) (laws : D.Laws)

/-- The resolution leg equivalence sends a middle leg to its position. -/
theorem resLegs_symm_castAdd (p₁ W p₂ : ℕ) (j : Fin W) :
    (resLegs p₁ W p₂).symm (Fin.castAdd (p₁ + p₂) j) = Fin.castAdd p₂ (Fin.natAdd p₁ j) := by
  rw [Equiv.symm_apply_eq]
  simp [resLegs]

/-- The resolution leg equivalence sends a left leg to its position. -/
theorem resLegs_symm_natAdd_left (p₁ W p₂ : ℕ) (i : Fin p₁) :
    (resLegs p₁ W p₂).symm (Fin.natAdd W (Fin.castAdd p₂ i)) = Fin.castAdd p₂ (Fin.castAdd W i) := by
  rw [Equiv.symm_apply_eq]
  simp [resLegs]

/-- The resolution leg equivalence sends a right leg to its position. -/
theorem resLegs_symm_natAdd_right (p₁ W p₂ : ℕ) (i : Fin p₂) :
    (resLegs p₁ W p₂).symm (Fin.natAdd W (Fin.natAdd p₁ i)) = Fin.natAdd (p₁ + W) i := by
  rw [Equiv.symm_apply_eq]
  simp [resLegs]

/-- **The full-frame left merges of a block are the ordered product of the left merges**, line `0` last. -/
theorem _root_.SymPlGH.Evaluation.Frames.MergedFrame.frameLeftRev_eq_revProd {σ : Type} [Fintype σ]
    [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (MF : MergedFrame σ slots k) :
    ∀ {W : ℕ} (x : Fin W → MF.P) (js : Fin W → MF.Q),
      MF.frameLeftRev x js = revProd (fun j => MF.frameLeft (x j) (js j)) := by
  intro W
  induction W with
  | zero => intro x js; rfl
  | succ W ih =>
    intro x js
    show MF.frameLeftRev (Fin.tail x) (Fin.tail js) * MF.frameLeft (x 0) (js 0) =
      revProd (fun j : Fin W => MF.frameLeft (x j.succ) (js j.succ)) * MF.frameLeft (x 0) (js 0)
    rw [ih (Fin.tail x) (Fin.tail js)]
    rfl

/-- The blocks of the slot permutations are typed. -/
theorem ofSlots_resBlock_mem (g : D.Perms) (j : Fin D.slotWord.length) :
    (RecordCodeLegs.ofSlots D (le_refl _) laws).resBlock g j ∈ slotLegs D (resSorts D j) := by
  change D.slotBlock (le_refl _) g (Fin.cast D.length_slotWord j) ∈ slotLegs D (D.slotWord.get j)
  rw [RecordDatum.get_slotWord]
  exact D.slotBlock_typed (le_refl _) g _

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)

/-- **The left merges of the cups into the second frame**, on the full frame: the right end of the cup of the line
`j` carries the line coordinate `c'_j`, merged from the left into the place of the line, weighted by the code cups
with the line coordinates `c` of the left ends. -/
def mergedCupFrame (c : Fin D.slotWord.length → MF.P) : Matrix MF.T MF.T ℂ :=
  ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) • MF.frameLeftRev c' (lineSlot D slotOf)

/-- **The code cups of the labelled resolution** on physical coordinates: the first block gets one new last line for
each global slot, carrying a line coordinate; the frame of the second reference is multiplied on the left by the
cup-weighted left merges at the places of the lines; the first frame and the lines of the second block are
unchanged. -/
def mergedResCupMat {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (SlotPB D MF.sortP (T := MF.T) (Fin.append τ₁ (resSorts D)) × SlotPB D MF.sortP (T := MF.T) τ₂)
      (SlotPB D MF.sortP (T := MF.T) τ₁ × SlotPB D MF.sortP (T := MF.T) τ₂) ℂ :=
  Matrix.of fun a b =>
    if a.1.1 = b.1.1 ∧ (fun i => a.1.2.1 (Fin.castAdd D.slotWord.length i)) = b.1.2.1 ∧ a.2.2.1 = b.2.2.1 then
      mergedCupFrame D MF slotOf (fun j => a.1.2.1 (Fin.natAdd p₁ j)) a.2.1 b.2.1
    else 0

/-- The code cups of the labelled resolution on the numbered physical coordinates. -/
abbrev mergedResCupPB {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) (Fin.append τ₁ (resSorts D)))) ×
        Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₂)))
      (Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₁)) ×
        Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₂))) ℂ :=
  (mergedResCupMat D MF slotOf τ₁ τ₂).submatrix
    (Prod.map (slotPB D MF.sortP (Fin.append τ₁ (resSorts D))) (slotPB D MF.sortP τ₂))
    (Prod.map (slotPB D MF.sortP τ₁) (slotPB D MF.sortP τ₂))

variable (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)

include laws hslot typed in
/-- **The code cups read the labelled resolution**: the code cups between the merges of the new lines into the first
frame at the places of their leg values `u` and the left merges into the second frame at the places of the lines are
`res u` (Lemma 13.27 rule 3, `MergedFrame.cups_rev`, `mergedTests_res`). -/
theorem mergedCups_res (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    (hact : MergedActionTie D MF slotOf) (onto : ∀ j, ∃ u, u ∈ slotLegs D (MF.sortQ j) ∧ slotOf u = j)
    (u : TypedLegs (slotLegs D) (resSorts D)) :
    ∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) •
        (MF.merges.lineProd c (legSlots D slotOf (resSorts D) u) ⊗ₖ MF.leftRev c' (lineSlot D slotOf)) =
      ((RecordCodeLegs.ofSlots D (le_refl _) laws).res u.1).map L.complexEmbedding := by
  rw [MF.cups_rev]
  exact mergedTests_res D laws MF slotOf typed hslot onto hmul hact u

/-- **For codes whose cup is the identity** (the COPY codes) the cup-weighted left merges are the left merges of the
line coordinates of the left ends. -/
theorem mergedCupFrame_of_cup (hcup : ∀ c c', MF.cup c c' = if c = c' then 1 else 0)
    (c : Fin D.slotWord.length → MF.P) :
    mergedCupFrame D MF slotOf c = MF.frameLeftRev c (lineSlot D slotOf) := by
  unfold mergedCupFrame
  rw [Finset.sum_eq_single c (fun c' _ hc' => ?_) (by simp)]
  · rw [Finset.prod_eq_one (fun j _ => by rw [hcup, ite_eq_left rfl]), one_smul]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hc'
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hcup, ite_eq_right fun e => hj e.symm]), zero_smul]

include typed in
/-- **The cups on the first reference**: the new lines of the first block, read by the opening, are the right
merges of their points into the slots of their leg values after the reading of the old lines. -/
theorem mergedCup_frame_one {p₁ : ℕ} (τ₁ : Fin p₁ → D.sorts) (r₁ : D.Reg)
    (w : TypedLegs (slotLegs D) (Fin.append τ₁ (resSorts D))) (t₁ : MF.T)
    (x₁ : TypedPoints D MF.sortP τ₁) (G : (Fin D.slotWord.length → MF.P) → ℂ) :
    ∑ a₁ : SlotPB D MF.sortP (T := MF.T) (Fin.append τ₁ (resSorts D)),
        lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.append τ₁ (resSorts D)) (r₁, w) a₁ *
          (if a₁.1 = t₁ ∧ (fun i => a₁.2.1 (Fin.castAdd D.slotWord.length i)) = x₁.1 then
            G (fun j => a₁.2.1 (Fin.natAdd p₁ j)) else 0) =
      ∑ c, (MF.merges.lineProd c (legSlots D slotOf (resSorts D) (TypedLegs.right w)) *
        MF.merges.lineProd x₁.1 (legSlots D slotOf τ₁ (TypedLegs.left w)) * MF.ιᴴ) r₁ t₁ * G c := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hcol : ∀ xx : TypedPoints D MF.sortP (Fin.append τ₁ (resSorts D)),
      ∑ t : MF.T, lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.append τ₁ (resSorts D)) (r₁, w)
          (t, xx) * (if t = t₁ ∧ (fun i => xx.1 (Fin.castAdd D.slotWord.length i)) = x₁.1 then
            G (fun j => xx.1 (Fin.natAdd p₁ j)) else 0) =
        (MF.merges.lineProd xx.1 (legSlots D slotOf (Fin.append τ₁ (resSorts D)) w) * MF.ιᴴ) r₁ t₁ *
          (if (fun i => xx.1 (Fin.castAdd D.slotWord.length i)) = x₁.1 then
            G (fun j => xx.1 (Fin.natAdd p₁ j)) else 0) := by
    intro xx
    simp only [ite_and, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ t₁]
    simp only [Finset.mem_univ, ite_true, lineTBO_apply]
  simp only [hcol]
  rw [sum_subtype_of_vanish (fun y : Fin (p₁ + D.slotWord.length) → MF.P =>
      ∀ l, MF.sortP (y l) = Fin.append τ₁ (resSorts D) l)
    (fun y => (MF.merges.lineProd y (legSlots D slotOf (Fin.append τ₁ (resSorts D)) w) * MF.ιᴴ) r₁ t₁ *
      (if (fun i => y (Fin.castAdd D.slotWord.length i)) = x₁.1 then G (fun j => y (Fin.natAdd p₁ j)) else 0))
    (fun y hy => by
      rw [LineMerges.lineProd_eq_zero_of_untyped _ MF.sortP MF.sortQ (fun c j h => MF.z_zero c j h) y _
          (fun h => hy fun l => by rw [h l]; exact typed _ _ (w.2 l)),
        Matrix.zero_mul, Matrix.zero_apply, zero_mul])]
  rw [← (Fin.appendEquiv p₁ D.slotWord.length).sum_comp, Fintype.sum_prod_type]
  have hap : ∀ (y₁ : Fin p₁ → MF.P) (c : Fin D.slotWord.length → MF.P),
      (Fin.appendEquiv p₁ D.slotWord.length) (y₁, c) = Fin.append y₁ c :=
    fun y₁ c => funext fun a => Fin.appendEquiv_apply p₁ D.slotWord.length (y₁, c) a
  simp only [hap, Fin.append_left, Fin.append_right]
  rw [Finset.sum_eq_single x₁.1 (fun y₁ _ h => Finset.sum_eq_zero fun c _ => by rw [ite_eq_right h, mul_zero])
    (by simp)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [legSlots_append, LineMerges.lineProd_append, ite_eq_left rfl]

end Merged

section Copy

variable (F : CodeFamily D.sorts) {n : ℕ} {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (hslot : Function.Injective slotOf)

/-- The literal state of the point `c` at the slot `i`: the indicator of the tuples with `c` there. -/
def litSlotState (c : F.Pt) (i : Fin (n + 2)) : F.Tup sort → ℂ :=
  fun t => if (⟨sort i, t i⟩ : F.Pt) = c then 1 else 0

/-- The left multiplication of the frame by a frame state. -/
def frameLeftState (v : F.Tup sort → ℂ) : Matrix (F.Tup sort) (F.Tup sort) ℂ :=
  Matrix.of fun t' t => ∑ u, F.frameMul sort t' (u, t) * v u

/-- The right multiplication of the frame by a frame state. -/
def frameRightState (v : F.Tup sort → ℂ) : Matrix (F.Tup sort) (F.Tup sort) ℂ :=
  Matrix.of fun t' t => ∑ u, F.frameMul sort t' (t, u) * v u

/-- The left merges of the points `c` into the second frame, line `0` first, uncompressed. -/
def resCupFrameFull (c : Fin D.slotWord.length → F.Pt) : Matrix (F.Tup sort) (F.Tup sort) ℂ :=
  revProd (fun j => frameLeftState D F (litSlotState D F (c j) (lineSlot D slotOf j)))

/-- The left frame state of `v` is the frame product applied to the left unit insertion of the
    column of `v`. -/
theorem frameLeftState_eq (v : F.Tup sort → ℂ) :
    frameLeftState D F v = F.frameMul sort * insertLeftUnit (Matrix.of fun (t : F.Tup sort) (_ : Unit) => v t) := by
  ext t' t
  rw [mul_insertLeftUnit_apply]
  rfl

/-- The right frame state of `v` is the frame product applied to the right unit insertion of the
    column of `v`. -/
theorem frameRightState_eq (v : F.Tup sort → ℂ) :
    frameRightState D F v = F.frameMul sort * insertRightUnit (Matrix.of fun (t : F.Tup sort) (_ : Unit) => v t) := by
  ext t' t
  rw [mul_insertRightUnit_apply]
  rfl

/-- **The code cups of the labelled resolution** on physical coordinates: the first block gets one new last
line for each global slot, carrying a point; the frame of the second reference is multiplied on the left by
the images of these points at the slots of the lines; the first frame and the lines of the second block are
unchanged. -/
def slotResCupMat {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) (Fin.append τ₁ (resSorts D)) ×
        SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₂)
      (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁ ×
        SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₂) ℂ :=
  Matrix.of fun a b =>
    if a.1.1 = b.1.1 ∧ (fun i => a.1.2.1 (Fin.castAdd D.slotWord.length i)) = b.1.2.1 ∧ a.2.2.1 = b.2.2.1 then
      resCupFrameFull D F (sort := sort) slotOf (fun j => a.1.2.1 (Fin.natAdd p₁ j)) a.2.1 b.2.1
    else 0

/-- The code cups of the labelled resolution on the numbered physical coordinates. -/
abbrev slotResCupPB {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) (Fin.append τ₁ (resSorts D)))) ×
        Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₂)))
      (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁)) ×
        Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₂))) ℂ :=
  (slotResCupMat D F (sort := sort) slotOf τ₁ τ₂).submatrix
    (Prod.map (slotPB D (Sigma.fst : F.Pt → D.sorts) (Fin.append τ₁ (resSorts D)))
      (slotPB D (Sigma.fst : F.Pt → D.sorts) τ₂))
    (Prod.map (slotPB D (Sigma.fst : F.Pt → D.sorts) τ₁) (slotPB D (Sigma.fst : F.Pt → D.sorts) τ₂))

/-- The left merges of the full frame by literal point states are the full-frame left merges of the merged frame. -/
theorem frameLeftState_lit_eq (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (c : F.Pt)
    (i : Fin (n + 2)) :
    frameLeftState D F (litSlotState D F c i) = (R.toMergedFrame full).frameLeft c i := by
  rw [frameLeftState_eq]
  rfl

/-- The left merges of the cups of a slot resolution are the cup-weighted left merges of its merged frame (the cups
of the COPY codes are `[c = c']`). -/
theorem resCupFrameFull_eq (c : Fin D.slotWord.length → F.Pt) :
    resCupFrameFull D F (sort := sort) slotOf c = mergedCupFrame D (R.toMergedFrame full) slotOf c := by
  refine Eq.trans ?_ (mergedCupFrame_of_cup D (R.toMergedFrame full) slotOf
    (SlotResolution.toMergedFrame_cup R full) c).symm
  refine Eq.trans ?_ (MergedFrame.frameLeftRev_eq_revProd (R.toMergedFrame full) c (lineSlot D slotOf)).symm
  unfold resCupFrameFull
  congr 1
  funext j
  exact frameLeftState_lit_eq D F R full (c j) (lineSlot D slotOf j)

/-- The slot resolution cup matrix is the merged resolution cup matrix. -/
theorem slotResCupMat_eq {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    slotResCupMat D F (sort := sort) slotOf τ₁ τ₂ = mergedResCupMat D (R.toMergedFrame full) slotOf τ₁ τ₂ := by
  ext a b
  simp only [slotResCupMat, mergedResCupMat, Matrix.of_apply, resCupFrameFull_eq D F R full slotOf]
  rfl

/-- The slot resolution cup block matrix is the merged one. -/
theorem slotResCupPB_eq {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    slotResCupPB D F (sort := sort) slotOf τ₁ τ₂ = mergedResCupPB D (R.toMergedFrame full) slotOf τ₁ τ₂ := by
  show (slotResCupMat D F (sort := sort) slotOf τ₁ τ₂).submatrix _ _ =
    (mergedResCupMat D (R.toMergedFrame full) slotOf τ₁ τ₂).submatrix _ _
  rw [slotResCupMat_eq D F R full slotOf τ₁ τ₂]
  rfl

local notation "S" => R.slotReaders full

end Copy

end SymPlGH.Evaluation.Odd.Record
