module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResRevCupCore
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResCupBase

/-!
# The code cups of the labelled reversed resolution and their readings (Lemma 13.27, Lemma 15.23)

Lemma 13.27, Theorem 13.16 (on the full frame the product is taken slotwise, the symmetries interleaving
the factors; the frame product of two references with their blocks, the first block passing the second
reference by code crossings), Lemma 15.23.

At the member frame opened by the slot readers of a slot resolution, the field `resRev` of `PhysicalClosure` holds
for the code legs on the slots by one generator, `slotResRevCupMat`: one code cup for each global slot `j`, nested
in the gap between the two references. The new leg of the line `j` is read on the SECOND reference: the right end
of the cup passes the cable of the second reference (the code-line passage `cablePass'` of the product of two
references) and becomes line `j` at the front of the block of the second reference; the left ends of the cups are
merged into a frame unit placed in the gap (the state `revCupState`: the unit right-multiplied by the images of the
points at the slots `lineSlot j`), which is multiplied into the first reference from its right, the lines of the
first block passing the cable of that state (`revCupFrameOne`, the frame product with code-line passage). In the
plane the cups are nested and cross nothing; the code lines cross only frame cables, by the supplied passages.

The opening reads the leg line `j` by the right merge into the second frame at the slot of its leg value, after the
passage: this is the LEFT merge of the point into that slot (`SlotResolution.lineProd_pass`,
`SlotResolution.mul_lineProd_left`); the state multiplies the first frame on the right by the forward product of
the right merges (`SlotResolution.mul_fwdProd_right`). By `SlotResolution.sum_rightLeft_tests_fwd` and
`tests_resRev` the opened generator is the labelled reversed resolution.

This file holds the cups (`mergedResRevCupMat`, `mergedResRevCupPB`, `slotResRevCupMat`, `slotResRevCupPB`), the
state of the cups and the reading of the new lines on the second reference (`mergedRevCup_frame_two`,
`revCup_frame_two`) and of the state on the first reference for a slot resolution (`revCupState_col`,
`revCup_frame_one`, `revCups_entry`). The factorization through the openings and the realization by the single member
are in `SlotResRevCup`, as the moved reversed cups of `MergedMovedCups` at the places of the lines.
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

variable {L : ExactFieldPresentation} (D : RecordDatum L) (laws : D.Laws)

/-- The column tensor commutes with linear combinations in its second argument. -/
theorem columnTensor_sum_smul {X ι' : Type} [Fintype ι'] (a : Matrix X Unit ℂ) (v : ι' → ℂ)
    (b : ι' → Matrix X Unit ℂ) :
    columnTensor a (∑ s, v s • b s) = ∑ s, v s • columnTensor a (b s) := by
  ext ⟨x, y⟩ u
  simp only [columnTensor_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring
/-- A four-fold sum can be reordered. -/
theorem sum_swap14 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (G : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, G a b c d = ∑ d, ∑ b, ∑ c, ∑ a, G a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, G a b c d = ∑ b, ∑ a, ∑ c, ∑ d, G a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, G a b c d := Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, G a b c d :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ c, ∑ a, G a b c d := Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, ∑ a, G a b c d := Finset.sum_comm


/-- The legs of a first block followed by a second block with `W` new legs at its front: the new legs moved to the
front. -/
def resRevLegs (p₁ W p₂ : ℕ) : Fin (p₁ + (W + p₂)) ≃ Fin (W + (p₁ + p₂)) :=
  finSumFinEquiv.symm.trans (((Equiv.refl (Fin p₁)).sumCongr finSumFinEquiv.symm).trans
    ((Equiv.sumAssoc (Fin p₁) (Fin W) (Fin p₂)).symm.trans
      (((Equiv.sumComm (Fin p₁) (Fin W)).sumCongr (Equiv.refl (Fin p₂))).trans
        ((Equiv.sumAssoc (Fin W) (Fin p₁) (Fin p₂)).trans
          (((Equiv.refl (Fin W)).sumCongr finSumFinEquiv).trans finSumFinEquiv)))))

/-- The sorts at the reversed resolution legs are the appended sorts. -/
theorem resRevLegs_sorts {σ' : Type} {p₁ W p₂ : ℕ} (τ₁ : Fin p₁ → σ') (τr : Fin W → σ') (τ₂ : Fin p₂ → σ')
    (i : Fin (p₁ + (W + p₂))) :
    Fin.append τ₁ (Fin.append τr τ₂) i = Fin.append τr (Fin.append τ₁ τ₂) (resRevLegs p₁ W p₂ i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [resRevLegs]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [resRevLegs]
    · simp [resRevLegs]

/-- The reversed resolution leg equivalence sends a middle leg to its position. -/
theorem resRevLegs_symm_castAdd (p₁ W p₂ : ℕ) (j : Fin W) :
    (resRevLegs p₁ W p₂).symm (Fin.castAdd (p₁ + p₂) j) = Fin.natAdd p₁ (Fin.castAdd p₂ j) := by
  rw [Equiv.symm_apply_eq]
  simp [resRevLegs]

/-- The reversed resolution leg equivalence sends a left leg to its position. -/
theorem resRevLegs_symm_natAdd_left (p₁ W p₂ : ℕ) (a : Fin p₁) :
    (resRevLegs p₁ W p₂).symm (Fin.natAdd W (Fin.castAdd p₂ a)) = Fin.castAdd (W + p₂) a := by
  rw [Equiv.symm_apply_eq]
  simp [resRevLegs]

/-- The reversed resolution leg equivalence sends a right leg to its position. -/
theorem resRevLegs_symm_natAdd_right (p₁ W p₂ : ℕ) (b : Fin p₂) :
    (resRevLegs p₁ W p₂).symm (Fin.natAdd W (Fin.natAdd p₁ b)) = Fin.natAdd p₁ (Fin.natAdd W b) := by
  rw [Equiv.symm_apply_eq]
  simp [resRevLegs]

/-- A double sum of a scalar times a product is the scalar times the product of the sums. -/
theorem sum_sum_mul_mul {α β : Type} [Fintype α] [Fintype β] (k : ℂ) (A : α → ℂ) (B : β → ℂ) :
    ∑ a, ∑ b, k * (A a * B b) = k * ((∑ a, A a) * (∑ b, B b)) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

/-- **The full-frame right merges of a block are the ordered product of the right merges**, line `0` first. -/
theorem _root_.SymPlGH.Evaluation.Frames.MergedFrame.frameRightFwd_eq_fwdProd {σ : Type} [Fintype σ]
    [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (MF : MergedFrame σ slots k) :
    ∀ {W : ℕ} (x : Fin W → MF.P) (js : Fin W → MF.Q),
      MF.frameRightFwd x js = fwdProd (fun j => MF.frameRight (x j) (js j)) := by
  intro W
  induction W with
  | zero => intro x js; rfl
  | succ W ih =>
    intro x js
    show MF.frameRight (x 0) (js 0) * MF.frameRightFwd (Fin.tail x) (Fin.tail js) =
      MF.frameRight (x 0) (js 0) * fwdProd (fun j : Fin W => MF.frameRight (x j.succ) (js j.succ))
    rw [ih (Fin.tail x) (Fin.tail js)]
    rfl

/-- **The left merges of a list, line `0` first, commute with the merges of a block.** -/
theorem _root_.SymPlGH.Evaluation.Frames.MergedFrame.leftFwd_mul_lineProd {σ : Type} [Fintype σ]
    [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (MF : MergedFrame σ slots k) :
    ∀ {W : ℕ} (c : Fin W → MF.P) (b : Fin W → MF.Q) {p : ℕ} (x : Fin p → MF.P) (js : Fin p → MF.Q),
      MF.leftFwd c b * MF.merges.lineProd x js = MF.merges.lineProd x js * MF.leftFwd c b := by
  intro W
  induction W with
  | zero =>
    intro c b p x js
    show 1 * MF.merges.lineProd x js = MF.merges.lineProd x js * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  | succ W ih =>
    intro c b p x js
    show MF.slotLeft (c 0) (b 0) * MF.leftFwd (Fin.tail c) (Fin.tail b) * MF.merges.lineProd x js =
      MF.merges.lineProd x js * (MF.slotLeft (c 0) (b 0) * MF.leftFwd (Fin.tail c) (Fin.tail b))
    rw [Matrix.mul_assoc, ih (Fin.tail c) (Fin.tail b) x js, ← Matrix.mul_assoc, MF.slotLeft_mul_lineProd,
      Matrix.mul_assoc]

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s)

/-- **The state of the cups on the first side**: the frame unit right-multiplied, on the full frame, by the images
of the line coordinates at the places of the lines (line `0` outermost). -/
def mergedRevCupState (c : Fin D.slotWord.length → MF.P) : MF.T → ℂ :=
  fun s => (MF.frameRightFwd c (lineSlot D slotOf) * frameStateCol MF.frameUnit) s ()

/-- **The state multiplied into the first reference from its right**: the lines of the first block pass the cable
of the state, then the frame product. -/
def mergedRevCupFrameOne {p₁ : ℕ} {τ₁ : Fin p₁ → D.sorts} (c : Fin D.slotWord.length → MF.P)
    (a b : SlotPB D MF.sortP (T := MF.T) τ₁) : ℂ :=
  ∑ t'', MF.frameMul a.1 (b.1, t'') * ∑ s, mergedRevCupState D MF slotOf c s * MF.cablePass p₁ a.2.1 t'' b.2.1 s

/-- **The code cups of the labelled reversed resolution** on physical coordinates: for line coordinates `c` on the left
ends and `c'` on the right ends of the cups, weighted by the code cups, the first reference multiplied on its right by
the state of `c`, and the lines carrying `c'` passing the cable of the second reference to the front of its block. -/
def mergedResRevCupMat {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (SlotPB D MF.sortP (T := MF.T) τ₁ × SlotPB D MF.sortP (T := MF.T) (Fin.append (resSorts D) τ₂))
      (SlotPB D MF.sortP (T := MF.T) τ₁ × SlotPB D MF.sortP (T := MF.T) τ₂) ℂ :=
  Matrix.of fun a b =>
    if (fun i => a.2.2.1 (Fin.natAdd D.slotWord.length i)) = b.2.2.1 then
      ∑ c, ∑ c', (∏ j, MF.cup (c j) (c' j)) * mergedRevCupFrameOne D MF slotOf c a.1 b.1 *
        MF.cablePass D.slotWord.length (fun j => a.2.2.1 (Fin.castAdd p₂ j)) a.2.1 c' b.2.1
    else 0

/-- The code cups of the labelled reversed resolution on the numbered physical coordinates. -/
abbrev mergedResRevCupPB {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₁)) ×
        Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) (Fin.append (resSorts D) τ₂))))
      (Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₁)) ×
        Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₂))) ℂ :=
  (mergedResRevCupMat D MF slotOf τ₁ τ₂).submatrix
    (Prod.map (slotPB D MF.sortP τ₁) (slotPB D MF.sortP (Fin.append (resSorts D) τ₂)))
    (Prod.map (slotPB D MF.sortP τ₁) (slotPB D MF.sortP τ₂))

/-- **For codes whose cup is the identity** (the COPY codes) the reversed cups carry the same line coordinates on
both ends. -/
theorem mergedResRevCupMat_apply_of_cup (hcup : ∀ c c', MF.cup c c' = if c = c' then 1 else 0) {p₁ p₂ : ℕ}
    (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts)
    (a : SlotPB D MF.sortP (T := MF.T) τ₁ × SlotPB D MF.sortP (T := MF.T) (Fin.append (resSorts D) τ₂))
    (b : SlotPB D MF.sortP (T := MF.T) τ₁ × SlotPB D MF.sortP (T := MF.T) τ₂) :
    mergedResRevCupMat D MF slotOf τ₁ τ₂ a b =
      if (fun i => a.2.2.1 (Fin.natAdd D.slotWord.length i)) = b.2.2.1 then
        ∑ c, mergedRevCupFrameOne D MF slotOf c a.1 b.1 *
          MF.cablePass D.slotWord.length (fun j => a.2.2.1 (Fin.castAdd p₂ j)) a.2.1 c b.2.1
      else 0 := by
  simp only [mergedResRevCupMat, Matrix.of_apply]
  split_ifs
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c (fun c' _ hc' => ?_) (by simp)]
    · rw [Finset.prod_eq_one (fun j _ => by rw [hcup, ite_eq_left rfl]), one_mul]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hc'
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hcup, ite_eq_right fun e => hj e.symm]), zero_mul,
        zero_mul]
  · rfl

/-- `m(η ⊗ y) = y`. -/
theorem merged_unit_mul_col (y : Matrix (Fin D.rdim) Unit ℂ) : MF.Fr.mul * columnTensor MF.unitCol y = y := by
  rw [← MergedFrame.mulLeft_vec, MF.leftUnit_one, Matrix.one_mul]

/-- `m(y ⊗ η) = y`. -/
theorem merged_col_mul_unit (y : Matrix (Fin D.rdim) Unit ℂ) : MF.Fr.mul * columnTensor y MF.unitCol = y := by
  rw [← MergedFrame.mulRight_vec, MF.rightUnit_one, Matrix.one_mul]

/-- A state of the full frame read through `ιᴴ` is the sum of the compressed frame vectors. -/
theorem merged_adj_col_eq_sum (v : MF.T → ℂ) : MF.ιᴴ * frameStateCol v = ∑ s, v s • MF.frameCol s := by
  ext r u
  simp [Matrix.mul_apply, Matrix.sum_apply, frameStateCol, MergedFrame.frameCol, frameColOf,
    Matrix.conjTranspose_apply, mul_comm]

include typed in
/-- **The cups on the second reference**: the lines carrying `c`, after passing the cable of the second reference,
read by the opening at the slots of their leg values, are the left merges of `c` into those slots (forward
product). -/
theorem mergedRevCup_frame_two {p₂ : ℕ} (τ₂ : Fin p₂ → D.sorts) (r₂ : D.Reg)
    (w₂ : TypedLegs (slotLegs D) (Fin.append (resSorts D) τ₂)) (t₂ : MF.T)
    (x₂ : TypedPoints D MF.sortP τ₂) (c : Fin D.slotWord.length → MF.P) :
    ∑ a₂ : SlotPB D MF.sortP (T := MF.T) (Fin.append (resSorts D) τ₂),
        lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.append (resSorts D) τ₂) (r₂, w₂) a₂ *
          (if (fun i => a₂.2.1 (Fin.natAdd D.slotWord.length i)) = x₂.1 then
            MF.cablePass D.slotWord.length (fun j => a₂.2.1 (Fin.castAdd p₂ j)) a₂.1 c t₂ else 0) =
      (MF.leftFwd c (legSlots D slotOf (resSorts D) (TypedLegs.left w₂)) *
        (MF.merges.lineProd x₂.1 (legSlots D slotOf τ₂ (TypedLegs.right w₂)) * MF.frameCol t₂)) r₂ () := by
  set ju := legSlots D slotOf (resSorts D) (TypedLegs.left w₂) with hju
  set j₂ := legSlots D slotOf τ₂ (TypedLegs.right w₂) with hj₂
  -- the right side
  have hR : MF.leftFwd c (legSlots D slotOf (resSorts D) (TypedLegs.left w₂)) *
      (MF.merges.lineProd x₂.1 j₂ * MF.frameCol t₂) =
      ∑ c' : Fin D.slotWord.length → MF.P, ∑ t' : MF.T, MF.cablePass D.slotWord.length c' t' c t₂ •
        (MF.merges.lineProd x₂.1 j₂ * (MF.merges.lineProd c' ju * MF.frameCol t')) := by
    have hcomm : MF.leftFwd c (legSlots D slotOf (resSorts D) (TypedLegs.left w₂)) * MF.merges.lineProd x₂.1 j₂ =
        MF.merges.lineProd x₂.1 j₂ * MF.leftFwd c (legSlots D slotOf (resSorts D) (TypedLegs.left w₂)) := by
      exact MF.leftFwd_mul_lineProd c _ x₂.1 j₂
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
    have h1 := MF.mul_lineProd_left c ju MF.unitCol (MF.frameCol t₂)
    rw [MF.leftUnit_one, Matrix.one_mul, MF.lineProd_pass] at h1
    rw [← h1]
    simp only [merged_unit_mul_col, Matrix.mul_sum, Matrix.mul_smul]
  rw [hR, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [mergedTBO_eq_frameCol, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_subtype_of_vanish (fun y : Fin (D.slotWord.length + p₂) → MF.P =>
      ∀ l, MF.sortP (y l) = Fin.append (resSorts D) τ₂ l)
    (fun y => ∑ t' : MF.T, (MF.merges.lineProd y (legSlots D slotOf (Fin.append (resSorts D) τ₂) w₂) *
        MF.frameCol t') r₂ () *
      (if (fun i => y (Fin.natAdd D.slotWord.length i)) = x₂.1 then
        MF.cablePass D.slotWord.length (fun j => y (Fin.castAdd p₂ j)) t' c t₂ else 0))
    (fun y hy => Finset.sum_eq_zero fun t' _ => by
      rw [LineMerges.lineProd_eq_zero_of_untyped _ MF.sortP MF.sortQ (fun c j h => MF.z_zero c j h) y _
          (fun h => hy fun l => by rw [h l]; exact typed _ _ (w₂.2 l)),
        Matrix.zero_mul, Matrix.zero_apply, zero_mul])]
  rw [← (Fin.appendEquiv D.slotWord.length p₂).sum_comp, Fintype.sum_prod_type]
  have hap : ∀ (c' : Fin D.slotWord.length → MF.P) (y₂ : Fin p₂ → MF.P),
      (Fin.appendEquiv D.slotWord.length p₂) (c', y₂) = Fin.append c' y₂ :=
    fun c' y₂ => funext fun a => Fin.appendEquiv_apply D.slotWord.length p₂ (c', y₂) a
  simp only [hap, Fin.append_left, Fin.append_right]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_eq_single x₂.1 (fun y₂ _ h => Finset.sum_eq_zero fun t' _ => by
    rw [ite_eq_right h, mul_zero]) (by simp)]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [ite_eq_left rfl, legSlots_append, LineMerges.lineProd_append, Matrix.mul_assoc, mul_comm]

end Merged

section Copy

variable (F : CodeFamily D.sorts) {n : ℕ} {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (hslot : Function.Injective slotOf)

local notation "S" => R.slotReaders full

/-- **The state of the cups on the first side**: the frame unit right-multiplied, on the full frame, by the literal
states of the points at the slots of the lines (line `0` outermost). -/
def revCupState (c : Fin D.slotWord.length → F.Pt) : F.Tup sort → ℂ :=
  fun s => ((fwdProd (fun j => frameRightState D F (sort := sort) (litSlotState D F (c j) (lineSlot D slotOf j))) :
      Matrix (F.Tup sort) (F.Tup sort) ℂ) *
    (Matrix.of (fun (t : F.Tup sort) (_ : Unit) => F.frameUnit sort t) : Matrix (F.Tup sort) Unit ℂ)) s ()

/-- **The state multiplied into the first reference from its right**: the lines of the first block pass the cable
of the state, then the frame product. -/
def revCupFrameOne {p₁ : ℕ} {τ₁ : Fin p₁ → D.sorts} (c : Fin D.slotWord.length → F.Pt)
    (a b : SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁) : ℂ :=
  ∑ t'', F.frameMul sort a.1 (b.1, t'') *
    ∑ s, revCupState D F (sort := sort) slotOf c s * F.cablePass' sort p₁ a.2.1 t'' b.2.1 s

/-- **The code cups of the labelled reversed resolution** on physical coordinates: for points `c` on the cups, the
first reference multiplied on its right by the state of the cups (`revCupFrameOne`), and the lines carrying `c`
passing the cable of the second reference to the front of its block. -/
def slotResRevCupMat {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁ ×
        SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) (Fin.append (resSorts D) τ₂))
      (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁ ×
        SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₂) ℂ :=
  Matrix.of fun a b =>
    if (fun i => a.2.2.1 (Fin.natAdd D.slotWord.length i)) = b.2.2.1 then
      ∑ c, revCupFrameOne D F (sort := sort) slotOf c a.1 b.1 *
        F.cablePass' sort D.slotWord.length (fun j => a.2.2.1 (Fin.castAdd p₂ j)) a.2.1 c b.2.1
    else 0

/-- The code cups of the labelled reversed resolution on the numbered physical coordinates. -/
abbrev slotResRevCupPB {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁)) ×
        Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) (Fin.append (resSorts D) τ₂))))
      (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁)) ×
        Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₂))) ℂ :=
  (slotResRevCupMat D F (sort := sort) slotOf τ₁ τ₂).submatrix
    (Prod.map (slotPB D (Sigma.fst : F.Pt → D.sorts) τ₁)
      (slotPB D (Sigma.fst : F.Pt → D.sorts) (Fin.append (resSorts D) τ₂)))
    (Prod.map (slotPB D (Sigma.fst : F.Pt → D.sorts) τ₁) (slotPB D (Sigma.fst : F.Pt → D.sorts) τ₂))

/-- `m(y ⊗ η) = y` on frame columns. -/
theorem col_mul_unit (y : Matrix (Fin D.rdim) Unit ℂ) :
    F.compMulOf sort R.ι * columnTensor y R.unitCol = y := by
  rw [mul_columnTensor_right, R.specialDaggerFrobenius.rightUnit, Matrix.one_mul]

/-- The right merges of the full frame by literal point states are the full-frame right merges of the merged
frame. -/
theorem frameRightState_lit_eq (c : F.Pt) (i : Fin (n + 2)) :
    frameRightState D F (litSlotState D F c i) = (R.toMergedFrame full).frameRight c i := by
  rw [frameRightState_eq]
  rfl

/-- The state of the cups of a slot resolution is the state of the cups of its merged frame. -/
theorem revCupState_eq (c : Fin D.slotWord.length → F.Pt) :
    revCupState D F (sort := sort) slotOf c = mergedRevCupState D (R.toMergedFrame full) slotOf c := by
  funext s
  unfold revCupState mergedRevCupState
  rw [MergedFrame.frameRightFwd_eq_fwdProd (R.toMergedFrame full) c (lineSlot D slotOf)]
  have e : (fun j => frameRightState D F (litSlotState D F (c j) (lineSlot D slotOf j))) =
      fun j => (R.toMergedFrame full).frameRight (c j) (lineSlot D slotOf j) :=
    funext fun j => frameRightState_lit_eq D F R full (c j) (lineSlot D slotOf j)
  rw [e]
  rfl

/-- The one-slot reversed cup frame state is the merged one. -/
theorem revCupFrameOne_eq {p₁ : ℕ} {τ₁ : Fin p₁ → D.sorts} (c : Fin D.slotWord.length → F.Pt)
    (a b : SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁) :
    revCupFrameOne D F (sort := sort) slotOf c a b = mergedRevCupFrameOne D (R.toMergedFrame full) slotOf c a b := by
  unfold revCupFrameOne mergedRevCupFrameOne
  rw [revCupState_eq D F R full slotOf c, R.toMergedFrame_cablePass full]
  rfl

/-- The slot reversed resolution cup matrix is the merged one. -/
theorem slotResRevCupMat_eq {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    slotResRevCupMat D F (sort := sort) slotOf τ₁ τ₂ = mergedResRevCupMat D (R.toMergedFrame full) slotOf τ₁ τ₂ := by
  ext a b
  rw [mergedResRevCupMat_apply_of_cup D (R.toMergedFrame full) slotOf (SlotResolution.toMergedFrame_cup R full)
    τ₁ τ₂ a b]
  simp only [slotResRevCupMat, Matrix.of_apply]
  by_cases h : (fun i => a.2.2.1 (Fin.natAdd D.slotWord.length i)) = b.2.2.1
  · rw [ite_eq_left h]
    refine Eq.trans ?_ (ite_eq_left h).symm
    exact Finset.sum_congr rfl fun c _ => by
      rw [revCupFrameOne_eq D F R full slotOf c, R.toMergedFrame_cablePass full]
  · rw [ite_eq_right h]
    exact (ite_eq_right h).symm

/-- The slot reversed resolution cup block matrix is the merged one. -/
theorem slotResRevCupPB_eq {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    slotResRevCupPB D F (sort := sort) slotOf τ₁ τ₂ = mergedResRevCupPB D (R.toMergedFrame full) slotOf τ₁ τ₂ := by
  show (slotResRevCupMat D F (sort := sort) slotOf τ₁ τ₂).submatrix _ _ =
    (mergedResRevCupMat D (R.toMergedFrame full) slotOf τ₁ τ₂).submatrix _ _
  rw [slotResRevCupMat_eq D F R full slotOf τ₁ τ₂]
  rfl

end Copy

end SymPlGH.Evaluation.Odd.Record
