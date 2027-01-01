module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotRdField
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPassageField
public import SymPlGH.Evaluation.Odd.Record.PhysicalLegsComplex

/-!
# The labelled readers realized in the member frame of a merged frame

Lemma 13.19 (opened points: the coaction of a reader puts the point of the letter on a new
leg merged into the slot of the reader), Lemmas 15.19 and 15.16.

The field `rd` of `PhysicalClosure` for the code legs on the slots (`RecordCodeLegs.ofSlots`), for readers read on
the legs of reader words. At a slot of any sort `s`, the physical coaction `mergedRdPBAt` reads the letter at a line
coordinate of `s` and puts it on a new line at the END of the block of the reference; the leg bijection `rdLegs` moves
that last leg to the front, where `PhysHolds` places the new legs. Its opening is the labelled line reader
`mergedLineRdC` (the line reader `mergedLineRd`, `Σ_c z_{c,j} ⊗ ρ_c` at the slot of the leg, zero off the sort) after
the opening (`mergedRdPBAt_factor`), so the labelled line reader is realized (`mergedMemberFrame_lineRd`, in the
complex form `PhysHoldsC`). Products of line readers along a word of sorts (`legProdS`) are the products of the
labelled line readers at the global slots of their legs (`legProdC_lineRd`); when the readers of the datum are these
products, the labelled readers are realized (`mergedMemberFrame_rd`).

For a slot resolution the coactions are `slotRdPB` (`slotRdPB_eq`, by `rfl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily PhysicalFrame SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-- The legs of a block with one new leg at its end, the new leg moved to the front. -/
def rdLegs (p : ℕ) : Fin ((p + 1) + 0) ≃ Fin (1 + (p + 0)) :=
  (finCongr (Nat.add_zero (p + 1))).trans ((finRotate (p + 1)).trans (finCongr (by omega)))

/-- The reader leg equivalence sends a shifted leg back to its position. -/
theorem rdLegs_symm_natAdd (p : ℕ) (i : Fin (p + 0)) :
    ((rdLegs p).symm (Fin.natAdd 1 i)).val = i.val := by
  have hi : i.val < p := by have := i.isLt; omega
  have : (rdLegs p) ⟨i.val, by omega⟩ = Fin.natAdd 1 i := by
    ext
    simp only [rdLegs, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
    rw [coe_finRotate_of_ne_last]
    · simp; omega
    · intro h; have := congrArg Fin.val h; simp at this; omega
  rw [← this, Equiv.symm_apply_apply]

/-- The reader leg equivalence sends the new leg to the last position. -/
theorem rdLegs_symm_castAdd (p : ℕ) (j : Fin 1) :
    ((rdLegs p).symm (Fin.castAdd (p + 0) j)).val = p := by
  have : (rdLegs p) ⟨p, by omega⟩ = Fin.castAdd (p + 0) j := by
    ext
    simp only [rdLegs, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
    have e : (Fin.cast (Nat.add_zero (p + 1)) ⟨p, by omega⟩ : Fin (p + 1)) = Fin.last p := Fin.ext (by simp)
    rw [e, finRotate_last]
    have := j.isLt
    simp
  rw [← this, Equiv.symm_apply_apply]

variable {L : ExactFieldPresentation} (D : RecordDatum L)

/-- The reader legs at the last position have the sort `s`. -/
theorem rdLegs_sort_last {p : ℕ} (τ : Fin p → D.sorts) (s : D.sorts) (k : Fin ((p + 1) + 0)) (hk : k.val = p) :
    Fin.append (Fin.snoc τ s : Fin (p + 1) → D.sorts) (Fin.elim0 : Fin 0 → D.sorts) k = s := by
  have : k = Fin.castAdd 0 (Fin.last p) := Fin.ext (by simp [hk])
  rw [this, Fin.append_left, Fin.snoc_last]

/-- The reader legs below the last position have the sorts of `τ`. -/
theorem rdLegs_sort_lt {p : ℕ} (τ : Fin p → D.sorts) (s : D.sorts) (k : Fin ((p + 1) + 0)) (hk : k.val < p) :
    Fin.append (Fin.snoc τ s : Fin (p + 1) → D.sorts) (Fin.elim0 : Fin 0 → D.sorts) k = τ ⟨k.val, hk⟩ := by
  calc Fin.append (Fin.snoc τ s : Fin (p + 1) → D.sorts) (Fin.elim0 : Fin 0 → D.sorts) k
      = Fin.append (Fin.snoc τ s : Fin (p + 1) → D.sorts) (Fin.elim0 : Fin 0 → D.sorts)
          (Fin.castAdd 0 (Fin.castSucc ⟨k.val, hk⟩)) := rfl
    _ = τ ⟨k.val, hk⟩ := by rw [Fin.append_left, Fin.snoc_castSucc]

/-- The sorts of a block with a new last leg of sort `s`, read through `rdLegs`: the new leg first. -/
theorem rdLegs_sorts {p : ℕ} (τ : Fin p → D.sorts) (s : D.sorts) (i : Fin ((p + 1) + 0)) :
    Fin.append (Fin.snoc τ s : Fin (p + 1) → D.sorts) (Fin.elim0 : Fin 0 → D.sorts) i =
      Fin.append (fun _ : Fin 1 => s) (Fin.append τ (Fin.elim0 : Fin 0 → D.sorts)) (rdLegs p i) := by
  obtain ⟨j, rfl⟩ := (rdLegs p).symm.surjective i
  rw [Equiv.apply_symm_apply]
  refine Fin.addCases (fun j₀ => ?_) (fun j₁ => ?_) j
  · rw [Fin.append_left, rdLegs_sort_last D τ s _ (rdLegs_symm_castAdd p j₀)]
  · have hv := rdLegs_symm_natAdd p j₁
    have hj : j₁.val < p := by have := j₁.isLt; omega
    rw [Fin.append_right, rdLegs_sort_lt D τ s _ (hv ▸ hj)]
    have e : j₁ = Fin.castAdd 0 ⟨j₁.val, hj⟩ := Fin.ext rfl
    conv_rhs => rw [e, Fin.append_left]
    exact congrArg τ (Fin.ext hv)

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

/-! ### The coaction at a slot of any sort -/

/-- **The coaction of a reader at a sort `s`** on physical coordinates: the letter is read at the line coordinate
`c` by `ρ c`, and `c` is put on a new line of sort `s` at the end of the block. -/
def mergedRdMatAt (s : D.sorts) (a : Fin D.letters) (ρ : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
    {p : ℕ} (τ : Fin p → D.sorts) :
    Matrix (SlotPB D MF.sortP (T := MF.T) (Fin.snoc τ s) × Fin (D.letterDim a))
      (SlotPB D MF.sortP (T := MF.T) τ × Fin (D.letterDim a)) ℂ :=
  Matrix.of fun a' b => if a'.1.1 = b.1.1 ∧ Fin.init a'.1.2.1 = b.1.2.1 then
    ρ (a'.1.2.1 (Fin.last p)) a'.2 b.2 else 0

include typed in
/-- **The opening of the coaction at a sort is the line reader after the opening**. -/
theorem mergedTBO_rdAt (s : D.sorts) (a : Fin D.letters)
    (ρ : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
    {p : ℕ} (τ : Fin p → D.sorts) (r : D.Reg)
    (wt : TypedLegs (slotLegs D) (Fin.snoc τ s : Fin (p + 1) → D.sorts))
    (b : SlotPB D MF.sortP (T := MF.T) τ) (y' y : Fin (D.letterDim a)) :
    ∑ a', lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.snoc τ s) (r, wt) a' *
        mergedRdMatAt D MF s a ρ τ (a', y') (b, y) =
      ∑ c, ρ c y' y * (MF.z c (slotOf (wt.1 (Fin.last p))) *
        (MF.merges.lineProd b.2.1 (legSlots D slotOf τ (TypedLegs.initSnoc wt)) * MF.frameCol b.1)) r () := by
  obtain ⟨t, x⟩ := b
  have hvan : ∀ z : Fin (p + 1) → MF.P,
      ¬ (∀ l, MF.sortP (z l) = (Fin.snoc τ s : Fin (p + 1) → D.sorts) l) →
      MF.merges.lineProd z (legSlots D slotOf (Fin.snoc τ s) wt) = 0 := by
    intro z hz
    refine LineMerges.lineProd_eq_zero_of_untyped _ MF.sortP MF.sortQ (fun c j h => MF.z_zero c j h) z _
      fun h => hz fun l => ?_
    rw [h l]
    exact typed _ _ (wt.2 l)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t (fun t' _ ht => Finset.sum_eq_zero fun x'' _ => by
      simp [mergedRdMatAt, ht]) (by simp)]
  simp only [mergedTBO_eq_frameCol D MF slotOf, mergedRdMatAt, Matrix.of_apply, true_and]
  rw [sum_subtype_of_vanish (fun z : Fin (p + 1) → MF.P =>
      ∀ l, MF.sortP (z l) = (Fin.snoc τ s : Fin (p + 1) → D.sorts) l)
    (fun z => (MF.merges.lineProd z (legSlots D slotOf (Fin.snoc τ s) wt) * MF.frameCol t) r () *
      (if Fin.init z = x.1 then ρ (z (Fin.last p)) y' y else 0))
    (fun z hz => by rw [hvan z hz, Matrix.zero_mul, Matrix.zero_apply, zero_mul])]
  rw [← (Fin.snocEquiv (fun _ => MF.P)).sum_comp, Fintype.sum_prod_type]
  have hi : ∀ (c : MF.P) (w : Fin p → MF.P), Fin.init ((Fin.snocEquiv fun _ => MF.P) (c, w)) = w :=
    fun c w => by funext i; simp [Fin.snocEquiv, Fin.init]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single x.1 (fun x₀ _ hx => by simp [hi, hx, Fin.init_snoc]) (by simp)]
  have e1 : (Fin.snocEquiv fun _ => MF.P) (c, x.1) = Fin.snoc x.1 c := by
    funext i; simp [Fin.snocEquiv_apply]
  rw [e1, Fin.init_snoc, Fin.snoc_last, ite_eq_left rfl, LineMerges.lineProd_snoc, Fin.snoc_last,
    Fin.init_snoc, Matrix.mul_assoc, mul_comm]
  rfl

/-- The coaction at a sort on the numbered physical coordinates of the member frame. -/
abbrev mergedRdPBAt (s : D.sorts) (a : Fin D.letters)
    (ρ : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ) {p : ℕ} (τ : Fin p → D.sorts) :
    Mat (MMF).dim ((MMF).toPhysical.physWord (.prod .ref (.word [a])) (⟨p, τ⟩, ()))
      ((MMF).toPhysical.physWord (.prod .ref (.word [a])) (⟨p + 1, Fin.snoc τ s⟩, ())) :=
  Matrix.of fun x y => mergedRdMatAt D MF s a ρ τ
    (slotPB D MF.sortP (Fin.snoc τ s) x.1, ((MMF).wordIdxEquiv [a] x.2).1)
      (slotPB D MF.sortP τ y.1, ((MMF).wordIdxEquiv [a] y.2).1)

/-- **The line reader of a letter at a slot of a sort** `Σ_c z_{c,j} ⊗ ρ_c`, at the place `j` of the slot. -/
def mergedLineRd (a : Fin D.letters) (ρ : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
    (s : D.sorts) (i : Fin (D.slots s)) :
    Matrix (D.Reg × WordIdx D.letterDim [a]) (D.Reg × WordIdx D.letterDim [a]) ℂ :=
  Matrix.of fun x y => ∑ c, MF.z c (slotOf (D.globalSlot ⟨s, i⟩)) x.1 y.1 * ρ c x.2.1 y.2.1

/-- **The labelled line reader at a sort**: the line reader at the slot of the leg, zero at a leg off the sort. -/
def mergedLineRdC (a : Fin D.letters) (ρ : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
    (s : D.sorts) (w : Fin 1 → Fin D.slotWidth) :
    Matrix (D.Reg × WordIdx D.letterDim [a]) (D.Reg × WordIdx D.letterDim [a]) ℂ := by
  classical
  exact if h : ∃ i, D.globalSlot ⟨s, i⟩ = w 0 then mergedLineRd D MF slotOf a ρ s (Classical.choose h) else 0

/-- The complex merged line reader at a slot value is the merged line reader. -/
theorem mergedLineRdC_slot (a : Fin D.letters) (ρ : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
    (s : D.sorts) (i : Fin (D.slots s)) (w : Fin 1 → Fin D.slotWidth) (hw : w 0 = D.globalSlot ⟨s, i⟩) :
    mergedLineRdC D MF slotOf a ρ s w = mergedLineRd D MF slotOf a ρ s i := by
  classical
  have h : ∃ i', D.globalSlot ⟨s, i'⟩ = w 0 := ⟨i, hw.symm⟩
  unfold mergedLineRdC
  simp only [h, ↓reduceDIte]
  have e := D.globalSlot_injective ((Classical.choose_spec h).trans hw)
  rw [eq_of_heq (Sigma.mk.inj_iff.mp e).2]

/-- The complex merged line reader vanishes when no slot holds the value. -/
theorem mergedLineRdC_off (a : Fin D.letters) (ρ : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
    (s : D.sorts) (w : Fin 1 → Fin D.slotWidth) (hw : ∀ i, D.globalSlot ⟨s, i⟩ ≠ w 0) :
    mergedLineRdC D MF slotOf a ρ s w = 0 := by
  classical
  have h' : ¬ ∃ i, D.globalSlot ⟨s, i⟩ = w 0 := fun ⟨i, e⟩ => hw i e
  unfold mergedLineRdC
  simp only [h', ↓reduceDIte]

include typed in
/-- **The opening of the physical coaction at a sort is the labelled line reader after the opening**, the new leg
at the end of the block. -/
theorem mergedRdPBAt_factor (s : D.sorts) (a : Fin D.letters)
    (ρ : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ) {p : ℕ} (τ : Fin p → D.sorts) :
    (MMF).toPhysical.opening (.prod .ref (.word [a])) (⟨p + 1, Fin.snoc τ s⟩, ()) *
        mergedRdPBAt D MF slotOf typed hslot Mem s a ρ τ =
      (MMF).toPhysical.withSpectators (s := .prod .ref (.word [a])) (t := .prod .ref (.word [a])) (P := 1)
        (σ := Attach.sorts (MMF).toPhysical (s := .prod .ref (.word [a])) (⟨p, τ⟩, ()))
        (σ' := Attach.sorts (MMF).toPhysical (s := .prod .ref (.word [a])) (⟨p + 1, Fin.snoc τ s⟩, ()))
        (rdLegs p) (mergedLineRdC D MF slotOf a ρ s) *
        (MMF).toPhysical.opening (.prod .ref (.word [a])) (⟨p, τ⟩, ()) := by
  refine Matrix.ext fun ⟨⟨r', y''⟩, w'⟩ ⟨(i : Fin (Fintype.card (SlotPB D MF.sortP
    (T := MF.T) τ))), (yy : Index (MMF).dim ((MMF).toPhysical.lettersWord [a]))⟩ => ?_
  change ∑ z : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T)
        (Fin.snoc τ s))) × Index (MMF).dim ((MMF).toPhysical.lettersWord [a]),
      (lineBlockOpen D MF.merges MF.sortP slotOf MF.ι (Fin.snoc τ s)
          (r', TypedLegs.left w') z.1 * (MMF).toPhysical.lettersChart [a] y'' z.2) *
        mergedRdPBAt D MF slotOf typed hslot Mem s a ρ τ z (i, yy) =
    ∑ x : (D.Reg × WordIdx D.letterDim [a]) × TypedLegs (slotLegs D) (Fin.append τ (Fin.elim0 : Fin 0 → D.sorts)),
      (if (fun j => w'.1 ((rdLegs p).symm (Fin.natAdd 1 j))) = x.2.1 then
        mergedLineRdC D MF slotOf a ρ s (fun j => w'.1 ((rdLegs p).symm (Fin.castAdd (p + 0) j))) (r', y'') x.1
        else 0) *
      (lineBlockOpen D MF.merges MF.sortP slotOf MF.ι τ (x.1.1, TypedLegs.left x.2) i *
        (MMF).toPhysical.lettersChart [a] x.1.2 yy)
  set E := (MMF).wordIdxEquiv [a] with hE
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single (E.symm y'') (fun z₂ _ hz => Finset.sum_eq_zero fun z₁ _ => by
      rw [MemberFrame.lettersChart_apply]
      have : ¬ E z₂ = y'' := fun h => hz (by rw [← h, Equiv.symm_apply_apply])
      simp [← hE, this]) (by simp)]
  simp only [MemberFrame.lettersChart_apply, ← hE, Equiv.apply_symm_apply, ite_true, mul_one]
  have hX : ∀ z₁ : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) (Fin.snoc τ s))),
      lineBlockOpen D MF.merges MF.sortP slotOf MF.ι (Fin.snoc τ s)
          (r', TypedLegs.left w') z₁ * mergedRdPBAt D MF slotOf typed hslot Mem s a ρ τ (z₁, E.symm y'') (i, yy) =
        lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.snoc τ s) (r', TypedLegs.left w')
          (slotPB D MF.sortP (Fin.snoc τ s) z₁) *
        mergedRdMatAt D MF s a ρ τ (slotPB D MF.sortP (Fin.snoc τ s) z₁, y''.1)
          (slotPB D MF.sortP τ i, (E yy).1) := fun z₁ => by
    simp only [mergedRdPBAt, ← hE]
    rfl
  refine (Finset.sum_congr rfl fun z₁ _ => hX z₁).trans ?_
  rw [(slotPB D MF.sortP (Fin.snoc τ s)).sum_comp (fun b =>
      lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.snoc τ s) (r', TypedLegs.left w') b *
        mergedRdMatAt D MF s a ρ τ (b, y''.1) (slotPB D MF.sortP τ i, (E yy).1)),
    mergedTBO_rdAt D MF slotOf typed]
  let ws : TypedLegs (slotLegs D) (Fin.append τ (Fin.elim0 : Fin 0 → D.sorts)) :=
    ⟨fun j => w'.1 ((rdLegs p).symm (Fin.natAdd 1 j)), fun j => by
      have hj : j.val < p := by have := j.isLt; omega
      have e1 : (rdLegs p).symm (Fin.natAdd 1 j) = Fin.castAdd 0 (Fin.castSucc ⟨j.val, hj⟩) :=
        Fin.ext (by simp [rdLegs_symm_natAdd p j])
      have h := w'.2 (Fin.castAdd 0 (Fin.castSucc ⟨j.val, hj⟩))
      change _ ∈ slotLegs D (Fin.append (Fin.snoc τ s : Fin (p + 1) → D.sorts) Fin.elim0 _) at h
      rw [Fin.append_left, Fin.snoc_castSucc] at h
      have e2 : Fin.append τ (Fin.elim0 : Fin 0 → D.sorts) j = τ ⟨j.val, hj⟩ :=
        Fin.append_left τ (Fin.elim0 : Fin 0 → D.sorts) ⟨j.val, hj⟩
      change w'.1 ((rdLegs p).symm (Fin.natAdd 1 j)) ∈ slotLegs D (Fin.append τ (Fin.elim0 : Fin 0 → D.sorts) j)
      rw [e2, e1]
      exact h⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single ws (fun ws' _ h => Finset.sum_eq_zero fun x _ => by
      split_ifs with hc <;> first | exact absurd (Subtype.ext hc).symm h | simp) (by simp)]
  rw [Fintype.sum_prod_type]
  set wl : Fin 1 → Fin D.slotWidth := fun j => w'.1 ((rdLegs p).symm (Fin.castAdd (p + 0) j)) with hwl
  have hy : ∀ r : D.Reg, ∑ y : WordIdx D.letterDim [a],
      (if (fun j => w'.1 ((rdLegs p).symm (Fin.natAdd 1 j))) = ws.1 then
        mergedLineRdC D MF slotOf a ρ s wl (r', y'') (r, y) else 0) *
        (lineBlockOpen D MF.merges MF.sortP slotOf MF.ι τ (r, TypedLegs.left ws) i *
          (if E yy = y then 1 else 0)) =
      mergedLineRdC D MF slotOf a ρ s wl (r', y'') (r, E yy) *
        lineBlockOpen D MF.merges MF.sortP slotOf MF.ι τ (r, TypedLegs.left ws) i := by
    intro r
    rw [Finset.sum_eq_single (E yy) (fun u _ hu => by simp [Ne.symm hu]) (by simp)]
    simp [ws]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun r _ => hy r).symm
  have hlast : (rdLegs p).symm (Fin.castAdd (p + 0) 0) = Fin.castAdd 0 (Fin.last p) :=
    Fin.ext ((rdLegs_symm_castAdd p 0).trans (by simp))
  have hwl0 : wl 0 = (TypedLegs.left w').1 (Fin.last p) := by
    simp only [hwl, hlast]
    rfl
  have hmem : wl 0 ∈ slotLegs D s := by
    have h := w'.2 (Fin.castAdd 0 (Fin.last p))
    change _ ∈ slotLegs D (Fin.append (Fin.snoc τ s : Fin (p + 1) → D.sorts) Fin.elim0 _) at h
    rw [Fin.append_left, Fin.snoc_last] at h
    rw [hwl0]
    exact h
  obtain ⟨i', hi'⟩ := (D.mem_slotLegSet (le_refl _)).mp hmem
  have hg : D.globalSlot ⟨s, i'⟩ = (TypedLegs.left w').1 (Fin.last p) := by
    rw [← hwl0, ← hi']
    exact Fin.ext rfl
  have hws : TypedLegs.left ws = TypedLegs.initSnoc (TypedLegs.left w') := Subtype.ext (funext fun j => by
    have hj : (rdLegs p).symm (Fin.natAdd 1 (Fin.castAdd 0 j)) = Fin.castAdd 0 (Fin.castSucc j) :=
      Fin.ext ((rdLegs_symm_natAdd p (Fin.castAdd 0 j)).trans (by simp))
    change w'.1 ((rdLegs p).symm (Fin.natAdd 1 (Fin.castAdd 0 j))) = w'.1 (Fin.castAdd 0 (Fin.castSucc j))
    rw [hj])
  have hrd' : ∀ r, mergedLineRdC D MF slotOf a ρ s wl (r', y'') (r, E yy) =
      ∑ c, MF.z c (slotOf ((TypedLegs.left w').1 (Fin.last p))) r' r * ρ c y''.1 (E yy).1 := fun r => by
    rw [mergedLineRdC_slot D MF slotOf a ρ s i' wl (hwl0.trans hg.symm), ← hg]
    rfl
  simp only [hrd', hws]
  have hO : ∀ r, lineBlockOpen D MF.merges MF.sortP slotOf MF.ι τ (r, TypedLegs.initSnoc (TypedLegs.left w')) i =
      (MF.merges.lineProd ((slotPB D MF.sortP τ) i).2.1
          (legSlots D slotOf τ (TypedLegs.initSnoc (TypedLegs.left w'))) *
        MF.frameCol ((slotPB D MF.sortP τ) i).1) r () := fun r =>
    mergedTBO_eq_frameCol D MF slotOf τ r _ _ _
  simp only [hO, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

include typed in
/-- **The labelled line reader at a sort is realized** (Lemma 13.19, opened points): the physical coaction at the
sort puts the point of the letter on a new line at the end of the block, when these coactions are members. -/
theorem mergedMemberFrame_lineRd (s : D.sorts) (a : Fin D.letters)
    (ρ : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
    (mem : ∀ {p : ℕ} (τ : Fin p → D.sorts),
      Mem (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord [a]))
        (.tensor (.letter (.inl ⟨p + 1, Fin.snoc τ s⟩)) ((MMF).toPhysical.lettersWord [a]))
        (mergedRdPBAt D MF slotOf typed hslot Mem s a ρ τ)) :
    PhysHoldsC (MMF).toPhysical (s := .prod .ref (.word [a])) (t := .prod .ref (.word [a]))
      (mergedLineRdC D MF slotOf a ρ s) := by
  rintro ⟨⟨p, τ⟩, ⟨⟩⟩
  let G : Diagram (MMF).toPhysical.B.Gen ((MMF).toPhysical.physWord (.prod .ref (.word [a])) (⟨p, τ⟩, ()))
      ((MMF).toPhysical.physWord (.prod .ref (.word [a])) (⟨p + 1, Fin.snoc τ s⟩, ())) :=
    (MMF).gen (mergedRdPBAt D MF slotOf typed hslot Mem s a ρ τ) (mem τ)
  obtain ⟨h1, h2⟩ := (MMF).toPhysical.read_of_factor G _
    (mergedRdPBAt_factor D MF slotOf typed hslot Mem s a ρ τ)
  refine ⟨(⟨p + 1, Fin.snoc τ s⟩, ()), 1, fun _ => s, rdLegs p,
    ⟨0, fun j => Sum.inl j⟩, mergedLineRdC D MF slotOf a ρ s, G, 1, one_ne_zero,
    fun i => rdLegs_sorts D τ s i, fun w hw => ?_, by rw [one_smul]; exact h1, h2, ?_⟩
  · refine mergedLineRdC_off D MF slotOf a ρ s w fun i h => hw fun j => ?_
    rw [Fin.fin_one_eq_zero j, ← h]
    exact (D.mem_slotLegSet (le_refl _)).mpr ⟨i, rfl⟩
  · funext u
    simp only [LegReduction.apply, Fintype.sum_unique]
    rfl

/-! ### Readers on several legs -/

/-- **The product along a word of sorts** of matrices at the slots read on its legs, in the order of the word. -/
def legProdS {σ : Type} {slots : σ → ℕ} {M : Type} [Monoid M] (f : ∀ s, Fin (slots s) → M) :
    (w : List σ) → ((t : Fin w.length) → Fin (slots (w.get t))) → M
  | [], _ => 1
  | [s], l => f s (l ⟨0, Nat.zero_lt_one⟩)
  | s :: s' :: w, l => f s (l ⟨0, Nat.succ_pos _⟩) * legProdS f (s' :: w) fun t => l t.succ

/-- **The labelled line readers along a word at the global slots of legs** are the line readers at those slots. -/
theorem legProdC_lineRd (a : Fin D.letters) (ρ : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ) :
    ∀ (w : List D.sorts) (l : (t : Fin w.length) → Fin (D.slots (w.get t))),
      legProdC (R := D) (q := D.slotWidth) (r := .prod .ref (.word [a]))
          (fun s => mergedLineRdC D MF slotOf a ρ s) w (fun t => D.globalSlot ⟨w.get t, l t⟩) =
        legProdS (M := Matrix (D.Reg × WordIdx D.letterDim [a]) (D.Reg × WordIdx D.letterDim [a]) ℂ)
          (fun s i => mergedLineRd D MF slotOf a ρ s i) w l
  | [], _ => rfl
  | [s], l => mergedLineRdC_slot D MF slotOf a ρ s _ _ rfl
  | s :: s' :: w, l => by
    show mergedLineRdC D MF slotOf a ρ s _ * _ = mergedLineRd D MF slotOf a ρ s _ * _
    rw [mergedLineRdC_slot D MF slotOf a ρ s (l ⟨0, Nat.succ_pos _⟩) _ rfl]
    exact congrArg _ (legProdC_lineRd a ρ (s' :: w) fun t => l t.succ)

include typed in
/-- **The labelled reader of a letter** (the field `rd` of `PhysicalClosure` for the code legs on the slots,
Lemma 13.19, opened points): when the reader of the datum at each reader index is the product along the reader word of
the line readers `Σ_c z_{c,j} ⊗ ρ_c` at the slots of its legs, every tuple of slots of the word is the legs of a
reader index (`legs_surjective`), and the coactions at the sorts of the word are members, the labelled reader is the
product of the realized labelled line readers. -/
theorem mergedMemberFrame_rd (laws : D.Laws) (a : Fin D.letters)
    (ρ : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
    (hrd : ∀ (i : Fin (D.readerCount a)) (k' : D.Reg) (y' : WordIdx D.letterDim [a]) (k : D.Reg)
      (y : WordIdx D.letterDim [a]), L.complexEmbedding (D.wordReader a i (k', y') (k, y)) =
        legProdS (M := Matrix (D.Reg × WordIdx D.letterDim [a]) (D.Reg × WordIdx D.letterDim [a]) ℂ)
          (fun s j => mergedLineRd D MF slotOf a ρ s j) (D.readerSys a).w ((D.readerSys a).legs i) (k', y') (k, y))
    (mem : ∀ (t : Fin (D.readerSys a).w.length) {p : ℕ} (τ : Fin p → D.sorts),
      Mem (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord [a]))
        (.tensor (.letter (.inl ⟨p + 1, Fin.snoc τ ((D.readerSys a).w.get t)⟩)) ((MMF).toPhysical.lettersWord [a]))
        (mergedRdPBAt D MF slotOf typed hslot Mem ((D.readerSys a).w.get t) a ρ τ)) :
    PhysHolds (MMF).toPhysical (s := .prod .ref (.word [a])) (t := .prod .ref (.word [a]))
      ((RecordCodeLegs.ofSlots D (le_refl _) laws).rd a) := by
  classical
  have hC := physHoldsC_legProd (PF := (MMF).toPhysical) (r := .prod .ref (.word [a]))
    (fun s => mergedLineRdC D MF slotOf a ρ s) (D.readerSys a).w fun s hs => by
      obtain ⟨t, rfl⟩ := List.mem_iff_get.1 hs
      exact mergedMemberFrame_lineRd D MF slotOf typed hslot Mem _ a ρ (mem t)
  refine (physHolds_iff_C _).2 (physHoldsC_congr hC (funext fun u => ?_))
  change legProdC (R := D) (q := D.slotWidth) (r := .prod .ref (.word [a]))
      (fun s => mergedLineRdC D MF slotOf a ρ s) (D.readerSys a).w u = (D.slotRd (le_refl _) a u).map L.complexEmbedding
  by_cases hb : ∃ i, D.readerBlock (le_refl _) a i = u
  · obtain ⟨i, rfl⟩ := hb
    rw [RecordDatum.slotRd_block]
    refine (legProdC_lineRd D MF slotOf a ρ (D.readerSys a).w ((D.readerSys a).legs i)).trans ?_
    ext ⟨k', y'⟩ ⟨k, y⟩
    exact (hrd i k' y' k y).symm
  · have hoff : D.slotRd (le_refl _) a u = 0 := RecordDatum.slotRd_off D (le_refl _) a u fun i h => hb ⟨i, h⟩
    rw [hoff, Matrix.map_zero _ (map_zero _)]
    by_cases hall : ∀ t, ∃ j, D.globalSlot ⟨(D.readerSys a).w.get t, j⟩ = u t
    · exfalso
      obtain ⟨i, hi⟩ := (D.readerSys a).legs_surjective fun t => (hall t).choose
      refine hb ⟨i, funext fun t => ?_⟩
      show Fin.castLE (le_refl _) (D.globalSlot ⟨(D.readerSys a).w.get t, (D.readerSys a).legs i t⟩) = u t
      rw [hi]
      exact (hall t).choose_spec
    · obtain ⟨t, ht⟩ := not_forall.1 hall
      exact legProdC_eq_zero _ _ u t (mergedLineRdC_off D MF slotOf a ρ _ _ fun j e => ht ⟨j, e⟩)

end Merged

section Copy

variable (F : CodeFamily D.sorts) {n : ℕ} {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s)
  (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)

local notation "S" => R.slotReaders full
local notation "MF" => resMemberFrame D F R full slotOf typed hslot Mem

end Copy

end SymPlGH.Evaluation.Odd.Record
