module

public import SymPlGH.Evaluation.Odd.Record.TwistSlotFrame

/-!
# The slot frame of a set of sorts, its slot operation and its closed layouts

Section 14, read on the sorts that carry positions:
the slots and the action graphs are native at every pair in `C_0`, and a position is a slot read
by a reader of a letter, so the frame of the positions is the frame of the sorts read by letters. The
slots of such a sort are the support of a reader loop, and the action graph of a list is the support of a reader test,
only at these sorts.

For a record datum `R` and a finite set `Φ` of its sorts:

* `RecordDatum.sortFrame`: the slot frame whose codes are the sorts of `Φ` in a fixed enumeration, a position of a
  code being a slot of its sort, read as its global number; `sortFrame_label_injective`;
* `RecordDatum.sortFrameSlot`, `RecordDatum.sortFrameSlotEquiv`: the slots of the frame as the global slots of the
  sorts of `Φ`;
* `RecordDatum.sortFrameList`: a permutation of the global slots keeping `Φ` as a permutation of the slots of the
  frame; `twSlotList_mem_iff`: the stored lists `α_g A_t` keep `Φ` when the twist does;
  `label_sortFrameList_twSlotList`: the labels of the images under a stored list are read on the slot block of its
  list;
* `twistOperation_sortFrame`: an operation keeping the slots of every sort of `Φ` (each a preserved relation, for
  instance the support of a member) is a slot operation of the frame;
* `closed_sortFrame`: a layout on the frame whose permitted lists are the stored lists of permitted sets, whose slot
  blocks are a preserved relation and whose graphs, between a slot of every sort of `Φ` and its image, are preserved
  relations, is closed under the operation (`TwistOperation.Closed`);
* `twistOperation_sortFrame_of_members`, `closed_sortFrame_of_members`: the same with the relations given as the
  supports of scaled members of a closed family, or of zero (the native tests).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Record.Direct

variable {L : ExactFieldPresentation} (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q) (Φ : Finset R.sorts)

namespace RecordDatum

/-- The sort of a code of the frame of `Φ`. -/
def sortFrameSort (c : Fin Φ.card) : R.sorts := (Φ.equivFin.symm c).1

/-- Every sort of the sort frame is in `Φ`. -/
theorem sortFrameSort_mem (c : Fin Φ.card) : R.sortFrameSort Φ c ∈ Φ := (Φ.equivFin.symm c).2

/-- The code of a sort of `Φ`. -/
def sortFrameCode (s : R.sorts) (hs : s ∈ Φ) : Fin Φ.card := Φ.equivFin ⟨s, hs⟩

/-- The sort frame sort of the code of `s` is `s`. -/
theorem sortFrameSort_code (s : R.sorts) (hs : s ∈ Φ) : R.sortFrameSort Φ (R.sortFrameCode Φ s hs) = s := by
  unfold sortFrameSort sortFrameCode
  rw [Equiv.symm_apply_apply]

/-- **The slot frame of a set of sorts** (Section 14 at the sorts of `Φ`): the codes are the sorts of `Φ`, the
positions of a code the slots of its sort, a position read as the global number of its slot. -/
def sortFrame : SlotFrame q where
  codes := Φ.card
  size c := R.slots (R.sortFrameSort Φ c)
  embed c i := Fin.castLE hq (R.globalSlot ⟨R.sortFrameSort Φ c, i⟩)
  embed_injective c i j h := by
    have e := R.globalSlot_injective (Fin.castLE_injective hq h)
    exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

/-- The sort frame embedding is the global slot. -/
theorem sortFrame_embed (c : Fin Φ.card) (i : Fin (R.slots (R.sortFrameSort Φ c))) :
    (R.sortFrame hq Φ).embed c i = Fin.castLE hq (R.globalSlot ⟨R.sortFrameSort Φ c, i⟩) := rfl

/-- **The global slot of a slot of the frame of `Φ`.** -/
def sortFrameSlot (x : (R.sortFrame hq Φ).Slot) : Σ s, Fin (R.slots s) := ⟨R.sortFrameSort Φ x.1, x.2⟩

/-- Every slot of the sort frame has a sort in `Φ`. -/
theorem sortFrameSlot_mem (x : (R.sortFrame hq Φ).Slot) : (R.sortFrameSlot hq Φ x).1 ∈ Φ :=
  R.sortFrameSort_mem Φ x.1

/-- The label of a sort frame slot is its global slot. -/
theorem sortFrame_label (x : (R.sortFrame hq Φ).Slot) :
    (R.sortFrame hq Φ).label x = Fin.castLE hq (R.globalSlot (R.sortFrameSlot hq Φ x)) := rfl

/-- The sort frame slot map is injective. -/
theorem sortFrameSlot_injective : Function.Injective (R.sortFrameSlot hq Φ) := by
  rintro ⟨c, i⟩ ⟨c', i'⟩ h
  unfold sortFrameSlot at h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
  have hc : c = c' := by
    have e : Φ.equivFin.symm c = Φ.equivFin.symm c' := Subtype.ext h1
    exact Φ.equivFin.symm.injective e
  subst hc
  have h3 := eq_of_heq h2
  subst h3
  rfl

/-- **The labels of the slots of the frame of `Φ` are distinct.** -/
theorem sortFrame_label_injective : Function.Injective (R.sortFrame hq Φ).label := by
  intro x y h
  rw [sortFrame_label, sortFrame_label] at h
  exact R.sortFrameSlot_injective hq Φ (R.globalSlot_injective (Fin.castLE_injective hq h))

/-- **The slots of the frame of `Φ` are the global slots of the sorts of `Φ`.** -/
def sortFrameSlotEquiv : (R.sortFrame hq Φ).Slot ≃ {x : Σ s, Fin (R.slots s) // x.1 ∈ Φ} where
  toFun x := ⟨R.sortFrameSlot hq Φ x, R.sortFrameSlot_mem hq Φ x⟩
  invFun y := ⟨R.sortFrameCode Φ y.1.1 y.2, Fin.cast (congrArg R.slots (R.sortFrameSort_code Φ y.1.1 y.2)).symm y.1.2⟩
  left_inv := by
    rintro ⟨c, i⟩
    have hc : R.sortFrameCode Φ (R.sortFrameSort Φ c) (R.sortFrameSort_mem Φ c) = c := by
      unfold sortFrameCode sortFrameSort
      exact Φ.equivFin.apply_symm_apply c
    refine Sigma.ext hc ?_
    exact (Fin.heq_ext_iff (congrArg (R.sortFrame hq Φ).size hc)).mpr rfl
  right_inv := by
    rintro ⟨⟨s, i⟩, hs⟩
    refine Subtype.ext (Sigma.ext (R.sortFrameSort_code Φ s hs) ?_)
    exact (Fin.heq_ext_iff (congrArg R.slots (R.sortFrameSort_code Φ s hs))).mpr rfl

/-- The slot of the frame of `Φ` at a global slot of a sort of `Φ`. -/
theorem sortFrameSlot_symm (y : Σ s, Fin (R.slots s)) (hy : y.1 ∈ Φ) :
    R.sortFrameSlot hq Φ ((R.sortFrameSlotEquiv hq Φ).symm ⟨y, hy⟩) = y := by
  have h := (R.sortFrameSlotEquiv hq Φ).apply_symm_apply ⟨y, hy⟩
  exact congrArg Subtype.val h

/-- **A permutation of the global slots keeping `Φ` as a permutation of the slots of the frame of `Φ`.** -/
def sortFrameList (P : Equiv.Perm (Σ s, Fin (R.slots s))) (hP : ∀ x, (P x).1 ∈ Φ ↔ x.1 ∈ Φ) :
    Equiv.Perm (R.sortFrame hq Φ).Slot :=
  (R.sortFrameSlotEquiv hq Φ).trans ((P.subtypePerm hP).trans (R.sortFrameSlotEquiv hq Φ).symm)

/-- The sort frame list of `P` corresponds to `P` on the slots. -/
theorem sortFrameSlot_sortFrameList (P : Equiv.Perm (Σ s, Fin (R.slots s))) (hP : ∀ x, (P x).1 ∈ Φ ↔ x.1 ∈ Φ)
    (x : (R.sortFrame hq Φ).Slot) :
    R.sortFrameSlot hq Φ (R.sortFrameList hq Φ P hP x) = P (R.sortFrameSlot hq Φ x) := by
  unfold sortFrameList
  simp only [Equiv.trans_apply]
  exact R.sortFrameSlot_symm hq Φ _ _

end RecordDatum

variable {R hq Φ}

/-- **The stored lists keep `Φ` when the twist does**: a slot permutation keeps every sort. -/
theorem twSlotList_mem_iff {H : Type} (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (g : R.Perms) (t : H)
    (hτ : ∀ x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ) (x : Σ s, Fin (R.slots s)) :
    (twSlotList τ g t x).1 ∈ Φ ↔ x.1 ∈ Φ := by
  unfold twSlotList
  rw [Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
  exact hτ x

/-- **The labels of the images under a stored list are read on the slot block of its list**, on the frame of `Φ`. -/
theorem label_sortFrameList_twSlotList {H : Type} (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (g : R.Perms) (t : H)
    (hP : ∀ x, (twSlotList τ g t x).1 ∈ Φ ↔ x.1 ∈ Φ) (x : (R.sortFrame hq Φ).Slot) :
    (R.sortFrame hq Φ).label (R.sortFrameList hq Φ (twSlotList τ g t) hP x) =
      R.slotBlock hq g (R.globalSlot (τ t (R.sortFrameSlot hq Φ x))) := by
  rw [RecordDatum.sortFrame_label, RecordDatum.sortFrameSlot_sortFrameList, RecordDatum.slotBlock_at_globalSlot]
  rfl

variable {op : Fin q → Fin q → Fin q → Fin q}

/-- The relation of the slots of one sort, on one label. -/
def SortSlotsRel (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q) (s : R.sorts) : (Fin 1 → Fin q) → Prop :=
  fun t => ∃ i : Fin (R.slots s), t = ![Fin.castLE hq (R.globalSlot ⟨s, i⟩)]

/-- **A slot operation of the frame of `Φ`** (Section 14): a Mal'tsev operation preserving the relation of
the slots of every sort of `Φ` keeps the positions of every code of the frame. -/
theorem twistOperation_sortFrame (hmal : SymPlGH.IsMalTsev op)
    (hslots : ∀ s ∈ Φ, PreservesRelation op (SortSlotsRel R hq s)) :
    TwistOperation (R.sortFrame hq Φ) op := by
  refine ⟨hmal, fun c i j k => ?_⟩
  have pres := hslots (R.sortFrameSort Φ c) (R.sortFrameSort_mem Φ c)
  have hc := pres ![Fin.castLE hq (R.globalSlot ⟨R.sortFrameSort Φ c, i⟩)]
    ![Fin.castLE hq (R.globalSlot ⟨R.sortFrameSort Φ c, j⟩)] ![Fin.castLE hq (R.globalSlot ⟨R.sortFrameSort Φ c, k⟩)]
    ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩
  rw [combine_single] at hc
  obtain ⟨l, hl⟩ := hc
  refine ⟨l, ?_⟩
  have e := congrFun hl 0
  simp only [Matrix.cons_val_zero] at e
  exact e.symm

/-- The relation of the slot blocks of a set of slot permutations. -/
def SlotBlockRel (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q) (G : Set R.Perms) :
    (Fin R.slotWidth → Fin q) → Prop :=
  fun t => ∃ g ∈ G, t = R.slotBlock hq g

/-- **The action graph of a set of stored lists at a sort**: the slot block of the list, a slot of the sort and its
image ( `{(L, i, j) : L ∈ S_f, L(c, i) = (c', j)}`). -/
def ActionGraphRel (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q) {H : Type}
    (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (G : Set R.Perms) (t : H) (s : R.sorts) :
    (Fin (R.slotWidth + 2) → Fin q) → Prop :=
  fun u => ∃ g ∈ G, ∃ i : Fin (R.slots s),
    u = Fin.append (R.slotBlock hq g) ![Fin.castLE hq (R.globalSlot ⟨s, i⟩),
      Fin.castLE hq (R.globalSlot (twSlotList τ g t ⟨s, i⟩))]

/-- **The permitted layouts of the frame of `Φ` are closed** (Section 14), when the twist of
every occurrence keeps `Φ`: when the permitted lists of every occurrence `f` are the stored lists `α_g A_(t f)` of the
lists `g` of a permitted set `G f`, read on the slots of the frame, whose slot blocks are a preserved relation, and
whose graphs, between a slot of every sort of `Φ` and its image, are preserved relations, every three permitted lists
combine slot by slot into a permitted list, and a list combining three carries combinations of slots of one code to
combinations of their images. -/
theorem closed_sortFrame {H : Type} (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) {n : ℕ}
    (lay : TwistLayout (R.sortFrame hq Φ) n) (hop : TwistOperation (R.sortFrame hq Φ) op)
    (tw : Fin lay.occurrences → H) (hτ : ∀ f x, (τ (tw f) x).1 ∈ Φ ↔ x.1 ∈ Φ) (G : Fin lay.occurrences → Set R.Perms)
    (hallowed : ∀ f, lay.allowed f =
      {P | ∃ g ∈ G f, P = R.sortFrameList hq Φ (twSlotList τ g (tw f)) (twSlotList_mem_iff τ g (tw f) (hτ f))})
    (hG : ∀ f, PreservesRelation op (SlotBlockRel R hq (G f)))
    (hA : ∀ f, ∀ s ∈ Φ, PreservesRelation op (ActionGraphRel R hq τ (G f) (tw f) s)) :
    hop.Closed lay := by
  have combBlock : ∀ f, ∀ g₁ ∈ G f, ∀ g₂ ∈ G f, ∀ g₃ ∈ G f, ∃ g ∈ G f,
      R.slotBlock hq g = fun p => op (R.slotBlock hq g₁ p) (R.slotBlock hq g₂ p) (R.slotBlock hq g₃ p) := by
    intro f g₁ h₁ g₂ h₂ g₃ h₃
    obtain ⟨g, hg, e⟩ := hG f _ _ _ ⟨g₁, h₁, rfl⟩ ⟨g₂, h₂, rfl⟩ ⟨g₃, h₃, rfl⟩
    exact ⟨g, hg, e.symm⟩
  refine ⟨fun f L₁ L₂ L₃ m₁ m₂ m₃ => ?_, fun f L₁ L₂ L₃ L₄ m₁ m₂ m₃ m₄ hcomb x₁ x₂ x₃ x e₁ e₂ e₃ hx => ?_⟩
  · rw [hallowed] at m₁ m₂ m₃
    obtain ⟨g₁, h₁, rfl⟩ := m₁
    obtain ⟨g₂, h₂, rfl⟩ := m₂
    obtain ⟨g₃, h₃, rfl⟩ := m₃
    obtain ⟨g, hg, hb⟩ := combBlock f g₁ h₁ g₂ h₂ g₃ h₃
    refine ⟨R.sortFrameList hq Φ (twSlotList τ g (tw f)) (twSlotList_mem_iff τ g (tw f) (hτ f)),
      by rw [hallowed]; exact ⟨g, hg, rfl⟩, fun y => ?_⟩
    rw [label_sortFrameList_twSlotList, label_sortFrameList_twSlotList, label_sortFrameList_twSlotList,
      label_sortFrameList_twSlotList, hb]
  · rw [hallowed] at m₁ m₂ m₃ m₄
    obtain ⟨g₁, h₁, rfl⟩ := m₁
    obtain ⟨g₂, h₂, rfl⟩ := m₂
    obtain ⟨g₃, h₃, rfl⟩ := m₃
    obtain ⟨g₄, h₄, rfl⟩ := m₄
    -- the block of the fourth list is the combination of the blocks of the first three at the slots of `Φ`
    have hb4 : ∀ y : Σ s, Fin (R.slots s), y.1 ∈ Φ →
        R.slotBlock hq g₄ (R.globalSlot y) =
          op (R.slotBlock hq g₁ (R.globalSlot y)) (R.slotBlock hq g₂ (R.globalSlot y))
            (R.slotBlock hq g₃ (R.globalSlot y)) := by
      intro y hy
      have hy' : ((τ (tw f)).symm y).1 ∈ Φ := by
        have h' := hτ f ((τ (tw f)).symm y)
        rw [Equiv.apply_symm_apply] at h'
        exact h'.mp hy
      have hc := hcomb ((R.sortFrameSlotEquiv hq Φ).symm ⟨(τ (tw f)).symm y, hy'⟩)
      rw [label_sortFrameList_twSlotList, label_sortFrameList_twSlotList, label_sortFrameList_twSlotList,
        label_sortFrameList_twSlotList, RecordDatum.sortFrameSlot_symm, Equiv.apply_symm_apply] at hc
      exact hc
    -- the three slots and the combined slot lie in one code
    obtain ⟨c₁, i₁⟩ := x₁
    obtain ⟨c₂, i₂⟩ := x₂
    obtain ⟨c₃, i₃⟩ := x₃
    obtain ⟨c, i⟩ := x
    simp only at e₁ e₂ e₃
    subst c₁ c₂ c₃
    have hsΦ : R.sortFrameSort Φ c ∈ Φ := R.sortFrameSort_mem Φ c
    have pres := hA f (R.sortFrameSort Φ c) hsΦ
    have pt : ∀ (g : R.Perms) (i' : Fin (R.slots (R.sortFrameSort Φ c))), g ∈ G f →
        ActionGraphRel R hq τ (G f) (tw f) (R.sortFrameSort Φ c)
          (Fin.append (R.slotBlock hq g) ![Fin.castLE hq (R.globalSlot ⟨R.sortFrameSort Φ c, i'⟩),
            Fin.castLE hq (R.globalSlot (twSlotList τ g (tw f) ⟨R.sortFrameSort Φ c, i'⟩))]) :=
      fun g i' hg => ⟨g, hg, i', rfl⟩
    obtain ⟨g', hg', i', e⟩ := pres _ _ _ (pt g₁ i₁ h₁) (pt g₂ i₂ h₂) (pt g₃ i₃ h₃)
    -- read the combined point on its block and its two slots
    have eb : ∀ p, R.slotBlock hq g' p =
        op (R.slotBlock hq g₁ p) (R.slotBlock hq g₂ p) (R.slotBlock hq g₃ p) := by
      intro p
      have h' := congrFun e (Fin.castAdd 2 p)
      simp only [Fin.append_left] at h'
      exact h'.symm
    have e0 := congrFun e (Fin.natAdd R.slotWidth 0)
    have e1 := congrFun e (Fin.natAdd R.slotWidth 1)
    simp only [Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e0 e1
    -- the combined slot is the slot `x`
    have hxi : (⟨R.sortFrameSort Φ c, i'⟩ : Σ s, Fin (R.slots s)) = R.sortFrameSlot hq Φ ⟨c, i⟩ := by
      apply R.globalSlot_injective
      apply Fin.castLE_injective hq
      rw [← RecordDatum.sortFrame_label, hx, RecordDatum.sortFrame_label, RecordDatum.sortFrame_label,
        RecordDatum.sortFrame_label]
      exact e0.symm
    -- the lists `g'` and `g₄` agree at the image of the slot `x` under the twist, a slot of `Φ`
    have himg : (τ (tw f) (R.sortFrameSlot hq Φ ⟨c, i⟩)).1 ∈ Φ := (hτ f _).mpr (R.sortFrameSlot_mem hq Φ _)
    have hagree : R.slotBlock hq g' (R.globalSlot (τ (tw f) (R.sortFrameSlot hq Φ ⟨c, i⟩))) =
        R.slotBlock hq g₄ (R.globalSlot (τ (tw f) (R.sortFrameSlot hq Φ ⟨c, i⟩))) := by
      rw [eb, hb4 _ himg]
    rw [label_sortFrameList_twSlotList, label_sortFrameList_twSlotList, label_sortFrameList_twSlotList,
      label_sortFrameList_twSlotList, ← hagree, ← hxi]
    rw [RecordDatum.slotBlock_at_globalSlot, RecordDatum.slotBlock_at_globalSlot,
      RecordDatum.slotBlock_at_globalSlot, RecordDatum.slotBlock_at_globalSlot]
    exact e1.symm

variable {fam : ClosedRecordFamily (L.toMatrixValuePresentation q)}

end SymPlGH.Evaluation.Odd.Record
