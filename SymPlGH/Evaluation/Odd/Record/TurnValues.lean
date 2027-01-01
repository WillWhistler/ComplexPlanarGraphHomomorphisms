module

public import SymPlGH.Evaluation.Odd.Record.TextLayout
public import SymPlGH.Evaluation.Odd.Record.GlobalSlotTwist
public import SymPlGH.Even.Direct.TwistZstarPositions

/-!
# The positions of the text at the values of group words at the lifts

Section 14 (the position of a letter is the slot image of its start
variable under the product of the decorations on its path; a position computed from a start by successive lists or
inverse lists is a homomorphism on `Z`): a list
of a twisted node acts on the global slots as `α_g A_t`, and the lists compose in the semidirect product.

* `GroupWordNode.reindex`, `groupWordValue_reindex`: **a word program with its leaves renumbered** reads, at the new
  leaves, the values of the program at the leaves read back on the old numbers (a leaf without a new number reads `1`).
* `RecordDatum.keepSorts`, `RecordDatum.sortFrameListHom`, `RecordDatum.sortFrameSlot_groupWordValue`: the permutations
  of the global slots keeping the sorts of `Φ` form a subgroup, read on the frame of `Φ` by a homomorphism, so **the
  group words of the frame lists are the frame lists of the group words**.
* `LiftedLetters.occOf`: the number of the occurrence of a variable of the text;
  `LiftedLetters.sortFrameSlot_textLayout_word`: **at a point read by the layout of the text, with its group words
  renumbered from the variables to the occurrences, the image of a start under a group word is the image of its global
  slot under the value of the group word at the lifts**, every occurrence acting as `α_g A_t` with its list `g` and
  its twist `t`, every other variable as `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-! ## Renumbered leaves -/

namespace GroupWordNode

/-- **A node with its leaves renumbered**: the leaf `j` becomes the leaf `f` when `φ j = some f`, the unit when
`φ j = none`. -/
def reindex (φ : ℕ → Option ℕ) : GroupWordNode → GroupWordNode
  | .leaf j =>
      match φ j with
      | some f => .leaf f
      | none => .one
  | .one => .one
  | .mul a b => .mul a b
  | .inv a => .inv a

variable {G : Type} [Group G]

/-- The leaves of a renumbering read back on the old numbers (`1` at a leaf without a new number). -/
def reindexLeaf (φ : ℕ → Option ℕ) (leaf : ℕ → G) (j : ℕ) : G :=
  match φ j with
  | some f => leaf f
  | none => 1

end GroupWordNode

section Reindex

variable {G : Type} [Group G]

/-- **The renumbering of the leaves of a free word**: the leaf `j` becomes the leaf `f` when `φ j = some f`, the unit
when `φ j = none`. -/
def reindexFree (φ : ℕ → Option ℕ) : FreeGroup ℕ →* FreeGroup ℕ :=
  FreeGroup.lift fun j =>
    match φ j with
    | some f => FreeGroup.of f
    | none => 1

/-- **A free word with its leaves renumbered** reads, at the new leaves, the value of the word at the leaves read back
on the old numbers. -/
theorem lift_reindexFree (φ : ℕ → Option ℕ) (leaf : ℕ → G) (W : FreeGroup ℕ) :
    FreeGroup.lift leaf (reindexFree φ W) = FreeGroup.lift (GroupWordNode.reindexLeaf φ leaf) W :=
  FreeGroup.lift_unique ((FreeGroup.lift leaf).comp (reindexFree φ)) fun j => by
    rw [MonoidHom.comp_apply, reindexFree, FreeGroup.lift_apply_of]
    unfold GroupWordNode.reindexLeaf
    cases φ j with
    | none => exact map_one _
    | some f => exact FreeGroup.lift_apply_of

end Reindex

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct

/-! ## Group words on the frame of a set of sorts -/

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q) (Φ : Finset R.sorts)

/-- **The permutations of the global slots keeping the sorts of `Φ`.** -/
def keepSorts : Subgroup (Equiv.Perm (Σ s, Fin (R.slots s))) where
  carrier := {P | ∀ x, (P x).1 ∈ Φ ↔ x.1 ∈ Φ}
  mul_mem' {P Q} hP hQ x := (hP (Q x)).trans (hQ x)
  one_mem' _ := Iff.rfl
  inv_mem' {P} hP x := by
    have h := hP (P⁻¹ x)
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    exact h.symm

/-- A permutation keeps the sorts in `Φ` exactly when, for every slot, the image has sort in `Φ`
    iff the slot has. -/
theorem mem_keepSorts {P : Equiv.Perm (Σ s, Fin (R.slots s))} :
    P ∈ R.keepSorts Φ ↔ ∀ x, (P x).1 ∈ Φ ↔ x.1 ∈ Φ := Iff.rfl

/-- **The frame list of a permutation keeping `Φ`, as a homomorphism.** -/
def sortFrameListHom : R.keepSorts Φ →* Equiv.Perm (R.sortFrame hq Φ).Slot where
  toFun P := R.sortFrameList hq Φ P.1 ((R.mem_keepSorts Φ).mp P.2)
  map_one' := Equiv.ext fun x => R.sortFrameSlot_injective hq Φ (by
    rw [R.sortFrameSlot_sortFrameList hq Φ]
    rfl)
  map_mul' P Q := Equiv.ext fun x => R.sortFrameSlot_injective hq Φ (by
    rw [Equiv.Perm.mul_apply, R.sortFrameSlot_sortFrameList hq Φ, R.sortFrameSlot_sortFrameList hq Φ,
      R.sortFrameSlot_sortFrameList hq Φ]
    rfl)

/-- **The free words of frame lists are the frame lists of the free words**, read on the global slots. -/
theorem sortFrameSlot_freeValue (leaf : ℕ → Equiv.Perm (Σ s, Fin (R.slots s)))
    (hleaf : ∀ j x, (leaf j x).1 ∈ Φ ↔ x.1 ∈ Φ) (W : FreeGroup ℕ) (x : (R.sortFrame hq Φ).Slot) :
    R.sortFrameSlot hq Φ (FreeGroup.lift (fun j => R.sortFrameList hq Φ (leaf j) (hleaf j)) W x) =
      FreeGroup.lift leaf W (R.sortFrameSlot hq Φ x) := by
  have h1 : FreeGroup.lift (fun j => R.sortFrameList hq Φ (leaf j) (hleaf j)) W =
      R.sortFrameListHom hq Φ (FreeGroup.lift (fun j => (⟨leaf j, hleaf j⟩ : R.keepSorts Φ)) W) :=
    (FreeGroup.lift_unique
      ((R.sortFrameListHom hq Φ).comp (FreeGroup.lift fun j => (⟨leaf j, hleaf j⟩ : R.keepSorts Φ)))
      fun j => by rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]; rfl).symm
  have h2 : ((FreeGroup.lift fun j => (⟨leaf j, hleaf j⟩ : R.keepSorts Φ)) W : Equiv.Perm (Σ s, Fin (R.slots s))) =
      FreeGroup.lift leaf W :=
    FreeGroup.lift_unique ((R.keepSorts Φ).subtype.comp (FreeGroup.lift fun j => (⟨leaf j, hleaf j⟩ : R.keepSorts Φ)))
      fun j => by rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]; rfl
  rw [h1, ← h2]
  exact R.sortFrameSlot_sortFrameList hq Φ _ _ x

end RecordDatum

/-! ## The layout of the text at the values of group words -/

attribute [local instance] Classical.propDecidable

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (laws : R.Laws) {q : ℕ} (hq : R.slotWidth ≤ q) (E : Expr S [] []) {m : ℕ}
  (sel : Fin m ↪ Fin (Expr.arity E))

/-- **The number of the occurrence of a variable of the text**, `none` off the occurrences. -/
def occOf (j : ℕ) : Option ℕ :=
  if h : j < m then
    if hk : T.liftKindAt 1 E (sel ⟨j, h⟩) = .perm then
      some (Fintype.equivFin (T.OccVar E sel) ⟨⟨j, h⟩, hk⟩ : ℕ)
    else none
  else none

/-- The occurrence at the occurrence index of `f` is `f`. -/
theorem occOf_occIdx (f : Fin (Fintype.card (T.OccVar E sel))) :
    T.occOf E sel (T.occIdx E sel f) = some (f : ℕ) := by
  unfold occOf
  split_ifs with h hk
  · have e : (⟨⟨(T.occIdx E sel f : ℕ), h⟩, hk⟩ : T.OccVar E sel) = (Fintype.equivFin (T.OccVar E sel)).symm f :=
      Subtype.ext rfl
    rw [e, Equiv.apply_symm_apply]
  · exact absurd (T.liftKindAt_occIdx E sel f) hk
  · exact absurd (T.occIdx E sel f).isLt h

/-- An occurrence at `j` comes from the occurrence index there. -/
theorem eq_occIdx_of_occOf {j f : ℕ} (h : T.occOf E sel j = some f) :
    ∃ hf : f < Fintype.card (T.OccVar E sel), j = (T.occIdx E sel ⟨f, hf⟩ : ℕ) := by
  unfold occOf at h
  split_ifs at h with hj hk
  have hf : f = (Fintype.equivFin (T.OccVar E sel) ⟨⟨j, hj⟩, hk⟩ : ℕ) := (Option.some.inj h).symm
  subst hf
  refine ⟨Fin.isLt _, ?_⟩
  unfold occIdx
  rw [Fin.eta, Equiv.symm_apply_apply]

variable (Φ : Finset R.sorts) (τ : H → Equiv.Perm (Σ s, Fin (R.slots s)))
  (tw : Fin (Fintype.card (T.OccVar E sel)) → H) (π : Fin (Fintype.card (T.OccVar E sel)) → Equiv.Perm R.sorts)
  (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
  (G : Fin (Fintype.card (T.OccVar E sel)) → Set R.Perms)
  (hΦ : ∀ r, R.letterSort (T.rdLetter E sel r) ∈ Φ) (words : List GroupWordNode)

/-- **The stored lists of the occurrences on the global slots** (Section 14): `α_g A_t` at an occurrence `f` with its
list `g f` and its twist `tw f`, `1` off the occurrences. -/
def textLeafG (g : Fin (Fintype.card (T.OccVar E sel)) → R.Perms) (f : ℕ) : Equiv.Perm (Σ s, Fin (R.slots s)) :=
  if h : f < Fintype.card (T.OccVar E sel) then twSlotList τ (g ⟨f, h⟩) (tw ⟨f, h⟩) else 1

include hτπ hπ in
/-- The stored lists of the occurrences keep the sorts of `Φ`. -/
theorem textLeafG_keep (g : Fin (Fintype.card (T.OccVar E sel)) → R.Perms) (f : ℕ) (x : Σ s, Fin (R.slots s)) :
    (T.textLeafG E sel τ tw g f x).1 ∈ Φ ↔ x.1 ∈ Φ := by
  unfold textLeafG
  split_ifs with h
  · exact twSlotList_mem_iff τ _ _ (twist_mem_iff R Φ τ tw π hτπ hπ ⟨f, h⟩) x
  · exact Iff.rfl

/-- **The leaves of the layout of the text at the stored lists of the occurrences are the frame lists of the stored
lists.** -/
theorem leafOf_textLayout [R.PrincipalReaders]
    {lists : Fin (Fintype.card (T.OccVar E sel)) → Equiv.Perm (R.sortFrame hq Φ).Slot}
    (g : Fin (Fintype.card (T.OccVar E sel)) → R.Perms)
    (hlists : ∀ f, lists f = R.sortFrameList hq Φ (twSlotList τ (g f) (tw f))
      (twSlotList_mem_iff τ (g f) (tw f) (twist_mem_iff R Φ τ tw π hτπ hπ f))) :
    (T.textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ words).leafOf lists =
      fun f => R.sortFrameList hq Φ (T.textLeafG E sel τ tw g f) (T.textLeafG_keep E sel Φ τ tw π hτπ hπ g f) := by
  funext f
  unfold TwistLayout.leafOf
  by_cases h : f < Fintype.card (T.OccVar E sel)
  · change (if h' : f < Fintype.card (T.OccVar E sel) then lists ⟨f, h'⟩ else 1) = _
    rw [dite_eq_left h, hlists]
    have e : T.textLeafG E sel τ tw g f = twSlotList τ (g ⟨f, h⟩) (tw ⟨f, h⟩) := dite_eq_left h
    congr 1
    exact e.symm
  · change (if h' : f < Fintype.card (T.OccVar E sel) then lists ⟨f, h'⟩ else 1) = _
    rw [dite_eq_right h]
    have e1 : R.sortFrameList hq Φ (T.textLeafG E sel τ tw g f) (T.textLeafG_keep E sel Φ τ tw π hτπ hπ g f) =
        R.sortFrameListHom hq Φ 1 := by
      change R.sortFrameList hq Φ (T.textLeafG E sel τ tw g f) _ = R.sortFrameList hq Φ 1 _
      congr 1
      exact dite_eq_right h
    rw [e1, map_one]

/-- **The stored lists of the occurrences read back on the variables are the stored lists of the variables**: `α_g A_t`
at an occurrence variable, `1` at the other variables. -/
theorem reindexLeaf_textLeafG (h1 : τ 1 = 1) (leafV : ℕ → R.Perms × H)
    (g : Fin (Fintype.card (T.OccVar E sel)) → R.Perms) (hocc : ∀ f, leafV (T.occIdx E sel f) = (g f, tw f))
    (hoff : ∀ j, T.occOf E sel j = none → leafV j = (1, 1)) :
    GroupWordNode.reindexLeaf (T.occOf E sel) (T.textLeafG E sel τ tw g) =
      fun j => R.slotSigma (leafV j).1 * τ (leafV j).2 := by
  funext j
  unfold GroupWordNode.reindexLeaf
  cases hj : T.occOf E sel j with
  | none =>
      rw [hoff j hj, h1, mul_one]
      ext x
      · rfl
      · rfl
  | some f =>
      obtain ⟨hf, rfl⟩ := T.eq_occIdx_of_occOf E sel hj
      rw [hocc ⟨f, hf⟩]
      exact dite_eq_left hf

/-- **At the stored lists of the occurrences, the image of a frame slot under a free word of the lists of the
occurrences is the image of its global slot under the value of the free word at the lifts** (Section 14): with the
word renumbered from the variables to the occurrences, every occurrence `f` acting by its stored
list `α_g A_t`, every other variable by `1`. -/
theorem sortFrameSlot_textLayout_free [R.PrincipalReaders] (h1 : τ 1 = 1)
    {lists : Fin (Fintype.card (T.OccVar E sel)) → Equiv.Perm (R.sortFrame hq Φ).Slot}
    (leafV : ℕ → R.Perms × H) (g : Fin (Fintype.card (T.OccVar E sel)) → R.Perms)
    (hlists : ∀ f, lists f = R.sortFrameList hq Φ (twSlotList τ (g f) (tw f))
      (twSlotList_mem_iff τ (g f) (tw f) (twist_mem_iff R Φ τ tw π hτπ hπ f)))
    (hocc : ∀ f, leafV (T.occIdx E sel f) = (g f, tw f)) (hoff : ∀ j, T.occOf E sel j = none → leafV j = (1, 1))
    (W : FreeGroup ℕ) (x : (R.sortFrame hq Φ).Slot) :
    R.sortFrameSlot hq Φ (FreeGroup.lift ((T.textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ words).leafOf lists)
        (reindexFree (T.occOf E sel) W) x) =
      FreeGroup.lift (fun j => R.slotSigma (leafV j).1 * τ (leafV j).2) W (R.sortFrameSlot hq Φ x) := by
  rw [T.leafOf_textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ _ g hlists, R.sortFrameSlot_freeValue hq Φ _
    (T.textLeafG_keep E sel Φ τ tw π hτπ hπ g), lift_reindexFree,
    T.reindexLeaf_textLeafG E sel τ tw h1 leafV g hocc hoff]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
