module

public import SymPlGH.Evaluation.Odd.Record.LiftedLetters

/-!
# The twist of the copies on the global slots

Section 14 (the global slot of the local slot `(r, i)` at `λ` is `(λ⁻¹ r, i)`, and the code symmetries carry `(r, i)`
to `(σ_X r, i)`; the stored list `L_(λ,μ)(g) = B_λ g B_μ⁻¹` carries the sort `c` to the fixed sort `λ⁻¹ μ c` and acts
there by `i ↦ g_(μ c)(i)`; at a completed occurrence the local twist `α_g` becomes
`A_a⁻¹ α_g A_b = α_(a⁻¹ g a) A_(t_f(ρ))`): the list of a node of twist `t` is the permutation `α_g A_t` of the global
slots.

`SlotTwist T A act readers hreaders τ` says that `τ t` is the action of the twist `A_t` on the global slots
`Σ s, Fin (slots s)` of a record datum with lifted letters `T`:

* `sort`: `τ t` moves the slots of one sort to the slots of one sort;
* `letter`: the slots read by the typed letter of `a` at the lift `l` go to those read by the typed letter of `a` at
  the lift `l t⁻¹`, slot number kept (the copy reorder of `ν⁻¹ μ` moves the copy of global sort `μ⁻¹ v` to that of
  global sort `ν⁻¹ v`, `copyReorderComp_typedReader`);
* `reader`: the twist moves the reader of `a` at the lift `l` to its reader at the lift `l t⁻¹` (`TwistsReaders` at
  `b = l`, `d = l t⁻¹`);
* `act`: `τ t` conjugates the slot permutation `g` into `act t g` (`A_t α_g = α_(t g) A_t`, `TwistLaws.slotAction`);
* `one`, `mul`: the twists act as a group.

So the global lists `α_g A_t` compose in the semidirect product (`SlotTwist.list_mul`), as the stored lists do
(`storedList_mul`), and invert at the inverse twist (`SlotTwist.list_inv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]

/-- The slot permutation `g` on the global slots: `g_s` on the slots of every sort `s`. -/
abbrev RecordDatum.slotSigma (R : RecordDatum L) (g : R.Perms) : Equiv.Perm (Σ s, Fin (R.slots s)) :=
  Equiv.sigmaCongrRight fun s => g s

/-- The slot twist is multiplicative. -/
theorem RecordDatum.slotSigma_mul (R : RecordDatum L) (g g' : R.Perms) :
    R.slotSigma (g * g') = R.slotSigma g * R.slotSigma g' := by
  ext x
  · rfl
  · rfl

/-- **The twist of the copies on the global slots** (Section 14): `τ t` moves the slots of
a sort to the slots of a sort, carries the slots read by the typed letter of `a` at the lift `l` to those read by the
typed letter of `a` at `l t⁻¹`, slot number kept, while the twist `A_t` carries the reader of `a` at `l` to its reader
at `l t⁻¹`; `τ t` conjugates the slot permutation `g` into `act t g`, and the twists act as a group. -/
structure SlotTwist (T : LiftedLetters R n H) (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
    (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
    (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) : Prop where
  sort : ∀ t, ∃ π : Equiv.Perm R.sorts, ∀ x, (τ t x).1 = π x.1
  letter : ∀ (t l : H) (a : Fin n) (i : Fin (R.readerCount (T.lo l a))),
    τ t ⟨R.letterSort (T.lo l a), R.readerSlot (T.lo l a) i⟩ =
      ⟨R.letterSort (T.lo (l * t⁻¹) a),
        R.readerSlot (T.lo (l * t⁻¹) a) (Fin.cast ((hreaders l a).trans (hreaders (l * t⁻¹) a).symm) i)⟩
  reader : ∀ (t l : H) (a : Fin n) (i : Fin (readers a)),
    (A t ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) * T.liftedReader readers hreaders l a i =
      T.liftedReader readers hreaders (l * t⁻¹) a i *
        (A t ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K))
  act : ∀ (t : H) (g : R.Perms), τ t * R.slotSigma g = R.slotSigma (act t g) * τ t
  one : τ 1 = 1
  mul : ∀ t u, τ (t * u) = τ t * τ u

namespace SlotTwist

variable {T : LiftedLetters R n H} {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))}

/-- **The reader field from the twisted readers**: `TwistsReaders` at `b = l` and `d = l t⁻¹`. -/
theorem reader_of_twistsReaders (h : TwistsReaders A T readers hreaders) (t l : H) (a : Fin n)
    (i : Fin (readers a)) :
    (A t ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) * T.liftedReader readers hreaders l a i =
      T.liftedReader readers hreaders (l * t⁻¹) a i *
        (A t ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) := by
  have e : (l * t⁻¹)⁻¹ * l = t := by group
  have h' := h a l (l * t⁻¹) i
  rw [e] at h'
  exact h'

/-- **A twist of the global slots from the twisted readers** (`TwistsReaders` supplies the reader field). -/
theorem of_twistsReaders (hR : TwistsReaders A T readers hreaders)
    (hsort : ∀ t, ∃ π : Equiv.Perm R.sorts, ∀ x, (τ t x).1 = π x.1)
    (hletter : ∀ (t l : H) (a : Fin n) (i : Fin (R.readerCount (T.lo l a))),
      τ t ⟨R.letterSort (T.lo l a), R.readerSlot (T.lo l a) i⟩ =
        ⟨R.letterSort (T.lo (l * t⁻¹) a),
        R.readerSlot (T.lo (l * t⁻¹) a) (Fin.cast ((hreaders l a).trans (hreaders (l * t⁻¹) a).symm) i)⟩)
    (hact : ∀ (t : H) (g : R.Perms), τ t * R.slotSigma g = R.slotSigma (act t g) * τ t)
    (hone : τ 1 = 1) (hmul : ∀ t u, τ (t * u) = τ t * τ u) : SlotTwist T A act readers hreaders τ :=
  ⟨hsort, hletter, reader_of_twistsReaders hR, hact, hone, hmul⟩

variable (hτ : SlotTwist T A act readers hreaders τ)
include hτ

/-- The twist of the inverse lift is the inverse permutation. -/
theorem inv (t : H) : τ t⁻¹ = (τ t)⁻¹ := by
  have h := hτ.mul t⁻¹ t
  rw [inv_mul_cancel, hτ.one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- **The sort map of a twist**: the permutation of the sorts by which it moves the slots. -/
def sortMap (t : H) : Equiv.Perm R.sorts := Classical.choose (hτ.sort t)

/-- The twist of a global slot has the sort given by the sort map. -/
theorem sortMap_spec (t : H) (x : Σ s, Fin (R.slots s)) : (τ t x).1 = hτ.sortMap t x.1 :=
  Classical.choose_spec (hτ.sort t) x

/-- **The sort of a typed letter moves with the lift**: the twist carries the sort read by `a` at `l` to the sort
read by `a` at `l t⁻¹`, when `a` has a reader. -/
theorem sortMap_letterSort (t l : H) (a : Fin n) (i : Fin (R.readerCount (T.lo l a))) :
    hτ.sortMap t (R.letterSort (T.lo l a)) = R.letterSort (T.lo (l * t⁻¹) a) := by
  have h := hτ.sortMap_spec t ⟨R.letterSort (T.lo l a), R.readerSlot (T.lo l a) i⟩
  rw [hτ.letter t l a i] at h
  exact h.symm

end SlotTwist

end SymPlGH.Evaluation.Odd.Record
