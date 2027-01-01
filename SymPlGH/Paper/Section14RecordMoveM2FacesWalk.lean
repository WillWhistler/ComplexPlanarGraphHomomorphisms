module

public import SymPlGH.Paper.Section14RecordMoveM2FacesCycle
public import SymPlGH.Decision.Even.Open.CutM2

/-!
# The face walk after the contraction (Lemma 14.8)

After M2 the face walk on the surviving darts is the first return of the old one (`M2At.cut_face_firstReturn`). So
the dart after a surviving dart is the old next dart when that survives (`firstReturn_eq_of_step`), and the dart
after the dart before the two removed darts of a white face is the dart after them (`firstReturn_eq_of_steps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Source SymPlGH.Source.Permutation

/-- **The first return reaches the first point of the image.** -/
theorem firstReturn_eq_of_pow {α β : Type} {φ : Equiv.Perm α} {φ' : Equiv.Perm β} {f : β → α}
    (h : FirstReturnOnEmbedding φ φ' f) (hinj : Function.Injective f) {a b : β} {n : ℕ} (hn : 0 < n)
    (hab : (φ ^ n) (f a) = f b) (hgap : ∀ s, 0 < s → s < n → ∀ o, (φ ^ s) (f a) ≠ f o) : φ' a = b := by
  obtain ⟨L, hL, hret, hmin⟩ := h a
  rcases lt_trichotomy L n with hlt | heq | hgt
  · exact absurd hret (hgap L hL hlt (φ' a))
  · subst heq
    exact hinj (hret.symm.trans hab)
  · exact absurd hab (hmin n hn hgt b)

/-- The dart after a surviving dart whose next dart survives is that dart. -/
theorem firstReturn_eq_of_step {α β : Type} {φ : Equiv.Perm α} {φ' : Equiv.Perm β} {f : β → α}
    (h : FirstReturnOnEmbedding φ φ' f) (hinj : Function.Injective f) {a b : β} (hab : φ (f a) = f b) :
    φ' a = b :=
  firstReturn_eq_of_pow h hinj Nat.one_pos (by simpa using hab) fun s hs hs' => by omega

/-- The dart after a surviving dart whose next two darts are removed is the dart after them. -/
theorem firstReturn_eq_of_steps {α β : Type} {φ : Equiv.Perm α} {φ' : Equiv.Perm β} {f : β → α}
    (h : FirstReturnOnEmbedding φ φ' f) (hinj : Function.Injective f) {a b : β} {x₁ x₂ : α}
    (h₁ : φ (f a) = x₁) (h₂ : φ x₁ = x₂) (h₃ : φ x₂ = f b) (n₁ : ∀ o, f o ≠ x₁) (n₂ : ∀ o, f o ≠ x₂) :
    φ' a = b := by
  refine firstReturn_eq_of_pow h hinj (n := 3) (by norm_num) ?_ ?_
  · simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, h₁, h₂, h₃]
  · intro s hs hs' o
    interval_cases s
    · simp only [pow_one, h₁]; exact fun e => n₁ o e.symm
    · simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, h₁, h₂]; exact fun e => n₂ o e.symm

end SymPlGH.Paper.Section14Record
