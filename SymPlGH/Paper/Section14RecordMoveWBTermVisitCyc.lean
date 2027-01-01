module

public import Mathlib.Data.List.Rotate
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Lists read around a face, up to the starting point (proof of Theorem 14.10, `The diagram`)

The reading of a face is a list read around a cycle; two readings agree up to the starting point (`CycEq`) when one is
a rotation of the other. A reading is the join of the entries of the darts; moving one item from the end of an entry
to the start of the next nonempty one (`flatMap_move`), and rotating the list of entries (`flatMap_rotate_cyc`), keep
the reading up to the starting point.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

variable {α : Type}

/-- **Two lists agree up to the starting point.** -/
def CycEq (X Y : List α) : Prop := ∃ s, X = Y.rotate s

theorem CycEq.refl (X : List α) : CycEq X X := ⟨0, by simp⟩

theorem CycEq.of_eq {X Y : List α} (h : X = Y) : CycEq X Y := ⟨0, by simp [h]⟩

theorem CycEq.rotate_left {X Y : List α} (h : CycEq X Y) (k : ℕ) : CycEq (X.rotate k) Y := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨s + k, by rw [List.rotate_rotate]⟩

theorem CycEq.symm {X Y : List α} (h : CycEq X Y) : CycEq Y X := by
  obtain ⟨s, rfl⟩ := h
  rcases Nat.eq_zero_or_pos Y.length with h0 | hpos
  · rw [List.length_eq_zero_iff.mp h0]; exact ⟨0, by simp⟩
  · refine ⟨Y.length - s % Y.length, ?_⟩
    rw [List.rotate_rotate, ← List.rotate_mod]
    have hs : s + (Y.length - s % Y.length) = Y.length * (s / Y.length + 1) := by
      have h1 := Nat.div_add_mod s Y.length
      have h2 : s % Y.length < Y.length := Nat.mod_lt _ hpos
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hs, Nat.mul_mod_right, List.rotate_zero]

theorem CycEq.trans {X Y Z : List α} (h₁ : CycEq X Y) (h₂ : CycEq Y Z) : CycEq X Z := by
  obtain ⟨s, rfl⟩ := h₁
  obtain ⟨u, rfl⟩ := h₂
  exact ⟨u + s, by rw [List.rotate_rotate]⟩

theorem CycEq.rotate_right {X Y : List α} (h : CycEq X Y) (k : ℕ) : CycEq X (Y.rotate k) :=
  (CycEq.rotate_left h.symm k).symm

/-- The join of a rotated list of lists is a rotation of the join. -/
theorem flatten_rotate_cyc (L : List (List α)) (k : ℕ) : CycEq (L.rotate k).flatten L.flatten := by
  rcases Nat.eq_zero_or_pos L.length with h0 | hpos
  · rw [List.length_eq_zero_iff.mp h0]; exact CycEq.refl _
  · refine ⟨(L.take (k % L.length)).flatten.length, ?_⟩
    rw [List.rotate_eq_drop_append_take_mod, List.flatten_append]
    have e : L.flatten = (L.take (k % L.length)).flatten ++ (L.drop (k % L.length)).flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    rw [e, List.rotate_append_length_eq]

/-- **Moving an item from the end of one entry to the start of a later one**, across empty entries, keeps the join. -/
theorem flatMap_move (pre mid post : List (List α × List α)) (Ap Bp Aq Bq : List α) (x : α)
    (hpre : ∀ p ∈ pre, p.2 = p.1) (hmid : ∀ p ∈ mid, p.1 = [] ∧ p.2 = []) (hpost : ∀ p ∈ post, p.2 = p.1)
    (hp : Bp = Ap ++ [x]) (hq : Aq = x :: Bq) :
    (pre ++ (Ap, Bp) :: mid ++ (Aq, Bq) :: post).flatMap Prod.snd =
      (pre ++ (Ap, Bp) :: mid ++ (Aq, Bq) :: post).flatMap Prod.fst := by
  have e₁ : pre.flatMap Prod.snd = pre.flatMap Prod.fst := List.flatMap_congr fun p hp' => hpre p hp'
  have e₂ : mid.flatMap Prod.snd = [] := by
    rw [List.flatMap_eq_nil_iff]; exact fun p hp' => (hmid p hp').2
  have e₃ : mid.flatMap Prod.fst = [] := by
    rw [List.flatMap_eq_nil_iff]; exact fun p hp' => (hmid p hp').1
  have e₄ : post.flatMap Prod.snd = post.flatMap Prod.fst := List.flatMap_congr fun p hp' => hpost p hp'
  simp only [List.flatMap_append, List.flatMap_cons, e₁, e₂, e₃, e₄, hp, hq]
  simp

/-- Two members of a list whose images have a common member are equal, when the images are joined without
repetition. -/
theorem eq_of_nodup_flatMap {α β : Type} : ∀ {l : List α} {f : α → List β}, (l.flatMap f).Nodup → ∀ {a a' : α},
    a ∈ l → a' ∈ l → ∀ {x : β}, x ∈ f a → x ∈ f a' → a = a'
  | [], _, _, _, _, ha, _, _, _, _ => by simp at ha
  | b :: l, f, h, a, a', ha, ha', x, hx, hx' => by
    rw [List.flatMap_cons] at h
    have hd := List.disjoint_of_nodup_append h
    have h2 := (List.nodup_append.mp h).2.1
    rcases List.mem_cons.mp ha with h₁ | h₁ <;> rcases List.mem_cons.mp ha' with h₂ | h₂
    · rw [h₁, h₂]
    · subst h₁
      exact absurd (List.mem_flatMap.mpr ⟨a', h₂, hx'⟩) (hd hx)
    · subst h₂
      exact absurd (List.mem_flatMap.mpr ⟨a, h₁, hx⟩) (hd hx')
    · exact eq_of_nodup_flatMap h2 h₁ h₂ hx hx'

end SymPlGH.Paper.Section14Record
