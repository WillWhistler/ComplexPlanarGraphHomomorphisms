module

public import Mathlib

/-!
# Lists whose entries are constants or copies (for the map `ρ` of Lemma 14.55)

The labels of the ring of four discs are, entry by entry, constants or copies of the labels of the disc at the two
tuples. `EntryCopies F G` says that every entry of `F x` is a constant or the entry of `G x` at a fixed index, for all `x`.
`Comm3 rel G comb D` says that the entries of `G` satisfy the relation `rel` between the value at a combination of
three points of `D` and the values at the three points. EntryCopies of entries that commute commute, and so do constants
when `rel` holds on the diagonal (`Comm3.of_copies`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.StepsRing

variable {X β : Type*}

/-- **Every entry of `F x` is a constant or a copy of an entry of `G x` at a fixed index.** -/
def EntryCopies (F G : X → List β) : Prop :=
  ∀ j : ℕ, (∃ b : Option β, ∀ x, (F x)[j]? = b) ∨ ∃ i : ℕ, ∀ x, (F x)[j]? = (G x)[i]?

theorem EntryCopies.refl (G : X → List β) : EntryCopies G G := fun j => Or.inr ⟨j, fun _ => rfl⟩

theorem EntryCopies.trans {F G K : X → List β} (h₁ : EntryCopies F G) (h₂ : EntryCopies G K) : EntryCopies F K := by
  intro j
  rcases h₁ j with ⟨b, hb⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨b, hb⟩
  · rcases h₂ i with ⟨b, hb⟩ | ⟨i', hi'⟩
    · exact Or.inl ⟨b, fun x => (hi x).trans (hb x)⟩
    · exact Or.inr ⟨i', fun x => (hi x).trans (hi' x)⟩

theorem EntryCopies.const (l : List β) (G : X → List β) : EntryCopies (fun _ => l) G := fun j => Or.inl ⟨l[j]?, fun _ => rfl⟩

theorem EntryCopies.cons {F G : X → List β} (b : β) (h : EntryCopies F G) : EntryCopies (fun x => b :: F x) G := by
  intro j
  cases j with
  | zero => exact Or.inl ⟨some b, fun _ => rfl⟩
  | succ j => simpa using h j

theorem EntryCopies.append {F₁ F₂ G : X → List β} (n : ℕ) (hn : ∀ x, (F₁ x).length = n) (h₁ : EntryCopies F₁ G)
    (h₂ : EntryCopies F₂ G) : EntryCopies (fun x => F₁ x ++ F₂ x) G := by
  intro j
  by_cases hj : j < n
  · rcases h₁ j with ⟨b, hb⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨b, fun x => by rw [List.getElem?_append_left (by rw [hn x]; exact hj), hb]⟩
    · exact Or.inr ⟨i, fun x => by rw [List.getElem?_append_left (by rw [hn x]; exact hj), hi]⟩
  · rcases h₂ (j - n) with ⟨b, hb⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨b, fun x => by rw [List.getElem?_append_right (by rw [hn x]; omega), hn x, hb]⟩
    · exact Or.inr ⟨i, fun x => by rw [List.getElem?_append_right (by rw [hn x]; omega), hn x, hi]⟩

/-- EntryCopies of the left part of an append. -/
theorem EntryCopies.left (G₁ G₂ : X → List β) (n : ℕ) (hn : ∀ x, (G₁ x).length = n) :
    EntryCopies G₁ (fun x => G₁ x ++ G₂ x) := by
  intro j
  by_cases hj : j < n
  · exact Or.inr ⟨j, fun x => (List.getElem?_append_left (by rw [hn x]; exact hj)).symm⟩
  · exact Or.inl ⟨none, fun x => List.getElem?_eq_none (by rw [hn x]; omega)⟩

/-- EntryCopies of the right part of an append. -/
theorem EntryCopies.right (G₁ G₂ : X → List β) (n : ℕ) (hn : ∀ x, (G₁ x).length = n) :
    EntryCopies G₂ (fun x => G₁ x ++ G₂ x) := by
  intro j
  refine Or.inr ⟨n + j, fun x => ?_⟩
  rw [List.getElem?_append_right (by rw [hn x]; omega), hn x, Nat.add_sub_cancel_left]

/-- EntryCopies along a map of the parameter. -/
theorem EntryCopies.comp {Y : Type*} {F G : X → List β} (h : EntryCopies F G) (p : Y → X) :
    EntryCopies (fun y => F (p y)) (fun y => G (p y)) := by
  intro j
  rcases h j with ⟨b, hb⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨b, fun y => hb (p y)⟩
  · exact Or.inr ⟨i, fun y => hi (p y)⟩

/-- A head that copies an entry, followed by copies. -/
theorem EntryCopies.cons_copy {F G : X → List β} (b : X → β) (i : ℕ) (hb : ∀ x, some (b x) = (G x)[i]?)
    (h : EntryCopies F G) : EntryCopies (fun x => b x :: F x) G := by
  intro j
  cases j with
  | zero => exact Or.inr ⟨i, fun x => by simpa using hb x⟩
  | succ j => simpa using h j

/-- EntryCopies of the tail of a list. -/
theorem EntryCopies.tail (b : X → β) (G : X → List β) : EntryCopies G (fun x => b x :: G x) :=
  fun j => Or.inr ⟨j + 1, fun _ => rfl⟩

/-- A list of fixed length between two constant lists. -/
theorem EntryCopies.sandwich (P Q : List β) (G : X → List β) (n : ℕ) (hn : ∀ x, (G x).length = n) :
    EntryCopies (fun x => P ++ G x ++ Q) G :=
  EntryCopies.append (P.length + n) (fun x => by simp [hn])
    (EntryCopies.append P.length (fun _ => rfl) (EntryCopies.const P G) (EntryCopies.refl G)) (EntryCopies.const Q G)

/-- **The entries of `G` commute with a combination** for a relation `rel` between the entry at the combination of
three points of `D` and the entries at the three points. -/
def Comm3 (rel : Option β → Option β → Option β → Option β → Prop) (G : X → List β) (comb : X → X → X → X)
    (D : X → Prop) : Prop :=
  ∀ x₁ x₂ x₃, D x₁ → D x₂ → D x₃ → ∀ j : ℕ,
    rel ((G (comb x₁ x₂ x₃))[j]?) ((G x₁)[j]?) ((G x₂)[j]?) ((G x₃)[j]?)

/-- **EntryCopies of commuting entries commute**, and constants commute when the relation holds on the diagonal. -/
theorem Comm3.of_copies {rel : Option β → Option β → Option β → Option β → Prop} (hdiag : ∀ b, rel b b b b)
    {F G : X → List β} {comb : X → X → X → X} {D : X → Prop} (hG : Comm3 rel G comb D) (hF : EntryCopies F G) :
    Comm3 rel F comb D := by
  intro x₁ x₂ x₃ h₁ h₂ h₃ j
  rcases hF j with ⟨b, hb⟩ | ⟨i, hi⟩
  · rw [hb, hb, hb, hb]
    exact hdiag b
  · rw [hi, hi, hi, hi]
    exact hG x₁ x₂ x₃ h₁ h₂ h₃ i

/-- Commuting entries of two lists of fixed lengths give commuting entries of their append. -/
theorem Comm3.append {rel : Option β → Option β → Option β → Option β → Prop} {G₁ G₂ : X → List β}
    {comb : X → X → X → X} {D : X → Prop} (n : ℕ) (hn : ∀ x, (G₁ x).length = n) (h₁ : Comm3 rel G₁ comb D)
    (h₂ : Comm3 rel G₂ comb D) : Comm3 rel (fun x => G₁ x ++ G₂ x) comb D := by
  intro x₁ x₂ x₃ d₁ d₂ d₃ j
  by_cases hj : j < n
  · have e : ∀ x, (G₁ x ++ G₂ x)[j]? = (G₁ x)[j]? := fun x =>
      List.getElem?_append_left (by rw [hn x]; exact hj)
    simp only [e]
    exact h₁ x₁ x₂ x₃ d₁ d₂ d₃ j
  · have e : ∀ x, (G₁ x ++ G₂ x)[j]? = (G₂ x)[j - n]? := fun x => by
      rw [List.getElem?_append_right (by rw [hn x]; omega), hn x]
    simp only [e]
    exact h₂ x₁ x₂ x₃ d₁ d₂ d₃ (j - n)

/-- Commuting entries along a map of the parameter that carries the combination. -/
theorem Comm3.comp {Y : Type*} {rel : Option β → Option β → Option β → Option β → Prop} {G : X → List β}
    {comb : X → X → X → X} {D : X → Prop} (h : Comm3 rel G comb D) (p : Y → X) (combY : Y → Y → Y → Y)
    (DY : Y → Prop) (hp : ∀ y₁ y₂ y₃, DY y₁ → DY y₂ → DY y₃ → p (combY y₁ y₂ y₃) = comb (p y₁) (p y₂) (p y₃))
    (hD : ∀ y, DY y → D (p y)) : Comm3 rel (fun y => G (p y)) combY DY := by
  intro y₁ y₂ y₃ d₁ d₂ d₃ j
  show rel (G (p (combY y₁ y₂ y₃)))[j]? (G (p y₁))[j]? (G (p y₂))[j]? (G (p y₃))[j]?
  rw [hp y₁ y₂ y₃ d₁ d₂ d₃]
  exact h _ _ _ (hD _ d₁) (hD _ d₂) (hD _ d₃) j

end SymPlGH.Paper.StepsRing
