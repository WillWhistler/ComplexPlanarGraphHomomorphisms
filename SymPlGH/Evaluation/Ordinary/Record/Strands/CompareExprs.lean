module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.BentReading
public import SymPlGH.Evaluation.Ordinary.Record.StrandWidth

/-!
# Rotations and reflections of expressions over atoms and their reflected copies

See Lemmas 17.26, 17.27 and 12.8.

Over the atoms `A ⊕ A` (the atoms and their reflected copies):
* **the reflection of an expression** (`PExpr.flipR`) exchanges every atom with its reflected copy and reverses
  compositions; a tensor product becomes the composite of the two reflected factors beside identities, so that its
  strand program is the mirror of the strand program of the expression (`flatten_flipR`);
* **the rotation by a letter** (`rotLetterE`) of an expression from the empty word whose first letter is `x`: the
  cup of `x`, the expression beside it, then the reflected cup of `x` on the first two letters; its strand program
  is the rotation of the strand program by the strands of `x` (`flatten_rotLetterE`), and the rotation by a word
  (`rotWordE`) rotates by its strands (`flatten_rotWordE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open scoped BigOperators Matrix

/-! ## Mirrors of strand programs -/

section Moves

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (σ : K →+* K)

end Moves

/-! ## Reflections and copies of expressions -/

section Exprs

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)}

/-- **The reflection of an expression over the atoms and their reflected copies**: every atom exchanged with its
reflected copy, compositions reversed, a tensor product the composite of the reflected factors beside
identities. -/
def PExpr.flipR : ∀ {u v : List (Fin n)}, PExpr (A ⊕ A) (inpR inp out) (outR inp out) u v →
    PExpr (A ⊕ A) (inpR inp out) (outR inp out) v u
  | _, _, .atom (Sum.inl a) => PExpr.atom (inp := inpR inp out) (out := outR inp out) (Sum.inr a)
  | _, _, .atom (Sum.inr a) => PExpr.atom (inp := inpR inp out) (out := outR inp out) (Sum.inl a)
  | _, _, .id w => .id w
  | _, _, .comp f g => .comp (PExpr.flipR g) (PExpr.flipR f)
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g =>
      .comp (.tensor (.id v) (PExpr.flipR g)) (.tensor (PExpr.flipR f) (.id u'))

/-- An atom exchanged with its reflected copy. -/
def swapR : A ⊕ A → A ⊕ A
  | Sum.inl a => Sum.inr a
  | Sum.inr a => Sum.inl a

/-- The atoms of a flipped expression come from the atoms of the expression. -/
theorem atoms_flipR : ∀ {u v : List (Fin n)} (e : PExpr (A ⊕ A) (inpR inp out) (outR inp out) u v),
    ∀ x ∈ PExpr.atoms (PExpr.flipR e), ∃ y ∈ PExpr.atoms e, x = swapR y
  | _, _, .atom (Sum.inl a), x, hx => ⟨.inl a, by simp [PExpr.atoms], by simpa [PExpr.flipR, PExpr.atoms, swapR] using hx⟩
  | _, _, .atom (Sum.inr a), x, hx => ⟨.inr a, by simp [PExpr.atoms], by simpa [PExpr.flipR, PExpr.atoms, swapR] using hx⟩
  | _, _, .id _, x, hx => by simp [PExpr.flipR, PExpr.atoms] at hx
  | _, _, .comp f g, x, hx => by
    simp only [PExpr.flipR, PExpr.atoms, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := atoms_flipR g x hx
      exact ⟨y, by simp [PExpr.atoms, hy], rfl⟩
    · obtain ⟨y, hy, rfl⟩ := atoms_flipR f x hx
      exact ⟨y, by simp [PExpr.atoms, hy], rfl⟩
  | _, _, .tensor f g, x, hx => by
    simp only [PExpr.flipR, PExpr.atoms, List.mem_append, List.nil_append, List.append_nil] at hx
    rcases hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := atoms_flipR g x hx
      exact ⟨y, by simp [PExpr.atoms, hy], rfl⟩
    · obtain ⟨y, hy, rfl⟩ := atoms_flipR f x hx
      exact ⟨y, by simp [PExpr.atoms, hy], rfl⟩

/-- **The copy `b` of an expression**: every atom `a` read as the atom `(b, a)`. -/
def PExpr.copyAt (b : Bool) : ∀ {u v : List (Fin n)}, PExpr A inp out u v →
    PExpr (Bool × A) (fun x => inp x.2) (fun x => out x.2) u v
  | _, _, .atom a => .atom (b, a)
  | _, _, .id w => .id w
  | _, _, .comp f g => .comp (PExpr.copyAt b f) (PExpr.copyAt b g)
  | _, _, .tensor f g => .tensor (PExpr.copyAt b f) (PExpr.copyAt b g)

/-- The atoms of a copied expression are the copied atoms. -/
theorem atoms_copyAt (b : Bool) : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    PExpr.atoms (PExpr.copyAt b e) = (PExpr.atoms e).map (Prod.mk b)
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by simp [PExpr.copyAt, PExpr.atoms, atoms_copyAt b f, atoms_copyAt b g]
  | _, _, .tensor f g => by simp [PExpr.copyAt, PExpr.atoms, atoms_copyAt b f, atoms_copyAt b g]

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (s : Fin n → ℕ)

variable (σ : K →+* K)

end Exprs

/-! ## Rotations by letters -/

section Rotations

variable {n : ℕ} {N : ℕ} {A : Type} {inp out : A → List (Fin n)} (letter : CompiledLetter N → Fin n)
  (cup : CompiledLetter N → A) (hin : ∀ x, inp (cup x) = [])
  (hout : ∀ x, out (cup x) = [letter (CompiledLetter.dualL x), letter x])

/-- The cup of a letter, from the empty word to `x* x`. -/
def letterCupE (x : CompiledLetter N) :
    PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] [letter (CompiledLetter.dualL x), letter x] :=
  castP (u := inpR inp out (Sum.inl (cup x))) (v := outR inp out (Sum.inl (cup x)))
    (show inpR inp out (Sum.inl (cup x)) = [] from hin x)
    (show outR inp out (Sum.inl (cup x)) = [letter (CompiledLetter.dualL x), letter x] from hout x)
    (.atom (Sum.inl (cup x)))

/-- The reflected cup of a letter, from `x* x` to the empty word. -/
def letterCapE (x : CompiledLetter N) :
    PExpr (A ⊕ A) (inpR inp out) (outR inp out) [letter (CompiledLetter.dualL x), letter x] [] :=
  castP (u := inpR inp out (Sum.inr (cup x))) (v := outR inp out (Sum.inr (cup x)))
    (show inpR inp out (Sum.inr (cup x)) = [letter (CompiledLetter.dualL x), letter x] from hout x)
    (show outR inp out (Sum.inr (cup x)) = [] from hin x)
    (.atom (Sum.inr (cup x)))

/-- **The rotation by a letter** of an expression from the empty word whose first letter is `x`: the first letter
moved to the end by the cup of `x` and the reflected cup of `x`. -/
def rotLetterE (x : CompiledLetter N) {r : List (Fin n)}
    (E : PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] (letter x :: r)) :
    PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] (r ++ [letter x]) :=
  .comp (.comp (letterCupE letter cup hin hout x)
      (castP (u := [letter (CompiledLetter.dualL x)] ++ ([] ++ [letter x]))
        (v := [letter (CompiledLetter.dualL x)] ++ ((letter x :: r) ++ [letter x])) (by simp) (by simp)
        (.tensor (.id [letter (CompiledLetter.dualL x)]) (.tensor E (.id [letter x])))))
    (castP (u := [letter (CompiledLetter.dualL x), letter x] ++ (r ++ [letter x])) (v := [] ++ (r ++ [letter x]))
      rfl (List.nil_append _) (.tensor (letterCapE letter cup hin hout x) (.id (r ++ [letter x]))))

/-- **The rotation by a word** of an expression from the empty word beginning with it. -/
def rotWordE : ∀ (l : List (CompiledLetter N)) {r : List (Fin n)},
    PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] (l.map letter ++ r) →
      PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] (r ++ l.map letter)
  | [], r, E => castP rfl (by simp) E
  | x :: l, r, E => castP rfl (by simp)
      (rotWordE l (r := r ++ [letter x]) (castP rfl (by simp)
        (rotLetterE letter cup hin hout x (r := l.map letter ++ r) (castP rfl (by simp) E))))

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (s : Fin n → ℕ) (σ : K →+* K)
  (prog : A ⊕ A → List (Move K sd))

/-- The atoms of a rotated expression are the atoms of the expression and the letter cups. -/
theorem atoms_rotWordE : ∀ (l : List (CompiledLetter N)) {r : List (Fin n)}
    (E : PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] (l.map letter ++ r)),
    ∀ y ∈ PExpr.atoms (rotWordE letter cup hin hout l E),
      y ∈ PExpr.atoms E ∨ ∃ x, y = Sum.inl (cup x) ∨ y = Sum.inr (cup x)
  | [], r, E, y, hy => by
    simp only [rotWordE, atoms_castP] at hy
    exact Or.inl hy
  | x :: l, r, E, y, hy => by
    simp only [rotWordE, atoms_castP] at hy
    rcases atoms_rotWordE l _ y hy with hy | hy
    · simp only [rotLetterE, letterCupE, letterCapE, PExpr.atoms, atoms_castP, List.mem_append, List.nil_append,
        List.append_nil, List.mem_singleton] at hy
      rcases hy with (hy | hy) | hy
      · exact Or.inr ⟨x, Or.inl hy⟩
      · exact Or.inl hy
      · exact Or.inr ⟨x, Or.inr hy⟩
    · exact Or.inr hy

end Rotations

end SymPlGH.Evaluation.Ordinary.TypedRecord
