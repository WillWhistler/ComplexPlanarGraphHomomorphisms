module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ValueReading

@[expose] public section

attribute [local simp] Function.swap

/-!
# Reflected copies of plane expressions

See Lemmas 17.24, 17.26 and 17.27: a reflected coupon uses the conjugate coefficients with its inputs and outputs
interchanged, the squared norm closes a prefix against its mirror, and reflection gives
conjugation. Over the atoms `A ⊕ A`, the second copy of an atom being its reflection (input and output
interchanged), an expression embeds unchanged (`PExpr.embedR`) and has a reflected copy (`PExpr.reflectR`: atoms
reflected, compositions reversed). With the matrix of a reflected atom the conjugate transpose of the matrix of
the atom, the reflected copy has the conjugate transpose value (`value_reflectR`), so the expression followed by
its reflected copy, an expression from the empty word to itself, has the squared norm of the state of the
expression as its value (`value_testR`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record LabelProp
open Matrix
open scoped Matrix Kronecker BigOperators

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)}

/-- The input words of the atoms and of their reflections. -/
abbrev inpR (inp out : A → List (Fin n)) : A ⊕ A → List (Fin n) := Sum.elim inp out

/-- The output words of the atoms and of their reflections. -/
abbrev outR (inp out : A → List (Fin n)) : A ⊕ A → List (Fin n) := Sum.elim out inp

/-- **An expression over the atoms with their reflections.** -/
def PExpr.embedR : ∀ {u v : List (Fin n)}, PExpr A inp out u v → PExpr (A ⊕ A) (inpR inp out) (outR inp out) u v
  | _, _, .atom a => .atom (Sum.inl a)
  | _, _, .id w => .id w
  | _, _, .comp f g => .comp (PExpr.embedR f) (PExpr.embedR g)
  | _, _, .tensor f g => .tensor (PExpr.embedR f) (PExpr.embedR g)

/-- **The reflected copy of an expression**: every atom reflected, compositions reversed. -/
def PExpr.reflectR : ∀ {u v : List (Fin n)}, PExpr A inp out u v → PExpr (A ⊕ A) (inpR inp out) (outR inp out) v u
  | _, _, .atom a => .atom (Sum.inr a)
  | _, _, .id w => .id w
  | _, _, .comp f g => .comp (PExpr.reflectR g) (PExpr.reflectR f)
  | _, _, .tensor f g => .tensor (PExpr.reflectR f) (PExpr.reflectR g)

/-- The atoms of a right embedding are the embedded atoms. -/
theorem atoms_embedR : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    PExpr.atoms (PExpr.embedR e) = (PExpr.atoms e).map Sum.inl
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by simp [PExpr.embedR, PExpr.atoms, atoms_embedR f, atoms_embedR g]
  | _, _, .tensor f g => by simp [PExpr.embedR, PExpr.atoms, atoms_embedR f, atoms_embedR g]

/-- The atoms of a reflected expression come from the atoms of the expression. -/
theorem atoms_reflectR : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    ∀ x ∈ PExpr.atoms (PExpr.reflectR e), ∃ a ∈ PExpr.atoms e, x = Sum.inr a
  | _, _, .atom a, x, hx => ⟨a, by simp [PExpr.atoms], by simpa [PExpr.reflectR, PExpr.atoms] using hx⟩
  | _, _, .id _, x, hx => by simp [PExpr.reflectR, PExpr.atoms] at hx
  | _, _, .comp f g, x, hx => by
    simp only [PExpr.reflectR, PExpr.atoms, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := atoms_reflectR g x hx
      exact ⟨a, by simp [PExpr.atoms, ha], rfl⟩
    · obtain ⟨a, ha, rfl⟩ := atoms_reflectR f x hx
      exact ⟨a, by simp [PExpr.atoms, ha], rfl⟩
  | _, _, .tensor f g, x, hx => by
    simp only [PExpr.reflectR, PExpr.atoms, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := atoms_reflectR f x hx
      exact ⟨a, by simp [PExpr.atoms, ha], rfl⟩
    · obtain ⟨a, ha, rfl⟩ := atoms_reflectR g x hx
      exact ⟨a, by simp [PExpr.atoms, ha], rfl⟩

variable (dim : Fin n → ℕ) {K : Type} [CommRing K] (σ : K →+* K)
  (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)

/-- The matrices of the atoms and of their reflections: the conjugate transpose for a reflection. -/
def matR : ∀ x : A ⊕ A, Matrix (WordIdx dim (outR inp out x)) (WordIdx dim (inpR inp out x)) K
  | Sum.inl a => M a
  | Sum.inr a => (M a)ᵀ.map σ

/-- The value of a right embedding is the value of the expression. -/
theorem value_embedR : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    PExpr.value dim (matR dim σ M) (PExpr.embedR e) = PExpr.value dim M e
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by
    show PExpr.value dim (matR dim σ M) (PExpr.embedR g) * PExpr.value dim (matR dim σ M) (PExpr.embedR f) = _
    rw [value_embedR f, value_embedR g]; rfl
  | _, _, .tensor f g => by
    show (PExpr.value dim (matR dim σ M) (PExpr.embedR f) ⊗ₖ PExpr.value dim (matR dim σ M) (PExpr.embedR g)).submatrix
      _ _ = _
    rw [value_embedR f, value_embedR g]; rfl

/-- **The reflected copy has the conjugate transpose value.** -/
theorem value_reflectR : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    PExpr.value dim (matR dim σ M) (PExpr.reflectR e) = (PExpr.value dim M e)ᵀ.map σ
  | _, _, .atom _ => rfl
  | _, _, .id _ => by
    show (1 : Matrix _ _ K) = (1 : Matrix _ _ K)ᵀ.map σ
    rw [Matrix.transpose_one, Matrix.map_one σ σ.map_zero σ.map_one]
  | _, _, .comp f g => by
    show PExpr.value dim (matR dim σ M) (PExpr.reflectR f) * PExpr.value dim (matR dim σ M) (PExpr.reflectR g) =
      (PExpr.value dim M g * PExpr.value dim M f)ᵀ.map σ
    rw [value_reflectR f, value_reflectR g, Matrix.transpose_mul, Matrix.map_mul]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g => by
    show (PExpr.value dim (matR dim σ M) (PExpr.reflectR f) ⊗ₖ PExpr.value dim (matR dim σ M) (PExpr.reflectR g)).submatrix
      (appendEquiv dim u u') (appendEquiv dim v v') =
      ((PExpr.value dim M f ⊗ₖ PExpr.value dim M g).submatrix (appendEquiv dim v v') (appendEquiv dim u u'))ᵀ.map σ
    rw [value_reflectR f, value_reflectR g]
    ext x y
    simp [Matrix.kroneckerMap_apply, map_mul]

/-- **The test of an expression from the empty word**: the expression followed by its reflected copy has the
squared norm of the state of the expression as its value. -/
theorem value_testR {w : List (Fin n)} (e : PExpr A inp out [] w) :
    PExpr.value dim (matR dim σ M) (.comp (PExpr.embedR e) (PExpr.reflectR e)) () () =
      ∑ y : WordIdx dim w, σ (PExpr.value dim M e y ()) * PExpr.value dim M e y () := by
  show (PExpr.value dim (matR dim σ M) (PExpr.reflectR e) * PExpr.value dim (matR dim σ M) (PExpr.embedR e)) () () = _
  rw [value_reflectR, value_embedR, Matrix.mul_apply]
  rfl

end SymPlGH.Evaluation.Ordinary.TypedRecord
