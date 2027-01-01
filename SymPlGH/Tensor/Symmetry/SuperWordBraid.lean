module

public import SymPlGH.Decision.Spaces.Fibres.Statement

/-!
# The symmetry of words in an ordinary fibre

Theorem 13.32: a faithful unitary tensor functor to ordinary finite
Hilbert spaces makes this symmetry the flip. An ordinary fibre on words reads the symmetry of
two letters as the coordinate flip; by the hexagons it reads the symmetry of any two words as the
coordinate flip (`OrdinaryWordFibre.map_braiding_word`). On the way: whiskerings are Kronecker
products with the identity (`map_whiskerRight`, `map_whiskerLeft`) and the inverse coherence maps
are read as the inverse permutations (`map_assoc_inv`, `map_leftUnitor_inv`,
`map_rightUnitor_inv`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Fibres

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words OrderedCoordinateMatrix Word
open scoped Matrix Kronecker

universe u v

section Perm

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ]

private theorem ofEquiv_inv_eq {M : Matrix β α ℂ} {N : Matrix α β ℂ} (e : β ≃ α)
    (hN : N = ofEquiv e) (h : M * N = 1) : M = ofEquiv e.symm := by
  calc M = M * (N * ofEquiv e.symm) := by
        rw [hN, ofEquiv_trans, show e.symm.trans e = Equiv.refl α from
          Equiv.ext fun x => e.apply_symm_apply x, ofEquiv_refl, Matrix.mul_one]
    _ = ofEquiv e.symm := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]

private theorem braid_right_eq (P : Matrix (β × α) (α × β) ℂ) (Q : Matrix (γ × α) (α × γ) ℂ)
    (hP : P = ofEquiv (Equiv.prodComm α β)) (hQ : Q = ofEquiv (Equiv.prodComm α γ)) :
    ofEquiv (Equiv.prodAssoc β γ α).symm * ((1 : Matrix β β ℂ) ⊗ₖ Q) *
        ofEquiv (Equiv.prodAssoc β α γ) * (P ⊗ₖ (1 : Matrix γ γ ℂ)) *
        ofEquiv (Equiv.prodAssoc α β γ).symm = ofEquiv (Equiv.prodComm α (β × γ)) := by
  rw [hP, hQ, ← ofEquiv_refl (X := β), ← ofEquiv_refl (X := γ), ofEquiv_prod, ofEquiv_prod,
    ofEquiv_trans, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans]
  exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

private theorem braid_left_eq (P : Matrix (γ × β) (β × γ) ℂ) (Q : Matrix (γ × α) (α × γ) ℂ)
    (hP : P = ofEquiv (Equiv.prodComm β γ)) (hQ : Q = ofEquiv (Equiv.prodComm α γ)) :
    ofEquiv (Equiv.prodAssoc γ α β) * (Q ⊗ₖ (1 : Matrix β β ℂ)) *
        ofEquiv (Equiv.prodAssoc α γ β).symm * ((1 : Matrix α α ℂ) ⊗ₖ P) *
        ofEquiv (Equiv.prodAssoc α β γ) = ofEquiv (Equiv.prodComm (α × β) γ) := by
  rw [hP, hQ, ← ofEquiv_refl (X := α), ← ofEquiv_refl (X := β), ofEquiv_prod, ofEquiv_prod,
    ofEquiv_trans, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans]
  exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

private theorem braid_unit_right_eq (M : Matrix (Unit × α) α ℂ) (N : Matrix α (α × Unit) ℂ)
    (hM : M = ofEquiv (Equiv.uniqueProd α Unit).symm) (hN : N = ofEquiv (Equiv.prodUnique α Unit)) :
    M * N = ofEquiv (Equiv.prodComm α Unit) := by
  rw [hM, hN, ofEquiv_trans]
  exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

private theorem braid_unit_left_eq (M : Matrix (α × Unit) α ℂ) (N : Matrix α (Unit × α) ℂ)
    (hM : M = ofEquiv (Equiv.prodUnique α Unit).symm) (hN : N = ofEquiv (Equiv.uniqueProd α Unit)) :
    M * N = ofEquiv (Equiv.prodComm Unit α) := by
  rw [hM, hN, ofEquiv_trans]
  exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

end Perm

variable {T : Type u} [Category.{v} T] [MonoidalCategory T] {symT : SymmetricCategory T}
  [Preadditive T] [Linear ℂ T] [MonoidalPreadditive T] [MonoidalLinear ℂ T]
  {d : MonoidalDagger T} {V : Bool → T} {r : 𝟙_ T ⟶ V false ⊗ V true}
  {s : 𝟙_ T ⟶ V true ⊗ V false} {p : ℕ}

namespace OrdinaryWordFibre

variable (ω : OrdinaryWordFibre T d V r s p)

local notation "I[" X "]" => Index (fun _ : Bool => ω.n) X

/-- The fibre functor sends right whiskering of word morphisms to the corresponding tensor with an
    identity. -/
theorem map_whiskerRight {U U' : Word Bool} (f : real V U ⟶ real V U') (Z : Word Bool) :
    ω.map (U := .tensor U Z) (U' := .tensor U' Z) (f ▷ real V Z) =
      ω.map f ⊗ₖ (1 : Matrix I[Z] I[Z] ℂ) := by
  rw [← tensorHom_id, ω.map_tensor, ω.map_id]

/-- The fibre functor sends left whiskering of word morphisms to the corresponding tensor with an
    identity. -/
theorem map_whiskerLeft (Z : Word Bool) {U U' : Word Bool} (f : real V U ⟶ real V U') :
    ω.map (U := .tensor Z U) (U' := .tensor Z U') (real V Z ◁ f) =
      (1 : Matrix I[Z] I[Z] ℂ) ⊗ₖ ω.map f := by
  rw [← id_tensorHom, ω.map_tensor, ω.map_id]

/-- The fibre maps the inverse associator of words to the associator matrix. -/
theorem map_assoc_inv (U W X : Word Bool) :
    ω.map (U := .tensor U (.tensor W X)) (U' := .tensor (.tensor U W) X)
        (α_ (real V U) (real V W) (real V X)).inv =
      ofEquiv (Equiv.prodAssoc I[U] I[W] I[X]).symm :=
  ofEquiv_inv_eq _ (ω.map_assoc U W X) (by
    have h := ω.map_comp (U := .tensor (.tensor U W) X) (U' := .tensor U (.tensor W X))
      (U'' := .tensor (.tensor U W) X) (α_ (real V U) (real V W) (real V X)).hom
      (α_ (real V U) (real V W) (real V X)).inv
    rw [Iso.hom_inv_id, ω.map_id] at h
    exact h.symm)

/-- The fibre functor sends the inverse left unitor of a word to the permutation matrix of the
    reindexing `I[U] ≃ Unit × I[U]`. -/
theorem map_leftUnitor_inv (U : Word Bool) :
    ω.map (U := U) (U' := .tensor .empty U) (λ_ (real V U)).inv =
      ofEquiv (Equiv.uniqueProd I[U] Unit).symm :=
  ofEquiv_inv_eq _ (ω.map_leftUnitor U) (by
    have h := ω.map_comp (U := .tensor .empty U) (U' := U) (U'' := .tensor .empty U)
      (λ_ (real V U)).hom (λ_ (real V U)).inv
    rw [Iso.hom_inv_id, ω.map_id] at h
    exact h.symm)

/-- The fibre functor sends the inverse right unitor of a word to the permutation matrix of the
    reindexing `I[U] ≃ I[U] × Unit`. -/
theorem map_rightUnitor_inv (U : Word Bool) :
    ω.map (U := U) (U' := .tensor U .empty) (ρ_ (real V U)).inv =
      ofEquiv (Equiv.prodUnique I[U] Unit).symm :=
  ofEquiv_inv_eq _ (ω.map_rightUnitor U) (by
    have h := ω.map_comp (U := .tensor U .empty) (U' := U) (U'' := .tensor U .empty)
      (ρ_ (real V U)).hom (ρ_ (real V U)).inv
    rw [Iso.hom_inv_id, ω.map_id] at h
    exact h.symm)

/-- The symmetry of a letter and a word is the coordinate flip. -/
theorem map_braiding_letter (a : Bool) : ∀ U : Word Bool,
    ω.map (U := .tensor (.letter a) U) (U' := .tensor U (.letter a))
      (β_ (V a) (real V U)).hom = ofEquiv (Equiv.prodComm I[.letter a] I[U])
  | .empty => by
    rw [braiding_tensorUnit_right]
    rw [ω.map_comp (U := .tensor (.letter a) .empty) (U' := .letter a) (U'' := .tensor .empty (.letter a))]
    exact braid_unit_right_eq _ _ (ω.map_leftUnitor_inv (.letter a)) (ω.map_rightUnitor (.letter a))
  | .letter b => ω.map_braiding a b
  | .tensor Y Z => by
    erw [BraidedCategory.braiding_tensor_right_hom]
    simp only [ω.map_comp (U := .tensor (.letter a) (.tensor Y Z)) (U' := .tensor (.tensor (.letter a) Y) Z),
      ω.map_comp (U := .tensor (.tensor (.letter a) Y) Z) (U' := .tensor (.tensor Y (.letter a)) Z),
      ω.map_comp (U := .tensor (.tensor Y (.letter a)) Z) (U' := .tensor Y (.tensor (.letter a) Z)),
      ω.map_comp (U := .tensor Y (.tensor (.letter a) Z)) (U' := .tensor Y (.tensor Z (.letter a)))]
    rw [ω.map_assoc_inv, ω.map_whiskerRight (U := .tensor (.letter a) Y) (U' := .tensor Y (.letter a)),
      ω.map_assoc, ω.map_whiskerLeft Y (U := .tensor (.letter a) Z) (U' := .tensor Z (.letter a)),
      ω.map_assoc_inv]
    exact braid_right_eq _ _ (map_braiding_letter a Y) (map_braiding_letter a Z)

/-- **The symmetry of two words is the coordinate flip.** -/
theorem map_braiding_word : ∀ U W : Word Bool,
    ω.map (U := .tensor U W) (U' := .tensor W U) (β_ (real V U) (real V W)).hom =
      ofEquiv (Equiv.prodComm I[U] I[W])
  | .empty, W => by
    rw [braiding_tensorUnit_left]
    rw [ω.map_comp (U := .tensor .empty W) (U' := W) (U'' := .tensor W .empty)]
    exact braid_unit_left_eq _ _ (ω.map_rightUnitor_inv W) (ω.map_leftUnitor W)
  | .letter a, W => ω.map_braiding_letter a W
  | .tensor X Y, W => by
    erw [BraidedCategory.braiding_tensor_left_hom]
    simp only [ω.map_comp (U := .tensor (.tensor X Y) W) (U' := .tensor X (.tensor Y W)),
      ω.map_comp (U := .tensor X (.tensor Y W)) (U' := .tensor X (.tensor W Y)),
      ω.map_comp (U := .tensor X (.tensor W Y)) (U' := .tensor (.tensor X W) Y),
      ω.map_comp (U := .tensor (.tensor X W) Y) (U' := .tensor (.tensor W X) Y)]
    rw [ω.map_assoc, ω.map_whiskerLeft X (U := .tensor Y W) (U' := .tensor W Y), ω.map_assoc_inv,
      ω.map_whiskerRight (U := .tensor X W) (U' := .tensor W X), ω.map_assoc]
    exact braid_left_eq _ _ (map_braiding_word Y W) (map_braiding_word X W)

end OrdinaryWordFibre

end SymPlGH.Decision.Spaces.Fibres
