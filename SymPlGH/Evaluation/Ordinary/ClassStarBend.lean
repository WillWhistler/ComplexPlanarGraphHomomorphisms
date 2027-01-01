module

public import SymPlGH.Evaluation.Ordinary.ClassStarCodePass

/-!
# The code passes the split tilde: unbending the bent split star

See Section 17. The split tilde is the bent split star
with its input bent back down by the nested cap:
`splitTilde = λ (cap ⊗ 1) α⁻¹ (1 ⊗ σ) ρ⁻¹` (`splitTilde_unbend`), where every factor but the state
`σ` is a generated map of the code alphabet. So the code passes the split tilde as soon as it
passes `σ` (`splitTilde_codePasses_of`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
  (φ : Fin n → ℂ)

local notation "Ast" => (Word.letter () : Word Unit)

/-- The right unitor inverse on the pair. -/
abbrev unbend₁ : Matrix ((Fin n × Fin n) × Unit) (Fin n × Fin n) ℂ :=
  (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ

/-- The bent star beside the pair. -/
abbrev unbend₂ : Matrix ((Fin n × Fin n) × ((Fin n × Fin n) × ((Fin n × Fin n) × Fin n)))
    ((Fin n × Fin n) × Unit) ℂ :=
  (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
    (Matrix.of fun z (_ : Unit) => splitBent D φ z)

/-- The associator inverse. -/
abbrev unbend₃ : Matrix (((Fin n × Fin n) × (Fin n × Fin n)) × ((Fin n × Fin n) × Fin n))
    ((Fin n × Fin n) × ((Fin n × Fin n) × ((Fin n × Fin n) × Fin n))) ℂ :=
  (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) ((Fin n × Fin n) × Fin n)))ᴴ

/-- The nested cap on the input and its bent copy. -/
abbrev unbend₄ : Matrix (Unit × ((Fin n × Fin n) × Fin n))
    (((Fin n × Fin n) × (Fin n × Fin n)) × ((Fin n × Fin n) × Fin n)) ℂ :=
  capTilde (n := n) ⊗ₖ (1 : Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℂ)

/-- The left unitor. -/
abbrev unbend₅ : Matrix ((Fin n × Fin n) × Fin n) (Unit × ((Fin n × Fin n) × Fin n)) ℂ :=
  ofEquiv (Equiv.uniqueProd ((Fin n × Fin n) × Fin n) Unit)

/-- **The split tilde is the unbent split star.** -/
theorem splitTilde_unbend :
    splitTilde D φ = unbend₅ (n := n) * (unbend₄ (n := n) * (unbend₃ (n := n) *
      (unbend₂ D φ * unbend₁ (n := n)))) := by
  ext ⟨⟨a', b'⟩, c⟩ ⟨a, b⟩
  rw [ofEquiv_mul_apply, Matrix.mul_apply]
  simp only [Equiv.symm_symm, Equiv.uniqueProd_symm_apply, ofEquiv_adj, ofEquiv_mul_apply,
    mul_ofEquiv_apply', Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.prodUnique_symm_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, capTilde, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq]
  rfl

variable {D PK φ}

/-- **The code passes the split tilde** when it passes the bent split star, given the naturality
of the crossing of the pair for generated maps and for `P_K`. -/
theorem splitTilde_codePasses_of
    (natR : ∀ {Y Z : Word Unit} {g : Mat (codeAlphabet D PK).dim Y Z},
      g ∈ (codeAlphabet D PK).homSpan Y Z → NaturalRight (codeAlphabet D PK) (codeCross D PK) pair g)
    (idem : PK * PK = PK)
    (natPK : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) PK pair)
    (hσ : CodePasses D PK (X := .empty) (Y := Z5) (Matrix.of fun z _ => splitBent D φ z)) :
    CodePasses D PK (X := pair) (Y := .tensor pair Ast) (splitTilde D φ) := by
  have h1 : CodePasses D PK (X := pair) (Y := .tensor pair .empty) (unbend₁ (n := n)) :=
    codePasses_of_natural (natR ((codeAlphabet D PK).read_mem (.adjoint (.unitR pair))))
  have h2 := hσ.tensor_left pair idem natPK
  have h3 : CodePasses D PK (X := .tensor pair Z5) (Y := .tensor (.tensor pair pair) (.tensor pair Ast))
      (unbend₃ (n := n)) :=
    codePasses_of_natural (natR ((codeAlphabet D PK).read_mem (.adjoint (.assoc pair pair (.tensor pair Ast)))))
  have h4 : CodePasses D PK (X := .tensor (.tensor pair pair) (.tensor pair Ast))
      (Y := .tensor .empty (.tensor pair Ast)) (unbend₄ (n := n)) :=
    codePasses_of_natural (natR ((codeAlphabet D PK).tensor_mem (structural_mem D PK (capTilde_mem D))
      ((codeAlphabet D PK).one_mem (.tensor pair Ast))))
  have h5 : CodePasses D PK (X := .tensor .empty (.tensor pair Ast)) (Y := .tensor pair Ast)
      (unbend₅ (n := n)) :=
    codePasses_of_natural (natR ((codeAlphabet D PK).read_mem (.unitL (.tensor pair Ast))))
  have total := (((h1.comp h2).comp h3).comp h4).comp h5
  convert total using 1
  exact splitTilde_unbend D φ

end SymPlGH.Evaluation.Ordinary
