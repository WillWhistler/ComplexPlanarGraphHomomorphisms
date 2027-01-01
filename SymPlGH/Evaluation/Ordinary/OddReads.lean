module

public import SymPlGH.Evaluation.Ordinary.OddLines

/-!
# The structural tildes of the odd strand are generated

Lemmas 17.7, 17.9 and 17.16. Every structural
generator of the odd strand and of the field lines is a generated map of the structural alphabet
(COPY, its unit, the four-cycle), by an explicit plane composite: the nested cups and caps
(`cupTilde_mem`, `capTilde_mem`, `capDualTilde_mem`, `nestedCupDual_mem`), COPY and the COPY
product on one strand (`splitDualTilde_mem`, `leftActTilde_mem`), the host product
`(μ ⊗ μ)(1 ⊗ R* ⊗ 1)` and the host state `R* Ω_A` (`hostMul_mem`, `hostUnitCol_mem`), the edge
(`edgeTilde_mem`), the edge on the reversed pair as its mate through the nested cup and cap
(`edgeDualTilde_mem`) and the class cup (`classDiag_mem`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Frames
open SymPlGH.OrderedCoordinateMatrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (D : TriangleData n)

local notation "Ast" => (Word.letter () : Word Unit)

/-- The simp set of the structural reads. -/
syntax "read_simp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| read_simp [$ls,*]) => `(tactic| simp only [$ls,*, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    ofEquiv_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.symm_symm,
    Prod.mk.injEq, star_mul', star_ite_odd, star_zero, star_one, ite_and, ite_mul, mul_ite,
    zero_mul, mul_zero, mul_one, one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_self,
    Finset.univ_unique, Finset.sum_singleton, copyMatrix, unitMatrix])

/-- The copy matrix lies in the structural span. -/
theorem copy_mem_s : copyMatrix (Fin n) ∈ (structuralAlphabet D).homSpan Ast (.tensor Ast Ast) :=
  (structuralAlphabet D).gen_mem StructuralGen.copy

/-- The unit lies in the structural span. -/
theorem unit_mem_s : unitMatrix (n := n) ∈ (structuralAlphabet D).homSpan .empty Ast :=
  (structuralAlphabet D).gen_mem StructuralGen.unit

/-- The four-cycle lies in the structural span. -/
theorem four_mem_s : fourCycle D ∈ (structuralAlphabet D).homSpan (.tensor Ast Ast) (.tensor Ast Ast) :=
  (structuralAlphabet D).gen_mem StructuralGen.four

/-- The associator lies in the structural span. -/
theorem assoc_mem_s (X Y Z : Word Unit) :
    ofEquiv (Equiv.prodAssoc (Index (structuralAlphabet D).dim X) (Index (structuralAlphabet D).dim Y)
      (Index (structuralAlphabet D).dim Z)) ∈
      (structuralAlphabet D).homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) :=
  (structuralAlphabet D).read_mem (.assoc X Y Z)

/-- The right unitor lies in the structural span. -/
theorem unitR_mem_s (X : Word Unit) :
    ofEquiv (Equiv.prodUnique (Index (structuralAlphabet D).dim X) Unit) ∈
      (structuralAlphabet D).homSpan (.tensor X .empty) X :=
  (structuralAlphabet D).read_mem (.unitR X)

/-- The left unitor lies in the structural span. -/
theorem unitL_mem_s (X : Word Unit) :
    ofEquiv (Equiv.uniqueProd (Index (structuralAlphabet D).dim X) Unit) ∈
      (structuralAlphabet D).homSpan (.tensor .empty X) X :=
  (structuralAlphabet D).read_mem (.unitL X)

/-- **The class cup** `Ω_A = Δ η` is generated. -/
theorem classDiag_mem : classDiag (n := n) ∈ (structuralAlphabet D).homSpan .empty (.tensor Ast Ast) := by
  have h := (structuralAlphabet D).comp_mem (unit_mem_s D) (copy_mem_s D)
  have e : classDiag (n := n) = copyMatrix (Fin n) * unitMatrix (n := n) := by
    ext p u
    read_simp [classDiag]
    split_ifs <;> simp_all
  rw [e]; exact h

/-- **COPY on the class strand of `Xᵛ`** is generated. -/
theorem splitDualTilde_mem :
    splitDualTilde (n := n) ∈ (structuralAlphabet D).homSpan (.tensor Ast Ast) (.tensor (.tensor Ast Ast) Ast) := by
  have h := (structuralAlphabet D).comp_mem
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem Ast) (copy_mem_s D))
    ((structuralAlphabet D).adjoint_mem (assoc_mem_s D Ast Ast Ast))
  have e : splitDualTilde (n := n) = (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ copyMatrix (Fin n)) := by
    ext ⟨⟨b', c'⟩, e⟩ ⟨b, c⟩
    read_simp [splitDualTilde, ofEquiv_adj]
  rw [e]; exact h

/-- The COPY product on the class strand of `X` is the adjoint of COPY on the first strand, after the associator. -/
theorem leftActTilde_eq : leftActTilde (n := n) = ((copyMatrix (Fin n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
    (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ := by
  ext ⟨o₁, o₂⟩ ⟨d, a, b⟩
  read_simp [leftActTilde, ofEquiv_adj]
  split_ifs <;> simp_all

/-- **The COPY product on the class strand of `X`** is generated. -/
theorem leftActTilde_mem :
    leftActTilde (n := n) ∈ (structuralAlphabet D).homSpan (.tensor Ast (.tensor Ast Ast)) (.tensor Ast Ast) := by
  have h := (structuralAlphabet D).comp_mem
    ((structuralAlphabet D).adjoint_mem (assoc_mem_s D Ast Ast Ast))
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).adjoint_mem (copy_mem_s D))
      ((structuralAlphabet D).one_mem Ast))
  rw [leftActTilde_eq]; exact h

/-- **The nested cap** `(a, b, b', c) ↦ [a = c] [b = b']` is generated. -/
theorem capTilde_mem :
    capTilde (n := n) ∈ (structuralAlphabet D).homSpan (.tensor (.tensor Ast Ast) (.tensor Ast Ast)) .empty := by
  have cap := (structuralAlphabet D).adjoint_mem (classDiag_mem D)
  have h1 := (structuralAlphabet D).comp_mem (assoc_mem_s D Ast Ast (.tensor Ast Ast))
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem Ast)
      ((structuralAlphabet D).adjoint_mem (assoc_mem_s D Ast Ast Ast)))
  have h2 := (structuralAlphabet D).comp_mem h1
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem Ast)
      ((structuralAlphabet D).tensor_mem cap ((structuralAlphabet D).one_mem Ast)))
  have h3 := (structuralAlphabet D).comp_mem h2
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem Ast) (unitL_mem_s D Ast))
  have h4 := (structuralAlphabet D).comp_mem h3 cap
  have e : capTilde (n := n) = (classDiag (n := n))ᴴ *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.uniqueProd (Fin n) Unit)) *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((classDiag (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ) *
            ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n))))) := by
    ext u ⟨⟨a, b⟩, ⟨b', c⟩⟩
    read_simp [capTilde, classDiag, ofEquiv_adj, Equiv.coe_uniqueProd]
    split_ifs <;> simp_all
  rw [e]; exact h4


/-- The structural dual cap tilde is given by the cap formula of the triangle data. -/
theorem capDualTilde_eq : capDualTilde (n := n) = capTilde (n := n) := by
  ext u ⟨⟨a, b⟩, ⟨b', c⟩⟩
  simp only [capDualTilde, capTilde, and_comm]

/-- **The nested cap of the reversed pair** is generated. -/
theorem capDualTilde_mem :
    capDualTilde (n := n) ∈ (structuralAlphabet D).homSpan (.tensor (.tensor Ast Ast) (.tensor Ast Ast)) .empty := by
  rw [capDualTilde_eq]; exact capTilde_mem D

/-- **The pure nested cup** of `Xᵛ X` is generated. -/
theorem nestedCupDual_mem :
    nestedCupDual (n := n) ∈ (structuralAlphabet D).homSpan .empty (.tensor (.tensor Ast Ast) (.tensor Ast Ast)) := by
  have e : nestedCupDual (n := n) = (capDualTilde (n := n))ᴴ := by
    ext ⟨⟨a, b⟩, ⟨b', c⟩⟩ u
    simp only [nestedCupDual, capDualTilde, Matrix.conjTranspose_apply]
    split_ifs <;> simp
  rw [e]; exact (structuralAlphabet D).adjoint_mem (capDualTilde_mem D)

/-- **The nested cup with COPY** is generated. -/
theorem cupTilde_mem :
    cupTilde (n := n) ∈ (structuralAlphabet D).homSpan Ast (.tensor (.tensor Ast Ast) (.tensor Ast Ast)) := by
  have h1 := (structuralAlphabet D).comp_mem (copy_mem_s D)
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem Ast)
      ((structuralAlphabet D).adjoint_mem (unitL_mem_s D Ast)))
  have h2 := (structuralAlphabet D).comp_mem h1
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem Ast)
      ((structuralAlphabet D).tensor_mem (classDiag_mem D) ((structuralAlphabet D).one_mem Ast)))
  have h3 := (structuralAlphabet D).comp_mem h2
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem Ast) (assoc_mem_s D Ast Ast Ast))
  have h4 := (structuralAlphabet D).comp_mem h3
    ((structuralAlphabet D).adjoint_mem (assoc_mem_s D Ast Ast (.tensor Ast Ast)))
  have e : cupTilde (n := n) = (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))) *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classDiag (n := n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.uniqueProd (Fin n) Unit))ᴴ) *
            copyMatrix (Fin n)))) := by
    ext ⟨⟨a, b⟩, ⟨b', c⟩⟩ C
    read_simp [cupTilde, classDiag, ofEquiv_adj, Equiv.coe_uniqueProd]
    have hU : ((Equiv.uniqueProd (Fin n) Unit).symm C).2 = C := rfl
    simp only [hU]
    split_ifs <;> simp_all
  rw [e]; exact h4

/-- **The host product** `(μ ⊗ μ)(1 ⊗ R* ⊗ 1)` is generated. -/
theorem hostMul_mem :
    hostMul D ∈ (structuralAlphabet D).homSpan (.tensor (.tensor Ast Ast) (.tensor Ast Ast)) (.tensor Ast Ast) := by
  have h1 := (structuralAlphabet D).comp_mem (assoc_mem_s D Ast Ast (.tensor Ast Ast))
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem Ast)
      ((structuralAlphabet D).adjoint_mem (assoc_mem_s D Ast Ast Ast)))
  have h2 := (structuralAlphabet D).comp_mem h1
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem Ast)
      ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).adjoint_mem (four_mem_s D))
        ((structuralAlphabet D).one_mem Ast)))
  have h3 := (structuralAlphabet D).comp_mem h2
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem Ast) (assoc_mem_s D Ast Ast Ast))
  have h4 := (structuralAlphabet D).comp_mem h3
    ((structuralAlphabet D).adjoint_mem (assoc_mem_s D Ast Ast (.tensor Ast Ast)))
  have h5 := (structuralAlphabet D).comp_mem h4
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).adjoint_mem (copy_mem_s D))
      ((structuralAlphabet D).adjoint_mem (copy_mem_s D)))
  have e : hostMul D = ((copyMatrix (Fin n))ᴴ ⊗ₖ (copyMatrix (Fin n))ᴴ) *
      ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((fourCycle D)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
            (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ) *
              ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))))) := by
    ext ⟨o₁, o₂⟩ ⟨⟨p, q⟩, ⟨a, b⟩⟩
    read_simp [hostMul, ofEquiv_adj]
    split_ifs <;> simp_all
  rw [e]; exact h5

/-- The host state `R* Ω_A` as a column. -/
def hostUnitCol : Matrix (Fin n × Fin n) Unit ℂ := fun x _ => hostUnitState D x

/-- **The host state** `R* Ω_A` is generated. -/
theorem hostUnitCol_mem :
    hostUnitCol D ∈ (structuralAlphabet D).homSpan .empty (.tensor Ast Ast) := by
  have h := (structuralAlphabet D).comp_mem (classDiag_mem D)
    ((structuralAlphabet D).adjoint_mem (four_mem_s D))
  have e : hostUnitCol D = (fourCycle D)ᴴ * classDiag (n := n) := by
    ext x u
    read_simp [hostUnitCol, hostUnitState, classDiag]
  rw [e]; exact h


/-- **The edge tilde** (left multiplication by `U` in host coordinates) is generated. -/
theorem edgeTilde_mem :
    edgeTilde D ∈ (structuralAlphabet D).homSpan (.tensor Ast Ast) (.tensor Ast Ast) := by
  have h1 := (structuralAlphabet D).comp_mem
    ((structuralAlphabet D).adjoint_mem (unitL_mem_s D (.tensor Ast Ast)))
    ((structuralAlphabet D).tensor_mem (hostUnitCol_mem D) ((structuralAlphabet D).one_mem (.tensor Ast Ast)))
  have h2 := (structuralAlphabet D).comp_mem h1 (hostMul_mem D)
  have h3 := Submodule.smul_mem _ D.scale h2
  have e : edgeTilde D = D.scale • (hostMul D * ((hostUnitCol D ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
      (ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit))ᴴ)) := by
    rw [edgeTilde_eq_hostMul]
    ext ⟨o₁, o₂⟩ ⟨a, b⟩
    have hU : ∀ x : Fin n × Fin n, ((Equiv.uniqueProd (Fin n × Fin n) Unit).symm x).2 = x := fun _ => rfl
    read_simp [hostUnitCol, ofEquiv_adj, Matrix.smul_apply, smul_eq_mul, hU]
  rw [e]; exact h3

/-- **The edge on the reversed pair** is the mate of the edge tilde through the nested cup and
cap, hence generated. -/
theorem edgeDualTilde_mem :
    edgeDualTilde D ∈ (structuralAlphabet D).homSpan (.tensor Ast Ast) (.tensor Ast Ast) := by
  have h1 := (structuralAlphabet D).comp_mem
    ((structuralAlphabet D).adjoint_mem (unitR_mem_s D (.tensor Ast Ast)))
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem (.tensor Ast Ast)) (nestedCupDual_mem D))
  have h2 := (structuralAlphabet D).comp_mem h1
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem (.tensor Ast Ast))
      ((structuralAlphabet D).tensor_mem (edgeTilde_mem D) ((structuralAlphabet D).one_mem (.tensor Ast Ast))))
  have h3 := (structuralAlphabet D).comp_mem h2
    ((structuralAlphabet D).adjoint_mem (assoc_mem_s D (.tensor Ast Ast) (.tensor Ast Ast) (.tensor Ast Ast)))
  have h4 := (structuralAlphabet D).comp_mem h3
    ((structuralAlphabet D).tensor_mem (capTilde_mem D) ((structuralAlphabet D).one_mem (.tensor Ast Ast)))
  have h5 := (structuralAlphabet D).comp_mem h4 (unitL_mem_s D (.tensor Ast Ast))
  have e : edgeDualTilde D = ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit) *
      ((capTilde (n := n) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
        ((ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)))ᴴ *
          (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
              (edgeTilde D ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) *
            (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ nestedCupDual (n := n)) *
              (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ)))) := by
    ext ⟨o₁, o₂⟩ ⟨a, b⟩
    have hU : ∀ x : Fin n × Fin n, ((Equiv.prodUnique (Fin n × Fin n) Unit).symm x).1 = x := fun _ => rfl
    read_simp [edgeDualTilde, capTilde, nestedCupDual, ofEquiv_adj, Equiv.coe_uniqueProd, hU]
  rw [e]; exact h5


end SymPlGH.Evaluation.Ordinary
