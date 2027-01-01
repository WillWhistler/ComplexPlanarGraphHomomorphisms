module

public import SymPlGH.Evaluation.Odd.Fine.OpenedReaders

/-!
# A reader on the second factor of the opened product (Section 15)

See Section 15. In the opening `F(Y) = K ⊗ Y` the balance `p_K` of `F(Y) ⊗_K F(Y)` reads the code
coordinate `b` of the second factor as the right action of the basis point `e_b` on the first factor
(`openedBalance_apply'`). Since the right action is an action (`rightActM_mul`), a right
multiplication `R(h)` on the code coordinate of the second factor passes the balance as the right
action of `h` on the first factor: `p_K (1 ⊗ (R(h) ⊗ ρ)) = (R_act(h) ⊗ ρ) p_K`
(`openedBalance_mul_kron_right`). The balance being a coisometry, the sandwich of the opened product
with the reader of an action on the second factor is `∑ₓ F(μ) (R_act(h_x) ⊗ ρ_x) F(μ)^*`
(`openedMul_rightReader_sandwich`); for the coordinate COPY of `Y` this is the Hadamard product on
`Y` of the right action with the fibre (`letterProduct_copy_conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Kronecker

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- Entry formula for the opened balance matrix as a Kronecker delta times the right action of a
    basis vector. -/
theorem openedBalance_apply' (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (p : (G × Y) × Y) (q : (G × Y) × (G × Y)) :
    openedBalance m c' p q =
      (if p.2 = q.2.2 then 1 else 0) * rightActM m c' (Pi.single q.2.1 1) p.1 q.1 := by
  simp only [openedBalance, rightActM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Entry formula for the right action of the basis vector at `b` through `c'`. -/
theorem rightActM_single_apply (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ) (b : G)
    (P Q : G × Y) : rightActM m c' (Pi.single b 1) P Q = ∑ s, m P.1 (Q.1, s) * c' (s, P.2) (Q.2, b) := by
  simp [rightActM, Pi.single_apply]

/-- The right actions of the basis points, weighted by a column of a right multiplication, are the
right action of that column. -/
theorem sum_rightActM_single_mul (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (h : G → ℂ) (b₂ : G) (P Q : G × Y) :
    ∑ b, rightActM m c' (Pi.single b 1) P Q * rightMulM m h b b₂ =
      rightActM m c' (fun u => ∑ p, ∑ q, m u (p, q) * (Pi.single b₂ (1 : ℂ) : G → ℂ) p * h q) P Q := by
  have hv : (fun u => ∑ p, ∑ q, m u (p, q) * (Pi.single b₂ (1 : ℂ) : G → ℂ) p * h q) =
      fun u => ∑ q, m u (b₂, q) * h q := by
    funext u
    simp [Pi.single_apply]
  rw [hv]
  simp only [rightActM_single_apply]
  simp only [rightActM, rightMulM, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl
    fun t _ => ?_
  ring

/-- **A right multiplication on the second factor passes the balance** as the right action on the
first factor: `p_K (1 ⊗ (R(h) ⊗ ρ)) = (R_act(h) ⊗ ρ) p_K`. -/
theorem openedBalance_mul_kron_right (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (hcm : ∀ t y₅ y b s₄, ∑ u, c' (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * c' (s, y') (y, b) * c' (s₂, y₅) (y', s₄))
    (h : G → ℂ) (ρ : Matrix Y Y ℂ) :
    openedBalance m c' * ((1 : Matrix (G × Y) (G × Y) ℂ) ⊗ₖ (rightMulM m h ⊗ₖ ρ)) =
      (rightActM m c' h ⊗ₖ ρ) * openedBalance m c' := by
  ext ⟨P, y₁⟩ ⟨⟨a, y⟩, ⟨b₂, y₃⟩⟩
  have key := congrFun (congrFun (rightActM_mul m c' hm hcm h (Pi.single b₂ 1)) P) (a, y)
  rw [Matrix.mul_apply] at key
  have lhs : (openedBalance m c' * ((1 : Matrix (G × Y) (G × Y) ℂ) ⊗ₖ (rightMulM m h ⊗ₖ ρ)))
      (P, y₁) ((a, y), (b₂, y₃)) =
      ρ y₁ y₃ * ∑ b, rightActM m c' (Pi.single b 1) P (a, y) * rightMulM m h b b₂ := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, openedBalance_apply', kroneckerMap_apply,
      Matrix.one_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have rhs : ((rightActM m c' h ⊗ₖ ρ) * openedBalance m c') (P, y₁) ((a, y), (b₂, y₃)) =
      ρ y₁ y₃ * ∑ j, rightActM m c' h P j * rightActM m c' (Pi.single b₂ 1) j (a, y) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, openedBalance_apply', kroneckerMap_apply,
      mul_ite, ite_mul, one_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y' _ => ?_
    ring
  rw [lhs, rhs, sum_rightActM_single_mul, ← key]

variable {X : Type} [Fintype X]

open SymPlGH.TwoSorted MarkedRectangularOperator

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {Xp : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData Xp CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k)

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
