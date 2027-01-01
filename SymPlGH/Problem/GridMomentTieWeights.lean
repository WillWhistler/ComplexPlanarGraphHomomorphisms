module

public import SymPlGH.Problem.GridMomentSandwich
public import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# One probe for each tie group

Each active character gives a positive row cap against a
tied Ising kernel. An Ising factor with parameter one third
on one tie group and identity on the others reads that group's
Hamming weight by a strictly decreasing power of one half.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube character tensor eigenvalue tensor_character character_mul_self)
open scoped Classical BigOperators Matrix

variable {X A : Type} [Fintype X] [Fintype A] {width e : ℕ}

/-- The capped Schur product with a lifted Ising test reads its
Walsh eigenvalue at the active component's character. -/
theorem gridCharacterCap_eq_eigenvalue
    (coord : X ≃ A × (Fin width × Cube e))
    (S : Matrix X X ℂ) (mass : A → ℝ) (h : A → Cube e)
    (read : ∀ x y, S x y = if (coord x).1 = (coord y).1 then (mass (coord x).1 : ℂ) *
      (character (h (coord x).1) (coord x).2.2 : ℂ) * (character (h (coord x).1) (coord y).2.2 : ℂ) else 0)
    (ρ : Fin e → ℝ) (x : X) :
    (∑ y, S x y * (tensor ρ (coord x).2.2 (coord y).2.2 : ℂ)) =
      (width : ℂ) * (mass (coord x).1 : ℂ) * (eigenvalue ρ (h (coord x).1) : ℂ) := by
  let c := (coord x).1
  let s := (coord x).2.2
  let f (y : X) := S x y * (tensor ρ s (coord y).2.2 : ℂ)
  change (∑ y, f y) = _
  rw [← coord.symm.sum_comp f,Fintype.sum_prod_type]
  have inner (a : A) (i : Fin width) :
      (∑ t : Cube e, f (coord.symm (a,i,t))) =
        if a = c then (mass c : ℂ) * (eigenvalue ρ (h c) : ℂ) else 0 := by
    have entry (t : Cube e) : f (coord.symm (a,i,t)) =
        if a = c then (mass c : ℂ) * (character (h c) s : ℂ) *
          (character (h c) t : ℂ) * (tensor ρ s t : ℂ) else 0 := by
      unfold f
      rw [read,Equiv.apply_symm_apply]
      by_cases eq : a = c
      · rw [ite_eq_left eq,ite_eq_left eq.symm]
      · rw [ite_eq_right eq,ite_eq_right (Ne.symm eq),zero_mul]
    simp only [entry]
    split_ifs
    · have spectrum := congrArg Complex.ofReal (tensor_character ρ (h c) s)
      simp only [Complex.ofReal_sum,Complex.ofReal_mul] at spectrum
      calc
        _ = (mass c : ℂ) * (character (h c) s : ℂ) *
            ∑ t : Cube e, (tensor ρ s t : ℂ) * (character (h c) t : ℂ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun t _ => by ring)
        _ = _ := by
          rw [spectrum]
          have square : (character (h c) s : ℂ) * (character (h c) s : ℂ) = 1 := by
            rw [← Complex.ofReal_mul,character_mul_self,Complex.ofReal_one]
          calc
            _ = ((character (h c) s : ℂ) * (character (h c) s : ℂ)) *
                ((mass c : ℂ) * (eigenvalue ρ (h c) : ℂ)) := by ring
            _ = _ := by rw [square,one_mul]
    · exact Finset.sum_const_zero
  simp only [Fintype.sum_prod_type,inner,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,c,mul_assoc]

variable {G : Type}

/-- Number of true coordinates in one tie group. -/
def tieWeight (group : Fin e → G) (g : G) (h : Cube e) : ℕ :=
  (Finset.univ.filter (fun j => group j = g ∧ h j = true)).card

end SymPlGH.TwoSorted
