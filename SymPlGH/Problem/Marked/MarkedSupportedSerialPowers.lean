module

public import SymPlGH.Problem.Marked.MarkedSerialPowerRays
public import SymPlGH.Problem.SupportedCodePair

/-!
# Finite serial powers on a supported chart

The literal contour reads a scalar multiple of an operator
between isometric inclusions. Positive powers preserve that
support. Compressing the original finite rays gives the finite
rays of the logical powers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH
open scoped Matrix Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin n → Bool} {current : Fin n → R.PortCurrent}
  {I : Type} [Fintype I] [DecidableEq I]

/-- Literal finite rays on the marked five-strand contour, or
any other fixed contour, give finite powers on its supported chart. -/
theorem finite_serialPowerRays_of_supportedRead
    (G : MarkedRectangularOperator R word word current current)
    (embed : P.field.K →+* ℂ) (J : Matrix (Fin n → Fin l ⊕ Fin r) I ℂ) (iso : Jᴴ*J=1)
    (A : Matrix I I ℂ) (s : ℂ) (live : s ≠ 0)
    (read : G.table.map embed = s • (J*A*Jᴴ))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    (Set.range fun k : ℕ => projectiveRay ℂ (A^(k+1))).Finite := by
  let H := J*A*Jᴴ
  have full := G.finite_serialPowerRays_of_typedRead (Function.Embedding.refl _)
    (fun x _ => ⟨x,rfl⟩) embed H s live read finite
  have power (k : ℕ) : H^(k+1) = J*A^(k+1)*Jᴴ := by
    induction k with
    | zero => simp only [Nat.zero_add,pow_one,H]
    | succ k ih =>
      rw [pow_succ H (k+1),ih,pow_succ A (k+1)]
      change (J*A^(k+1)*Jᴴ)*(J*A*Jᴴ) = J*(A^(k+1)*A)*Jᴴ
      calc
        _ = J*A^(k+1)*(Jᴴ*J)*A*Jᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [iso,Matrix.mul_one,Matrix.mul_assoc J]
  let powers := Set.range (fun k : ℕ => H^(k+1))
  have fullRays : (projectiveRay ℂ '' powers).Finite := by
    simpa only [powers,← Set.range_comp,Function.comp_def] using full
  apply (finite_projectiveRay_image ℂ (supportCongruence Jᴴ) powers fullRays).subset
  rintro _ ⟨k,rfl⟩
  refine ⟨supportCongruence Jᴴ (H^(k+1)),⟨_,Set.mem_range_self k,rfl⟩,?_⟩
  congr 1
  change Jᴴ * H^(k+1) * (Jᴴ)ᴴ = A^(k+1)
  rw [power,Matrix.conjTranspose_conjTranspose]
  calc
    _ = (Jᴴ*J) * A^(k+1) * (Jᴴ*J) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [iso,Matrix.one_mul,Matrix.mul_one]

end SymPlGH.TwoSorted.MarkedRectangularOperator
