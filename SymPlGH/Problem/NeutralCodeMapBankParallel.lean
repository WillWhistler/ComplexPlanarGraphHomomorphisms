module

public import SymPlGH.Problem.NeutralCodeMapBank
public import SymPlGH.Problem.Marked.MarkedProbeChoiRead

/-!
# Parallel placement of supported neutral maps

The product keeps the two original ordered cuts and their exact
neutral currents. Its physical chart is the ordered product of
the two original charts, and its scalar is their product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Classical Kronecker

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {x : Fin c → Bool} {y : Fin d → Bool}

theorem NeutralCodeMapBankParallel.append_zero (n m : ℕ) :
    Fin.append (0 : Fin n → R.PortCurrent) (0 : Fin m → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j
open NeutralCodeMapBankParallel

/-- Place two neutral maps beside each other with the same
physical port order and zero current at each port. -/
def neutralParallel (G : MarkedRectangularOperator R u v 0 0)
    (H : MarkedRectangularOperator R x y 0 0) :
    MarkedRectangularOperator R (Fin.append u x) (Fin.append v y) 0 0 where
  gadget := (G.parallel H).gadget
  entry i := by simpa only [append_zero] using (G.parallel H).entry i
  exit i := by simpa only [append_zero] using (G.parallel H).exit i

/-- A coefficient of the ordered parallel map reads both
of the original factors independently. -/
theorem table_map_neutralParallel (G : MarkedRectangularOperator R u v 0 0)
    (H : MarkedRectangularOperator R x y 0 0) (embed : P.field.K →+* ℂ) :
    (G.neutralParallel H).table.map embed =
      ((G.table.map embed) ⊗ₖ (H.table.map embed)).submatrix
        (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm := by
  ext j i
  obtain ⟨⟨j₀,j₁⟩,rfl⟩ := (Fin.appendEquiv b d).surjective j
  obtain ⟨⟨i₀,i₁⟩,rfl⟩ := (Fin.appendEquiv a c).surjective i
  change embed ((G.parallel H).table (Fin.append j₀ j₁) (Fin.append i₀ i₁)) =
    ((G.table.map embed) ⊗ₖ (H.table.map embed))
      ((Fin.appendEquiv b d).symm (Fin.appendEquiv b d (j₀,j₁)))
      ((Fin.appendEquiv a c).symm (Fin.appendEquiv a c (i₀,i₁)))
  rw [table_parallel,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Matrix.kronecker_apply,map_mul]
  rfl

/-- The supported Kronecker product reads the two factors on
their original ordered assignment intervals. -/
theorem orderedProductChart_kronecker {I J K L : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ) (B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ)
    (C : Matrix (Fin c → Fin l ⊕ Fin r) K ℂ) (D : Matrix (Fin d → Fin l ⊕ Fin r) L ℂ)
    (U : Matrix J I ℂ) (V : Matrix L K ℂ) :
    orderedProductChart B D * (U ⊗ₖ V) * (orderedProductChart A C)ᴴ =
      ((B*U*Aᴴ) ⊗ₖ (D*V*Cᴴ)).submatrix (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm := by
  unfold orderedProductChart
  rw [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker]
  change (B ⊗ₖ D).submatrix (Fin.appendEquiv b d).symm (Equiv.refl (J×L)) *
    (U ⊗ₖ V).submatrix (Equiv.refl (J×L)) (Equiv.refl (I×K)) *
    (Aᴴ ⊗ₖ Cᴴ).submatrix (Equiv.refl (I×K)) (Fin.appendEquiv a c).symm = _
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {u : Fin a → Bool} {v : Fin b → Bool} {x : Fin c → Bool} {y : Fin d → Bool}
  {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
  {C : Matrix (Fin c → Fin l ⊕ Fin r) K ℂ} {F : Matrix (Fin d → Fin l ⊕ Fin r) L ℂ}

/-- Actual supported maps give an actual ordered tensor
product on the product charts. -/
theorem neutralCodeMapBank_parallel {U : Matrix J I ℂ} {V : Matrix L K ℂ}
    (left : U ∈ D.neutralCodeMapBank u v A B) (right : V ∈ D.neutralCodeMapBank x y C F) :
    (U ⊗ₖ V) ∈ D.neutralCodeMapBank (Fin.append u x) (Fin.append v y)
        (orderedProductChart A C) (orderedProductChart B F) := by
  obtain ⟨G,s,sLive,readG⟩ := left
  obtain ⟨H,t,tLive,readH⟩ := right
  refine ⟨G.neutralParallel H,s*t,mul_ne_zero sLive tLive,?_⟩
  rw [table_map_neutralParallel,readG,readH,orderedProductChart_kronecker]
  simp only [Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.submatrix_smul,smul_smul,mul_comm s t]
  rfl

end SymPlGH.TwoSorted.FramedProductData
