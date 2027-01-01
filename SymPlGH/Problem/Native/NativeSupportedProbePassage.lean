module

public import SymPlGH.Core.RestrictedProbePassageUnitary
public import SymPlGH.Problem.NeutralCodeMapBankParallel

/-!
# Place a probe passage on a supported host

The physical input uses the probe identity beside the actual
host projector. Passing this projected input gives the compressed
probe passage on the original ordered ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D Y : Type} [Fintype I] [Fintype D] [Fintype Y]
  [DecidableEq I] [DecidableEq D] [DecidableEq Y]
  {host : Fin a → Bool} {probe : Fin b → Bool}

local notation "Colour" => Fin l ⊕ Fin r

private theorem productChart_compose {m n : ℕ} {A B X Z : Type} [Fintype A] [Fintype B]
    (U : Matrix (Fin m → Colour) A ℂ) (V : Matrix (Fin n → Colour) B ℂ)
    (C : Matrix A X ℂ) (E : Matrix B Z ℂ) :
    orderedProductChart U V * (C ⊗ₖ E) = orderedProductChart (U*C) (V*E) := by
  unfold orderedProductChart
  change (U ⊗ₖ V).submatrix (Fin.appendEquiv m n).symm (Equiv.refl (A×B)) *
    (C ⊗ₖ E).submatrix (Equiv.refl (A×B)) id = _
  rw [Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul]

private theorem productChart_range {m n : ℕ} {A B : Type} [Fintype A] [Fintype B]
    (U : Matrix (Fin m → Colour) A ℂ) (V : Matrix (Fin n → Colour) B ℂ) :
    orderedProductChart U V * (orderedProductChart U V)ᴴ =
      ((U*Uᴴ) ⊗ₖ (V*Vᴴ)).submatrix (Fin.appendEquiv m n).symm (Fin.appendEquiv m n).symm := by
  unfold orderedProductChart
  rw [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker]
  change (U ⊗ₖ V).submatrix (Fin.appendEquiv m n).symm (Equiv.refl (A×B)) *
    (Uᴴ ⊗ₖ Vᴴ).submatrix (Equiv.refl (A×B)) (Fin.appendEquiv m n).symm = _
  rw [Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul]

omit [DecidableEq Y] in
/-- The literal support restriction has the original typed
contour and the product of the three field multipliers. -/
theorem table_nativeSupportedProbePassage
    (K : Matrix (Fin a → Colour) I ℂ) (J : Matrix (Fin b → Colour) D ℂ)
    (hIso : Kᴴ*K=1) (pIso : Jᴴ*J=1)
    (V : Matrix I Y ℂ) (S : Matrix (I×D) (D×I) ℂ)
    (keeps : ∀ u v, passageBlock S u v * V = V * passageBlock (restrictProbePassage V S) u v)
    (E : MarkedRectangularOperator R probe probe 0 0)
    (Q : MarkedRectangularOperator R host host 0 0)
    (G : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
    (embed : P.field.K →+* ℂ) (e q s : P.field.K)
    (readE : E.table.map embed = embed e • (J*Jᴴ))
    (readQ : Q.table.map embed = embed q • ((K*V)*(K*V)ᴴ))
    (readG : G.table.map embed = embed s • (orderedProductChart K J * S * (orderedProductChart J K)ᴴ)) :
    (((E.neutralParallel Q).series G).table.map embed) =
      embed (s*(e*q)) • (orderedProductChart (K*V) J * restrictProbePassage V S *
        (orderedProductChart J (K*V))ᴴ) := by
  let A := orderedProductChart J K
  let B := orderedProductChart K J
  let A' := orderedProductChart J (K*V)
  let B' := orderedProductChart (K*V) J
  have readProjection : (E.neutralParallel Q).table.map embed = embed (e*q) • (A'*A'ᴴ) := by
    rw [table_map_neutralParallel,readE,readQ,show A' = orderedProductChart J (K*V) from rfl,productChart_range]
    simp only [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,map_mul,mul_comm (embed e) (embed q)]
    rfl
  have aIso : Aᴴ*A=1 := orderedProductChart_isometry J K pIso hIso
  have incoming : A' = A * ((1 : Matrix D D ℂ) ⊗ₖ V) := by
    rw [show A = orderedProductChart J K from rfl,productChart_compose,Matrix.mul_one]
  have outgoing : B * (V ⊗ₖ (1 : Matrix D D ℂ)) = B' := by
    rw [show B = orderedProductChart K J from rfl,productChart_compose,Matrix.mul_one]
  have initial : Aᴴ * A' = (1 : Matrix D D ℂ) ⊗ₖ V := by
    rw [incoming,← Matrix.mul_assoc,aIso,Matrix.one_mul]
  have slide := restrictProbePassage_slide V S keeps
  rw [table_map_series,readG,readProjection,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp only [map_mul]
  congr 1
  change (B*S*Aᴴ) * (A'*A'ᴴ) = B' * restrictProbePassage V S * A'ᴴ
  calc
    _ = B * (S * (Aᴴ*A')) * A'ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [initial,slide,← Matrix.mul_assoc B,outgoing]

end SymPlGH.TwoSorted.MarkedRectangularOperator
