module

public import SymPlGH.Core.FiveRailExchangeLaws
public import SymPlGH.Core.ProbeCompressionFaithful

/-!
# Compress a passage on both of its carrier charts

When the original passage respects each occupied chart, the two
successive restrictions give the same matrix. Each singly restricted
passage carries the other chart into its corresponding output interval.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Classical Matrix Kronecker

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
private theorem kronecker_swap (J : Matrix X A ℂ) (K : Matrix Y B ℂ) :
    (J ⊗ₖ K).submatrix (Equiv.prodComm Y X) (Equiv.prodComm B A) = K ⊗ₖ J := by
  ext ⟨x,y⟩ ⟨a,b⟩
  exact mul_comm (J y b) (K x a)

omit [Fintype A] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- Reverse the names of the probes when carrying an occupied chart. -/
theorem secondProbeExchange_carrierSlide (K : Matrix Y B ℂ)
    (T : Matrix (X × Y) (Y × X) ℂ) (U : Matrix (X × B) (B × X) ℂ)
    (slide : T * (K ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ K) * U) :
    secondProbeExchange T * ((1 : Matrix X X ℂ) ⊗ₖ K) =
      (K ⊗ₖ (1 : Matrix X X ℂ)) * secondProbeExchange U := by
  have reindexed := congrArg
    (fun M : Matrix (X × Y) (B × X) ℂ => M.submatrix (Equiv.prodComm Y X) (Equiv.prodComm X B)) slide
  rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm X Y) _,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm B X) _, kronecker_swap, kronecker_swap] at reindexed
  exact reindexed

/-- Restriction on one side still preserves the other occupied chart. -/
theorem two_probe_chart_compression (J : Matrix X A ℂ) (K : Matrix Y B ℂ)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (T : Matrix (Y × X) (X × Y) ℂ) (L : Matrix (Y × A) (A × Y) ℂ)
    (R : Matrix (B × X) (X × B) ℂ)
    (left : T * (J ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ J) * L)
    (right : T * ((1 : Matrix X X ℂ) ⊗ₖ K) = (K ⊗ₖ (1 : Matrix X X ℂ)) * R) :
    let E := (K ⊗ₖ J)ᴴ * (T * (J ⊗ₖ K))
    E = restrictProbePassage K L ∧
    E = secondProbeExchange (restrictProbePassage J (secondProbeExchange R)) ∧
    L * ((1 : Matrix A A ℂ) ⊗ₖ K) = (K ⊗ₖ (1 : Matrix A A ℂ)) * E ∧
    R * (J ⊗ₖ (1 : Matrix B B ℂ)) = ((1 : Matrix B B ℂ) ⊗ₖ J) * E := by
  intro E
  let ix := (1 : Matrix X X ℂ)
  let iy := (1 : Matrix Y Y ℂ)
  let ia := (1 : Matrix A A ℂ)
  let ib := (1 : Matrix B B ℂ)
  let U := T * (J ⊗ₖ K)
  let W := L * (ia ⊗ₖ K)
  let Z := R * (J ⊗ₖ ib)
  have inL : (J ⊗ₖ iy) * (ia ⊗ₖ K) = J ⊗ₖ K := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have inR : (ix ⊗ₖ K) * (J ⊗ₖ ib) = J ⊗ₖ K := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have outL : (iy ⊗ₖ J) * (K ⊗ₖ ia) = K ⊗ₖ J := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have outR : (K ⊗ₖ ix) * (ib ⊗ₖ J) = K ⊗ₖ J := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have lIso : (iy ⊗ₖ J)ᴴ * (iy ⊗ₖ J) = 1 := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, iy,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, jIso, Matrix.one_kronecker_one]
  have rIso : (K ⊗ₖ ix)ᴴ * (K ⊗ₖ ix) = 1 := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ix,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, kIso, Matrix.one_kronecker_one]
  have moveL : U = (iy ⊗ₖ J) * W := by
    dsimp only [U,W]
    rw [← inL, ← Matrix.mul_assoc, left, Matrix.mul_assoc]
  have moveR : U = (K ⊗ₖ ix) * Z := by
    dsimp only [U,Z]
    rw [← inR, ← Matrix.mul_assoc, right, Matrix.mul_assoc]
  have eqL : E = (K ⊗ₖ ia)ᴴ * W := by
    change (K ⊗ₖ J)ᴴ * U = _
    rw [moveL, ← outL, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (iy ⊗ₖ J)ᴴ, lIso, Matrix.one_mul]
  have eqR : E = (ib ⊗ₖ J)ᴴ * Z := by
    change (K ⊗ₖ J)ᴴ * U = _
    rw [moveR, ← outR, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (K ⊗ₖ ix)ᴴ, rIso, Matrix.one_mul]
  have cross : (iy ⊗ₖ J)ᴴ * (K ⊗ₖ ix) = (K ⊗ₖ ia) * (ib ⊗ₖ J)ᴴ := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ix, iy, ia, ib,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  refine ⟨eqL.trans ?_,eqR.trans ?_,?_,?_⟩
  · rw [restrictProbePassage_eq_compression, Matrix.mul_assoc]
  · unfold secondProbeExchange
    rw [restrictProbePassage_eq_compression]
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm X B) _,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm B X) _, kronecker_swap, kronecker_swap,
      Matrix.mul_assoc]
    have same : (R.submatrix (Equiv.prodComm X B) (Equiv.prodComm B X)).submatrix
        (Equiv.prodComm B X) (Equiv.prodComm X B) = R := by
      ext ⟨b,x⟩ ⟨y,c⟩
      rfl
    rw [same, show ibᴴ = 1 by simp [ib]]
  · change W = (K ⊗ₖ ia) * E
    calc
      _ = (iy ⊗ₖ J)ᴴ * U := by rw [moveL, ← Matrix.mul_assoc, lIso, Matrix.one_mul]
      _ = _ := by rw [moveR, ← Matrix.mul_assoc, cross, Matrix.mul_assoc, ← eqR]
  · change Z = (ib ⊗ₖ J) * E
    have turned := congrArg Matrix.conjTranspose cross
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at turned
    calc
      _ = (K ⊗ₖ ix)ᴴ * U := by rw [moveR, ← Matrix.mul_assoc, rIso, Matrix.one_mul]
      _ = _ := by rw [moveL, ← Matrix.mul_assoc, turned, Matrix.mul_assoc, ← eqL]

end SymPlGH.CopyPartition
