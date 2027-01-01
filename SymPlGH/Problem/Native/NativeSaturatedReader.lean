module

public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Problem.Native.NativeCodeKrausAtoms

/-!
# Right multiplication on a placed saturated current

The current and code projections occupy adjacent matrix words.
Their projected multiplication is a literal six-port placement
with the current projection at its output. On each occupied
atom line the right code action is the corresponding rank-one
coordinate projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Read ordinary matrix multiplication on two adjacent hosts. -/
def matrixHostProductMatrix : Matrix (I×I) ((I×I)×(I×I)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1.1 ∧ q.1.2 = q.2.1 ∧ p.2 = q.2.2 then 1 else 0

omit [Fintype I] [DecidableEq I] in
/-- Tensor a pair of physical matrix-entry vectors. -/
def matrixHostPairEntries (A B : Matrix I I ℂ) : (I×I)×(I×I) → ℂ :=
  fun p => A p.1.1 p.1.2 * B p.2.1 p.2.2

/-- The host product matrix sends the paired entries of `A` and `B` to the entries of `A * B`. -/
theorem matrixHostProductMatrix_mulVec (A B : Matrix I I ℂ) :
    (matrixHostProductMatrix : Matrix (I×I) ((I×I)×(I×I)) ℂ) *ᵥ matrixHostPairEntries A B = entries (A*B) := by
  funext ⟨i,j⟩
  simp only [matrixHostProductMatrix,matrixHostPairEntries,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,
    one_mul,zero_mul,Fintype.sum_prod_type,entries,Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro y _
    simp only [true_and]
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ off
      simp [Ne.symm off]
    · simp
  · intro x _ off
    simp [Ne.symm off]
  · simp

omit [DecidableEq I] in
/-- A Kronecker product applied to the paired entries of two matrices gives the product of the two
    factors applied to the separate entries. -/
theorem kronecker_mulVec_matrixHostPairEntries
    (P Q : Matrix (I×I) (I×I) ℂ) (A B : Matrix I I ℂ) :
    (P ⊗ₖ Q) *ᵥ matrixHostPairEntries A B =
      fun p => (P *ᵥ entries A) p.1 * (Q *ᵥ entries B) p.2 := by
  funext ⟨p,q⟩
  simp only [Matrix.mulVec,dotProduct,matrixHostPairEntries,entries]
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Matrix.kronecker_apply]
  ring

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  (colour : I ↪ (Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ)

local notation "hostWord[" s "]" => MarkedRectangularOperator.neutralChannelWord s
local notation "hostPair[" s "]" => Fin.append (hostWord[s]) (hostWord[s])

open SymPlGH.TwoSorted.MarkedRectangularOperator

variable (unit : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side)
    (fun _ => 0) (fun _ => 0))
  (M Q : MarkedRectangularOperator R hostWord[side] hostWord[side] (fun _ => 0) (fun _ => 0))

/-- Keep the native inputs and target of the saturated current on
the two original left or right sites. -/
def placedSaturatedRightReader :
    MarkedRectangularOperator R hostPair[side] hostWord[side] (fun _ => 0) (fun _ => 0) :=
  (parallelNeutralMatrixHosts M Q).series (unit.nativeMatrixHostProduct.series M)

variable (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
  (s t u : P.field.K) (pM pQ : Matrix (I×I) (I×I) ℂ)
  (identity : ∀ i j : I, unit.table (fun _ => colour i) (fun _ => colour j) = if i = j then s else 0)
  (currentRead : (M.table.submatrix (physicalChannelNumbering colour) (physicalChannelNumbering colour)).map embed =
    embed t • pM)
  (codeRead : (Q.table.submatrix (physicalChannelNumbering colour) (physicalChannelNumbering colour)).map embed =
    embed u • pQ)

include complete identity currentRead codeRead in
/-- Exact multiplication with the two actual input projections
and a separately supplied actual output projection. -/
theorem projectedNativeMatrixProduct_table
    (out : MarkedRectangularOperator R hostWord[side] hostWord[side] (fun _ => 0) (fun _ => 0))
    (v : P.field.K) (pOut : Matrix (I×I) (I×I) ℂ)
    (outRead : (out.table.submatrix (physicalChannelNumbering colour) (physicalChannelNumbering colour)).map embed =
      embed v • pOut) :
    (((parallelNeutralMatrixHosts M Q).series (unit.nativeMatrixHostProduct.series out)).table.submatrix
      (physicalChannelNumbering colour) (physicalMatrixProductPins colour)).map embed =
        embed (v * s^3 * (t*u)) •
          (pOut * (matrixHostProductMatrix : Matrix (I×I) ((I×I)×(I×I)) ℂ) * (pM ⊗ₖ pQ)) := by
  let N := physicalChannelNumbering colour
  let U := physicalMatrixProductPins colour
  have base : (unit.nativeMatrixHostProduct.table.submatrix N U).map embed =
      embed (s^3) • (matrixHostProductMatrix : Matrix (I×I) ((I×I)×(I×I)) ℂ) := by
    ext ⟨i,j⟩ ⟨⟨x,y⟩,⟨z,w⟩⟩
    change embed (unit.nativeMatrixHostProduct.table (N (i,j)) (U ((x,y),(z,w)))) = _
    rw [unit.nativeMatrixHostProduct_table colour s identity]
    by_cases combined : i = x ∧ y = z ∧ j = w <;>
      simp [combined,matrixHostProductMatrix,Matrix.smul_apply]
  have pair : ((parallelNeutralMatrixHosts M Q).table.submatrix U U).map embed =
      embed (t*u) • (pM ⊗ₖ pQ) := by
    ext p q
    change embed ((parallelNeutralMatrixHosts M Q).table (U p) (U q)) = _
    rw [table_parallelNeutralMatrixHosts M Q colour,map_mul]
    have mr := congrArg (fun E : Matrix (I×I) (I×I) ℂ => E p.1 q.1) currentRead
    have qr := congrArg (fun E : Matrix (I×I) (I×I) ℂ => E p.2 q.2) codeRead
    change embed (M.table (N p.1) (N q.1)) = embed t * pM p.1 q.1 at mr
    change embed (Q.table (N p.2) (N q.2)) = embed u * pQ p.2 q.2 at qr
    rw [mr,qr,Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,map_mul]
    ring
  rw [table_series_submatrix _ _ _ _ _
      (physicalMatrixProductPins_complete colour complete),
    table_series_submatrix _ _ _ _ _ (physicalChannelNumbering_complete colour complete),
    Matrix.map_mul,Matrix.map_mul,outRead,base,pair]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,map_mul,mul_assoc,mul_comm,mul_left_comm]

include complete identity currentRead codeRead in
/-- Exact projected multiplication in the original field and on
the complete four-site and two-site cuts. -/
theorem placedSaturatedRightReader_table :
    ((placedSaturatedRightReader unit M Q).table.submatrix (physicalChannelNumbering colour)
      (physicalMatrixProductPins colour)).map embed =
        embed (t * (s^3) * (t*u)) •
          (pM * (matrixHostProductMatrix : Matrix (I×I) ((I×I)×(I×I)) ℂ) * (pM ⊗ₖ pQ)) :=
  projectedNativeMatrixProduct_table colour embed unit M Q complete s t u pM pQ identity currentRead codeRead
    M t pM currentRead

variable {E : Matrix (I×I) (I×I) ℂ}
  (D : SplitExpectationModel I E) (W : Matrix I I ℂ)

namespace NativeUniformCodeModel

end NativeUniformCodeModel

end SymPlGH.TwoSorted
