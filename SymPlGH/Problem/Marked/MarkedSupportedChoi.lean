module

public import SymPlGH.Core.SupportedAdjacentChoi
public import SymPlGH.Problem.CurrentCodeMapBank
public import SymPlGH.Problem.Marked.MarkedChannelRotation
public import SymPlGH.Problem.Native.NativeExpectationTranspose

/-!
# Choi and transpose operations on supported neutral channels

The occupied carrier may be a normalized class chart. Rotating
the original marked cut acts on those same coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {A : Type} [Fintype A] {side : Bool}

local notation "Colour" => (Fin l ⊕ Fin r)
local notation "One" => (Fin 1 → Colour)
local notation "word" => neutralChannelWord side
local notation "split" => Equiv.symm (Fin.appendEquiv (α := Colour) 1 1)
local notation "embed" => P.field.complexEmbedding

private theorem supportedPairChart_table (J : Matrix One A ℂ) (X : Matrix (A × A) (A × A) ℂ) :
    orderedProductChart J J * X * (orderedProductChart J J)ᴴ =
      ((J ⊗ₖ J) * X * (J ⊗ₖ J)ᴴ).submatrix split split := by
  let K := J ⊗ₖ J
  let idA := Equiv.refl (A × A)
  change (K.submatrix split idA) * X * (K.submatrix split idA)ᴴ = _
  rw [Matrix.conjTranspose_submatrix]
  change (K.submatrix split idA) * (X.submatrix idA idA) * (Kᴴ.submatrix idA split) = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

private theorem append_point (a b : One) : Fin.append a b = ![a 0,b 0] := by
  funext j
  fin_cases j <;> rfl

/-- The literal quarter turn of the occupied chart has the
same field scale as the original four-port table. -/
theorem MarkedRectangularOperator.table_map_rotate_supported
    (G : MarkedRectangularOperator R word word 0 0) (J : Matrix One A ℂ)
    (real : ∀ x u, star (J x u) = J x u) (X : Matrix (A × A) (A × A) ℂ) (s : P.field.K)
    (read : G.table.map embed = embed s • (orderedProductChart J J * X * (orderedProductChart J J)ᴴ)) :
    G.rotateNeutralChannel.table.map embed =
      embed s • (orderedProductChart J J * adjacentChoiOperator X * (orderedProductChart J J)ᴴ) := by
  rw [supportedPairChart_table] at read ⊢
  rw [← adjacentChoiOperator_realPairChart J real]
  ext out input
  obtain ⟨⟨a,b⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective out
  obtain ⟨⟨c,d⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective input
  change embed (G.rotateNeutralChannel.table (Fin.append a b) (Fin.append c d)) =
    embed s * adjacentChoiOperator ((J ⊗ₖ J) * X * (J ⊗ₖ J)ᴴ)
      ((Fin.appendEquiv 1 1).symm (Fin.append a b)) ((Fin.appendEquiv 1 1).symm (Fin.append c d))
  have turn :
      G.rotateNeutralChannel.table (Fin.append a b) (Fin.append c d) =
        G.table (Fin.append c a) (Fin.append d b) := by
    rw [append_point a b, append_point c d, G.table_rotateNeutralChannel, ← append_point c a, ← append_point d b]
  rw [turn]
  have entry := congrArg (fun M : Matrix (Fin 2 → Colour) (Fin 2 → Colour) ℂ =>
    M (Fin.append c a) (Fin.append d b)) read
  change embed (G.table (Fin.append c a) (Fin.append d b)) =
    embed s * ((J ⊗ₖ J) * X * (J ⊗ₖ J)ᴴ : Matrix (One × One) (One × One) ℂ)
      ((Fin.appendEquiv 1 1).symm (Fin.append c a)) ((Fin.appendEquiv 1 1).symm (Fin.append d b)) at entry
  change _ = embed s * adjacentChoiOperator _ ((Fin.appendEquiv 1 1).symm
    ((Fin.appendEquiv 1 1) (a,b))) ((Fin.appendEquiv 1 1).symm ((Fin.appendEquiv 1 1) (c,d)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change _ = embed s * ((J ⊗ₖ J) * X * (J ⊗ₖ J)ᴴ : Matrix (One × One) (One × One) ℂ) (c,a) (d,b)
  change _ = _ * ((J ⊗ₖ J) * X * (J ⊗ₖ J)ᴴ : Matrix (One × One) (One × One) ℂ)
    ((Fin.appendEquiv 1 1).symm ((Fin.appendEquiv 1 1) (c,a)))
    ((Fin.appendEquiv 1 1).symm ((Fin.appendEquiv 1 1) (d,b))) at entry
  simpa only [Equiv.symm_apply_apply] using entry

/-- The quarter turn of a bank member is a bank member on the
same neutral chart. -/
theorem ResiduePalette.currentCodeMapBank_adjacentChoi (J : Matrix One A ℂ)
    (real : ∀ x u, star (J x u) = J x u) {X : Matrix (A × A) (A × A) ℂ}
    (placed : X ∈ R.currentCodeMapBank word word 0 0 (orderedProductChart J J) (orderedProductChart J J)) :
    adjacentChoiOperator X ∈ R.currentCodeMapBank word word 0 0
      (orderedProductChart J J) (orderedProductChart J J) := by
  obtain ⟨G,s,live,read⟩ := placed
  exact ⟨G.rotateNeutralChannel,s,live,G.table_map_rotate_supported J real X s read⟩

/-- Turning the input and output cut preserves the real occupied
chart and transposes the operator on it. -/
theorem ResiduePalette.currentCodeMapBank_transposeNeutral (J : Matrix One A ℂ)
    (real : ∀ x u, star (J x u) = J x u) {X : Matrix (A × A) (A × A) ℂ}
    (placed : X ∈ R.currentCodeMapBank word word 0 0 (orderedProductChart J J) (orderedProductChart J J)) :
    Xᵀ ∈ R.currentCodeMapBank word word 0 0 (orderedProductChart J J) (orderedProductChart J J) := by
  obtain ⟨G,s,live,read⟩ := placed
  let K := orderedProductChart J J
  have turn : (Kᴴ)ᵀ = K := by
    ext a ⟨x,y⟩
    let p := (Fin.appendEquiv (α := Colour) 1 1).symm a
    change star (J p.1 x * J p.2 y) = J p.1 x * J p.2 y
    rw [star_mul, real, real, mul_comm]
  have back : Kᵀ = Kᴴ := by
    simpa only [Matrix.transpose_transpose] using (congrArg Matrix.transpose turn).symm
  refine ⟨G.transposeNeutral,s,live,?_⟩
  rw [G.table_transposeNeutral]
  change (G.table.map embed)ᵀ = embed s • (K * Xᵀ * Kᴴ)
  change G.table.map embed = embed s • (K * X * Kᴴ) at read
  rw [read, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, turn, back, Matrix.mul_assoc]

end SymPlGH.TwoSorted
