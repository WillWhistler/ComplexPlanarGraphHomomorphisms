module

public import SymPlGH.Problem.Marked.MarkedParallelLeaf
public import SymPlGH.Problem.Odd.OddStarHadamard
public import SymPlGH.Problem.GridCoreInvertibility

/-!
# The live odd-degree entrance on a two-primary quotient

The two shores use their own legal grade orders. The positive
odd power preserves Hadamard orthogonality at the entry period.
The original marked word therefore gives a nonzero physical leaf.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

/-- Existence of a live original placement at odd degree on either
shore, with the exact local grade condition. -/
def HasLocalLiveOddPlacement : Prop :=
  (∃ degree : ℕ, Odd degree ∧ ∃ word : List (Fin P.leftFields.length),
      (word.map R.left_grade).sum ≡ degree [MOD R.leftOrder] ∧ gradedProductTable P.leftFields word ≠ 0) ∨
  (∃ degree : ℕ, Odd degree ∧ ∃ word : List (Fin P.rightFields.length),
      (word.map R.right_grade).sum ≡ degree [MOD R.rightOrder] ∧ gradedProductTable P.rightFields word ≠ 0)

/-- Without a live odd placement, both grade orders are even and
every odd product word vanishes on its whole shore. -/
theorem even_orders_and_oddWords_zero_of_noLiveOdd (positive : 0 < q)
    (absent : ¬ HasLocalLiveOddPlacement R) :
    Even R.leftOrder ∧ Even R.rightOrder ∧
      (∀ word : List (Fin P.leftFields.length), Odd (word.map R.left_grade).sum →
        gradedProductTable P.leftFields word = 0) ∧
      (∀ word : List (Fin P.rightFields.length), Odd (word.map R.right_grade).sum →
        gradedProductTable P.rightFields word = 0) := by
  let colour : Fin q := ⟨0,positive⟩
  have leftUnit : gradedProductTable P.leftFields [] ≠ 0 := by
    intro dead
    have atColour := congrFun dead colour
    simp [gradedProductTable] at atColour
  have rightUnit : gradedProductTable P.rightFields [] ≠ 0 := by
    intro dead
    have atColour := congrFun dead colour
    simp [gradedProductTable] at atColour
  refine ⟨Nat.not_odd_iff_even.mp (fun h => absent (.inl ⟨R.leftOrder,h,[],
    by simp [Nat.ModEq],leftUnit⟩)),
    Nat.not_odd_iff_even.mp (fun h => absent (.inr ⟨R.rightOrder,h,[],
      by simp [Nat.ModEq],rightUnit⟩)), ?_, ?_⟩
  · intro word odd
    by_contra nonzero
    exact absent (.inl ⟨_,odd,word,Nat.ModEq.refl _,nonzero⟩)
  · intro word odd
    by_contra nonzero
    exact absent (.inr ⟨_,odd,word,Nat.ModEq.refl _,nonzero⟩)

private theorem dyadicOddLeafVector_nonzero (B : Fin q → Fin q → P.field.K)
    (positive : 0 < q) (t degree : ℕ) (odd : Odd degree)
    (roots : ∀ i j, B i j ^ (2 ^ t : ℕ) = 1)
    (hadamard : Matrix.IsHadamard (fun i j => P.field.complexEmbedding (B i j)))
    (field : Fin q → P.field.K) (live : field ≠ 0) :
    (fun j => ∑ i, field i * B i j ^ degree) ≠ 0 := by
  let _ : Nonempty (Fin q) := ⟨⟨0,positive⟩⟩
  let _ : CharZero P.field.K := P.field.charZero
  let H : Matrix (Fin q) (Fin q) ℂ := fun i j => P.field.complexEmbedding (B i j)
  have coprime : degree.Coprime (2 ^ t) := (Nat.coprime_two_right.mpr odd).pow_right _
  have complexRoots (i j : Fin q) : H i j ^ (2 ^ t : ℕ) = 1 := by
    change P.field.complexEmbedding (B i j) ^ (2 ^ t : ℕ) = 1
    rw [← map_pow,roots i j,map_one]
  have power := hadamard_entrywisePower_of_coprime H hadamard positive (2 ^ t) degree
    (by positivity) coprime complexRoots
  let M : Matrix (Fin q) (Fin q) P.field.K := fun i j => B i j ^ degree
  have read : (fun i j => P.field.complexEmbedding (M i j)) =
      (Matrix.of fun i j => H i j ^ degree) := by
    funext i j
    exact map_pow _ _ _
  obtain ⟨u,hu⟩ := exactHadamardMatrix_isUnit M P.field.complexEmbedding (read.symm ▸ power)
  intro zero
  have killed : field ᵥ* (u : Matrix (Fin q) (Fin q) P.field.K) = 0 := by
    rw [hu]
    exact zero
  have applied := congrArg (fun row => row ᵥ* (↑(u⁻¹) : Matrix (Fin q) (Fin q) P.field.K)) killed
  rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one, Matrix.zero_vecMul] at applied
  exact live applied

/-- At a two-primary Hadamard quotient an odd live placement has
a literal nonzero opposite outlet of the original odd degree. -/
theorem HasLocalLiveOddPlacement.exists_nonzero_leaf
    (positive : 0 < q) (t : ℕ) (roots : ∀ i j, P.block i j ^ (2 ^ t : ℕ) = 1)
    (hadamard : Matrix.IsHadamard (fun i j => P.field.complexEmbedding (P.block i j)))
    (live : HasLocalLiveOddPlacement R) :
    ∃ side : Bool, ∃ degree : ℕ, Odd degree ∧
      ∃ G : ResidueBoundaryGadget R (fun _ : Fin 1 => side),
        G.UnmarkedTerminals ∧ boundaryVertexDegree G.input.graph.val (G.ports 0) = degree ∧ G.tensor ≠ 0 := by
  rcases live with ⟨degree,odd,word,legal,live⟩ | ⟨degree,odd,word,legal,live⟩
  · let G := MarkedParallelLeaf.ofLeftWord R degree word legal
    refine ⟨true,degree,odd,G,MarkedParallelLeaf.ofLeftWord_unmarked R degree word legal,
      MarkedParallelLeaf.ofLeftWord_degree R degree word legal,?_⟩
    intro dead
    apply dyadicOddLeafVector_nonzero P.block positive t degree odd roots hadamard _ live
    funext y
    exact (MarkedParallelLeaf.ofLeftWord_tensor R degree word legal y).symm.trans (congrFun dead _)
  · let G := MarkedParallelLeaf.ofRightWord R degree word legal
    refine ⟨false,degree,odd,G,MarkedParallelLeaf.ofRightWord_unmarked R degree word legal,
      MarkedParallelLeaf.ofRightWord_degree R degree word legal,?_⟩
    intro dead
    apply dyadicOddLeafVector_nonzero (Function.swap P.block) positive t degree odd (fun i j => roots j i)
      hadamard.transpose _ live
    funext x
    exact (MarkedParallelLeaf.ofRightWord_tensor R degree word legal x).symm.trans (congrFun dead _)

end SymPlGH.TwoSorted
