module

public import SymPlGH.Core.SplitExpectationCodeAtoms

/-!
# The atom channel of a multiplicity-one expectation

There is exactly one Kraus label in each multiplicity-one
block. It reads the physical block projection in the same
order as the original channel.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SplitExpectationModel

open scoped Matrix Classical Kronecker

variable {I : Type*} [Fintype I] [DecidableEq I]
  {T : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I T)

local notation "n" => Fin D.blockCount
local notation "d" => D.size
local notation "m" => D.multiplicity

private def zeroLabel (a : n) : Fin (m a) := ⟨0, D.multiplicity_pos a⟩

private theorem label_eq (one : ∀ a, m a = 1) (a : n) (i j : Fin (m a)) : i = j := by
  have hi := lt_of_lt_of_le i.isLt (one a).le
  have hj := lt_of_lt_of_le j.isLt (one a).le
  exact Fin.ext (by omega)

private def labelEquiv (one : ∀ a, m a = 1) : SplitBlockKrausLabels m ≃ n where
  toFun p := p.1
  invFun a := ⟨a, D.zeroLabel a, D.zeroLabel a⟩
  left_inv := by
    rintro ⟨a,i,j⟩
    change (⟨a, D.zeroLabel a, D.zeroLabel a⟩ : SplitBlockKrausLabels m) = ⟨a,i,j⟩
    exact congrArg (Sigma.mk a)
      (Prod.ext (D.label_eq one a (D.zeroLabel a) i) (D.label_eq one a (D.zeroLabel a) j))
  right_inv _ := rfl

private theorem splitKraus_eq_codeAtom (one : ∀ a, m a = 1) (z : SplitBlockKrausLabels m) :
    adjacentKraus (transportedKrausFactor D.unitary (splitBlockKrausFactor d m)) z = D.codeAtom z.1 := by
  rcases z with ⟨a,i,j⟩
  have unique : Matrix.single i j (1 : ℂ) = 1 := by
    ext u v
    rw [D.label_eq one a j i, D.label_eq one a u i, D.label_eq one a v i,
      Matrix.single_apply_same, Matrix.one_apply_eq]
  have block : splitBlockKrausMatrix d m ⟨a,i,j⟩ =
      Matrix.blockDiagonal' (Pi.single a (1 : Matrix (Fin (d a) × Fin (m a)) _ ℂ)) := by
    simp only [splitBlockKrausMatrix, splitBlockKrausUnit, one a, Nat.cast_one, Real.sqrt_one,
      Complex.ofReal_one, inv_one, one_smul, unique, Matrix.one_kronecker_one]
  change D.unitary * splitBlockKrausMatrix d m ⟨a,i,j⟩ * D.unitaryᴴ = D.codeAtom a
  rw [block]
  rfl

/-- A multiplicity-one expectation has the physical atoms
as its exact Kraus family, once each. -/
theorem normalizedGramChannel_codeAtoms (one : ∀ a, m a = 1) :
    T = normalizedGramChannel (Matrix.of fun (p : I × I) a => D.codeAtom a p.2 p.1) 1 := by
  refine D.read.trans ?_
  let U := transportedKrausFactor D.unitary (splitBlockKrausFactor d m)
  ext ⟨a,b⟩ ⟨c,e⟩
  change ((1 : ℕ) : ℂ)⁻¹ *
      (∑ z, adjacentKraus U z a c * star (adjacentKraus U z b e)) =
    ((1 : ℕ) : ℂ)⁻¹ * (∑ z : n, D.codeAtom z a c * star (D.codeAtom z b e))
  congr 1
  apply Fintype.sum_equiv (D.labelEquiv one)
  intro z
  have atom : adjacentKraus U z = D.codeAtom z.1 := D.splitKraus_eq_codeAtom one z
  change adjacentKraus U z a c * star (adjacentKraus U z b e) =
    D.codeAtom z.1 a c * star (D.codeAtom z.1 b e)
  rw [atom]

end SymPlGH.SplitExpectationModel
