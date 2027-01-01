module

public import SymPlGH.Problem.Native.NativePoweredGramFromRawType
public import SymPlGH.Problem.Native.NativePrimaryBlowupCharacter
public import SymPlGH.Problem.Local.LocalBlockResidueRays
public import SymPlGH.Problem.ChargedSectionLocalBlockFrame

/-!
# The odd primary character of the physically inserted local block

The local frame pays the two powered Gram tests and the odd
character readout at compatible degree moduli. The exact colour
enumeration is used for both tests and the resulting character
table, including the original powered entry gauges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical

/-- The odd primary power of a physically supported local block
is a gauged pullback of an odd prime-power character table. -/
theorem exists_oddPrimaryCharacter_of_finite_anchoredLocalBlock
    (F : ExactFieldPresentation) {C : Type} [Fintype C] {q p k : ℕ} [Fact p.Prime]
    (A : C → C → F.K) (colour : Fin q ≃ C) (nonempty : 0 < q)
    (degree : ℕ) (positive : 0 < degree)
    (other power : ℕ) (otherPositive : 0 < other) (odd : Odd p)
    (compatible : degree ∣ p ^ (k + 1) * other) (multiple : other ∣ power)
    (root : ∀ i j, A i j ^ (p ^ (k + 1) * other) = 1)
    (frame : ∀ word : Fin 2 → Bool, (projectiveRay F.K '' anchoredLocalBlockTensors A degree word).Finite) :
    let H (i j : Fin q) := A (colour i) (colour j)
    ∃ (B : HadamardBlowup (fun i j => F.complexEmbedding (H i j ^ power)))
      (X : Subgroup (Fin B.order → ℂˣ)) (row : Fin B.order ≃ X)
      (column : Fin B.order ≃ (X →* ℂˣ)) (left right : Fin q → ℂˣ),
      Function.Surjective B.rowClass ∧ (∃ a, Nat.card X = p ^ a) ∧
      ∀ i j, F.complexEmbedding (H i j ^ power) =
        (left i : ℂ) * (column (B.columnClass j) (row (B.rowClass i)) : ℂ) * (right j : ℂ) := by
  intro H
  let P := unmarkedPresentation F H
  let R := unmarkedResiduePalette F H degree degree positive positive
  let period := p ^ (k + 1) * other
  have prime : p.Prime := Fact.out
  have large : 2 ≤ period := by
    change 2 ≤ p ^ (k + 1) * other
    rw [pow_succ,mul_comm (p ^ k) p, mul_assoc]
    exact prime.two_le.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos prime.pos _) otherPositive))
  have finite (side : Bool) : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => side)).Finite := by
    have relabelled := finite_anchoredLocalBlockRays_relabel colour.symm A degree _ (frame (fun _ => side))
    have all := finite_localBlockRays_of_finite_anchored H degree _ relabelled
    exact finite_unmarkedResidueRays_of_finite_localBlockRays F H degree positive all
  obtain ⟨B,onto⟩ := exists_poweredHadamardBlowup_of_finiteRawType R F.complexEmbedding nonempty
    period power large compatible compatible (fun i j => root (colour i) (colour j)) finite
  have mirror (side : Bool) : (ResidueBoundaryGadget.rays R.transpose (fun _ : Fin 2 => side)).Finite :=
    ResidueBoundaryGadget.finite_rays_transpose R _ _ (fun _ => (Bool.not_not side).symm) (finite (!side))
  obtain ⟨D,ontoMirror⟩ := exists_poweredHadamardBlowup_of_finiteRawType R.transpose F.complexEmbedding nonempty
    period power large compatible compatible (fun i j => root (colour j) (colour i)) mirror
  obtain ⟨X,row,column,left,right,order,table⟩ := exists_characterReading_of_native_primaryBlowups (k := k)
    P R nonempty power other multiple compatible compatible (fun i j => root (colour i) (colour j))
    odd F.complexEmbedding B D onto ontoMirror (finite false)
  exact ⟨B,X,row,column,left,right,onto,order,table⟩

end SymPlGH.TwoSorted
