module

public import SymPlGH.Core.GradedRightCarryClassRead
public import SymPlGH.Core.MatchedAnchoredProjection
public import SymPlGH.Core.MixedProbeProjectedPoint

/-!
# The fine reader range of a placed carry

Every occupied class has a named nonzero line that passes all
of its original colours. Its literal matched columns identify
the one-sided transported projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]

local notation "vec[" u "," v "]" => (fun z => u (Prod.fst z) * v (Prod.snd z))

omit [Nonempty J] in
private theorem expand_single_right {Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (v : Y → ℂ) (j : Z) :
    vec[v,(Pi.single j 1 : Z → ℂ)] = ∑ y : Y, v y • (Pi.single (y,j) 1 : Y × Z → ℂ) := by
  funext ⟨y,z⟩
  rcases eq_or_ne z j with h | h
  · subst z
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  · simp [h, Finset.sum_apply, Pi.smul_apply]

omit [Nonempty J] in
private theorem expand_single_left {Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (v : Y → ℂ) (j : Z) :
    vec[(Pi.single j 1 : Z → ℂ),v] = ∑ y : Y, v y • (Pi.single (j,y) 1 : Z × Y → ℂ) := by
  funext ⟨z,y⟩
  rcases eq_or_ne z j with h | h
  · subst z
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  · simp [h, Finset.sum_apply, Pi.smul_apply]

/-- A common fine class vector and its one-dimensional carry line
pass the actual class projection through the whole original reader. -/
theorem rightCarryClassProjection_commutes_of_finiteMarginal
    (A : Matrix (J × I) (I × J) ℂ) (laws : CheckerboardBlockProjections A)
    (V : Matrix I J ℂ) (iso : Vᴴ * V = 1)
    (label : I → J) (supported : ∀ y j, label y ≠ j → V y j = 0)
    (matched : ∀ y, A *ᵥ Pi.single (y,label y) 1 = Pi.single (label y,y) 1)
    (live : (fun _ : I => (1 : ℂ)) ≠ 0)
    (anchor : (V * Vᴴ) *ᵥ (fun _ => 1) = (fun _ => 1))
    (finite : (Set.range fun n : ℕ =>
      projectiveRay ℂ ((anchoredProjectionMarginal Aᴴ (V * Vᴴ))^(n+1))).Finite) :
    A * ((V * Vᴴ) ⊗ₖ (1 : Matrix J J ℂ)) =
      ((1 : Matrix J J ℂ) ⊗ₖ (V * Vᴴ)) * A := by
  let η : I → ℂ := fun _ => 1
  have flip (w : J → ℂ) : Aᴴ *ᵥ vec[w,η] = vec[η,w] := by
    have forward := probePassage_flip_uniformUnit A laws.rowSum w
    change A *ᵥ vec[η,w] = vec[w,η] at forward
    rw [← forward, Matrix.mulVec_mulVec, laws.unitary.1, Matrix.one_mulVec]
  have point (j : J) : ∃ w : J → ℂ, w ≠ 0 ∧ Aᴴ *ᵥ vec[w,V.col j] = vec[V.col j,w] := by
    let w : J → ℂ := Pi.single j 1
    have forward : A *ᵥ vec[V.col j,w] = vec[w,V.col j] := by
      rw [show w = Pi.single j 1 from rfl, expand_single_right, expand_single_left]
      change A.mulVecLin (∑ y : I, V y j • (Pi.single (y,j) 1 : I × J → ℂ)) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [map_smul, Matrix.mulVecLin_apply]
      rcases eq_or_ne (label y) j with h | h
      · simpa only [h,Matrix.col_apply] using congrArg (fun v : J × I → ℂ => V y j • v) (matched y)
      · simp [supported y j h]
    refine ⟨w,by intro zero; simpa [w] using congrFun zero j,?_⟩
    rw [← forward, Matrix.mulVec_mulVec, laws.unitary.1, Matrix.one_mulVec]
  have invIso : (Aᴴ)ᴴ * Aᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, laws.unitary.2]
  have h := anchoredProjection_commute_of_matchedColumns Aᴴ invIso V iso η live anchor flip point finite
  have pAdj : (V * Vᴴ)ᴴ = V * Vᴴ := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one,pAdj] using
    (congrArg Matrix.conjTranspose h).symm

end SymPlGH.CopyPartition
