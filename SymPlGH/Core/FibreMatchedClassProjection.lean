module

public import SymPlGH.Core.MatchedAnchoredProjection
public import SymPlGH.Core.MixedProbeProjectedPoint

/-!
# A common matched line in each original neutral class

A single nonzero test passes every colour of its class. The
sum of those colour tests passes the occupied class column and
identifies the transported projection on the original base.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [DecidableEq X] [Nonempty X]

local notation "vec[" u "," v "]" => (fun p => u (Prod.fst p) * v (Prod.snd p))

/-- Common tests for the fibres of the uncharged base identify its
transported projection, with any original charged carry dimension. -/
theorem classProjection_commutes_of_fibreMatchedMarginal
    (A : Matrix (X × I) (I × X) ℂ) (laws : CheckerboardBlockProjections A)
    (V : Matrix I J ℂ) (iso : Vᴴ * V = 1)
    (label : I → J) (supported : ∀ y j, label y ≠ j → V y j = 0)
    (matched : ∀ j, ∃ w : X → ℂ, w ≠ 0 ∧ ∀ x, label x = j →
      A *ᵥ vec[((Pi.single x 1) : I → ℂ),w] = vec[w,((Pi.single x 1) : I → ℂ)])
    (live : (fun _ : I => (1 : ℂ)) ≠ 0)
    (anchor : (V * Vᴴ) *ᵥ (fun _ => 1) = (fun _ => 1))
    (finite : (Set.range fun n : ℕ =>
      projectiveRay ℂ ((anchoredProjectionMarginal Aᴴ (V * Vᴴ))^(n+1))).Finite) :
    A * ((V * Vᴴ) ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ (V * Vᴴ)) * A := by
  let η : I → ℂ := fun _ => 1
  have flip (w : X → ℂ) : Aᴴ *ᵥ vec[w,η] = vec[η,w] := by
    have forward := probePassage_flip_uniformUnit A laws.rowSum w
    change A *ᵥ vec[η,w] = vec[w,η] at forward
    rw [← forward,Matrix.mulVec_mulVec,laws.unitary.1,Matrix.one_mulVec]
  have point (j : J) : ∃ w : X → ℂ, w ≠ 0 ∧ Aᴴ *ᵥ vec[w,V.col j] = vec[V.col j,w] := by
    obtain ⟨w,wLive,matchHere⟩ := matched j
    have input : vec[V.col j,w] =
        ∑ x : I, V x j • vec[((Pi.single x 1) : I → ℂ),w] := by
      funext ⟨x,y⟩
      simp [Matrix.col_apply,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite,ite_mul]
    have output : vec[w,V.col j] =
        ∑ x : I, V x j • vec[w,((Pi.single x 1) : I → ℂ)] := by
      funext ⟨y,x⟩
      simp [Matrix.col_apply,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite,mul_comm]
    have forward : A *ᵥ vec[V.col j,w] = vec[w,V.col j] := by
      rw [input,output,Matrix.mulVec_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Matrix.mulVec_smul]
      by_cases inClass : label x = j
      · rw [matchHere x inClass]
      · simp [supported x j inClass]
    refine ⟨w,wLive,?_⟩
    rw [← forward,Matrix.mulVec_mulVec,laws.unitary.1,Matrix.one_mulVec]
  have adjIso : (Aᴴ)ᴴ * Aᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,laws.unitary.2]
  have h := anchoredProjection_commute_of_matchedColumns Aᴴ adjIso V iso η live anchor flip point finite
  have pAdj : (V * Vᴴ)ᴴ = V * Vᴴ := by rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one,pAdj] using
    (congrArg Matrix.conjTranspose h).symm

end SymPlGH.CopyPartition
