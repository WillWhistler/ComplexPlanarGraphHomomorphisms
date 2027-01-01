module

public import SymPlGH.Core.FiveRailUnrailing
public import SymPlGH.Core.Finite.FiniteAnchoredChannelReturns

/-!
# Five-rail braid from finite rays of the actual return

The two controlled projections fix the same nested cup.
The positive return through them has a nonzero fixed vector,
so finite rays of its positive powers force the projections
to commute on the original word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical ComplexOrder

variable {P Q X : Type*} [Fintype P] [Fintype Q] [Fintype X]
  [DecidableEq P] [DecidableEq Q] [DecidableEq X]

/-- The positive return of the two controlled passages on the
first ordered five-rail contour. -/
def fiveRailReturn (C : Matrix (Q×P) (P×Q) ℂ)
    (R : Matrix (X×P) (P×X) ℂ) (S : Matrix (X×Q) (Q×X) ℂ) :
    Matrix (FiveRail P Q X) (FiveRail P Q X) ℂ :=
  let A := fiveRailControl (P := P) S
  let B := fiveRailControl (P := Q) R
  let T := fiveRailSwitch (X := X) C
  A * (Tᴴ * B * T) * A

/-- Whole finite type is needed at the return contour. The
only point required here is transparent on the ambient host. -/
theorem probeHalfBraid_of_finite_fiveRailReturn [Nonempty P] [Nonempty Q]
    (C : Matrix (Q×P) (P×Q) ℂ)
    (R : Matrix (X×P) (P×X) ℂ) (S : Matrix (X×Q) (Q×X) ℂ)
    (cIso : Cᴴ*C=1) (cCoiso : C*Cᴴ=1)
    (rCoiso : R*Rᴴ=1) (sCoiso : S*Sᴴ=1)
    (copyCP : MatrixPassNatural (successiveCablePassage C C) C (coordinateCopy (C := P))ᴴ)
    (copyCQ : MatrixPassNatural (successiveCablePassage (secondProbeExchange C) (secondProbeExchange C))
      (secondProbeExchange C) (coordinateCopy (C := Q))ᴴ)
    (copyR : MatrixPassNatural (successiveCablePassage R R) R (coordinateCopy (C := P))ᴴ)
    (copyS : MatrixPassNatural (successiveCablePassage S S) S (coordinateCopy (C := Q))ᴴ)
    (units : ProbeExchangeUnits C)
    (ξ : X → ℂ) (live : ξ ≠ 0)
    (pointR : ∀ a, passageBlock R a a *ᵥ ξ = ξ)
    (pointS : ∀ a, passageBlock S a a *ᵥ ξ = ξ)
    (finite : (Set.range (fun n : ℕ => projectiveRay ℂ ((fiveRailReturn C R S)^(n+1)))).Finite) :
    ProbeHalfBraid C R S := by
  let A := fiveRailControl (P := P) S
  let B := fiveRailControl (P := Q) R
  let T := fiveRailSwitch (X := X) C
  let D := Tᴴ*B*T
  let w := fiveRailCup (P := P) (Q := Q) ξ
  let w' := fiveRailCup (P := Q) (Q := P) ξ
  have reflection := probeExchange_reflection C cIso cCoiso copyCP copyCQ
  have rBlock := passageBlock_projection_of_copyNatural R rCoiso copyR
  have sBlock := passageBlock_projection_of_copyNatural S sCoiso copyS
  have aHerm : A.IsHermitian := fiveRailControl_hermitian S (fun i j => (sBlock i j).1)
  have bHerm : B.IsHermitian := fiveRailControl_hermitian R (fun i j => (rBlock i j).1)
  have aProj : IsIdempotentElem A := fiveRailControl_idempotent S (fun i j => (sBlock i j).2)
  have bProj : IsIdempotentElem B := fiveRailControl_idempotent R (fun i j => (rBlock i j).2)
  obtain ⟨ti,tc⟩ := fiveRailSwitch_unitary (X := X) C cIso cCoiso
  change Tᴴ*T=1 at ti
  change T*Tᴴ=1 at tc
  have dHerm : D.IsHermitian := by
    change (Tᴴ*B*T)ᴴ = Tᴴ*B*T
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,show Bᴴ=B from bHerm,Matrix.mul_assoc]
  have dProj : IsIdempotentElem D := by
    change (Tᴴ*B*T)*(Tᴴ*B*T) = Tᴴ*B*T
    calc
      _ = Tᴴ * (B*(T*Tᴴ)*B) * T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [tc,Matrix.mul_one,bProj.eq]
  have returnPSD : (A*D*A).PosSemidef := by
    have factored : A*D*A = (B*T*A)ᴴ*(B*T*A) := by
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,show Aᴴ=A from aHerm,show Bᴴ=B from bHerm]
      calc
        _ = A * (Tᴴ*(B*B)*T) * A := by rw [bProj.eq]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [factored]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have wa : A *ᵥ w = w := fiveRailControl_fixes_cup S ξ pointS
  have wb : B *ᵥ w' = w' := fiveRailControl_fixes_cup R ξ pointR
  have wt : T *ᵥ w = w' := fiveRailSwitch_fixes_cup C cCoiso reflection ξ
  have wt' : Tᴴ *ᵥ w' = w := by rw [← wt,Matrix.mulVec_mulVec,ti,Matrix.one_mulVec]
  have wd : D *ᵥ w = w := by
    change (Tᴴ*B*T) *ᵥ w = w
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,wt,wb,wt']
  have wf : (A*D*A) *ᵥ w = w := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,wa,wd,wa]
  have projection := psd_idempotent_of_finite_fixed_powerRays (A*D*A) returnPSD w
    (fiveRailCup_ne_zero ξ live) wf finite
  exact probeHalfBraid_of_fiveRail_commutation C R S cCoiso units reflection
    (commute_of_idempotentSandwich D A dHerm aHerm dProj aProj projection).symm

end SymPlGH.CopyPartition
