module

public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# Restrict a simultaneous half-braid to one payload chart

The coefficient equation of the two routes through a pair of
probes is a matrix equality on the payload. An isometric
payload chart that intertwines both sets of blocks inherits the
same equation, with the same crossing of the two probe types.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical

variable {P Q X Y : Type*} [Fintype P] [Fintype Q]

/-- The coefficient form of the two three-strand half-braid
routes. Each equation is on the retained matrix host. -/
def ProbeHalfBraid [Fintype X]
    (C : Matrix (Q×P) (P×Q) ℂ) (R : Matrix (X×P) (P×X) ℂ) (S : Matrix (X×Q) (Q×X) ℂ) : Prop :=
  ∀ (p u : P) (q v : Q),
    (∑ i : P×Q, C (v,u) i • (passageBlock R i.1 p * passageBlock S i.2 q)) =
      ∑ j : Q×P, C j (p,q) • (passageBlock S v j.1 * passageBlock R u j.2)

variable [Fintype X] [Fintype Y] [DecidableEq Y]

/-- The same common isometric chart restricts both sides of the
half-braid, including mixed probe types. -/
theorem ProbeHalfBraid.restrict
    {C : Matrix (Q×P) (P×Q) ℂ} {R : Matrix (X×P) (P×X) ℂ} {S : Matrix (X×Q) (Q×X) ℂ}
    (braid : ProbeHalfBraid C R S) (J : Matrix X Y ℂ) (iso : Jᴴ * J = 1)
    {R' : Matrix (Y×P) (P×Y) ℂ} {S' : Matrix (Y×Q) (Q×Y) ℂ}
    (r : ∀ a b, passageBlock R a b * J = J * passageBlock R' a b)
    (s : ∀ a b, passageBlock S a b * J = J * passageBlock S' a b) :
    ProbeHalfBraid C R' S' := by
  intro p u q v
  have h := congrArg (· * J) (braid p u q v)
  simp only [Matrix.sum_mul,Matrix.smul_mul] at h
  have left (i : P×Q) :
      (passageBlock R i.1 p * passageBlock S i.2 q) * J =
        J * (passageBlock R' i.1 p * passageBlock S' i.2 q) := by
    rw [Matrix.mul_assoc,s,← Matrix.mul_assoc,r,Matrix.mul_assoc]
  have right (i : Q×P) :
      (passageBlock S v i.1 * passageBlock R u i.2) * J =
        J * (passageBlock S' v i.1 * passageBlock R' u i.2) := by
    rw [Matrix.mul_assoc,r,← Matrix.mul_assoc,s,Matrix.mul_assoc]
  have scale (c : ℂ) (M : Matrix Y Y ℂ) : c • (J*M) = J * (c • M) := by rw [Matrix.mul_smul]
  simp only [left,right,scale,← Matrix.mul_sum] at h
  have cut := congrArg (Jᴴ * ·) h
  rwa [← Matrix.mul_assoc Jᴴ J,← Matrix.mul_assoc Jᴴ J,iso,Matrix.one_mul,Matrix.one_mul] at cut

end SymPlGH.CopyPartition
