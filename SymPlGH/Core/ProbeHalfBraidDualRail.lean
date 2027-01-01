module

public import SymPlGH.Core.ProbeHalfBraidCableNaturality
public import SymPlGH.Core.MixedProbeCableUnitary

/-!
# The half-braid on the genuine dual rail

Invert the one-rail comparison, then bend the common carrier.
Hermitian blocks of the original COPY passages give the literal
transpose on the second rail of the matrix host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

/-- Take the inverse passage with the host rail bent. The host
indices stay in place and the two probe indices exchange roles. -/
def bendInverseRail {X U : Type*} (p : Matrix (X × U) (U × X) ℂ) :
    Matrix (X × U) (U × X) ℂ :=
  fun i j => star (p (i.1,j.1) (i.2,j.2))

variable {U V X : Type*} [Fintype U] [Fintype V] [Fintype X]

/-- A natural map of probes is natural after bending the common
host rail of the inverse passages. -/
theorem bendInverseRail_natural
    [DecidableEq X] [DecidableEq U] [DecidableEq V]
    {p : Matrix (X × U) (U × X) ℂ} {q : Matrix (X × V) (V × X) ℂ}
    {cross : Matrix V U ℂ} (h : MatrixPassNatural p q cross)
    (pCoiso : p * pᴴ = 1) (qIso : qᴴ * q = 1) :
    MatrixPassNatural (bendInverseRail p) (bendInverseRail q) cross := by
  have backwards := (matrixPassNatural_iff_block _ _ _).mp (h.adjoint pCoiso qIso)
  apply (matrixPassNatural_iff_block _ _ _).mpr
  intro v u
  ext x y
  have atEntry := congrArg (fun m : Matrix X X ℂ => star (m x y)) (backwards u v)
  simpa only [bendInverseRail, passageBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    star_sum, star_mul, Matrix.conjTranspose_apply, star_star, mul_comm] using atEntry.symm

omit [Fintype U] [Fintype V] in
/-- Both adjacent passages are bent on their one common host rail. -/
theorem bendInverseRail_successiveCablePassage
    (p : Matrix (X × U) (U × X) ℂ) (q : Matrix (X × V) (V × X) ℂ) :
    bendInverseRail (successiveCablePassage p q) =
      successiveCablePassage (bendInverseRail p) (bendInverseRail q) := by
  ext ⟨x,u,v⟩ ⟨⟨i,j⟩,y⟩
  simp only [bendInverseRail, successiveCablePassage, passageBlock, Matrix.mul_apply, star_sum,
    star_mul, mul_comm]

omit [Fintype U] [Fintype X] in
/-- Hermitian host blocks identify the bent inverse with the
literal turned passage. -/
theorem bendInverseRail_eq_opposite {p : Matrix (X × U) (U × X) ℂ}
    (hermitian : ∀ i j, (passageBlock p i j).IsHermitian) :
    bendInverseRail p = oppositeProbePassage p := by
  ext ⟨x,u⟩ ⟨i,y⟩
  exact congrFun (congrFun (hermitian i u).eq y) x

/-- The same exchange of the two codes intertwines their turned
dual rail passages. The inverse comparison uses unitarity of the
original rail, and the literal transpose uses its Hermitian blocks. -/
theorem ProbeHalfBraid.opposite_dual_rail
    {cross : Matrix (V × U) (U × V) ℂ}
    {p : Matrix (X × U) (U × X) ℂ} {q : Matrix (X × V) (V × X) ℂ}
    (h : ProbeHalfBraid cross p q)
    [DecidableEq X] [DecidableEq U] [DecidableEq V]
    (pIso : pᴴ * p = 1) (pCoiso : p * pᴴ = 1) (qIso : qᴴ * q = 1) (qCoiso : q * qᴴ = 1)
    (pHerm : ∀ i j, (passageBlock p i j).IsHermitian)
    (qHerm : ∀ i j, (passageBlock q i j).IsHermitian) :
    ProbeHalfBraid cross (oppositeProbePassage p) (oppositeProbePassage q) := by
  have natural := (probeHalfBraid_iff_cableNatural cross p q).mp h
  have source := successiveCablePassage_unitary p q pIso pCoiso qIso qCoiso
  have target := successiveCablePassage_unitary q p qIso qCoiso pIso pCoiso
  have moved := bendInverseRail_natural natural source.2 target.1
  rw [bendInverseRail_successiveCablePassage p q, bendInverseRail_successiveCablePassage q p,
    bendInverseRail_eq_opposite pHerm, bendInverseRail_eq_opposite qHerm] at moved
  exact (probeHalfBraid_iff_cableNatural _ _ _).mpr moved

end SymPlGH.CopyPartition
