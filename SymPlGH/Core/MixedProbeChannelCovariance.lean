module

public import SymPlGH.Core.MixedProbeCableSpan
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The two covariances of a mixed probe channel

The Kraus blocks are the coordinates of a unitary sandwich on
the probe and host. The two covariances of that sandwich are the
original scalar identities. Tracing the probe gives the two
required covariances on the host, with the additional probe size.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical Kronecker

variable {I D Z : Type*} [Fintype I] [Fintype D] [Fintype Z] [DecidableEq D] [DecidableEq I]
  (A B : Matrix (I×D) (D×I) ℂ)

private def probeUnitarySandwich (X : Matrix I I ℂ) : Matrix (D×I) (D×I) ℂ :=
  Aᴴ * (X ⊗ₖ (1 : Matrix D D ℂ)) * B

omit [Fintype Z] [DecidableEq I] in
private theorem probeUnitarySandwich_apply
    (C : Matrix (I×D) (D×I) ℂ)
    (companion : ∀ k i, (passageBlock C k i)ᴴ = passageBlock A k i)
    (X : Matrix I I ℂ) (i j : D) (p q : I) :
    probeUnitarySandwich C B X (i,p) (j,q) = mixedProbeBlock A B i j X p q := by
  have first (k : D) (s : I) : ((X ⊗ₖ (1 : Matrix D D ℂ)) * B) (s,k) (j,q) =
      ∑ t, X s t * B (t,k) (j,q) := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,
      ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have read (k : D) (s : I) : star (C (s,k) (i,p)) = A (p,k) (i,s) :=
    congrFun (congrFun (companion k i) p) s
  unfold probeUnitarySandwich
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply,first,read,mixedProbeBlock_apply,Matrix.sum_apply,Matrix.mul_apply,
    Finset.sum_mul,Finset.mul_sum,passageBlock]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  simp only [mul_assoc]

omit [DecidableEq I] in
private theorem probeUnitarySandwich_adjoint (X : Matrix I I ℂ) :
    (probeUnitarySandwich A B X)ᴴ = probeUnitarySandwich B A Xᴴ := by
  simp only [probeUnitarySandwich,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.mul_assoc]

private theorem probeUnitarySandwich_covariance (X : Z → Matrix I I ℂ) (c : ℂ)
    (aIso : Aᴴ*A = 1) (bCoiso : B*Bᴴ = 1)
    (raw : ∑ z, X z * (X z)ᴴ = c • (1 : Matrix I I ℂ)) :
    ∑ z, probeUnitarySandwich A B (X z) * (probeUnitarySandwich A B (X z))ᴴ =
      c • (1 : Matrix (D×I) (D×I) ℂ) := by
  let idD := (1 : Matrix D D ℂ)
  have factor (z : Z) : probeUnitarySandwich A B (X z) * (probeUnitarySandwich A B (X z))ᴴ =
      Aᴴ * ((X z * (X z)ᴴ) ⊗ₖ idD) * A := by
    rw [probeUnitarySandwich_adjoint]
    change (Aᴴ * (X z ⊗ₖ idD) * B) * (Bᴴ * ((X z)ᴴ ⊗ₖ idD) * A) = _
    calc
      _ = Aᴴ * (X z ⊗ₖ idD) * (B*Bᴴ) * ((X z)ᴴ ⊗ₖ idD) * A := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [bCoiso,Matrix.mul_one,Matrix.mul_assoc Aᴴ,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  simp only [factor]
  rw [← Matrix.sum_mul,← Matrix.mul_sum]
  have summed : (∑ z, (X z * (X z)ᴴ) ⊗ₖ idD) = (∑ z, X z * (X z)ᴴ) ⊗ₖ idD := by
    ext ⟨p,i⟩ ⟨q,j⟩
    simp only [Matrix.sum_apply,Matrix.kronecker_apply,← Finset.sum_mul]
  rw [summed,raw,Matrix.smul_kronecker,Matrix.one_kronecker_one,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,aIso]

private theorem block_covariances (X : Z → Matrix (D×I) (D×I) ℂ)
    (K : Z → D → D → Matrix I I ℂ) (entry : ∀ z i j p q, X z (i,p) (j,q) = K z i j p q)
    (c : ℂ) (forward : ∑ z, X z * (X z)ᴴ = c • (1 : Matrix (D×I) (D×I) ℂ)) :
    ∑ z, ∑ i : D, ∑ j : D, K z i j * (K z i j)ᴴ = ((Fintype.card D : ℂ)*c) • (1 : Matrix I I ℂ) := by
  ext p q
  have chart (i j : D) : (1 : Matrix (D×I) (D×I) ℂ) (i,p) (j,q) =
      if i = j ∧ p = q then 1 else 0 := by simp [Matrix.one_apply]
  have atLabel (i : D) := congrFun (congrFun forward (i,p)) (i,q)
  have reduced (i : D) : (∑ z, ∑ j : D, ∑ t : I, K z i j p t * star (K z i j q t)) =
      c * (if p = q then 1 else 0) := by
    simpa only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,entry,
      Matrix.smul_apply,smul_eq_mul,chart,true_and] using atLabel i
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  rw [Finset.sum_comm]
  simp only [reduced,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

/-- A unitary passage with the adjoint of each first-rail block
gives the two mixed-channel covariances at the probe-sized mass. -/
theorem mixedProbeFactor_covariances_of_companion
    (C : Matrix (I×D) (D×I) ℂ)
    (cIso : Cᴴ*C = 1) (cCoiso : C*Cᴴ = 1) (bIso : Bᴴ*B = 1) (bCoiso : B*Bᴴ = 1)
    (companion : ∀ k i, (passageBlock C k i)ᴴ = passageBlock A k i)
    (U : Matrix (I×I) Z ℂ) (c : ℂ)
    (row : ∑ z, adjacentKraus U z * (adjacentKraus U z)ᴴ = c • (1 : Matrix I I ℂ))
    (col : ∑ z, (adjacentKraus U z)ᴴ * adjacentKraus U z = c • (1 : Matrix I I ℂ)) :
    (∑ z : Z×D×D, adjacentKraus (mixedProbeFactor A B U) z * (adjacentKraus (mixedProbeFactor A B U) z)ᴴ =
      ((Fintype.card D : ℂ)*c) • (1 : Matrix I I ℂ)) ∧
    (∑ z : Z×D×D, (adjacentKraus (mixedProbeFactor A B U) z)ᴴ * adjacentKraus (mixedProbeFactor A B U) z =
      ((Fintype.card D : ℂ)*c) • (1 : Matrix I I ℂ)) := by
  let X z := probeUnitarySandwich C B (adjacentKraus U z)
  let K z i j := mixedProbeBlock A B i j (adjacentKraus U z)
  have reads (z : Z) (i j : D) (p q : I) : X z (i,p) (j,q) = K z i j p q :=
    probeUnitarySandwich_apply A B C companion (adjacentKraus U z) i j p q
  have fwd := probeUnitarySandwich_covariance C B (adjacentKraus U) c cIso bCoiso row
  have bwd := probeUnitarySandwich_covariance B C (fun z => (adjacentKraus U z)ᴴ) c bIso cCoiso
    (by simpa only [Matrix.conjTranspose_conjTranspose] using col)
  have back : (∑ z, (X z)ᴴ * ((X z)ᴴ)ᴴ) = c • (1 : Matrix (D×I) (D×I) ℂ) := by
    simpa only [X,probeUnitarySandwich_adjoint] using bwd
  have swapped := block_covariances (fun z => (X z)ᴴ) (fun z i j => (K z j i)ᴴ)
    (fun z i j p q => congrArg star (reads z j i q p)) c back
  simp only [Fintype.sum_prod_type,adjacentKraus_mixedProbeFactor]
  refine ⟨block_covariances X K reads c fwd,?_⟩
  simp only [Matrix.conjTranspose_conjTranspose] at swapped
  change (∑ z, ∑ i, ∑ j, (K z i j)ᴴ * K z i j) = _
  rw [← swapped]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end SymPlGH.CopyPartition
