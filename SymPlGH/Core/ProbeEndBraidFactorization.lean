module

public import SymPlGH.Core.Matrix.MatrixHostCentralizer
public import SymPlGH.Core.ProbeHalfBraidRestriction
public import SymPlGH.Core.Checkerboard.CheckerboardMixedPassageBlocks
public import SymPlGH.Core.SuccessivePassageUnitarity

/-!
# The inverse End-space braid forces whole-host factorization

The original exchange conjugated by the two ordered host cables
intertwines the full host matrix factor. The braid of the inverse
exchange supplies its intertwining equation on each source block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix ChannelProjection
open scoped Matrix Kronecker

variable {X A B : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

local notation "Id[" T "]" => (1 : Matrix T T ℂ)

omit [DecidableEq X] in
private theorem cable_conjugation_apply
    (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ)
    (hf : ∀ i j, (passageBlock f i j).IsHermitian) (hg : ∀ i j, (passageBlock g i j).IsHermitian)
    (Z : Matrix X X ℂ) (out inp : A × B) (x y : X) :
    ((successiveCablePassage f g)ᴴ * (Z ⊗ₖ Id[A × B]) * successiveCablePassage f g)
      (out,x) (inp,y) =
      mixedProbeBlock g g out.2 inp.2 (mixedProbeBlock f f out.1 inp.1 Z) x y := by
  let F := successiveCablePassage f g
  have first (k : A × B) (u : X) :
      (Fᴴ * (Z ⊗ₖ Id[A × B])) (out,x) (u,k) = ((passageBlock F k out)ᴴ * Z) x u := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rfl
  change (Fᴴ * (Z ⊗ₖ Id[A × B]) * F) (out,x) (inp,y) = _
  calc
    _ = (∑ k : A × B, (passageBlock F k out)ᴴ * Z * passageBlock F k inp) x y := by
      rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm,Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun u _ => congrArg (· * F (u,k) (inp,y)) (first k u)
    _ = _ := by
      suffices read : (∑ k : A × B, (passageBlock F k out)ᴴ * Z * passageBlock F k inp) =
          mixedProbeBlock g g out.2 inp.2 (mixedProbeBlock f f out.1 inp.1 Z) from
        congrFun (congrFun read x) y
      have block (a b : A × B) : passageBlock F a b =
          passageBlock f a.1 b.1 * passageBlock g a.2 b.2 := rfl
      simp only [block, Matrix.conjTranspose_mul,
        (hf _ _).eq, (hg _ _).eq, mixedProbeBlock_apply, Fintype.sum_prod_type]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      exact Finset.sum_comm

omit [DecidableEq X] [DecidableEq A] [DecidableEq B] in
private theorem adjoint_mixedProbeBlock (f : Matrix (X × A) (A × X) ℂ)
    (herm : ∀ i j, (passageBlock f i j).IsHermitian) (Z : Matrix X X ℂ) (i j : A) :
    (mixedProbeBlock f f i j Z)ᴴ = mixedProbeBlock f f j i Zᴴ := by
  simp only [mixedProbeBlock_apply,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,
    (herm _ _).eq,Matrix.mul_assoc]

omit [DecidableEq X] [DecidableEq A] [DecidableEq B] in
private theorem mixedProbeBraid_action (f : Matrix (X × A) (A × X) ℂ)
    (g : Matrix (X × B) (B × X) ℂ) (C : Matrix (B × A) (A × B) ℂ)
    (braid : ProbeHalfBraid C (mixedProbePassage f f) (mixedProbePassage g g))
    (Z : Matrix X X ℂ) (p u : A) (q v : B) :
    (∑ i : A × B, C (v,u) i • mixedProbeBlock f f p i.1 (mixedProbeBlock g g q i.2 Z)) =
      ∑ j : B × A, C j (p,q) • mixedProbeBlock g g j.1 v (mixedProbeBlock f f j.2 u Z) := by
  ext x y
  have e := congrArg (fun M : Matrix (X × X) (X × X) ℂ => (M *ᵥ entries Z) (x,y)) (braid p u q v)
  simpa only [Matrix.sum_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,mixedProbePassage_block_mulVec,
    entries,Finset.sum_apply,Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply] using e

omit [DecidableEq A] [DecidableEq B] in
private theorem kronecker_rightIdentity_left {S T U : Type*} [Fintype T]
    (C : Matrix S T ℂ) (L : Matrix (T × X) (U × X) ℂ) (s : S) (u : U) (x y : X) :
    ((C ⊗ₖ Id[X]) * L) (s,x) (u,y) = ∑ z, C s z * L (z,x) (u,y) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

omit [DecidableEq A] [DecidableEq B] in
private theorem kronecker_rightIdentity_right {S T U : Type*} [Fintype T]
    (L : Matrix (S × X) (T × X) ℂ) (C : Matrix T U ℂ) (s : S) (u : U) (x y : X) :
    (L * (C ⊗ₖ Id[X])) (s,x) (u,y) = ∑ z, C z u * L (s,x) (z,y) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

private theorem inverseEndBraid_hostConjugate
    (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ) (C : Matrix (B × A) (A × B) ℂ)
    (hf : ∀ i j, (passageBlock f i j).IsHermitian) (hg : ∀ i j, (passageBlock g i j).IsHermitian)
    (reflect : ∀ p q, C p q = C q.swap p.swap)
    (braid : ProbeHalfBraid Cᴴ (mixedProbePassage g g) (mixedProbePassage f f)) (Z : Matrix X X ℂ) :
    let F := successiveCablePassage f g
    let G := successiveCablePassage g f
    (C ⊗ₖ Id[X]) * (Fᴴ * (Z ⊗ₖ Id[A × B]) * F) =
      (Gᴴ * (Z ⊗ₖ Id[B × A]) * G) * (C ⊗ₖ Id[X]) := by
  dsimp
  ext ⟨⟨v,u⟩,x⟩ ⟨⟨p,q⟩,y⟩
  rw [kronecker_rightIdentity_left,kronecker_rightIdentity_right]
  simp only [cable_conjugation_apply f g hf hg,cable_conjugation_apply g f hg hf]
  have action := congrArg Matrix.conjTranspose (mixedProbeBraid_action g f Cᴴ braid Zᴴ q v p u)
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Matrix.conjTranspose_apply,
    star_star, adjoint_mixedProbeBlock f hf,adjoint_mixedProbeBlock g hg,
    Matrix.conjTranspose_conjTranspose] at action
  have order : (∑ i : B × A, C i (u,v) • mixedProbeBlock g g i.1 q (mixedProbeBlock f f i.2 p Z)) =
      ∑ j : A × B, C (v,u) j • mixedProbeBlock g g j.2 q (mixedProbeBlock f f j.1 p Z) := by
    rw [← (Equiv.prodComm A B).sum_comp (fun i : B × A =>
      C i (u,v) • mixedProbeBlock g g i.1 q (mixedProbeBlock f f i.2 p Z))]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (· • mixedProbeBlock g g j.2 q (mixedProbeBlock f f j.1 p Z)) (reflect j.swap (u,v))
  rw [order] at action
  have order' : (∑ i : A × B, C (q,p) i • mixedProbeBlock f f u i.1 (mixedProbeBlock g g v i.2 Z)) =
      ∑ j : B × A, C j (p,q) • mixedProbeBlock f f u j.2 (mixedProbeBlock g g v j.1 Z) := by
    rw [← (Equiv.prodComm B A).sum_comp (fun i : A × B =>
      C (q,p) i • mixedProbeBlock f f u i.1 (mixedProbeBlock g g v i.2 Z))]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (· • mixedProbeBlock f f u j.2 (mixedProbeBlock g g v j.1 Z)) (reflect (q,p) j.swap)
  rw [order'] at action
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun action x) y

/-- The reversed exchange on the two matrix-host probes forces
the transported original exchange to be the identity on the old
host times its normalized partial trace. -/
theorem wholeHostExchange_factorization [Nonempty X]
    (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ)
    (C : Matrix (B × A) (A × B) ℂ)
    (hf : CheckerboardBlockProjections f) (hg : CheckerboardBlockProjections g)
    (reflect : ∀ p q, C p q = C q.swap p.swap)
    (braid : ProbeHalfBraid Cᴴ (mixedProbePassage g g) (mixedProbePassage f f)) :
    let M := successiveCablePassage g f * (C ⊗ₖ Id[X]) * (successiveCablePassage f g)ᴴ
    M = Id[X] ⊗ₖ ((Fintype.card X : ℂ)⁻¹ • traceFirstFactor M) := by
  let F := successiveCablePassage f g
  let G := successiveCablePassage g f
  have ontoF : F * Fᴴ = 1 := (successiveCablePassage_unitary f g hf.unitary.1 hf.unitary.2
    hg.unitary.1 hg.unitary.2).2
  have ontoG : G * Gᴴ = 1 := (successiveCablePassage_unitary g f hg.unitary.1 hg.unitary.2
    hf.unitary.1 hf.unitary.2).2
  apply matrixHostCentralizer_eq
  intro Z
  change (Z ⊗ₖ Id[B × A]) * (G * (C ⊗ₖ Id[X]) * Fᴴ) =
    (G * (C ⊗ₖ Id[X]) * Fᴴ) * (Z ⊗ₖ Id[A × B])
  calc
    _ = G * ((Gᴴ * (Z ⊗ₖ Id[B × A]) * G) * (C ⊗ₖ Id[X])) * Fᴴ := by
      simp only [← Matrix.mul_assoc,ontoG,Matrix.one_mul]
    _ = G * ((C ⊗ₖ Id[X]) * (Fᴴ * (Z ⊗ₖ Id[A × B]) * F)) * Fᴴ := by
      rw [← inverseEndBraid_hostConjugate f g C hf.hermitian hg.hermitian reflect braid Z]
    _ = _ := by simp only [Matrix.mul_assoc,ontoF,Matrix.mul_one]

end SymPlGH.CopyPartition
