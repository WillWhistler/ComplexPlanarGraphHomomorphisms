module

public import SymPlGH.Core.MixedProbeChannelCovariance
public import SymPlGH.Core.KrausChannelFixedPoints

/-!
# Anchors of the normalized mixed probe channel

Both identity anchors follow from the two covariances. The
physical unit flips force the mixed Kraus coefficients on the
uniform line to be diagonal in the probe labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open ChannelProjection (entries)
open scoped Matrix Classical

variable {I D Z : Type*} [Fintype I] [Fintype D] [Fintype Z] [DecidableEq D] [DecidableEq I]
  [Nonempty I] [Nonempty D]

local notation "η" => (fun _ : I => (1 : ℂ))
local notation "E" => Matrix.vecMulVec η (star η)

omit [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem exists_uniformKrausEigenline
    (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (fwd : normalizedGramChannel U mass *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (back : (normalizedGramChannel U mass)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (stable : normalizedGramChannel U mass *ᵥ (fun _ => 1) = (fun _ => 1)) :
    ∃ values : Z → ℂ, (∀ z, adjacentKraus U z *ᵥ η = values z • η) ∧
      (∑ z, values z * star (values z)) = (mass : ℂ) := by
  let K := adjacentKraus U
  obtain ⟨i⟩ := ‹Nonempty I›
  let values z := ∑ j, K z j i
  have entriesE : entries E = (fun _ => 1) := by
    funext ⟨p,q⟩
    simp [entries,Matrix.vecMulVec]
  have fixed : normalizedGramChannel U mass *ᵥ entries E = entries E := by rwa [entriesE]
  have slide := (normalizedGramChannel_fixed_iff_commutes_of_identities U positive fwd back E).mp fixed
  have line (z : Z) : K z *ᵥ η = values z • η := by
    funext j
    have h := congrFun (congrFun ((slide z).1.eq) j) i
    simp only [Matrix.mul_apply,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,star_one,mul_one,one_mul] at h
    simpa only [Matrix.mulVec,dotProduct,mul_one,Pi.smul_apply,smul_eq_mul,values] using h.symm
  have raw := krausFixed_of_normalizedFixed U positive E fixed
  have gram (z : Z) : K z * (E * (K z)ᴴ) = (values z * star (values z)) • E := by
    rw [Matrix.vecMulVec_mul,Matrix.mul_vecMulVec,Matrix.vecMul_conjTranspose,star_star,
      line,star_smul,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,smul_smul]
  change (∑ z, K z * (E * (K z)ᴴ)) = (mass : ℂ) • E at raw
  simp_rw [gram, ← Finset.sum_smul] at raw
  have h := congrFun (congrFun raw i) i
  refine ⟨values,line,?_⟩
  simpa [Matrix.vecMulVec,Matrix.smul_apply,smul_eq_mul] using h

variable (A B : Matrix (I×D) (D×I) ℂ)

omit [DecidableEq I] [Fintype Z] [Nonempty I] [Nonempty D] in
private theorem mixedProbeFactor_eigenline
    (aUnit : ∀ k i, passageBlock A k i *ᵥ η = if k = i then η else 0)
    (bUnit : ∀ k j, passageBlock B k j *ᵥ η = if k = j then η else 0)
    (U : Matrix (I×I) Z ℂ) (values : Z → ℂ) (line : ∀ z, adjacentKraus U z *ᵥ η = values z • η)
    (p : Z×D×D) : adjacentKraus (mixedProbeFactor A B U) p *ᵥ η =
      (if p.2.1 = p.2.2 then values p.1 else 0) • η := by
  rcases p with ⟨z,i,j⟩
  rw [adjacentKraus_mixedProbeFactor,mixedProbeBlock_apply]
  have eval (k : D) : (passageBlock A k i * adjacentKraus U z * passageBlock B k j) *ᵥ η =
      if k = j ∧ k = i then values z • η else 0 := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,bUnit]
    by_cases right : k = j
    · subst k
      rw [ite_eq_left rfl,line,Matrix.mulVec_smul,aUnit]
      by_cases same : j = i <;> simp [same]
    · simp [right]
  rw [Matrix.sum_mulVec]
  simp_rw [eval]
  rw [Finset.sum_eq_single j]
  · by_cases same : i = j
    · subst i
      simp
    · simp [same,Ne.symm same]
  · intro k _ off
    simp [off]
  · simp

/-- A unitary companion for the first-rail blocks supplies
the covariances. Both physical host unit flips preserve the
uniform line at the normalized probe mass. -/
theorem normalizedGramChannel_mixedProbe_anchors_of_companion
    (C : Matrix (I×D) (D×I) ℂ)
    (cIso : Cᴴ*C = 1) (cCoiso : C*Cᴴ = 1) (bIso : Bᴴ*B = 1) (bCoiso : B*Bᴴ = 1)
    (companion : ∀ k i, (passageBlock C k i)ᴴ = passageBlock A k i)
    (aUnit : ∀ k i, passageBlock A k i *ᵥ η = if k = i then η else 0)
    (bUnit : ∀ k j, passageBlock B k j *ᵥ η = if k = j then η else 0)
    (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (fwd : normalizedGramChannel U mass *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (back : (normalizedGramChannel U mass)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (stable : normalizedGramChannel U mass *ᵥ (fun _ => 1) = (fun _ => 1)) :
    let T := normalizedGramChannel (mixedProbeFactor A B U) (mass * Fintype.card D)
    T *ᵥ entries (1 : Matrix I I ℂ) = entries 1 ∧
      Tᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1 ∧ T *ᵥ (fun _ => 1) = (fun _ => 1) := by
  have row := krausFixed_of_normalizedFixed U positive 1 fwd
  rw [normalizedGramChannel_adjoint] at back
  have col := krausFixed_of_normalizedFixed (adjointAdjacentFactor U) positive 1 back
  obtain ⟨forward,backward⟩ := mixedProbeFactor_covariances_of_companion A B C cIso cCoiso
    bIso bCoiso companion U (mass : ℂ)
    (by simpa only [Matrix.one_mul] using row)
    (by simpa only [Matrix.one_mul,adjacentKraus_adjointAdjacentFactor,Matrix.conjTranspose_conjTranspose] using col)
  have massPos : 0 < mass * Fintype.card D := Nat.mul_pos positive Fintype.card_pos
  let V := mixedProbeFactor A B U
  refine ⟨normalizedGramChannel_identity V massPos ?_,normalizedGramChannel_adjoint_identity V massPos ?_,?_⟩
  · simpa only [Nat.cast_mul,mul_comm (mass : ℂ)] using forward
  · simpa only [Nat.cast_mul,mul_comm (mass : ℂ)] using backward
  · obtain ⟨values,line,norm⟩ := exists_uniformKrausEigenline U positive fwd
      (by rwa [normalizedGramChannel_adjoint]) stable
    let W (p : Z×D×D) := if p.2.1 = p.2.2 then values p.1 else 0
    have normW : ∑ p, W p * star (W p) = (↑(mass * Fintype.card D) : ℂ) := by
      have term (z : Z) (i j : D) : W (z,i,j) * star (W (z,i,j)) =
          if i = j then values z * star (values z) else 0 := by
        by_cases same : i = j <;> simp [W,same]
      simp only [Fintype.sum_prod_type,term,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,norm,Nat.cast_mul,mul_comm (mass : ℂ)]
    have keep := normalizedGramChannel_eigenline V massPos η W
      (mixedProbeFactor_eigenline A B aUnit bUnit U values line) normW
    have entriesE : entries E = (fun _ => 1) := by
      funext ⟨p,q⟩
      simp [entries,Matrix.vecMulVec]
    simpa only [entriesE] using keep

end SymPlGH.CopyPartition
