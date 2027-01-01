module

public import SymPlGH.Core.MixedProbeCableUnitary

/-!
# A mixed probe twirl as an outer Choi trace

Bend the two Kraus matrix sites into their original Choi order.
Apply the conjugated mixed passage on the supported host and
trace the probe on its own side. The output is the Choi Gram of
all mixed coefficients, scaled by the size of the probe.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {I D Z : Type*} [Fintype I] [Fintype D] [DecidableEq D] [Fintype Z]
  (A B : Matrix (I×D) (D×I) ℂ) (U : Matrix (I×I) Z ℂ)

local notation "L" => mixedProbePassage A B
local notation "Lbar" => Matrix.map (mixedProbePassage A B) (starRingEnd ℂ)
local notation "Id" => (1 : Matrix D D ℂ)

omit [Fintype Z] in
private theorem mixedProbePassage_factor (p : I×I) (j i : D) (z : Z) :
    (L * (Id ⊗ₖ krausColumnFactor U)) (p,j) (i,z) =
      (krausColumnFactor (mixedProbeFactor A B U)) p (z,i,j) := by
  rcases p with ⟨a,b⟩
  have read := mixedProbePassage_mulVec_single A B i j (adjacentKraus U z) a b
  rw [Matrix.mul_apply]
  have entry (x : D×(I×I)) : (Id ⊗ₖ krausColumnFactor U) x (i,z) =
      if x.1 = i then entries (adjacentKraus U z) x.2 else 0 := by
    rcases x with ⟨k,s,t⟩
    simp only [Matrix.kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul]
    rfl
  simp_rw [entry]
  exact read

omit [Fintype I] [Fintype Z] in
private theorem mapped_kraus_columns (K : Matrix (I×I) Z ℂ) :
    (krausColumnFactor K).map (starRingEnd ℂ) = adjointAdjacentFactor K := by
  ext ⟨i,j⟩ z
  rfl

omit [Fintype Z] in
private theorem mixedProbePassage_rotatedFactor (p : I×I) (j i : D) (z : Z) :
    (Lbar * (Id ⊗ₖ adjointAdjacentFactor U)) (p,j) (i,z) =
      adjointAdjacentFactor (mixedProbeFactor A B U) p (z,i,j) := by
  have underlying := congrArg star (mixedProbePassage_factor A B U p j i z)
  have mapped : (Id ⊗ₖ krausColumnFactor U).map (starRingEnd ℂ) = Id ⊗ₖ adjointAdjacentFactor U := by
    rw [← mapped_kraus_columns U]
    ext ⟨i,p⟩ ⟨k,z⟩
    simp only [Matrix.map_apply,Matrix.kronecker_apply,map_mul,Matrix.one_apply,
      apply_ite,map_one,map_zero,starRingEnd_apply]
  rw [← mapped,← Matrix.map_mul,← mapped_kraus_columns (mixedProbeFactor A B U)]
  exact underlying

/-- The literal contraction prescribed for a twirl leaves the
two matrix sites unchanged, summing only its exterior probe. -/
def mixedProbeTwirlTrace (mass : ℕ) : Matrix (I×I) (I×I) ℂ :=
  Matrix.of fun p q => ∑ j : D,
    (Lbar * (Id ⊗ₖ adjacentChoiOperator (normalizedGramChannel U mass)) * Lbarᴴ) (p,j) (q,j)

/-- The ordinary exterior trace reads the mixed twirl at the
correct normalized mass. The outside probe trace contributes
one scalar equal to its positive cardinality. -/
theorem mixedProbeTwirlTrace_eq_choi [Nonempty D] (mass : ℕ) :
    mixedProbeTwirlTrace A B U mass = (Fintype.card D : ℂ) •
      adjacentChoiOperator (normalizedGramChannel (mixedProbeFactor A B U) (mass * Fintype.card D)) := by
  let F := adjointAdjacentFactor U
  let X := Lbar * (Id ⊗ₖ F)
  let G := adjointAdjacentFactor (mixedProbeFactor A B U)
  have tensor_gram : (Id ⊗ₖ F) * (Id ⊗ₖ F)ᴴ = Id ⊗ₖ (F*Fᴴ) := by
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have placed : Lbar * (Id ⊗ₖ adjacentChoiOperator (normalizedGramChannel U mass)) * Lbarᴴ =
      (mass : ℂ)⁻¹ • (X*Xᴴ) := by
    rw [adjacentChoiOperator_normalizedGramChannel,Matrix.kronecker_smul,Matrix.mul_smul,Matrix.smul_mul]
    change _ = (mass : ℂ)⁻¹ • ((Lbar * (Id ⊗ₖ F)) * (Lbar * (Id ⊗ₖ F))ᴴ)
    rw [← tensor_gram,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  ext p q
  simp only [mixedProbeTwirlTrace,Matrix.of_apply,placed]
  simp only [adjacentChoiOperator_normalizedGramChannel,Matrix.smul_apply,smul_eq_mul,Nat.cast_mul]
  change (∑ j : D, ((mass : ℂ)⁻¹ * (X*Xᴴ) (p,j) (q,j))) =
      (Fintype.card D : ℂ) * (((mass : ℂ) * (Fintype.card D : ℂ))⁻¹ * (G*Gᴴ) p q)
  have live : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have scalar : (Fintype.card D : ℂ) * ((mass : ℂ) * (Fintype.card D : ℂ))⁻¹ = (mass : ℂ)⁻¹ := by
    rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ live,one_mul]
  rw [← Finset.mul_sum,← mul_assoc,scalar]
  congr 1
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
  have read (p : I×I) (j i : D) (z : Z) : X (p,j) (i,z) = G p (z,i,j) :=
    mixedProbePassage_rotatedFactor A B U p j i z
  simp only [read]
  calc
    _ = ∑ j, ∑ z, ∑ i, G p (z,i,j) * star (G q (z,i,j)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z, ∑ j, ∑ i, G p (z,i,j) * star (G q (z,i,j)) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end SymPlGH.CopyPartition
