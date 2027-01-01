module

public import SymPlGH.Core.SplitExpectationCommutant
public import SymPlGH.Core.SplitBlockMatrixCommutant
public import SymPlGH.Core.Matrix.MatrixIdempotentRankFactorization

/-!
# Atoms of a multiplicity-one code

The scalar block identities become orthogonal projections in
physical coordinates. Their ranks are the physical block sizes.
The commutant channel fixes exactly their linear span.
-/

@[expose] public section

namespace SymPlGH.SplitExpectationModel

open ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {I : Type*} [Fintype I] [DecidableEq I]
  {T : Matrix (I×I) (I×I) ℂ} (D : SplitExpectationModel I T)

local notation "W" => D.unitary
local notation "d" => D.size
local notation "m" => D.multiplicity
local notation "H" => SplitBlockCarrier d m

def blockIdentity (a : Fin D.blockCount) : Matrix H H ℂ :=
  Matrix.blockDiagonal' (Pi.single a (1 : Matrix (Fin (d a) × Fin (m a)) (Fin (d a) × Fin (m a)) ℂ))

/-- The projection onto one full block, in physical coordinates. -/
noncomputable def codeAtom (a : Fin D.blockCount) : Matrix I I ℂ :=
  W * D.blockIdentity a * Wᴴ

/-- Every code atom is Hermitian. -/
theorem codeAtom_hermitian (a : Fin D.blockCount) : (D.codeAtom a).IsHermitian := by
  have inner : (D.blockIdentity a)ᴴ = D.blockIdentity a := by
    rw [blockIdentity,Matrix.blockDiagonal'_conjTranspose]
    congr 1
    funext b
    by_cases same : b = a
    · subst b
      simp
    · simp [Pi.single_eq_of_ne same]
  change (W * D.blockIdentity a * Wᴴ)ᴴ = W * D.blockIdentity a * Wᴴ
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,inner,
    Matrix.mul_assoc]

/-- The code atoms are orthogonal idempotents. -/
theorem codeAtom_mul (a b : Fin D.blockCount) :
    D.codeAtom a * D.codeAtom b = if a = b then D.codeAtom a else 0 := by
  have inner : D.blockIdentity a * D.blockIdentity b =
      if a = b then D.blockIdentity a else 0 := by
    rw [blockIdentity,blockIdentity,← Matrix.blockDiagonal'_mul]
    by_cases same : a = b
    · subst b
      rw [ite_eq_left rfl]
      congr 1
      funext c
      by_cases clause : c = a
      · subst c
        simp
      · simp [Pi.single_eq_of_ne clause]
    · rw [ite_eq_right same,← Matrix.blockDiagonal'_zero]
      congr 1
      funext c
      by_cases clause : c = a
      · subst c
        simp [Pi.single_eq_of_ne same]
      · simp [Pi.single_eq_of_ne clause]
  calc
    _ = W * (D.blockIdentity a * (Wᴴ*W) * D.blockIdentity b) * Wᴴ := by
      simp only [codeAtom,Matrix.mul_assoc]
    _ = _ := by
      rw [D.isometry,Matrix.mul_one,inner]
      by_cases same : a = b <;> simp [same,codeAtom]

/-- The code atoms sum to the identity. -/
theorem codeAtom_sum : ∑ a, D.codeAtom a = 1 := by
  have inner : ∑ a, D.blockIdentity a = 1 := by
    let F := (Matrix.blockDiagonal'AddMonoidHom _ _ ℂ : (∀ a : Fin D.blockCount,
      Matrix (Fin (d a) × Fin (m a)) (Fin (d a) × Fin (m a)) ℂ) →+ Matrix H H ℂ)
    change (∑ a, F (Pi.single a 1)) = 1
    rw [← map_sum]
    have whole : (∑ a : Fin D.blockCount, Pi.single a
        (1 : Matrix (Fin (d a) × Fin (m a)) (Fin (d a) × Fin (m a)) ℂ)) = 1 := by
      funext a
      rw [Finset.sum_apply,Finset.sum_eq_single a]
      · simp
      · intro b _ different
        simp [Pi.single_eq_of_ne (Ne.symm different)]
      · simp
    rw [whole]
    exact Matrix.blockDiagonal'_one
  simp_rw [codeAtom,← Matrix.sum_mul,← Matrix.mul_sum]
  rw [inner,Matrix.mul_one,D.coisometry]

/-- The trace of the code atom of block `a` is `d a * m a`. -/
theorem codeAtom_trace (a : Fin D.blockCount) : (D.codeAtom a).trace = ((d a * m a : ℕ) : ℂ) := by
  unfold codeAtom
  rw [Matrix.trace_mul_comm _ Wᴴ,← Matrix.mul_assoc Wᴴ W,D.isometry,Matrix.one_mul,
    blockIdentity,Matrix.trace_blockDiagonal',Finset.sum_eq_single a]
  · rw [Pi.single_eq_same,Matrix.trace_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  · intro b _ different
    rw [Pi.single_eq_of_ne different,Matrix.trace_zero]
  · simp

/-- The rank of the code atom of block `a` is `d a * m a`. -/
theorem codeAtom_rank (a : Fin D.blockCount) : (D.codeAtom a).rank = d a * m a := by
  have idem : D.codeAtom a * D.codeAtom a = D.codeAtom a := by rw [D.codeAtom_mul,ite_eq_left rfl]
  exact_mod_cast (Core.matrixIdempotent_trace_eq_rank _ idem).symm.trans (D.codeAtom_trace a)

/-- A matrix commuting with the entire fixed algebra is fixed
by the opposite partial trace. -/
theorem commutantChannel_fixes_of_commutes (X : Matrix I I ℂ)
    (commutes : ∀ Y : Matrix I I ℂ, T *ᵥ entries Y = entries Y → Commute Y X) :
    D.commutantChannel *ᵥ entries X = entries X := by
  let X₀ := Wᴴ*X*W
  have slide (A : ∀ a, Matrix (Fin (d a)) (Fin (d a)) ℂ) :
      Commute (Matrix.blockDiagonal' fun a => A a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) X₀ := by
    let A₀ := Matrix.blockDiagonal' fun a => A a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)
    let N := W*A₀*Wᴴ
    have fixed : T *ᵥ entries N = entries N := by
      rw [D.read]
      exact (transportedSplitExpectation_fixed_iff d m D.multiplicity_pos W D.isometry D.coisometry N).mpr
        ⟨A,rfl⟩
    have h := congrArg (fun B : Matrix I I ℂ => Wᴴ*B*W) (commutes N fixed).eq
    have lhs : Wᴴ * (N*X) * W = A₀*X₀ := by
      calc
        _ = (Wᴴ*W) * A₀ * (Wᴴ*X*W) := by simp only [N,Matrix.mul_assoc]
        _ = _ := by rw [D.isometry,Matrix.one_mul]
    have rhs : Wᴴ * (X*N) * W = X₀*A₀ := by
      calc
        _ = (Wᴴ*X*W) * A₀ * (Wᴴ*W) := by simp only [N,Matrix.mul_assoc]
        _ = _ := by rw [D.isometry,Matrix.mul_one]
    rw [lhs,rhs] at h
    exact h
  have fix := (splitBlockCommutantExpectation_fixed_iff d m D.size_pos X₀).mpr
    (splitBlockMatrix_mem_commutant d m D.size_pos X₀ slide)
  change entries (applyNormalizedGramChannel
    (transportedKrausFactor W (splitBlockCommutantKrausFactor d m)) 1 X) = entries X
  rw [apply_transportedKrausFactor,apply_splitBlockCommutantKraus]
  change entries (W*splitBlockCommutantExpectation d m X₀*Wᴴ) = _
  rw [fix,unitary_outer_cancel W D.coisometry X]

/-- In multiplicity-one coordinates each vector in the code
has a scalar coordinate on every atom. -/
theorem coefficients_of_code_fixed (one : ∀ a, m a = 1) (X : Matrix I I ℂ)
    (fixed : D.commutantChannel *ᵥ entries X = entries X) :
    ∃ c : Fin D.blockCount → ℂ, X = ∑ a, c a • D.codeAtom a := by
  let Y := Wᴴ*X*W
  have eq : applyNormalizedGramChannel (transportedKrausFactor W
      (splitBlockCommutantKrausFactor d m)) 1 X = X := by
    ext i j
    exact congrFun fixed (i,j)
  rw [apply_transportedKrausFactor,apply_splitBlockCommutantKraus] at eq
  have h := congrArg (fun A : Matrix I I ℂ => Wᴴ*A*W) eq
  rw [unitary_inner_cancel W D.isometry] at h
  obtain ⟨B,hB⟩ := (splitBlockCommutantExpectation_fixed_iff d m D.size_pos Y).mp h
  let pivot (a : Fin D.blockCount) : Fin (m a) := ⟨0,D.multiplicity_pos a⟩
  let c (a : Fin D.blockCount) : ℂ := B a (pivot a) (pivot a)
  have scalar (a : Fin D.blockCount) :
      B a = c a • (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ) := by
    have _ : Subsingleton (Fin (m a)) := by rw [one a]; infer_instance
    ext i j
    rw [Subsingleton.elim i (pivot a),Subsingleton.elim j (pivot a)]
    simp [c]
  have scalarBlocks : Y = Matrix.blockDiagonal' (fun a =>
      c a • (1 : Matrix (Fin (d a) × Fin (m a)) (Fin (d a) × Fin (m a)) ℂ)) := by
    simp only [hB,scalar,Matrix.kronecker_smul,Matrix.one_kronecker_one]
  have sumBlocks : ∑ a, c a • D.blockIdentity a = Matrix.blockDiagonal' (fun a =>
      c a • (1 : Matrix (Fin (d a) × Fin (m a)) (Fin (d a) × Fin (m a)) ℂ)) := by
    simp only [blockIdentity,← Matrix.blockDiagonal'_smul]
    let F := (Matrix.blockDiagonal'AddMonoidHom _ _ ℂ : (∀ a : Fin D.blockCount,
      Matrix (Fin (d a) × Fin (m a)) (Fin (d a) × Fin (m a)) ℂ) →+ Matrix H H ℂ)
    change ∑ a, F (c a • Pi.single a 1) = _
    rw [← map_sum]
    change F (∑ a, c a • Pi.single a 1) = F (fun a => c a • 1)
    apply congrArg F
    funext a
    simp only [Finset.sum_apply,Pi.smul_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ different
      simp [Pi.single_eq_of_ne (Ne.symm different)]
    · simp
  refine ⟨c,?_⟩
  calc
    X = W*Y*Wᴴ := (unitary_outer_cancel W D.coisometry X).symm
    _ = _ := by
      rw [scalarBlocks,← sumBlocks,Matrix.mul_sum,Matrix.sum_mul]
      simp only [codeAtom,Matrix.mul_smul,Matrix.smul_mul]

/-- Each physical atom belongs to the actual code projection's
occupied range. -/
theorem commutantChannel_fixes_atom (a : Fin D.blockCount) :
    D.commutantChannel *ᵥ entries (D.codeAtom a) = entries (D.codeAtom a) := by
  let B : ∀ a, Matrix (Fin (m a)) (Fin (m a)) ℂ := Pi.single a 1
  have shape : D.blockIdentity a = Matrix.blockDiagonal'
      (fun b => (1 : Matrix (Fin (d b)) (Fin (d b)) ℂ) ⊗ₖ B b) := by
    unfold blockIdentity
    congr 1
    funext b
    by_cases same : b = a
    · subst b
      simp [B]
    · simp [B,Pi.single_eq_of_ne same]
  have fixed := (splitBlockCommutantExpectation_fixed_iff d m D.size_pos (D.blockIdentity a)).mpr ⟨B,shape⟩
  change entries (applyNormalizedGramChannel
    (transportedKrausFactor W (splitBlockCommutantKrausFactor d m)) 1 (D.codeAtom a)) = _
  rw [apply_transportedKrausFactor,apply_splitBlockCommutantKraus]
  simp only [codeAtom,unitary_inner_cancel W D.isometry,fixed]

/-- Each atom commutes with the entire fixed algebra of the
expectation on the original physical host. -/
theorem codeAtom_commutes_of_expectationFixed (X : Matrix I I ℂ)
    (fixed : T *ᵥ entries X = entries X) (a : Fin D.blockCount) : Commute X (D.codeAtom a) := by
  rw [D.read] at fixed
  obtain ⟨B,read⟩ := (transportedSplitExpectation_fixed_iff d m D.multiplicity_pos W
    D.isometry D.coisometry X).mp fixed
  let K := Matrix.blockDiagonal' fun i => B i ⊗ₖ (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ)
  have diagonal : K * D.blockIdentity a = D.blockIdentity a * K := by
    unfold K blockIdentity
    rw [← Matrix.blockDiagonal'_mul,← Matrix.blockDiagonal'_mul]
    congr 1
    funext i
    by_cases same : i = a
    · subst i
      simp
    · simp [Pi.single_eq_of_ne same]
  change X * (W * D.blockIdentity a * Wᴴ) = (W * D.blockIdentity a * Wᴴ) * X
  change X = W*K*Wᴴ at read
  rw [read]
  calc
    _ = W * (K * (Wᴴ*W) * D.blockIdentity a) * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * (D.blockIdentity a * (Wᴴ*W) * K) * Wᴴ := by rw [D.isometry,Matrix.mul_one,Matrix.mul_one,diagonal]
    _ = _ := by simp only [Matrix.mul_assoc]

end SymPlGH.SplitExpectationModel
