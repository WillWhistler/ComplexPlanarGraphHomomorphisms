module

public import SymPlGH.Evaluation.Structural.CodeSelf
public import SymPlGH.Evaluation.Frames.Diagonal

/-!
# The diagonal lemma for the code of the atoms

See Section 17. In the coordinates of the
orthonormal basis `e_a` of `K`, the self-passage `R = (U† ⊗ U†) c_(C,C) (U ⊗ U)` is unitary,
exchanges `η` with every vector in both orders (the cup passes the strand literally, Lemma 17.3,
cabled) and passes the vacuum point; the diagonal lemma
(`Frames.DiagonalHypotheses.copy_invariant`) gives `R Δ = Δ` at finite type, hence
`c_(C,C) μ_K† = μ_K†`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames Matrix
open scoped Matrix Kronecker

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- A vector passed literally by the pair crossing passes the pair (cabled, left). -/
theorem selfCross_pass_left (v : Fin n × Fin n → ℂ)
    (hv : ∀ y, pairCross D PK *ᵥ tensorVec v y = tensorVec y v) (k : Fin n × Fin n → ℂ) :
    selfCross D PK *ᵥ tensorVec v k = tensorVec k v := by
  have prod : ∀ y₁ y₂ : Fin n → ℂ,
      selfCross D PK *ᵥ tensorVec v (tensorVec y₁ y₂) = tensorVec (tensorVec y₁ y₂) v := by
    intro y₁ y₂
    rw [selfCross_right]
    simp only [← mulVec_mulVec, ofEquiv_mulVec']
    have e1 : tensorVec v (tensorVec y₁ y₂) ∘ ⇑(Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm.symm =
        tensorVec (tensorVec v y₁) y₂ := by
      funext p; simp [tensorVec, mul_assoc]
    rw [e1, kron_mulVec_tensorVec', one_mulVec, hv]
    have e2 : tensorVec (tensorVec y₁ v) y₂ ∘ ⇑(Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)).symm =
        tensorVec y₁ (tensorVec v y₂) := by
      funext p; simp [tensorVec, mul_assoc]
    rw [e2, kron_mulVec_tensorVec', one_mulVec, hv]
    funext p; simp [tensorVec, mul_assoc]
  rw [tensorVec_expand_right, mulVec_sum, tensorVec_expand_left k]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mulVec_smul, single_pair, prod, ← single_pair]

/-- A vector passed literally by the strand crossing is passed by the pair (cabled, right). -/
theorem selfCross_pass_right (v : Fin n × Fin n → ℂ)
    (hv : ∀ y, strandCross D PK *ᵥ tensorVec y v = tensorVec v y) (k : Fin n × Fin n → ℂ) :
    selfCross D PK *ᵥ tensorVec k v = tensorVec v k := by
  have prod : ∀ y₁ y₂ : Fin n → ℂ,
      selfCross D PK *ᵥ tensorVec (tensorVec y₁ y₂) v = tensorVec v (tensorVec y₁ y₂) := by
    intro y₁ y₂
    rw [selfCross_left]
    simp only [← mulVec_mulVec, ofEquiv_mulVec']
    have e1 : tensorVec (tensorVec y₁ y₂) v ∘ ⇑(Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)).symm =
        tensorVec y₁ (tensorVec y₂ v) := by
      funext p; simp [tensorVec, mul_assoc]
    rw [e1, kron_mulVec_tensorVec', one_mulVec, hv]
    have e2 : tensorVec y₁ (tensorVec v y₂) ∘ ⇑(Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)).symm.symm =
        tensorVec (tensorVec y₁ v) y₂ := by
      funext p; simp [tensorVec, mul_assoc]
    rw [e2, kron_mulVec_tensorVec', one_mulVec, hv]
    funext p; simp [tensorVec, mul_assoc]
  rw [tensorVec_expand_left, mulVec_sum, tensorVec_expand_right _ k]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mulVec_smul, single_pair, prod, ← single_pair]

variable (C : CodeAtoms (Fin n))

/-- The self-passage in the coordinates of the code basis, `R = (U† ⊗ U†) c_(C,C) (U ⊗ U)`. -/
def codeSelfR : Matrix (C.A × C.A) (C.A × C.A) ℂ :=
  ((codeIso C)ᴴ ⊗ₖ (codeIso C)ᴴ) * selfCross D (codePK C) * (codeIso C ⊗ₖ codeIso C)

/-- The code isometry sends `eta` to the cup vector divided by `√d`. -/
theorem codeIso_eta : codeIso C *ᵥ eta C.A = ((Real.sqrt C.d : ℂ))⁻¹ • cupVec := by
  rw [cupVec_eq C, smul_smul, inv_mul_cancel₀ (sqrt_d_ne_zero C), one_smul]; rfl

/-- The code isometry sends the vacuum basis vector to the vacuum vector. -/
theorem codeIso_single : codeIso C *ᵥ Pi.single C.vac 1 = vacVec C := by
  funext p; simp [vacVec, mulVec, dotProduct, Pi.single_apply]

/-- The code isometry followed by its adjoint is the identity on vectors. -/
theorem codeIso_adj_mulVec (x : C.A → ℂ) : (codeIso C)ᴴ *ᵥ (codeIso C *ᵥ x) = x := by
  rw [mulVec_mulVec, codeIso_isometry, one_mulVec]

/-- The tensor of vectors is homogeneous in its left factor. -/
theorem tensorVec_smul_left {α β : Type} (c : ℂ) (u : α → ℂ) (v : β → ℂ) :
    tensorVec (c • u) v = c • tensorVec u v := by
  funext p; simp [tensorVec, mul_assoc]

/-- The tensor of vectors is homogeneous in its right factor. -/
theorem tensorVec_smul_right {α β : Type} (c : ℂ) (u : α → ℂ) (v : β → ℂ) :
    tensorVec u (c • v) = c • tensorVec u v := by
  funext p; simp [tensorVec]; ring

/-- The hypotheses of the diagonal lemma for the code, from the commutation of the self-passage with
`P_K ⊗ P_K`, the cup anchors, and the vacuum flip. -/
theorem codeSelfR_diagonal [NeZero n]
    (comm : selfCross D (codePK C) * (codePK C ⊗ₖ codePK C) =
      (codePK C ⊗ₖ codePK C) * selfCross D (codePK C))
    (vacFlip : ∀ k, selfCross D (codePK C) *ᵥ tensorVec (vacVec C) k = tensorVec k (vacVec C)) :
    DiagonalHypotheses (codeSelfR D C) C.vac := by
  have iso := codeIso_isometry C
  have isoK : ((codeIso C)ᴴ ⊗ₖ (codeIso C)ᴴ) * (codeIso C ⊗ₖ codeIso C) = 1 := by
    rw [← mul_kronecker_mul, iso, one_kronecker_one]
  have projK : (codeIso C ⊗ₖ codeIso C) * ((codeIso C)ᴴ ⊗ₖ (codeIso C)ᴴ) = codePK C ⊗ₖ codePK C := by
    rw [← mul_kronecker_mul]; rfl
  have cU : selfCross D (codePK C) * (codeIso C ⊗ₖ codeIso C) =
      (codeIso C ⊗ₖ codeIso C) * codeSelfR D C := by
    have h1 : codeIso C ⊗ₖ codeIso C = (codePK C ⊗ₖ codePK C) * (codeIso C ⊗ₖ codeIso C) := by
      rw [← projK, Matrix.mul_assoc, isoK, Matrix.mul_one]
    rw [codeSelfR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, projK, ← comm, Matrix.mul_assoc, ← h1]
  have isoC : (selfCross D (codePK C))ᴴ * selfCross D (codePK C) = 1 :=
    crossing_isometry (codeAlphabet D (codePK C)) (codeCross D (codePK C))
      (fun ℓ ℓ' => structuralCross_unitary D ℓ ℓ') pair pair
  have coC : selfCross D (codePK C) * (selfCross D (codePK C))ᴴ = 1 :=
    crossing_coisometry (codeAlphabet D (codePK C)) (codeCross D (codePK C))
      (fun ℓ ℓ' => structuralCross_unitary D ℓ ℓ') pair pair
  have mapVec : ∀ v : C.A × C.A → ℂ, codeSelfR D C *ᵥ v =
      ((codeIso C)ᴴ ⊗ₖ (codeIso C)ᴴ) *ᵥ (selfCross D (codePK C) *ᵥ ((codeIso C ⊗ₖ codeIso C) *ᵥ v)) := by
    intro v; simp only [codeSelfR, mulVec_mulVec, Matrix.mul_assoc]
  have hd := sqrt_d_ne_zero C
  have uni : (codeSelfR D C)ᴴ * codeSelfR D C = 1 := by
    calc (codeSelfR D C)ᴴ * codeSelfR D C
        = (codeSelfR D C)ᴴ * (((codeIso C)ᴴ ⊗ₖ (codeIso C)ᴴ) * (codeIso C ⊗ₖ codeIso C)) *
            codeSelfR D C := by rw [isoK, Matrix.mul_one]
      _ = ((codeIso C ⊗ₖ codeIso C) * codeSelfR D C)ᴴ * ((codeIso C ⊗ₖ codeIso C) * codeSelfR D C) := by
          rw [conjTranspose_mul, conjTranspose_kronecker]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [← cU, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (selfCross D (codePK C))ᴴ,
            isoC, Matrix.one_mul, conjTranspose_kronecker, isoK]
  have mapVec : ∀ v : C.A × C.A → ℂ, codeSelfR D C *ᵥ v =
      ((codeIso C)ᴴ ⊗ₖ (codeIso C)ᴴ) *ᵥ (selfCross D (codePK C) *ᵥ ((codeIso C ⊗ₖ codeIso C) *ᵥ v)) := by
    intro v; simp only [codeSelfR, mulVec_mulVec, Matrix.mul_assoc]
  have back : ∀ x : C.A → ℂ, (codeIso C)ᴴ *ᵥ (((Real.sqrt C.d : ℂ))⁻¹ • cupVec) = eta C.A := by
    intro _; rw [← codeIso_eta, codeIso_adj_mulVec]
  refine ⟨uni, mul_eq_one_comm.mp uni, ?_, ?_, ?_⟩
  · intro x
    rw [mapVec, kron_mulVec_tensorVec', codeIso_eta, tensorVec_smul_left, mulVec_smul,
      selfCross_pass_left D (codePK C) cupVec (crossing_cup D (codePK C)), ← tensorVec_smul_right,
      kron_mulVec_tensorVec', codeIso_adj_mulVec, back x]
  · intro x
    rw [mapVec, kron_mulVec_tensorVec', codeIso_eta, tensorVec_smul_right, mulVec_smul,
      selfCross_pass_right D (codePK C) cupVec (cable_cup D (codePK C)), ← tensorVec_smul_left,
      kron_mulVec_tensorVec', codeIso_adj_mulVec, back x]
  · intro x
    rw [mapVec, kron_mulVec_tensorVec', codeIso_single, vacFlip, kron_mulVec_tensorVec',
      codeIso_adj_mulVec, ← codeIso_single, codeIso_adj_mulVec]

/-- The self-crossing intertwines the tensor square of the code isometry with the restricted
    self-crossing `codeSelfR D C`. -/
theorem selfCross_codeIso
    (comm : selfCross D (codePK C) * (codePK C ⊗ₖ codePK C) =
      (codePK C ⊗ₖ codePK C) * selfCross D (codePK C)) :
    selfCross D (codePK C) * (codeIso C ⊗ₖ codeIso C) = (codeIso C ⊗ₖ codeIso C) * codeSelfR D C := by
  have isoK : ((codeIso C)ᴴ ⊗ₖ (codeIso C)ᴴ) * (codeIso C ⊗ₖ codeIso C) = 1 := by
    rw [← mul_kronecker_mul, codeIso_isometry, one_kronecker_one]
  have projK : (codeIso C ⊗ₖ codeIso C) * ((codeIso C)ᴴ ⊗ₖ (codeIso C)ᴴ) = codePK C ⊗ₖ codePK C := by
    rw [← mul_kronecker_mul]; rfl
  have h1 : codeIso C ⊗ₖ codeIso C = (codePK C ⊗ₖ codePK C) * (codeIso C ⊗ₖ codeIso C) := by
    rw [← projK, Matrix.mul_assoc, isoK, Matrix.mul_one]
  rw [codeSelfR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, projK, ← comm, Matrix.mul_assoc, ← h1]

/-- **The diagonal lemma for the code** (for Lemma 17.6): `c_(C,C) μ_K† = μ_K†`. -/
theorem code_comul [NeZero n]
    (comm : selfCross D (codePK C) * (codePK C ⊗ₖ codePK C) =
      (codePK C ⊗ₖ codePK C) * selfCross D (codePK C))
    (vacFlip : ∀ k, selfCross D (codePK C) *ᵥ tensorVec (vacVec C) k = tensorVec k (vacVec C))
    (ft : DiagonalFiniteType (codeSelfR D C)) :
    selfCross D (codePK C) * (basisMul (codeIso C))ᴴ = (basisMul (codeIso C))ᴴ := by
  have inv := (codeSelfR_diagonal D C comm vacFlip).copy_invariant_core ft
  have adj : (basisMul (codeIso C))ᴴ = (codeIso C ⊗ₖ codeIso C) * copyMatrix C.A * (codeIso C)ᴴ := by
    simp only [basisMul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [adj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, selfCross_codeIso D C comm, Matrix.mul_assoc _ (codeSelfR D C),
    inv]

end SymPlGH.Evaluation.Structural
