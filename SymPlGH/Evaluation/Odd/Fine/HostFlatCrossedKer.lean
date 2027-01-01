module

public import SymPlGH.Evaluation.Odd.Fine.HostFlatCrossed
public import SymPlGH.Evaluation.Odd.Fine.RestrictReference

/-!
# Flatly crossed-central vectors are fixed by the loop projection (Lemma 15.17)

See Lemma 15.17.

* `exists_commuting_proj`: a subspace kept by a set of matrices closed under the adjoint is the range of an
  orthogonal projection commuting with all of them.
* `ext_kronSingle`: a matrix on a square is determined by its values on the products of coordinate columns.
* `CutVacuumCentre.crossedKer`: the flat crossed kernel, the vectors `y` with `m (b ⊗ y) = m c (b ⊗ y)` for every
  vacuum vector `b`, read flat with the flat cable `c = Eb c Ebᴴ`; it is kept by the actions of the reference on
  both sides (`crossedKer_left`, `crossedKer_right`), since the flat product and the flat cable are balanced on
  their source and commute with the right action on the second leg.
* `CutVacuumCentre.loopFlat_fix_of_crossed`: every vector of the crossed kernel is fixed by the flat loop
  projection of the whole host. The projection onto the crossed kernel commutes with the actions, so it is an
  endomorphism of the host; it is crossed-central, so the loop projection fixes it
  (`CutVacuumCentre.bimodule_comp_loopProjH_eq_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection
  SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

section Projection

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **A subspace kept by an adjoint-closed set of matrices is the range of a commuting orthogonal projection.** -/
theorem exists_commuting_proj (N : Submodule ℂ (X → ℂ)) (S : Set (Matrix X X ℂ)) (hS : ∀ A ∈ S, Aᴴ ∈ S)
    (hN : ∀ A ∈ S, ∀ v ∈ N, A *ᵥ v ∈ N) :
    ∃ P : Matrix X X ℂ, (∀ v, P *ᵥ v ∈ N) ∧ (∀ v ∈ N, P *ᵥ v = v) ∧ ∀ A ∈ S, P * A = A * P := by
  let φ : (X → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ X := (WithLp.linearEquiv 2 ℂ (X → ℂ)).symm
  let K : Submodule ℂ (EuclideanSpace ℂ X) := N.map φ.toLinearMap
  let p : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
    φ.symm.toLinearMap ∘ₗ (K.starProjection : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X).toLinearMap ∘ₗ
      φ.toLinearMap
  have hmemK : ∀ v, v ∈ N ↔ φ v ∈ K := fun v => by
    constructor
    · intro hv; exact ⟨v, hv, rfl⟩
    · rintro ⟨w, hw, he⟩
      have : w = v := φ.injective he
      exact this ▸ hw
  have hpv : ∀ v, p v = φ.symm (K.starProjection (φ v)) := fun v => rfl
  have hinner : ∀ x y : X → ℂ, inner ℂ (φ x) (φ y) = y ⬝ᵥ star x := fun x y => rfl
  have hp_mem : ∀ v, p v ∈ N := fun v => by
    rw [hmemK, hpv, LinearEquiv.apply_symm_apply]
    exact K.starProjection_apply_mem _
  have hp_fix : ∀ v ∈ N, p v = v := fun v hv => by
    rw [hpv, (K.starProjection_eq_self_iff).mpr ((hmemK v).mp hv), LinearEquiv.symm_apply_apply]
  have hp_zero : ∀ u, (∀ n ∈ N, u ⬝ᵥ star n = 0) → p u = 0 := fun u hu => by
    have h0 : K.starProjection (φ u) = 0 := by
      refine K.eq_starProjection_of_mem_orthogonal K.zero_mem ?_
      rw [sub_zero]
      rintro _ ⟨n, hn, rfl⟩
      exact (hinner n u).trans (hu n hn)
    rw [hpv, h0, map_zero]
  have horth : ∀ v n, n ∈ N → (v - p v) ⬝ᵥ star n = 0 := fun v n hn => by
    have h := K.sub_starProjection_mem_orthogonal (φ v)
    have h2 := (K.mem_orthogonal _).mp h (φ n) ((hmemK n).mp hn)
    have e : φ v - K.starProjection (φ v) = φ (v - p v) := by
      rw [map_sub, hpv, LinearEquiv.apply_symm_apply]
    rw [e, hinner] at h2
    exact h2
  refine ⟨LinearMap.toMatrix' p, fun v => ?_, fun v hv => ?_, fun A hA => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]; exact hp_mem v
  · rw [LinearMap.toMatrix'_mulVec]; exact hp_fix v hv
  · have key : ∀ v, p (A *ᵥ v) = A *ᵥ p v := fun v => by
      have hu : p (A *ᵥ (v - p v)) = 0 := by
        refine hp_zero _ fun n hn => ?_
        have hAn := hN _ (hS A hA) n hn
        have h1 := horth v _ hAn
        rw [Matrix.star_mulVec, conjTranspose_conjTranspose] at h1
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
        exact h1
      have hfix := hp_fix _ (hN A hA _ (hp_mem v))
      calc p (A *ᵥ v) = p (A *ᵥ (v - p v)) + p (A *ᵥ p v) := by
            rw [← map_add, ← Matrix.mulVec_add, sub_add_cancel]
        _ = A *ᵥ p v := by rw [hu, zero_add, hfix]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    refine LinearMap.ext fun v => ?_
    exact key v

theorem mul_vecCol (M : Matrix X X ℂ) (v : X → ℂ) : M * vecCol v = vecCol (M *ᵥ v) := by
  ext i u
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem vecCol_colVec (y : Matrix X Unit ℂ) : vecCol (colVec y) = y := by
  ext i u; cases u; rfl

/-- The product of two coordinate columns. -/
def kronSingle (i j : X) : Matrix (X × X) (Unit × Unit) ℂ := vecCol (Pi.single i 1) ⊗ₖ vecCol (Pi.single j 1)

theorem mul_kronSingle_apply {α : Type} (Q : Matrix α (X × X) ℂ) (i j : X) (p : α) :
    (Q * kronSingle i j : Matrix α (Unit × Unit) ℂ) p ((), ()) = Q p (i, j) := by
  simp only [kronSingle, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A matrix on a square is determined by its values on the products of coordinate columns. -/
theorem ext_kronSingle {α : Type} (M M' : Matrix α (X × X) ℂ)
    (h : ∀ i j, (M * kronSingle i j : Matrix α (Unit × Unit) ℂ) = (M' * kronSingle i j : Matrix α (Unit × Unit) ℂ)) :
    M = M' := by
  ext p ⟨i, j⟩
  rw [← mul_kronSingle_apply M i j p, ← mul_kronSingle_apply M' i j p]
  exact congrFun (congrFun (h i j) p) ((), ())

end Projection

section Cut

open SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {R : PositiveRead (BalObj.monoidalDagger A)} {Ks : CutStrands R} {Cr : CutCrossingsCore Ks}

/-- The product of the flat host is balanced: the left action on its second leg is the right action on its first. -/
theorem cutFlatMul_one_kron_left (x : K) :
    cutFlatMul Ks * ((1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ) ⊗ₖ Ks.hostObj.bo.bim.left x) =
      cutFlatMul Ks * (Ks.hostObj.bo.bim.right (op x) ⊗ₖ (1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ)) := by
  change mat (BalObj.hom Ks.hostMul) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ * _ =
    mat (BalObj.hom Ks.hostMul) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ * _
  rw [← Eb_adj_bal, Matrix.mul_assoc _ _ ((1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ) ⊗ₖ _),
    Matrix.mul_assoc (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ, ← RefBimodule.balancing_right_eq_left]
  simp only [Matrix.mul_assoc]

/-- The flat cable is balanced on its source: the left action on its second leg is the right action on its first. -/
theorem hostFlatCable_one_kron_left (x : K) :
    hostFlatCable Cr * ((1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ) ⊗ₖ Ks.hostObj.bo.bim.left x) =
      hostFlatCable Cr *
        (Ks.hostObj.bo.bim.right (op x) ⊗ₖ (1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ)) := by
  unfold hostFlatCable
  rw [← Eb_adj_bal, Matrix.mul_assoc _ _ ((1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ) ⊗ₖ _),
    Matrix.mul_assoc (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ, ← RefBimodule.balancing_right_eq_left]
  simp only [Matrix.mul_assoc]

/-- The flat cable commutes with the right action on its second leg. -/
theorem hostFlatCable_one_kron_right (x : K) :
    hostFlatCable Cr * ((1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ) ⊗ₖ Ks.hostObj.bo.bim.right (op x)) =
      ((1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ) ⊗ₖ Ks.hostObj.bo.bim.right (op x)) *
        hostFlatCable Cr := by
  have hT : (Ks.hostObj.bo ⊗ Ks.hostObj.bo).bim.right (op x) = (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ *
      ((1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ) ⊗ₖ Ks.hostObj.bo.bim.right (op x)) *
        Eb Ks.hostObj.bo Ks.hostObj.bo := rfl
  have hE : Eb Ks.hostObj.bo Ks.hostObj.bo * (Ks.hostObj.bo ⊗ Ks.hostObj.bo).bim.right (op x) =
      ((1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ) ⊗ₖ Ks.hostObj.bo.bim.right (op x)) *
        Eb Ks.hostObj.bo Ks.hostObj.bo := by
    rw [hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Eb_range, RefBimodule.balancing_right_comm,
      Matrix.mul_assoc, bal_Eb]
  have hA := E_adj_right Ks.hostObj.bo Ks.hostObj.bo x
  have hc : mat (BalObj.hom Cr.hostCable) * (Ks.hostObj.bo ⊗ Ks.hostObj.bo).bim.right (op x) =
      (Ks.hostObj.bo ⊗ Ks.hostObj.bo).bim.right (op x) * mat (BalObj.hom Cr.hostCable) :=
    (BalObj.hom Cr.hostCable).right_comm (op x)
  unfold hostFlatCable
  calc Eb Ks.hostObj.bo Ks.hostObj.bo * mat (BalObj.hom Cr.hostCable) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ *
        ((1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ) ⊗ₖ Ks.hostObj.bo.bim.right (op x))
      = Eb Ks.hostObj.bo Ks.hostObj.bo * (mat (BalObj.hom Cr.hostCable) *
          (Ks.hostObj.bo ⊗ Ks.hostObj.bo).bim.right (op x)) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ := by
        rw [Matrix.mul_assoc _ (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ, hA]; simp only [Matrix.mul_assoc]; rfl
    _ = _ := by rw [hc, ← Matrix.mul_assoc, hE]; simp only [Matrix.mul_assoc]

namespace CutVacuumCentre

variable (W : CutVacuumCentre Cr)

/-- **The flat crossed kernel**: the vectors `y` with `m (b ⊗ y) = m c (b ⊗ y)` for every vacuum vector `b`. -/
def crossedKer : Submodule ℂ (Ks.hostObj.bo.bim.ι → ℂ) where
  carrier := {y | ∀ b : Matrix Ks.hostObj.bo.bim.ι Unit ℂ, mat (BalObj.hom W.V.e) * b = b →
    cutFlatMul Ks * (b ⊗ₖ vecCol y) = cutFlatMul Ks * hostFlatCable Cr * (b ⊗ₖ vecCol y)}
  add_mem' {y z} hy hz b hb := by
    have e : vecCol (y + z) = vecCol y + vecCol z := by ext i u; rfl
    rw [e, Matrix.kronecker_add, Matrix.mul_add, Matrix.mul_add, hy b hb, hz b hb]
  zero_mem' b _ := by
    have e : vecCol (0 : Ks.hostObj.bo.bim.ι → ℂ) = 0 := by ext i u; rfl
    rw [e, Matrix.kronecker_zero, Matrix.mul_zero, Matrix.mul_zero]
  smul_mem' t y hy b hb := by
    have e : vecCol (t • y) = t • vecCol y := by ext i u; rfl
    rw [e, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.mul_smul, hy b hb]

/-- The vacuum projection commutes with the right action. -/
theorem vac_right_comm (x : K) :
    mat (BalObj.hom W.V.e) * Ks.hostObj.bo.bim.right (op x) =
      Ks.hostObj.bo.bim.right (op x) * mat (BalObj.hom W.V.e) :=
  (BalObj.hom W.V.e).right_comm (op x)

/-- **The crossed kernel is kept by the left action.** -/
theorem crossedKer_left (x : K) {y : Ks.hostObj.bo.bim.ι → ℂ} (hy : y ∈ W.crossedKer) :
    Ks.hostObj.bo.bim.left x *ᵥ y ∈ W.crossedKer := by
  intro b hb
  have hb' : mat (BalObj.hom W.V.e) * (Ks.hostObj.bo.bim.right (op x) * b) =
      Ks.hostObj.bo.bim.right (op x) * b := by
    rw [← Matrix.mul_assoc, W.vac_right_comm, Matrix.mul_assoc, hb]
  have e1 : b ⊗ₖ vecCol (Ks.hostObj.bo.bim.left x *ᵥ y) =
      ((1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ) ⊗ₖ Ks.hostObj.bo.bim.left x) * (b ⊗ₖ vecCol y) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, mul_vecCol]
  have e2 : (Ks.hostObj.bo.bim.right (op x) * b) ⊗ₖ vecCol y =
      (Ks.hostObj.bo.bim.right (op x) ⊗ₖ (1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ)) *
        (b ⊗ₖ vecCol y) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have h := hy _ hb'
  rw [e2] at h
  rw [e1, ← Matrix.mul_assoc, cutFlatMul_one_kron_left, Matrix.mul_assoc, h, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc (hostFlatCable Cr) ((1 : Matrix _ _ ℂ) ⊗ₖ _),
    hostFlatCable_one_kron_left]
  simp only [Matrix.mul_assoc]

/-- **The crossed kernel is kept by the right action.** -/
theorem crossedKer_right (laws : Ks.host.FrobeniusLaws) (x : K) {y : Ks.hostObj.bo.bim.ι → ℂ}
    (hy : y ∈ W.crossedKer) : Ks.hostObj.bo.bim.right (op x) *ᵥ y ∈ W.crossedKer := by
  intro b hb
  have e1 : b ⊗ₖ vecCol (Ks.hostObj.bo.bim.right (op x) *ᵥ y) =
      ((1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ) ⊗ₖ Ks.hostObj.bo.bim.right (op x)) *
        (b ⊗ₖ vecCol y) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, mul_vecCol]
  have hm : cutFlatMul Ks * ((1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ) ⊗ₖ
      Ks.hostObj.bo.bim.right (op x)) = Ks.hostObj.bo.bim.right (op x) * cutFlatMul Ks :=
    hostFlat_one_kron_right Ks.host laws x
  have hc := hostFlatCable_one_kron_right (Cr := Cr) x
  rw [e1, ← Matrix.mul_assoc, hm, Matrix.mul_assoc, hy b hb]
  calc Ks.hostObj.bo.bim.right (op x) * (cutFlatMul Ks * hostFlatCable Cr * (b ⊗ₖ vecCol y))
      = cutFlatMul Ks * ((1 : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ) ⊗ₖ
          Ks.hostObj.bo.bim.right (op x)) * hostFlatCable Cr * (b ⊗ₖ vecCol y) := by
        rw [hm]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [Matrix.mul_assoc (cutFlatMul Ks), ← hc]; simp only [Matrix.mul_assoc]

/-- **A vector of the crossed kernel is fixed by the flat loop projection** (Lemma 15.17): the projection onto the
crossed kernel commutes with the actions, so it is an endomorphism of the host, and it is crossed-central. -/
theorem loopFlat_fix_of_crossed (laws : Ks.host.FrobeniusLaws) {y : Matrix Ks.hostObj.bo.bim.ι Unit ℂ}
    (hy : ∀ b : Matrix Ks.hostObj.bo.bim.ι Unit ℂ, mat (BalObj.hom W.V.e) * b = b →
      cutFlatMul Ks * (b ⊗ₖ y) = cutFlatMul Ks * hostFlatCable Cr * (b ⊗ₖ y)) :
    mat (BalObj.hom W.whole.loopProjH) * y = y := by
  let S : Set (Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ) :=
    {M | ∃ x, M = Ks.hostObj.bo.bim.left x} ∪ {M | ∃ x, M = Ks.hostObj.bo.bim.right (op x)}
  have hS : ∀ M ∈ S, Mᴴ ∈ S := by
    rintro M (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact Or.inl ⟨star x, (Ks.hostObj.bo.bim.left_star x).symm⟩
    · exact Or.inr ⟨star x, (Ks.hostObj.bo.bim.right_star x).symm⟩
  have hN : ∀ M ∈ S, ∀ v ∈ W.crossedKer, M *ᵥ v ∈ W.crossedKer := by
    rintro M (⟨x, rfl⟩ | ⟨x, rfl⟩) v hv
    · exact W.crossedKer_left x hv
    · exact W.crossedKer_right laws x hv
  obtain ⟨P, hP1, hP2, hP3⟩ := exists_commuting_proj W.crossedKer S hS hN
  let f : Ks.hostObj ⟶ Ks.hostObj :=
    (⟨P, fun a => hP3 _ (Or.inl ⟨a, rfl⟩), fun b => hP3 _ (Or.inr ⟨b.unop, by rw [op_unop]⟩)⟩ :
      BimHom Ks.hostObj.bo.bim Ks.hostObj.bo.bim)
  have hE2 : mat (BalObj.hom W.V.e) * mat (BalObj.hom W.V.e) = mat (BalObj.hom W.V.e) :=
    congrArg (fun g => mat (BalObj.hom g)) W.vac_idem
  have key : cutFlatMul Ks * (mat (BalObj.hom W.V.e) ⊗ₖ P) =
      cutFlatMul Ks * hostFlatCable Cr * (mat (BalObj.hom W.V.e) ⊗ₖ P) := by
    have hcol : ∀ i j, (mat (BalObj.hom W.V.e) ⊗ₖ P) * kronSingle i j =
        (mat (BalObj.hom W.V.e) * vecCol (Pi.single i 1)) ⊗ₖ vecCol (P *ᵥ Pi.single j 1) := by
      intro i j
      rw [kronSingle, ← mul_kronecker_mul, mul_vecCol, mul_vecCol]
    apply ext_kronSingle
    intro i j
    have h1 := hP1 (Pi.single j 1) (mat (BalObj.hom W.V.e) * vecCol (Pi.single i 1))
      (by rw [← Matrix.mul_assoc, hE2])
    rw [← hcol] at h1
    refine (Matrix.mul_assoc _ _ _).trans (h1.trans ?_)
    simp only [Matrix.mul_assoc]
  have hcross : (W.V.e ⊗ₘ f) ≫ Ks.hostMul = (W.V.e ⊗ₘ f) ≫ Cr.hostCable ≫ Ks.hostMul := by
    apply BimHom.ext
    change mat (BalObj.hom Ks.hostMul) * ((Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ *
        (mat (BalObj.hom W.V.e) ⊗ₖ P) * Eb Ks.hostObj.bo Ks.hostObj.bo) =
      mat (BalObj.hom Ks.hostMul) * mat (BalObj.hom Cr.hostCable) * ((Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ *
        (mat (BalObj.hom W.V.e) ⊗ₖ P) * Eb Ks.hostObj.bo Ks.hostObj.bo)
    have key' : mat (BalObj.hom Ks.hostMul) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ * (mat (BalObj.hom W.V.e) ⊗ₖ P) =
        mat (BalObj.hom Ks.hostMul) * mat (BalObj.hom Cr.hostCable) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ *
          (mat (BalObj.hom W.V.e) ⊗ₖ P) := by
      have k : mat (BalObj.hom Ks.hostMul) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ * (mat (BalObj.hom W.V.e) ⊗ₖ P) =
          mat (BalObj.hom Ks.hostMul) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ * (Eb Ks.hostObj.bo Ks.hostObj.bo *
            mat (BalObj.hom Cr.hostCable) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ) * (mat (BalObj.hom W.V.e) ⊗ₖ P) :=
        key
      rw [k]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ (Eb Ks.hostObj.bo Ks.hostObj.bo), Eb_iso,
        Matrix.one_mul]
    simp only [← Matrix.mul_assoc]
    rw [key']
  have hfix := (W.bimodule_comp_loopProjH_eq_iff W.hostCut_id f (Category.comp_id f)).mpr hcross
  have hm : mat (BalObj.hom W.whole.loopProjH) * P = P := congrArg (fun g => mat (BalObj.hom g)) hfix
  have hyN : colVec y ∈ W.crossedKer := by
    intro b hb
    rw [vecCol_colVec]
    exact hy b hb
  have hPy : P * y = y := by
    rw [← vecCol_colVec y, mul_vecCol, hP2 _ hyN]
  rw [← hPy, ← Matrix.mul_assoc, hm]

end CutVacuumCentre

end Cut

end SymPlGH.Evaluation.Odd.Fine
