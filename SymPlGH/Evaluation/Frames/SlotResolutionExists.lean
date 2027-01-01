module

public import SymPlGH.Evaluation.Frames.SlotResolution

/-!
# Existence of the slot resolution of a code family (Lemma 13.27)

See Lemmas 13.19 and 13.27; the
resolution `π_g = m(I ⊗ α_g)` of `E = K ⊗ K` with `π_g π_h^* = [g = h] I` and
`∑_g π_g^* π_g = I`.

`CodeFamily.slotResolution_exists`: when every code has as many points as slots
(`full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)`), the regular range of the frame on
`sort` carries a `SlotResolution`. Its coordinates are orthonormal coordinates of the projection
`E = Λ Q` of the fused frame (the sort projection times the fused regular projection), read on
the sector; the laws are the compressed identities of Frames/ResolutionCore applied to the fused
frame product, its exchanges and the identity `fused_resolution_complete`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Equiv Finset
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- With as many slots as points in every sort, the fused code has as many points as slots. -/
theorem card_pt_of_full {N : ℕ} (sort : Fin N → σ)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) : Fintype.card F.Pt = N := by
  rw [Fintype.card_sigma]
  simp only [← full]
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (t := (univ : Finset σ))
    (f := sort) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at h
  exact h.symm

/-- The compressed coordinates of the frame on `sort` from coordinates of the fused projection. -/
theorem compMul_sectorMat {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ} (ιV : Matrix (Fin (n + 2) → F.Pt) (Fin k) ℂ)
    (hJι : F.sectorMat sort * ((F.sectorMat sort)ᴴ * ιV) = ιV) :
    F.compMul sort ((F.sectorMat sort)ᴴ * ιV) = cMul (F.fusedMul (n + 2)) ιV := by
  have hadj : ((F.sectorMat sort)ᴴ * ιV)ᴴ * (F.sectorMat sort)ᴴ = ιVᴴ := by
    rw [← conjTranspose_mul, hJι]
  rw [compMul, frameMul_eq_sectorMat, cMul]
  calc ((F.sectorMat sort)ᴴ * ιV)ᴴ * ((F.sectorMat sort)ᴴ * F.fusedMul (n + 2) *
        (F.sectorMat sort ⊗ₖ F.sectorMat sort)) * (((F.sectorMat sort)ᴴ * ιV) ⊗ₖ ((F.sectorMat sort)ᴴ * ιV))
      = (((F.sectorMat sort)ᴴ * ιV)ᴴ * (F.sectorMat sort)ᴴ) * F.fusedMul (n + 2) *
        ((F.sectorMat sort * ((F.sectorMat sort)ᴴ * ιV)) ⊗ₖ
          (F.sectorMat sort * ((F.sectorMat sort)ᴴ * ιV))) := by
        rw [mul_kronecker_mul (F.sectorMat sort) ((F.sectorMat sort)ᴴ * ιV)]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hadj, hJι]

/-- **The slot resolution on given coordinates** (Lemma 13.27): with as many slots of each sort as
points of its code, orthonormal coordinates `ιV` of the projection `Λ Q` of the fused frame give
the slot resolution with coordinates `Jᴴ ιV` on the sector. -/
def slotResolutionOfCoordinates {n : ℕ} (sort : Fin (n + 2) → σ)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) {k : ℕ}
    (ιV : Matrix (Fin (n + 2) → F.Pt) (Fin k) ℂ) (hiso : ιVᴴ * ιV = 1)
    (hrange : ιV * ιVᴴ = F.sortProjection sort * F.fQ n) : F.SlotResolution sort k := by
  have card : Fintype.card F.Pt = n + 2 := F.card_pt_of_full sort full
  set Λ := F.sortProjection sort with hΛ
  set Q := F.fQ n with hQ
  set E := Λ * Q with hE
  set J := F.sectorMat sort with hJ
  set m := F.fusedMul (n + 2) with hm
  set D := F.fD n with hD
  let ρ : SlotPerm (F.slotCount sort) →* Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ :=
    (F.fρ n).comp (slotPerm sort)
  have hρ : ∀ g, ρ g = F.fρ n (slotPerm sort g) := fun _ => rfl
  have hΛQ : Q * Λ = Λ * Q := F.fusedRegular_sortProjection n sort
  have Qadj : Qᴴ = Q := F.fused.regularProjection_adjoint () n
  have Qidem : Q * Q = Q := F.fused.regularProjection_idem () n
  have Λadj : Λᴴ = Λ := F.sortProjection_adjoint sort
  have Λidem : Λ * Λ = Λ := F.sortProjection_idem sort
  have Eadj : Eᴴ = E := by rw [hE, conjTranspose_mul, Qadj, Λadj, hΛQ]
  have Eidem : E * E = E := by
    rw [hE, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hΛQ, Matrix.mul_assoc, Qidem,
      ← Matrix.mul_assoc, Λidem]
  have hJJ : J * Jᴴ = Λ := F.sectorMat_range sort
  have hJiso : Jᴴ * J = 1 := F.sectorMat_iso sort
  have hΛι : Λ * ιV = ιV := by
    rw [← compress_E_iota hiso hrange, ← Matrix.mul_assoc, hE, ← Matrix.mul_assoc, Λidem]
  set ι := Jᴴ * ιV with hι
  have hJι : J * ι = ιV := by rw [hι, ← Matrix.mul_assoc, hJJ, hΛι]
  have hadj : ιᴴ * Jᴴ = ιVᴴ := by rw [← conjTranspose_mul, hJι]
  have hJΛ : Jᴴ * Λ = Jᴴ := by rw [← hJJ, ← Matrix.mul_assoc, hJiso, Matrix.one_mul]
  -- the laws of the fused frame
  have hmD : m = Dᴴ := F.fusedMul_eq_fD n
  have special : m * mᴴ = 1 := by rw [hmD, conjTranspose_conjTranspose]; exact F.fD_iso n
  have DE : (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) * D = D * E := by
    rw [hE, show (Λ * Q) ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) =
      (Λ ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) *
        (Q ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) by
      rw [← mul_kronecker_mul, Matrix.one_mul], Matrix.mul_assoc, F.fD_regular n,
      ← Matrix.mul_assoc, F.fD_sector n sort, Matrix.mul_assoc]
  have DE' : ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ E) * D = D * E := by
    rw [hE, show (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ (Λ * Q) =
      ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ Λ) *
        ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ Q) by
      rw [← mul_kronecker_mul, Matrix.one_mul], Matrix.mul_assoc, F.fD_regular' n,
      ← Matrix.mul_assoc, F.fD_sector' n sort, Matrix.mul_assoc]
  have centralL : m * (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) = E * m := by
    have h := congrArg conjTranspose DE
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Eadj]
      at h
    rw [hmD, h]
  have centralR : m * ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ E) = E * m := by
    have h := congrArg conjTranspose DE'
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Eadj]
      at h
    rw [hmD, h]
  have hom : ∀ g, m * (ρ g ⊗ₖ ρ g) = ρ g * m := fun g => F.fusedMul_exchange n (slotPerm sort g)
  have comm : ∀ g, ρ g * E = E * ρ g := by
    intro g
    have hl : F.fρ n (slotPerm sort g) * Λ = Λ * F.fρ n (slotPerm sort g) := by
      rw [hΛ, F.fusedExchange_sortProjection n (slotPerm sort g) sort]
      congr 2
      funext i
      rw [← map_inv, sort_slotPerm sort]
    have hq : F.fρ n (slotPerm sort g) * Q = Q * F.fρ n (slotPerm sort g) :=
      physicalDistinctTupleProjection_commute F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
        F.fR_natural (slotPerm sort g)
    rw [hρ, hE, ← Matrix.mul_assoc, hl, Matrix.mul_assoc, hq, ← Matrix.mul_assoc]
  have unitary : ∀ g, ρ g * (ρ g)ᴴ = 1 := fun g => F.fusedExchange_unitary n (slotPerm sort g)
  have unit : ∀ g, ρ g *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := fun g =>
    F.fusedExchange_unit n (slotPerm sort g)
  have complete : ∑ g, ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ ρ g)ᴴ *
      (mᴴ * E * m) * ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ ρ g) * (E ⊗ₖ E) =
      E ⊗ₖ E := by
    rw [hmD, conjTranspose_conjTranspose]
    exact F.fused_resolution_complete card sort
  -- the compressed objects
  have hcm : F.compMul sort ι = cMul m ιV := F.compMul_sectorMat sort ιV hJι
  have hcu : F.compUnit sort ι = ιVᴴ *ᵥ (fun _ => (1 : ℂ)) := by
    rw [compUnit, ← F.sectorMat_unit sort, mulVec_mulVec, hadj]
  have hpi : ∀ g, F.compPi sort ι (cAlpha ρ ιV) g = cPi m ρ ιV g := by
    intro g
    ext i ⟨a, b⟩
    simp only [compPi, cPi, of_apply, hcm, Matrix.mul_apply, kronecker_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    symm
    rw [sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have gram : ∀ g, cPi m ρ ιV g * (cPi m ρ ιV g)ᴴ = 1 := fun g =>
    compressed_pi_gram hiso hrange comm unitary special centralL centralR g
  have compl : ∑ g, (cPi m ρ ιV g)ᴴ * cPi m ρ ιV g = 1 :=
    compressed_pi_complete hiso hrange comm complete
  exact {
    ι := ι
    iso := by rw [hι, ← Matrix.mul_assoc, hadj, hiso]
    range := by
      rw [regularProjectionOn, hι, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc ιV, hrange, hE, Matrix.mul_assoc Λ Q J,
        ← Matrix.mul_assoc Jᴴ Λ, hJΛ, ← Matrix.mul_assoc]
      rfl
    α := cAlpha ρ ιV
    α_def := fun g => by
      rw [slotExchange, cAlpha, hρ]
      calc ιVᴴ * F.fρ n (slotPerm sort g) * ιV =
          (ιᴴ * Jᴴ) * F.fρ n (slotPerm sort g) * (J * ι) := by rw [hadj, hJι]
        _ = _ := by simp only [Matrix.mul_assoc]; rfl
    α_one := compressed_alpha_one hiso hrange
    α_mul := compressed_alpha_mul hiso hrange comm
    α_unitary := compressed_alpha_unitary hiso hrange comm unitary
    α_mul_hom := fun g i a b => by
      have h := congrFun (congrFun (compressed_alpha_mul_hom hiso hrange comm centralL hom g) i) (a, b)
      rw [hcm]
      simpa only [Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type, Matrix.mul_assoc,
        mul_assoc] using h
    α_unit := fun g => by rw [hcu]; exact compressed_alpha_unit hiso hrange comm unit g
    pi_orth := fun g h => by rw [hpi, hpi]; exact pi_orth_of_complete _ gram compl g h
    pi_complete := by simp only [hpi]; exact compl }

/-- The coordinates of the slot resolution built from orthonormal coordinates `ιV` are those
    coordinates. -/
theorem slotResolutionOfCoordinates_ι {n : ℕ} (sort : Fin (n + 2) → σ)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) {k : ℕ}
    (ιV : Matrix (Fin (n + 2) → F.Pt) (Fin k) ℂ) (hiso : ιVᴴ * ιV = 1)
    (hrange : ιV * ιVᴴ = F.sortProjection sort * F.fQ n) :
    (F.slotResolutionOfCoordinates sort full ιV hiso hrange).ι = (F.sectorMat sort)ᴴ * ιV := rfl

/-- The projection `Λ Q` of the fused frame on the sector of `sort` is a Hermitian idempotent. -/
theorem sortRegular_herm_idem {n : ℕ} (sort : Fin (n + 2) → σ) :
    (F.sortProjection sort * F.fQ n) * (F.sortProjection sort * F.fQ n) =
        F.sortProjection sort * F.fQ n ∧
      (F.sortProjection sort * F.fQ n)ᴴ = F.sortProjection sort * F.fQ n := by
  have hΛQ : F.fQ n * F.sortProjection sort = F.sortProjection sort * F.fQ n :=
    F.fusedRegular_sortProjection n sort
  have Qidem : F.fQ n * F.fQ n = F.fQ n := F.fused.regularProjection_idem () n
  have Qadj : (F.fQ n)ᴴ = F.fQ n := F.fused.regularProjection_adjoint () n
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F.fQ n), hΛQ, Matrix.mul_assoc, Qidem,
      ← Matrix.mul_assoc, F.sortProjection_idem sort]
  · rw [conjTranspose_mul, Qadj, F.sortProjection_adjoint sort, hΛQ]

/-- **(Lemma 13.27) for a code family**: with as many slots of each sort as points of its code, the
regular range of the frame carries the slot resolution. -/
theorem slotResolution_exists {n : ℕ} (sort : Fin (n + 2) → σ)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    ∃ k, Nonempty (F.SlotResolution sort k) := by
  obtain ⟨Eidem, Eadj⟩ := F.sortRegular_herm_idem sort
  obtain ⟨k, ιV, hiso, hrange⟩ := hermitianProjection_coordinates _ Eidem Eadj
  exact ⟨k, ⟨F.slotResolutionOfCoordinates sort full ιV hiso hrange⟩⟩

end SymPlGH.Evaluation.Frames.CodeFamily
