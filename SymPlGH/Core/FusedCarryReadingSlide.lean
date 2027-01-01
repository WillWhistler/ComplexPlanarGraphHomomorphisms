module

public import SymPlGH.Core.GradedRightCarryChart
public import SymPlGH.Core.ProbeCompressionFaithful
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Core.SuccessiveCarrierPassage
public import SymPlGH.Core.FiveRailExchangeLaws

/-!
# Sliding a reading through a fused carry passage

Section 14: the passage of a strand through a fused carry is the restriction,
to the balanced coordinates of the fusion, of the successive passage through a coarse carrier and a
second carrier on the fine coordinate. A reading of the coarse carrier that slides through the coarse
passage, taken constant along the fine coordinate and read through the fusion, slides through the
fused passage as soon as the all-ones covector of the fine coordinate is transparent for the second
passage. A rank-one block slides along an isometry whose range contains its vector or is orthogonal
to it, and the fused reading of phased class charts is a multiple of the reading of the fine chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

section Lift

variable {X C J : Type*}

/-- The reading of the coarse factor, constant along the fine coordinate. -/
def fusedFirstLift (M : Matrix X C ℂ) : Matrix X (C × J) ℂ :=
  Matrix.of fun x p => M x p.1

/-- Multiplication commutes with the fused first lift. -/
theorem mul_fusedFirstLift {Y : Type*} [Fintype X] (N : Matrix Y X ℂ) (M : Matrix X C ℂ) :
    N * fusedFirstLift (J := J) M = fusedFirstLift (N * M) := by
  ext y p
  simp only [fusedFirstLift, Matrix.mul_apply, Matrix.of_apply]

/-- The fused first lift is linear over `ℂ`. -/
theorem fusedFirstLift_smul (s : ℂ) (M : Matrix X C ℂ) :
    fusedFirstLift (J := J) (s • M) = s • fusedFirstLift M := by
  ext x p
  simp only [fusedFirstLift, Matrix.of_apply, Matrix.smul_apply]

end Lift

variable {C J I : Type*} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

omit [DecidableEq C] [DecidableEq J] in
/-- The lifted reading passes the second carrier unchanged when the all-ones covector of the fine
coordinate is transparent for it. -/
theorem fusedFirstLift_mul_successiveCarrierPassage {X : Type*} (M : Matrix X C ℂ)
    (A : Matrix (C × I) (I × C) ℂ) (B : Matrix (J × I) (I × J) ℂ)
    (transparent : ∀ v k (j' : J), ∑ j, passageBlock B v k j j' = if v = k then 1 else 0) (v y : I) :
    fusedFirstLift (J := J) M * passageBlock (successiveCarrierPassage A B) v y =
      fusedFirstLift (J := J) (M * passageBlock A v y) := by
  ext x ⟨c',j'⟩
  rw [passageBlock_successiveCarrierPassage, Matrix.mul_sum, Matrix.sum_apply]
  have term (h : I) : (fusedFirstLift (J := J) M * (passageBlock A h y ⊗ₖ passageBlock B v h)) x (c',j') =
      (M * passageBlock A h y) x c' * (if v = h then 1 else 0) := by
    rw [← transparent v h j', Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [fusedFirstLift, Matrix.of_apply, Matrix.kronecker_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [term, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [fusedFirstLift, Matrix.of_apply]

/-- The fusion adjoint carries each block of a unitary successive passage whose balanced
restriction is unitary. -/
theorem rightCarryPassage_fusion_slide (parent : J → C) (phase : J → ℂ)
    (unit : ∀ j, star (phase j) * phase j = 1)
    (P : Matrix ((C × J) × I) (I × (C × J)) ℂ) (pIso : Pᴴ * P = 1)
    (uIso : (rightCarryPassage parent phase P)ᴴ * rightCarryPassage parent phase P = 1) (v y : I) :
    passageBlock P v y * (rightCarryFusion parent phase)ᴴ =
      (rightCarryFusion parent phase)ᴴ * passageBlock (rightCarryPassage parent phase P) v y := by
  have iso : ((rightCarryFusion parent phase)ᴴ)ᴴ * (rightCarryFusion parent phase)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact rightCarryFusion_coisometry parent phase unit
  exact restrictProbePassage_block_slide_of_isometry _ iso P pIso uIso v y

/-- **A coarse reading slides through the fused passage** (Section 14): if the reading
`M` of the coarse carrier slides through the coarse passage `A`, the all-ones covector of the fine
coordinate is transparent for the second passage `B`, and both the successive passage and its
balanced restriction are unitary, then the lifted reading read through the fusion slides through
the fused passage. -/
theorem rightCarryPassage_reading_slide (parent : J → C) (phase : J → ℂ)
    (unit : ∀ j, star (phase j) * phase j = 1)
    (A : Matrix (C × I) (I × C) ℂ) (B : Matrix (J × I) (I × J) ℂ)
    (transparent : ∀ v k (j' : J), ∑ j, passageBlock B v k j j' = if v = k then 1 else 0)
    (pIso : (successiveCarrierPassage A B)ᴴ * successiveCarrierPassage A B = 1)
    (uIso : (rightCarryPassage parent phase (successiveCarrierPassage A B))ᴴ *
      rightCarryPassage parent phase (successiveCarrierPassage A B) = 1)
    {Y : Type*} [Fintype Y] [DecidableEq Y] (Q : Matrix (Y × I) (I × Y) ℂ) (M : Matrix Y C ℂ)
    (slide : ∀ v y, passageBlock Q v y * M = M * passageBlock A v y) (v y : I) :
    passageBlock Q v y * (fusedFirstLift (J := J) M * (rightCarryFusion parent phase)ᴴ) =
      (fusedFirstLift (J := J) M * (rightCarryFusion parent phase)ᴴ) *
        passageBlock (rightCarryPassage parent phase (successiveCarrierPassage A B)) v y := by
  symm
  calc (fusedFirstLift (J := J) M * (rightCarryFusion parent phase)ᴴ) *
        passageBlock (rightCarryPassage parent phase (successiveCarrierPassage A B)) v y =
      fusedFirstLift (J := J) M * ((rightCarryFusion parent phase)ᴴ *
        passageBlock (rightCarryPassage parent phase (successiveCarrierPassage A B)) v y) := Matrix.mul_assoc _ _ _
    _ = fusedFirstLift (J := J) M * (passageBlock (successiveCarrierPassage A B) v y *
        (rightCarryFusion parent phase)ᴴ) := by
      rw [rightCarryPassage_fusion_slide parent phase unit _ pIso uIso v y]
    _ = (fusedFirstLift (J := J) M * passageBlock (successiveCarrierPassage A B) v y) *
        (rightCarryFusion parent phase)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = fusedFirstLift (J := J) (passageBlock Q v y * M) * (rightCarryFusion parent phase)ᴴ := by
      rw [fusedFirstLift_mul_successiveCarrierPassage M A B transparent v y, slide v y]
    _ = passageBlock Q v y * (fusedFirstLift (J := J) M * (rightCarryFusion parent phase)ᴴ) := by
      rw [← mul_fusedFirstLift, Matrix.mul_assoc]

/-- A rank-one block slides along an isometry whose range contains its vector or is orthogonal
to it. -/
theorem vecMulVec_slide_of_support {Y Z : Type*} [Fintype Y] [Fintype Z] [DecidableEq Z]
    (K : Matrix Y Z ℂ) (iso : Kᴴ * K = 1) (σ : Y → ℂ)
    (support : (K * Kᴴ) *ᵥ σ = σ ∨ (K * Kᴴ) *ᵥ σ = 0) :
    vecMulVec σ (star σ) * K = K * (Kᴴ * vecMulVec σ (star σ) * K) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_vecMulVec]
  rcases support with fixed | killed
  · rw [fixed]
  · have dual : star σ ᵥ* K = 0 := by
      have back : Kᴴ *ᵥ σ = 0 := by
        calc Kᴴ *ᵥ σ = (Kᴴ * K) *ᵥ (Kᴴ *ᵥ σ) := by rw [iso, Matrix.one_mulVec]
          _ = Kᴴ *ᵥ ((K * Kᴴ) *ᵥ σ) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [killed, Matrix.mulVec_zero]
      have h := Matrix.star_mulVec Kᴴ σ
      rw [back, Matrix.conjTranspose_conjTranspose, star_zero] at h
      exact h.symm
    rw [killed, Matrix.vecMulVec_mul, dual]
    ext a b
    simp [Matrix.vecMulVec_apply]

/-- A slide transfers along a nonzero multiple of the reading. -/
theorem reading_slide_of_smul {Y Z : Type*} [Fintype Y] [Fintype Z]
    (Q : Matrix Y Y ℂ) (U : Matrix Z Z ℂ) (M : Matrix Y Z ℂ) (κ : ℂ) (live : κ ≠ 0)
    (slide : Q * (κ • M) = (κ • M) * U) : Q * M = M * U := by
  rw [Matrix.mul_smul, Matrix.smul_mul] at slide
  exact smul_right_injective _ live slide

omit [DecidableEq I] in
/-- **The fused reading of phased class charts** (Section 14): when the reading `D` against the fine
and the coarse phases depends only on the fine and the coarse class, the coarse chart read through
the fusion is a multiple of the fine chart. -/
theorem fusedFirstLift_phasedClassCharts {Y : Type*} (fine : I → J) (parent : J → C)
    (fineWidth coarseWidth : ℕ) (finePositive : 0 < fineWidth)
    (fineCount : ∀ j, (Finset.univ.filter fun x => fine x = j).card = fineWidth)
    (coarseCount : ∀ c, (Finset.univ.filter fun x => parent (fine x) = c).card = coarseWidth)
    (finePhase coarsePhase : I → ℂ) (transition : J → ℂ)
    (phaseRead : ∀ x, coarsePhase x = transition (fine x) * finePhase x)
    (transitionUnit : ∀ j, star (transition j) * transition j = 1)
    (D : Matrix Y I ℂ) (δ : Y → J → ℂ) (ε : Y → C → ℂ)
    (fineRead : ∀ x y, D x y * finePhase y = δ x (fine y))
    (coarseRead : ∀ x y, D x y * coarsePhase y = ε x (parent (fine y))) :
    fusedFirstLift (J := J) (D * phasedClassChart (parent ∘ fine) coarseWidth coarsePhase) *
        (rightCarryFusion parent transition)ᴴ =
      ((balancedCopyScale coarseWidth)⁻¹ * coarseWidth * ((balancedCopyScale fineWidth)⁻¹ * fineWidth)⁻¹) •
        (D * phasedClassChart fine fineWidth finePhase) := by
  have surjective (j : J) : ∃ y, fine y = j := by
    have pos : 0 < (Finset.univ.filter fun x => fine x = j).card := by rw [fineCount j]; exact finePositive
    obtain ⟨y, hy⟩ := Finset.card_pos.mp pos
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  have linked (x : Y) (j : J) : δ x j * transition j = ε x (parent j) := by
    obtain ⟨y, rfl⟩ := surjective j
    rw [← fineRead, ← coarseRead, phaseRead]
    ring
  have coarseEntry (x : Y) (c : C) :
      (D * phasedClassChart (parent ∘ fine) coarseWidth coarsePhase) x c =
        (balancedCopyScale coarseWidth)⁻¹ * coarseWidth * ε x c := by
    rw [Matrix.mul_apply]
    have term (y : I) : D x y * phasedClassChart (parent ∘ fine) coarseWidth coarsePhase y c =
        if parent (fine y) = c then (balancedCopyScale coarseWidth)⁻¹ * ε x c else 0 := by
      simp only [phasedClassChart, Matrix.of_apply, Function.comp_apply]
      split_ifs with h
      · rw [← h, ← coarseRead]
        ring
      · rw [mul_zero]
    rw [Finset.sum_congr rfl fun y _ => term y, ← Finset.sum_filter, Finset.sum_const, coarseCount,
      nsmul_eq_mul]
    ring
  have fineEntry (x : Y) (j : J) :
      (D * phasedClassChart fine fineWidth finePhase) x j =
        (balancedCopyScale fineWidth)⁻¹ * fineWidth * δ x j := by
    rw [Matrix.mul_apply]
    have term (y : I) : D x y * phasedClassChart fine fineWidth finePhase y j =
        if fine y = j then (balancedCopyScale fineWidth)⁻¹ * δ x j else 0 := by
      simp only [phasedClassChart, Matrix.of_apply]
      split_ifs with h
      · rw [← h, ← fineRead]
        ring
      · rw [mul_zero]
    rw [Finset.sum_congr rfl fun y _ => term y, ← Finset.sum_filter, Finset.sum_const, fineCount,
      nsmul_eq_mul]
    ring
  have fineScaleLive : (balancedCopyScale fineWidth)⁻¹ * (fineWidth : ℂ) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (balancedCopyScale_ne_zero _ finePositive))
      (Nat.cast_ne_zero.mpr finePositive.ne')
  have unitRight (j : J) : transition j * star (transition j) = 1 := by rw [mul_comm]; exact transitionUnit j
  have lifted (x : Y) (j : J) :
      (fusedFirstLift (J := J) (D * phasedClassChart (parent ∘ fine) coarseWidth coarsePhase) *
        (rightCarryFusion parent transition)ᴴ) x j = (balancedCopyScale coarseWidth)⁻¹ * coarseWidth * δ x j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (parent j, j)]
    · simp only [fusedFirstLift, Matrix.of_apply, Matrix.conjTranspose_apply, rightCarryFusion, ite_true,
        coarseEntry, ← linked x j]
      calc _ = (balancedCopyScale coarseWidth)⁻¹ * coarseWidth * δ x j * (transition j * star (transition j)) := by
            ring
        _ = _ := by rw [unitRight, mul_one]
    · intro p _ off
      simp only [Matrix.conjTranspose_apply, rightCarryFusion, Matrix.of_apply, off, ite_false, star_zero,
        mul_zero]
    · simp
  ext x j
  rw [lifted, Matrix.smul_apply, fineEntry, smul_eq_mul]
  calc (balancedCopyScale coarseWidth)⁻¹ * coarseWidth * δ x j =
      (balancedCopyScale coarseWidth)⁻¹ * coarseWidth *
        (((balancedCopyScale fineWidth)⁻¹ * fineWidth)⁻¹ * ((balancedCopyScale fineWidth)⁻¹ * fineWidth)) *
          δ x j := by rw [inv_mul_cancel₀ fineScaleLive, mul_one]
    _ = _ := by ring

/-- A passage with Hermitian blocks whose blocks fix the all-ones vector (its unit flips) also has
the all-ones covector transparent. -/
theorem passageBlock_rowTransparent_of_units {Q P : Type*} [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    (Cx : Matrix (Q × P) (P × Q) ℂ) (units : ProbeExchangeUnits Cx)
    (herm : ∀ a x, (passageBlock Cx a x).IsHermitian) (v k : P) (j' : Q) :
    ∑ j, passageBlock Cx v k j j' = if v = k then 1 else 0 := by
  have entry (j : Q) : passageBlock Cx v k j j' = star (passageBlock Cx v k j' j) := by
    have h := congrArg (fun M : Matrix Q Q ℂ => M j j') (herm v k)
    simpa only [Matrix.conjTranspose_apply] using h.symm
  rw [Finset.sum_congr rfl fun j _ => entry j, ← star_sum]
  have row : ∑ j, passageBlock Cx v k j' j = if v = k then 1 else 0 := units.second j' v k
  rw [row]
  split_ifs <;> simp

end SymPlGH.CopyPartition
