module

public import SymPlGH.Paper.Section15CentreBundleFirstCount
public import SymPlGH.Paper.Section15LoopsSwapProj

@[expose] public section

/-!
# Section 15.12, Step 4: the star `x ↦ V x̄` keeps the centre, and the Frobenius form of the centre

The cup `V = m* 𝟙` of the doubled wire `𝖢 = F_R F_L` is symmetric for the centre projection `Z = Q Λ`:
`Z V = V Zᵀ` (`centreProj_cupV_comm`), so the star `x ↦ V x̄` keeps the centre. At a fine cut this is the symmetry
`(Z ⊗ 1) m^* 𝟙 = (1 ⊗ Z) m^* 𝟙` of the cup of the vacuum (Lemma 15.17), read in the coordinates of `𝖢`.

The same holds for the projection `Λ` of the loops, on either doubled wire: `Λ V = V Λᵀ` (`loopProj_cupV_comm`), the
star `x ↦ V x̄` keeps the loops. For `𝖢 = F_R F_L` this is the symmetry `η m^* (Λ ⊗ 1) = η m^* (1 ⊗ Λ)` of the host
cup (Lemma 15.17) opened at a fine cut; for the other order of the letters it is carried along the exchange `U` of
the letters, `V_F = U V_T Uᵀ` (`loopCupV_false_eq`).

The Frobenius form `ε(x ⊗ y) = 𝟙^* m (x ⊗ y)` of the doubled wire is `xᵀ V̄ y` (`loopOnes_mul_kron_apply`); hence
for `x` in the centre, `ε(x ⊗ Z y) = ε(x ⊗ y)` (`centre_frobForm`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The cup of the doubled wire is symmetric for the centre projection**: `Z V = V Zᵀ`, `Z = Q Λ`. -/
theorem centreProj_cupV_comm :
    centreProj d true * loopCupV d true = loopCupV d true * (centreProj d true)ᵀ := by
  obtain ⟨c⟩ := SymPlGH.Evaluation.Odd.Fine.FineCut.nonempty d
  set J := (hMul c)ᴴ * onesCol' (FineCodeData.HostLabel S T) with hJ
  set E := hVac c
  set Zc := Section15.FineCut.natZ c
  have hZE : Zc * E = Zc := Section15.FineCut.natZ_natE c
  have hEZ : E * Zc = Zc := Section15.FineCut.natE_natZ c
  have hS := cup_natZ_symm c
  rw [hUnit_eq_ones c] at hS
  have hvc : (E ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) * J =
      ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ E) * J := cup_vac_comm c
  have hK : (E ⊗ₖ E) * J = (E ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) * J := by
    have e1 : E ⊗ₖ E = (E ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
        ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ E) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [e1, Matrix.mul_assoc, ← hvc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hVac_idem c, Matrix.one_mul]
  have hK' : (E ⊗ₖ E) * J = ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ E) * J :=
    hK.trans hvc
  have hL : (Zc ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) * ((E ⊗ₖ E) * J) =
      (Zc ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) * J := by
    rw [hK, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hZE, Matrix.one_mul]
  have hR : ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ Zc) * ((E ⊗ₖ E) * J) =
      ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ Zc) * J := by
    rw [hK', ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hZE, Matrix.one_mul]
  have h := hL.symm.trans (hS.trans hR)
  have hZ : ∀ x y, centreProj d true x y = Zc (hostEquiv d x) (hostEquiv d y) := by
    intro x y
    rw [centreProj_eq_cutNatZ c]
    rfl
  ext x y
  have e := congrFun (congrFun h (hostEquiv d x, hostEquiv d y)) ()
  rw [kronOne_mul_entry, oneKron_mul_entry_apply] at e
  have hc : ∀ r t, J (r, t) () = loopCupV d true ((hostEquiv d).symm r) ((hostEquiv d).symm t) :=
    fun r t => cupCol_apply c r t ()
  simp only [hc, Equiv.symm_apply_apply] at e
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hZ]
  calc ∑ w, Zc (hostEquiv d x) (hostEquiv d w) * loopCupV d true w y
      = ∑ a, Zc (hostEquiv d x) a * loopCupV d true ((hostEquiv d).symm a) y :=
        Fintype.sum_equiv (hostEquiv d) _ _ fun w => by rw [Equiv.symm_apply_apply]
    _ = ∑ b, Zc (hostEquiv d y) b * loopCupV d true x ((hostEquiv d).symm b) := e
    _ = ∑ w, loopCupV d true x w * Zc (hostEquiv d y) (hostEquiv d w) :=
        (Fintype.sum_equiv (hostEquiv d) _ _ fun w => by rw [Equiv.symm_apply_apply, mul_comm]).symm

/-- The conjugate `V̄` of the cup: the matrix of the Frobenius form `ε = 𝟙^* m`. -/
abbrev loopCupBar (b : Bool) : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ :=
  (loopCupV d b).map (starRingEnd ℂ)

theorem loopMul_sum_eq_cupBar (b : Bool) (y₁ y₂ : stringWire d (loopWord b)) :
    ∑ z, loopMul d b z (y₁, y₂) = loopCupBar d b y₁ y₂ := by
  show _ = starRingEnd ℂ (loopCupV d b y₁ y₂)
  rw [← loopMul_adj_ones, starRingEnd_apply, star_sum]
  simp only [star_star]

/-- **The Frobenius form of the doubled wire is `xᵀ V̄ y`**: `𝟙^* m (x ⊗ y) = xᵀ V̄ y`. -/
theorem loopOnes_mul_kron_apply (b : Bool) {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix (stringWire d (loopWord b)) I ℂ) (B : Matrix (stringWire d (loopWord b)) J ℂ) (i : I) (j : J) :
    ((loopOnes d b)ᴴ * loopMul d b * (A ⊗ₖ B)) () (i, j) = (Aᵀ * loopCupBar d b * B) i j := by
  have h1 : ∀ p₁ p₂, ((loopOnes d b)ᴴ * loopMul d b) () (p₁, p₂) = loopCupBar d b p₁ p₂ := by
    intro p₁ p₂
    rw [← loopMul_sum_eq_cupBar, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, loopOnes, Matrix.of_apply, star_one, one_mul]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [h1, Matrix.kroneckerMap_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₁ _ => ?_
  ring

/-- `Zᵀ V̄ = V̄ Z`: the conjugate of `Z V = V Zᵀ`, `Z` being self-adjoint. -/
theorem centreProj_cupBar_comm :
    (centreProj d true)ᵀ * loopCupBar d true = loopCupBar d true * centreProj d true := by
  have h := congrArg (fun A => A.map (starRingEnd ℂ)) (centreProj_cupV_comm d)
  simp only [Matrix.map_mul] at h
  have hZ : (centreProj d true).map (starRingEnd ℂ) = (centreProj d true)ᵀ := by
    conv_rhs => rw [← (centreProj_spec d true).1]
    ext x y
    simp [Matrix.conjTranspose_apply]
  have hZt : (centreProj d true)ᵀ.map (starRingEnd ℂ) = centreProj d true := by
    conv_rhs => rw [← (centreProj_spec d true).1]
    ext x y
    simp [Matrix.conjTranspose_apply]
  rw [hZ, hZt] at h
  exact h

/-- **The Frobenius form of the doubled wire is symmetric for the centre projection**: for `x` in the centre,
`ε(x ⊗ Z y) = ε(x ⊗ y)`. -/
theorem centre_frobForm {I J : Type} [Fintype I] [Fintype J] (A : Matrix (stringWire d (loopWord true)) I ℂ)
    (B : Matrix (stringWire d (loopWord true)) J ℂ) (hA : centreProj d true * A = A) :
    (loopOnes d true)ᴴ * loopMul d true * (A ⊗ₖ (centreProj d true * B)) =
      (loopOnes d true)ᴴ * loopMul d true * (A ⊗ₖ B) := by
  ext u ⟨i, j⟩
  rw [loopOnes_mul_kron_apply, loopOnes_mul_kron_apply]
  have key : Aᵀ * loopCupBar d true * (centreProj d true * B) = Aᵀ * loopCupBar d true * B :=
    calc Aᵀ * loopCupBar d true * (centreProj d true * B)
        = Aᵀ * (loopCupBar d true * centreProj d true) * B := by simp only [Matrix.mul_assoc]
      _ = (centreProj d true * A)ᵀ * loopCupBar d true * B := by
          rw [← centreProj_cupBar_comm, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Aᵀ * loopCupBar d true * B := by rw [hA]
  rw [key]

/-! ### The star keeps the loops -/

/-- **The host cup is symmetric for the loop projection**, on the carriers of a fine cut:
`(Λ ⊗ 1) m^* η = (1 ⊗ Λ) m^* η`. -/
theorem hLoop_cup_symm (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) :
    (hLoop c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
        ((hMul c)ᴴ * hUnit c) =
      ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ hLoop c) *
        ((hMul c)ᴴ * hUnit c) := by
  have hc := c.opens_hostUnit.comp c.opens_hostMul.adjoint
  have h := Opens.eq c.r_pos (hc.comp (c.opens_loop.whiskerRight _)) (hc.comp (c.opens_loop.whiskerLeft _))
    c.vacuum.cup_loopProjH_symm
  exact congrArg PassedCarrier.mat h

/-- **The star keeps the loops of `𝖢 = F_R F_L`**: `Λ V = V Λᵀ`. -/
theorem loopProj_cupV_comm_true :
    loopProj d true * loopCupV d true = loopCupV d true * (loopProj d true)ᵀ := by
  obtain ⟨c⟩ := SymPlGH.Evaluation.Odd.Fine.FineCut.nonempty d
  have h := hLoop_cup_symm d c
  rw [hUnit_eq_ones c] at h
  have hL : ∀ x y, loopProj d true x y = hLoop c (hostEquiv d x) (hostEquiv d y) := by
    intro x y
    rw [loopProj_eq_cLoop c]
    rfl
  ext x y
  have e := congrFun (congrFun h (hostEquiv d x, hostEquiv d y)) ()
  rw [kronOne_mul_entry, oneKron_mul_entry_apply] at e
  have hc : ∀ r t, ((hMul c)ᴴ * onesCol' (FineCodeData.HostLabel S T)) (r, t) () =
      loopCupV d true ((hostEquiv d).symm r) ((hostEquiv d).symm t) :=
    fun r t => cupCol_apply c r t ()
  simp only [hc, Equiv.symm_apply_apply] at e
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hL]
  calc ∑ w, hLoop c (hostEquiv d x) (hostEquiv d w) * loopCupV d true w y
      = ∑ a, hLoop c (hostEquiv d x) a * loopCupV d true ((hostEquiv d).symm a) y :=
        Fintype.sum_equiv (hostEquiv d) _ _ fun w => by rw [Equiv.symm_apply_apply]
    _ = ∑ b, hLoop c (hostEquiv d y) b * loopCupV d true x ((hostEquiv d).symm b) := e
    _ = ∑ w, loopCupV d true x w * hLoop c (hostEquiv d y) (hostEquiv d w) :=
        (Fintype.sum_equiv (hostEquiv d) _ _ fun w => by rw [Equiv.symm_apply_apply, mul_comm]).symm

/-- The cup `V` as the column `m^* 𝟙`. -/
theorem loopCupV_col (b : Bool) (y₁ y₂ : stringWire d (loopWord b)) :
    ((loopMul d b)ᴴ * loopOnes d b) (y₁, y₂) () = loopCupV d b y₁ y₂ := by
  rw [← loopMul_adj_ones, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, loopOnes, Matrix.of_apply, mul_one]

/-- **The cup is carried along the exchange of the letters**: `V_F = U V_T Uᵀ`. -/
theorem loopCupV_false_eq : loopCupV d false = loopSwap d * loopCupV d true * (loopSwap d)ᵀ := by
  set U := loopSwap d
  have hUU : (U ⊗ₖ U) * (U ⊗ₖ U)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, loopSwap_coiso, Matrix.one_kronecker_one]
  have hm : loopMul d false = U * loopMul d true * (U ⊗ₖ U)ᴴ := by
    rw [loopSwap_mul, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hcol : (loopMul d false)ᴴ * loopOnes d false = (U ⊗ₖ U) * ((loopMul d true)ᴴ * loopOnes d true) := by
    rw [hm, ← loopSwap_loopOnes, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc (U ⊗ₖ U) * ((loopMul d true)ᴴ * Uᴴ) * (U * loopOnes d true)
        = (U ⊗ₖ U) * (loopMul d true)ᴴ * (Uᴴ * U) * loopOnes d true := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [loopSwap_iso, Matrix.mul_one, Matrix.mul_assoc]
  ext p₁ p₂
  have e := congrFun (congrFun hcol (p₁, p₂)) ()
  rw [loopCupV_col, Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [Matrix.kroneckerMap_apply, loopCupV_col] at e
  rw [e]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **The star `x ↦ V x̄` keeps the loops**: `Λ V = V Λᵀ`, on either doubled wire. -/
theorem loopProj_cupV_comm (b : Bool) : loopProj d b * loopCupV d b = loopCupV d b * (loopProj d b)ᵀ := by
  cases b
  · set U := loopSwap d
    have hT := loopProj_cupV_comm_true d
    have hUt : Uᵀ * (Uᴴ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, loopSwap_iso, Matrix.transpose_one]
    rw [loopSwap_loopProj, loopCupV_false_eq]
    calc U * loopProj d true * Uᴴ * (U * loopCupV d true * Uᵀ)
        = U * loopProj d true * (Uᴴ * U) * loopCupV d true * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (loopProj d true * loopCupV d true) * Uᵀ := by
          rw [loopSwap_iso, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * loopCupV d true * (Uᵀ * (Uᴴ)ᵀ) * (loopProj d true)ᵀ * Uᵀ := by
          rw [hT, hUt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * loopCupV d true * Uᵀ * (U * loopProj d true * Uᴴ)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · exact loopProj_cupV_comm_true d

end SymPlGH.Paper.Section15Steps
