module

public import SymPlGH.Paper.Section14StepsWeightReadoutLaw
public import SymPlGH.Paper.Section14StepsDisplacementTypeRight

@[expose] public section

attribute [local simp] Function.swap

/-!
# (W4) for the readout of a weight of the left side (Section 14.6, Lemma 14.19)

For a weight of the left side the string is `𝕏_f = 𝕎^{(1)} 𝕎^{(-1)} ⋯ 𝕎^{(3-2k)} 𝕄̂` (`chainL Q 1 k top`), with
`𝕄̂` a displacement wire of the right side, and the readout is
`k_f = t^{k/2} (Sχ_1) ⋯ (Sχ_k) · J^* X` (`chainFormL Q (phiL Q) (psiJ J) 1 k`).

* `slide_join'` : the second identity of (14.rectprod) for strings;
* `Rsq_slide` : `P'^{(e,e-2)}_{ŷy} T = T R^{(e)}_{ŷy}` with `T = S e^{(-1)}`, the factors of `k_f` on `𝕎^{(e)}`;
* `chainL_slide`, `chainL_absorbs`, `kfL_isReadoutL` : (W4) for `k_f`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWireSystem

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsOtherPassage

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl]
  {C : Matrix ι ι ℂ} (Q : SquareClasses C Cl)

omit [DecidableEq Cl] in
/-- **The right colour slides past a product of forms on a string** (the second identity of (14.rectprod)): if it slides past the forms
`u` on `𝕏₁` with the exponents `a₁, b` and past `v` on `𝕏₂` with `b, a₂`, it slides past the entrywise products
`u ⊙ v` on `𝕏₁ 𝕏₂` with `a₁, a₂`. -/
theorem slide_join' [Nonempty ι] {X₁ X₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    {a₁ a₂ b : ℤ} (hb : (pw C b).IsHadamard) (u : ι → X₁ → ℂ) (v : ι → X₂ → ℂ)
    (L₁ : ι → ι → Matrix X₁ X₁ ℂ) (L₂ : ι → ι → Matrix X₂ X₂ ℂ)
    (h₁ : ∀ z x, Pab' C a₁ b z x * Matrix.of u = Matrix.of u * L₁ z x)
    (h₂ : ∀ z x, Pab' C b a₂ z x * Matrix.of v = Matrix.of v * L₂ z x) (z x : ι) :
    Pab' C a₁ a₂ z x * Matrix.of (fun y (p : X₁ × X₂) => u y p.1 * v y p.2) =
      Matrix.of (fun y (p : X₁ × X₂) => u y p.1 * v y p.2) * stringPass L₁ L₂ z x := by
  ext y ⟨μ, ζ⟩
  have col : ∀ (M : Matrix ι ι ℂ) (F : ι → X₁ × X₂ → ℂ) (q : X₁ × X₂),
      (M * Matrix.of F) y q = (M *ᵥ fun y' => F y' q) y := fun M F q => by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [col]
  have e := Pab'_rectprod (a := a₁) (e := a₂) hb z x (fun y' => u y' μ) (fun y' => v y' ζ)
  have e' : (Pab' C a₁ a₂ z x *ᵥ fun y' => u y' μ * v y' ζ) = ∑ x', (Pab' C a₁ b x' x *ᵥ fun y' => u y' μ) *
      (Pab' C b a₂ z x' *ᵥ fun y' => v y' ζ) := e
  rw [e']
  have c1 : ∀ x', (Pab' C a₁ b x' x *ᵥ fun y' => u y' μ) = fun y' => ∑ μ', u y' μ' * L₁ x' x μ' μ := fun x' => by
    funext y'
    have := congrFun (congrFun (h₁ x' x) y') μ
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  have c2 : ∀ x', (Pab' C b a₂ z x' *ᵥ fun y' => v y' ζ) = fun y' => ∑ ζ', v y' ζ' * L₂ z x' ζ' ζ := fun x' => by
    funext y'
    have := congrFun (congrFun (h₂ z x') y') ζ
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  simp only [c1, c2]
  simp only [Finset.sum_apply, Pi.mul_apply, Matrix.mul_apply, Matrix.of_apply, stringPass, Matrix.sum_apply,
    kronecker_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  calc ∑ x', ∑ ζ', ∑ μ', u y μ' * L₁ x' x μ' μ * (v y ζ' * L₂ z x' ζ' ζ)
      = ∑ x', ∑ μ', ∑ ζ', u y μ' * L₁ x' x μ' μ * (v y ζ' * L₂ z x' ζ' ζ) :=
        Finset.sum_congr rfl fun x' _ => Finset.sum_comm
    _ = ∑ μ', ∑ x', ∑ ζ', u y μ' * L₁ x' x μ' μ * (v y ζ' * L₂ z x' ζ' ζ) := Finset.sum_comm
    _ = ∑ μ', ∑ ζ', ∑ x', u y μ' * L₁ x' x μ' μ * (v y ζ' * L₂ z x' ζ' ζ) :=
        Finset.sum_congr rfl fun μ' _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun μ' _ => Finset.sum_congr rfl fun ζ' _ =>
        Finset.sum_congr rfl fun x' _ => by ring

theorem Pp_eq_Pab' (a b : ℤ) (yh y : ι) : Pp C a b yh y = Pab' C a b yh y := by
  ext z z'
  simp [Pp, Pab', rankOne, sig, sigma, vecMulVec_apply, mul_assoc]

theorem of_phiL : Matrix.of (phiL Q) = Q.st • Q.T := by
  ext x J; simp [phiL]

theorem Rsq_slide [Nonempty ι] (e : ℤ) (yh y : ι)
    (hcomm : Q.T * Q.Tᴴ * Pab' C e (e - 2) yh y = Pab' C e (e - 2) yh y * (Q.T * Q.Tᴴ)) :
    Pab' C e (e - 2) yh y * Matrix.of (phiL Q) = Matrix.of (phiL Q) * Q.Rsq e yh y := by
  rw [of_phiL, Matrix.mul_smul, Matrix.smul_mul, SquareClasses.Rsq]
  congr 1
  rw [show Q.T * (Q.Tᴴ * Pab' C e (e - 2) yh y * Q.T) = Q.T * Q.Tᴴ * Pab' C e (e - 2) yh y * Q.T by
    simp only [Matrix.mul_assoc], hcomm, Matrix.mul_assoc, Matrix.mul_assoc, Q.T_iso, Matrix.mul_one]

/-- **The right colour slides past the readout of a weight of the left side.** -/
theorem chainL_slide [Nonempty ι] {top : WireType ι} (ψ : ι → top.X → ℂ) :
    ∀ (k : ℕ) (e : ℤ), (∀ i < k, (pw C (e - 2 * i - 2)).IsHadamard ∧ ∀ yh y,
        Q.T * Q.Tᴴ * Pab' C (e - 2 * i) (e - 2 * i - 2) yh y =
          Pab' C (e - 2 * i) (e - 2 * i - 2) yh y * (Q.T * Q.Tᴴ)) →
      (∀ yh y, Pab' C (e - 2 * k) 1 yh y * Matrix.of ψ = Matrix.of ψ * top.R yh y) →
      ∀ yh y, Pab' C e 1 yh y * Matrix.of (chainFormL Q (phiL Q) ψ e k) =
        Matrix.of (chainFormL Q (phiL Q) ψ e k) * (chainL Q e k top).R yh y
  | 0, e, _, htop => by
    intro yh y
    have := htop yh y
    simp only [Nat.cast_zero, mul_zero, sub_zero] at this
    exact this
  | k + 1, e, hW, htop => by
    intro yh y
    have hW0 := hW 0 (Nat.succ_pos k)
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hW0
    have ih := chainL_slide ψ k (e - 2) (fun i hi => by
        have := hW (i + 1) (Nat.succ_lt_succ hi)
        rw [show e - 2 - 2 * (i : ℤ) = e - 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring]
        exact this)
      (fun yh y => by
        rw [show e - 2 - 2 * (k : ℤ) = e - 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring]
        exact htop yh y)
    exact slide_join' hW0.1 (phiL Q) (chainFormL Q (phiL Q) ψ (e - 2) k) (Q.Rsq e) _
      (fun yh y => Rsq_slide Q e yh y (hW0.2 yh y)) ih yh y

/-- **`k_f` absorbs the left colour**: its factors are given by the vectors `p_x`, matched at `x` for every
`𝕎^{(e)}`, and by forms that absorb on the top. -/
theorem chainL_absorbs {top : WireType ι} (ψ : ι → top.X → ℂ) :
    ∀ (k : ℕ) (e : ℤ), (∀ i < k, PassageArray (Q.Lsq (e - 2 * i)) ∧ ∀ x, Matched (Q.Lsq (e - 2 * i)) (Q.pv x) x) →
      (phiL Q = fun x => star (Q.pv x)) → Absorbs top.L ψ →
      Absorbs (chainL Q e k top).L (chainFormL Q (phiL Q) ψ e k)
  | 0, e, _, _, htop => htop
  | k + 1, e, hW, hp, htop => by
    have h0 := hW 0 (Nat.succ_pos k)
    simp only [Nat.cast_zero, mul_zero, sub_zero] at h0
    have ih := chainL_absorbs ψ k (e - 2) (fun i hi => by
      have := hW (i + 1) (Nat.succ_lt_succ hi)
      rw [show e - 2 - 2 * (i : ℤ) = e - 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring]
      exact this) hp htop
    have a0 : Absorbs (Q.Lsq e) (phiL Q) := by rw [hp]; exact absorbs_of_matched h0.1 Q.pv h0.2
    exact absorbs_join a0 ih

theorem phiL_eq_star_pv : phiL Q = fun x => star (Q.pv x) := by
  funext x μ
  simp only [phiL, SquareClasses.pv, SquareClasses.T, Pi.star_apply, Pi.smul_apply, smul_eq_mul, mulVec,
    dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    star_mul', Q.star_st]
  congr 1
  rw [← conjTranspose_mul, conjTranspose_apply, star_star]

variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-- **(W4) for `k_f`, left side.** -/
theorem kfL_isReadoutL [Nonempty ι] (k : ℕ)
    (hW : ∀ i < k, (pw C (1 - 2 * i - 2)).IsHadamard ∧ ∀ yh y,
      Q.T * Q.Tᴴ * Pab' C (1 - 2 * i) (1 - 2 * i - 2) yh y =
        Pab' C (1 - 2 * i) (1 - 2 * i - 2) yh y * (Q.T * Q.Tᴴ))
    (hp : ∀ i < k, PassageArray (Q.Lsq (1 - 2 * i)) ∧ ∀ x, Matched (Q.Lsq (1 - 2 * i)) (Q.pv x) x)
    (M : DisplacementWire A) (u u' : ℤ) (hu : (pw Cᵀ u).IsHadamard) (hu' : (pw Cᵀ u').IsHadamard)
    (hmem : ∀ yh y g, kap Cᵀ u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)))
    (J : Matrix (Fin r) ι ℂ) (PY : Matrix ι ι ℂ) (hPH : PYᴴ = PY) (hPI : PY * PY = PY) (hJ : Jᴴ * J = PY)
    (hP'H : ∀ yh y, (Pab' C (1 - 2 * k) 1 yh y)ᴴ = Pab' C (1 - 2 * k) 1 yh y)
    (hcomm : ∀ yh y, PY * Pab' C (1 - 2 * k) 1 yh y = Pab' C (1 - 2 * k) 1 yh y * PY)
    (hleft : ∀ yh y, StepsDisplacement.pass M yh y * J = J * (PY * Pab' C (1 - 2 * k) 1 yh y * PY))
    (hmatch : ∀ x, Matched (compression M Cᵀ u u') (J *ᵥ (PY *ᵥ Pi.single x 1)) x) :
    IsReadoutL C (chainL Q 1 k (dispTypeR M C u u')) (chainFormL Q (phiL Q) (psiJ J) 1 k) := by
  have hJP := SymPlGH.Paper.StepsCompression.J_mul_P hPH hPI hJ
  have col : ∀ x, J *ᵥ (PY *ᵥ Pi.single x 1) = fun g => J g x := fun x => by
    rw [mulVec_mulVec, hJP]; funext g; simp [mulVec, dotProduct, Pi.single_apply]
  have PA := passageArray_compression M hu hu' hmem
  have topAbs : Absorbs (dispTypeR M C u u').L (psiJ J) :=
    absorbs_of_matched PA (fun x g => J g x) (fun x => by rw [← col]; exact hmatch x)
  refine ⟨chainL_absorbs (top := dispTypeR M C u u') Q (psiJ J) k 1 hp (phiL_eq_star_pv Q) topAbs,
    fun yh y => ?_⟩
  have top : ∀ yh y, Pab' C (1 - 2 * k) 1 yh y * Matrix.of (psiJ J) =
      Matrix.of (psiJ J) * StepsDisplacement.pass M yh y := fun yh y => by
    have e : Matrix.of (psiJ J) = Jᴴ := by ext x g; simp [psiJ]
    rw [e]
    exact adj_slide hPH hPI hJ (hP'H yh y) (SymPlGH.Paper.StepsOwnColour.pass_herm M yh y) (hcomm yh y)
      (hleft yh y)
  rw [Pp_eq_Pab']
  exact chainL_slide (top := dispTypeR M C u u') Q (psiJ J) k 1 hW top yh y

end SymPlGH.Paper.StepsWireSystem
