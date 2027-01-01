module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBlockDataOf
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramMiddleRange

/-!
# The block count data with the closure by the whole marginal (Lemma 15.17)

See Lemma 15.17.

The closure uses `U = f fᴴ` on the whole code, with the other pin summands included: the passage of `Wᵛ` moves the
copied pin to other pins, so a closure supported at the copied pin alone need not be natural for the passage. It
uses the columns `f_z` at every coordinate of the centre:

* `whole_synthesis_eq`: with `σ(e) = F` self-adjoint and `L(e)` Hermitian, `Σ_z tr(σ_zᴴ F) σ_z = σ(e ᾱ)`;
* `mid_of_isoRange`: if `conj φ = f z` with `fᴴ f z = κ z` and `κ` real, `Σ_j (f fᴴ)_(j l) φ_j = κ φ_l`;
* `mid_of_legForm_iso`: the middle identity from the leg form when every first unit insertion is `f z` with
  `fᴴ f z = κ z`;
* `BlockCountData.ofWhole`: the block count data with `g = f`, the closure through the passage with `U = f fᴴ`, and
  the count family of the block points.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {H : Type} [Fintype H] [DecidableEq H] {Y : Type} [Fintype Y] [DecidableEq Y] {Z : FrobCode}
  {σ : Matrix Y (Z.H × Y) ℂ}

/-- **The synthesis by the whole centre is the action of `e ᾱ`.** -/
theorem whole_synthesis_eq (hmul : ∀ z z', placeSlice σ z * placeSlice σ z' = ∑ g, Z.m g (z, z') • placeSlice σ g)
    (F : Matrix Y Y ℂ) (hF : Fᴴ = F) (e : Z.H → ℂ) (hhead : centreAct σ e = F)
    (hL : (Z.lmulV e)ᴴ = Z.lmulV e) :
    ∑ z, ((placeSlice σ z)ᴴ * F).trace • placeSlice σ z =
      centreAct σ (Z.vmul e fun h => star (placeSlice σ h).trace) := by
  have hv : ∀ z, ((placeSlice σ z)ᴴ * F).trace = (Z.vmul e fun h => star (placeSlice σ h).trace) z := by
    intro z
    have e1 : ((placeSlice σ z)ᴴ * F).trace = star (F * placeSlice σ z).trace := by
      rw [← star_star ((placeSlice σ z)ᴴ * F).trace, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hF]
    have e2 : F * placeSlice σ z = centreAct σ (Z.lmulV e *ᵥ Pi.single z 1) := by
      rw [← hhead]
      have : placeSlice σ z = centreAct σ (Pi.single z 1) := by
        simp [centreAct, Pi.single_apply]
      rw [this, centreAct_mul hmul, FrobCode.lmulV_mulVec_code]
    rw [e1, e2, trace_centreAct, star_sum, ← FrobCode.lmulV_mulVec_code]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, star_mul']
    refine Finset.sum_congr rfl fun h _ => ?_
    have hh := congrFun (congrFun hL z) h
    rw [Matrix.conjTranspose_apply] at hh
    rw [← hh]
  simp only [hv]
  rfl

/-- **The middle identity for the whole marginal on scaled-isometric vectors** (Lemma 15.17). -/
theorem mid_of_isoRange (f : Matrix H Z.H ℂ) {κ : ℂ} (hκ : star κ = κ) (φ : H → ℂ)
    (hy : ∃ z : Z.H → ℂ, fᴴ *ᵥ (f *ᵥ z) = κ • z ∧ f *ᵥ z = fun l => star (φ l)) (l : H) :
    ∑ j, (f * fᴴ) j l * φ j = κ * φ l := by
  obtain ⟨z, hz, hfz⟩ := hy
  have hψ : (f * fᴴ) *ᵥ (fun l => star (φ l)) = κ • fun l => star (φ l) := by
    rw [← hfz, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul]
  have e1 := congrArg star (congrFun hψ l)
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', star_star, Pi.smul_apply, smul_eq_mul, hκ] at e1
  rw [← e1]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
  ring_nf
  rw [mul_comm]
  refine congrArg (HMul.hMul _) ?_
  exact Finset.sum_congr rfl fun i _ => by ring

variable {A A' Y₁ Y₂ : Type} [Fintype A] [Fintype A'] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **The middle identity for the whole marginal from the leg form** (Lemma 15.17). -/
theorem mid_of_legForm_iso (E : Matrix (A × A') H ℂ) (c τ : ℂ) (X : A → Matrix Y₁ Y₁ ℂ)
    (X' : A' → Matrix Y₂ Y₂ ℂ) (η : A' → ℂ) (htr : ∀ b, (X' b).trace = τ * star (η b))
    (Q : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (hQ : ∀ l, Q l = ∑ p, (c * E p l) • (X p.1 ⊗ₖ X' p.2))
    (D : Matrix Y₁ Y₁ ℂ) (f : Matrix H Z.H ℂ) {κ : ℂ} (hκ : star κ = κ)
    (hrange : ∀ v : A → ℂ, ∃ z : Z.H → ℂ, fᴴ *ᵥ (f *ᵥ z) = κ • z ∧ f *ᵥ z = Eᴴ *ᵥ fun p => v p.1 * η p.2) :
    ∀ l B, ∑ j, (f * fᴴ) j l * ((D ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * Q j * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace =
      κ * ((D ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * Q l * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace := by
  intro l B
  refine mid_of_isoRange f hκ _ ?_ l
  obtain ⟨z, hz, hfz⟩ := hrange fun a => star (c * τ * (D * X a * B).trace)
  refine ⟨z, hz, hfz.trans ?_⟩
  funext j
  exact (conj_middleTrace_eq E c τ X X' η htr Q hQ D B j).symm

/-- **The block count data with the closure by the whole marginal** (Lemma 15.17). -/
def BlockCountData.ofWhole (R : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (σ' : Matrix (Y₁ × Y₂) (Z.H × (Y₁ × Y₂)) ℂ) (F : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (b : ℂ)
    (hmul : ∀ z z', placeSlice σ' z * placeSlice σ' z' = ∑ g, Z.m g (z, z') • placeSlice σ' g)
    (hP : Z.P = 1)
    (hsym : ∀ a b : Matrix Z.H Unit ℂ,
      (Z.ηᴴ * (Z.m * columnTensor a b)) () () = (Z.ηᴴ * (Z.m * columnTensor b a)) () ())
    (hassoc : ∀ x y w : Z.H → ℂ, Z.vmul (Z.vmul x y) w = Z.vmul x (Z.vmul y w))
    (f : Matrix H Z.H ℂ) (hmarg : ∀ z, placeSlice σ' z = colAct R f z)
    (e : Z.H → ℂ) (hee : Z.vmul e e = e) (hecen : ∀ y, Z.vmul e y = Z.vmul y e)
    (hL : (Z.lmulV e)ᴴ = Z.lmulV e)
    (hunit : Z.vmul e (fun h => Z.η h ()) = e) (hhead : centreAct σ' e = F) (hF : Fᴴ = F)
    (Q : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (S : H → H → Matrix Y₁ Y₁ ℂ)
    (hR : ∀ h, R h = ∑ l, Q l * (S l h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)))
    {k : ℂ} (hkr : star k = k)
    (hS : ∀ j h, ∑ l, (f * fᴴ) l h • S j l = ∑ l, (f * fᴴ) j l • S l h)
    (hmid : ∀ l B, ∑ j, (f * fᴴ) j l * (F * Q j * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace =
      k * (F * Q l * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace)
    (MU : EmbeddedRegularMatrixUnits (algebraMap ℂ ℂ) Z.P Z.m Z.η)
    (hαc : ∀ y, Z.vmul (fun h => star (placeSlice σ' h).trace) y =
      Z.vmul y (fun h => star (placeSlice σ' h).trace))
    (hcount : (∑ a ∈ Finset.univ.filter (fun a => centreAct σ' (FrobCode.relPoints MU e a) ≠ 0),
        ∑ g, star (Z.η g ()) * FrobCode.relPoints MU e a g) * (k * b) = F.trace) :
    BlockCountData R F b where
  X := Z.H
  g := f
  k := k
  hkr := hkr
  hcl := by
    have hrow := rowMoment_of_middle R Q S hR F (f * fᴴ) k hS hmid
    exact closure_of_rowMoment' R F f hkr hF hrow
  Bk := Fin MU.blocks
  B a := centreAct σ' (FrobCode.relPoints MU e a)
  s a := (relPoints_traceVec_scalar (σ := σ') MU hP hassoc e hαc a).choose
  ε a := ∑ g, star (Z.η g ()) * FrobCode.relPoints MU e a g
  hBF a := by
    rw [← hhead, centreAct_mul hmul]
    congr 1
    exact FrobCode.relPoints_under hassoc (by rw [hP, Matrix.one_mulVec]) hee a
  hblock a := by
    have hpe : Z.vmul (FrobCode.relPoints MU e a) e = FrobCode.relPoints MU e a :=
      FrobCode.relPoints_under hassoc (by rw [hP, Matrix.one_mulVec]) hee a
    have hs := (relPoints_traceVec_scalar (σ := σ') MU hP hassoc e hαc a).choose_spec
    simp only [← hmarg]
    rw [whole_synthesis_eq hmul F hF e hhead hL, centreAct_mul hmul, ← hassoc, hpe]
    exact (congrArg (centreAct σ') hs).trans (centreAct_smul' _ _)
  htrB a := by
    have hs := (relPoints_traceVec_scalar (σ := σ') MU hP hassoc e hαc a).choose_spec
    have hpp : Z.vmul (FrobCode.relPoints MU e a) (FrobCode.relPoints MU e a) = FrobCode.relPoints MU e a := by
      have h := FrobCode.relPoints_orth (MU := MU) hassoc (by rw [hP, Matrix.one_mulVec]) hee a a
      simpa only [ite_true] using h
    have hcen : ∀ y, Z.vmul (FrobCode.relPoints MU e a) y = Z.vmul y (FrobCode.relPoints MU e a) := by
      intro y
      have hz := FrobCode.vmul_blockUnit_comm MU a (w := y) (by rw [hP, Matrix.one_mulVec])
      unfold FrobCode.relPoints
      rw [hassoc, hz, ← hassoc, hecen, hassoc]
    exact blockScalars_htrB hP hsym _ hpp hcen hs
  hsum := by
    rw [centreAct_sum, FrobCode.relPoints_sum hunit, hhead]
  hcount := hcount

end SymPlGH.Evaluation.Odd.Codes
