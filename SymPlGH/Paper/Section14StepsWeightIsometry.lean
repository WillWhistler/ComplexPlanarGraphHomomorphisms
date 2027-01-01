module

public import SymPlGH.Paper.Section14StepsWeightProjection
public import SymPlGH.Paper.Section14StepsWeightCopied
public import SymPlGH.Paper.Section14StepsOtherPassage
public import SymPlGH.Paper.Section14StepsImageParts
public import SymPlGH.Paper.Section14StepsOwnColour
public import SymPlGH.Paper.Section14StepsSquareRange

/-!
# The isometry `J` of a weight and the relation (14.Jleft) (Section 14.6, Lemma 14.18)

Let `𝕄̂` be a displacement wire of the left side that contains the conjugates `conj V_y` of the matrices of a
weight, and let `P_Y = n_f⁻¹ Vc Vc^*` be the projection onto the space of the weight. The map `J` with
`J e_y = (m n_f)^{-1/2} conj V_y` (in the basis `X_g` of `𝕄̂`, `isoJ`) satisfies:

* `isoJ_adj_mul` : `J^* J = P_Y`, so `J` is an isometry of `𝕐_f` into `𝕄̂` that vanishes on its complement;
* `isoJ_adj_pass` : `J^* P_{zx}[𝕄̂] J = n² (m n_f)⁻¹ |T(x, z)|² P^{(a,b)}_{zx}`, read off the entries of the
  passage of the own colour.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWeight

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsCommutant SymPlGH.Paper.StepsBaseVector SymPlGH.Paper.StepsOtherPassage
open scoped ComplexConjugate ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {S : SideAlgebra ι r d}

local notation "nn" => (Fintype.card ι : ℂ)

/-- The coefficients of an element of a displacement wire, `⟨X_g, X⟩`. -/
def coeffs (M : DisplacementWire S) (X : Matrix ι ι ℂ) : Fin r → ℂ := fun g => tf (basis M g) X

theorem tf_elt_elt [Nonempty ι] (M : DisplacementWire S) (c c' : Fin r → ℂ) :
    tf (elt M c) (elt M c') = ∑ g, conj (c g) * c' g := by
  have e : tf (elt M c) (elt M c') = ∑ g, conj (c g) * tf (basis M g) (elt M c') := by
    simp only [tf, elt, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.smul_mul, trace_sum,
      trace_smul, smul_eq_mul]
    rfl
  rw [e]
  exact Finset.sum_congr rfl fun g _ => by rw [tf_basis_elt]

/-- Parseval in a displacement wire. -/
theorem tf_of_mem [Nonempty ι] (M : DisplacementWire S) {X Y : Matrix ι ι ℂ}
    (hX : X ∈ Submodule.span ℂ (Set.range (basis M))) (hY : Y ∈ Submodule.span ℂ (Set.range (basis M))) :
    tf X Y = ∑ g, conj (coeffs M X g) * coeffs M Y g := by
  conv_lhs => rw [elt_of_mem M hX, elt_of_mem M hY]
  rw [tf_elt_elt]; rfl

theorem elt_coeffs [Nonempty ι] (M : DisplacementWire S) {X : Matrix ι ι ℂ}
    (hX : X ∈ Submodule.span ℂ (Set.range (basis M))) : elt M (coeffs M X) = X :=
  (elt_of_mem M hX).symm

theorem trace_map_conj (X Y : Matrix ι ι ℂ) :
    trace ((X.map conj)ᴴ * Y.map conj) = conj (trace (Xᴴ * Y)) := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, map_sum, map_mul]
  rfl

variable (C : Matrix ι ι ℂ) (a b : ℤ) (f : ι → ℂ) (M : DisplacementWire S) (mr : ℝ)

/-- The normalisation `(m n_f)^{-1/2}`. -/
def jn : ℂ := ((Real.sqrt (mr * nfR f))⁻¹ : ℝ)

/-- **The isometry of a weight**, `J e_y = (m n_f)^{-1/2} conj V_y`, in the basis of `𝕄̂`. -/
def isoJ : Matrix (Fin r) ι ℂ :=
  Matrix.of fun g y => jn f mr * coeffs M ((Vm (pw C a) (pw C b) f y).map conj) g

variable {C a b f M mr}

theorem jn_sq (hm : 0 < mr) (hf : f ≠ 0) : conj (jn f mr) * jn f mr = ((mr : ℂ) * nf f)⁻¹ := by
  rw [jn, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt
    (mul_nonneg hm.le (nfR_pos f hf).le), nf_eq]
  push_cast; rfl

theorem isoJ_col [Nonempty ι] (hmem : ∀ y, (Vm (pw C a) (pw C b) f y).map conj ∈
    Submodule.span ℂ (Set.range (basis M))) (y : ι) :
    elt M (fun g => isoJ C a b f M mr g y) = jn f mr • (Vm (pw C a) (pw C b) f y).map conj := by
  have : (fun g => isoJ C a b f M mr g y) = jn f mr • coeffs M ((Vm (pw C a) (pw C b) f y).map conj) := by
    funext g; simp [isoJ]
  rw [this, SymPlGH.Paper.StepsDisplacementRuns.elt_smul, elt_coeffs M (hmem y)]

/-- **`J^* J = P_Y`.** -/
theorem isoJ_adj_mul [Nonempty ι] (hmem : ∀ y, (Vm (pw C a) (pw C b) f y).map conj ∈
    Submodule.span ℂ (Set.range (basis M))) (hm : 0 < mr) (hf : f ≠ 0) {K : Type} [Fintype K]
    [DecidableEq K] {w : ι → K → ℂ}
    (gram : ∀ y y', trace ((Vm (pw C a) (pw C b) f y')ᴴ * Vm (pw C a) (pw C b) f y) =
      (mr : ℂ) * nf f * PY w f y y') :
    (isoJ C a b f M mr)ᴴ * isoJ C a b f M mr = PY w f := by
  ext y y'
  simp only [Matrix.mul_apply, conjTranspose_apply, isoJ, Matrix.of_apply, star_mul', Complex.star_def]
  have e : ∑ g, conj (jn f mr) * conj (coeffs M ((Vm (pw C a) (pw C b) f y).map conj) g) *
      (jn f mr * coeffs M ((Vm (pw C a) (pw C b) f y').map conj) g) =
      (conj (jn f mr) * jn f mr) * tf ((Vm (pw C a) (pw C b) f y).map conj) ((Vm (pw C a) (pw C b) f y').map conj) := by
    rw [tf_of_mem M (hmem y) (hmem y'), Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  have hc : conj (trace ((Vm (pw C a) (pw C b) f y)ᴴ * Vm (pw C a) (pw C b) f y')) =
      trace ((Vm (pw C a) (pw C b) f y')ᴴ * Vm (pw C a) (pw C b) f y) := by
    show star _ = _
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have hmn : (mr : ℂ) * nf f ≠ 0 := mul_ne_zero (by exact_mod_cast hm.ne') (nf_ne_zero hf)
  rw [e, jn_sq hm hf, tf, trace_map_conj, hc, gram, ← mul_assoc, inv_mul_cancel₀ hmn, one_mul]

theorem adj_pass_apply (J : Matrix (Fin r) ι ℂ) (z x y y' : ι) :
    (Jᴴ * StepsDisplacement.pass M z x * J) y y' =
      nn * (conj (elt M (fun g => J g y) x z) * elt M (fun g => J g y') x z) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, StepsDisplacement.pass, Matrix.of_apply,
    SymPlGH.Paper.StepsDisplacementRuns.elt_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
  rw [show star (J g' y) = conj (J g' y) from rfl]
  ring

/-- **`J^* P_{zx}[𝕄̂] J = n² (m n_f)⁻¹ |T(x, z)|² P^{(a,b)}_{zx}`.** -/
theorem isoJ_adj_pass [Nonempty ι] (hmem : ∀ y, (Vm (pw C a) (pw C b) f y).map conj ∈
    Submodule.span ℂ (Set.range (basis M))) (z x : ι) :
    (isoJ C a b f M mr)ᴴ * StepsDisplacement.pass M z x * isoJ C a b f M mr =
      ((nn * nn) * (conj (jn f mr) * jn f mr) *
        (conj (Tm (pw C a) (pw C b) f x z) * Tm (pw C a) (pw C b) f x z)) •
        SymPlGH.Paper.StepsSquareRange.Pab C a b z x := by
  ext y y'
  rw [adj_pass_apply, isoJ_col hmem, isoJ_col hmem]
  simp only [Matrix.smul_apply, Matrix.map_apply, Vm_apply, SymPlGH.Paper.StepsSquareRange.Pab,
    SymPlGH.Paper.StepsSquareRange.rankOne, SymPlGH.Paper.StepsSquareRange.rho, vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, map_mul, Complex.conj_conj, star_mul', Complex.star_def]
  have hn : nn ≠ 0 := card_ne_zero_of_had (ι := ι) x
  field_simp

end SymPlGH.Paper.StepsWeight
