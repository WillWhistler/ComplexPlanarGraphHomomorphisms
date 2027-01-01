module

public import SymPlGH.Even.Support.Simple
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Schur's lemma for minimal native projections

Theorem 42.2 (for a nonzero map `f` between two simples both `f*f` and `ff*` are nonzero scalars,
so the simples are unitarily isomorphic), Lemma 14.20 (every transition is native, hence block scalar by
simplicity).

* `Equivalent`: a native partial isometry between two native projections; reflexive, symmetric and
  transitive on native projections.
* `equivalent_of_ne_zero`: a native map with a nonzero compression between two minimal projections makes
  them equivalent.
* `compression_eq_smul`: the compression of a native map between equivalent minimal projections is a scalar
  multiple of the partial isometry; `compression_eq_zero`: between inequivalent ones it vanishes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted Matrix
open scoped Matrix BigOperators ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace NativeObject

variable {Y Z T : NativeObject R}

/-- **Equivalent native projections**: a native partial isometry `u` with `uᴴ u = e` and `u uᴴ = f`. -/
def Equivalent (Y Z : NativeObject R) (e : Matrix Y.X Y.X ℂ) (f : Matrix Z.X Z.X ℂ) : Prop :=
  ∃ u ∈ Y.Hom Z, uᴴ * u = e ∧ u * uᴴ = f

/-- Equivalence of native projections is reflexive. -/
theorem Equivalent.refl {e : Matrix Y.X Y.X ℂ} (he : Y.IsNativeProj e) : Equivalent Y Y e e :=
  ⟨e, he.mem, by rw [he.herm, he.idem], by rw [he.herm, he.idem]⟩

/-- Equivalence of native projections is symmetric. -/
theorem Equivalent.symm (Mi : MirrorData R) {e : Matrix Y.X Y.X ℂ} {f : Matrix Z.X Z.X ℂ}
    (h : Equivalent Y Z e f) : Equivalent Z Y f e := by
  obtain ⟨u, hu, h₁, h₂⟩ := h
  exact ⟨uᴴ, adjoint_mem Mi hu, by rw [conjTranspose_conjTranspose]; exact h₂,
    by rw [conjTranspose_conjTranspose]; exact h₁⟩

/-- Equivalence of native projections is transitive. -/
theorem Equivalent.trans {e : Matrix Y.X Y.X ℂ} {f : Matrix Z.X Z.X ℂ} {g : Matrix T.X T.X ℂ}
    (he : Y.IsNativeProj e) (hg : T.IsNativeProj g) (h : Equivalent Y Z e f) (h' : Equivalent Z T f g) :
    Equivalent Y T e g := by
  obtain ⟨u, hu, h₁, h₂⟩ := h
  obtain ⟨v, hv, h₃, h₄⟩ := h'
  refine ⟨v * u, comp_mem hu hv, ?_, ?_⟩
  · calc (v * u)ᴴ * (v * u) = uᴴ * (vᴴ * v) * u := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = uᴴ * (u * uᴴ) * u := by rw [h₃, h₂]
      _ = (uᴴ * u) * (uᴴ * u) := by simp only [Matrix.mul_assoc]
      _ = e := by rw [h₁, he.idem]
  · calc v * u * (v * u)ᴴ = v * (u * uᴴ) * vᴴ := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = v * (vᴴ * v) * vᴴ := by rw [h₂, h₃]
      _ = (v * vᴴ) * (v * vᴴ) := by simp only [Matrix.mul_assoc]
      _ = g := by rw [h₄, hg.idem]

/-- A partial isometry with initial projection `e` is unchanged by `e` on the right. -/
theorem mul_initial {e : Matrix Y.X Y.X ℂ} (he : e * e = e) (u : Matrix Z.X Y.X ℂ) (h : uᴴ * u = e) :
    u * e = u := by
  have hh : eᴴ = e := by rw [← h, conjTranspose_mul, conjTranspose_conjTranspose]
  have h0 : (u - u * e)ᴴ * (u - u * e) = 0 := by
    have hx : (u - u * e)ᴴ * (u - u * e) = uᴴ * u - uᴴ * u * e - eᴴ * (uᴴ * u) + eᴴ * (uᴴ * u) * e := by
      simp only [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [hx, h, hh]
    simp only [he]
    abel
  have := Matrix.conjTranspose_mul_self_eq_zero.mp h0
  exact (sub_eq_zero.mp this).symm

private theorem trace_pos_of_ne_zero {X₁ X₂ : Type} [Fintype X₁] [Fintype X₂] [DecidableEq X₁]
    (A : Matrix X₂ X₁ ℂ) (hA : A ≠ 0) : 0 < (Aᴴ * A).trace := by
  have h0 : 0 ≤ (Aᴴ * A).trace := (posSemidef_conjTranspose_mul_self A).trace_nonneg
  have h1 : (Aᴴ * A).trace ≠ 0 := fun h => hA (trace_conjTranspose_mul_self_eq_zero_iff.mp h)
  exact lt_of_le_of_ne h0 (Ne.symm h1)

/-- **Schur's lemma** (Theorem 42.2): a native map with a nonzero compression between two minimal projections
makes them equivalent. -/
theorem equivalent_of_ne_zero (Mi : MirrorData R) {e : Matrix Y.X Y.X ℂ} {f : Matrix Z.X Z.X ℂ}
    (he : Y.IsMinimal e) (hf : Z.IsMinimal f) {g : Matrix Z.X Y.X ℂ} (hg : g ∈ Y.Hom Z)
    (h : f * g * e ≠ 0) : Equivalent Y Z e f := by
  set a := f * g * e with ha_def
  have ha : a ∈ Y.Hom Z := by
    rw [ha_def, Matrix.mul_assoc]
    exact comp_mem (comp_mem he.proj.mem hg) hf.proj.mem
  have hgh : gᴴ ∈ Z.Hom Y := adjoint_mem Mi hg
  -- `aᴴ a` is a scalar multiple of `e`
  obtain ⟨c, hc⟩ := he.corner (gᴴ * f * g) (by
    rw [Matrix.mul_assoc]
    exact comp_mem (comp_mem hg hf.proj.mem) hgh)
  have haa : aᴴ * a = c • e := by
    rw [← hc, ha_def]
    simp only [conjTranspose_mul, he.proj.herm, hf.proj.herm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc f f, hf.proj.idem]
  have hea : a * e = a := by rw [ha_def, Matrix.mul_assoc, he.proj.idem]
  -- the scalar is a positive real
  have htr_a : 0 < (aᴴ * a).trace := trace_pos_of_ne_zero a h
  have htr_e : 0 < (eᴴ * e).trace := trace_pos_of_ne_zero e he.ne_zero
  have hee : eᴴ * e = e := by rw [he.proj.herm, he.proj.idem]
  rw [hee] at htr_e
  have hct : (aᴴ * a).trace = c * e.trace := by rw [haa, trace_smul, smul_eq_mul]
  have hcpos : 0 < c := by
    have hne : e.trace ≠ 0 := ne_of_gt htr_e
    have : c = (aᴴ * a).trace / e.trace := by rw [hct, mul_div_assoc, div_self hne, mul_one]
    rw [this]
    exact div_pos htr_a htr_e
  obtain ⟨hcre, hcim⟩ := Complex.pos_iff.mp hcpos
  have hc_eq : c = ((c.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hcim])
  set s : ℝ := Real.sqrt c.re with hs
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hcre
  have hss : (s : ℂ) * (s : ℂ) = c := by
    rw [hc_eq, ← Complex.ofReal_mul, hs, Real.mul_self_sqrt hcre.le]
  set u : Matrix Z.X Y.X ℂ := ((s : ℂ)⁻¹) • a with hu_def
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hstar : star ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have huu : uᴴ * u = e := by
    rw [hu_def, conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, haa, smul_smul, ← hss]
    have hone : (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * ((s : ℂ) * (s : ℂ)) = 1 := by field_simp
    rw [hone, one_smul]
  refine ⟨u, Submodule.smul_mem _ _ ha, huu, ?_⟩
  -- `u uᴴ` is a scalar multiple of `f`, idempotent and nonzero
  obtain ⟨d, hd⟩ := hf.corner (g * e * gᴴ) (by
    rw [Matrix.mul_assoc]
    exact comp_mem (comp_mem hgh he.proj.mem) hg)
  have haah : a * aᴴ = d • f := by
    rw [← hd, ha_def]
    simp only [conjTranspose_mul, he.proj.herm, hf.proj.herm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc e e, he.proj.idem]
  have huuh : u * uᴴ = ((s : ℂ)⁻¹ * (s : ℂ)⁻¹ * d) • f := by
    rw [hu_def, conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, haah, smul_smul]
  have hue : u * e = u := by rw [hu_def, Matrix.smul_mul, hea]
  have hidem : (u * uᴴ) * (u * uᴴ) = u * uᴴ := by
    calc (u * uᴴ) * (u * uᴴ) = u * (uᴴ * u) * uᴴ := by simp only [Matrix.mul_assoc]
      _ = u * uᴴ := by rw [huu, hue]
  set t := (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * d
  rw [huuh, smul_mul_smul_comm, hf.proj.idem] at hidem
  have ht : t * t = t := by
    by_contra hne
    apply hf.ne_zero
    have h2 : (t * t - t) • f = 0 := by rw [sub_smul, hidem, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
  have ht1 : t = 1 := by
    have hmul : t * (t - 1) = 0 := by rw [mul_sub, mul_one, ht, sub_self]
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exfalso
      have hu0 : u * uᴴ = 0 := by rw [huuh, h0, zero_smul]
      have : uᴴ = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by rwa [conjTranspose_conjTranspose])
      apply he.ne_zero
      rw [← huu, this, Matrix.zero_mul]
    · exact sub_eq_zero.mp h1
  rw [huuh, ht1, one_smul]

/-- **Compressions between inequivalent minimal projections vanish** (Lemma 14.20). -/
theorem compression_eq_zero (Mi : MirrorData R) {e : Matrix Y.X Y.X ℂ} {f : Matrix Z.X Z.X ℂ}
    (he : Y.IsMinimal e) (hf : Z.IsMinimal f) (hne : ¬ Equivalent Y Z e f) {g : Matrix Z.X Y.X ℂ}
    (hg : g ∈ Y.Hom Z) : f * g * e = 0 := by
  by_contra h
  exact hne (equivalent_of_ne_zero Mi he hf hg h)

end NativeObject

end SymPlGH.Even.Support
