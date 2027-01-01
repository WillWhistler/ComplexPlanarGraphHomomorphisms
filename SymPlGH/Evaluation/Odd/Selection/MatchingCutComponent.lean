module

public import SymPlGH.Evaluation.Odd.Selection.MatchingCut
public import SymPlGH.Decision.Spaces.Spectral
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry

/-!
# One common unit component of a matching cut (Lemma 15.17)

See Lemma 15.17.

A central element of the vacuum `C_0` (`MatchingCutAlgebra.CentralVac`) commutes with every grade. The central
self-adjoint idempotents of the vacuum are the unit components; a minimal nonzero one (`IsComponent`) exists on a
nonempty cut (`exists_isComponent`, by induction on the dimension of the central vacuum elements below it), and every
central vacuum element below it is a multiple of it (`IsComponent.eq_smul`: its real and imaginary parts are
combinations of spectral projections, which are polynomials in them). The cut on the range of a central projection
`e = v vᴴ` of the vacuum, `x ↦ vᴴ x v`, is again a matching-cut algebra (`cutAt`) with the same Gram scalar, and at a
component its central vacuum elements are scalars (`cutAt_factor`): the matching cut on one common unit component,
`oneComponent`, with `Factor` (`oneComponent_factor`). When the grades move the blocks of the vacuum transitively, the
component is the whole unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix Polynomial

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- **A central element of the vacuum**: an element of `C_0` commuting with every grade. -/
def CentralVac (z : Matrix A.ι A.ι ℂ) : Prop :=
  z ∈ A.part 0 ∧ ∀ (g : A.G) (c : Matrix A.ι A.ι ℂ), c ∈ A.part g → z * c = c * z

variable {A}

theorem centralVac_one : A.CentralVac 1 :=
  ⟨A.one_mem, fun _ c _ => by rw [Matrix.one_mul, Matrix.mul_one]⟩

theorem CentralVac.add {z w : Matrix A.ι A.ι ℂ} (hz : A.CentralVac z) (hw : A.CentralVac w) :
    A.CentralVac (z + w) :=
  ⟨(A.part 0).add_mem hz.1 hw.1, fun g c hc => by rw [Matrix.add_mul, Matrix.mul_add, hz.2 g c hc, hw.2 g c hc]⟩

theorem CentralVac.smul {z : Matrix A.ι A.ι ℂ} (hz : A.CentralVac z) (t : ℂ) : A.CentralVac (t • z) :=
  ⟨(A.part 0).smul_mem t hz.1, fun g c hc => by rw [Matrix.smul_mul, Matrix.mul_smul, hz.2 g c hc]⟩

theorem CentralVac.mul {z w : Matrix A.ι A.ι ℂ} (hz : A.CentralVac z) (hw : A.CentralVac w) :
    A.CentralVac (z * w) := by
  refine ⟨?_, fun g c hc => ?_⟩
  · have h := A.mul_mem hz.1 hw.1
    rwa [add_zero] at h
  · rw [Matrix.mul_assoc, hw.2 g c hc, ← Matrix.mul_assoc, hz.2 g c hc, Matrix.mul_assoc]

theorem CentralVac.star {z : Matrix A.ι A.ι ℂ} (hz : A.CentralVac z) : A.CentralVac zᴴ := by
  refine ⟨?_, fun g c hc => ?_⟩
  · have h := A.star_mem hz.1
    rwa [neg_zero] at h
  · have h := congrArg conjTranspose (hz.2 (-g) cᴴ (A.star_mem hc))
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h
    exact h.symm

theorem CentralVac.pow {z : Matrix A.ι A.ι ℂ} (hz : A.CentralVac z) (n : ℕ) : A.CentralVac (z ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact centralVac_one
  | succ n ih => rw [pow_succ]; exact ih.mul hz

theorem CentralVac.aeval {z : Matrix A.ι A.ι ℂ} (hz : A.CentralVac z) (q : ℂ[X]) : A.CentralVac (aeval z q) := by
  rw [aeval_eq_sum_range]
  induction (Finset.range (q.natDegree + 1)) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h := centralVac_one.smul (A := A) 0
    rwa [zero_smul] at h
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact ((hz.pow i).smul _).add ih

/-- The central vacuum elements below a projection `e`. -/
def vacBelow (e : Matrix A.ι A.ι ℂ) : Submodule ℂ (Matrix A.ι A.ι ℂ) where
  carrier := {z | A.CentralVac z ∧ e * z = z}
  add_mem' := fun {z w} hz hw => ⟨hz.1.add hw.1, by rw [Matrix.mul_add, hz.2, hw.2]⟩
  zero_mem' := by
    refine ⟨?_, Matrix.mul_zero e⟩
    have h := centralVac_one.smul (A := A) 0
    rwa [zero_smul] at h
  smul_mem' := fun t z hz => ⟨hz.1.smul t, by rw [Matrix.mul_smul, hz.2]⟩

variable (A) in
/-- **A unit component of the matching cut**: a minimal nonzero central self-adjoint idempotent of the vacuum. -/
structure IsComponent (e : Matrix A.ι A.ι ℂ) : Prop where
  vac : A.CentralVac e
  sa : eᴴ = e
  idem : e * e = e
  ne : e ≠ 0
  min : ∀ f, A.CentralVac f → fᴴ = f → f * f = f → f * e = f → f = 0 ∨ f = e

/-- **A nonempty matching cut has a unit component.** -/
theorem exists_isComponent [Nonempty A.ι] : ∃ e, A.IsComponent e := by
  suffices H : ∀ n : ℕ, ∀ e : Matrix A.ι A.ι ℂ, Module.finrank ℂ (A.vacBelow e) = n → A.CentralVac e →
      eᴴ = e → e * e = e → e ≠ 0 → ∃ f, A.IsComponent f from
    H _ 1 rfl centralVac_one conjTranspose_one (Matrix.mul_one 1) one_ne_zero
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e hn hv hs hi hne
    by_cases hmin : ∀ f, A.CentralVac f → fᴴ = f → f * f = f → f * e = f → f = 0 ∨ f = e
    · exact ⟨e, ⟨hv, hs, hi, hne, hmin⟩⟩
    · push Not at hmin
      obtain ⟨f, hfv, hfs, hfi, hfe, hf0, hfne⟩ := hmin
      have hef : e * f = f := by
        have h := congrArg conjTranspose hfe
        rwa [conjTranspose_mul, hs, hfs] at h
      have hlt : A.vacBelow f < A.vacBelow e := by
        refine lt_of_le_of_ne (fun z hz => ⟨hz.1, ?_⟩) (fun h => ?_)
        · rw [← hz.2, ← Matrix.mul_assoc, hef]
        · have he : e ∈ A.vacBelow f := h ▸ (⟨hv, hi⟩ : e ∈ A.vacBelow e)
          exact hfne (hfe.symm.trans he.2)
      exact ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) f rfl hfv hfs hfi hf0

namespace IsComponent

variable {e : Matrix A.ι A.ι ℂ} (he : A.IsComponent e)
include he

/-- A central element of the vacuum commutes with the component. -/
theorem comm {z : Matrix A.ι A.ι ℂ} (hz : A.CentralVac z) : z * e = e * z := hz.2 0 e he.vac.1

/-- **A self-adjoint central vacuum element below a component is a multiple of it.** -/
theorem eq_smul_of_sa {h : Matrix A.ι A.ι ℂ} (hv : A.CentralVac h) (hs : hᴴ = h) (heh : e * h = h) :
    ∃ t : ℂ, h = t • e := by
  classical
  obtain ⟨Λ, E, hpoly, horth, hsa, hsum⟩ := Decision.Spaces.exists_spectralProjections h hs
  have hEv : ∀ μ, A.CentralVac (E μ) := fun μ => by
    obtain ⟨q, hq⟩ := hpoly μ
    rw [hq]; exact hv.aeval q
  have key : ∀ μ ∈ Λ, E μ * e = 0 ∨ E μ * e = e := by
    intro μ hμ
    have hEe : E μ * e = e * E μ := he.comm (hEv μ)
    refine he.min _ ((hEv μ).mul he.vac) ?_ ?_ ?_
    · rw [conjTranspose_mul, he.sa, hsa μ hμ, hEe]
    · calc E μ * e * (E μ * e) = E μ * E μ * (e * e) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc e, ← hEe]; simp only [Matrix.mul_assoc]
        _ = E μ * e := by rw [horth μ hμ μ hμ, ite_eq_left rfl, he.idem]
    · rw [Matrix.mul_assoc, he.idem]
  have hhe : h = h * e := by rw [he.comm hv, heh]
  refine ⟨∑ μ ∈ Λ, if E μ * e = e then μ else 0, ?_⟩
  rw [hhe, Finset.sum_smul]
  conv_lhs => rw [hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [Matrix.smul_mul]
  rcases key μ hμ with h0 | h1
  · by_cases hc : E μ * e = e
    · rw [ite_eq_left hc, hc]
    · rw [ite_eq_right hc, h0, smul_zero, zero_smul]
  · rw [ite_eq_left h1, h1]

/-- **A central vacuum element below a component is a multiple of it.** -/
theorem eq_smul {z : Matrix A.ι A.ι ℂ} (hv : A.CentralVac z) (hez : e * z = z) : ∃ t : ℂ, z = t • e := by
  have hze : z * e = z := by rw [he.comm hv, hez]
  have hez' : e * zᴴ = zᴴ := by
    have h := congrArg conjTranspose hze
    rwa [conjTranspose_mul, he.sa] at h
  set h₁ : Matrix A.ι A.ι ℂ := (1 / 2 : ℂ) • (z + zᴴ) with hh₁
  set h₂ : Matrix A.ι A.ι ℂ := (-Complex.I / 2) • (z - zᴴ) with hh₂
  have hv₁ : A.CentralVac h₁ := (hv.add hv.star).smul _
  have hv₂ : A.CentralVac h₂ := by
    have h := (hv.add (hv.star.smul (-1))).smul (-Complex.I / 2)
    rwa [neg_one_smul, ← sub_eq_add_neg] at h
  have hs₁ : h₁ᴴ = h₁ := by
    rw [hh₁, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm zᴴ z]
    congr 1
    simp
  have hs₂ : h₂ᴴ = h₂ := by
    rw [hh₂, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hc : star (-Complex.I / 2) = Complex.I / 2 := by
      simp
    rw [hc]
    ring
  have he₁ : e * h₁ = h₁ := by rw [hh₁, Matrix.mul_smul, Matrix.mul_add, hez, hez']
  have he₂ : e * h₂ = h₂ := by rw [hh₂, Matrix.mul_smul, Matrix.mul_sub, hez, hez']
  obtain ⟨t₁, ht₁⟩ := he.eq_smul_of_sa hv₁ hs₁ he₁
  obtain ⟨t₂, ht₂⟩ := he.eq_smul_of_sa hv₂ hs₂ he₂
  refine ⟨t₁ + Complex.I * t₂, ?_⟩
  have hz : z = h₁ + Complex.I • h₂ := by
    rw [hh₁, hh₂, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((z i j - zᴴ i j) / 2) * hI
  rw [hz, ht₁, ht₂, smul_smul, add_smul]

end IsComponent

/-! ### The cut on the range of a central vacuum projection -/

variable {e : Matrix A.ι A.ι ℂ} {r : ℕ} {v : Matrix A.ι (Fin r) ℂ}

/-- The compression `x ↦ vᴴ x v`. -/
def compressLin (v : Matrix A.ι (Fin r) ℂ) : Matrix A.ι A.ι ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ where
  toFun x := vᴴ * x * v
  map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t x := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem compressLin_apply (x : Matrix A.ι A.ι ℂ) : compressLin v x = vᴴ * x * v := rfl

section Cut

variable (hc : A.CentralVac e) (hv : vᴴ * v = 1) (hve : v * vᴴ = e)
include hv hve

theorem e_mul_v : e * v = v := by rw [← hve, Matrix.mul_assoc, hv, Matrix.mul_one]

theorem vH_mul_e : vᴴ * e = vᴴ := by rw [← hve, ← Matrix.mul_assoc, hv, Matrix.one_mul]

theorem e_idem : e * e = e := by
  rw [← hve, Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, hv, Matrix.one_mul]

theorem compress_mul_e (x : Matrix A.ι A.ι ℂ) : vᴴ * (x * e) * v = vᴴ * x * v := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, e_mul_v hv hve, ← Matrix.mul_assoc]

include hc

theorem compress_mul {g : A.G} {x y : Matrix A.ι A.ι ℂ} (hy : y ∈ A.part g) :
    vᴴ * (x * y) * v = vᴴ * x * v * (vᴴ * y * v) := by
  have h1 : vᴴ * x * v * (vᴴ * y * v) = vᴴ * x * (v * vᴴ) * y * v := by simp only [Matrix.mul_assoc]
  rw [h1, hve, Matrix.mul_assoc (vᴴ * x) e y, hc.2 g y hy]
  simp only [Matrix.mul_assoc]
  rw [e_mul_v hv hve]

theorem compress_trace {g : A.G} {b x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) :
    ((vᴴ * b * v)ᴴ * (vᴴ * x * v)).trace = (bᴴ * (x * e)).trace := by
  have h1 : (vᴴ * b * v)ᴴ * (vᴴ * x * v) = vᴴ * (bᴴ * (v * vᴴ) * x * v) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, hve]
  have h2 : bᴴ * e * x * v * vᴴ = bᴴ * (e * x) * (v * vᴴ) := by simp only [Matrix.mul_assoc]
  rw [h2, hve, hc.2 g x hx, Matrix.mul_assoc, Matrix.mul_assoc, e_idem hv hve]

theorem mul_e_mem {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) : x * e ∈ A.part g := by
  have h := A.mul_mem hx hc.1
  rwa [add_zero] at h

theorem compress_gram_term {g : A.G} {b : Matrix A.ι A.ι ℂ} (hb : b ∈ A.part g) :
    (vᴴ * b * v)ᴴ * (vᴴ * b * v) = vᴴ * (bᴴ * b) * v := by
  calc (vᴴ * b * v)ᴴ * (vᴴ * b * v) = vᴴ * (bᴴ * (e * b)) * v := by
        rw [← hve]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = vᴴ * (bᴴ * b * e) * v := by rw [hc.2 g b hb]; simp only [Matrix.mul_assoc]
    _ = vᴴ * (bᴴ * b) * v := compress_mul_e hv hve _

theorem cut_gramSum {g : A.G} {κ : Type} [Fintype κ] {b : κ → Matrix A.ι A.ι ℂ} (hb : ∀ k, b k ∈ A.part g)
    (hsum : ∑ k, (b k)ᴴ * b k = (A.gramScalar : ℂ) • (1 : Matrix A.ι A.ι ℂ)) :
    ∑ k, (vᴴ * b k * v)ᴴ * (vᴴ * b k * v) = (A.gramScalar : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  rw [Finset.sum_congr rfl fun k _ => compress_gram_term hc hv hve (hb k), ← Matrix.sum_mul, ← Matrix.mul_sum, hsum,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hv]

theorem cut_expand {g : A.G} {κ : Type} [Fintype κ] {b : κ → Matrix A.ι A.ι ℂ} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.part g) (hexp : ∀ y ∈ A.part g, y = ∑ k, ((b k)ᴴ * y).trace • b k) :
    vᴴ * x * v = ∑ k, ((vᴴ * b k * v)ᴴ * (vᴴ * x * v)).trace • (vᴴ * b k * v) := by
  rw [Finset.sum_congr rfl fun k _ => by rw [compress_trace hc hv hve hx]]
  conv_lhs => rw [← compress_mul_e hv hve x, hexp (x * e) (mul_e_mem hc hv hve hx)]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

variable (A) in
/-- **The matching cut on the range of a central projection `e = v vᴴ` of the vacuum**: the grades compressed by
`x ↦ vᴴ x v`, with the same Gram scalar. -/
def cutAt : MatchingCutAlgebra where
  ι := Fin r
  G := A.G
  part g := (A.part g).map (compressLin v)
  mul_mem := by
    intro g h a b ha hb
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hb
    exact Submodule.mem_map.mpr ⟨x * y, A.mul_mem hx hy, (compress_mul hc hv hve hy)⟩
  one_mem := Submodule.mem_map.mpr ⟨1, A.one_mem, by rw [compressLin_apply, Matrix.mul_one, hv]⟩
  star_mem := by
    intro g a ha
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp ha
    refine Submodule.mem_map.mpr ⟨xᴴ, A.star_mem hx, ?_⟩
    rw [compressLin_apply, compressLin_apply, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  orthogonal := by
    intro g h a b hgh ha hb
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hb
    rw [compressLin_apply, compressLin_apply, compress_trace hc hv hve hy]
    exact A.orthogonal hgh hx (mul_e_mem hc hv hve hy)
  gramScalar := A.gramScalar
  gramScalar_pos := A.gramScalar_pos
  gram := by
    intro g
    obtain ⟨κ, hκ, b, hb, hexp, hsum⟩ := A.gram g
    refine ⟨κ, hκ, fun k => vᴴ * b k * v, fun k => Submodule.mem_map.mpr ⟨b k, hb k, rfl⟩, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      exact cut_expand hc hv hve hx hexp
    · exact cut_gramSum hc hv hve hb hsum

theorem cutAt_ι : (cutAt A hc hv hve).ι = Fin r := rfl

theorem cutAt_part (g : A.G) : (cutAt A hc hv hve).part g = (A.part g).map (compressLin v) := rfl

theorem cutAt_gramScalar : (cutAt A hc hv hve).gramScalar = A.gramScalar := rfl

end Cut


/-- At a unit component, the central vacuum elements of the compressed grades are scalars. -/
theorem cut_factor_raw {e : Matrix A.ι A.ι ℂ} (he : A.IsComponent e) {r : ℕ} {v : Matrix A.ι (Fin r) ℂ}
    (hv : vᴴ * v = 1) (hve : v * vᴴ = e) (y : Matrix (Fin r) (Fin r) ℂ) (hy : y ∈ (A.part 0).map (compressLin v))
    (hcomm : ∀ (g : A.G) (c : Matrix A.ι A.ι ℂ), c ∈ A.part g → y * (vᴴ * c * v) = (vᴴ * c * v) * y) :
    ∃ t : ℂ, y = t • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  rw [compressLin_apply] at hcomm ⊢
  have hzx : v * (vᴴ * x * v) * vᴴ = e * x * e := by rw [← hve]; simp only [Matrix.mul_assoc]
  have hzv : A.CentralVac (v * (vᴴ * x * v) * vᴴ) := by
    refine ⟨?_, fun g c hc => ?_⟩
    · have h := A.mul_mem (A.mul_mem he.vac.1 hx) he.vac.1
      simp only [add_zero] at h
      rw [hzx]; exact h
    · have hyc := hcomm g c hc
      have h1 : vᴴ * c = vᴴ * c * v * vᴴ := by
        rw [Matrix.mul_assoc _ v, hve, Matrix.mul_assoc, ← he.vac.2 g c hc, ← Matrix.mul_assoc, vH_mul_e hv hve]
      have h2 : c * v = v * (vᴴ * c * v) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hve, he.vac.2 g c hc, Matrix.mul_assoc, e_mul_v hv hve]
      calc v * (vᴴ * x * v) * vᴴ * c = v * (vᴴ * x * v) * (vᴴ * c) := by simp only [Matrix.mul_assoc]
        _ = v * (vᴴ * x * v) * (vᴴ * c * v * vᴴ) := by rw [← h1]
        _ = v * ((vᴴ * x * v) * (vᴴ * c * v)) * vᴴ := by simp only [Matrix.mul_assoc]
        _ = v * ((vᴴ * c * v) * (vᴴ * x * v)) * vᴴ := by rw [hyc]
        _ = (v * (vᴴ * c * v)) * (vᴴ * x * v) * vᴴ := by simp only [Matrix.mul_assoc]
        _ = c * (v * (vᴴ * x * v) * vᴴ) := by rw [← h2]; simp only [Matrix.mul_assoc]
  have hez : e * (v * (vᴴ * x * v) * vᴴ) = v * (vᴴ * x * v) * vᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e_mul_v hv hve]
  obtain ⟨t, ht⟩ := he.eq_smul hzv hez
  refine ⟨t, ?_⟩
  have hy' : vᴴ * x * v = vᴴ * (v * (vᴴ * x * v) * vᴴ) * v := by
    simp only [← Matrix.mul_assoc]; rw [hv, Matrix.one_mul, Matrix.mul_assoc _ vᴴ v, hv, Matrix.mul_one]
  rw [hy', ht, Matrix.mul_smul, Matrix.smul_mul, ← hve]
  simp only [← Matrix.mul_assoc]
  rw [hv, Matrix.one_mul, hv]

/-- At a unit component, a compressed vacuum element commuting with every compressed grade is a scalar. -/
theorem cut_factor_iSup {e : Matrix A.ι A.ι ℂ} (he : A.IsComponent e) {r : ℕ} {v : Matrix A.ι (Fin r) ℂ}
    (hv : vᴴ * v = 1) (hve : v * vᴴ = e) (y : Matrix (Fin r) (Fin r) ℂ) (hy : y ∈ (A.part 0).map (compressLin v))
    (hcomm : ∀ c ∈ ⨆ g, (A.part g).map (compressLin v), y * c = c * y) :
    ∃ t : ℂ, y = t • (1 : Matrix (Fin r) (Fin r) ℂ) :=
  cut_factor_raw he hv hve y hy fun g c hc =>
    hcomm (vᴴ * c * v) (Submodule.mem_iSup_of_mem g (Submodule.mem_map.mpr ⟨c, hc, rfl⟩))

/-- **At a unit component the cut has one common unit component**: its central vacuum elements are scalars. -/
theorem cutAt_factor {e : Matrix A.ι A.ι ℂ} (he : A.IsComponent e) {r : ℕ} {v : Matrix A.ι (Fin r) ℂ}
    (hv : vᴴ * v = 1) (hve : v * vᴴ = e) : (cutAt A he.vac hv hve).Factor :=
  cut_factor_iSup he hv hve

variable (A) in
/-- **The matching cut on one common unit component** (Lemma 15.17). -/
def oneComponent [Nonempty A.ι] : MatchingCutAlgebra :=
  cutAt A (Classical.choose_spec (exists_isComponent (A := A))).vac
    (Classical.choose_spec (Classical.choose_spec (Decision.Spaces.Pair.exists_isometry_of_projection _
      (Classical.choose_spec (exists_isComponent (A := A))).sa
      (Classical.choose_spec (exists_isComponent (A := A))).idem))).1
    (Classical.choose_spec (Classical.choose_spec (Decision.Spaces.Pair.exists_isometry_of_projection _
      (Classical.choose_spec (exists_isComponent (A := A))).sa
      (Classical.choose_spec (exists_isComponent (A := A))).idem))).2

/-- **The matching cut on one common unit component has `Factor`.** -/
theorem oneComponent_factor [Nonempty A.ι] : (oneComponent A).Factor :=
  cutAt_factor (Classical.choose_spec (exists_isComponent (A := A))) _ _

theorem oneComponent_G [Nonempty A.ι] : (oneComponent A).G = A.G := rfl

theorem oneComponent_gramScalar [Nonempty A.ι] : (oneComponent A).gramScalar = A.gramScalar := rfl

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
