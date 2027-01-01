module

public import SymPlGH.Paper.OrderEightFamily.FastCheck
public import SymPlGH.Paper.OrderEightFamily.GroupTypeInvariance
public import SymPlGH.Paper.OrderEightFamily.CoresE

/-!
# Matrices of the lemma with a labelled core, and the three gadgets `F₁`, `F₂`, `F₃`

The vocabulary of Section 50.10 of the paper. A *matrix of the lemma* is a matrix `M` of
`IsQuaternaryTwinnedHadamard` on a finite set of colours `C`, with a colour `o` (the colour `0`)
and `M(o, o) = 1`. Its core is labelled by `σ : Fin n ≃ C` with `σ 0 = o` if the matrix normalised
at `o` is the core `K` after the labelling (`IsLabelledCore`); for one of the twelve cores
`canonicalCore b m n` the colour `σ x` gets the label `x mod m`. The *phases* are
`θ x = M(σ x, o)`.

The values of the gadgets `F₁` (the pendant edge), `F₂` (the pendant edge with a loop at its leaf)
and `F₃` (the path with two edges) are `pendantValue`, `pendantLoopValue` and `pathValue`.

`exists_delta` writes `M` after the labelling as `D K D` with `D = diag(i ^ δ)` and `δ 0 = 0`.
`phaseCheck` is the finite check over `δ = s + 2 t` of a property `P s t` for every `δ` whose
values of `F₃` and `F₁` (and `F₂` if asked) are torsion; `phaseCheck_sound` turns it into the
statement over `ℂ`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightSteps

open SymPlGH.Paper.OrderEightFamily SymPlGH.Paper.OrderEight SymPlGH
open scoped ComplexConjugate

/-! ### The gadgets -/

section Gadgets

variable {C : Type} [Fintype C]

/-- The value of `F₁`, the pendant edge: `x ↦ ∑_z M(x, z)`. -/
noncomputable def pendantValue (M : Matrix C C ℂ) (x : C) : ℂ := ∑ z, M x z

/-- The value of `F₂`, the pendant edge with a loop at its leaf: `x ↦ ∑_z M(x, z) M(z, z)`. -/
noncomputable def pendantLoopValue (M : Matrix C C ℂ) (x : C) : ℂ := ∑ z, M x z * M z z

/-- The value of `F₃`, the path with two edges: `(x, y) ↦ ∑_z M(x, z) M(y, z)`. -/
noncomputable def pathValue (M : Matrix C C ℂ) (p : C × C) : ℂ := ∑ z, M p.1 z * M p.2 z

/-- `σ` labels the colours of `M` so that the colour `σ 0` is `o` and the matrix normalised at
`o` is `K`. -/
def IsLabelledCore (M : Matrix C C ℂ) (o : C) {n : ℕ} (σ : Fin n ≃ C)
    (K : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ x y, rowNormalised M o (σ x) (σ y) = K x y

theorem hasTorsionRatios_comp {ι κ : Type} {f : κ → ℂ} (h : HasTorsionRatios f) (g : ι → κ) :
    HasTorsionRatios (f ∘ g) := fun i j hi hj => h (g i) (g j) hi hj

theorem pendantValue_submatrix {D : Type} [Fintype D] (M : Matrix C C ℂ) (σ : D ≃ C) :
    pendantValue (M.submatrix σ σ) = pendantValue M ∘ σ := by
  funext x
  simp only [pendantValue, Matrix.submatrix_apply, Function.comp_apply]
  exact Equiv.sum_comp σ (fun z => M (σ x) z)

theorem pendantLoopValue_submatrix {D : Type} [Fintype D] (M : Matrix C C ℂ) (σ : D ≃ C) :
    pendantLoopValue (M.submatrix σ σ) = pendantLoopValue M ∘ σ := by
  funext x
  simp only [pendantLoopValue, Matrix.submatrix_apply, Function.comp_apply]
  exact Equiv.sum_comp σ (fun z => M (σ x) z * M z z)

theorem pathValue_submatrix {D : Type} [Fintype D] (M : Matrix C C ℂ) (σ : D ≃ C) :
    pathValue (M.submatrix σ σ) = pathValue M ∘ Prod.map σ σ := by
  funext p
  simp only [pathValue, Matrix.submatrix_apply, Function.comp_apply, Prod.map_fst, Prod.map_snd]
  exact Equiv.sum_comp σ (fun z => M (σ p.1) z * M (σ p.2) z)

/-- `M` is equivalent to its relabelling. -/
theorem equivalentHere_submatrix {D : Type} (M : Matrix C C ℂ) (σ : D ≃ C) :
    EquivalentHere M (M.submatrix σ σ) :=
  ⟨σ.symm, 1, false, Or.inl rfl, fun x y => by simp [twist]⟩

end Gadgets

/-! ### `D K D` -/

section DKD

variable {C : Type} [Fintype C] {n : ℕ} [NeZero n]

/-- **A labelled core gives `D K D`.** For a matrix of the lemma with `M(o, o) = 1` and a labelling
`σ` of its core `ofExponents Kx`, there are exponents `δ` with `δ 0 = 0` of the phases,
`M(σ x, o) = i ^ δ(x)`, and `M(σ x, σ y) = i ^ (δ x + δ y + Kx x y)`. -/
theorem exists_delta {M : Matrix C C ℂ} {o : C} (hM : IsQuaternaryTwinnedHadamard M)
    (h00 : M o o = 1) {σ : Fin n ≃ C} (hσ : σ 0 = o) {Kx : Fin n → Fin n → ZMod 4}
    (hK : IsLabelledCore M o σ (ofExponents Kx)) :
    ∃ δ : Fin n → ZMod 4, (∀ x, M (σ x) o = cpow (δ x)) ∧
      M.submatrix σ σ = ofExponents (dkdExponent Kx δ) := by
  choose δ hδ using fun x => exists_cpow_of_isFourthRoot (hM.entry (σ x) o)
  refine ⟨δ, fun x => (hδ x).symm, ?_⟩
  ext x y
  have h := hK x y
  simp only [rowNormalised, h00, mul_one] at h
  have h1 : M (σ x) o ≠ 0 := isFourthRoot_ne_zero (hM.entry _ _)
  have h2 : M o (σ y) ≠ 0 := isFourthRoot_ne_zero (hM.entry _ _)
  rw [div_eq_iff (mul_ne_zero h1 h2)] at h
  simp only [Matrix.submatrix_apply, h, ofExponents, dkdExponent, cpow_add, ← hδ x]
  rw [hM.symm o (σ y), ← hδ y]
  ring

theorem delta_zero {M : Matrix C C ℂ} {o : C} (h00 : M o o = 1) {σ : Fin n ≃ C} (hσ : σ 0 = o)
    {δ : Fin n → ZMod 4} (hδ : ∀ x, M (σ x) o = cpow (δ x)) : δ 0 = 0 := by
  have := hδ 0
  rw [hσ, h00] at this
  exact cpow_injective (this.symm.trans (by simp [cpow]))

end DKD

/-! ### The gadgets of `D K D` over `ℤ[i]` -/

section Gauss

variable {n : ℕ}

theorem pendantValue_dkd (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4) (x : Fin n) :
    pendantValue (ofExponents (dkdExponent Kx δ)) x = (pendantE Kx δ x : ℂ) := by
  rw [pendantE_eq]
  simp [pendantValue, pendantG, dkdG, ofExponents, cpow_eq_gpow]

theorem pendantLoopValue_dkd (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4) (x : Fin n) :
    pendantLoopValue (ofExponents (dkdExponent Kx δ)) x = (pendantLoopE Kx δ x : ℂ) := by
  rw [pendantLoopE_eq]
  simp [pendantLoopValue, pendantLoopG, dkdG, ofExponents, cpow_eq_gpow]

theorem pathValue_dkd (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4) (p : Fin n × Fin n) :
    pathValue (ofExponents (dkdExponent Kx δ)) p =
      ((gpow (δ p.1 + δ p.2) * pathS Kx (fun x => 2 * δ x) p.1 p.2 : GaussianInt) : ℂ) := by
  simp only [pathValue, pathS_eq, ofExponents, cpow_eq_gpow, Finset.mul_sum, map_sum, map_mul,
    ← map_mul, ← gpow_add]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 2
  simp only [dkdExponent]
  ring

theorem passSigma_of_torsion (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4)
    (h : HasTorsionRatios (pathValue (ofExponents (dkdExponent Kx δ)))) :
    passSigma Kx (fun x => 2 * δ x) = true := by
  refine listTorsion_valuesList2 ?_
  refine gaussTorsion_unit_mul (e := fun p => gpow (δ p.1 + δ p.2))
    (fun _ => isGaussUnit_gpow _) ?_
  refine gaussTorsion_of_hasTorsionRatios ?_
  have he : (fun p : Fin n × Fin n => ((gpow (δ p.1 + δ p.2) *
      pathS Kx (fun x => 2 * δ x) p.1 p.2 : GaussianInt) : ℂ)) =
      pathValue (ofExponents (dkdExponent Kx δ)) := by
    funext p; rw [pathValue_dkd]
  rw [he]; exact h

theorem passOne_of_torsion (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4)
    (h : HasTorsionRatios (pendantValue (ofExponents (dkdExponent Kx δ)))) :
    listTorsion (valuesList (pendantE Kx δ)) = true := by
  refine listTorsion_valuesList (gaussTorsion_of_hasTorsionRatios ?_)
  have he : (fun x => (pendantE Kx δ x : ℂ)) = pendantValue (ofExponents (dkdExponent Kx δ)) := by
    funext x; rw [pendantValue_dkd]
  rw [he]; exact h

theorem passTwo_of_torsion (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4)
    (h : HasTorsionRatios (pendantLoopValue (ofExponents (dkdExponent Kx δ)))) :
    listTorsion (valuesList (pendantLoopE Kx δ)) = true := by
  refine listTorsion_valuesList (gaussTorsion_of_hasTorsionRatios ?_)
  have he : (fun x => (pendantLoopE Kx δ x : ℂ)) =
      pendantLoopValue (ofExponents (dkdExponent Kx δ)) := by
    funext x; rw [pendantLoopValue_dkd]
  rw [he]; exact h

end Gauss

/-! ### The check -/

section Check

variable {n : ℕ} [NeZero n]

/-- The check at one bit vector `s`: for every `t` whose `δ = s + 2 t` passes `F₃`, `F₁` and, if
`useTwo`, `F₂`, the property `P s t`. -/
def phaseBody (Kn : Fin n → Fin n → ℕ) (useTwo : Bool)
    (P : (Fin n → ZMod 2) → (Fin n → ZMod 2) → Bool) (s : Fin n → ZMod 2) : Bool :=
  decide (s 0 ≠ 0) || !passSigmaN Kn (fun x => (s x).val) ||
    allVec n fun t => decide (t 0 ≠ 0) ||
      !(listTorsion (valuesList (pendantN Kn fun x => (s x).val + 2 * (t x).val)) &&
        (!useTwo || listTorsion (valuesList (pendantLoopN Kn fun x => (s x).val + 2 * (t x).val)))) ||
      P s t

/-- **The check over a core.** -/
def phaseCheck (Kn : Fin n → Fin n → ℕ) (useTwo : Bool)
    (P : (Fin n → ZMod 2) → (Fin n → ZMod 2) → Bool) : Bool :=
  allVec n (phaseBody Kn useTwo P)

theorem pathN_eq (Kn : Fin n → Fin n → ℕ) (s : Fin n → ZMod 2) :
    pathN Kn (fun x => (s x).val) = pathS (castK Kn) (fun x => 2 * lift (s x)) := by
  funext x y
  simp only [pathN, pathS, usN_ofFn]
  congr 1; congr 1; funext z; congr 1
  push_cast [castK]; rfl

theorem pendantN_eq (Kn : Fin n → Fin n → ℕ) (s t : Fin n → ZMod 2) :
    pendantN Kn (fun x => (s x).val + 2 * (t x).val) = pendantE (castK Kn) (deltaOf s t) := by
  funext x
  simp only [pendantN, pendantE, usN_ofFn]
  congr 1; congr 1; funext z; congr 1
  push_cast [castK]; simp only [dkdExponent, deltaOf, lift]; rfl

theorem pendantLoopN_eq (Kn : Fin n → Fin n → ℕ) (s t : Fin n → ZMod 2) :
    pendantLoopN Kn (fun x => (s x).val + 2 * (t x).val) =
      pendantLoopE (castK Kn) (deltaOf s t) := by
  funext x
  simp only [pendantLoopN, pendantLoopE, usN_ofFn]
  congr 1; congr 1; funext z; congr 1
  push_cast [castK]; simp only [dkdExponent, deltaOf, lift]; rfl

omit [NeZero n] in
theorem two_mul_deltaOf (s t : Fin n → ZMod 2) :
    (fun x => 2 * deltaOf s t x) = fun x => 2 * lift (s x) := by
  funext x; exact two_mul_eq_of_bits _ _

/-- **Soundness of the check.** If the check passes, then for every `δ` with `δ 0 = 0` whose
values of `F₃` and `F₁` (and of `F₂` if `useTwo`) are torsion, `P s t` holds for the bits of
`δ = s + 2 t`. -/
theorem phaseCheck_sound {Kn : Fin n → Fin n → ℕ} {useTwo : Bool}
    {P : (Fin n → ZMod 2) → (Fin n → ZMod 2) → Bool} (hc : phaseCheck Kn useTwo P = true)
    (δ : Fin n → ZMod 4) (h0 : δ 0 = 0)
    (h3 : HasTorsionRatios (pathValue (ofExponents (dkdExponent (castK Kn) δ))))
    (h1 : HasTorsionRatios (pendantValue (ofExponents (dkdExponent (castK Kn) δ))))
    (h2 : useTwo = true → HasTorsionRatios (pendantLoopValue (ofExponents (dkdExponent (castK Kn) δ)))) :
    ∃ s t : Fin n → ZMod 2, δ = deltaOf s t ∧ P s t = true := by
  choose s t hst using fun x => bits_of_zmod4 (δ x)
  have hδ : δ = deltaOf s t := funext hst
  have hs0 : s 0 = 0 ∧ t 0 = 0 := by
    have := hst 0; rw [h0] at this
    revert this; generalize s 0 = a; generalize t 0 = b; revert a b; decide
  refine ⟨s, t, hδ, ?_⟩
  subst hδ
  have hσ : passSigmaN Kn (fun x => (s x).val) = true := by
    have := passSigma_of_torsion (castK Kn) (deltaOf s t) h3
    rw [two_mul_deltaOf] at this
    simpa [passSigmaN, passSigma, pathN_eq] using this
  have hp1 : listTorsion (valuesList (pendantN Kn fun x => (s x).val + 2 * (t x).val)) = true := by
    rw [pendantN_eq]; exact passOne_of_torsion _ _ h1
  have hp2 : useTwo = true →
      listTorsion (valuesList (pendantLoopN Kn fun x => (s x).val + 2 * (t x).val)) = true := by
    intro hu; rw [pendantLoopN_eq]; exact passTwo_of_torsion _ _ (h2 hu)
  have hb := allVec_spec n _ hc s
  simp only [phaseBody, hσ, hs0.1, ne_eq, not_true_eq_false, decide_false, Bool.not_true,
    Bool.or_false, Bool.false_or] at hb
  have hb2 := allVec_spec n _ hb t
  simp only [hs0.2, hp1, ne_eq, not_true_eq_false, decide_false, Bool.false_or,
    Bool.true_and] at hb2
  cases hu : useTwo
  · simpa [hu] using hb2
  · simpa [hu, hp2 hu] using hb2

end Check

/-! ### From a labelled core to the check -/

section Labelled

variable {C : Type} [Fintype C] {n : ℕ} [NeZero n]

/-- **The check applied to a matrix of the lemma with a labelled core.** If the check over the
core passes and the values of `F₃`, `F₁` (and `F₂` if asked) of `M` are torsion, then the phases
are `i ^ (s + 2 t)` for bits `s, t` with `P s t`, and `M` after the labelling is `D K D`. -/
theorem labelled_check {M : Matrix C C ℂ} {o : C} (hM : IsQuaternaryTwinnedHadamard M)
    (h00 : M o o = 1) {σ : Fin n ≃ C} (hσ : σ 0 = o) {Kx : Fin n → Fin n → ZMod 4}
    {Kn : Fin n → Fin n → ℕ} (hKn : Kx = castK Kn) (hK : IsLabelledCore M o σ (ofExponents Kx))
    {useTwo : Bool} {P : (Fin n → ZMod 2) → (Fin n → ZMod 2) → Bool}
    (hc : phaseCheck Kn useTwo P = true)
    (h3 : HasTorsionRatios (pathValue M)) (h1 : HasTorsionRatios (pendantValue M))
    (h2 : useTwo = true → HasTorsionRatios (pendantLoopValue M)) :
    ∃ s t : Fin n → ZMod 2, (∀ x, M (σ x) o = cpow (deltaOf s t x)) ∧
      M.submatrix σ σ = ofExponents (dkdExponent Kx (deltaOf s t)) ∧ P s t = true := by
  obtain ⟨δ, hδ, hsub⟩ := exists_delta hM h00 hσ hK
  have h0 := delta_zero h00 hσ hδ
  subst hKn
  obtain ⟨s, t, rfl, hP⟩ := phaseCheck_sound hc δ h0
    (by rw [← hsub, pathValue_submatrix]; exact hasTorsionRatios_comp h3 _)
    (by rw [← hsub, pendantValue_submatrix]; exact hasTorsionRatios_comp h1 _)
    (fun hu => by rw [← hsub, pendantLoopValue_submatrix]; exact hasTorsionRatios_comp (h2 hu) _)
  exact ⟨s, t, hδ, hsub, hP⟩

/-- Group type from the check. -/
theorem isOfGroupType_of_check {M : Matrix C C ℂ} {o : C} (hM : IsQuaternaryTwinnedHadamard M)
    (h00 : M o o = 1) {σ : Fin n ≃ C} (hσ : σ 0 = o) {Kx : Fin n → Fin n → ZMod 4}
    {Kn : Fin n → Fin n → ℕ} (hKn : Kx = castK Kn) (hK : IsLabelledCore M o σ (ofExponents Kx))
    {useTwo : Bool} {P : (Fin n → ZMod 2) → (Fin n → ZMod 2) → Bool}
    (hc : phaseCheck Kn useTwo P = true)
    (hP : ∀ s t, P s t = true → IsOfGroupType (ofExponents (dkdExponent Kx (deltaOf s t))))
    (h3 : HasTorsionRatios (pathValue M)) (h1 : HasTorsionRatios (pendantValue M))
    (h2 : useTwo = true → HasTorsionRatios (pendantLoopValue M)) : IsOfGroupType M := by
  obtain ⟨s, t, -, hsub, hPst⟩ := labelled_check hM h00 hσ hKn hK hc h3 h1 h2
  have := (equivalentHere_submatrix M σ).isOfGroupType
  rw [hsub] at this
  exact this (hP s t hPst)

end Labelled

end SymPlGH.Paper.OrderEightSteps
