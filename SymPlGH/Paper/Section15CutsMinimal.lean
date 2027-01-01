module

public import SymPlGH.Paper.Section15CutsAlgebra

/-!
# Section 15.12, clause (CU): the cuts under a projection are finitely many, and the elements are scalars on them

Let `𝒞` be a set of central elements of an algebra of numberings `N` with a dagger Frobenius product, which
contains the unit and is closed under sums, multiples and products. In the coordinates given by the units
`q_l` of the simple summands of `N` every central element is `∑_l c_l q_l` with unique numbers `c_l`
(`summandCoef`), and the operations of `N` act on these coordinates pointwise. Two summands are joined by `𝒞` when
every element of `𝒞` has the same coordinate at both (`SameOn`); the sum of the units of a class is an element
of `𝒞` (`classUnit_mem`). For a projection `k ∈ 𝒞` the minimal projections of `𝒞` below `k`, the cuts under
`k` (`IsCutOf`), are the sums of the units of the classes inside `k`.

* `cuts_of_algebra`: **the cuts under `k` are finitely many orthogonal projections with the sum `k`, and every
  element of `𝒞` is a scalar on each of them.**
* `printedCuts_cuts`: the same for the algebra `𝒞` of the cuts of Section 15.8 (clause (CU)), for every
  projection `k` of `𝒞`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Paper.StepsNumberedAlgebra
open scoped Matrix Kronecker ComplexOrder Classical

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {K : Type} [Fintype K] [DecidableEq K] (A : NumAlg K) (frob : IsFrobenius A) (Sm : Summands A)

/-! ### Coordinates of central elements in the units of the summands -/

theorem numMul_assoc (x y z : K → ℂ) : A.mul (A.mul x y) z = A.mul x (A.mul y z) := by
  rw [mul_eq_mulVec A (A.mul x y), numLmul_mul, mul_eq_mulVec A x (A.mul y z), mul_eq_mulVec A y z,
    Matrix.mulVec_mulVec]

theorem numMul_sum_left {ι : Type} (s : Finset ι) (c : ι → ℂ) (f : ι → K → ℂ) (y : K → ℂ) :
    A.mul (∑ i ∈ s, c i • f i) y = ∑ i ∈ s, c i • A.mul (f i) y := by
  rw [mul_eq_mulVec, numLeftMulM_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [numLeftMulM_smul, Matrix.smul_mulVec, mul_eq_mulVec]

/-- The coordinates of a central element in the units of the summands. -/
def summandCoef (z : K → ℂ) : Sm.ι → ℂ :=
  if hz : A.IsCentralNum z then Classical.choose (Sm.span z hz) else 0

theorem summandCoef_spec {z : K → ℂ} (hz : A.IsCentralNum z) : z = ∑ l, summandCoef A Sm z l • Sm.q l := by
  unfold summandCoef
  rw [dif_pos hz]
  exact Classical.choose_spec (Sm.span z hz)

theorem mul_q_of_span {z : K → ℂ} {c : Sm.ι → ℂ} (h : z = ∑ l, c l • Sm.q l) (l : Sm.ι) :
    A.mul z (Sm.q l) = c l • Sm.q l := by
  rw [h, numMul_sum_left]
  simp only [Sm.orth, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The coordinates are unique.** -/
theorem summandCoef_of_span {z : K → ℂ} (hz : A.IsCentralNum z) {c : Sm.ι → ℂ} (h : z = ∑ l, c l • Sm.q l)
    (l : Sm.ι) : summandCoef A Sm z l = c l := by
  have e := (mul_q_of_span A Sm (summandCoef_spec A Sm hz) l).symm.trans (mul_q_of_span A Sm h l)
  exact smul_left_injective ℂ (Sm.ne l) e

theorem central_of_span (c : Sm.ι → ℂ) : A.IsCentralNum (∑ l, c l • Sm.q l) :=
  central_sum A _ fun l _ => central_smul A _ (Sm.central l)

theorem eq_of_coef {z w : K → ℂ} (hz : A.IsCentralNum z) (hw : A.IsCentralNum w)
    (h : ∀ l, summandCoef A Sm z l = summandCoef A Sm w l) : z = w := by
  rw [summandCoef_spec A Sm hz, summandCoef_spec A Sm hw]
  simp only [h]

theorem summandCoef_add {z w : K → ℂ} (hz : A.IsCentralNum z) (hw : A.IsCentralNum w) (l : Sm.ι) :
    summandCoef A Sm (z + w) l = summandCoef A Sm z l + summandCoef A Sm w l := by
  refine summandCoef_of_span A Sm (central_add A hz hw) (c := fun l => summandCoef A Sm z l + summandCoef A Sm w l) ?_ l
  conv_lhs => rw [summandCoef_spec A Sm hz, summandCoef_spec A Sm hw]
  rw [← Finset.sum_add_distrib]
  simp only [add_smul]

theorem summandCoef_smul (a : ℂ) {z : K → ℂ} (hz : A.IsCentralNum z) (l : Sm.ι) :
    summandCoef A Sm (a • z) l = a * summandCoef A Sm z l := by
  refine summandCoef_of_span A Sm (central_smul A a hz) (c := fun l => a * summandCoef A Sm z l) ?_ l
  conv_lhs => rw [summandCoef_spec A Sm hz]
  rw [Finset.smul_sum]
  simp only [smul_smul]

theorem summandCoef_sum {ι : Type} (s : Finset ι) {f : ι → K → ℂ} (hf : ∀ i, A.IsCentralNum (f i)) (l : Sm.ι) :
    summandCoef A Sm (∑ i ∈ s, f i) l = ∑ i ∈ s, summandCoef A Sm (f i) l := by
  refine summandCoef_of_span A Sm (central_sum A s fun i _ => hf i) (c := fun l => ∑ i ∈ s, summandCoef A Sm (f i) l) ?_ l
  conv_lhs => rw [Finset.sum_congr rfl fun i _ => summandCoef_spec A Sm (hf i)]
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul]

theorem summandCoef_mul {z w : K → ℂ} (hz : A.IsCentralNum z) (hw : A.IsCentralNum w) (l : Sm.ι) :
    summandCoef A Sm (A.mul z w) l = summandCoef A Sm z l * summandCoef A Sm w l := by
  have e1 : A.mul (A.mul z w) (Sm.q l) = (summandCoef A Sm z l * summandCoef A Sm w l) • Sm.q l := by
    rw [numMul_assoc, mul_q_of_span A Sm (summandCoef_spec A Sm hw), mul_eq_mulVec, Matrix.mulVec_smul,
      ← mul_eq_mulVec, mul_q_of_span A Sm (summandCoef_spec A Sm hz), smul_smul, mul_comm]
  have e2 := mul_q_of_span A Sm (summandCoef_spec A Sm (central_mul A hz hw)) l
  exact smul_left_injective ℂ (Sm.ne l) (e2.symm.trans e1)

theorem summandCoef_numOne (l : Sm.ι) : summandCoef A Sm (numOne A) l = 1 :=
  summandCoef_of_span A Sm (central_numOne A) (c := fun _ => 1) (by rw [← Sm.sum]; simp) l

theorem summandCoef_zero (l : Sm.ι) : summandCoef A Sm 0 l = 0 :=
  summandCoef_of_span A Sm (central_zero A) (c := fun _ => 0) (by simp) l

include frob in
theorem numStar_q (l : Sm.ι) : numStar A (Sm.q l) = Sm.q l :=
  lmul_injective A (numStar_inN A _) (Sm.central l).1 (by rw [← leftMulM_numStar A frob, Sm.herm])

include frob in
theorem numStar_span (c : Sm.ι → ℂ) : numStar A (∑ l, c l • Sm.q l) = ∑ l, star (c l) • Sm.q l := by
  refine lmul_injective A (numStar_inN A _) (central_of_span A Sm _).1 ?_
  rw [← leftMulM_numStar A frob, numLeftMulM_sum, numLeftMulM_sum, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [numLeftMulM_smul, numLeftMulM_smul, Matrix.conjTranspose_smul, Sm.herm]

include frob in
theorem summandCoef_numStar {z : K → ℂ} (hz : A.IsCentralNum z) (l : Sm.ι) :
    summandCoef A Sm (numStar A z) l = star (summandCoef A Sm z l) := by
  refine summandCoef_of_span A Sm (central_numStar A frob hz) (c := fun l => star (summandCoef A Sm z l)) ?_ l
  conv_lhs => rw [summandCoef_spec A Sm hz]
  exact numStar_span A frob Sm _

/-! ### The classes of summands joined by a set of central elements -/

variable (Cs : (K → ℂ) → Prop)

/-- Two summands carry the same coordinate for every element of `𝒞`. -/
def SameOn (l l' : Sm.ι) : Prop := ∀ z, Cs z → summandCoef A Sm z l = summandCoef A Sm z l'

/-- **A projection of `𝒞`**: an element of `𝒞` equal to its square and to its adjoint. -/
def IsProjIn (e : K → ℂ) : Prop := Cs e ∧ A.mul e e = e ∧ numStar A e = e

/-- **A cut under `k`**: a minimal projection of `𝒞` below `k`. -/
def IsCutOf (k e : K → ℂ) : Prop :=
  IsProjIn A Cs e ∧ e ≠ 0 ∧ A.mul e k = e ∧ ∀ f, IsProjIn A Cs f → A.mul f e = f → f = 0 ∨ f = e

/-- The sum of the units of the summands of the class of `l₀`. -/
def classUnit (l₀ : Sm.ι) : K → ℂ := ∑ l, (if SameOn A Sm Cs l l₀ then (1 : ℂ) else 0) • Sm.q l

variable {Cs}
variable (hC : ∀ z, Cs z → A.IsCentralNum z) (hone : Cs (numOne A))
  (hadd : ∀ z w, Cs z → Cs w → Cs (z + w)) (hsmul : ∀ (a : ℂ) z, Cs z → Cs (a • z))
  (hmul : ∀ z w, Cs z → Cs w → Cs (A.mul z w))

include hC hone hadd hsmul hmul in
/-- A summand outside the class of `l₀` is cut off by an element of `𝒞` that is `1` on the class. -/
theorem exists_classSeparating (l₀ : Sm.ι) :
    ∀ T : Finset Sm.ι, ∃ z, Cs z ∧ (∀ l, SameOn A Sm Cs l l₀ → summandCoef A Sm z l = 1) ∧
      ∀ β ∈ T, ¬ SameOn A Sm Cs β l₀ → summandCoef A Sm z β = 0 := by
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨numOne A, hone, fun l _ => summandCoef_numOne A Sm l, by simp⟩
  | insert β T _ ih =>
    obtain ⟨z, hz, h1, h0⟩ := ih
    by_cases hβ : SameOn A Sm Cs β l₀
    · exact ⟨z, hz, h1, fun β' hβ' hn => by
        rcases Finset.mem_insert.1 hβ' with rfl | h
        · exact absurd hβ hn
        · exact h0 β' h hn⟩
    · obtain ⟨w, hw, hne⟩ : ∃ w, Cs w ∧ summandCoef A Sm w β ≠ summandCoef A Sm w l₀ := by
        by_contra hcon
        push Not at hcon
        exact hβ hcon
      set g := (summandCoef A Sm w l₀ - summandCoef A Sm w β)⁻¹ • (w + (-summandCoef A Sm w β) • numOne A) with hg
      have hgC : Cs g := hsmul _ _ (hadd _ _ hw (hsmul _ _ hone))
      have hgc : ∀ l, summandCoef A Sm g l = (summandCoef A Sm w l₀ - summandCoef A Sm w β)⁻¹ * (summandCoef A Sm w l - summandCoef A Sm w β) := by
        intro l
        rw [hg, summandCoef_smul A Sm _ (central_add A (hC w hw) (central_smul A _ (central_numOne A))),
          summandCoef_add A Sm (hC w hw) (central_smul A _ (central_numOne A)),
          summandCoef_smul A Sm _ (central_numOne A), summandCoef_numOne]
        ring
      have hd : summandCoef A Sm w l₀ - summandCoef A Sm w β ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      refine ⟨A.mul g z, hmul _ _ hgC hz, fun l hl => ?_, fun β' hβ' hn => ?_⟩
      · rw [summandCoef_mul A Sm (hC g hgC) (hC z hz), h1 l hl, hgc, hl w hw, inv_mul_cancel₀ hd, mul_one]
      · rw [summandCoef_mul A Sm (hC g hgC) (hC z hz)]
        rcases Finset.mem_insert.1 hβ' with rfl | h
        · rw [hgc, sub_self, mul_zero, zero_mul]
        · rw [h0 β' h hn, mul_zero]

include hC hone hadd hsmul hmul in
/-- **The sum of the units of a class lies in `𝒞`.** -/
theorem classUnit_mem (l₀ : Sm.ι) : Cs (classUnit A Sm Cs l₀) := by
  obtain ⟨z, hz, h1, h0⟩ := exists_classSeparating A Sm hC hone hadd hsmul hmul l₀ Finset.univ
  have e : z = classUnit A Sm Cs l₀ := by
    refine eq_of_coef A Sm (hC z hz) (central_of_span A Sm _) fun l => ?_
    rw [classUnit, summandCoef_of_span A Sm (central_of_span A Sm _) rfl l]
    by_cases hl : SameOn A Sm Cs l l₀
    · rw [if_pos hl, h1 l hl]
    · rw [if_neg hl, h0 l (Finset.mem_univ l) hl]
  rw [← e]; exact hz

theorem sameOn_refl (l : Sm.ι) : SameOn A Sm Cs l l := fun _ _ => rfl

theorem sameOn_symm {l l' : Sm.ι} (h : SameOn A Sm Cs l l') : SameOn A Sm Cs l' l := fun z hz => (h z hz).symm

theorem sameOn_trans {l l' l'' : Sm.ι} (h : SameOn A Sm Cs l l') (h' : SameOn A Sm Cs l' l'') :
    SameOn A Sm Cs l l'' := fun z hz => (h z hz).trans (h' z hz)

theorem summandCoef_classUnit (l₀ l : Sm.ι) :
    summandCoef A Sm (classUnit A Sm Cs l₀) l = if SameOn A Sm Cs l l₀ then 1 else 0 :=
  summandCoef_of_span A Sm (central_of_span A Sm _) rfl l

theorem summandCoef_proj {e : K → ℂ} (he : A.IsCentralNum e) (hee : A.mul e e = e) (l : Sm.ι) :
    summandCoef A Sm e l = 0 ∨ summandCoef A Sm e l = 1 := by
  have h := summandCoef_mul A Sm he he l
  rw [hee] at h
  have : summandCoef A Sm e l * (summandCoef A Sm e l - 1) = 0 := by rw [mul_sub, ← h]; ring
  rcases mul_eq_zero.1 this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

include frob hC hone hadd hsmul hmul in
theorem classUnit_isProj (l₀ : Sm.ι) : IsProjIn A Cs (classUnit A Sm Cs l₀) := by
  have hc : A.IsCentralNum (classUnit A Sm Cs l₀) := central_of_span A Sm _
  refine ⟨classUnit_mem A Sm hC hone hadd hsmul hmul l₀, ?_, ?_⟩
  · refine eq_of_coef A Sm (central_mul A hc hc) hc fun l => ?_
    rw [summandCoef_mul A Sm hc hc, summandCoef_classUnit]; split_ifs <;> simp
  · refine eq_of_coef A Sm (central_numStar A frob hc) hc fun l => ?_
    rw [summandCoef_numStar A frob Sm hc, summandCoef_classUnit]; split_ifs <;> simp

include frob Sm hC hone hadd hsmul hmul in
/-- **The cuts under a projection `k` of `𝒞`** (clause (CU)): the minimal projections of `𝒞` below `k` are
finitely many orthogonal projections with the sum `k`, and every element of `𝒞` is a scalar on each of them. -/
theorem cuts_of_algebra {k : K → ℂ} (hk : IsProjIn A Cs k) :
    ∃ S : Finset (K → ℂ), (∀ e, IsCutOf A Cs k e ↔ e ∈ S) ∧
      (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → A.mul e e' = 0) ∧ ∑ e ∈ S, e = k ∧
      ∀ z, Cs z → ∀ e ∈ S, ∃ c : ℂ, A.mul z e = c • e := by
  have hkc := hC k hk.1
  set E := classUnit A Sm Cs with hE
  have hEc : ∀ l₀, A.IsCentralNum (E l₀) := fun l₀ => central_of_span A Sm _
  set Kset := Finset.univ.filter fun l => summandCoef A Sm k l = 1 with hKset
  have hk01 := summandCoef_proj A Sm hkc hk.2.1
  -- coordinates of a cut class
  have hEne : ∀ l₀, E l₀ ≠ 0 := by
    intro l₀ h
    have := summandCoef_classUnit A Sm (Cs := Cs) l₀ l₀
    rw [← hE, h, summandCoef_zero, if_pos (sameOn_refl A Sm l₀)] at this
    exact zero_ne_one this
  have hEk : ∀ l₀ ∈ Kset, A.mul (E l₀) k = E l₀ := by
    intro l₀ hl₀
    have hl₀' : summandCoef A Sm k l₀ = 1 := (Finset.mem_filter.1 hl₀).2
    refine eq_of_coef A Sm (central_mul A (hEc l₀) hkc) (hEc l₀) fun l => ?_
    rw [summandCoef_mul A Sm (hEc l₀) hkc, hE, summandCoef_classUnit]
    split_ifs with hl
    · rw [hl k hk.1, hl₀', one_mul]
    · rw [zero_mul]
  have hmin : ∀ l₀, ∀ f, IsProjIn A Cs f → A.mul f (E l₀) = f → f = 0 ∨ f = E l₀ := by
    intro l₀ f hf hfe
    have hfc := hC f hf.1
    have hcf : ∀ l, summandCoef A Sm f l = summandCoef A Sm f l * (if SameOn A Sm Cs l l₀ then 1 else 0) := by
      intro l
      have : summandCoef A Sm (A.mul f (E l₀)) l = summandCoef A Sm f l := by rw [hfe]
      rw [summandCoef_mul A Sm hfc (hEc l₀), hE, summandCoef_classUnit] at this
      exact this.symm
    rcases summandCoef_proj A Sm hfc hf.2.1 l₀ with h0 | h1
    · left
      refine eq_of_coef A Sm hfc (central_zero A) fun l => ?_
      rw [summandCoef_zero, hcf l]
      split_ifs with hl
      · rw [mul_one, hl f hf.1, h0]
      · rw [mul_zero]
    · right
      refine eq_of_coef A Sm hfc (hEc l₀) fun l => ?_
      rw [hE, summandCoef_classUnit, hcf l]
      split_ifs with hl
      · rw [mul_one, hl f hf.1, h1]
      · rw [mul_zero]
  have hcut : ∀ l₀ ∈ Kset, IsCutOf A Cs k (E l₀) := fun l₀ hl₀ =>
    ⟨classUnit_isProj A frob Sm hC hone hadd hsmul hmul l₀, hEne l₀, hEk l₀ hl₀, hmin l₀⟩
  have hclass : ∀ l₀ l, SameOn A Sm Cs l l₀ → E l = E l₀ := by
    intro l₀ l hl
    refine eq_of_coef A Sm (hEc l) (hEc l₀) fun l' => ?_
    rw [hE, summandCoef_classUnit, summandCoef_classUnit]
    by_cases h1 : SameOn A Sm Cs l' l
    · rw [if_pos h1, if_pos (sameOn_trans A Sm h1 hl)]
    · rw [if_neg h1, if_neg fun h2 => h1 (sameOn_trans A Sm h2 (sameOn_symm A Sm hl))]
  refine ⟨Kset.image E, fun e => ⟨fun ⟨he, hne, hek, hm⟩ => ?_, fun he => ?_⟩, ?_, ?_, ?_⟩
  · -- every cut is the unit of a class inside `k`
    have hec := hC e he.1
    obtain ⟨l₀, hl₀⟩ : ∃ l₀, summandCoef A Sm e l₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (eq_of_coef A Sm hec (central_zero A) fun l => by rw [hcon l, summandCoef_zero])
    have he1 : summandCoef A Sm e l₀ = 1 := (summandCoef_proj A Sm hec he.2.1 l₀).resolve_left hl₀
    have hkl : summandCoef A Sm k l₀ = 1 := by
      have : summandCoef A Sm (A.mul e k) l₀ = summandCoef A Sm e l₀ := by rw [hek]
      rw [summandCoef_mul A Sm hec hkc, he1, one_mul] at this
      exact this
    have hle : A.mul (E l₀) e = E l₀ := by
      refine eq_of_coef A Sm (central_mul A (hEc l₀) hec) (hEc l₀) fun l => ?_
      rw [summandCoef_mul A Sm (hEc l₀) hec, hE, summandCoef_classUnit]
      split_ifs with hl
      · rw [hl e he.1, he1, one_mul]
      · rw [zero_mul]
    rcases hm (E l₀) (classUnit_isProj A frob Sm hC hone hadd hsmul hmul l₀) hle with h0 | h1
    · exact absurd h0 (hEne l₀)
    · exact Finset.mem_image.2 ⟨l₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkl⟩, h1⟩
  · obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.1 he
    exact hcut l₀ hl₀
  · -- orthogonality
    intro e he e' he' hne
    obtain ⟨l₀, -, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨l₁, -, rfl⟩ := Finset.mem_image.1 he'
    refine eq_of_coef A Sm (central_mul A (hEc l₀) (hEc l₁)) (central_zero A) fun l => ?_
    rw [summandCoef_mul A Sm (hEc l₀) (hEc l₁), summandCoef_zero, hE, summandCoef_classUnit, summandCoef_classUnit]
    split_ifs with h0 h1
    · exact absurd ((hclass l₀ l h0).symm.trans (hclass l₁ l h1)) hne
    · simp
    · simp
    · simp
  · -- the sum is `k`
    have hsc : ∀ e ∈ Kset.image E, A.IsCentralNum e := by
      intro e he
      obtain ⟨l₀, -, rfl⟩ := Finset.mem_image.1 he
      exact hEc l₀
    refine eq_of_coef A Sm (central_sum A _ hsc) hkc fun l => ?_
    have hsum : summandCoef A Sm (∑ e ∈ Kset.image E, e) l = ∑ e ∈ Kset.image E, summandCoef A Sm e l := by
      have := summandCoef_sum A Sm (Kset.image E) (f := fun e => if A.IsCentralNum e then e else 0)
        (fun e => by split_ifs with h; exact h; exact central_zero A) l
      rw [Finset.sum_congr rfl fun e he => if_pos (hsc e he)] at this
      rw [this]
      exact Finset.sum_congr rfl fun e he => by rw [if_pos (hsc e he)]
    rw [hsum]
    rcases hk01 l with h0 | h1
    · rw [h0]
      refine Finset.sum_eq_zero fun e he => ?_
      obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.1 he
      rw [hE, summandCoef_classUnit, if_neg]
      intro hl
      rw [hl k hk.1, (Finset.mem_filter.1 hl₀).2] at h0
      exact one_ne_zero h0
    · have hlK : l ∈ Kset := Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
      rw [h1, Finset.sum_eq_single (E l)]
      · rw [hE, summandCoef_classUnit, if_pos (sameOn_refl A Sm l)]
      · intro e he hne
        obtain ⟨l₀, -, rfl⟩ := Finset.mem_image.1 he
        rw [hE, summandCoef_classUnit, if_neg]
        intro hl
        exact hne (hclass l₀ l hl).symm
      · intro h
        exact absurd (Finset.mem_image_of_mem E hlK) h
  · -- every element is a scalar on each cut
    intro z hz e he
    obtain ⟨l₀, -, rfl⟩ := Finset.mem_image.1 he
    have hzc := hC z hz
    refine ⟨summandCoef A Sm z l₀, eq_of_coef A Sm (central_mul A hzc (hEc l₀)) (central_smul A _ (hEc l₀)) fun l => ?_⟩
    rw [summandCoef_mul A Sm hzc (hEc l₀), summandCoef_smul A Sm _ (hEc l₀), hE, summandCoef_classUnit]
    split_ifs with hl
    · rw [hl z hz]
    · simp

end Generic

/-! ### The cuts of Section 15.8 -/

section Printed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool)
  {ι : Type} (pcOf : ι → CodeFamily.Tup (shoreFamily M) sort → ℂ)
  (FP : ∀ (c : ι) (T : List Bool), FinePasses (shoreKindCharts M) sort (shoreFineWires M d) (pcOf c) (padded T))

/-- **The cuts under a projection of `𝒞`** (clause (CU)): for a projection `k` of the algebra `𝒞` of the cuts
(Section 15.8), the cuts under `k`, the minimal projections of `𝒞` below `k`, are finitely many orthogonal
central projections with the sum `k`, and every element of `𝒞` is a scalar on each of them. -/
theorem printedCuts_cuts {k : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    (hk : IsProjIn (listNumAlg (shoreFamily M) sort) (PrintedCuts M d sort pcOf FP) k) :
    ∃ S : Finset (CodeFamily.Tup (shoreFamily M) sort → ℂ),
      (∀ e, IsCutOf (listNumAlg (shoreFamily M) sort) (PrintedCuts M d sort pcOf FP) k e ↔ e ∈ S) ∧
      (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → CodeFamily.frameProd (shoreFamily M) sort e e' = 0) ∧ ∑ e ∈ S, e = k ∧
      (∀ e ∈ S, ListCentral M sort e) ∧
      ∀ z, PrintedCuts M d sort pcOf FP z → ∀ e ∈ S, ∃ c : ℂ, CodeFamily.frameProd (shoreFamily M) sort z e = c • e := by
  set A := listNumAlg (shoreFamily M) sort
  have frob := listNumAlg_frobenius (shoreFamily M) sort
  obtain ⟨Sm⟩ := exists_summands A frob
  obtain ⟨h1, hadd, hsmul, hmul, -, -⟩ := printedCuts_algebra M d sort pcOf FP
  have hC : ∀ z, PrintedCuts M d sort pcOf FP z → A.IsCentralNum z := fun z hz =>
    (listCentral_iff_num M sort z).1 hz.1
  have hone : PrintedCuts M d sort pcOf FP (numOne A) := by rw [listNumAlg_numOne]; exact h1
  obtain ⟨S, hS, horth, hsum, hscal⟩ := cuts_of_algebra A frob Sm hC hone hadd hsmul hmul hk
  exact ⟨S, hS, horth, hsum, fun e he => ((hS e).2 he).1.1.1, hscal⟩

end Printed

end SymPlGH.Paper.Section15Steps
