module

public import SymPlGH.Paper.NormalForm.HardnessShore
public import SymPlGH.Paper.NormalForm.HardnessTransport
public import SymPlGH.Paper.Choices.SheetMoments
public import SymPlGH.Paper.Bits
public import SymPlGH.Paper.WithoutMagnitudes

/-!
# One side of a passing run in normal form

Section 20. Let `B` be a purification of a zero-free table `A`
passing the class tests on its rows, `D = copyTable B E E' w w'` a lift of it
(the colour `x` repeated `M(l_x)` times, for multiplicities `M` of the level admissible
for the rows, with positive endpoint factors `w` depending only on the level), `G` a
presentation of `D`, and `J` the map back from `B` to `A`. Read each row `x`
of `A` through one copy `ι x`:

* bit vector and index: the word and core label of `ι x`;
* magnitude `ρ(x) = J(w_x)⁻¹`, a function of the level;
* phase `θ(x) = θ_{ι x}`, the gauge of the presentation.

Then the rows form one side of a normal form (`ShoreRun.nonempty_shoreForm`):
the twin classes are the proportional classes (labels of copies agree exactly
for proportional rows), each class has the same number of rows of each level
(the profile law at degree `0`), the magnitudes are reduced (`J` sends no
element of its group other than `1` to a root of unity), the class profile of
`(s, a)` at degree `d` is `θ_o^d` times the coefficient vector `c_{o,d}` of
Theorem 20.2 for a representative `o`, so the profile law is the test of Theorem 20.2,
and the sign law of Theorem 23.3 for the lift, which is `θ_o^d ∑_{x' ~ o} ξ_{x'}^d M(l_{x'})`
at the label of `o`, gives the sign law, these class sums being nonzero at
active residues since the multiplicities are admissible.

The lifts by admissible multiplicities are `CopyLift` (two shores) and `OrdinaryCopyLift`
(one copy map); the lifts of the runs, with the multiplicities `(c l_x)^k` at an admissible
power, are instances (`LiftData.toCopyLift`, `OrdinaryLiftData.toCopyLift`), and so are the
copy maps with admissible multiplicities `n_ρ` indexed by the magnitudes
(`CopyLift.ofAdmissible`, `OrdinaryCopyLift.ofAdmissible`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Formula SymPlGH.Paper.Choices
open scoped BigOperators

variable {l r : ℕ}

/-- The data of one side of a passing run (the rows): a map back from the
purification `B` to `A`, a lift of `B` with endpoint factors depending only on
the level, a presentation of the lift, the profile law and an admissible power
on the rows. -/
structure ShoreRun (B A : Fin l → Fin r → ℂ) where
  T : BackTransport B A
  m : ℕ
  n : ℕ
  E : Fin m → Fin l
  E' : Fin n → Fin r
  onto : Function.Surjective E
  onto' : Function.Surjective E'
  w : Fin l → ℂ
  w' : Fin r → ℂ
  G : GridPresentation (copyTable B E E' w w')
  hl : 0 < l
  hr : 0 < r
  live : ∀ x y, B x y ≠ 0
  t : Fin l → ℝ
  t_pos : ∀ x, 0 < t x
  w_eq : ∀ x, w x = (t x : ℂ)
  w'_ne_zero : ∀ y, w' y ≠ 0
  w_purified : ∀ x, IsPurified T.π (w x)
  w_level : ∀ x x', w x = w x' → rowLevel B x = rowLevel B x'
  level_w : ∀ x x', rowLevel B x = rowLevel B x' → w x = w x'
  law : RowProfileLaw B
  M : ℝ → ℂ
  mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) = M (rowLevel B x)
  admissible : AdmissibleLevelMultiplicity B M

namespace ShoreRun

variable {B A : Fin l → Fin r → ℂ} (S : ShoreRun B A)

/-- One copy of each row. -/
def ι : Fin l → Fin S.m := Function.surjInv S.onto

theorem E_ι (x : Fin l) : S.E (S.ι x) = x := Function.surjInv_eq S.onto x

theorem hn : 0 < S.n := by
  obtain ⟨j, -⟩ := S.onto' ⟨0, S.hr⟩
  exact Fin.pos j

theorem w_ne_zero (x : Fin l) : S.w x ≠ 0 := by
  rw [S.w_eq]
  exact_mod_cast (S.t_pos x).ne'

/-- The number of bits. -/
abbrev e : ℕ := Fintype.card S.G.Axis

/-- The number of indices. -/
abbrev mC : ℕ := Fintype.card S.G.Core

/-- The numbering of the axes. -/
def eA : S.G.Axis ≃ Fin S.e := Fintype.equivFin _

/-- The numbering of the core labels. -/
def eC : S.G.Core ≃ Fin S.mC := Fintype.equivFin _

/-- A word as a bit vector. -/
def wordBits (u : S.G.Axis → Bool) : Fin S.e → Fin 2 := fun j => boolBit (u (S.eA.symm j))

/-- A bit vector as a word. -/
def bitsWord (s : Fin S.e → Fin 2) : S.G.Axis → Bool := fun j => decide (s (S.eA j) = 1)

theorem wordBits_bitsWord (s : Fin S.e → Fin 2) : S.wordBits (S.bitsWord s) = s := by
  funext j
  simp only [wordBits, bitsWord, Equiv.apply_symm_apply, boolBit_decide]

theorem wordBits_injective : Function.Injective S.wordBits := by
  intro u u' h
  funext j
  have := congrFun h (S.eA j)
  simp only [wordBits, Equiv.symm_apply_apply] at this
  exact boolBit_injective this

theorem wordBits_false : S.wordBits (fun _ => false) = 0 := by
  funext j
  rfl

/-- The bit vector of a row: the word of its copy. -/
def word (x : Fin l) : Fin S.e → Fin 2 := S.wordBits (S.G.leftWord (S.ι x))

/-- The index of a row: the core label of its copy. -/
def index (x : Fin l) : Fin S.mC := S.eC (S.G.leftCore (S.ι x))

/-- The magnitude of a row: `J(w_x)⁻¹`. -/
def μ (x : Fin l) : ℂ := (transport S.T.π S.T.γ (S.w x))⁻¹

/-- The phase of a row: the gauge of its copy. -/
def θ (x : Fin l) : ℂ := S.G.leftPhase (S.ι x)

/-- The signs of words and of bit vectors agree. -/
theorem wordSign_eq (b : S.G.Axis → Bool) (u : S.G.Axis → Bool) :
    wordSign b u = signCharacter (fun j => b (S.eA.symm j)) (S.wordBits u) := by
  unfold wordSign signCharacter
  refine Fintype.prod_equiv S.eA _ _ fun j => ?_
  simp only [wordBits, Equiv.symm_apply_apply]
  cases b j <;> cases u j <;> simp [spin, boolBit]

theorem labels_iff (x x' : Fin l) :
    (S.word x, S.index x) = (S.word x', S.index x') ↔ RowsProportional B x x' := by
  have h := labels_iff_proportional S.G S.onto' S.w_ne_zero S.w'_ne_zero (S.ι x) (S.ι x')
  rw [S.E_ι, S.E_ι] at h
  rw [← h, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨S.eC.injective h2, S.wordBits_injective h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simp only [word, h2], by simp only [index, h1]⟩

theorem μ_eq_iff (x x' : Fin l) : S.μ x = S.μ x' ↔ rowLevel B x = rowLevel B x' := by
  constructor
  · intro h
    apply S.w_level
    exact S.T.transport_injective (S.w_purified x) (S.w_purified x') (inv_injective h)
  · intro h
    simp only [μ, S.level_w x x' h]

theorem onto_labels (s : Fin S.e → Fin 2) (a : Fin S.mC) :
    ∃ x, S.word x = s ∧ S.index x = a := by
  obtain ⟨i, hc, hw⟩ := S.G.left_onto (S.eC.symm a) (S.bitsWord s)
  have h := copy_labels B S.E S.E' S.w S.w' S.G S.hn (S.E_ι (S.E i))
  refine ⟨S.E i, ?_, ?_⟩
  · simp only [word]
    rw [h.2.1, hw, wordBits_bitsWord]
  · simp only [index]
    rw [h.1, hc, Equiv.apply_symm_apply]

theorem μ_ne_zero (x : Fin l) : S.μ x ≠ 0 :=
  inv_ne_zero (transport_ne_zero S.T.injective S.T.positive (S.w_purified x))

theorem μ_reduced (x y : Fin l) (h : IsOfFinOrder (S.μ x / S.μ y)) : S.μ x = S.μ y := by
  have hq := isPurified_div S.T.π (S.w_purified y) (S.w_purified x)
  have e : S.μ x / S.μ y = transport S.T.π S.T.γ (S.w y / S.w x) := by
    rw [transport_div S.T.injective S.T.positive (S.w_purified y) (S.w_purified x), μ, μ,
      inv_div_inv]
  rw [e] at h
  obtain ⟨tors, -⟩ := S.T.eq_of_isOfFinOrder hq h
  have hn := IsOfFinOrder.norm_eq_one tors
  have ht : S.w y / S.w x = ((S.t y / S.t x : ℝ) : ℂ) := by
    rw [S.w_eq, S.w_eq, Complex.ofReal_div]
  rw [ht, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (S.t_pos y) (S.t_pos x))] at hn
  have : S.w y = S.w x := by
    rw [S.w_eq, S.w_eq, (div_eq_one_iff_eq (S.t_pos x).ne').mp hn]
  simp only [μ, this]

theorem θ_torsion (x : Fin l) : IsOfFinOrder (S.θ x) := S.G.leftPhase_torsion _

open Classical in
/-- The number of rows of the class of `o` with magnitude `v`. -/
theorem card_class (o : Fin l) (v : ℂ) :
    Fintype.card {x // (S.word x, S.index x) = (S.word o, S.index o) ∧ S.μ x = v} =
      if h : ∃ z, S.μ z = v then levelCount B o (rowLevel B h.choose) else 0 := by
  rw [Fintype.card_subtype]
  split_ifs with h
  · unfold levelCount
    congr 1
    ext x
    have key : S.μ x = v ↔ rowLevel B x = rowLevel B h.choose := by
      rw [← S.μ_eq_iff, h.choose_spec]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S.labels_iff, key]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨-, hx⟩
    exact h ⟨x, hx⟩

theorem uniform (c c' : (Fin S.e → Fin 2) × Fin S.mC) (v : ℂ) :
    Fintype.card {x // (S.word x, S.index x) = c ∧ S.μ x = v} =
      Fintype.card {x // (S.word x, S.index x) = c' ∧ S.μ x = v} := by
  obtain ⟨o, h1, h2⟩ := S.onto_labels c.1 c.2
  obtain ⟨o', h1', h2'⟩ := S.onto_labels c'.1 c'.2
  have hc : c = (S.word o, S.index o) := by rw [h1, h2]
  have hc' : c' = (S.word o', S.index o') := by rw [h1', h2']
  rw [hc, hc', S.card_class, S.card_class]
  split_ifs with h
  · exact levelCount_eq_of_profileLaw S.law o o' _
  · rfl

open Classical in
/-- The coefficient vector of Theorem 20.2 at the class of `o`, read at the
magnitude `v` (zero off the magnitudes). -/
def profileAt (o : Fin l) (d : ℕ) (v : ℂ) : ℂ :=
  if h : ∃ z, S.μ z = v then rowProfile B o d (rowLevel B h.choose) else 0

/-- The class profile of the class of `o` is `θ_o^d` times its coefficient
vector, `θ_o` the gauge of the representative of the class. -/
theorem classProfile_eq (o : Fin l) (d : ℕ) (v : ℂ) :
    classProfile S.word S.index S.μ S.θ (S.word o) (S.index o) d v =
      S.θ (rowRep B o) ^ d * S.profileAt o d v := by
  classical
  unfold classProfile profileAt
  split_ifs with h
  · unfold rowProfile
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hlab : (S.word x = S.word o ∧ S.index x = S.index o ∧ S.μ x = v) ↔
        (RowsProportional B x o ∧ rowLevel B x = rowLevel B h.choose) := by
      rw [← S.labels_iff, ← S.μ_eq_iff, h.choose_spec, Prod.mk.injEq, and_assoc]
    by_cases hx : RowsProportional B x o ∧ rowLevel B x = rowLevel B h.choose
    · rw [ite_eq_left (hlab.mpr hx), ite_eq_left hx]
      have twin := twin_labels B S.E S.E' S.w S.w' S.G S.hr S.live S.onto' S.t S.t_pos S.w_eq
        (i := S.ι x) (i' := S.ι (rowRep B x)) (by rw [S.E_ι, S.E_ι])
      rw [S.E_ι] at twin
      simp only [θ]
      rw [twin.2.2, rowRep_eq_of_proportional hx.1, mul_pow]
      ring
    · rw [ite_eq_right (fun h' => hx (hlab.mp h')), ite_eq_right hx, mul_zero]
  · rw [mul_zero]
    exact Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => absurd ⟨x, hx.2.2⟩ h

open Classical in
/-- A coefficient vector of the profile law, read at magnitudes. -/
def lawVector (cv : ℝ → ℂ) (v : ℂ) : ℂ :=
  if h : ∃ z, S.μ z = v then cv (rowLevel B h.choose) else 0

theorem profileAt_eq {o : Fin l} {d : ℕ} {ω : ℂ} {cv : ℝ → ℂ} (h : rowProfile B o d = ω • cv) :
    S.profileAt o d = ω • S.lawVector cv := by
  funext v
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold profileAt lawVector
  split_ifs with hv
  · rw [h, Pi.smul_apply, smul_eq_mul]
  · simp

theorem profileAt_zero {o : Fin l} {d : ℕ} (h : rowProfile B o d = 0) : S.profileAt o d = 0 := by
  funext v
  unfold profileAt
  split_ifs
  · rw [h]
    rfl
  · rfl

theorem isOfFinOrder_mul_torsionOrZero {θ ω : ℂ} (hθ : IsOfFinOrder θ) (hω : IsTorsionOrZero ω) :
    IsOfFinOrder (θ * ω) ∨ θ * ω = 0 := by
  rcases hω with rfl | ⟨k, hk, hp⟩
  · right
    rw [mul_zero]
  · left
    exact hθ.mul (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hp⟩)

theorem profileLaw : ∀ d, ∃ π : ℂ → ℂ, ∀ a, ∃ ε : ℂ, (IsOfFinOrder ε ∨ ε = 0) ∧
    classProfile S.word S.index S.μ S.θ 0 a d = ε • π := by
  intro d
  rcases S.law d with zero | ⟨cv, -, hω⟩
  · refine ⟨0, fun a => ⟨0, Or.inr rfl, ?_⟩⟩
    obtain ⟨o, h1, h2⟩ := S.onto_labels 0 a
    funext v
    rw [← h1, ← h2, S.classProfile_eq, S.profileAt_zero (zero o)]
    simp
  · refine ⟨S.lawVector cv, fun a => ?_⟩
    obtain ⟨o, h1, h2⟩ := S.onto_labels 0 a
    obtain ⟨ω, hωt, hωe⟩ := hω o
    refine ⟨S.θ (rowRep B o) ^ d * ω, isOfFinOrder_mul_torsionOrZero ((S.θ_torsion _).pow) hωt, ?_⟩
    funext v
    rw [← h1, ← h2, S.classProfile_eq, S.profileAt_eq hωe]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem signLaw : ∀ d, ∃ b : Fin S.e → Bool, ∀ s a,
    classProfile S.word S.index S.μ S.θ s a d =
      (signCharacter b s : ℂ) • classProfile S.word S.index S.μ S.θ 0 a d := by
  intro d
  by_cases hz : ∀ x, rowProfile B x d = 0
  · refine ⟨fun _ => false, fun s a => ?_⟩
    have zero : ∀ s a, classProfile S.word S.index S.μ S.θ s a d = 0 := by
      intro s a
      obtain ⟨o, h1, h2⟩ := S.onto_labels s a
      funext v
      rw [← h1, ← h2, S.classProfile_eq, S.profileAt_zero (hz o)]
      simp
    rw [zero s a, zero 0 a, smul_zero]
  simp only [not_forall] at hz
  obtain ⟨x₁, hx₁⟩ := hz
  rcases S.law d with zero | ⟨cv, -, hω⟩
  · exact absurd (zero x₁) hx₁
  choose ω hωt hωe using hω
  classical
  set F : ℂ := ∑ L ∈ Finset.univ.image (rowLevel B), cv L * S.M L
  have hval : ∀ x, (∑ x', if RowsProportional B x' x then rowPhase B x' ^ d * S.M (rowLevel B x')
      else 0) = ω x * F := by
    intro x
    rw [classSum_eq_levelSum B x d S.M, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [hωe x, Pi.smul_apply, smul_eq_mul]
    ring
  have hF : F ≠ 0 := by
    intro h0
    apply S.admissible x₁ d hx₁
    rw [hval, h0, mul_zero]
  obtain ⟨b, hb⟩ := S.G.leftMoment d
  refine ⟨fun j => b (S.eA.symm j), fun s a => ?_⟩
  obtain ⟨o, h1, h2⟩ := S.onto_labels s a
  obtain ⟨o₀, h1₀, h2₀⟩ := S.onto_labels 0 a
  have mom : ∀ x, labelMoment S.G.leftCore S.G.leftWord S.G.leftPhase (S.G.leftCore (S.ι x))
      (S.G.leftWord (S.ι x)) d =
        S.G.leftPhase (S.ι (rowRep B x)) ^ d *
          ∑ x', if RowsProportional B x' x then rowPhase B x' ^ d * S.M (rowLevel B x') else 0 :=
    fun x => labelMoment_eq_classSum B S.E S.E' S.w S.w' S.G S.hr S.hn S.live S.onto
      S.onto' S.t S.t_pos S.w_eq S.M S.mult d x
  have hcore : S.G.leftCore (S.ι o) = S.G.leftCore (S.ι o₀) :=
    S.eC.injective (show S.index o = S.index o₀ by rw [h2, h2₀])
  have hword₀ : S.G.leftWord (S.ι o₀) = fun _ => false :=
    S.wordBits_injective (show S.word o₀ = _ by rw [h1₀, S.wordBits_false])
  have key := hb (S.G.leftCore (S.ι o)) (S.G.leftWord (S.ι o))
  rw [mom o, hcore, ← hword₀, mom o₀, S.wordSign_eq, hval, hval] at key
  have key' : (S.θ (rowRep B o) ^ d * ω o) * F =
      (signCharacter (fun j => b (S.eA.symm j)) (S.word o) * (S.θ (rowRep B o₀) ^ d * ω o₀)) *
        F := by
    simp only [θ, word]
    linear_combination key
  rw [h1] at key'
  have rel := mul_right_cancel₀ hF key'
  have hs : classProfile S.word S.index S.μ S.θ s a d = (S.θ (rowRep B o) ^ d * ω o) •
      S.lawVector cv := by
    rw [← h1, ← h2]
    funext v
    rw [S.classProfile_eq, S.profileAt_eq (hωe o)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h0 : classProfile S.word S.index S.μ S.θ 0 a d = (S.θ (rowRep B o₀) ^ d * ω o₀) •
      S.lawVector cv := by
    rw [← h1₀, ← h2₀]
    funext v
    rw [S.classProfile_eq, S.profileAt_eq (hωe o₀)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hs, h0, rel, smul_smul]

/-- **The rows of a passing run are one side of a normal form.** -/
theorem nonempty_shoreForm : Nonempty (ShoreForm S.word S.index S.μ S.θ) :=
  exists_shoreForm ⟨⟨0, S.hl⟩⟩ S.μ_ne_zero S.μ_reduced S.θ_torsion S.uniform
    S.profileLaw S.signLaw

/-- The rows of a passing run are one side of a normal form whose first twin has the magnitude
of a given row. -/
theorem exists_shoreForm_first (x₀ : Fin l) :
    ∃ SF : ShoreForm S.word S.index S.μ S.θ, SF.magnitude ⟨0, SF.twins_pos⟩ = S.μ x₀ :=
  SymPlGH.Paper.exists_shoreForm_at x₀ S.μ_ne_zero S.μ_reduced S.θ_torsion S.uniform
    S.profileLaw S.signLaw

/-- One side of a normal form on the rows whose first twin has the magnitude of `x₀`. -/
def shoreFormAt (x₀ : Fin l) : ShoreForm S.word S.index S.μ S.θ :=
  (S.exists_shoreForm_first x₀).choose

theorem shoreFormAt_magnitude (x₀ : Fin l) :
    (S.shoreFormAt x₀).magnitude ⟨0, (S.shoreFormAt x₀).twins_pos⟩ = S.μ x₀ :=
  (S.exists_shoreForm_first x₀).choose_spec

/-- **The magnitudes relative to a row of least level.** For a row `x₀` of least level, the
magnitude of `x` relative to that of `x₀` is the image under the map back of the magnitude
`ρ(x) = √(l_x / l_min)` of `B` (Section 20.3). -/
theorem μ_div_μ_min (norm : ∀ x x', S.t x ^ 2 * rowLevel B x = S.t x' ^ 2 * rowLevel B x')
    (x₀ : Fin l) (hmin : rowLevel B x₀ = Magnitudes.minRowLevel B) (x : Fin l) :
    S.μ x / S.μ x₀ = transport S.T.π S.T.γ ((Magnitudes.magnitude B x : ℝ) : ℂ) := by
  have e1 : S.μ x / S.μ x₀ = transport S.T.π S.T.γ (S.w x₀ / S.w x) := by
    rw [transport_div S.T.injective S.T.positive (S.w_purified x₀) (S.w_purified x), μ, μ,
      inv_div_inv]
  rw [e1]
  congr 1
  rw [S.w_eq, S.w_eq, ← Complex.ofReal_div, endpoint_ratio S.live S.hr S.t S.t_pos norm x₀ x, hmin]
  unfold Magnitudes.magnitude Magnitudes.levelMagnitude
  rw [Real.sqrt_div' _ (hmin ▸ rowLevel_pos S.live S.hr x₀).le]

end ShoreRun

/-! ### Lifts by admissible multiplicities -/

open SymPlGH.Paper.Magnitudes in
/-- Admissible multiplicities `n_ρ` indexed by the magnitudes (Section 20.3) are admissible as
multiplicities `n(ρ(L))` of the levels. -/
theorem admissibleLevelMultiplicity_of_admissible {B : Fin l → Fin r → ℂ} {n : ℝ → ℕ}
    (adm : Admissible B n) :
    AdmissibleLevelMultiplicity B fun L => (n (levelMagnitude B L) : ℂ) := by
  intro x d act h0
  apply adm.2 x d act
  have e := classSum_eq_levelSum B x d (fun L => (n (levelMagnitude B L) : ℂ))
  refine Eq.trans ?_ (e.symm.trans h0)
  refine Finset.sum_congr rfl fun L _ => ?_
  ring

/-- **A lift by admissible multiplicities** (Section 20.3): copy maps with `M(l_x)` copies of
the row colour `x` and `M'(r_y)` copies of the column colour `y`, for admissible multiplicities
`M`, `M'` of the levels of the two sides, and positive endpoint factors `t_x`, `t'_y` with
`t_x² l_x` and `t'_y² r_y` constant. -/
structure CopyLift (B : Fin l → Fin r → ℂ) where
  m : ℕ
  n : ℕ
  E : Fin m → Fin l
  E' : Fin n → Fin r
  onto : Function.Surjective E
  onto' : Function.Surjective E'
  M : ℝ → ℂ
  M' : ℝ → ℂ
  mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) = M (rowLevel B x)
  mult' : ∀ y, ((Finset.univ.filter fun j => E' j = y).card : ℂ) =
    M' (rowLevel (transposeTable B) y)
  admissible : AdmissibleLevelMultiplicity B M
  admissible' : AdmissibleLevelMultiplicity (transposeTable B) M'
  t : Fin l → ℝ
  t' : Fin r → ℝ
  t_pos : ∀ x, 0 < t x
  t'_pos : ∀ y, 0 < t' y
  t_norm : ∀ x x', t x ^ 2 * rowLevel B x = t x' ^ 2 * rowLevel B x'
  t'_norm : ∀ y y', t' y ^ 2 * rowLevel (transposeTable B) y =
    t' y' ^ 2 * rowLevel (transposeTable B) y'

/-- The lifted table `D(i, j) = B(E i, E' j) t_{E i} t'_{E' j}`. -/
def CopyLift.table {B : Fin l → Fin r → ℂ} (L : CopyLift B) : Fin L.m → Fin L.n → ℂ :=
  copyTable B L.E L.E' (fun x => (L.t x : ℂ)) (fun y => (L.t' y : ℂ))

/-- **A lift of a symmetric table by admissible multiplicities**: one copy map with `M(l_x)`
copies of `x`, for admissible multiplicities `M` of the levels, and one endpoint factor. -/
structure OrdinaryCopyLift {q : ℕ} (B : Fin q → Fin q → ℂ) where
  m : ℕ
  E : Fin m → Fin q
  onto : Function.Surjective E
  M : ℝ → ℂ
  mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) = M (rowLevel B x)
  admissible : AdmissibleLevelMultiplicity B M
  t : Fin q → ℝ
  t_pos : ∀ x, 0 < t x
  t_norm : ∀ x x', t x ^ 2 * rowLevel B x = t x' ^ 2 * rowLevel B x'

/-- The lifted table `D(i, j) = B(E i, E j) t_{E i} t_{E j}`. -/
def OrdinaryCopyLift.table {q : ℕ} {B : Fin q → Fin q → ℂ} (L : OrdinaryCopyLift B) :
    Fin L.m → Fin L.m → ℂ :=
  copyTable B L.E L.E (fun x => (L.t x : ℂ)) (fun x => (L.t x : ℂ))

/-- The lift of a run, with the multiplicities `(c l_x)^k` and `(c' r_y)^k` at an admissible
power, is a lift by admissible multiplicities. -/
def Choices.LiftData.toCopyLift {B : Fin l → Fin r → ℂ} (L : LiftData B) : CopyLift B where
  m := L.m
  n := L.n
  E := L.E
  E' := L.E'
  onto := L.onto
  onto' := L.onto'
  M := fun v => ((L.c * v : ℝ) : ℂ) ^ L.k
  M' := fun v => ((L.c' * v : ℝ) : ℂ) ^ L.k
  mult := L.mult
  mult' := L.mult'
  admissible := admissibleLevelMultiplicity_power L.power.2.1 L.c_pos
  admissible' := admissibleLevelMultiplicity_power L.power.2.2 L.c'_pos
  t := L.t
  t' := L.t'
  t_pos := L.t_pos
  t'_pos := L.t'_pos
  t_norm := L.t_norm
  t'_norm := L.t'_norm

/-- The lift of an ordinary run, with the multiplicities `(c l_x)^k` at an admissible power,
is a lift by admissible multiplicities. -/
def Choices.OrdinaryLiftData.toCopyLift {q : ℕ} {B : Fin q → Fin q → ℂ} (L : OrdinaryLiftData B) :
    OrdinaryCopyLift B where
  m := L.m
  E := L.E
  onto := L.onto
  M := fun v => ((L.c * v : ℝ) : ℂ) ^ L.k
  mult := L.mult
  admissible := admissibleLevelMultiplicity_power L.power.2.1 L.c_pos
  t := L.t
  t_pos := L.t_pos
  t_norm := L.t_norm

theorem Choices.LiftData.toCopyLift_table {B : Fin l → Fin r → ℂ} (L : LiftData B) :
    L.toCopyLift.table = L.table := rfl

theorem Choices.OrdinaryLiftData.toCopyLift_table {q : ℕ} {B : Fin q → Fin q → ℂ}
    (L : OrdinaryLiftData B) : L.toCopyLift.table = L.table := rfl

open SymPlGH.Paper.Magnitudes in
/-- **A lift by admissible multiplicities `n_ρ`, `n'_ρ'` indexed by the magnitudes**
(Section 20.3): copy maps with `n_{ρ(x)}` copies of the row `x` and `n'_{ρ'(y)}` copies of the
column `y`. -/
def CopyLift.ofAdmissible {B : Fin l → Fin r → ℂ} {m n : ℕ} (E : Fin m → Fin l)
    (E' : Fin n → Fin r) (onto : Function.Surjective E) (onto' : Function.Surjective E')
    (ν ν' : ℝ → ℕ) (adm : Admissible B ν) (adm' : Admissible (transposeTable B) ν')
    (mult : ∀ x, (Finset.univ.filter fun i => E i = x).card = ν (magnitude B x))
    (mult' : ∀ y, (Finset.univ.filter fun j => E' j = y).card =
      ν' (magnitude (transposeTable B) y))
    (t : Fin l → ℝ) (t' : Fin r → ℝ) (t_pos : ∀ x, 0 < t x) (t'_pos : ∀ y, 0 < t' y)
    (t_norm : ∀ x x', t x ^ 2 * rowLevel B x = t x' ^ 2 * rowLevel B x')
    (t'_norm : ∀ y y', t' y ^ 2 * rowLevel (transposeTable B) y =
      t' y' ^ 2 * rowLevel (transposeTable B) y') : CopyLift B where
  m := m
  n := n
  E := E
  E' := E'
  onto := onto
  onto' := onto'
  M := fun L => (ν (levelMagnitude B L) : ℂ)
  M' := fun L => (ν' (levelMagnitude (transposeTable B) L) : ℂ)
  mult x := by exact_mod_cast mult x
  mult' y := by exact_mod_cast mult' y
  admissible := admissibleLevelMultiplicity_of_admissible adm
  admissible' := admissibleLevelMultiplicity_of_admissible adm'
  t := t
  t' := t'
  t_pos := t_pos
  t'_pos := t'_pos
  t_norm := t_norm
  t'_norm := t'_norm

open SymPlGH.Paper.Magnitudes in
/-- **A lift of a symmetric table by admissible multiplicities `n_ρ` indexed by the
magnitudes** (Section 20.3): one copy map with `n_{ρ(x)}` copies of `x`. -/
def OrdinaryCopyLift.ofAdmissible {q : ℕ} {B : Fin q → Fin q → ℂ} {m : ℕ} (E : Fin m → Fin q)
    (onto : Function.Surjective E) (ν : ℝ → ℕ) (adm : Admissible B ν)
    (mult : ∀ x, (Finset.univ.filter fun i => E i = x).card = ν (magnitude B x))
    (t : Fin q → ℝ) (t_pos : ∀ x, 0 < t x)
    (t_norm : ∀ x x', t x ^ 2 * rowLevel B x = t x' ^ 2 * rowLevel B x') : OrdinaryCopyLift B where
  m := m
  E := E
  onto := onto
  M := fun L => (ν (levelMagnitude B L) : ℂ)
  mult x := by exact_mod_cast mult x
  admissible := admissibleLevelMultiplicity_of_admissible adm
  t := t
  t_pos := t_pos
  t_norm := t_norm

/-! ### The block without magnitudes -/

theorem presentationOfEq_reduced {m n : ℕ} {D D' : Fin m → Fin n → ℂ} (h : D = D')
    {G : GridPresentation D} (red : G.Reduced) : (presentationOfEq h G).Reduced := by
  subst h
  exact red

theorem presentationOfEq_scale {m n : ℕ} {D D' : Fin m → Fin n → ℂ} (h : D = D')
    (G : GridPresentation D) : (presentationOfEq h G).scale = G.scale := by
  subst h
  rfl

section WithoutMagnitudes

open SymPlGH.Paper.Magnitudes

variable {B : Fin l → Fin r → ℂ}

open Classical in
/-- The row `x` has `n_{ρ(x)}` copies among the colours of the block without magnitudes. -/
theorem card_copyRow (ν : ℝ → ℕ) (x : Fin l) :
    (Finset.univ.filter fun i => copyRow B ν i = x).card = ν (magnitude B x) := by
  rw [Finset.card_filter, sum_copyRow B ν (fun z => if z = x then 1 else 0)]
  simp

/-- Some row has the least level. -/
theorem exists_rowLevel_eq_min (hl : 0 < l) : ∃ x, rowLevel B x = minRowLevel B := by
  unfold minRowLevel
  simp only [hl, ↓reduceDIte]
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) ⟨⟨0, hl⟩, Finset.mem_univ _⟩
    (rowLevel B)
  exact ⟨x, hx.symm⟩

/-- A row of least level. -/
def minRow (B : Fin l → Fin r → ℂ) (hl : 0 < l) : Fin l := (exists_rowLevel_eq_min (B := B) hl).choose

theorem rowLevel_minRow (hl : 0 < l) : rowLevel B (minRow B hl) = minRowLevel B :=
  (exists_rowLevel_eq_min hl).choose_spec

/-- A row of least level has the magnitude `1`. -/
theorem magnitude_minRow (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) :
    magnitude B (minRow B hl) = 1 := by
  unfold magnitude levelMagnitude
  rw [rowLevel_minRow hl]
  exact div_self (Real.sqrt_pos.mpr (minRowLevel_pos hl hr live)).ne'

/-- Endpoint factors with `t_x² l_x` constant keep this when divided by one of them. -/
theorem norm_div_ref {t : Fin l → ℝ} (norm : ∀ x x', t x ^ 2 * rowLevel B x = t x' ^ 2 * rowLevel B x')
    (x₀ : Fin l) (x x' : Fin l) :
    (t x / t x₀) ^ 2 * rowLevel B x = (t x' / t x₀) ^ 2 * rowLevel B x' := by
  rw [div_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, norm x x']

/-- The endpoint factors `1/ρ(x)` of the block without magnitudes have `t_x² l_x` constant. -/
theorem inv_magnitude_sq_mul_rowLevel (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0)
    (x : Fin l) : (magnitude B x)⁻¹ ^ 2 * rowLevel B x = minRowLevel B := by
  have hL := rowLevel_pos live hr x
  have hm := minRowLevel_pos hl hr live
  unfold magnitude levelMagnitude
  rw [inv_div, div_pow, Real.sq_sqrt hm.le, Real.sq_sqrt hL.le]
  field_simp

/-- **The block without magnitudes as a lift by admissible multiplicities** (Section 20.3):
for admissible multiplicities `n_ρ`, `n'_ρ'` the copy maps of `withoutMagnitudes B n n'`, with
the endpoint factors `1/ρ(x)` and `1/ρ'(y)`. -/
def CopyLift.withoutMagnitudes (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0)
    (ν ν' : ℝ → ℕ) (adm : Admissible B ν) (adm' : Admissible (transposeTable B) ν') :
    CopyLift B :=
  CopyLift.ofAdmissible (copyRow B ν) (copyRow (transposeTable B) ν')
    (copyRow_surjective B ν adm.1) (copyRow_surjective (transposeTable B) ν' adm'.1) ν ν' adm adm'
    (card_copyRow ν) (card_copyRow ν') (fun x => (magnitude B x)⁻¹)
    (fun y => (magnitude (transposeTable B) y)⁻¹)
    (fun x => inv_pos.mpr (magnitude_pos hl hr live x))
    (fun y => inv_pos.mpr (magnitude_pos hr hl (fun y x => live x y) y))
    (fun x x' => by
      rw [inv_magnitude_sq_mul_rowLevel hl hr live, inv_magnitude_sq_mul_rowLevel hl hr live])
    (fun y y' => by
      rw [inv_magnitude_sq_mul_rowLevel (B := transposeTable B) hr hl (fun y x => live x y),
        inv_magnitude_sq_mul_rowLevel (B := transposeTable B) hr hl (fun y x => live x y)])

theorem CopyLift.withoutMagnitudes_table (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0)
    (ν ν' : ℝ → ℕ) (adm : Admissible B ν) (adm' : Admissible (transposeTable B) ν') :
    (CopyLift.withoutMagnitudes hl hr live ν ν' adm adm').table =
      Magnitudes.withoutMagnitudes B ν ν' := by
  unfold CopyLift.table Magnitudes.withoutMagnitudes
  simp only [CopyLift.withoutMagnitudes, CopyLift.ofAdmissible, Complex.ofReal_inv]

/-- **The block without magnitudes of a symmetric table as a lift by admissible
multiplicities** (Section 20.3): for admissible multiplicities `n_ρ` the copy map of
`symmetricWithoutMagnitudes B n`, with the endpoint factor `1/ρ(x)`. -/
def OrdinaryCopyLift.withoutMagnitudes {q : ℕ} {B : Fin q → Fin q → ℂ} (hq : 0 < q)
    (live : ∀ x y, B x y ≠ 0) (ν : ℝ → ℕ) (adm : Admissible B ν) : OrdinaryCopyLift B :=
  OrdinaryCopyLift.ofAdmissible (copyRow B ν) (copyRow_surjective B ν adm.1) ν adm
    (card_copyRow ν) (fun x => (magnitude B x)⁻¹)
    (fun x => inv_pos.mpr (magnitude_pos hq hq live x))
    (fun x x' => by
      rw [inv_magnitude_sq_mul_rowLevel hq hq live, inv_magnitude_sq_mul_rowLevel hq hq live])

theorem OrdinaryCopyLift.withoutMagnitudes_table {q : ℕ} {B : Fin q → Fin q → ℂ} (hq : 0 < q)
    (live : ∀ x y, B x y ≠ 0) (ν : ℝ → ℕ) (adm : Admissible B ν) :
    (OrdinaryCopyLift.withoutMagnitudes hq live ν adm).table =
      Magnitudes.symmetricWithoutMagnitudes B ν := by
  unfold OrdinaryCopyLift.table Magnitudes.symmetricWithoutMagnitudes
  simp only [OrdinaryCopyLift.withoutMagnitudes, OrdinaryCopyLift.ofAdmissible, Complex.ofReal_inv]

end WithoutMagnitudes

end SymPlGH.Paper
