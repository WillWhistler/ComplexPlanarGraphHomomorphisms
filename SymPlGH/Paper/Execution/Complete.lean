module

public import SymPlGH.Paper.Execution.Sound
public import SymPlGH.Paper.WithoutMagnitudesForm
public import SymPlGH.Paper.Choices.RankTest
public import SymPlGH.Paper.NormalForm.HardnessBipartiteLift

@[expose] public section

attribute [local simp] Function.swap

/-!
# A normal form passes the second stage and gives a labelling that passes

Section 40, the steps "a normal form passes the second stage" and "a normal form gives a
labelling that passes" of the theorem on the procedure. Let `B` be purified (every entry a root
of unity times a positive rational), without zero entry, with a bipartite normal form `F`, and
let colours be chosen in the twin classes of both sides. Label each twin class by the bit
vector and the index of its colours in `F` (`formClassEquiv`, `formLabelling`). Then, for every
choice of the square roots `κ_j`:

* the labelling of the steps passes the class tests, Step 8 and Step 9 (`steps_of_form`);
* Test 1 (`classTest_of_form`), Test 2 and Test 3 at every degree (`stage2_of_form`) pass;
* the labelling passes (T1) to (T4), for any multiplicities and any order `h'`
  (`passes_of_form`).

The magnitudes of the stage are aligned with those of `F` (`alignedMagnitudes_of_form`): the
row norm of a colour is the square of the modulus of its magnitude in `F` times one constant, and
proportional rows of a purified block differ by a positive rational times a root of unity.
-/

noncomputable section

namespace SymPlGH.Paper.Stages

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Magnitudes SymPlGH.Paper.Procedure
  SymPlGH.Paper.Procedure.BipartiteData SymPlGH.Paper.Choices
open scoped BigOperators

variable {l r : ℕ}

/-! ### The labels of a normal form on the twin classes -/

section FormLabels

variable {T : Fin l → Fin r → ℂ} (F : BipartiteNormalForm T)

/-- The bit vector and index of a row in the form. -/
def formLabel (x : Fin l) : (Fin F.bits → Bool) × Fin F.order := (rw F x, ri F x)

theorem formLabel_eq_iff (x x' : Fin l) :
    formLabel F x = formLabel F x' ↔ RowsProportional T x x' := by
  rw [rowsProportional_iff_form F, formLabel, formLabel, Prod.ext_iff, and_comm]

/-- **The labelling of the twin classes by a normal form**: each class receives the bit vector
and the index of its colours. -/
def formClassEquiv : TwinClass T ≃ (Fin F.bits → Bool) × Fin F.order :=
  Equiv.ofBijective
    (Quotient.lift (formLabel F) fun x x' h => (formLabel_eq_iff F x x').mpr h)
    ⟨fun C C' => Quotient.inductionOn₂ C C' fun x x' h =>
        twinClass_eq_iff.mpr ((formLabel_eq_iff F x x').mp h),
      fun p => ⟨twinClass T (rowOf F p.1 p.2 ⟨0, F.rowTwins_pos⟩), by
        change formLabel F _ = p
        rw [formLabel, rw_rowOf, ri_rowOf]⟩⟩

theorem formClassEquiv_apply (x : Fin l) :
    formClassEquiv F (twinClass T x) = (rw F x, ri F x) := rfl

end FormLabels

/-- The labelling of the classes of the two sides by the bit vectors and indices of a form. -/
abbrev formLabelling {P Q : Type} {T : Fin l → Fin r → ℂ} (F : BipartiteNormalForm T)
    (τ : P ≃ (Fin F.bits → Bool) × Fin F.order) (τ' : Q ≃ (Fin F.bits → Bool) × Fin F.order) :
    ClassLabelling P Q :=
  ⟨F.bits, F.order, F.order_pos, τ, τ'⟩

/-! ### Aligned magnitudes from a normal form -/

/-- **The magnitudes of the stage are aligned** on a purified block with a bipartite normal
form. -/
theorem alignedMagnitudes_of_form {T : Fin l → Fin r → ℂ} (pure : IsPurifiedTable T) (hl : 0 < l)
    (hr : 0 < r) (F : BipartiteNormalForm T) :
    AlignedMagnitudes T fun x => (magnitude T x : ℂ) where
  ne_zero x := magnitude_ne_zero hl hr (live_of_isPurifiedTable pure) x
  twin x x' y hxx' := by
    have live := live_of_isPurifiedTable pure
    obtain ⟨μ, hμ, rows⟩ := hxx'
    have hm := magnitude_of_ratio T rows
    have hm' := magnitude_ne_zero hl hr live x'
    obtain ⟨φ, q, hφ, hq, e⟩ := pure x y
    obtain ⟨φ', q', hφ', hq', e'⟩ := pure x' y
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hq0' : (q' : ℂ) ≠ 0 := by exact_mod_cast hq'.ne'
    have hφ0 := hφ'.isUnit.ne_zero
    have hμe : μ = φ / φ' * ((q / q' : ℚ) : ℂ) := by
      have r0 := rows y
      rw [e, e'] at r0
      push_cast
      field_simp
      linear_combination -r0
    have hnorm : ‖μ‖ = ((q / q' : ℚ) : ℝ) := by
      rw [hμe, norm_mul, norm_div, norm_tors hφ, norm_tors hφ', div_one, one_mul,
        Complex.norm_ratCast, abs_of_pos (by positivity)]
    rw [rows y, hm, hnorm]
    have hy := live x' y
    have e2 : μ * T x' y / T x' y / (((((q / q' : ℚ) : ℝ) * magnitude T x' : ℝ) : ℂ) /
        (magnitude T x' : ℂ)) = φ / φ' := by
      rw [hμe]
      push_cast
      field_simp
    rw [e2]
    exact tors_div hφ hφ'
  reduced x x' hq := by
    have live := live_of_isPurifiedTable pure
    have hp := div_pos (magnitude_pos hl hr live x) (magnitude_pos hl hr live x')
    have e := eq_one_of_pos_of_isOfFinOrder hp (by push_cast; exact hq)
    have := (magnitude_pos hl hr live x').ne'
    have e' : magnitude T x = magnitude T x' := by
      field_simp at e; exact e
    rw [e']
  uniform x x' v := by
    classical
    set g : ℂ → ℝ := fun w => levelMagnitude T (Complex.normSq w * F.rowConst)
    have hg : ∀ z, magnitude T z = g (rm F z) := by
      intro z
      change levelMagnitude T (rowLevel T z) = _
      rw [F.rowLevel_eq z]
      rfl
    have count : ∀ w : Fin l, (Finset.univ.filter fun z => RowsProportional T z w ∧
        (magnitude T z : ℂ) = v).card = ∑ u ∈ (Finset.univ.image (rm F)).filter
          (fun u => (g u : ℂ) = v),
          (Finset.univ.filter fun z => RowsProportional T z w ∧ rm F z = u).card := by
      intro w
      rw [Finset.card_eq_sum_card_fiberwise (f := rm F)]
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hu' := (Finset.mem_filter.mp hu).2
        congr 1
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [hg, h2]; exact hu'⟩, h2⟩
      · intro z hz
        have hz' := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z), ?_⟩
        rw [← hg]; exact hz'.2
    rw [count x, count x']
    exact Finset.sum_congr rfl fun u _ => (alignedMagnitudes_form F).uniform x x' u

/-! ### Invertible matrices of a factored shape -/

section Factor

variable {P Q I : Type} [Fintype P] [Fintype Q] [Fintype I] [DecidableEq P] [DecidableEq Q]
  [DecidableEq I]

/-- A matrix `M(p, q) = α_p β_q R(τ p, τ' q)` with nonzero `α`, `β`, bijections `τ`, `τ'` and an
invertible `R` is invertible. -/
theorem exists_inverse_of_factor (τ : P ≃ I) (τ' : Q ≃ I) (α : P → ℂ) (β : Q → ℂ)
    (hα : ∀ p, α p ≠ 0) (hβ : ∀ q, β q ≠ 0) (R R' : Matrix I I ℂ) (hR : R * R' = 1)
    (M : Matrix P Q ℂ) (hM : ∀ p q, M p q = α p * β q * R (τ p) (τ' q)) :
    ∃ N : Matrix Q P ℂ, M * N = 1 ∧ N * M = 1 := by
  have hR' : R' * R = 1 := mul_eq_one_comm.mp hR
  refine ⟨Matrix.of fun q p => R' (τ' q) (τ p) / (α p * β q), ?_, ?_⟩
  · ext p p''
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    have e : ∀ q, M p q * (R' (τ' q) (τ p'') / (α p'' * β q)) =
        α p / α p'' * (R (τ p) (τ' q) * R' (τ' q) (τ p'')) := by
      intro q
      rw [hM]
      have := hα p''; have := hβ q
      field_simp
    simp_rw [e, ← Finset.mul_sum]
    rw [Equiv.sum_comp τ' (fun i => R (τ p) i * R' i (τ p'')), ← Matrix.mul_apply, hR,
      Matrix.one_apply, Matrix.one_apply]
    by_cases h : p = p''
    · subst h; simp [div_self (hα p)]
    · simp [h, τ.injective.ne h]
  · ext q q''
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    have e : ∀ p, R' (τ' q) (τ p) / (α p * β q) * M p q'' =
        β q'' / β q * (R' (τ' q) (τ p) * R (τ p) (τ' q'')) := by
      intro p
      rw [hM]
      have := hα p; have := hβ q
      field_simp
    simp_rw [e, ← Finset.mul_sum]
    rw [Equiv.sum_comp τ (fun i => R' (τ' q) i * R i (τ' q'')), ← Matrix.mul_apply, hR',
      Matrix.one_apply, Matrix.one_apply]
    by_cases h : q = q''
    · subst h; simp [div_self (hβ q)]
    · simp [h, τ'.injective.ne h]

/-- The matrix `W(κ_1) ⊗ ⋯ ⊗ W(κ_e) ⊗ H` on the labels, for couplings with `κ_j² ≠ 1` and a
Hadamard matrix `H` with root-of-unity entries, has the inverse
`m⁻¹ W(κ)⁻¹ ⊗ (H(a, a')⁻¹)ᵀ`. -/
theorem labelFactor_mul_inverse {e m : ℕ} (κ : Fin e → ℂ) (hκ : ∀ j, 1 - κ j ^ 2 ≠ 0)
    (H : Matrix (Fin m) (Fin m) ℂ) (hH : IsRootHadamard H) (hm : 0 < m) :
    (Matrix.of fun (p q : (Fin e → Bool) × Fin m) => wordFactor κ p.1 q.1 * H p.2 q.2) *
      (Matrix.of fun (q p : (Fin e → Bool) × Fin m) =>
        wordInverse κ q.1 p.1 * (H p.2 q.2)⁻¹ / (m : ℂ)) = 1 := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  ext p p''
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply]
  have e : ∀ (s : Fin e → Bool) (a : Fin m), wordFactor κ p.1 s * H p.2 a *
      (wordInverse κ s p''.1 * (H p''.2 a)⁻¹ / (m : ℂ)) =
      (wordFactor κ p.1 s * wordInverse κ s p''.1) * (H p.2 a * (H p''.2 a)⁻¹ / (m : ℂ)) := by
    intro s a; ring
  simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_wordFactor_mul_wordInverse κ hκ, ← Finset.sum_div, hH.2, Matrix.one_apply]
  by_cases h1 : p.1 = p''.1 <;> by_cases h2 : p.2 = p''.2 <;> simp [h1, h2, hm0, Prod.ext_iff]

end Factor

/-! ### The laws of the steps give the tests of the stage -/

section Abstract

variable {Cl : Type} {e m : ℕ} (τ : Cl ≃ (Fin e → Bool) × Fin m)

/-- **Test 3 from the two laws of the steps**: if the colour profiles are `g_p` times the
profiles of the stage, with roots of unity `g`, and satisfy the profile law and the sign law,
then the nonzero profiles of the stage are multiples of one of them by roots of unity. -/
theorem profileTest_of_laws (hm : 0 < m) (P : Cl → ℝ → ℂ) (g : (Fin e → Bool) × Fin m → ℂ)
    (hg : ∀ p, IsOfFinOrder (g p)) (cp : (Fin e → Bool) × Fin m → ℂ → ℂ)
    (hcp : ∀ p, cp p = g p • onReals (P (τ.symm p)))
    (law : ∃ π : ℂ → ℂ, ∀ a : Fin m, ∃ ε : ℂ, (IsOfFinOrder ε ∨ ε = 0) ∧
      cp (fun _ => false, a) = ε • π)
    (sign : ∃ b : Fin e → Bool, ∀ (s : Fin e → Bool) (a : Fin m),
      cp (s, a) = wordSign b s • cp (fun _ => false, a)) :
    ∃ C₀ : Cl, ∀ C, P C ≠ 0 → ∃ ε : ℂ, IsOfFinOrder ε ∧ P C = ε • P C₀ := by
  classical
  obtain ⟨π, hπ⟩ := law
  obtain ⟨b, hb⟩ := sign
  choose ε hε hεπ using hπ
  set k : Cl → ℂ := fun C => (g (τ C))⁻¹ * wordSign b (τ C).1 * ε (τ C).2
  have hk : ∀ C, P C = k C • fun t : ℝ => π t := by
    intro C
    funext t
    have e1 := congrFun (hcp (τ C)) (t : ℂ)
    rw [Equiv.symm_apply_apply, Pi.smul_apply, onReals_ofReal, smul_eq_mul] at e1
    have e2 := congrFun (hb (τ C).1 (τ C).2) (t : ℂ)
    simp only [Prod.mk.eta] at e2
    rw [hεπ, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at e2
    have hg0 := (hg (τ C)).isUnit.ne_zero
    rw [Pi.smul_apply, smul_eq_mul]
    simp only [k]
    rw [e2] at e1
    have e3 : P C t = (g (τ C))⁻¹ * (wordSign b (τ C).1 * (ε (τ C).2 * π t)) := by
      rw [e1, ← mul_assoc, inv_mul_cancel₀ hg0, one_mul]
    rw [e3]
    ring
  have htor : ∀ C, P C ≠ 0 → IsOfFinOrder (k C) := by
    intro C hC
    rcases hε (τ C).2 with h | h
    · exact ((tors_inv (hg _)).mul (isOfFinOrder_wordSign _ _)).mul h
    · exfalso; apply hC; rw [hk C]; simp [k, h]
  have hne : ∀ C, P C ≠ 0 → k C ≠ 0 := fun C hC => (htor C hC).isUnit.ne_zero
  by_cases hex : ∃ C₀, P C₀ ≠ 0
  · obtain ⟨C₀, hC₀⟩ := hex
    refine ⟨C₀, fun C hC => ⟨k C / k C₀, tors_div (htor C hC) (htor C₀ hC₀), ?_⟩⟩
    rw [hk C, hk C₀, smul_smul, div_mul_cancel₀ _ (hne C₀ hC₀)]
  · push_neg at hex
    exact ⟨τ.symm (fun _ => false, ⟨0, hm⟩), fun C hC => absurd (hex C) hC⟩

/-- **(T4) from the sign law of the steps**: the weighted sums are images of the colour
profiles under a linear form. -/
theorem signTest_of_laws (P : Cl → ℝ → ℂ) (g : (Fin e → Bool) × Fin m → ℂ)
    (cp : (Fin e → Bool) × Fin m → ℂ → ℂ) (hcp : ∀ p, cp p = g p • onReals (P (τ.symm p)))
    (S : Finset ℝ) (n : ℝ → ℕ) (W : (Fin e → Bool) × Fin m → ℂ)
    (hW : ∀ p, W p = g p * ∑ ρ ∈ S, (n ρ : ℂ) * P (τ.symm p) ρ) (b : Fin e → Bool)
    (sign : ∀ (s : Fin e → Bool) (a : Fin m), cp (s, a) = wordSign b s • cp (fun _ => false, a)) :
    ∀ p, W p = wordSign b p.1 * W (fun _ => false, p.2) := by
  have hW' : ∀ p, W p = ∑ ρ ∈ S, (n ρ : ℂ) * cp p ρ := by
    intro p
    rw [hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hcp, Pi.smul_apply, onReals_ofReal, smul_eq_mul]
    ring
  intro p
  rw [hW' p, hW' (fun _ => false, p.2), show p = (p.1, p.2) from rfl, sign, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

end Abstract

/-! ### The labelling of a form passes -/

variable {B : Fin l → Fin r → ℂ} {B' : Fin r → Fin l → ℂ} (c : ChosenColours B)
  (c' : ChosenColours B')

section Form

variable (pure : IsPurifiedTable B) (hl : 0 < l) (hr : 0 < r) (hB' : B' = transposeTable B)
  (F : BipartiteNormalForm B) (τ : TwinClass B ≃ (Fin F.bits → Bool) × Fin F.order)
  (τ' : TwinClass B' ≃ (Fin F.bits → Bool) × Fin F.order)
  (hτ : ∀ x, τ (twinClass B x) = (rw F x, ri F x))
  (hτ' : ∀ y, τ' (twinClass B' y) = (cw F y, ci F y))
  (κ : Fin F.bits → ℂ)
  (hκ : ∀ j, κ j ^ 2 = couplingQuotient c c' (formLabelling F τ τ') j)

include pure hl hr hB' hτ hτ' hκ

/-- **The labelling of a form passes the steps**, for every choice of the square roots. -/
theorem steps_of_form :
    (toLabelling c c' (formLabelling F τ τ') κ).ClassPass ∧
      (toLabelling c c' (formLabelling F τ τ') κ).Step8Pass ∧
      (toLabelling c c' (formLabelling F τ τ') κ).Step9Pass := by
  set L := toLabelling c c' (formLabelling F τ τ') κ
  have hC : L.ClassPass := by
    refine ⟨fun x x' => ?_, fun y y' => ?_, alignedMagnitudes_of_form pure hl hr F, ?_⟩
    · change _ ↔ (τ (twinClass B x)).1 = (τ (twinClass B x')).1 ∧
        (τ (twinClass B x)).2 = (τ (twinClass B x')).2
      rw [hτ, hτ, rowsProportional_iff_form F, and_comm]
    · subst hB'
      change _ ↔ (τ' (twinClass _ y)).1 = (τ' (twinClass _ y')).1 ∧
        (τ' (twinClass _ y)).2 = (τ' (twinClass _ y')).2
      rw [hτ', hτ', rowsProportional_iff_form F.transposeForm, and_comm]
      exact Iff.rfl
    · subst hB'
      exact alignedMagnitudes_of_form (fun y x => pure x y) hr hl F.transposeForm
  have ρel : Relabel F L :=
    { perm := Equiv.refl _
      rowShift := fun _ => false
      colShift := fun _ => false
      rowIdx := Equiv.refl _
      colIdx := Equiv.refl _
      rowWord := fun x => by
        change (τ (twinClass B x)).1 = _
        rw [hτ]; funext j; simp only [relabelWord, Bool.xor_false]; rfl
      colWord := fun y => by
        change (τ' (twinClass B' y)).1 = _
        rw [hτ']; funext j; simp only [relabelWord, Bool.xor_false]; rfl
      rowIndex := fun x => by
        change (τ (twinClass B x)).2 = _
        rw [hτ]; rfl
      colIndex := fun y => by
        change (τ' (twinClass B' y)).2 = _
        rw [hτ']; rfl }
  have hsq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν := hκ
  set P := presentedByOfRelabel F L hC ρel
  obtain ⟨⟨r1, r2⟩, ⟨c1, c2⟩⟩ := colourLaws_of_relabel F L hC ρel
  exact ⟨hC, Labelling.step8Pass_of_presented P hsq,
    Labelling.step9Pass_of_presented P hsq r1 r2 c1 c2⟩

/-- **Test 1 passes** for a block with a normal form. -/
theorem classTest_of_form : ClassTest c c' := by
  have live := live_of_isPurifiedTable pure
  have lv' := live' live hB'
  obtain ⟨-, h8, -⟩ := steps_of_form c c' pure hl hr hB' F τ τ' hτ hτ' κ hκ
  set σ := formLabelling F τ τ'
  set L := toLabelling c c' σ κ
  refine ⟨(Fintype.card_congr τ).trans (Fintype.card_congr τ').symm, ?_⟩
  have hκ1 : ∀ j, 1 - κ j ^ 2 ≠ 0 := by
    intro j h0
    apply h8.coupling_pow_four j
    have e : κ j ^ 2 = 1 := by linear_combination -h0
    change κ j ^ 4 = 1
    rw [show κ j ^ 4 = (κ j ^ 2) ^ 2 by ring, e, one_pow]
  have hR := labelFactor_mul_inverse κ hκ1 (hadamard c c' σ) h8.hadamard F.order_pos
  refine exists_inverse_of_factor τ τ'
    (fun C => (magnitude B (c.pick C) : ℂ) * scale c c' σ * L.rowPhaseOf (c.pick C))
    (fun C' => (magnitude B' (c'.pick C') : ℂ) * L.colPhaseOf (c'.pick C'))
    (fun C => mul_ne_zero (mul_ne_zero (magnitude_ne_zero hl hr live _)
      (chosenTable_ne_zero c c' σ hl hr live hB' _ _)) (L.rowPhaseOf_torsion h8 _).isUnit.ne_zero)
    (fun C' => mul_ne_zero (magnitude_ne_zero hr hl lv' _)
      (L.colPhaseOf_torsion h8 _).isUnit.ne_zero) _ _ hR _ fun C C' => ?_
  have d := h8.display (c.pick C) (c'.pick C')
  change B (c.pick C) (c'.pick C') / ((magnitude B (c.pick C) : ℂ) *
    (magnitude B' (c'.pick C') : ℂ)) = scale c c' σ *
      wordFactor κ (τ (twinClass B (c.pick C))).1 (τ' (twinClass B' (c'.pick C'))).1 *
      hadamard c c' σ (τ (twinClass B (c.pick C))).2 (τ' (twinClass B' (c'.pick C'))).2 *
      L.rowPhaseOf (c.pick C) * L.colPhaseOf (c'.pick C') at d
  rw [c.pick_mem, c'.pick_mem] at d
  have m1 := magnitude_ne_zero hl hr live (c.pick C)
  have m2 := magnitude_ne_zero hr hl lv' (c'.pick C')
  rw [div_eq_iff (mul_ne_zero m1 m2)] at d
  simp only [Matrix.of_apply]
  rw [d]
  ring

/-- **Tests 2 and 3 pass** for a block with a normal form, at every degree. -/
theorem stage2_of_form :
    RelPhasesRoots c ∧ RelPhasesRoots c' ∧ (∀ d, ∃ C₀ : TwinClass B, ∀ C, profile c C d ≠ 0 →
      ∃ ε : ℂ, IsOfFinOrder ε ∧ profile c C d = ε • profile c C₀ d) ∧
      (∀ d, ∃ C₀ : TwinClass B', ∀ C, profile c' C d ≠ 0 →
        ∃ ε : ℂ, IsOfFinOrder ε ∧ profile c' C d = ε • profile c' C₀ d) := by
  have live := live_of_isPurifiedTable pure
  obtain ⟨-, h8, h9⟩ := steps_of_form c c' pure hl hr hB' F τ τ' hτ hτ' κ hκ
  set σ := formLabelling F τ τ'
  refine ⟨fun x => ?_, fun y => ?_, fun d => ?_, fun d => ?_⟩
  · rw [← rowTwin_eq c c' σ κ hl hr live hB']; exact h8.rowTwin_torsion x
  · rw [← colTwin_eq c c' σ κ hl hr live hB']; exact h8.colTwin_torsion y
  · exact profileTest_of_laws τ F.order_pos (fun C => profile c C d)
      (fun p => gauge c c' σ κ p ^ d) (fun p => (h8.rowGauge_torsion p.2 p.1).pow) _
      (fun p => colourProfile_eq c c' σ κ hl hr live hB' p.1 p.2 d) (h9.rowProfile d)
      (h9.rowSign d)
  · exact profileTest_of_laws τ' F.order_pos (fun C => profile c' C d)
      (fun p => gauge' c c' σ κ p ^ d) (fun p => (h8.colGauge_torsion p.2 p.1).pow) _
      (fun p => colourProfile_eq' c c' σ κ hl hr live hB' p.1 p.2 d) (h9.colProfile d)
      (h9.colSign d)

/-- **The labelling of a form passes (T1) to (T4)**, for every choice of the square roots, any
multiplicities and any order `h'`. -/
theorem passes_of_form (n n' : ℝ → ℕ) (h' : ℕ) :
    Passes c c' (formLabelling F τ τ') n n' κ h' := by
  have live := live_of_isPurifiedTable pure
  have lv' := live' live hB'
  obtain ⟨-, h8, h9⟩ := steps_of_form c c' pure hl hr hB' F τ τ' hτ hτ' κ hκ
  set σ := formLabelling F τ τ'
  set L := toLabelling c c' σ κ
  refine ⟨h8.coupling_pow_four, ⟨h8.hadamard, fun p => h8.rowGauge_torsion p.2 p.1,
    fun q => h8.colGauge_torsion q.2 q.1⟩, fun p q => ?_, fun d _ => ⟨?_, ?_⟩⟩
  · have d := h8.display (c.pick (σ.left.symm p)) (c'.pick (σ.right.symm q))
    rw [rowPhaseOf_eq c c' σ κ hl hr live hB', colPhaseOf_eq c c' σ κ hl hr live hB'] at d
    change chosenTable c c' σ p q = scale c c' σ *
      wordFactor κ (σ.left (twinClass B (c.pick (σ.left.symm p)))).1
        (σ.right (twinClass B' (c'.pick (σ.right.symm q)))).1 *
      hadamard c c' σ (σ.left (twinClass B (c.pick (σ.left.symm p)))).2
        (σ.right (twinClass B' (c'.pick (σ.right.symm q)))).2 *
      phase c c' σ κ (c.pick (σ.left.symm p)) * phase' c c' σ κ (c'.pick (σ.right.symm q)) at d
    unfold phase phase' at d
    rw [relPhase_pick c hl hr live, relPhase_pick c' hr hl lv', c.pick_mem, c'.pick_mem,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at d
    change chosenTable c c' σ p q = scale c c' σ * gauge c c' σ κ p * gauge' c c' σ κ q *
      hadamard c c' σ p.2 q.2 * wordFactor κ p.1 q.1
    rw [d]
    ring
  · obtain ⟨b, hb⟩ := h9.rowSign d
    exact ⟨b, signTest_of_laws σ.left (fun C => profile c C d) (fun p => gauge c c' σ κ p ^ d) _
      (fun p => colourProfile_eq c c' σ κ hl hr live hB' p.1 p.2 d) _ n _
      (fun p => weightedSum_eq_gauge c c' σ κ n p d) b hb⟩
  · obtain ⟨b, hb⟩ := h9.colSign d
    exact ⟨b, signTest_of_laws σ.right (fun C => profile c' C d) (fun p => gauge' c c' σ κ p ^ d) _
      (fun p => colourProfile_eq' c c' σ κ hl hr live hB' p.1 p.2 d) _ n' _
      (fun p => weightedSum_eq_gauge' c c' σ κ n' p d) b hb⟩

end Form

end SymPlGH.Paper.Stages
