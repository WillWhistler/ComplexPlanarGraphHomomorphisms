module

public import SymPlGH.Paper.Execution.ReturnedMatrix

@[expose] public section

attribute [local simp] Function.swap

/-!
# An execution read off a passing run of the structural reduction

Theorem 40.1, second half. Let a run of the structural reduction on a block pass: its purification
`B` passes the class tests and its lift has a reduced presentation `G`. Then there is an execution
of the procedure of Section 40 with the purification `B` that returns a matrix, and the matrix it
returns is the zero sheet of `G` divided by one of its entries.

* **Labellings of a form with the indices permuted pass** (`steps_of_form_perm`,
  `passes_of_form_perm`): the labelling of the twin classes of a block by the bit vectors and
  the indices of a normal form, the indices renamed by a bijection on each side, passes (T1)
  to (T4) for every choice of the square roots.
* **The multiplicities of a lift are admissible** (`admissible_liftMult`): the lift repeats the
  colour `x` exactly `(c l_x)^k` times, with `l_x` its row norm, and the power `k` keeps every
  active profile value `∑ ξ_x^d l_x^k` from vanishing; the weighted sums of the second stage are
  these profile values times nonzero factors, since the relative phase `u_x` is the quotient of
  the phases `ξ` of the class tests (`relPhase_eq_rowPhase_div`).
* **The execution of a run** (`exists_execution_of_run`): the colours chosen in the classes of a
  row `i₀` and a column `j₀` of the zero sheet are the colours of `i₀` and `j₀`; the labelling of
  the normal form of the run, with the indices of the classes of `i₀` and `j₀` moved to `1`, is
  tried first; the multiplicities are those of the lift. The execution returns this labelling,
  and its matrix on the copies of the colours with bit vector `0` is the zero sheet divided by
  its entry at `(i₀, j₀)`.
-/

noncomputable section

namespace SymPlGH.Paper.Stages

open PlanarCounting.Statement SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Magnitudes
  SymPlGH.Paper.Procedure SymPlGH.Paper.Procedure.BipartiteData SymPlGH.Paper.Choices
open scoped BigOperators

variable {l r q : ℕ}

/-! ### Labellings of a normal form with renamed indices -/

section FormPerm

variable {B : Fin l → Fin r → ℂ} {B' : Fin r → Fin l → ℂ} (c : ChosenColours B)
  (c' : ChosenColours B') (pure : IsPurifiedTable B) (hl : 0 < l) (hr : 0 < r)
  (hB' : B' = transposeTable B) (F : BipartiteNormalForm B) (π π' : Equiv.Perm (Fin F.order))
  (τ : TwinClass B ≃ (Fin F.bits → Bool) × Fin F.order)
  (τ' : TwinClass B' ≃ (Fin F.bits → Bool) × Fin F.order)
  (hτ : ∀ x, τ (twinClass B x) = (rw F x, π (ri F x)))
  (hτ' : ∀ y, τ' (twinClass B' y) = (cw F y, π' (ci F y)))
  (κ : Fin F.bits → ℂ)
  (hκ : ∀ j, κ j ^ 2 = couplingQuotient c c' (formLabelling F τ τ') j)

include pure hl hr hB' hτ hτ' hκ

/-- **A labelling of a form with renamed indices passes the steps**, for every choice of the
square roots. -/
theorem steps_of_form_perm :
    (toLabelling c c' (formLabelling F τ τ') κ).ClassPass ∧
      (toLabelling c c' (formLabelling F τ τ') κ).Step8Pass ∧
      (toLabelling c c' (formLabelling F τ τ') κ).Step9Pass := by
  set L := toLabelling c c' (formLabelling F τ τ') κ
  have hC : L.ClassPass := by
    refine ⟨fun x x' => ?_, fun y y' => ?_, alignedMagnitudes_of_form pure hl hr F, ?_⟩
    · change _ ↔ (τ (twinClass B x)).1 = (τ (twinClass B x')).1 ∧
        (τ (twinClass B x)).2 = (τ (twinClass B x')).2
      rw [hτ, hτ, rowsProportional_iff_form F, π.injective.eq_iff, and_comm]
    · subst hB'
      change _ ↔ (τ' (twinClass _ y)).1 = (τ' (twinClass _ y')).1 ∧
        (τ' (twinClass _ y)).2 = (τ' (twinClass _ y')).2
      rw [hτ', hτ', rowsProportional_iff_form F.transposeForm, π'.injective.eq_iff, and_comm]
      exact Iff.rfl
    · subst hB'
      exact alignedMagnitudes_of_form (fun y x => pure x y) hr hl F.transposeForm
  have ρel : Relabel F L :=
    { perm := Equiv.refl _
      rowShift := fun _ => false
      colShift := fun _ => false
      rowIdx := π
      colIdx := π'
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

/-- **A labelling of a form with renamed indices passes (T1) to (T4)**, for every choice of the
square roots, any multiplicities and any order `h'`. -/
theorem passes_of_form_perm (n n' : ℝ → ℕ) (h' : ℕ) :
    Passes c c' (formLabelling F τ τ') n n' κ h' := by
  have live := live_of_isPurifiedTable pure
  have lv' := live' live hB'
  obtain ⟨-, h8, h9⟩ := steps_of_form_perm c c' pure hl hr hB' F π π' τ τ' hτ hτ' κ hκ
  set σ := formLabelling F τ τ'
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

end FormPerm

/-! ### The multiplicities of a lift are admissible -/

section LiftMult

variable {B : Fin l → Fin r → ℂ}

open Classical in
/-- The number of copies, under the copy map `E` of a lift, of a colour of magnitude `ρ`. -/
def liftMult (B : Fin l → Fin r → ℂ) {m : ℕ} (E : Fin m → Fin l) (ρ : ℝ) : ℕ :=
  if h : ∃ x, magnitude B x = ρ then (Finset.univ.filter fun i => E i = h.choose).card else 1

variable (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0)
include hl hr live

/-- Two colours have the same magnitude exactly when they have the same row norm. -/
theorem magnitude_eq_iff (x x' : Fin l) :
    magnitude B x = magnitude B x' ↔ rowLevel B x = rowLevel B x' := by
  constructor
  · intro h
    unfold magnitude levelMagnitude at h
    have hm := Real.sqrt_pos.mpr (minRowLevel_pos hl hr live)
    rw [div_left_inj' hm.ne'] at h
    exact (Real.sqrt_inj (rowLevel_pos live hr x).le (rowLevel_pos live hr x').le).mp h
  · intro h
    unfold magnitude
    rw [h]

theorem liftMult_magnitude {m : ℕ} (E : Fin m → Fin l) (k : ℕ) (cst : ℝ)
    (mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) =
      ((cst * rowLevel B x : ℝ) : ℂ) ^ k) (x : Fin l) :
    liftMult B E (magnitude B x) = (Finset.univ.filter fun i => E i = x).card := by
  classical
  have h : ∃ x', magnitude B x' = magnitude B x := ⟨x, rfl⟩
  unfold liftMult
  rw [dite_eq_left h]
  have e := (magnitude_eq_iff hl hr live _ _).1 h.choose_spec
  have e2 := (mult h.choose).trans ((congrArg (fun L : ℝ => ((cst * L : ℝ) : ℂ) ^ k) e).trans
    (mult x).symm)
  exact_mod_cast e2

omit hl in
theorem classTestPhase_ne_zero (x : Fin l) : rowPhase B x ≠ 0 := by
  rw [Decision.Run.M1.rowPhase_eq_moduli B (fun x y => ‖B x y‖) (fun _ _ => rfl) live ⟨0, hr⟩ x]
  have n1 : ((‖B (rowRep B x) ⟨0, hr⟩‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (live _ _)
  have n2 : ((‖B x ⟨0, hr⟩‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (live _ _)
  exact div_ne_zero (mul_ne_zero (live _ _) n1) (mul_ne_zero (live _ _) n2)

/-- **The relative phase is a quotient of the phases of the class tests**:
`u_x = ξ_x / ξ_{x_C}`. -/
theorem relPhase_eq_rowPhase_div (c : ChosenColours B) (x : Fin l) :
    relPhase c x = rowPhase B x / rowPhase B (c.rep x) := by
  set y0 : Fin r := ⟨0, hr⟩
  have hR : rowRep B (c.rep x) = rowRep B x := (rowRep_eq_of_proportional (c.proportional_rep x)).symm
  obtain ⟨μ, hμ, rows⟩ := c.proportional_rep x
  have hm := magnitude_of_ratio B rows
  rw [relPhase_eq c hl hr live x y0,
    Decision.Run.M1.rowPhase_eq_moduli B (fun x y => ‖B x y‖) (fun _ _ => rfl) live y0 x,
    Decision.Run.M1.rowPhase_eq_moduli B (fun x y => ‖B x y‖) (fun _ _ => rfl) live y0 (c.rep x),
    hR, hm, rows y0]
  have h1 := live (c.rep x) y0
  have h2 := live (rowRep B x) y0
  have h3 : ((‖B (c.rep x) y0‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h1
  have h4 : ((‖B (rowRep B x) y0‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h2
  have h5 : ((‖μ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hμ
  have h6 : ((magnitude B (c.rep x) : ℝ) : ℂ) ≠ 0 := magnitude_ne_zero hl hr live _
  simp only [norm_mul, Complex.ofReal_mul]
  field_simp

/-- **The multiplicities of a lift are admissible**: a lift repeating the colour `x` exactly
`(c l_x)^k` times, at a power `k` that keeps every active profile value from vanishing, gives
admissible multiplicities at every order. -/
theorem admissible_liftMult (c : ChosenColours B) {m : ℕ} (E : Fin m → Fin l)
    (onto : Function.Surjective E) (k : ℕ) (cst : ℝ) (hcst : 0 < cst)
    (mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) =
      ((cst * rowLevel B x : ℝ) : ℂ) ^ k)
    (power : ∀ x d, RowActive B x d → rowProfileValue B x d k ≠ 0) (h : ℕ) :
    Admissible c h (liftMult B E) := by
  classical
  refine ⟨fun x => ?_, fun C d _ hne => ?_⟩
  · rw [liftMult_magnitude hl hr live E k cst mult]
    obtain ⟨i, hi⟩ := onto x
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  set x0 := c.pick C
  have hcls : ∀ x, twinClass B x = C ↔ RowsProportional B x x0 := by
    intro x
    rw [← c.pick_mem C, twinClass_eq_iff]
  have hrep : ∀ x, twinClass B x = C → c.rep x = x0 := by
    intro x hx
    unfold ChosenColours.rep
    rw [hx]
  have hξ := classTestPhase_ne_zero hr live x0
  -- the profile is the profile of the class tests, up to a nonzero factor
  have hprof : ∀ ρ, profile c C d ρ = (rowPhase B x0 ^ d)⁻¹ *
      ∑ x, if RowsProportional B x x0 ∧ magnitude B x = ρ then rowPhase B x ^ d else 0 := by
    intro ρ
    unfold profile
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : twinClass B x = C
    · have hx' := (hcls x).mp hx
      by_cases hρ : magnitude B x = ρ
      · rw [ite_eq_left ⟨hx, hρ⟩, ite_eq_left ⟨hx', hρ⟩, relPhase_eq_rowPhase_div hl hr live c x, hrep x hx,
          div_pow, div_eq_inv_mul]
      · rw [ite_eq_right (fun h => hρ h.2), ite_eq_right (fun h => hρ h.2), mul_zero]
    · rw [ite_eq_right (fun h => hx h.1), ite_eq_right (fun h => hx ((hcls x).mpr h.1)), mul_zero]
  have active : RowActive B x0 d := by
    intro h0
    apply hne
    funext ρ
    rw [hprof ρ, Pi.zero_apply]
    by_cases hex : ∃ x1, RowsProportional B x1 x0 ∧ magnitude B x1 = ρ
    · obtain ⟨x1, -, hx1⟩ := hex
      have e : rowProfile B x0 d (rowLevel B x1) = 0 := congrFun h0 (rowLevel B x1)
      have e' : (∑ x, if RowsProportional B x x0 ∧ magnitude B x = ρ then rowPhase B x ^ d
          else 0) = 0 := by
        refine Eq.trans ?_ e
        unfold rowProfile
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (RowsProportional B x x0 ∧ magnitude B x = ρ) ↔
            (RowsProportional B x x0 ∧ rowLevel B x = rowLevel B x1) := by
          rw [← hx1, magnitude_eq_iff hl hr live x x1]
        by_cases hc : RowsProportional B x x0 ∧ magnitude B x = ρ
        · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]
      rw [e', mul_zero]
    · push Not at hex
      rw [Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hex x h.1 h.2, mul_zero]
  have hw := weightedSum_eq c (liftMult B E) C d
  rw [hw]
  have e : (∑ x, if twinClass B x = C then (liftMult B E (magnitude B x) : ℂ) * relPhase c x ^ d
      else 0) = (cst : ℂ) ^ k * (rowPhase B x0 ^ d)⁻¹ * rowProfileValue B x0 d k := by
    unfold rowProfileValue
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : twinClass B x = C
    · have hx' := (hcls x).mp hx
      rw [ite_eq_left hx, ite_eq_left hx', liftMult_magnitude hl hr live E k cst mult, mult x,
        relPhase_eq_rowPhase_div hl hr live c x, hrep x hx]
      push_cast
      rw [div_pow]
      ring
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx ((hcls x).mpr h)), mul_zero]
  rw [e]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hcst.ne'))
    (inv_ne_zero (pow_ne_zero _ hξ))) (power x0 d active)

end LiftMult

/-! ### The normal form of a passing run, on its purification -/

theorem comp_symm_eq_false_iff {α : Type} {k : ℕ} (e : α ≃ Fin k) (w : α → Bool) :
    (fun j => w (e.symm j)) = (fun _ => false) ↔ w = fun _ => false := by
  constructor
  · intro h
    funext a
    have := congrFun h (e a)
    simpa using this
  · intro h
    funext j
    simp [h]

section RunForm

variable {A : Fin l → Fin r → ℂ} (R : Run A)

/-- A run read on its own purification: a purified table is its own purification. -/
def _root_.SymPlGH.Paper.Choices.Run.onPurification : Run R.B :=
  ⟨R.B, ⟨R.purification.1, R.purification.2.1, sameRelations_refl _⟩, R.lift⟩

variable (pass : M1Pass R.B) (hl : 0 < l) (hr : 0 < r) (G : GridPresentation R.lift.table)
  (red : G.Reduced)

/-- The rows of the run, on its purification. -/
abbrev runRows := sortedRowRun R.purification.1 R.onPurification pass.2 hl hr G

/-- The columns of the run, on its purification. -/
abbrev runCols := sortedColRun R.purification.1 R.onPurification pass.2 hl hr G

/-- **The bipartite normal form of the purification read off a reduced presentation of the
lift**: bit vectors and indices of the colours are the words and core labels of their copies. -/
def runForm : BipartiteNormalForm R.B :=
  sortedComplexForm R.purification.1 R.onPurification pass.2 hl hr G red
    (Classical.choice (runRows R pass hl hr G).nonempty_shoreForm)
    (Classical.choice (runCols R pass hl hr G).nonempty_shoreForm)

theorem runForm_rw (x : Fin l) :
    rw (runForm R pass hl hr G red) x =
      fun j => G.leftWord ((runRows R pass hl hr G).ι x) ((runRows R pass hl hr G).eA.symm j) := by
  funext j
  change decide (((Classical.choice (runRows R pass hl hr G).nonempty_shoreForm).colour x).1 j = 1)
    = _
  rw [(Classical.choice (runRows R pass hl hr G).nonempty_shoreForm).colour_word]
  exact decide_boolBit _

theorem runForm_cw (y : Fin r) :
    cw (runForm R pass hl hr G red) y =
      fun j => G.rightWord ((runCols R pass hl hr G).ι y) ((runCols R pass hl hr G).eA.symm j) := by
  funext j
  change decide (((Classical.choice (runCols R pass hl hr G).nonempty_shoreForm).colour y).1 j = 1)
    = _
  rw [(Classical.choice (runCols R pass hl hr G).nonempty_shoreForm).colour_word]
  exact decide_boolBit _

/-- A colour has the bit vector `0` in the form exactly when its copies have the word `0`. -/
theorem runForm_rw_eq_zero_iff (i : Fin R.lift.m) :
    rw (runForm R pass hl hr G red) (R.lift.E i) = (fun _ => false) ↔
      G.leftWord i = fun _ => false := by
  have hn : 0 < R.lift.n := (runRows R pass hl hr G).hn
  have hcopy : G.leftWord i = G.leftWord ((runRows R pass hl hr G).ι (R.lift.E i)) :=
    (SymPlGH.Paper.Formula.copy_labels R.B R.lift.E R.lift.E' _ _ G hn
      ((runRows R pass hl hr G).E_ι (R.lift.E i)).symm).2.1
  rw [runForm_rw, hcopy]
  exact comp_symm_eq_false_iff _ _

/-- A column has the bit vector `0` in the form exactly when its copies have the word `0`. -/
theorem runForm_cw_eq_zero_iff (j : Fin R.lift.n) :
    cw (runForm R pass hl hr G red) (R.lift.E' j) = (fun _ => false) ↔
      G.rightWord j = fun _ => false := by
  have hm : 0 < R.lift.m := (runCols R pass hl hr G).hn
  have hcopy : G.rightWord j = G.rightWord ((runCols R pass hl hr G).ι (R.lift.E' j)) :=
    (SymPlGH.Paper.Formula.copy_labels (transposeTable R.B) R.lift.E' R.lift.E _ _ (transposedLiftPresentation G) hm
      ((runCols R pass hl hr G).E_ι (R.lift.E' j)).symm).2.1
  rw [runForm_cw, hcopy]
  exact comp_symm_eq_false_iff _ _

end RunForm

/-! ### Values of the stage on the colours with bit vector `0` -/

section WordZero

variable {B : Fin l → Fin r → ℂ} {B' : Fin r → Fin l → ℂ} (c : ChosenColours B)
  (c' : ChosenColours B') (σ : ClassLabelling (TwinClass B) (TwinClass B')) (κ : Fin σ.e → ℂ)
  (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) (hB' : B' = transposeTable B)
include hl hr live hB'

/-- **The entries at bit vectors `0`**: when the steps pass, the entry of the block at a row and
a column whose classes have the bit vector `0` is `ρ(x) ρ'(y) λ θ_x θ'_y H(a, a')`. -/
theorem entry_of_word_zero (h8 : (toLabelling c c' σ κ).Step8Pass) (x : Fin l) (y : Fin r)
    (hx : (σ.left (twinClass B x)).1 = fun _ => false)
    (hy : (σ.right (twinClass B' y)).1 = fun _ => false) :
    B x y = (magnitude B x : ℂ) * (magnitude B' y : ℂ) * scale c c' σ *
      (phase c c' σ κ x * phase' c c' σ κ y *
        hadamard c c' σ (σ.left (twinClass B x)).2 (σ.right (twinClass B' y)).2) := by
  have lv' := live' live hB'
  have d := h8.display x y
  rw [rowPhaseOf_eq c c' σ κ hl hr live hB', colPhaseOf_eq c c' σ κ hl hr live hB'] at d
  change B x y / ((magnitude B x : ℂ) * (magnitude B' y : ℂ)) = scale c c' σ *
    wordFactor κ (σ.left (twinClass B x)).1 (σ.right (twinClass B' y)).1 *
    hadamard c c' σ (σ.left (twinClass B x)).2 (σ.right (twinClass B' y)).2 *
    phase c c' σ κ x * phase' c c' σ κ y at d
  rw [hx, hy, wordFactor_self, mul_one] at d
  have m1 := magnitude_ne_zero hl hr live x
  have m2 := magnitude_ne_zero hr hl lv' y
  rw [div_eq_iff (mul_ne_zero m1 m2)] at d
  rw [d]
  ring

omit hl hr live hB' in
theorem couplingProd_zero : couplingProd σ κ (fun _ => false) = 1 := by
  simp [couplingProd]

/-- The phase of the chosen colour of the class `(0, 1)` is `1`. -/
theorem phase_origin {x : Fin l} (hx : σ.left (twinClass B x) = σ.origin)
    (hpick : c.pick (twinClass B x) = x) : phase c c' σ κ x = 1 := by
  unfold phase gauge
  have hrel : relPhase c x = 1 := by
    have := relPhase_pick c hl hr live (twinClass B x)
    rwa [hpick] at this
  rw [hrel, hx, one_mul]
  simp only [ClassLabelling.origin]
  rw [couplingProd_zero, mul_one]
  exact div_self (chosenTable_ne_zero c c' σ hl hr live hB' _ _)

/-- The phase of the chosen colour of the class `(0, 1)` of the columns is `1`. -/
theorem phase'_origin {y : Fin r} (hy : σ.right (twinClass B' y) = σ.origin)
    (hpick : c'.pick (twinClass B' y) = y) : phase' c c' σ κ y = 1 := by
  have lv' := live' live hB'
  unfold phase' gauge'
  have hrel : relPhase c' y = 1 := by
    have := relPhase_pick c' hr hl lv' (twinClass B' y)
    rwa [hpick] at this
  rw [hrel, hy, one_mul]
  simp only [ClassLabelling.origin]
  rw [couplingProd_zero, mul_one]
  exact div_self (chosenTable_ne_zero c c' σ hl hr live hB' _ _)

/-- The Hadamard factor of the stage has the entry `1` at the index `1`. -/
theorem hadamard_base : hadamard c c' σ σ.base σ.base = 1 :=
  div_self (chosenTable_ne_zero c c' σ hl hr live hB' _ _)

end WordZero

/-- `ρ(x) t_x` does not depend on `x` when `t_x² l_x` does not. -/
theorem magnitude_mul_eq {B : Fin l → Fin r → ℂ} (hl : 0 < l) (hr : 0 < r)
    (live : ∀ x y, B x y ≠ 0) {t : Fin l → ℝ} (tpos : ∀ x, 0 < t x)
    (tnorm : ∀ x x', t x ^ 2 * rowLevel B x = t x' ^ 2 * rowLevel B x') (x x' : Fin l) :
    magnitude B x * t x = magnitude B x' * t x' := by
  have hm := minRowLevel_pos hl hr live
  have key : ∀ z, (magnitude B z * t z) ^ 2 = t z ^ 2 * rowLevel B z / minRowLevel B := by
    intro z
    unfold magnitude levelMagnitude
    rw [mul_pow, div_pow, Real.sq_sqrt (rowLevel_pos live hr z).le, Real.sq_sqrt hm.le]
    ring
  have e := key x
  rw [tnorm x x', ← key x'] at e
  exact (pow_left_inj₀ (mul_pos (magnitude_pos hl hr live x) (tpos x)).le
    (mul_pos (magnitude_pos hl hr live x') (tpos x')).le two_ne_zero).mp e

/-- Colours chosen in the twin classes, with a given colour in its own class. -/
def chosenAt (T : Fin l → Fin r → ℂ) (x₀ : Fin l) : ChosenColours T where
  pick C := by
    classical
    exact if C = twinClass T x₀ then x₀ else Quotient.out C
  pick_mem C := by
    classical
    split_ifs with h
    · exact h.symm
    · exact Quotient.out_eq C

theorem chosenAt_pick (T : Fin l → Fin r → ℂ) (x₀ : Fin l) :
    (chosenAt T x₀).pick (twinClass T x₀) = x₀ := by
  simp [chosenAt]

/-! ### The execution of a passing run -/

theorem ratio_aux {P S mx my mx₀ my₀ tx ty tx₀ ty₀ : ℂ} (hS : S ≠ 0) (h₁ : mx₀ ≠ 0)
    (h₂ : my₀ ≠ 0) (h₃ : tx₀ ≠ 0) (h₄ : ty₀ ≠ 0) (hx : mx * tx = mx₀ * tx₀)
    (hy : my * ty = my₀ * ty₀) :
    P = mx * my * S * P * tx * ty / (mx₀ * my₀ * S * tx₀ * ty₀) := by
  rw [eq_div_iff (by simp [hS, h₁, h₂, h₃, h₄])]
  linear_combination -P * S * (my * ty * hx + mx₀ * tx₀ * hy)

section RunExecution

variable {A : Fin l → Fin r → ℂ} (R : Run A) (pass : M1Pass R.B) (hl : 0 < l) (hr : 0 < r)
  (G : GridPresentation R.lift.table) (red : G.Reduced)

/-- The copies of the colours of a lift, numbered: the copies of `x` are numbered by
`Fin (n_ρ(x))`. -/
def liftCopies : Fin R.lift.m ≃ Σ x : Fin l, Fin (liftMult R.B R.lift.E (magnitude R.B x)) :=
  (Equiv.sigmaFiberEquiv R.lift.E).symm.trans (Equiv.sigmaCongrRight fun x =>
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype, liftMult_magnitude hl hr R.purification.1 R.lift.E R.lift.k R.lift.c
        R.lift.mult]))

/-- The copies of the columns of a lift, numbered. -/
def liftCopies' :
    Fin R.lift.n ≃ Σ y : Fin r, Fin (liftMult (transposeTable R.B) R.lift.E'
      (magnitude (transposeTable R.B) y)) :=
  (Equiv.sigmaFiberEquiv R.lift.E').symm.trans (Equiv.sigmaCongrRight fun y =>
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype, liftMult_magnitude (B := transposeTable R.B) hr hl
        (fun y x => R.purification.1 x y) R.lift.E' R.lift.k R.lift.c' R.lift.mult']))

theorem liftCopies_fst (i : Fin R.lift.m) : (liftCopies R hl hr i).1 = R.lift.E i := rfl

theorem liftCopies'_fst (j : Fin R.lift.n) : (liftCopies' R hl hr j).1 = R.lift.E' j := rfl

include pass hl hr red in
/-- **The execution of a passing run.** Let the purification of a run pass the class tests and
its lift have a reduced presentation `G`, and let `i₀`, `j₀` be a row and a column of the zero
sheet of `G`. There is an execution of the procedure with the purification of the run that
returns a labelling `σ`, and the matrix it returns, on the copies of the colours with bit vector
`0` numbered by the rows and the columns of the zero sheet, is the zero sheet divided by its
entry at `(i₀, j₀)`. -/
theorem exists_execution_of_run (i₀ : {i // G.leftWord i = fun _ => false})
    (j₀ : {j // G.rightWord j = fun _ => false}) :
    ∃ (E : Execution A) (σ : ClassLabelling (TwinClass E.B) (TwinClass (transposeTable E.B))),
      E.B = R.B ∧ E.result = some σ ∧
      ∃ (e : {i // G.leftWord i = fun _ => false} ≃
          {u : Σ x : Fin l, Fin (E.n (magnitude E.B x)) //
            (σ.left (twinClass E.B u.1)).1 = fun _ => false})
        (e' : {j // G.rightWord j = fun _ => false} ≃
          {v : Σ y : Fin r, Fin (E.n' (magnitude (transposeTable E.B) y)) //
            (σ.right (twinClass (transposeTable E.B) v.1)).1 = fun _ => false}),
        ∀ i j, E.returnedMatrix σ (e i) (e' j) = R.lift.table i j / R.lift.table i₀ j₀ := by
  classical
  have live := R.purification.1
  have pure : IsPurifiedTable R.B := R.purification.2.1
  set F := runForm R pass hl hr G red
  set x₀ := R.lift.E i₀.1
  set y₀ := R.lift.E' j₀.1
  have hx₀ : rw F x₀ = fun _ => false := (runForm_rw_eq_zero_iff R pass hl hr G red i₀.1).2 i₀.2
  have hy₀ : cw F y₀ = fun _ => false := (runForm_cw_eq_zero_iff R pass hl hr G red j₀.1).2 j₀.2
  set base : Fin F.order := ⟨0, F.order_pos⟩
  set π := Equiv.swap (ri F x₀) base
  set π' := Equiv.swap (ci F y₀) base
  set τ : TwinClass R.B ≃ (Fin F.bits → Bool) × Fin F.order :=
    (formClassEquiv F).trans (Equiv.prodCongr (Equiv.refl _) π)
  set τ' : TwinClass (transposeTable R.B) ≃ (Fin F.bits → Bool) × Fin F.order :=
    (formClassEquiv F.transposeForm).trans (Equiv.prodCongr (Equiv.refl _) π')
  have hτ : ∀ x, τ (twinClass R.B x) = (rw F x, π (ri F x)) := fun x => rfl
  have hτ' : ∀ y, τ' (twinClass (transposeTable R.B) y) = (cw F y, π' (ci F y)) := fun y => rfl
  set σ := formLabelling F τ τ'
  set c := chosenAt R.B x₀
  set c' := chosenAt (transposeTable R.B) y₀
  obtain ⟨o1, o2, o3⟩ := exists_commonOrder₂ (relPhase c) (relPhase c')
  set n := liftMult R.B R.lift.E
  set n' := liftMult (transposeTable R.B) R.lift.E'
  have adm : ∀ h, Admissible c h n := admissible_liftMult hl hr live c R.lift.E R.lift.onto
    R.lift.k R.lift.c R.lift.c_pos R.lift.mult R.lift.power.2.1
  have adm' : ∀ h, Admissible c' h n' := admissible_liftMult (B := transposeTable R.B) hr hl
    (fun y x => live x y) c'
    R.lift.E' R.lift.onto' R.lift.k R.lift.c' R.lift.c'_pos R.lift.mult' R.lift.power.2.2
  have := finite_classLabelling (TwinClass R.B) (TwinClass (transposeTable R.B))
  obtain ⟨L, hL, hL'⟩ := exists_list_all
    (ClassLabelling (TwinClass R.B) (TwinClass (transposeTable R.B)))
  let root : (σ : ClassLabelling (TwinClass R.B) (TwinClass (transposeTable R.B))) →
      Fin σ.e → ℂ :=
    fun σ j => (IsAlgClosed.exists_pow_nat_eq (couplingQuotient c c' σ j) two_pos).choose
  have hroot : ∀ σ j, root σ j ^ 2 = couplingQuotient c c' σ j := fun σ j =>
    (IsAlgClosed.exists_pow_nat_eq (couplingQuotient c c' σ j) two_pos).choose_spec
  let E : Execution A :=
    { B := R.B
      purification := R.purification
      left := c
      right := c'
      h := _
      h_spec := fun t2 t2' => ⟨⟨o1 t2 t2', o2⟩, ⟨o1 t2 t2', o3⟩⟩
      n := n
      n' := n'
      admissible := fun _ => ⟨adm _, adm' _⟩
      order := σ :: L.erase σ
      order_nodup := List.nodup_cons.mpr ⟨hL.not_mem_erase, hL.erase σ⟩
      order_complete := fun σ' => by
        by_cases h : σ' = σ
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne h).mpr (hL' σ'))
      root := root
      root_sq := hroot
      h' := fun σ => (∏ x, orderOf (phase c c' σ (root σ) x)) *
        ∏ y, orderOf (phase' c c' σ (root σ) y)
      h'_spec := fun σ t2 t2' p2 => by
        obtain ⟨q1, q2, q3⟩ := exists_commonOrder₂ (phase c c' σ (root σ))
          (phase' c c' σ (root σ))
        exact ⟨q1 (fun x => (t2 x).mul (p2.2.1 _)) (fun y => (t2' y).mul (p2.2.2 _)), q2, q3⟩ }
  -- the second stage passes
  set τ₀ := formClassEquiv F
  set τ₀' := formClassEquiv F.transposeForm
  have hτ₀ : ∀ x, τ₀ (twinClass R.B x) = (rw F x, ri F x) := fun x => rfl
  have hτ₀' : ∀ y, τ₀' (twinClass (transposeTable R.B) y) = (cw F y, ci F y) := fun y => rfl
  have h1 := classTest_of_form c c' pure hl hr rfl F τ₀ τ₀' hτ₀ hτ₀'
    (root (formLabelling F τ₀ τ₀')) (hroot (formLabelling F τ₀ τ₀'))
  obtain ⟨t2, t2', t3, t3'⟩ := stage2_of_form c c' pure hl hr rfl F τ₀ τ₀' hτ₀ hτ₀'
    (root (formLabelling F τ₀ τ₀')) (hroot (formLabelling F τ₀ τ₀'))
  have h2 : Stage2Pass E.left E.right E.h :=
    ⟨h1, t2, t2', fun d _ => t3 d, fun d _ => t3' d⟩
  have hp : E.LabellingPasses σ :=
    passes_of_form_perm c c' pure hl hr rfl F π π' τ τ' hτ hτ' (root σ) (hroot σ) n n' (E.h' σ)
  have hres : E.result = some σ := by
    unfold Execution.result
    rw [ite_eq_left h2]
    change (σ :: L.erase σ).find? (fun σ' => decide (E.LabellingPasses σ')) = some σ
    rw [List.find?_cons_of_pos (by simpa using hp)]
  refine ⟨E, σ, rfl, hres, ?_⟩
  -- the copies with bit vector `0`
  have hpred : ∀ i, G.leftWord i = (fun _ => false) ↔
      (σ.left (twinClass R.B (liftCopies R hl hr i).1)).1 = fun _ => false := fun i =>
    (runForm_rw_eq_zero_iff R pass hl hr G red i).symm
  have hpred' : ∀ j, G.rightWord j = (fun _ => false) ↔
      (σ.right (twinClass (transposeTable R.B) (liftCopies' R hl hr j).1)).1 = fun _ => false :=
    fun j => (runForm_cw_eq_zero_iff R pass hl hr G red j).symm
  refine ⟨(liftCopies R hl hr).subtypeEquiv hpred, (liftCopies' R hl hr).subtypeEquiv hpred',
    fun i j => ?_⟩
  -- the entries
  obtain ⟨-, h8, -⟩ := steps_of_form_perm c c' pure hl hr rfl F π π' τ τ' hτ hτ' (root σ)
    (hroot σ)
  have hσx₀ : σ.left (twinClass R.B x₀) = σ.origin := by
    change (rw F x₀, π (ri F x₀)) = ((fun _ => false), base)
    rw [hx₀, Equiv.swap_apply_left]
  have hσy₀ : σ.right (twinClass (transposeTable R.B) y₀) = σ.origin := by
    change (cw F y₀, π' (ci F y₀)) = ((fun _ => false), base)
    rw [hy₀, Equiv.swap_apply_left]
  have e₀ := entry_of_word_zero c c' σ (root σ) hl hr live rfl h8 x₀ y₀
    (congrArg Prod.fst hσx₀) (congrArg Prod.fst hσy₀)
  rw [phase_origin c c' σ (root σ) hl hr live rfl hσx₀ (chosenAt_pick R.B x₀),
    phase'_origin c c' σ (root σ) hl hr live rfl hσy₀ (chosenAt_pick (transposeTable R.B) y₀),
    hσx₀, hσy₀] at e₀
  change R.B x₀ y₀ = _ * _ * _ * (1 * 1 * hadamard c c' σ σ.base σ.base) at e₀
  rw [hadamard_base c c' σ hl hr live rfl, mul_one, mul_one, mul_one] at e₀
  have ei := entry_of_word_zero c c' σ (root σ) hl hr live rfl h8 (R.lift.E i.1) (R.lift.E' j.1)
    ((hpred i.1).mp i.2) ((hpred' j.1).mp j.2)
  have hS := chosenTable_ne_zero c c' σ hl hr live rfl σ.origin σ.origin
  have mt := magnitude_mul_eq hl hr live R.lift.t_pos R.lift.t_norm (R.lift.E i.1) x₀
  have mt' := magnitude_mul_eq (B := transposeTable R.B) hr hl (fun y x => live x y)
    R.lift.t'_pos R.lift.t'_norm
    (R.lift.E' j.1) y₀
  have mt₁ : (magnitude R.B (R.lift.E i.1) : ℂ) * (R.lift.t (R.lift.E i.1) : ℂ) =
      (magnitude R.B x₀ : ℂ) * (R.lift.t x₀ : ℂ) := by exact_mod_cast mt
  have mt₂ : (magnitude (transposeTable R.B) (R.lift.E' j.1) : ℂ) *
      (R.lift.t' (R.lift.E' j.1) : ℂ) =
      (magnitude (transposeTable R.B) y₀ : ℂ) * (R.lift.t' y₀ : ℂ) := by exact_mod_cast mt'
  have m1 := magnitude_ne_zero hl hr live x₀
  have m2 := magnitude_ne_zero (T := transposeTable R.B) hr hl (fun y x => live x y) y₀
  have t1 : (R.lift.t x₀ : ℂ) ≠ 0 := by exact_mod_cast (R.lift.t_pos x₀).ne'
  have t2' : (R.lift.t' y₀ : ℂ) ≠ 0 := by exact_mod_cast (R.lift.t'_pos y₀).ne'
  change phase c c' σ (root σ) (R.lift.E i.1) * phase' c c' σ (root σ) (R.lift.E' j.1) *
      hadamard c c' σ (σ.left (twinClass R.B (R.lift.E i.1))).2
        (σ.right (twinClass (transposeTable R.B) (R.lift.E' j.1))).2 =
    R.B (R.lift.E i.1) (R.lift.E' j.1) * (R.lift.t (R.lift.E i.1) : ℂ) *
        (R.lift.t' (R.lift.E' j.1) : ℂ) /
      (R.B x₀ y₀ * (R.lift.t x₀ : ℂ) * (R.lift.t' y₀ : ℂ))
  rw [ei, e₀]
  exact ratio_aux hS m1 m2 t1 t2' mt₁ mt₂

end RunExecution

/-! ### The execution of a passing run, nonbipartite blocks -/

section OrdinaryRunExecution

variable {A : Fin q → Fin q → ℂ} (R : OrdinaryRun A)

/-- An ordinary run read on its own purification. -/
def _root_.SymPlGH.Paper.Choices.OrdinaryRun.onPurification : OrdinaryRun R.B :=
  ⟨R.B, ⟨R.purification.1, R.purification.2.1, sameRelations_refl _⟩, R.lift⟩

variable (pass : M1Pass R.B) (hq : 0 < q) (G : GridPresentation R.lift.table)
  (ord : G.IsOrdinary) (red : G.Reduced)

/-- The colours of the ordinary run, on its purification. -/
abbrev ordRows := ordinaryShoreRun R.purification.1 R.onPurification pass.2 hq G

/-- **The normal form of the purification read off a reduced ordinary presentation of the
lift.** -/
def ordForm : NormalForm R.B :=
  ordinaryComplexForm R.purification.1 R.onPurification pass.2 hq G ord red
    (Classical.choice (ordRows R pass hq G).nonempty_shoreForm)

theorem ordForm_rw (x : Fin q) :
    rw (ordForm R pass hq G ord red).toBipartite x =
      fun j => G.leftWord ((ordRows R pass hq G).ι x) ((ordRows R pass hq G).eA.symm j) := by
  funext j
  change decide (((Classical.choice (ordRows R pass hq G).nonempty_shoreForm).colour x).1 j = 1)
    = _
  rw [(Classical.choice (ordRows R pass hq G).nonempty_shoreForm).colour_word]
  exact decide_boolBit _

theorem ordForm_rw_eq_zero_iff (i : Fin R.lift.m) :
    rw (ordForm R pass hq G ord red).toBipartite (R.lift.E i) = (fun _ => false) ↔
      G.leftWord i = fun _ => false := by
  have hn : 0 < R.lift.m := (ordRows R pass hq G).hn
  have hcopy : G.leftWord i = G.leftWord ((ordRows R pass hq G).ι (R.lift.E i)) :=
    (SymPlGH.Paper.Formula.copy_labels R.B R.lift.E R.lift.E _ _ G hn
      ((ordRows R pass hq G).E_ι (R.lift.E i)).symm).2.1
  rw [ordForm_rw, hcopy]
  exact comp_symm_eq_false_iff _ _

/-- The copies of the colours of an ordinary lift, numbered. -/
def ordLiftCopies : Fin R.lift.m ≃ Σ x : Fin q, Fin (liftMult R.B R.lift.E (magnitude R.B x)) :=
  (Equiv.sigmaFiberEquiv R.lift.E).symm.trans (Equiv.sigmaCongrRight fun x =>
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype, liftMult_magnitude hq hq R.purification.1 R.lift.E R.lift.k R.lift.c
        R.lift.mult]))

include pass hq ord red in
/-- **The execution of a passing ordinary run.** Let the purification of an ordinary run on a
nonbipartite block pass the class tests and its lift have a reduced ordinary presentation `G`,
and let `i₀` be a colour of the zero sheet of `G`. There is an execution of the procedure with
the purification of the run that returns a labelling `σ`, and the matrix it returns, on the
copies of the colours with bit vector `0` numbered by the colours of the zero sheet, is the zero
sheet divided by its entry at `(i₀, i₀)`. -/
theorem exists_symmetricExecution_of_run (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x)
    (i₀ : {i // G.leftWord i = fun _ => false}) :
    ∃ (E : SymmetricExecution A) (σ : SymLabelling (TwinClass E.B)),
      E.B = R.B ∧ E.result = some σ ∧
      ∃ e : {i // G.leftWord i = fun _ => false} ≃
          {u : Σ x : Fin q, Fin (E.n (magnitude E.B x)) //
            (σ.both.left (twinClass E.B u.1)).1 = fun _ => false},
        ∀ i j, E.returnedMatrix σ (e i) (e j) = R.lift.table i j / R.lift.table i₀ i₀ := by
  classical
  have live := R.purification.1
  have pure : IsPurifiedTable R.B := R.purification.2.1
  have hT : transposeTable R.B = R.B := transposeTable_eq_of_purification hA symm R.purification
  have hB' : R.B = transposeTable R.B := hT.symm
  have hBs : ∀ x y, R.B x y = R.B y x := fun x y => congrFun (congrFun hB' x) y
  set F := (ordForm R pass hq G ord red).toBipartite
  set x₀ := R.lift.E i₀.1
  have hx₀ : rw F x₀ = fun _ => false := (ordForm_rw_eq_zero_iff R pass hq G ord red i₀.1).2 i₀.2
  set base : Fin F.order := ⟨0, F.order_pos⟩
  set π := Equiv.swap (ri F x₀) base
  set τ : TwinClass R.B ≃ (Fin F.bits → Bool) × Fin F.order :=
    (formClassEquiv F).trans (Equiv.prodCongr (Equiv.refl _) π)
  have hτ : ∀ x, τ (twinClass R.B x) = (rw F x, π (ri F x)) := fun x => rfl
  have hτ' : ∀ y, τ (twinClass R.B y) = (cw F y, π (ci F y)) := fun y => rfl
  let σ : SymLabelling (TwinClass R.B) := ⟨F.bits, F.order, F.order_pos, τ⟩
  set c := chosenAt R.B x₀
  obtain ⟨o1, o2, -⟩ := exists_commonOrder₂ (relPhase c) (relPhase c)
  set n := liftMult R.B R.lift.E
  have adm : ∀ h, Admissible c h n := admissible_liftMult hq hq live c R.lift.E R.lift.onto
    R.lift.k R.lift.c R.lift.c_pos R.lift.mult R.lift.power.2.1
  have := finite_symLabelling (TwinClass R.B)
  obtain ⟨L, hL, hL'⟩ := exists_list_all (SymLabelling (TwinClass R.B))
  let root : (σ : SymLabelling (TwinClass R.B)) → Fin σ.e → ℂ :=
    fun σ j => (IsAlgClosed.exists_pow_nat_eq (couplingQuotient c c σ.both j) two_pos).choose
  have hroot : ∀ σ j, root σ j ^ 2 = couplingQuotient c c σ.both j := fun σ j =>
    (IsAlgClosed.exists_pow_nat_eq (couplingQuotient c c σ.both j) two_pos).choose_spec
  let E : SymmetricExecution A :=
    { B := R.B
      purification := R.purification
      colours := c
      h := _
      h_spec := fun t2 => ⟨o1 t2 t2, o2⟩
      n := n
      admissible := fun _ => adm _
      order := σ :: L.erase σ
      order_nodup := List.nodup_cons.mpr ⟨hL.not_mem_erase, hL.erase σ⟩
      order_complete := fun σ' => by
        by_cases h : σ' = σ
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne h).mpr (hL' σ'))
      root := root
      root_sq := hroot
      h' := fun σ => (∏ x, orderOf (phase c c σ.both (root σ) x)) *
        ∏ y, orderOf (phase' c c σ.both (root σ) y)
      h'_spec := fun σ t2 p2 => by
        obtain ⟨q1, q2, q3⟩ := exists_commonOrder₂ (phase c c σ.both (root σ))
          (phase' c c σ.both (root σ))
        exact ⟨q1 (fun x => (t2 x).mul (p2.2.1 _)) (fun y => (t2 y).mul (p2.2.2 _)), q2, q3⟩ }
  -- the second stage passes
  set τ₀ := formClassEquiv F
  have hτ₀ : ∀ x, τ₀ (twinClass R.B x) = (rw F x, ri F x) := fun x => rfl
  have hτ₀' : ∀ y, τ₀ (twinClass R.B y) = (cw F y, ci F y) := fun y => rfl
  have h1 := classTest_of_form c c pure hq hq hB' F τ₀ τ₀ hτ₀ hτ₀'
    (root ⟨F.bits, F.order, F.order_pos, τ₀⟩) (hroot ⟨F.bits, F.order, F.order_pos, τ₀⟩)
  obtain ⟨t2, -, t3, -⟩ := stage2_of_form c c pure hq hq hB' F τ₀ τ₀ hτ₀ hτ₀'
    (root ⟨F.bits, F.order, F.order_pos, τ₀⟩) (hroot ⟨F.bits, F.order, F.order_pos, τ₀⟩)
  have h2 : Stage2Pass E.colours E.colours E.h :=
    ⟨h1, t2, t2, fun d _ => t3 d, fun d _ => t3 d⟩
  have hp : E.LabellingPasses σ :=
    ⟨passes_of_form_perm c c pure hq hq hB' F π π τ τ hτ hτ' (root σ) (hroot σ) n n (E.h' σ),
      (E.toLabelling_symmetric σ (root σ)).hadamardOf_symm hBs⟩
  have hres : E.result = some σ := by
    unfold SymmetricExecution.result
    rw [ite_eq_left h2]
    change (σ :: L.erase σ).find? (fun σ' => decide (E.LabellingPasses σ')) = some σ
    rw [List.find?_cons_of_pos (by simpa using hp)]
  refine ⟨E, σ, rfl, hres, ?_⟩
  have hpred : ∀ i, G.leftWord i = (fun _ => false) ↔
      (σ.both.left (twinClass R.B (ordLiftCopies R hq i).1)).1 = fun _ => false := fun i =>
    (ordForm_rw_eq_zero_iff R pass hq G ord red i).symm
  refine ⟨(ordLiftCopies R hq).subtypeEquiv hpred, fun i j => ?_⟩
  obtain ⟨-, h8, -⟩ := steps_of_form_perm c c pure hq hq hB' F π π τ τ hτ hτ' (root σ)
    (hroot σ)
  have hσx₀ : σ.both.left (twinClass R.B x₀) = σ.both.origin := by
    change (rw F x₀, π (ri F x₀)) = ((fun _ => false), base)
    rw [hx₀, Equiv.swap_apply_left]
  have e₀ := entry_of_word_zero c c σ.both (root σ) hq hq live hB' h8 x₀ x₀
    (congrArg Prod.fst hσx₀) (congrArg Prod.fst hσx₀)
  rw [phase_origin c c σ.both (root σ) hq hq live hB' hσx₀ (chosenAt_pick R.B x₀),
    phase'_origin c c σ.both (root σ) hq hq live hB' hσx₀ (chosenAt_pick R.B x₀), hσx₀] at e₀
  change R.B x₀ x₀ = _ * _ * _ * (1 * 1 * hadamard c c σ.both σ.both.base σ.both.base) at e₀
  rw [hadamard_base c c σ.both hq hq live hB', mul_one, mul_one, mul_one] at e₀
  have ei := entry_of_word_zero c c σ.both (root σ) hq hq live hB' h8 (R.lift.E i.1)
    (R.lift.E j.1) ((hpred i.1).mp i.2) ((hpred j.1).mp j.2)
  have hS := chosenTable_ne_zero c c σ.both hq hq live hB' σ.both.origin σ.both.origin
  have mt := magnitude_mul_eq hq hq live R.lift.t_pos R.lift.t_norm (R.lift.E i.1) x₀
  have mt' := magnitude_mul_eq hq hq live R.lift.t_pos R.lift.t_norm (R.lift.E j.1) x₀
  have mt₁ : (magnitude R.B (R.lift.E i.1) : ℂ) * (R.lift.t (R.lift.E i.1) : ℂ) =
      (magnitude R.B x₀ : ℂ) * (R.lift.t x₀ : ℂ) := by exact_mod_cast mt
  have mt₂ : (magnitude R.B (R.lift.E j.1) : ℂ) * (R.lift.t (R.lift.E j.1) : ℂ) =
      (magnitude R.B x₀ : ℂ) * (R.lift.t x₀ : ℂ) := by exact_mod_cast mt'
  have m1 := magnitude_ne_zero hq hq live x₀
  have t1 : (R.lift.t x₀ : ℂ) ≠ 0 := by exact_mod_cast (R.lift.t_pos x₀).ne'
  change phase c c σ.both (root σ) (R.lift.E i.1) * phase' c c σ.both (root σ) (R.lift.E j.1) *
      hadamard c c σ.both (σ.both.left (twinClass R.B (R.lift.E i.1))).2
        (σ.both.right (twinClass R.B (R.lift.E j.1))).2 =
    R.B (R.lift.E i.1) (R.lift.E j.1) * (R.lift.t (R.lift.E i.1) : ℂ) *
        (R.lift.t (R.lift.E j.1) : ℂ) /
      (R.B x₀ x₀ * (R.lift.t x₀ : ℂ) * (R.lift.t x₀ : ℂ))
  rw [ei, e₀]
  exact ratio_aux hS m1 m1 t1 t1 mt₁ mt₂

end OrdinaryRunExecution

end SymPlGH.Paper.Stages
