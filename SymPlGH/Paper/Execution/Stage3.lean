module

public import SymPlGH.Paper.Execution.Side
public import SymPlGH.Paper.ProcedureFormulas

@[expose] public section

attribute [local simp] Function.swap

/-!
# The third stage of the procedure: the search for a labelling

Section 40, the third stage, for a block `B` whose left side is the side of the rows of `B` and
whose right side is the side of the rows of a table `B'` (the transpose of `B`; for a
nonbipartite block, `B` itself), with a colour chosen in each twin class of each side.

* **Test 1** of the second stage (`ClassTest`): the two sides have the same number of twin
  classes, and `B` on the chosen colours is invertible.
* A **labelling** (`ClassLabelling`) is a pair `(e, m)` with `m ≥ 1` and bijections of the twin
  classes of the left side and of the right side with `𝔽₂^e × [m]`.
* `Kst` is the block without magnitudes on the chosen colours:
  `Kst(C, C') = B(x_C, y_{C'}) / (ρ(x_C) ρ'(y_{C'}))` (`chosenTable`), read at the labels.
* From `Kst` the stage computes the quotients whose square roots are the couplings
  (`couplingQuotient`), the scalar `λ = Kst(o, o')`, the Hadamard factor
  `H(a, a') = Kst((0,a),(0,a'))/λ`, the numbers `γ_{(s,a)}` and `γ'_{(s',a')}`
  (`gauge`, `gauge'`) and the phases `θ_x = u_x γ_C`, `θ'_y = u'_y γ'_{C'}`.
* The labelling **passes** (`Passes`) if (T1) `κ_j^4 ≠ 1`; (T2) `H` is a Hadamard matrix with
  root-of-unity entries and the `γ`, `γ'` are roots of unity; (T3) the display
  `Kst = λ γ γ' H ∏_j κ_j^{[s_j ≠ s'_j]}` holds at all labels; (T4) the sign law on the
  weighted sums `∑_{x ∈ (s,a)} n_{ρ(x)} θ_x^d`, for `1 ≤ d ≤ h'` (`SignTest`).

`toLabelling` reads a labelling with its couplings as a `Procedure.Labelling` of `B`, with the
magnitudes `ρ` and the chosen colours; the quantities above are those of the steps
(`rowTwin_eq`, `rowPhaseOf_eq`), and the profiles and weighted sums of the stage are read
on the colour profiles of the steps (`colourProfile_eq`, `weightedSum_eq_gauge`).
-/

noncomputable section

namespace SymPlGH.Paper.Stages

open SymPlGH.Structure SymPlGH.Paper.Magnitudes SymPlGH.Paper.Procedure
open scoped BigOperators

variable {l r : ℕ}

/-- **A labelling** of the twin classes `P` of the left side and `Q` of the right side: a pair
`(e, m)` of integers with `e ≥ 0`, `m ≥ 1`, and bijections of `P` and of `Q` with
`𝔽₂^e × [m]` (bit vector and index). -/
structure ClassLabelling (P Q : Type) where
  e : ℕ
  m : ℕ
  m_pos : 0 < m
  left : P ≃ (Fin e → Bool) × Fin m
  right : Q ≃ (Fin e → Bool) × Fin m

namespace ClassLabelling

variable {P Q : Type} (σ : ClassLabelling P Q)

/-- The labels: a bit vector and an index. -/
abbrev Label : Type := (Fin σ.e → Bool) × Fin σ.m

/-- The first index. -/
def base : Fin σ.m := ⟨0, σ.m_pos⟩

/-- The label `(0, 1)` of the classes `o` and `o'`. -/
def origin : σ.Label := (fun _ => false, σ.base)

/-- The label of `o_j`: index `1`, the `j`-th bit alone equal to `1`. -/
def unitLabel (j : Fin σ.e) : σ.Label := (fun i => decide (i = j), σ.base)

end ClassLabelling

variable {B : Fin l → Fin r → ℂ} {B' : Fin r → Fin l → ℂ} (c : ChosenColours B)
  (c' : ChosenColours B')

/-! ### Test 1 of the second stage -/

/-- **Test 1**: the two sides have the same number of twin classes, and the matrix `B` on the
chosen colours `x_C`, `y_{C'}` is invertible. -/
def ClassTest : Prop :=
  Fintype.card (TwinClass B) = Fintype.card (TwinClass B') ∧
    ∃ N : Matrix (TwinClass B') (TwinClass B) ℂ,
      Matrix.of (fun C C' => B (c.pick C) (c'.pick C')) * N = 1 ∧
        N * Matrix.of (fun C C' => B (c.pick C) (c'.pick C')) = 1

variable (σ : ClassLabelling (TwinClass B) (TwinClass B'))

/-! ### The quantities of the third stage -/

/-- **`Kst`**: the block without magnitudes on the chosen colours, at the labels,
`B(x_C, y_{C'}) / (ρ(x_C) ρ'(y_{C'}))`; every copy of `x_C` and of `y_{C'}` in the block
without magnitudes carries this entry. -/
def chosenTable (p q : σ.Label) : ℂ :=
  B (c.pick (σ.left.symm p)) (c'.pick (σ.right.symm q)) /
    ((magnitude B (c.pick (σ.left.symm p)) : ℂ) * (magnitude B' (c'.pick (σ.right.symm q)) : ℂ))

/-- The quotient whose square roots are the couplings:
`Kst(o_j, o') Kst(o, o'_j) / (Kst(o, o') Kst(o_j, o'_j))`. -/
def couplingQuotient (j : Fin σ.e) : ℂ :=
  chosenTable c c' σ (σ.unitLabel j) σ.origin * chosenTable c c' σ σ.origin (σ.unitLabel j) /
    (chosenTable c c' σ σ.origin σ.origin * chosenTable c c' σ (σ.unitLabel j) (σ.unitLabel j))

/-- The scalar `λ = Kst(o, o')`. -/
def scale : ℂ := chosenTable c c' σ σ.origin σ.origin

/-- The Hadamard factor `H(a, a') = Kst((0,a),(0,a'))/λ`. -/
def hadamard : Matrix (Fin σ.m) (Fin σ.m) ℂ := fun a a' =>
  chosenTable c c' σ (fun _ => false, a) (fun _ => false, a') / scale c c' σ

/-- The product `∏_{j : s_j = 1} κ_j`. -/
def couplingProd (κ : Fin σ.e → ℂ) (s : Fin σ.e → Bool) : ℂ := ∏ j, if s j then κ j else 1

/-- `γ_{(s,a)} = Kst((s,a), o') / (Kst((0,a), o') ∏_{s_j = 1} κ_j)`. -/
def gauge (κ : Fin σ.e → ℂ) (p : σ.Label) : ℂ :=
  chosenTable c c' σ p σ.origin /
    (chosenTable c c' σ (fun _ => false, p.2) σ.origin * couplingProd σ κ p.1)

/-- `γ'_{(s',a')}`, in the same way from the row of `o`. -/
def gauge' (κ : Fin σ.e → ℂ) (q : σ.Label) : ℂ :=
  chosenTable c c' σ σ.origin q /
    (chosenTable c c' σ σ.origin (fun _ => false, q.2) * couplingProd σ κ q.1)

/-- The phase `θ_x = u_x γ_C` of a colour of the left side. -/
def phase (κ : Fin σ.e → ℂ) (x : Fin l) : ℂ :=
  relPhase c x * gauge c c' σ κ (σ.left (twinClass B x))

/-- The phase `θ'_y = u'_y γ'_{C'}` of a colour of the right side. -/
def phase' (κ : Fin σ.e → ℂ) (y : Fin r) : ℂ :=
  relPhase c' y * gauge' c c' σ κ (σ.right (twinClass B' y))

/-- The weighted sum `∑_{x ∈ (s,a)} n_{ρ(x)} θ_x^d` of the left class with the label `p`. -/
def weightedSum (n : ℝ → ℕ) (κ : Fin σ.e → ℂ) (p : σ.Label) (d : ℕ) : ℂ :=
  ∑ x, if σ.left (twinClass B x) = p then (n (magnitude B x) : ℂ) * phase c c' σ κ x ^ d else 0

/-- The weighted sum `∑_{y ∈ (s',a')} n'_{ρ'(y)} θ'_y^d` of the right class with the label `q`. -/
def weightedSum' (n' : ℝ → ℕ) (κ : Fin σ.e → ℂ) (q : σ.Label) (d : ℕ) : ℂ :=
  ∑ y, if σ.right (twinClass B' y) = q then (n' (magnitude B' y) : ℂ) * phase' c c' σ κ y ^ d
    else 0

/-- **(T1)**: `κ_j^4 ≠ 1` for every `j`. -/
def Test1 (κ : Fin σ.e → ℂ) : Prop := ∀ j, κ j ^ 4 ≠ 1

/-- **(T2)**: `H` is a Hadamard matrix with root-of-unity entries, and the numbers `γ` and `γ'`
are roots of unity. -/
def Test2 (κ : Fin σ.e → ℂ) : Prop :=
  IsRootHadamard (hadamard c c' σ) ∧ (∀ p, IsOfFinOrder (gauge c c' σ κ p)) ∧
    ∀ q, IsOfFinOrder (gauge' c c' σ κ q)

/-- **(T3)**: `Kst((s,a),(s',a')) = λ γ_{(s,a)} γ'_{(s',a')} H(a,a') ∏_j κ_j^{[s_j ≠ s'_j]}`. -/
def Test3 (κ : Fin σ.e → ℂ) : Prop :=
  ∀ p q, chosenTable c c' σ p q = scale c c' σ * gauge c c' σ κ p * gauge' c c' σ κ q *
    hadamard c c' σ p.2 q.2 * wordFactor κ p.1 q.1

/-- **(T4), the sign law** at the degrees `1 ≤ d ≤ h'`: a vector `σ_d ∈ 𝔽₂^e` with
`∑_{x ∈ (s,a)} n θ_x^d = (-1)^{σ_d · s} ∑_{x ∈ (0,a)} n θ_x^d` for all classes of the left side,
and likewise on the right. -/
def Test4 (n n' : ℝ → ℕ) (κ : Fin σ.e → ℂ) (h' : ℕ) : Prop :=
  ∀ d, 1 ≤ d ∧ d ≤ h' →
    (∃ b : Fin σ.e → Bool, ∀ p : σ.Label,
      weightedSum c c' σ n κ p d = wordSign b p.1 * weightedSum c c' σ n κ (fun _ => false, p.2) d) ∧
    (∃ b : Fin σ.e → Bool, ∀ q : σ.Label,
      weightedSum' c c' σ n' κ q d = wordSign b q.1 * weightedSum' c c' σ n' κ (fun _ => false, q.2) d)

/-- **The labelling passes** with the couplings `κ` and the order `h'`: (T1) to (T4). -/
def Passes (n n' : ℝ → ℕ) (κ : Fin σ.e → ℂ) (h' : ℕ) : Prop :=
  Test1 σ κ ∧ Test2 c c' σ κ ∧ Test3 c c' σ κ ∧ Test4 c c' σ n n' κ h'

/-- `h'` is a common order of the phases of both sides. -/
def PhaseOrder (κ : Fin σ.e → ℂ) (h' : ℕ) : Prop :=
  0 < h' ∧ (∀ x, phase c c' σ κ x ^ h' = 1) ∧ ∀ y, phase' c c' σ κ y ^ h' = 1

/-- **The matrix returned**: `θ_x θ'_y H(a, a')` on the copies of the left colours and of the
right colours whose classes have the bit vector `0`, `a` and `a'` the indices of their classes. -/
def returned (n n' : ℝ → ℕ) (κ : Fin σ.e → ℂ) :
    Matrix {u : Σ x : Fin l, Fin (n (magnitude B x)) // (σ.left (twinClass B u.1)).1 = fun _ => false}
      {v : Σ y : Fin r, Fin (n' (magnitude B' y)) // (σ.right (twinClass B' v.1)).1 = fun _ => false}
      ℂ :=
  fun u v => phase c c' σ κ u.1.1 * phase' c c' σ κ v.1.1 *
    hadamard c c' σ (σ.left (twinClass B u.1.1)).2 (σ.right (twinClass B' v.1.1)).2

/-! ### The labelling as a labelling of the steps -/

/-- **The labelling with its couplings as a labelling of the steps**: the words and indices are
the labels of the classes, the magnitudes are `ρ` and `ρ'`, the fixed colours are the chosen
ones, the base index is `1`. -/
def toLabelling (κ : Fin σ.e → ℂ) : Labelling B where
  bits := σ.e
  order := σ.m
  rowWord x := (σ.left (twinClass B x)).1
  rowIndex x := (σ.left (twinClass B x)).2
  colWord y := (σ.right (twinClass B' y)).1
  colIndex y := (σ.right (twinClass B' y)).2
  rowMag x := (magnitude B x : ℂ)
  colMag y := (magnitude B' y : ℂ)
  rowRep a s := c.pick (σ.left.symm (s, a))
  colRep a s := c'.pick (σ.right.symm (s, a))
  rowRep_word a s := by simp [c.pick_mem]
  rowRep_index a s := by simp [c.pick_mem]
  colRep_word a s := by simp [c'.pick_mem]
  colRep_index a s := by simp [c'.pick_mem]
  rowBase := σ.base
  colBase := σ.base
  coupling := κ

variable (κ : Fin σ.e → ℂ)

theorem toLabelling_K_rep (p q : σ.Label) :
    (toLabelling c c' σ κ).K ((toLabelling c c' σ κ).rowRep p.2 p.1)
      ((toLabelling c c' σ κ).colRep q.2 q.1) = chosenTable c c' σ p q := rfl

theorem toLabelling_crossRatioAt (j : Fin σ.e) :
    (toLabelling c c' σ κ).crossRatioAt j = couplingQuotient c c' σ j := rfl

theorem toLabelling_scalar : (toLabelling c c' σ κ).scalar = scale c c' σ := rfl

theorem toLabelling_hadamardOf : (toLabelling c c' σ κ).hadamardOf = hadamard c c' σ := rfl

theorem toLabelling_rowGauge (a : Fin σ.m) (s : Fin σ.e → Bool) :
    (toLabelling c c' σ κ).rowGauge a s = gauge c c' σ κ (s, a) := rfl

theorem toLabelling_colGauge (a : Fin σ.m) (s : Fin σ.e → Bool) :
    (toLabelling c c' σ κ).colGauge a s = gauge' c c' σ κ (s, a) := rfl

theorem toLabelling_rep_class (x : Fin l) :
    (toLabelling c c' σ κ).rowRep ((toLabelling c c' σ κ).rowIndex x)
      ((toLabelling c c' σ κ).rowWord x) = c.rep x := by
  change c.pick (σ.left.symm ((σ.left (twinClass B x)).1, (σ.left (twinClass B x)).2)) = _
  simp

theorem toLabelling_colRep_class (y : Fin r) :
    (toLabelling c c' σ κ).colRep ((toLabelling c c' σ κ).colIndex y)
      ((toLabelling c c' σ κ).colWord y) = c'.rep y := by
  change c'.pick (σ.right.symm ((σ.right (twinClass B' y)).1, (σ.right (twinClass B' y)).2)) = _
  simp

section Live

variable (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) (hB' : B' = transposeTable B)
include hl hr live hB'

omit hl hr in
theorem live' : ∀ y x, B' y x ≠ 0 := by subst hB'; exact fun y x => live x y

/-- The quotient `ξ(x)` of the steps is the relative phase `u_x`. -/
theorem rowTwin_eq (x : Fin l) : (toLabelling c c' σ κ).rowTwin x = relPhase c x := by
  have lv' := live' live hB'
  unfold Labelling.rowTwin
  rw [toLabelling_rep_class]
  set o' := (toLabelling c c' σ κ).o'
  change B x o' / ((magnitude B x : ℂ) * (magnitude B' o' : ℂ)) /
    (B (c.rep x) o' / ((magnitude B (c.rep x) : ℂ) * (magnitude B' o' : ℂ))) = _
  rw [relPhase_eq c hl hr live x o']
  have := magnitude_ne_zero hl hr live x
  have := magnitude_ne_zero hl hr live (c.rep x)
  have := magnitude_ne_zero hr hl lv' o'
  have := live (c.rep x) o'
  field_simp

/-- The quotient `η(y)` of the steps is the relative phase `u'_y`. -/
theorem colTwin_eq (y : Fin r) : (toLabelling c c' σ κ).colTwin y = relPhase c' y := by
  have lv' := live' live hB'
  unfold Labelling.colTwin
  rw [toLabelling_colRep_class]
  set o := (toLabelling c c' σ κ).o
  change B o y / ((magnitude B o : ℂ) * (magnitude B' y : ℂ)) /
    (B o (c'.rep y) / ((magnitude B o : ℂ) * (magnitude B' (c'.rep y) : ℂ))) = _
  have e := relPhase_eq c' hr hl lv' y o
  have hy : B' y o = B o y := by subst hB'; rfl
  have hy' : B' (c'.rep y) o = B o (c'.rep y) := by subst hB'; rfl
  rw [hy, hy'] at e
  rw [e]
  have := magnitude_ne_zero hl hr live o
  have := magnitude_ne_zero hr hl lv' y
  have := magnitude_ne_zero hr hl lv' (c'.rep y)
  have := live o (c'.rep y)
  field_simp

/-- The phase of the steps is `θ_x = u_x γ_C`. -/
theorem rowPhaseOf_eq : (toLabelling c c' σ κ).rowPhaseOf = phase c c' σ κ := by
  funext x
  unfold Labelling.rowPhaseOf
  rw [rowTwin_eq c c' σ κ hl hr live hB']
  rfl

/-- The phase of the steps is `θ'_y = u'_y γ'_{C'}`. -/
theorem colPhaseOf_eq : (toLabelling c c' σ κ).colPhaseOf = phase' c c' σ κ := by
  funext y
  unfold Labelling.colPhaseOf
  rw [colTwin_eq c c' σ κ hl hr live hB']
  rfl

end Live

/-! ### Profiles of the stage and colour profiles of the steps -/

open Classical in
/-- A function on the magnitudes read on the complex numbers: its value at the real points,
zero elsewhere. -/
def onReals (f : ℝ → ℂ) : ℂ → ℂ := fun v => if ∃ t : ℝ, (t : ℂ) = v then f v.re else 0

theorem onReals_ofReal (f : ℝ → ℂ) (t : ℝ) : onReals f (t : ℂ) = f t := by
  unfold onReals; rw [if_pos ⟨t, rfl⟩, Complex.ofReal_re]

theorem onReals_smul (k : ℂ) (f : ℝ → ℂ) : onReals (k • f) = k • onReals f := by
  funext v
  by_cases h : ∃ t : ℝ, (t : ℂ) = v <;> simp only [onReals, h, if_true, if_false, Pi.smul_apply,
    smul_eq_mul, mul_zero]

theorem onReals_zero : onReals (0 : ℝ → ℂ) = 0 := by
  funext v; unfold onReals; split_ifs <;> simp

/-- A colour sum over the colours of one class and one magnitude, read on the complex numbers. -/
theorem sum_class_onReals {X : Type} [Fintype X] (C : X → Prop) [DecidablePred C] (ρ : X → ℝ)
    (g : X → ℂ) (v : ℂ) :
    (∑ x, if C x ∧ (ρ x : ℂ) = v then g x else 0) =
      onReals (fun t => ∑ x, if C x ∧ ρ x = t then g x else 0) v := by
  classical
  unfold onReals
  split_ifs with hv
  · obtain ⟨t, rfl⟩ := hv
    rw [Complex.ofReal_re]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Complex.ofReal_inj]
  · refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg]
    rintro ⟨-, hx⟩
    exact hv ⟨_, hx⟩

/-- **The colour profile of the steps** at the label `(s, a)` is `γ_{(s,a)}^d` times the profile
`π_C(d)` of the stage, `C` the class with this label. -/
theorem colourProfile_eq (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0)
    (hB' : B' = transposeTable B) (s : Fin σ.e → Bool) (a : Fin σ.m) (d : ℕ) :
    colourProfile (toLabelling c c' σ κ).rowWord (toLabelling c c' σ κ).rowIndex
        (toLabelling c c' σ κ).rowMag (toLabelling c c' σ κ).rowPhaseOf s a d =
      gauge c c' σ κ (s, a) ^ d • onReals (profile c (σ.left.symm (s, a)) d) := by
  classical
  rw [rowPhaseOf_eq c c' σ κ hl hr live hB', ← onReals_smul]
  funext v
  unfold colourProfile profile
  have e : ∀ x, ((toLabelling c c' σ κ).rowWord x = s ∧ (toLabelling c c' σ κ).rowIndex x = a ∧
      (toLabelling c c' σ κ).rowMag x = v) ↔
      (twinClass B x = σ.left.symm (s, a) ∧ (magnitude B x : ℂ) = v) := by
    intro x
    change ((σ.left (twinClass B x)).1 = s ∧ (σ.left (twinClass B x)).2 = a ∧ _) ↔ _
    have key : σ.left (twinClass B x) = (s, a) ↔
        ((σ.left (twinClass B x)).1 = s ∧ (σ.left (twinClass B x)).2 = a) := Prod.ext_iff
    rw [← and_assoc, ← key, Equiv.apply_eq_iff_eq_symm_apply]
    exact Iff.rfl
  simp_rw [e]
  rw [sum_class_onReals (fun x => twinClass B x = σ.left.symm (s, a)) (magnitude B)]
  congr 1
  funext t
  rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · unfold phase
    rw [hx.1, Equiv.apply_symm_apply, mul_pow, mul_comm]
  · rw [mul_zero]

/-- The same on the right side. -/
theorem colourProfile_eq' (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0)
    (hB' : B' = transposeTable B) (s : Fin σ.e → Bool) (a : Fin σ.m) (d : ℕ) :
    colourProfile (toLabelling c c' σ κ).colWord (toLabelling c c' σ κ).colIndex
        (toLabelling c c' σ κ).colMag (toLabelling c c' σ κ).colPhaseOf s a d =
      gauge' c c' σ κ (s, a) ^ d • onReals (profile c' (σ.right.symm (s, a)) d) := by
  classical
  rw [colPhaseOf_eq c c' σ κ hl hr live hB', ← onReals_smul]
  funext v
  unfold colourProfile profile
  have e : ∀ y, ((toLabelling c c' σ κ).colWord y = s ∧ (toLabelling c c' σ κ).colIndex y = a ∧
      (toLabelling c c' σ κ).colMag y = v) ↔
      (twinClass B' y = σ.right.symm (s, a) ∧ (magnitude B' y : ℂ) = v) := by
    intro y
    change ((σ.right (twinClass B' y)).1 = s ∧ (σ.right (twinClass B' y)).2 = a ∧ _) ↔ _
    have key : σ.right (twinClass B' y) = (s, a) ↔
        ((σ.right (twinClass B' y)).1 = s ∧ (σ.right (twinClass B' y)).2 = a) := Prod.ext_iff
    rw [← and_assoc, ← key, Equiv.apply_eq_iff_eq_symm_apply]
    exact Iff.rfl
  simp_rw [e]
  rw [sum_class_onReals (fun y => twinClass B' y = σ.right.symm (s, a)) (magnitude B')]
  congr 1
  funext t
  rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · unfold phase'
    rw [hy.1, Equiv.apply_symm_apply, mul_pow, mul_comm]
  · rw [mul_zero]

/-- **The weighted sum of the stage** at the label `p` is `γ_p^d` times the weighted sum
`∑_ρ n_ρ π_C(d)_ρ` of the profile of the class `C` with this label. -/
theorem weightedSum_eq_gauge (n : ℝ → ℕ) (p : σ.Label) (d : ℕ) :
    weightedSum c c' σ n κ p d = gauge c c' σ κ p ^ d *
      ∑ ρ ∈ Finset.univ.image (magnitude B), (n ρ : ℂ) * profile c (σ.left.symm p) d ρ := by
  rw [weightedSum_eq, Finset.mul_sum]
  unfold weightedSum
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : (σ.left (twinClass B x) = p) ↔ (twinClass B x = σ.left.symm p) :=
    Equiv.apply_eq_iff_eq_symm_apply σ.left
  by_cases hx : twinClass B x = σ.left.symm p
  · rw [if_pos (e.mpr hx), if_pos hx]
    unfold phase
    rw [e.mpr hx, mul_pow]
    ring
  · rw [if_neg (fun h => hx (e.mp h)), if_neg hx, mul_zero]

/-- The same on the right side. -/
theorem weightedSum_eq_gauge' (n' : ℝ → ℕ) (q : σ.Label) (d : ℕ) :
    weightedSum' c c' σ n' κ q d = gauge' c c' σ κ q ^ d *
      ∑ ρ ∈ Finset.univ.image (magnitude B'), (n' ρ : ℂ) * profile c' (σ.right.symm q) d ρ := by
  rw [weightedSum_eq, Finset.mul_sum]
  unfold weightedSum'
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : (σ.right (twinClass B' y) = q) ↔ (twinClass B' y = σ.right.symm q) :=
    Equiv.apply_eq_iff_eq_symm_apply σ.right
  by_cases hy : twinClass B' y = σ.right.symm q
  · rw [if_pos (e.mpr hy), if_pos hy]
    unfold phase'
    rw [e.mpr hy, mul_pow]
    ring
  · rw [if_neg (fun h => hy (e.mp h)), if_neg hy, mul_zero]

end SymPlGH.Paper.Stages
