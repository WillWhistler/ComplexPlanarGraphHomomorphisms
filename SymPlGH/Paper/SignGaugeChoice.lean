module

public import SymPlGH.Hardness.Ordinary.Chart.Saturation
public import SymPlGH.Hardness.Ordinary.ResidualCalculus
public import SymPlGH.Hardness.Ordinary.ClassAdjoinableReal
public import SymPlGH.Hardness.Ordinary.ChartInterface
public import SymPlGH.Hardness.Ordinary.DiamondPump

@[expose] public section

attribute [local simp] Function.swap

/-!
# Changes of sign of a choice, and renumberings

For a choice `(H, θ)` of an ordinary sheet (an `OrdLift`) and signs `γ = ±1`
on the indices (the classes), the matrix `H^γ(a, a') = γ_a γ_{a'} H(a, a')`
with the phases `γ_{a_x} θ_x` is again a choice (`signGaugeLift`). This
file proves what such a change of sign keeps and what it changes:

* the diagonal of the Hadamard factor (`signGauge_core_diag`), every even
  common period of the entries and phases (`signGauge_period`,
  `signGauge_period_self`);
* the moments are multiplied by `γ_a^d` (`classMoment_signGauge`);
* the class value of a plane gadget is multiplied by `∏ γ_{a_i}^{d_i}` over
  its terminals (`ordinaryClassValue_signGauge`), so the even gadget values on
  indices are unchanged (`ordinaryClassValue_signGauge_even`);
* the libraries of actual binaries and their class matrices
  (`lib_signGauge`, `res_signGauge`), the insertable (adjoinable) matrices
  (`classAdjoinable_signGauge_iff`, `realAdjoinable_signGauge_iff`), the
  limits of even gadget values (`approxEven_signGauge`), the annihilator of
  every partition (`hadamardColumnDual_signGauge`), the diamond of every
  matrix (`realOppositeDiamond_signGauge`, `realDiam_signGauge`), the
  extremal pumps (`isExtremalPump_signGauge_iff`) and the saturation data of
  their grid (`selectedSaturation_signGauge_iff`) are the same for the two
  choices.

Finally a renumbering of the indices inside the classes of a relation does
not change a matrix that is constant on those classes
(`submatrix_eq_of_classes`), in particular a symmetric matrix and the
renumberings inside its row classes (`submatrix_eq_of_rowClasses`).
-/

noncomputable section

namespace SymPlGH.Paper.SignGauge

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.TwoSorted PlanarHom
open scoped BigOperators ComplexConjugate

/-! ### Signs -/

/-- A vector of signs: every entry is `1` or `-1`. -/
def IsSignVector {C : Type} (γ : C → ℂ) : Prop := ∀ a, γ a = 1 ∨ γ a = -1

theorem IsSignVector.mul_self {C : Type} {γ : C → ℂ} (hγ : IsSignVector γ) (a : C) :
    γ a * γ a = 1 := by
  rcases hγ a with h | h <;> rw [h] <;> norm_num

theorem IsSignVector.star_eq {C : Type} {γ : C → ℂ} (hγ : IsSignVector γ) (a : C) :
    star (γ a) = γ a := by
  rcases hγ a with h | h <;> rw [h] <;> simp

theorem IsSignVector.ne_zero {C : Type} {γ : C → ℂ} (hγ : IsSignVector γ) (a : C) : γ a ≠ 0 := by
  rcases hγ a with h | h <;> rw [h] <;> norm_num

theorem IsSignVector.pow_even {C : Type} {γ : C → ℂ} (hγ : IsSignVector γ) (a : C) {N : ℕ}
    (hN : Even N) : γ a ^ N = 1 := by
  obtain ⟨k, rfl⟩ := hN
  rw [← two_mul, pow_mul, sq, hγ.mul_self, one_pow]

/-- The matrix `H^γ(a, a') = γ_a γ_{a'} H(a, a')`. -/
def signGaugeMatrix {C : Type} (γ : C → ℂ) (H : Matrix C C ℂ) : Matrix C C ℂ :=
  fun a b => γ a * γ b * H a b

/-! ### The diamond and the annihilator of a matrix with changed signs -/

section Matrix

variable {C : Type} [Fintype C] {γ : C → ℂ}

theorem oppositeDiamond_signGauge (hγ : IsSignVector γ) (H : Matrix C C ℂ) (S : Matrix C C ℝ) :
    oppositeDiamond (signGaugeMatrix γ H) S = oppositeDiamond H S := by
  ext j l
  rw [oppositeDiamond_apply, oppositeDiamond_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [signGaugeMatrix]
  rcases hγ a with ha | ha <;> rcases hγ b with hb | hb <;> rcases hγ j with hj | hj <;>
    rcases hγ l with hl | hl <;> simp only [ha, hb, hj, hl, star_mul', star_neg, star_one] <;> ring

/-- **The diamond of every matrix is the same for `H` and `H^γ`.** -/
theorem realOppositeDiamond_signGauge (hγ : IsSignVector γ) (H : Matrix C C ℂ)
    (S : Matrix C C ℝ) : realOppositeDiamond (signGaugeMatrix γ H) S = realOppositeDiamond H S := by
  unfold realOppositeDiamond
  rw [oppositeDiamond_signGauge hγ]

/-- The real diamond `Δ(X)` is the same for `H` and `H^γ`. -/
theorem realDiam_signGauge (hγ : IsSignVector γ) (H : Matrix C C ℂ) (X : Matrix C C ℝ) :
    realDiam (signGaugeMatrix γ H) X = realDiam H X := by
  ext i j
  unfold realDiam
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  congr 2
  simp only [diamW, signGaugeMatrix]
  rcases hγ c with hc | hc <;> rcases hγ d with hd | hd <;> rcases hγ i with hi | hi <;>
    rcases hγ j with hj | hj <;> simp only [hc, hd, hi, hj, map_mul, map_neg, map_one] <;> ring

variable [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
theorem diamondColumnPhase_signGauge (hγ : IsSignVector γ) (H : Matrix C C ℂ) (i j a : C) :
    diamondColumnPhase (signGaugeMatrix γ H) i j a = (γ i * γ j) * diamondColumnPhase H i j a := by
  simp only [diamondColumnPhase, signGaugeMatrix, star_mul', hγ.star_eq]
  have := hγ.mul_self a
  linear_combination (γ i * γ j * (H a i * star (H a j))) * this

/-- **The annihilator of every partition is the same for `H` and `H^γ`.** -/
theorem hadamardColumnDual_signGauge (hγ : IsSignVector γ) (H : Matrix C C ℂ)
    (hH : H.IsHadamard) (hH' : (signGaugeMatrix γ H).IsHadamard) (X : Setoid C) :
    hadamardColumnDual (signGaugeMatrix γ H) hH' X = hadamardColumnDual H hH X := by
  ext i j
  show (∀ a b, X.r a b → diamondColumnPhase _ j i a = diamondColumnPhase _ j i b) ↔
    (∀ a b, X.r a b → diamondColumnPhase H j i a = diamondColumnPhase H j i b)
  have hne : γ j * γ i ≠ 0 := mul_ne_zero (hγ.ne_zero j) (hγ.ne_zero i)
  simp only [diamondColumnPhase_signGauge hγ, mul_right_inj' hne]

theorem isSaturated_signGauge_iff (hγ : IsSignVector γ) (H : Matrix C C ℂ)
    (hH : H.IsHadamard) (hH' : (signGaugeMatrix γ H).IsHadamard) (X : Setoid C) (a : ℕ) :
    IsSaturated (signGaugeMatrix γ H) hH' X a ↔ IsSaturated H hH X a := by
  unfold IsSaturated
  rw [hadamardColumnDual_signGauge hγ H hH hH']

/-- A nonnegative endpoint moved along an equality of matrices. -/
def endpointCongr {X Y : Matrix C C ℝ} (E : NonnegEndpoint X) (h : X = Y) : NonnegEndpoint Y :=
  h ▸ E

theorem endpointCongr_e {X Y : Matrix C C ℝ} (E : NonnegEndpoint X) (h : X = Y) :
    (endpointCongr E h).e = E.e := by
  subst h; rfl

theorem endpointCongr_t {X Y : Matrix C C ℝ} (E : NonnegEndpoint X) (h : X = Y) :
    (endpointCongr E h).t = E.t := by
  subst h; rfl

/-- Saturation data move from `H` to any matrix with the same diamonds and
annihilators. -/
theorem selectedSaturation_transfer {H H' : Matrix C C ℂ} {hH : H.IsHadamard}
    {hH' : H'.IsHadamard} (hD : ∀ S, realOppositeDiamond H' S = realOppositeDiamond H S)
    (hA : ∀ X, hadamardColumnDual H' hH' X = hadamardColumnDual H hH X) (N : Matrix C C ℝ) :
    Nonempty (SelectedSaturation H hH N) → Nonempty (SelectedSaturation H' hH' N) := by
  rintro ⟨S⟩
  have hDN : realOppositeDiamond H N = realOppositeDiamond H' N := (hD N).symm
  have hsat : ∀ X a, IsSaturated H' hH' X a ↔ IsSaturated H hH X a := by
    intro X a; unfold IsSaturated; rw [hA]
  refine ⟨{ endN := S.endN
            endD := endpointCongr S.endD hDN
            e_eq := by rw [endpointCongr_e]; exact S.e_eq
            sizes := by rw [endpointCongr_t]; exact S.sizes
            twin_sat := (hsat _ _).mpr S.twin_sat
            supp_sat := (hsat _ _).mpr S.supp_sat
            diam_twin := ?_
            diam_supp := ?_
            dual_twin := by rw [hA, hA]; exact S.dual_twin
            dual_supp := by rw [hA, hA]; exact S.dual_supp
            diam_twinAverage := ?_ }⟩
  · intro i j; rw [hD, hA]; exact S.diam_twin i j
  · intro i j; rw [hD, hA]; exact S.diam_supp i j
  · intro i j; rw [hD, hA]; exact S.diam_twinAverage i j

end Matrix

/-! ### The choice with changed signs -/

variable {q : ℕ} {P : Presentation q}

/-- The period of a choice is even. -/
theorem even_period (L : OrdLift P) : Even L.period := L.toPeriodicLift.period_even

/-- **The choice `(H^γ, γθ)`**: for signs `γ` on the indices, the Hadamard
factor `H^γ(a, a') = γ_a γ_{a'} H(a, a')` with the phases `γ_{a_x} θ_x`, the
scalar and the twin classes kept. -/
def signGaugeLift (L : OrdLift P) (γ : Fin L.order → ℂ) (hγ : IsSignVector γ) : OrdLift P where
  toPeriodicLift :=
    { L.toPeriodicLift with
      fullPeriod := none
      rowPhase := fun x => γ (L.rowClass x) * L.rowPhase x
      colPhase := fun x => γ (L.rowClass x) * L.rowPhase x
      core := signGaugeMatrix γ L.core
      rowPhase_torsion := fun x =>
        ⟨L.period, L.period_pos, by
          rw [mul_pow, hγ.pow_even _ (even_period L), one_mul]
          exact OrdinaryLift.rowPhase_torsion' (M := edge P) L x⟩
      colPhase_torsion := fun x =>
        ⟨L.period, L.period_pos, by
          rw [mul_pow, hγ.pow_even _ (even_period L), one_mul]
          exact OrdinaryLift.rowPhase_torsion' (M := edge P) L x⟩
      core_torsion := fun a b =>
        ⟨L.period, L.period_pos, by
          simp only [signGaugeMatrix]
          rw [mul_pow, mul_pow, hγ.pow_even _ (even_period L), hγ.pow_even _ (even_period L),
            one_mul, one_mul]
          exact OrdinaryLift.core_torsion' (M := edge P) L a b⟩
      hadamard := by
        ext a b
        have h := congrFun (congrFun L.hadamard a) b
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul] at h ⊢
        simp only [signGaugeMatrix, star_mul', hγ.star_eq]
        have e : ∀ c, γ a * γ c * L.core a c * (γ b * γ c * star (L.core b c)) =
            (γ a * γ b) * (L.core a c * star (L.core b c)) := by
          intro c
          have := hγ.mul_self c
          linear_combination (γ a * γ b * (L.core a c * star (L.core b c))) * this
        simp only [e, ← Finset.mul_sum, h]
        split_ifs with hab
        · subst hab; rw [hγ.mul_self, one_mul]
        · rw [mul_zero, mul_zero]
      entry := fun x y => by
        have h := OrdinaryLift.entry' (M := edge P) L x y
        have hc : L.colClass y = L.rowClass y := by rw [L.class_eq]
        show P.field.complexEmbedding (edge P x y) = _
        rw [h, hc]
        simp only [signGaugeMatrix]
        have hx := hγ.mul_self (L.rowClass x)
        have hy := hγ.mul_self (L.rowClass y)
        linear_combination (-(L.scale * L.rowPhase x * L.rowPhase y *
            L.core (L.rowClass x) (L.rowClass y) * (γ (L.rowClass y) * γ (L.rowClass y)))) * hx +
          (-(L.scale * L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y))) * hy }
  class_eq := L.class_eq
  phase_eq := rfl
  core_symmetric := by
    ext a b
    have h := congrFun (congrFun L.core_symmetric a) b
    simp only [Matrix.transpose_apply] at h ⊢
    simp only [signGaugeMatrix, h]
    ring

variable (L : OrdLift P) {γ : Fin L.order → ℂ} (hγ : IsSignVector γ)

@[simp] theorem signGauge_order : (signGaugeLift L γ hγ).order = L.order := rfl

@[simp] theorem signGauge_rowClass : (signGaugeLift L γ hγ).rowClass = L.rowClass := rfl

theorem signGauge_core : (signGaugeLift L γ hγ).core = signGaugeMatrix γ L.core := rfl

theorem signGauge_core_apply (a b : Fin L.order) :
    (signGaugeLift L γ hγ).core a b = γ a * γ b * L.core a b := rfl

theorem signGauge_rowPhase (x : Fin q) :
    (signGaugeLift L γ hγ).rowPhase x = γ (L.rowClass x) * L.rowPhase x := rfl

/-- **Unit diagonal is kept.** -/
theorem signGauge_core_diag (hdiag : ∀ a, L.core a a = 1) (a : Fin L.order) :
    (signGaugeLift L γ hγ).core a a = 1 := by
  rw [signGauge_core_apply, hγ.mul_self, one_mul, hdiag]

/-- **Every even common period is kept**: if the phases and the entries of
`H` are `N`-th roots of unity for an even `N`, so are those of the new
choice. -/
theorem signGauge_period {N : ℕ} (hN : Even N) (hθ : ∀ x, L.rowPhase x ^ N = 1)
    (hH : ∀ a b, L.core a b ^ N = 1) :
    (∀ x, (signGaugeLift L γ hγ).rowPhase x ^ N = 1) ∧
      ∀ a b : Fin L.order, (signGaugeLift L γ hγ).core a b ^ N = 1 := by
  refine ⟨fun x => ?_, fun a b => ?_⟩
  · rw [signGauge_rowPhase, mul_pow, hγ.pow_even _ hN, one_mul, hθ]
  · change (γ a * γ b * L.core a b) ^ N = 1
    rw [mul_pow, mul_pow, hγ.pow_even _ hN, hγ.pow_even _ hN, one_mul, one_mul, hH]

/-- The period of the original choice is an even period of the new one. -/
theorem signGauge_period_self :
    (∀ x, (signGaugeLift L γ hγ).rowPhase x ^ L.period = 1) ∧
      ∀ a b : Fin L.order, (signGaugeLift L γ hγ).core a b ^ L.period = 1 :=
  signGauge_period L hγ (even_period L) (OrdinaryLift.rowPhase_torsion' (M := edge P) L)
    (OrdinaryLift.core_torsion' (M := edge P) L)

/-- **The moments are multiplied by `γ_a^d`.** -/
theorem classMoment_signGauge (d : ℕ) (a : Fin L.order) :
    Hardness.Ordinary.classMoment (signGaugeLift L γ hγ) d a = γ a ^ d * Hardness.Ordinary.classMoment L d a := by
  unfold Hardness.Ordinary.classMoment
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [signGauge_rowPhase, (Finset.mem_filter.mp hx).2, mul_pow]

/-- **The class value of a plane gadget** with the new choice is the old one
times `∏_i γ_{a_i}^{d_i}` over the terminals, `d_i` the degree of the
terminal `i`. -/
theorem ordinaryClassValue_signGauge {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) (a : Fin n → Fin L.order) :
    ordinaryClassValue P.field.complexEmbedding (M := edge P) (signGaugeLift L γ hγ) G a =
      (∏ i, γ (a i) ^ G.degree (.inl i)) *
        ordinaryClassValue P.field.complexEmbedding (M := edge P) L G a := by
  unfold ordinaryClassValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  set f : Fin n ⊕ V → Fin L.order := Sum.elim a (L.rowClass ∘ col) with hf
  have hedges : ∏ e, (signGaugeLift L γ hγ).core (f (G.src e)) (f (G.dst e)) =
      (∏ w, γ (f w) ^ G.degree w) * ∏ e, L.core (f (G.src e)) (f (G.dst e)) := by
    rw [PlanarHom.MultiGraph.prod_pow_degree G (fun w => γ (f w)),
      ← Finset.prod_mul_distrib]
    rfl
  have hsplit : (∏ w, γ (f w) ^ G.degree w) =
      (∏ i, γ (a i) ^ G.degree (.inl i)) * ∏ v, γ (L.rowClass (col v)) ^ G.degree (.inr v) := by
    rw [Fintype.prod_sum_type]
    rfl
  have hphase : ∏ v, (signGaugeLift L γ hγ).rowPhase (col v) ^ G.degree (.inr v) =
      (∏ v, γ (L.rowClass (col v)) ^ G.degree (.inr v)) *
        ∏ v, L.rowPhase (col v) ^ G.degree (.inr v) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [signGauge_rowPhase, mul_pow]
  have hsq : (∏ v, γ (L.rowClass (col v)) ^ G.degree (.inr v)) *
      (∏ v, γ (L.rowClass (col v)) ^ G.degree (.inr v)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun v _ => ?_
    rw [← mul_pow, hγ.mul_self, one_pow]
  change (∏ v, (signGaugeLift L γ hγ).rowPhase (col v) ^ G.degree (.inr v)) *
      ∏ e, (signGaugeLift L γ hγ).core (f (G.src e)) (f (G.dst e)) =
    (∏ i, γ (a i) ^ G.degree (.inl i)) *
      ((∏ v, L.rowPhase (col v) ^ G.degree (.inr v)) * ∏ e, L.core (f (G.src e)) (f (G.dst e)))
  rw [hphase, hedges, hsplit]
  linear_combination ((∏ i, γ (a i) ^ G.degree (.inl i)) *
    ((∏ v, L.rowPhase (col v) ^ G.degree (.inr v)) * ∏ e, L.core (f (G.src e)) (f (G.dst e)))) * hsq

/-- **The even gadget values on indices are the same for the two choices.** -/
theorem ordinaryClassValue_signGauge_even {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) (heven : ∀ i, Even (G.degree (.inl i)))
    (a : Fin n → Fin L.order) :
    ordinaryClassValue P.field.complexEmbedding (M := edge P) (signGaugeLift L γ hγ) G a =
      ordinaryClassValue P.field.complexEmbedding (M := edge P) L G a := by
  rw [ordinaryClassValue_signGauge, Finset.prod_eq_one fun i _ => hγ.pow_even _ (heven i),
    one_mul]

/-- The twin covariance of every exponent is the same for the two choices. -/
theorem covL_signGauge (k : ℕ) (T : Matrix (Fin q) (Fin q) P.field.K) :
    CovL P (signGaugeLift L γ hγ) k T ↔ CovL P L k T := by
  unfold CovL
  refine forall_congr' fun x => forall_congr' fun x' => forall_congr' fun z => ?_
  refine imp_congr_right fun hxx' => ?_
  simp only [signGauge_rowClass] at hxx'
  simp only [signGauge_rowPhase, mul_pow, ← hxx']
  have hne : γ (L.rowClass x) ^ k ≠ 0 := pow_ne_zero _ (hγ.ne_zero _)
  constructor
  · intro h
    apply mul_left_cancel₀ hne
    linear_combination h
  · intro h
    linear_combination γ (L.rowClass x) ^ k * h

theorem covR_signGauge (k : ℕ) (T : Matrix (Fin q) (Fin q) P.field.K) :
    CovR P (signGaugeLift L γ hγ) k T ↔ CovR P L k T := by
  unfold CovR
  refine forall_congr' fun z => forall_congr' fun y => forall_congr' fun y' => ?_
  refine imp_congr_right fun hyy' => ?_
  simp only [signGauge_rowClass] at hyy'
  simp only [signGauge_rowPhase, mul_pow, ← hyy']
  have hne : γ (L.rowClass y) ^ k ≠ 0 := pow_ne_zero _ (hγ.ne_zero _)
  constructor
  · intro h
    apply mul_left_cancel₀ hne
    linear_combination h
  · intro h
    linear_combination γ (L.rowClass y) ^ k * h

/-- **The libraries of actual binaries are the same.** -/
theorem lib_signGauge (k l : ℕ) : Lib P (signGaugeLift L γ hγ) k l = Lib P L k l := by
  ext T
  simp only [Lib, Set.mem_ofPred_eq, covL_signGauge, covR_signGauge]

/-- The class matrix of a binary is the same. -/
theorem res_signGauge (T : Matrix (Fin q) (Fin q) P.field.K) :
    res P (signGaugeLift L γ hγ) T = res P L T := rfl

theorem classAdjoinable_signGauge_of {R : Matrix (Fin L.order) (Fin L.order) Qbar}
    (h : ClassAdjoinable L R) : ClassAdjoinable (signGaugeLift L γ hγ) R := by
  induction h with
  | @actual T hT c =>
      exact ClassAdjoinable.actual (L := signGaugeLift L γ hγ)
        (by rw [lib_signGauge]; exact hT) c
  | @network n Rs hRs N hN ih => exact ClassAdjoinable.network (L := signGaugeLift L γ hγ) Rs ih hN
  | @physicalNetwork n Rs hRs R hN ih =>
      exact ClassAdjoinable.physicalNetwork (L := signGaugeLift L γ hγ) Rs ih hN
  | @positiveClosure n Rs hRs Z positive real member ih =>
      exact ClassAdjoinable.positiveClosure (L := signGaugeLift L γ hγ) Rs ih positive real member
  | @supportClosure n Rs hRs S Z zero positive real member ih =>
      exact ClassAdjoinable.supportClosure (L := signGaugeLift L γ hγ) Rs ih S zero positive real
        member
  | @compatible A B hA hzero hcompat ih =>
      exact ClassAdjoinable.compatible (L := signGaugeLift L γ hγ) ih hzero hcompat

theorem classAdjoinable_of_signGauge
    {R : Matrix (Fin (signGaugeLift L γ hγ).order) (Fin (signGaugeLift L γ hγ).order) Qbar}
    (h : ClassAdjoinable (signGaugeLift L γ hγ) R) : ClassAdjoinable L R := by
  induction h with
  | @actual T hT c =>
      exact ClassAdjoinable.actual (L := L) (by rw [← lib_signGauge L hγ]; exact hT) c
  | @network n Rs hRs N hN ih => exact ClassAdjoinable.network (L := L) Rs ih hN
  | @physicalNetwork n Rs hRs R hN ih => exact ClassAdjoinable.physicalNetwork (L := L) Rs ih hN
  | @positiveClosure n Rs hRs Z positive real member ih =>
      exact ClassAdjoinable.positiveClosure (L := L) Rs ih positive real member
  | @supportClosure n Rs hRs S Z zero positive real member ih =>
      exact ClassAdjoinable.supportClosure (L := L) Rs ih S zero positive real member
  | @compatible A B hA hzero hcompat ih => exact ClassAdjoinable.compatible (L := L) ih hzero hcompat

/-- **The adjoinable class matrices are the same.** -/
theorem classAdjoinable_signGauge_iff (R : Matrix (Fin L.order) (Fin L.order) Qbar) :
    ClassAdjoinable (signGaugeLift L γ hγ) R ↔ ClassAdjoinable L R :=
  ⟨classAdjoinable_of_signGauge L hγ, classAdjoinable_signGauge_of L hγ⟩

/-- **The insertable matrices are the same.** -/
theorem realAdjoinable_signGauge_iff (M : Matrix (Fin L.order) (Fin L.order) ℝ) :
    RealAdjoinable (signGaugeLift L γ hγ) M ↔ RealAdjoinable L M := by
  constructor
  · rintro ⟨R, s, hs, hR, read⟩
    exact ⟨R, s, hs, classAdjoinable_of_signGauge L hγ hR, read⟩
  · rintro ⟨R, s, hs, hR, read⟩
    exact ⟨R, s, hs, classAdjoinable_signGauge_of L hγ hR, read⟩

/-- **The limits of even gadget values are the same.** -/
theorem approxEven_signGauge (n : ℕ) : ApproxEven P (signGaugeLift L γ hγ) n = ApproxEven P L n := rfl

/-- The actual class pumps are the same. -/
theorem classActualPump_signGauge_iff (X : Matrix (Fin L.order) (Fin L.order) ℝ) :
    ClassActualPump P (signGaugeLift L γ hγ) X ↔ ClassActualPump P L X := by
  unfold ClassActualPump
  constructor <;> rintro ⟨h1, T, hT, c, hc, h⟩
  · exact ⟨h1, T, by rw [lib_signGauge] at hT; exact hT, c, hc, h⟩
  · exact ⟨h1, T, by rw [lib_signGauge]; exact hT, c, hc, h⟩

/-- **The extremal pumps are the same.** -/
theorem isExtremalPump_signGauge_iff (X : Matrix (Fin L.order) (Fin L.order) ℝ) :
    IsExtremalPump P (signGaugeLift L γ hγ) X ↔ IsExtremalPump P L X := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(classActualPump_signGauge_iff L hγ X).mp h1, h2,
      fun Y hY hf => h3 Y ((classActualPump_signGauge_iff L hγ Y).mpr hY) hf⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(classActualPump_signGauge_iff L hγ X).mpr h1, h2,
      fun Y hY hf => h3 Y ((classActualPump_signGauge_iff L hγ Y).mp hY) hf⟩

/-- The diamond of every class matrix is the same for the two choices. -/
theorem realOppositeDiamond_signGauge_core (S : Matrix (Fin L.order) (Fin L.order) ℝ) :
    realOppositeDiamond (signGaugeLift L γ hγ).core S = realOppositeDiamond L.core S :=
  realOppositeDiamond_signGauge hγ L.core S

/-- **The saturation data of a pump (its grid) are the same** for the two
choices. -/
theorem selectedSaturation_signGauge_iff (hH : L.core.IsHadamard)
    (hH' : (signGaugeLift L γ hγ).core.IsHadamard) (N : Matrix (Fin L.order) (Fin L.order) ℝ) :
    Nonempty (SelectedSaturation (signGaugeLift L γ hγ).core hH' N) ↔
      Nonempty (SelectedSaturation L.core hH N) :=
  ⟨selectedSaturation_transfer (fun S => (realOppositeDiamond_signGauge hγ L.core S).symm)
      (fun X => (hadamardColumnDual_signGauge hγ L.core hH hH' X).symm) N,
    selectedSaturation_transfer (fun S => realOppositeDiamond_signGauge hγ L.core S)
      (fun X => hadamardColumnDual_signGauge hγ L.core hH hH' X) N⟩

/-! ### Renumberings -/

/-- **A renumbering inside the classes** of a relation does not change a
matrix that is constant on those classes. -/
theorem submatrix_eq_of_classes {C R : Type} (S : Setoid C) (X : Matrix C C R)
    (hconst : ∀ a a' b b', S.r a a' → S.r b b' → X a b = X a' b') (σ : C ≃ C)
    (hσ : ∀ a, S.r (σ a) a) : X.submatrix σ σ = X := by
  ext a b
  exact hconst _ _ _ _ (hσ a) (hσ b)

/-- **A renumbering that preserves the row classes** of a symmetric matrix does
not change it. -/
theorem submatrix_eq_of_rowClasses {C R : Type} [DecidableEq C] (X : Matrix C C R)
    (hsym : ∀ a b, X a b = X b a) (σ : C ≃ C) (hσ : ∀ a, X (σ a) = X a) :
    X.submatrix σ σ = X := by
  ext a b
  simp only [Matrix.submatrix_apply]
  rw [hσ a, hsym a (σ b), hσ b, hsym]

end SymPlGH.Paper.SignGauge
