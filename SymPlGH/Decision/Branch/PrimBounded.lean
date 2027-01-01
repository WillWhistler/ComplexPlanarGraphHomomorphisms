module

public import SymPlGH.Decision.Bounded.Test
public import SymPlGH.Decision.Branch.PrimWitBuild
public import SymPlGH.Decision.Branch.PrimQuadNec
public import SymPlGH.Decision.Branch.PrimRelabel
public import SymPlGH.Decision.Branch.RelCands
public import SymPlGH.Structure.Primary.FieldsPhase
public import SymPlGH.Structure.Primary.Lift

/-!
# Lemma 45.1 on the computed list of certificates

Lemma 45.1(b), with the bounds of Theorem 45.2. In the sorted case these checks are run first. A
failed test rules out finite type. The check `primaryCert` is sound (`primaryCert_soundC`: a passing certificate
gives the outcome of Lemma 45.1) and complete on the list `primCands` (`primaryCert_completeB`):
at a sorted sheet with finite raw type the lift is renumbered so that colour `0` lies in class
`0` (`colourZeroLift`), the necessity of Theorem 11.1 gives the split and the moment laws
(`primaryNecessity_of_phases`), the quadratic marks are necessary (`easyMark_normalizedMoment`),
and the certificate of the choices at the period `N = Spec.tExp c` (`primWit`) is a candidate
passing the check (`buildFacts_witIn`, `primaryCert_of_buildFacts`). Its index `t = ν₂(N)` is
positive and `2 ^ t` divides its coupon exponent and its period `N` (`primWitT_twoPow`): `N` is
the least common multiple of `1, …, 2D` with `D = degBound c.vars ≥ 2`, so `2 ∣ N`.

The choices also have the laws `WitLaws` that the finite tests do not record: the coupon exponent
is the period `N ≥ 2`, the classes are those of the lift and have one size on each shore, and the
core has order dividing `N` with rows and columns orthogonal for `z ↦ z^{N-1}`. The core is the
complex Hadamard core of the lift up to torsion gauges (`coreLaws_of_gauge`), and its entries are
roots of unity among the numbers of the code, of order dividing `N` (`tors`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.Arithmetic PlanarCounting.Statement SymPlGH.TwoSorted
open SymPlGH.Assembly SymPlGH.Decision.Bounded

/-- A sorted code is not in ordinary mode. -/
theorem ordinary_false_of_isSortedB {c : SheetCode} (hs : isSortedB c = true) : c.ordinary = false := by
  cases hc : c.ordinary
  · rfl
  · exfalso
    simp only [isSortedB, Bool.or_eq_true, decide_eq_true_eq, branchOf, hc, Bool.cond_true] at hs
    rcases h1 : orderOneB c <;> rcases h2 : oddB c <;> simp [h1, h2] at hs

/-- **Soundness of the check of Lemma 45.1.** -/
theorem primaryCert_soundC : PrimarySoundC primaryCert := by
  intro c S w hd hS _ hp
  cases S with
  | ordinary P => trivial
  | sorted F B =>
    obtain ⟨h, hf⟩ := primaryCert_data hd hS hp
    exact ⟨buildData hf⟩

/-- **The laws of the choices of Lemma 45.1 at a sorted sheet** that the finite tests do not
record (Section 6): the coupon exponent is the period `N ≥ 2`, the classes have one
size on each shore, and the core has order dividing `N` with rows and columns orthogonal for the
pairing `z ↦ z^{N-1}`. -/
structure WitLaws {F : ExactFieldPresentation} {l r : ℕ} (B : Fin l → Fin r → F.K) (I : PrimIn l r) :
    Prop where
  coupon : I.coupon = I.period
  wide : 2 ≤ I.period
  leftSize : ∃ s, 0 < s ∧ ∀ i, Fintype.card {x // I.lcl x = i} = s
  rightSize : ∃ s, 0 < s ∧ ∀ j, Fintype.card {y // I.rcl y = j} = s
  periodic : ∀ i j, I.core B i j ^ I.period = 1
  rows : ∀ i i', ∑ j, I.core B i j * I.core B i' j ^ (I.period - 1) =
    if i = i' then (I.q : F.K) else 0
  columns : ∀ j j', ∑ i, I.core B i j * I.core B i j' ^ (I.period - 1) =
    if j = j' then (I.q : F.K) else 0

/-- The period `N = Spec.tExp c` is at least `2` at a code with described variables. -/
theorem two_le_tExp {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ RealTest.Describes c.vars L) :
    2 ≤ Spec.tExp c := by
  have h2 : 2 ∣ Spec.tExp c :=
    dvd_torsionExp (D := degBound c.vars) (k := 2) (by norm_num) (by have := degBound_ge_two hL; omega)
  exact Nat.le_of_dvd (tExp_pos c) h2

/-- Two exponents killing a nonzero element give the same power one below. -/
theorem pow_pred_eq_pow_pred {K : Type*} [Field K] {z : K} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (za : z ^ a = 1) (zb : z ^ b = 1) : z ^ (a - 1) = z ^ (b - 1) := by
  have hz : z ≠ 0 := by rintro rfl; rw [zero_pow ha.ne'] at za; exact zero_ne_one za
  have e1 : z ^ (a - 1) * z = 1 := by rw [← pow_succ, Nat.sub_add_cancel ha, za]
  have e2 : z ^ (b - 1) * z = 1 := by rw [← pow_succ, Nat.sub_add_cancel hb, zb]
  exact mul_right_cancel₀ hz (e1.trans e2.symm)

/-- **The choices of Lemma 45.1 at a sorted sheet with finite raw type**: classes,
representatives and a split whose certificates (with any tables) pass the combinatorial check,
with choices satisfying the finite tests and the laws `WitLaws`. -/
theorem sorted_witness {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}
    {L : List ℝ} (hL : List.Forall₂ RealTest.Describes c.vars L)
    (E : EntryVals c L (fun x y => F.complexEmbedding (B x y)))
    (hS : (EdgeProblem.sorted F B).IsSheet) (hFRT : (EdgeProblem.sorted F B).FRT) :
    ∃ (q m n : ℕ) (lcl : Fin l → Fin q) (rcl : Fin r → Fin q) (lrep : Fin q → Fin l)
      (rrep : Fin q → Fin r) (row col : Fin q ≃ Fin m × Fin n) (I : PrimIn l r),
      BuildFacts B I ∧ (∀ cx mo bl, ShapeOK (primWitT c lcl rcl lrep rrep row col cx mo bl) l r) ∧
      (∀ cx mo bl (h : ShapeOK (primWitT c lcl rcl lrep rrep row col cx mo bl) l r), toIn h = I) ∧
      q ≤ l ∧ 0 < m ∧ 0 < n ∧ q = m * n ∧ I.q = q ∧ I.n = n ∧ I.t = nuN c ∧ I.period = Spec.tExp c ∧
      WitLaws B I := by
  have memB : ∀ x y, F.complexEmbedding (B x y) ∈ genField L := fun x y => by
    rw [← E.val x y]; exact val_mem_genField L _
  have nzB : ∀ x y, B x y ≠ 0 := fun x y h0 => E.nz x y (by rw [h0, map_zero])
  obtain ⟨L₀⟩ := hS
  -- both shores are nonempty
  have onto : ∀ {k o : ℕ} (cls : Fin k → Fin o) {size : ℕ}, 0 < size →
      (∀ i, Fintype.card {x // cls x = i} = size) → ∀ i, ∃ x, cls x = i := by
    intro k o cls size pos card i
    have : 0 < Fintype.card {x // cls x = i} := (card i).symm ▸ pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x, hx⟩
  have hl : 0 < l := by
    obtain ⟨x, -⟩ := onto L₀.rowClass L₀.rowSize_pos L₀.row_card ⟨0, L₀.order_pos⟩
    exact Fin.pos x
  have hr : 0 < r := by
    obtain ⟨y, -⟩ := onto L₀.colClass L₀.colSize_pos L₀.col_card ⟨0, L₀.order_pos⟩
    exact Fin.pos y
  set L₁ := colourZeroLift L₀ hl hr
  have hq : 0 < L₁.order := L₁.order_pos
  -- the necessity
  obtain ⟨h, hpos, hdiv, conclude⟩ :=
    SymPlGH.Evaluation.Sorted.primaryNecessity_of_phases SymPlGH.Evaluation.Sorted.phaseNecessity F B L₁ hFRT
  obtain ⟨D, κ, period, coupon, left, right, rowOne, colOne, live, scaled, gauge⟩ :=
    SymPlGH.Structure.Primary.exists_twinPhaseData L₁ h hpos hdiv
  obtain ⟨m, n, A, C, row, col, G, _, _, oddRows, oddColumns, oP, t, positive, oPodd, tensor, outer,
    inner, hadC, oddG, read, parentPeriod, roots, laws, finite⟩ :=
    conclude D κ period coupon left right rowOne colOne live scaled gauge
  -- the odd period enlarged by three
  have oPodd3 : Odd (oP * 3) := oPodd.mul (by decide)
  have outer3 : ∀ i j, A i j ^ (oP * 3) = 1 := fun i j => by rw [pow_mul, outer, one_pow]
  have parent3 : D.period ∣ oP * 3 * 2 ^ t := parentPeriod.trans ⟨3, by ring⟩
  have roots3 : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oP * 3 * 2 ^ t) = 1 := fun side d i => by
    rcases roots side d i with h0 | h1
    · exact .inl h0
    · exact .inr (by rw [show oP * 3 * 2 ^ t = oP * 2 ^ t * 3 by ring, pow_mul, h1, one_pow])
  have laws3 := TwinPhaseCompletionData.MomentLaws.mul D row col laws 3
  have wide3 : 1 < oP * 3 := by have := oPodd.pos; omega
  obtain ⟨quadL, quadR⟩ := easyMark_normalizedMoment D A C row col positive (oP * 3) oPodd3 t tensor
    outer3 inner hadC oddRows oddColumns oddG read parent3 roots3 laws3 wide3
    (fun side => finite 2 (fun _ => side))
  -- the classes of colour `0` and the representatives
  have cls0L : D.leftClass ⟨0, hl⟩ = ⟨0, hq⟩ := by rw [left]; exact colourZeroLift_row L₀ hl hr
  have cls0R : D.rightClass ⟨0, hr⟩ = ⟨0, hq⟩ := by rw [right]; exact colourZeroLift_col L₀ hl hr
  have ontoL : ∀ i, ∃ x, D.leftClass x = i := by
    rw [left]; exact onto L₁.rowClass L₁.rowSize_pos L₁.row_card
  have ontoR : ∀ j, ∃ y, D.rightClass y = j := by
    rw [right]; exact onto L₁.colClass L₁.colSize_pos L₁.col_card
  classical
  let lrep : Fin L₁.order → Fin l := fun i => if i = ⟨0, hq⟩ then ⟨0, hl⟩ else Classical.choose (ontoL i)
  let rrep : Fin L₁.order → Fin r := fun j => if j = ⟨0, hq⟩ then ⟨0, hr⟩ else Classical.choose (ontoR j)
  have repL : ∀ i, D.leftClass (lrep i) = i := fun i => by
    by_cases h0 : i = ⟨0, hq⟩
    · simp only [lrep, h0, ↓reduceIte, cls0L]
    · simp only [lrep, h0, ↓reduceIte]; exact Classical.choose_spec (ontoL i)
  have repR : ∀ j, D.rightClass (rrep j) = j := fun j => by
    by_cases h0 : j = ⟨0, hq⟩
    · simp only [rrep, h0, ↓reduceIte, cls0R]
    · simp only [rrep, h0, ↓reduceIte]; exact Classical.choose_spec (ontoR j)
  have lr0 : (lrep ⟨0, hq⟩).val = 0 := by simp [lrep]
  have rr0 : (rrep ⟨0, hq⟩).val = 0 := by simp [rrep]
  have oddm : Odd m := by
    have hcard := Nat.card_congr oddRows
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    rw [hcard]; exact oddG
  have hqmn : L₁.order = m * n := by simpa using Fintype.card_congr row
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hqmn; omega
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hqmn; omega
  have hql : L₁.order ≤ l := by
    have := Fintype.card_le_of_surjective _ (fun i => ontoL i)
    simpa using this
  refine ⟨_, _, _, D.leftClass, D.rightClass, lrep, rrep, row, col,
    witIn c hl hr hq D.leftClass D.rightClass lrep rrep row col, ?_,
    fun cx mo bl => shapeOK_primWitT hl hr hq repL repR (by rw [cls0L]) (by rw [cls0R]) lr0 rr0 oddm,
    fun cx mo bl h => toIn_primWitT hl hr hq h, hql, hm, hn, hqmn, rfl, rfl, rfl, rfl, ?_⟩
  · exact buildFacts_witIn hL memB nzB hl hr hq D κ cls0L cls0R rowOne colOne live scaled lrep rrep
      repL repR row col A C oddRows oddColumns (oP * 3) t oPodd3 tensor outer3 inner hadC oddG read
      roots3 laws3 quadL quadR
  -- the laws of the core: the Hadamard core of the lift up to torsion gauges, at the period `N`
  have core_eq : ∀ i j, (witIn c hl hr hq D.leftClass D.rightClass lrep rrep row col).core B i j =
      D.core i j :=
    core_wI hl hr hq D κ cls0L cls0R rowOne colOne live scaled lrep rrep repL repR row col (c := c)
  obtain ⟨ρ, σ, hρ, hσ, gread⟩ := gauge
  have Ltors : ∀ a b, L₁.core a b ^ h = 1 := fun a b => by
    obtain ⟨k, hk⟩ := hdiv
    rw [hk, pow_mul, L₁.core_pow_period, one_pow]
  obtain ⟨Dper, Drows, Dcols⟩ :=
    SymPlGH.Structure.Primary.coreLaws_of_gauge hpos D.core L₁.core L₁.hadamard Ltors ρ σ hρ hσ gread
  have per : ∀ i j,
      (witIn c hl hr hq D.leftClass D.rightClass lrep rrep row col).core B i j ^ Spec.tExp c = 1 :=
    fun i j => tors hL (mem_core memB hl hr hq D lrep rrep row col (c := c) i j) hpos
      (by rw [core_eq]; exact Dper i j)
  have pred : ∀ i j, D.core i j ^ (Spec.tExp c - 1) = D.core i j ^ (h - 1) := fun i j =>
    pow_pred_eq_pow_pred (tExp_pos c) hpos (by rw [← core_eq]; exact per i j) (Dper i j)
  exact
    { coupon := rfl
      wide := two_le_tExp hL
      leftSize := ⟨L₁.rowSize, L₁.rowSize_pos, fun i => by
        show Fintype.card {x // D.leftClass x = i} = _
        rw [left]; exact L₁.row_card i⟩
      rightSize := ⟨L₁.colSize, L₁.colSize_pos, fun j => by
        show Fintype.card {y // D.rightClass y = j} = _
        rw [right]; exact L₁.col_card j⟩
      periodic := per
      rows := fun i i' => by
        have e : ∀ j, (witIn c hl hr hq D.leftClass D.rightClass lrep rrep row col).core B i j *
            (witIn c hl hr hq D.leftClass D.rightClass lrep rrep row col).core B i' j ^ (Spec.tExp c - 1) =
              D.core i j * D.core i' j ^ (h - 1) := fun j => by rw [core_eq, core_eq, pred]
        exact (Finset.sum_congr rfl fun j _ => e j).trans (Drows i i')
      columns := fun j j' => by
        have e : ∀ i, (witIn c hl hr hq D.leftClass D.rightClass lrep rrep row col).core B i j *
            (witIn c hl hr hq D.leftClass D.rightClass lrep rrep row col).core B i j' ^ (Spec.tExp c - 1) =
              D.core i j * D.core i j' ^ (h - 1) := fun i => by rw [core_eq, core_eq, pred]
        exact (Finset.sum_congr rfl fun i _ => e i).trans (Dcols j j') }

/-- `2 ^ ν₂(N)` divides the period `N = Spec.tExp c`. -/
theorem two_pow_nuN_dvd (c : SheetCode) : 2 ^ nuN c ∣ Spec.tExp c :=
  Dvd.intro _ (two_pow_mul_oddN c)

/-- **The index `ν₂(N)` is positive**: at a code with described variables the period
`N = lcm(1, …, 2D)` has `D = degBound c.vars ≥ 2`, so `2 ∣ N`. -/
theorem one_le_nuN {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ RealTest.Describes c.vars L) :
    1 ≤ nuN c := by
  have h2 : 2 ∣ Spec.tExp c :=
    dvd_torsionExp (D := degBound c.vars) (k := 2) (by norm_num) (by have := degBound_ge_two hL; omega)
  exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (tExp_pos c).ne' h2

/-- **The dyadic test at the certificate of the choices**: its index `ν₂(N)` is positive and
`2 ^ ν₂(N)` divides its coupon exponent and its period, both `N`. -/
theorem primWitT_twoPow {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ RealTest.Describes c.vars L)
    {l r q m n : ℕ} (lcl : Fin l → Fin q) (rcl : Fin r → Fin q) (lrep : Fin q → Fin l)
    (rrep : Fin q → Fin r) (row col : Fin q ≃ Fin m × Fin n) (cx : List (List ℕ))
    (mo : List (List (Option (List (Option ℕ))))) (bl : List (List (Option ℕ))) :
    1 ≤ (primWitT c lcl rcl lrep rrep row col cx mo bl).t ∧
      2 ^ (primWitT c lcl rcl lrep rrep row col cx mo bl).t ∣
        (primWitT c lcl rcl lrep rrep row col cx mo bl).couponExponent ∧
      2 ^ (primWitT c lcl rcl lrep rrep row col cx mo bl).t ∣
        (primWitT c lcl rcl lrep rrep row col cx mo bl).period :=
  ⟨one_le_nuN hL, two_pow_nuN_dvd c, two_pow_nuN_dvd c⟩

end SymPlGH.Decision.Branch
