module

public import SymPlGH.Paper.OddMomentCertificateSetting
public import SymPlGH.Paper.PowRowsAt.Lift
public import SymPlGH.Paper.PowRowsAt.Sound

@[expose] public section

attribute [local simp] Function.swap

/-!
# The setting of Section 43.1 at a period `ℓ` of the choice with unit diagonal

The statements of `SymPlGH.Paper.OddMomentCertificateSetting` with the period `ℓ` of the choice with unit
diagonal fixed in Section 43.1 in place of the least period of the code: `ℓ` even, `ℓ ≥ 2`, passing the
test of a period (`periodB`). The synchronised power has `degL ℓ` digits with the exponents `expL ℓ t`, the
moments are taken modulo `ℓ`, and the gadgets have terminals of degrees a multiple of `ℓ`
(`setting_walkL`).
-/

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile.Bal.OrdPal.PowPal
open SymPlGH.Decision.Compile.Bal.OrdPal (nCls hN momN alphaN clsN rep repF Tor filt)
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.Decision.RealTest
open SymPlGH.Decision.Diagram SymPlGH.Decision.Compile
open PlanarHom SymPlGH
open scoped BigOperators

/-- The colours of the synchronised power at the period `ℓ`: tuples of twin classes. -/
abbrev colL (c : SheetCode) (ℓ : ℕ) : Type := Fin (degL ℓ) → Fin (nCls c)

/-- **A period of a choice with unit diagonal** read from the code: even, at least `2`, passing the test
of a period. -/
def PerAt (c : SheetCode) (ℓ : ℕ) : Prop := 1 < ℓ ∧ ℓ % 2 = 0 ∧ SymPlGH.Decision.Compile.Bal.OrdPal.periodB c ℓ = true

section Defs

variable (c : SheetCode) (ℓ : ℕ) (y : ℕ → ℝ)

/-- **The Hadamard factor `pw(H_u)` of the power**: `∏_t H_u(a_t, b_t)^{λ_t}`. -/
def pwHL : Matrix (colL c ℓ) (colL c ℓ) ℂ := Matrix.of fun a b => ∏ t : Fin (degL ℓ), huC c y (a t) (b t) ^ expL ℓ t

/-- **The moment of the power** at the degree `n` and the colour `a`: `∏_t s^{λ_t n} W_{a_t}^{λ_t}(n)`. -/
def pmomL (n : ℕ) (a : colL c ℓ) : ℂ := ∏ t : Fin (degL ℓ), umom c y (expL ℓ t) n (a t)

/-- The norm of the vector of the moments of the power at the degree `n`. -/
def pnormL (n : ℕ) : ℝ := Real.sqrt (∑ a, ‖pmomL c ℓ y n a‖ ^ 2)

/-- **The moments of the power divided by their norms.** -/
def nmomL (n : ℕ) (a : colL c ℓ) : ℂ := pmomL c ℓ y n a / (pnormL c ℓ y n : ℂ)

/-- The square root of the order `m'` of the power. -/
def sqmL : ℂ := (Real.sqrt (Fintype.card (colL c ℓ)) : ℂ)

/-- **The edge** `m'^{-1/2} pw(H_u)`. -/
def edgeTL : Matrix (colL c ℓ) (colL c ℓ) ℂ := (sqmL c ℓ)⁻¹ • pwHL c ℓ y

open Classical in
/-- **The odd degree `r₀`**: the least odd degree below the period at which a moment of the power is
not zero (`1` if there is none). -/
def r0L : ℕ :=
  if h : ∃ r, r < ℓ ∧ r % 2 = 1 ∧ ∃ a, pmomL c ℓ y r a ≠ 0 then Nat.find h else 1

/-- The unit vector `u = pw(H_u) conj μ(r₀) / (√m' ‖μ(r₀)‖)`. -/
def uvecL (b : colL c ℓ) : ℂ :=
  (∑ a, pwHL c ℓ y b a * star (pmomL c ℓ y (r0L c ℓ y) a)) / (sqmL c ℓ * (pnormL c ℓ y (r0L c ℓ y) : ℂ))

/-- **The colour vectors `ψ_a`** of `emb : e_a ↦ e_a ⊗ ψ_a` (Section 17.6), formed for the power from the
moment at the odd degree `r₀`, at the values `y` of the variables of the code:
`ψ_a(a') = conj pw(H_u)(a, a') u(a')`. -/
def psiTL (c : SheetCode) (ℓ : ℕ) [NeZero (nCls c)] (y : ℕ → ℝ) : colL c ℓ → colL c ℓ → ℂ :=
  fun a a' => star (pwHL c ℓ y a a') * uvecL c ℓ y a'

open Classical in
/-- The degrees below the period at which a moment of the power is not zero. -/
def nzDegL : List ℕ := (List.range (ℓ)).filter fun n => decide (∃ a, pmomL c ℓ y n a ≠ 0)

/-- **The given tensors of Section 43.1 in typed form**: the vector `1` (on `[A]`) and the copying
tensor (on `[A, A, A]`) of an even leg, with their adjoints; the equality of an odd, a reversed and an
even leg in each order of its legs; the equality of two reversed legs; the edge `m'^{-1/2} pw(H_u)` on
two odd legs; the nonzero moments of the power, divided by their norms, one for each class of degrees
modulo `ℓ`, on an even leg at an even degree and on an odd leg at an odd one; and the cup of the
colour wire. -/
def givTL (c : SheetCode) (ℓ : ℕ) [NeZero (nCls c)] (y : ℕ → ℝ) : TGiv (colL c ℓ) :=
  [([.A], eqT), ([.A, .A, .A], eqT), ([.A], eqT), ([.A, .A, .A], eqT),
    ([.X, .Y, .A], eqT), ([.X, .A, .Y], eqT), ([.Y, .X, .A], eqT), ([.Y, .A, .X], eqT),
    ([.A, .X, .Y], eqT), ([.A, .Y, .X], eqT),
    ([.Y, .Y], eqT),
    ([.X, .X], pairW (edgeTL c ℓ y)),
    ([.A, .A], eqT)] ++
  (nzDegL c ℓ y).map fun n => ([if n % 2 = 0 then Srt.A else Srt.X], spiderEff (nmomL c ℓ y n))

end Defs

section Facts

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  {ℓ : ℕ} [hP : Fact (PerAt c ℓ)]

theorem pow_mod_ℓ {ℓ : ℕ} {z : ℂ} (hz : z ^ ℓ = 1) (n : ℕ) : z ^ n = z ^ (n % ℓ) := by
  conv_lhs => rw [← Nat.mod_add_div n ℓ, pow_add, pow_mul, hz, one_pow, mul_one]

include Lf hL hr he in
theorem hvC_pow_ℓ (C C' : Fin (nCls c)) : hvC c (envOf L) C C' ^ ℓ = 1 :=
  hN_pow_ℓ Lf.toPeriodicLift hL hr he Lf.class_eq.symm Lf.phase_eq.symm ℓ hP.out.1 hP.out.2.1 hP.out.2.2
    C.isLt C'.isLt

include Lf hL hr he in
theorem sqd_pow_ℓ (C : Fin (nCls c)) : sqd c (envOf L) C ^ ℓ = 1 := by
  rw [ℓ_eq ℓ hP.out.2.1, pow_mul, sqd_sq]
  exact hN_pow_half_ℓ Lf.toPeriodicLift hL hr he Lf.class_eq.symm Lf.phase_eq.symm ℓ hP.out.1 hP.out.2.1 hP.out.2.2
    C.isLt

include Lf hL hr hc he in
theorem alphaL (x : Fin q) : NumC.val (envOf L) (alphaN c x) ^ ℓ = 1 :=
  alpha_pow_ℓ Lf.toPeriodicLift hL hr hc he Lf.class_eq.symm Lf.phase_eq.symm ℓ hP.out.1 hP.out.2.1 hP.out.2.2 x
include Lf hL hr he in
theorem huC_pow_ℓ (C C' : Fin (nCls c)) : huC c (envOf L) C C' ^ ℓ = 1 := by
  unfold huC
  rw [div_pow, mul_pow, sqd_pow_ℓ (ℓ := ℓ) Lf hL hr he, sqd_pow_ℓ (ℓ := ℓ) Lf hL hr he, hvC_pow_ℓ (ℓ := ℓ) Lf hL hr he]
  simp

include Lf hr he in
theorem pwHL_symm : (pwHL c ℓ (envOf L)).transpose = pwHL c ℓ (envOf L) := by
  ext a b
  simp only [Matrix.transpose_apply, pwHL, Matrix.of_apply]
  exact Finset.prod_congr rfl fun t _ => by rw [huC_symm Lf hr he]

/-- The gauge of the power, `∏_t s_{a_t}^{λ_t}`. -/
def gaugePL (c : SheetCode) (ℓ : ℕ) (y : ℕ → ℝ) (a : colL c ℓ) : ℂ := ∏ t : Fin (degL ℓ), sqd c y (a t) ^ expL ℓ t

include Lf hL hr he in
/-- **The Hadamard factor of the power read from the code is `pw(H_u)` in the gauge of the choice with
unit diagonal.** -/
theorem drawnEdgeL_eq :
    (Matrix.of fun a b : colL c ℓ => ∏ t : Fin (degL ℓ), NumC.val (envOf L) (NumC.npow (hN c (a t) (b t)) (expL ℓ t))) =
      Matrix.of fun a b => gaugePL c ℓ (envOf L) a * gaugePL c ℓ (envOf L) b * pwHL c ℓ (envOf L) a b := by
  ext a b
  simp only [Matrix.of_apply, NumC.val_npow, gaugePL, pwHL, ← Finset.prod_mul_distrib, ← mul_pow]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [sqd_mul_huC Lf hL hr he]
  rfl

include Lf hL hr he in
theorem gaugePL_pow {h : ℕ} (hh : h % ℓ = 0) (a : colL c ℓ) : gaugePL c ℓ (envOf L) a ^ h = 1 := by
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hh
  unfold gaugePL
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun t _ => ?_
  rw [hu, ← pow_mul, show expL ℓ ↑t * (ℓ * u) = ℓ * (expL ℓ ↑t * u) by ring, pow_mul,
    sqd_pow_ℓ (ℓ := ℓ) Lf hL hr he, one_pow]

theorem drawnWtL_eq (c : SheetCode) (ℓ : ℕ) (y : ℕ → ℝ) (n : ℕ) (a : colL c ℓ) :
    gaugePL c ℓ y a ^ n * ∏ t : Fin (degL ℓ), NumC.val y (momN c (expL ℓ t) n (a t)) = pmomL c ℓ y n a := by
  unfold gaugePL pmomL umom
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← pow_mul]

include Lf hL hr hc he in
theorem umom_mod_ℓ (a n : ℕ) (C : Fin (nCls c)) :
    umom c (envOf L) a n C = umom c (envOf L) a (n % ℓ) C := by
  have hs := sqd_pow_ℓ (ℓ := ℓ) Lf hL hr he C
  unfold umom
  congr 1
  · rw [pow_mod_ℓ hs (a * n), pow_mod_ℓ hs (a * (n % ℓ)), Nat.mul_mod a (n % ℓ), Nat.mod_mod,
      ← Nat.mul_mod]
  · rw [(SymPlGH.Decision.Compile.Bal.OrdPal.momN_val Lf.toPeriodicLift hL hr hc he a n C).2,
      (SymPlGH.Decision.Compile.Bal.OrdPal.momN_val Lf.toPeriodicLift hL hr hc he a (n % ℓ) C).2]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have hxq : x < q := hr ▸ List.mem_range.mp (List.mem_filter.mp hx).1
    have hα := alphaL (ℓ := ℓ) Lf hL hr hc he ⟨x, hxq⟩
    have hz : (NumC.val (envOf L) (alphaN c x) ^ a) ^ ℓ = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; exact (congrArg (· ^ a) hα).trans (one_pow a)
    exact pow_mod_ℓ hz n

include Lf hL hr hc he in
theorem pmomL_mod (n : ℕ) (a : colL c ℓ) : pmomL c ℓ (envOf L) n a = pmomL c ℓ (envOf L) (n % ℓ) a := by
  unfold pmomL
  exact Finset.prod_congr rfl fun t _ => umom_mod_ℓ Lf hL hr hc he _ _ _

end Facts

/-! ### The list contains what the walk uses -/

theorem givTL_TList (c : SheetCode) (ℓ : ℕ) [NeZero (nCls c)] (y : ℕ → ℝ) : TList (givTL c ℓ y) where
  ones := TSweep.given (by simp [givTL])
  copy := TSweep.given (by simp [givTL])
  cup := TSweep.given (by simp [givTL])
  eqXYA := TSweep.given (by simp [givTL])
  eqYXA := TSweep.given (by simp [givTL])
  eqAYX := TSweep.given (by simp [givTL])
  eqYAX := TSweep.given (by simp [givTL])
  eqYY := TSweep.given (by simp [givTL])

theorem edgeL_mem (c : SheetCode) (ℓ : ℕ) [NeZero (nCls c)] (y : ℕ → ℝ) : TSweep (givTL c ℓ y) [.X, .X] (pairW (edgeTL c ℓ y)) :=
  TSweep.given (by simp [givTL])

theorem sqmL_ne_zero (c : SheetCode) (ℓ : ℕ) [NeZero (nCls c)] : sqmL c ℓ ≠ 0 := by
  unfold sqmL
  rw [Complex.ofReal_ne_zero]
  exact Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 Fintype.card_pos)

theorem pnormL_ne_zero (c : SheetCode) (ℓ : ℕ) (y : ℕ → ℝ) {n : ℕ} (h : ∃ a, pmomL c ℓ y n a ≠ 0) :
    (pnormL c ℓ y n : ℂ) ≠ 0 := by
  obtain ⟨a, ha⟩ := h
  unfold pnormL
  rw [Complex.ofReal_ne_zero]
  refine Real.sqrt_ne_zero'.2 (Finset.sum_pos' (fun _ _ => by positivity) ⟨a, Finset.mem_univ _, ?_⟩)
  exact pow_pos (norm_pos_iff.2 ha) 2

theorem pwHL_eq_smul (c : SheetCode) (ℓ : ℕ) [NeZero (nCls c)] (y : ℕ → ℝ) : pwHL c ℓ y = sqmL c ℓ • edgeTL c ℓ y := by
  rw [edgeTL, smul_smul, mul_inv_cancel₀ (sqmL_ne_zero c ℓ), one_smul]

/-- A drawn table read from a multiple of a two-mark value. -/
theorem drawnTabL_eq_smul (c : SheetCode) (ℓ : ℕ) [NeZero (nCls c)] (y : ℕ → ℝ) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) (K : ℂ) (F : List (colL c ℓ) → ℂ)
    (hK : ∀ a b : colL c ℓ, SymPlGH.Decision.Negative.gval G (Matrix.of fun a b : colL c ℓ =>
        ∏ t : Fin (degL ℓ), NumC.val y (NumC.npow (hN c (a t) (b t)) (expL ℓ t)))
      (fun v col => ∏ t : Fin (degL ℓ), NumC.val y (momN c (expL ℓ t) (G.degree (.inr v)) (col t))) ![a, b] =
        K * F [a, b]) :
    drawnTabL c ℓ y G = star K • flat (C := colL c ℓ) 2 0 fun z _ => star (F z) := by
  funext i j
  simp only [drawnTabL, flat, Pi.smul_apply, smul_eq_mul]
  split_ifs with hij
  · have hl := length_dec (C := colL c ℓ) 2 i
    generalize dec (C := colL c ℓ) 2 i = z at hl ⊢
    match z, hl with
    | [a, b], _ => simp only [twoMarkTab]; rw [hK, star_mul, mul_comm]
  · rw [mul_zero]
/-! ### The first step of Section 43.1 -/

section Walk

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  {ℓ : ℕ} [hP : Fact (PerAt c ℓ)]

include Lf hL hr hc he in
/-- **The first step of Section 43.1** (A1): the drawn table of every gadget with two terminals whose
degrees are a multiple of the period is a multiple, possibly zero, of the value of a typed plane diagram
of the given tensors on two even legs. -/
theorem walk_drawnL [NeZero (nCls c)] {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E)
    {h : ℕ} (hDr : Nonempty (OrderedBoundaryDrawing G)) (hdeg : ∀ i, G.degree (.inl i) = h) (hh : h % ℓ = 0) :
    ∃ (u : List (colL c ℓ) → ℂ) (κ : ℂ), TSweep (givTL c ℓ (envOf L)) [.A, .A] u ∧
      drawnTabL c ℓ (envOf L) G = κ • flat (C := colL c ℓ) 2 0 fun z _ => star (u z) := by
  classical
  set y := envOf L
  have h2 : 2 ∣ ℓ := Nat.dvd_of_mod_eq_zero (Fact.out : PerAt c ℓ).2.1
  have key : ∀ x : Fin 2 → colL c ℓ, SymPlGH.Decision.Negative.gval G (Matrix.of fun a b : colL c ℓ =>
        ∏ t : Fin (degL ℓ), NumC.val y (NumC.npow (hN c (a t) (b t)) (expL ℓ t)))
      (fun v col => ∏ t : Fin (degL ℓ), NumC.val y (momN c (expL ℓ t) (G.degree (.inr v)) (col t))) x =
      SymPlGH.Decision.Negative.gval G (pwHL c ℓ y) (fun v col => pmomL c ℓ y (G.degree (.inr v)) col) x := by
    intro x
    rw [drawnEdgeL_eq Lf hL hr he, SymPlGH.Paper.OddMomentCode.gval_gauge G (gaugePL c ℓ y) (fun a b => pwHL c ℓ y a b)]
    rw [Finset.prod_eq_one fun i _ => by rw [hdeg i]; exact gaugePL_pow Lf hL hr he hh _, one_mul]
    simp only [drawnWtL_eq]
    rfl
  by_cases hz : ∃ v, ∀ col, pmomL c ℓ y (G.degree (.inr v)) col = 0
  · obtain ⟨v, hv⟩ := hz
    refine ⟨fun _ => 0, 0, TSweep.zero _, ?_⟩
    rw [drawnTabL_eq_smul c ℓ y G 0 (fun _ => 0) fun a b => ?_]
    · simp
    · rw [key, zero_mul]
      exact SymPlGH.Paper.OddMomentCode.gval_eq_zero_of_wt G _ _ v hv _
  · push Not at hz
    set wt : V → colL c ℓ → ℂ := fun v => nmomL c ℓ y (G.degree (.inr v) % ℓ)
    have hnz : ∀ v, ∃ a, pmomL c ℓ y (G.degree (.inr v) % ℓ) a ≠ 0 := fun v => by
      obtain ⟨a, ha⟩ := hz v
      exact ⟨a, by rw [← pmomL_mod Lf hL hr hc he]; exact ha⟩
    have hsplit : ∀ v col, pmomL c ℓ y (G.degree (.inr v)) col =
        (pnormL c ℓ y (G.degree (.inr v) % ℓ) : ℂ) * wt v col := fun v col => by
      simp only [wt, nmomL]
      rw [mul_div_cancel₀ _ (pnormL_ne_zero c ℓ y (hnz v)), pmomL_mod Lf hL hr hc he]
    have hwt : ∀ v, TSweep (givTL c ℓ y) [if portDeg G (.inr v) % 2 = 0 then .A else .X] (spiderEff (wt v)) := by
      intro v
      have hp : portDeg G (.inr v) % 2 = G.degree (.inr v) % ℓ % 2 := by
        rw [SymPlGH.Decision.Compile.Bal.OrdPal.portDeg_eq_degree, Nat.mod_mod_of_dvd _ h2]
      rw [hp]
      refine TSweep.given (List.mem_append_right _ (List.mem_map.2 ⟨_, ?_, rfl⟩))
      simp only [nzDegL, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨Nat.mod_lt _ (by have := (Fact.out : PerAt c ℓ).1; omega), hnz v⟩
    have hmark : ∀ i, portDeg G (.inl i) % 2 = 0 := fun i => by
      rw [SymPlGH.Decision.Compile.Bal.OrdPal.portDeg_eq_degree, hdeg i]
      exact Nat.mod_eq_zero_of_dvd (dvd_trans h2 (Nat.dvd_of_mod_eq_zero hh))
    have hWs : (edgeTL c ℓ y).transpose = edgeTL c ℓ y := by
      rw [edgeTL, Matrix.transpose_smul, pwHL_symm Lf hr he]
    obtain ⟨t, ht, htv⟩ := twoMark_mem_tsweep (givTL_TList c ℓ y) (edgeTL c ℓ y) hWs (edgeL_mem c ℓ y) G hDr.some wt hwt hmark
    refine ⟨t, _, ht, drawnTabL_eq_smul c ℓ y G
      ((∏ v, (pnormL c ℓ y (G.degree (.inr v) % ℓ) : ℂ)) * sqmL c ℓ ^ Fintype.card E) t fun a b => ?_⟩
    rw [key, htv]
    simp only [hsplit]
    rw [SymPlGH.Paper.OddMomentCode.gval_smul_wt, pwHL_eq_smul, SymPlGH.Paper.OddMomentCode.gval_smul_edge]
    ring

end Walk
section Psi

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lu : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  (hdiag : ∀ a, Lu.core a a = 1) {ℓ : ℕ} [hP : Fact (PerAt c ℓ)]

include Lu hL hr hc he hdiag in
/-- **The columns of `pw(H_u)` are orthogonal** (the power is a Hadamard matrix of order `m'`): each digit
`H_u^{∘λ_t}` is Hadamard by Galois conjugation, `λ_t` being prime to the period. -/
theorem pwHL_cols (a a' : colL c ℓ) :
    ∑ b, star (pwHL c ℓ (envOf L) b a) * pwHL c ℓ (envOf L) b a' =
      if a = a' then (Fintype.card (colL c ℓ) : ℂ) else 0 := by
  have hl : 0 < ℓ := by have := (Fact.out : PerAt c ℓ).1; omega
  have hl1 : 1 < ℓ := (Fact.out : PerAt c ℓ).1
  have hdig : ∀ (t : Fin (degL ℓ)) (C C' : Fin (nCls c)),
      ∑ β, (star (huC c (envOf L) β C) * huC c (envOf L) β C') ^ expL ℓ t =
        if C = C' then (nCls c : ℂ) else 0 := by
    intro t C C'
    have hsum : ∑ β, star (huC c (envOf L) β C) * huC c (envOf L) β C' =
        (((if C' = C then (nCls c : ℚ) else 0 : ℚ)) : ℂ) := by
      have h := huC_rows Lu hL hr hc he hdiag C' C
      rw [show ∑ β, star (huC c (envOf L) β C) * huC c (envOf L) β C' =
          ∑ β, huC c (envOf L) C' β * star (huC c (envOf L) C β) from
        Finset.sum_congr rfl fun β _ => by rw [huC_symm Lu hr he β C, huC_symm Lu hr he β C', mul_comm], h]
      split_ifs <;> simp
    have h := SymPlGH.Evaluation.Odd.Structure.sum_pow_coprime_eq (ℓ) hl
      (fun β => star (huC c (envOf L) β C) * huC c (envOf L) β C')
      (fun β => by rw [mul_pow, ← star_pow, huC_pow_ℓ (ℓ := ℓ) Lu hL hr he, huC_pow_ℓ (ℓ := ℓ) Lu hL hr he]; simp) _ hsum
      (expL ℓ t) (SymPlGH.Decision.Arithmetic.mixedExp_coprime hl1 t)
    rw [h]
    by_cases hC : C = C'
    · subst hC; simp
    · simp [hC, Ne.symm hC]
  have hprod : ∀ b : colL c ℓ, star (pwHL c ℓ (envOf L) b a) * pwHL c ℓ (envOf L) b a' =
      ∏ t, (star (huC c (envOf L) (b t) (a t)) * huC c (envOf L) (b t) (a' t)) ^ expL ℓ t := by
    intro b
    simp only [pwHL, Matrix.of_apply]
    rw [show star (∏ t : Fin (degL ℓ), huC c (envOf L) (b t) (a t) ^ expL ℓ t) =
        ∏ t : Fin (degL ℓ), star (huC c (envOf L) (b t) (a t) ^ expL ℓ t) from map_prod (starRingEnd ℂ) _ _,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ => by rw [star_pow, mul_pow]
  simp only [hprod]
  have hsw := Finset.prod_univ_sum (fun _ : Fin (degL ℓ) => (Finset.univ : Finset (Fin (nCls c))))
    (fun t β => (star (huC c (envOf L) β (a t)) * huC c (envOf L) β (a' t)) ^ expL ℓ t)
  rw [Fintype.piFinset_univ] at hsw
  rw [← hsw]
  simp only [hdig]
  by_cases h : a = a'
  · subst h
    simp [Finset.prod_const, Fintype.card_fin]
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

include Lu hL hr he in
theorem pwHL_unit (a b : colL c ℓ) : pwHL c ℓ (envOf L) a b * star (pwHL c ℓ (envOf L) a b) = 1 := by
  simp only [pwHL, Matrix.of_apply]
  rw [show star (∏ t : Fin (degL ℓ), huC c (envOf L) (a t) (b t) ^ expL ℓ t) =
      ∏ t : Fin (degL ℓ), star (huC c (envOf L) (a t) (b t) ^ expL ℓ t) from map_prod (starRingEnd ℂ) _ _,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun t _ => by rw [star_pow, ← mul_pow, huC_unit Lu hL hr he, one_pow]

include Lu hL hr hc he hdiag in
/-- **The vectors `ψ_a` are unit vectors** when the moment at `r₀` is not zero. -/
theorem psiTL_norm [NeZero (nCls c)] (h0 : ∃ a, pmomL c ℓ (envOf L) (r0L c ℓ (envOf L)) a ≠ 0) (a : colL c ℓ) :
    ∑ x, psiTL c ℓ (envOf L) a x * star (psiTL c ℓ (envOf L) a x) = 1 := by
  set y := envOf L
  set μ := pmomL c ℓ y (r0L c ℓ y)
  have hZ := pnormL_ne_zero c ℓ y h0
  have hm := sqmL_ne_zero c ℓ
  have e1 : ∀ x, psiTL c ℓ y a x * star (psiTL c ℓ y a x) = uvecL c ℓ y x * star (uvecL c ℓ y x) := fun x => by
    have hu := pwHL_unit Lu hL hr he a x
    simp only [psiTL, star_mul, star_star]
    linear_combination (uvecL c ℓ y x * star (uvecL c ℓ y x)) * hu
  simp only [e1]
  set S : colL c ℓ → ℂ := fun x => ∑ b, pwHL c ℓ y x b * star (μ b)
  have hS : ∑ x, S x * star (S x) = (Fintype.card (colL c ℓ) : ℂ) * ∑ b, μ b * star (μ b) := by
    simp only [S, star_sum, star_mul, star_star, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
    have e2 : ∀ b b', ∑ x, pwHL c ℓ y x b * star (μ b) * (μ b' * star (pwHL c ℓ y x b')) =
        star (μ b) * μ b' * star (∑ x, star (pwHL c ℓ y x b) * pwHL c ℓ y x b') := fun b b' => by
      rw [star_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp only [star_mul, star_star]; ring
    have hc' : ∀ b b' : colL c ℓ, star (∑ x, star (pwHL c ℓ y x b) * pwHL c ℓ y x b') =
        if b = b' then (Fintype.card (colL c ℓ) : ℂ) else 0 := fun b b' => by
      rw [pwHL_cols Lu hL hr hc he hdiag]; split_ifs <;> simp
    simp only [e2, hc', mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hu : ∀ x, uvecL c ℓ y x * star (uvecL c ℓ y x) = S x * star (S x) /
      ((Fintype.card (colL c ℓ) : ℂ) * ∑ b, μ b * star (μ b)) := fun x => by
    have hsq : sqmL c ℓ * star (sqmL c ℓ) = (Fintype.card (colL c ℓ) : ℂ) := by
      rw [mul_star_norm, sqmL, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (Nat.cast_nonneg _)]; simp
    have hn : (pnormL c ℓ y (r0L c ℓ y) : ℂ) * star (pnormL c ℓ y (r0L c ℓ y) : ℂ) = ∑ b, μ b * star (μ b) := by
      rw [mul_star_norm, Complex.norm_real, Real.norm_eq_abs, sq_abs, pnormL,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
      push_cast
      exact Finset.sum_congr rfl fun b _ => by rw [mul_star_norm]; push_cast; rfl
    simp only [uvecL, S, star_div₀, star_mul]
    rw [← hsq, ← hn]
    field_simp
    rfl
  simp only [hu]
  rw [← Finset.sum_div, hS]
  have hX : ∑ b, μ b * star (μ b) ≠ 0 := by
    obtain ⟨b, hb⟩ := h0
    intro hz
    have : ∑ b, ((‖μ b‖ ^ 2 : ℝ) : ℂ) = 0 := by rw [← hz]; simp only [mul_star_norm]
    rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at this
    exact hb (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (this b (Finset.mem_univ _))))
  exact div_self (mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hX)

end Psi

/-! ### The moment at the odd degree `r₀` -/

section Odd

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lu : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  {ℓ : ℕ} [hP : Fact (PerAt c ℓ)]

include Lu hL hr hc he in
/-- **The power has a nonzero moment at an odd degree** below the period, at a tuple of equal indices,
when the lift has one: the moment of the power at the constant tuple is the product of the moments at
the degrees `λ_t r`, each nonzero by Galois conjugation. -/
theorem exists_odd_pmomL (hph : ∀ x, Lu.rowPhase x ^ ℓ = 1)
    (hodd : ∃ a n, Odd n ∧ SymPlGH.Evaluation.Parity.liftMoment Lu a n ≠ 0) :
    ∃ r, r < ℓ ∧ r % 2 = 1 ∧ ∃ a, pmomL c ℓ (envOf L) r a ≠ 0 := by
  obtain ⟨a, n, hn, ha⟩ := hodd
  have hl : 0 < ℓ := by have := (Fact.out : PerAt c ℓ).1; omega
  have hl1 : 1 < ℓ := (Fact.out : PerAt c ℓ).1
  have h2 : 2 ∣ ℓ := Nat.dvd_of_mod_eq_zero (Fact.out : PerAt c ℓ).2.1
  set e := SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv Lu hL hr hc he
  refine ⟨n % ℓ, Nat.mod_lt _ hl, ?_, fun _ => e.symm a, ?_⟩
  · rw [Nat.mod_mod_of_dvd _ h2]; exact Nat.odd_iff.1 hn
  · have ha' : SymPlGH.Evaluation.Parity.liftMoment Lu a (n % ℓ) ≠ 0 := by
      rw [SymPlGH.Evaluation.Parity.liftMoment_mod Lu hph]; exact ha
    unfold pmomL umom
    refine Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero (pow_ne_zero _ (sqd_ne_zero Lu hL hr he _)) ?_
    rw [SymPlGH.Decision.Compile.Bal.OrdPal.val_momN Lu hL hr hc he, Equiv.apply_symm_apply]
    refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero (rowPhase_ne Lu.toPeriodicLift _))) ?_
    exact SymPlGH.Decision.Compile.Bal.OrdPal.liftMoment_mul_ne_zero Lu hl hph
      (SymPlGH.Decision.Arithmetic.mixedExp_coprime hl1 t) ha'

theorem r0L_spec (c : SheetCode) (ℓ : ℕ) (y : ℕ → ℝ) (h : ∃ r, r < ℓ ∧ r % 2 = 1 ∧ ∃ a, pmomL c ℓ y r a ≠ 0) :
    r0L c ℓ y < ℓ ∧ r0L c ℓ y % 2 = 1 ∧ ∃ a, pmomL c ℓ y (r0L c ℓ y) a ≠ 0 := by
  classical
  unfold r0L
  rw [dif_pos h]
  exact Nat.find_spec h

end Odd
/-! ### Section 43.1 -/

/-- **The setting of Section 43.1** at a code of the branch of a nonzero moment at an odd degree: the
vectors `ψ_a` of `emb` are unit vectors; the list of given tensors contains what the walk uses; and for
every gadget with two terminals whose degrees are a multiple `h` of the period `ℓ`, the drawn table (the
conjugate of the value on classes of the power) is a number `κ`, possibly zero, times the conjugate of
the value of a typed plane diagram of the given tensors on two even legs ("zero, or a nonzero number
times the value of a plane diagram of given tensors"). -/
theorem setting_walkL {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (L : List ℝ)
    (hb : SymPlGH.Decision.Branch.branchOf c = .ordinaryOdd) (hd : Denotes c (.ordinary P))
    (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L)
    (ℓ : ℕ) (hℓ1 : 1 < ℓ) (hℓ2 : ℓ % 2 = 0) (hℓB : SymPlGH.Decision.Compile.Bal.OrdPal.periodB c ℓ = true)
    [NeZero (nCls c)] :
    (∀ a, ∑ x, psiTL c ℓ (envOf L) a x * star (psiTL c ℓ (envOf L) a x) = 1) ∧
    TList (givTL c ℓ (envOf L)) ∧
    ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E) (h : ℕ),
      Nonempty (OrderedBoundaryDrawing G) → (∀ i, G.degree (.inl i) = h) → h % ℓ = 0 →
      ∃ (u : List (colL c ℓ) → ℂ) (κ : ℂ), TSweep (givTL c ℓ (envOf L)) [.A, .A] u ∧
        drawnTabL c ℓ (envOf L) G = κ • flat (C := colL c ℓ) 2 0 fun z _ => star (u z) := by
  haveI : Fact (PerAt c ℓ) := ⟨⟨hℓ1, hℓ2, hℓB⟩⟩
  obtain ⟨Lu, hU⟩ := (SymPlGH.Paper.OddMomentSharp.periodB_iff_exists_lift hd hS hℓ1 hℓ2).1 hℓB
  obtain ⟨ho, hr, hc, -⟩ := id hd
  change c.rows = q at hr
  change c.cols = q at hc
  change c.ordinary = true at ho
  have hL := hD.1
  have he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L) (c.entry x y) := fun x y => hD.2 x y
  obtain ⟨-, -, hdiag, hph, -⟩ := hU
  have hoddB : oddB c = true := ((branchOf_of_ordinary ho).2.1 hb).2
  have hodd : ∃ a n, Odd n ∧ SymPlGH.Evaluation.Parity.liftMoment Lu a n ≠ 0 := by
    by_contra hno
    push Not at hno
    have hv : SymPlGH.Evaluation.Parity.OddMomentsVanish Lu := fun a n hn => hno a n hn
    rw [← ordinary_oddB_iff hd Lu] at hv
    rw [hv] at hoddB
    exact Bool.false_ne_true hoddB
  have h0 := (r0L_spec c ℓ (envOf L) (exists_odd_pmomL Lu hL hr hc he hph hodd)).2.2
  exact ⟨psiTL_norm Lu hL hr hc he hdiag h0, givTL_TList c ℓ _, fun V E _ _ G h hDr hdeg hh =>
    walk_drawnL Lu hL hr hc he G hDr hdeg hh⟩

end SymPlGH.Paper.OddMomentCertificate
