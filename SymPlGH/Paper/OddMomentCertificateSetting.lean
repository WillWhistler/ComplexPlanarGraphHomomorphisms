module

public import SymPlGH.Paper.OddMomentCertificatePlane
public import SymPlGH.Paper.OddMomentContainment
public import SymPlGH.Paper.OddMomentCodeScale
public import SymPlGH.Paper.OddMomentSharp.A.PowOrder
public import SymPlGH.Decision.Compile.Bal.OrdPal.LiftClasses
public import SymPlGH.Decision.Compile.Bal.OrdPal.ReplicaNormal
public import SymPlGH.Evaluation.Odd.Structure.GaloisHadamard

@[expose] public section

attribute [local simp] Function.swap

/-!
# The setting of Section 43.1 for the code

At a code `c` of the branch of a nonzero moment at an odd degree, at the values `y` of its variables,
the synchronised power of Section 41.1 colours with the tuples of twin classes (`ordCol c`). The
choice with unit diagonal (Lemma 6.3(i)) divides the phases of a class by a square root `s_C` of the
diagonal entry `H'(C, C)` of the core read from the code (`sqd`), so that its core is
`H_u(C, C') = H'(C, C') / (s_C s_C')` (`huC`) and its moments are `s_C^n W_C(n)` (`umom`). The power
has the Hadamard factor `pw(H_u)` (`pwH`), of order `m'`, and the moments `pmom n`, the products of the
moments at the degrees `λ_t n`.

* `psiT`: the unit vectors `ψ_a` of `emb : e_a ↦ e_a ⊗ ψ_a` (Section 17.6), formed from the moment of the
  power at an odd degree `r₀` (`r0`) at which it is not zero.
* `givT`: the given tensors of Section 43.1 in typed form.
* `setting_walk`: the vectors `ψ_a` have norm one; the list contains what the walk uses; and the drawn
  table of every gadget with two terminals whose degrees are multiples of the period is a multiple of
  the value of a typed plane diagram of the list on two even legs (Section 43.1, "zero, or a nonzero
  number times").
* `givT_typed`: each tensor of the list is, up to a nonzero number, the value on twin classes of a
  gadget of the power whose terminals are typed by its legs.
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

/-! ### The power in the choice with unit diagonal -/

section Defs

variable (c : SheetCode) (y : ℕ → ℝ)

/-- The core `H'(C, C')` read from the code. -/
def hvC (C C' : Fin (nCls c)) : ℂ := NumC.val y (hN c C C')

/-- **A square root of the diagonal entry** `s_C = H'(C, C)^{1/2}` (Lemma 6.3(i)). -/
def sqd (C : Fin (nCls c)) : ℂ := hvC c y C C ^ (((2 : ℕ) : ℂ)⁻¹)

/-- **The core of the choice with unit diagonal**, `H_u(C, C') = H'(C, C') / (s_C s_C')`. -/
def huC (C C' : Fin (nCls c)) : ℂ := hvC c y C C' / (sqd c y C * sqd c y C')

/-- **The moments of the choice with unit diagonal** at the exponent `a`: `s_C^{a n} W_C(n)`, the
moments `W_C(n)` of the phases `α_x^a` read from the code. -/
def umom (a n : ℕ) (C : Fin (nCls c)) : ℂ := sqd c y C ^ (a * n) * NumC.val y (momN c a n C)

/-- **The Hadamard factor `pw(H_u)` of the power**: `∏_t H_u(a_t, b_t)^{λ_t}`. -/
def pwH : Matrix (OrdPal.ordColAt OrdPal.PeriodFn.least c) (OrdPal.ordColAt OrdPal.PeriodFn.least c) ℂ := Matrix.of fun a b => ∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), huC c y (a t) (b t) ^ OrdPal.ordExpAt OrdPal.PeriodFn.least c t

/-- **The moment of the power** at the degree `n` and the colour `a`: `∏_t s^{λ_t n} W_{a_t}^{λ_t}(n)`. -/
def pmom (n : ℕ) (a : OrdPal.ordColAt OrdPal.PeriodFn.least c) : ℂ := ∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), umom c y (OrdPal.ordExpAt OrdPal.PeriodFn.least c t) n (a t)

/-- The norm of the vector of the moments of the power at the degree `n`. -/
def pnorm (n : ℕ) : ℝ := Real.sqrt (∑ a, ‖pmom c y n a‖ ^ 2)

/-- **The moments of the power divided by their norms.** -/
def nmom (n : ℕ) (a : OrdPal.ordColAt OrdPal.PeriodFn.least c) : ℂ := pmom c y n a / (pnorm c y n : ℂ)

/-- The square root of the order `m'` of the power. -/
def sqm : ℂ := (Real.sqrt (Fintype.card (OrdPal.ordColAt OrdPal.PeriodFn.least c)) : ℂ)

/-- **The edge** `m'^{-1/2} pw(H_u)`. -/
def edgeT : Matrix (OrdPal.ordColAt OrdPal.PeriodFn.least c) (OrdPal.ordColAt OrdPal.PeriodFn.least c) ℂ := (sqm c)⁻¹ • pwH c y

open Classical in
/-- **The odd degree `r₀`**: the least odd degree below the period at which a moment of the power is
not zero (`1` if there is none). -/
def r0 : ℕ :=
  if h : ∃ r, r < OrdPal.ordLAt OrdPal.PeriodFn.least c ∧ r % 2 = 1 ∧ ∃ a, pmom c y r a ≠ 0 then Nat.find h else 1

/-- The unit vector `u = pw(H_u) conj μ(r₀) / (√m' ‖μ(r₀)‖)`. -/
def uvec (b : OrdPal.ordColAt OrdPal.PeriodFn.least c) : ℂ :=
  (∑ a, pwH c y b a * star (pmom c y (r0 c y) a)) / (sqm c * (pnorm c y (r0 c y) : ℂ))

/-- **The colour vectors `ψ_a`** of `emb : e_a ↦ e_a ⊗ ψ_a` (Section 17.6), formed for the power from the
moment at the odd degree `r₀`, at the values `y` of the variables of the code:
`ψ_a(a') = conj pw(H_u)(a, a') u(a')`. -/
def psiT (c : SheetCode) [NeZero (nCls c)] (y : ℕ → ℝ) : OrdPal.ordColAt OrdPal.PeriodFn.least c → OrdPal.ordColAt OrdPal.PeriodFn.least c → ℂ :=
  fun a a' => star (pwH c y a a') * uvec c y a'

open Classical in
/-- The degrees below the period at which a moment of the power is not zero. -/
def nzDeg : List ℕ := (List.range (OrdPal.ordLAt OrdPal.PeriodFn.least c)).filter fun n => decide (∃ a, pmom c y n a ≠ 0)

/-- **The given tensors of Section 43.1 in typed form**: the vector `1` (on `[A]`) and the copying
tensor (on `[A, A, A]`) of an even leg, with their adjoints; the equality of an odd, a reversed and an
even leg in each order of its legs; the equality of two reversed legs; the edge `m'^{-1/2} pw(H_u)` on
two odd legs; the nonzero moments of the power, divided by their norms, one for each class of degrees
modulo `ℓ`, on an even leg at an even degree and on an odd leg at an odd one; and the cup of the
colour wire. -/
def givT (c : SheetCode) [NeZero (nCls c)] (y : ℕ → ℝ) : TGiv (OrdPal.ordColAt OrdPal.PeriodFn.least c) :=
  [([.A], eqT), ([.A, .A, .A], eqT), ([.A], eqT), ([.A, .A, .A], eqT),
    ([.X, .Y, .A], eqT), ([.X, .A, .Y], eqT), ([.Y, .X, .A], eqT), ([.Y, .A, .X], eqT),
    ([.A, .X, .Y], eqT), ([.A, .Y, .X], eqT),
    ([.Y, .Y], eqT),
    ([.X, .X], pairW (edgeT c y)),
    ([.A, .A], eqT)] ++
  (nzDeg c y).map fun n => ([if n % 2 = 0 then Srt.A else Srt.X], spiderEff (nmom c y n))

end Defs


/-! ### Facts on the power at a lift of the sheet -/

section Facts

theorem sqd_sq (c : SheetCode) (y : ℕ → ℝ) (C : Fin (nCls c)) : sqd c y C ^ 2 = hvC c y C C := by
  unfold sqd
  exact Complex.cpow_nat_inv_pow _ two_ne_zero

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))

include Lf hr he in
theorem hvC_tor (C C' : Fin (nCls c)) : Tor (hvC c (envOf L) C C') :=
  SymPlGH.Decision.Compile.Bal.OrdPal.hN_tor Lf.toPeriodicLift hr he Lf.class_eq.symm Lf.phase_eq.symm
    C.isLt C'.isLt

include Lf hL hr he in
theorem hvC_pow_ordL (C C' : Fin (nCls c)) : hvC c (envOf L) C C' ^ OrdPal.ordLAt OrdPal.PeriodFn.least c = 1 :=
  OrdPal.hN_pow_ordLAt OrdPal.PeriodFn.least Lf.toPeriodicLift hL hr he Lf.class_eq.symm Lf.phase_eq.symm C.isLt C'.isLt

include Lf hL hr he in
theorem sqd_pow_ordL (C : Fin (nCls c)) : sqd c (envOf L) C ^ OrdPal.ordLAt OrdPal.PeriodFn.least c = 1 := by
  rw [OrdPal.ordL_eqAt OrdPal.PeriodFn.least c, pow_mul, sqd_sq]
  exact OrdPal.hN_pow_halfAt OrdPal.PeriodFn.least Lf.toPeriodicLift hL hr he Lf.class_eq.symm Lf.phase_eq.symm C.isLt

include Lf hL hr he in
theorem sqd_ne_zero (C : Fin (nCls c)) : sqd c (envOf L) C ≠ 0 := by
  intro h
  have h1 := sqd_pow_ordL Lf hL hr he C
  rw [h, zero_pow (by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega)] at h1
  exact zero_ne_one h1

include Lf in
theorem D_symm (x y : Fin q) : D x y = D y x := by
  rw [SymPlGH.Paper.OddMomentSharp.entry_rows Lf, SymPlGH.Paper.OddMomentSharp.entry_rows Lf]
  have h := congrFun (congrFun Lf.core_symmetric (Lf.rowClass y)) (Lf.rowClass x)
  rw [Matrix.transpose_apply] at h
  rw [h]; ring

include Lf hr he in
theorem hvC_symm (C C' : Fin (nCls c)) : hvC c (envOf L) C C' = hvC c (envOf L) C' C := by
  have h0 : 0 < nCls c := Nat.zero_lt_of_lt C.isLt
  unfold hvC
  rw [OrdPal.val_hN_eq hr he h0 C.isLt C'.isLt, OrdPal.val_hN_eq hr he h0 C'.isLt C.isLt, D_symm Lf]

include Lf hL hr he in
theorem sqd_mul_huC (C C' : Fin (nCls c)) :
    sqd c (envOf L) C * sqd c (envOf L) C' * huC c (envOf L) C C' = hvC c (envOf L) C C' := by
  have h1 := sqd_ne_zero Lf hL hr he C
  have h2 := sqd_ne_zero Lf hL hr he C'
  unfold huC
  field_simp

include Lf hr he in
theorem huC_symm (C C' : Fin (nCls c)) : huC c (envOf L) C C' = huC c (envOf L) C' C := by
  unfold huC
  rw [hvC_symm Lf hr he, mul_comm (sqd c (envOf L) C)]

include Lf hL hr he in
theorem huC_pow_ordL (C C' : Fin (nCls c)) : huC c (envOf L) C C' ^ OrdPal.ordLAt OrdPal.PeriodFn.least c = 1 := by
  unfold huC
  rw [div_pow, mul_pow, sqd_pow_ordL Lf hL hr he, sqd_pow_ordL Lf hL hr he, hvC_pow_ordL Lf hL hr he]
  simp

include Lf hr he in
theorem pwH_symm : (pwH c (envOf L)).transpose = pwH c (envOf L) := by
  ext a b
  simp only [Matrix.transpose_apply, pwH, Matrix.of_apply]
  exact Finset.prod_congr rfl fun t _ => by rw [huC_symm Lf hr he]

/-- The gauge of the power, `∏_t s_{a_t}^{λ_t}`. -/
def gaugeP (c : SheetCode) (y : ℕ → ℝ) (a : OrdPal.ordColAt OrdPal.PeriodFn.least c) : ℂ := ∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), sqd c y (a t) ^ OrdPal.ordExpAt OrdPal.PeriodFn.least c t

include Lf hL hr he in
/-- **The Hadamard factor of the power read from the code is `pw(H_u)` in the gauge of the choice with
unit diagonal.** -/
theorem drawnEdge_eq :
    (Matrix.of fun a b : OrdPal.ordColAt OrdPal.PeriodFn.least c => ∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), NumC.val (envOf L) (NumC.npow (hN c (a t) (b t)) (OrdPal.ordExpAt OrdPal.PeriodFn.least c t))) =
      Matrix.of fun a b => gaugeP c (envOf L) a * gaugeP c (envOf L) b * pwH c (envOf L) a b := by
  ext a b
  simp only [Matrix.of_apply, NumC.val_npow, gaugeP, pwH, ← Finset.prod_mul_distrib, ← mul_pow]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [sqd_mul_huC Lf hL hr he]
  rfl

include Lf hL hr he in
theorem gaugeP_pow {h : ℕ} (hh : h % OrdPal.ordLAt OrdPal.PeriodFn.least c = 0) (a : OrdPal.ordColAt OrdPal.PeriodFn.least c) : gaugeP c (envOf L) a ^ h = 1 := by
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hh
  unfold gaugeP
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun t _ => ?_
  rw [hu, ← pow_mul, show OrdPal.ordExpAt OrdPal.PeriodFn.least c ↑t * (OrdPal.ordLAt OrdPal.PeriodFn.least c * u) = OrdPal.ordLAt OrdPal.PeriodFn.least c * (OrdPal.ordExpAt OrdPal.PeriodFn.least c ↑t * u) by ring, pow_mul,
    sqd_pow_ordL Lf hL hr he, one_pow]

theorem drawnWt_eq (c : SheetCode) (y : ℕ → ℝ) (n : ℕ) (a : OrdPal.ordColAt OrdPal.PeriodFn.least c) :
    gaugeP c y a ^ n * ∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), NumC.val y (momN c (OrdPal.ordExpAt OrdPal.PeriodFn.least c t) n (a t)) = pmom c y n a := by
  unfold gaugeP pmom umom
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← pow_mul]

include Lf hL hr hc he in
theorem umom_mod (a n : ℕ) (C : Fin (nCls c)) :
    umom c (envOf L) a n C = umom c (envOf L) a (n % OrdPal.ordLAt OrdPal.PeriodFn.least c) C := by
  have hs := sqd_pow_ordL Lf hL hr he C
  unfold umom
  congr 1
  · rw [OrdPal.pow_mod_ordLAt OrdPal.PeriodFn.least hs (a * n), OrdPal.pow_mod_ordLAt OrdPal.PeriodFn.least hs (a * (n % OrdPal.ordLAt OrdPal.PeriodFn.least c)), Nat.mul_mod a (n % OrdPal.ordLAt OrdPal.PeriodFn.least c), Nat.mod_mod,
      ← Nat.mul_mod]
  · rw [(SymPlGH.Decision.Compile.Bal.OrdPal.momN_val Lf.toPeriodicLift hL hr hc he a n C).2,
      (SymPlGH.Decision.Compile.Bal.OrdPal.momN_val Lf.toPeriodicLift hL hr hc he a (n % OrdPal.ordLAt OrdPal.PeriodFn.least c) C).2]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have hxq : x < q := hr ▸ List.mem_range.mp (List.mem_filter.mp hx).1
    have hα := OrdPal.alpha_pow_ordLAt OrdPal.PeriodFn.least Lf.toPeriodicLift hL hr hc he Lf.class_eq.symm Lf.phase_eq.symm ⟨x, hxq⟩
    have hz : (NumC.val (envOf L) (alphaN c x) ^ a) ^ OrdPal.ordLAt OrdPal.PeriodFn.least c = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; exact (congrArg (· ^ a) hα).trans (one_pow a)
    exact OrdPal.pow_mod_ordLAt OrdPal.PeriodFn.least hz n

include Lf hL hr hc he in
theorem pmom_mod (n : ℕ) (a : OrdPal.ordColAt OrdPal.PeriodFn.least c) : pmom c (envOf L) n a = pmom c (envOf L) (n % OrdPal.ordLAt OrdPal.PeriodFn.least c) a := by
  unfold pmom
  exact Finset.prod_congr rfl fun t _ => umom_mod Lf hL hr hc he _ _ _

end Facts

/-! ### The list contains what the walk uses -/

theorem givT_TList (c : SheetCode) [NeZero (nCls c)] (y : ℕ → ℝ) : TList (givT c y) where
  ones := TSweep.given (by simp [givT])
  copy := TSweep.given (by simp [givT])
  cup := TSweep.given (by simp [givT])
  eqXYA := TSweep.given (by simp [givT])
  eqYXA := TSweep.given (by simp [givT])
  eqAYX := TSweep.given (by simp [givT])
  eqYAX := TSweep.given (by simp [givT])
  eqYY := TSweep.given (by simp [givT])

theorem edge_mem (c : SheetCode) [NeZero (nCls c)] (y : ℕ → ℝ) : TSweep (givT c y) [.X, .X] (pairW (edgeT c y)) :=
  TSweep.given (by simp [givT])

theorem sqm_ne_zero (c : SheetCode) [NeZero (nCls c)] : sqm c ≠ 0 := by
  unfold sqm
  rw [Complex.ofReal_ne_zero]
  exact Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 Fintype.card_pos)

theorem pnorm_ne_zero (c : SheetCode) (y : ℕ → ℝ) {n : ℕ} (h : ∃ a, pmom c y n a ≠ 0) :
    (pnorm c y n : ℂ) ≠ 0 := by
  obtain ⟨a, ha⟩ := h
  unfold pnorm
  rw [Complex.ofReal_ne_zero]
  refine Real.sqrt_ne_zero'.2 (Finset.sum_pos' (fun _ _ => by positivity) ⟨a, Finset.mem_univ _, ?_⟩)
  exact pow_pos (norm_pos_iff.2 ha) 2

theorem pwH_eq_smul (c : SheetCode) [NeZero (nCls c)] (y : ℕ → ℝ) : pwH c y = sqm c • edgeT c y := by
  rw [edgeT, smul_smul, mul_inv_cancel₀ (sqm_ne_zero c), one_smul]

/-- A drawn table read from a multiple of a two-mark value. -/
theorem drawnTab_eq_smul (c : SheetCode) [NeZero (nCls c)] (y : ℕ → ℝ) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) (K : ℂ) (F : List (OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ)
    (hK : ∀ a b : OrdPal.ordColAt OrdPal.PeriodFn.least c, SymPlGH.Decision.Negative.gval G (Matrix.of fun a b : OrdPal.ordColAt OrdPal.PeriodFn.least c =>
        ∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), NumC.val y (NumC.npow (hN c (a t) (b t)) (OrdPal.ordExpAt OrdPal.PeriodFn.least c t)))
      (fun v col => ∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), NumC.val y (momN c (OrdPal.ordExpAt OrdPal.PeriodFn.least c t) (G.degree (.inr v)) (col t))) ![a, b] =
        K * F [a, b]) :
    OrdPal.drawnTabAt OrdPal.PeriodFn.least c y G = star K • flat (C := OrdPal.ordColAt OrdPal.PeriodFn.least c) 2 0 fun z _ => star (F z) := by
  funext i j
  simp only [OrdPal.drawnTabAt, flat, Pi.smul_apply, smul_eq_mul]
  split_ifs with hij
  · have hl := length_dec (C := OrdPal.ordColAt OrdPal.PeriodFn.least c) 2 i
    generalize dec (C := OrdPal.ordColAt OrdPal.PeriodFn.least c) 2 i = z at hl ⊢
    match z, hl with
    | [a, b], _ => simp only [twoMarkTab]; rw [hK, star_mul, mul_comm]
  · rw [mul_zero]

/-! ### The first step of Section 43.1 -/

section Walk

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))

include Lf hL hr hc he in
/-- **The first step of Section 43.1** (A1): the drawn table of every gadget with two terminals whose
degrees are a multiple of the period is a multiple, possibly zero, of the value of a typed plane diagram
of the given tensors on two even legs. -/
theorem walk_drawn [NeZero (nCls c)] {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E)
    {h : ℕ} (hDr : Nonempty (OrderedBoundaryDrawing G)) (hdeg : ∀ i, G.degree (.inl i) = h) (hh : h % OrdPal.ordLAt OrdPal.PeriodFn.least c = 0) :
    ∃ (u : List (OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ) (κ : ℂ), TSweep (givT c (envOf L)) [.A, .A] u ∧
      OrdPal.drawnTabAt OrdPal.PeriodFn.least c (envOf L) G = κ • flat (C := OrdPal.ordColAt OrdPal.PeriodFn.least c) 2 0 fun z _ => star (u z) := by
  classical
  set y := envOf L
  have h2 : 2 ∣ OrdPal.ordLAt OrdPal.PeriodFn.least c := Nat.dvd_of_mod_eq_zero (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).1
  have key : ∀ x : Fin 2 → OrdPal.ordColAt OrdPal.PeriodFn.least c, SymPlGH.Decision.Negative.gval G (Matrix.of fun a b : OrdPal.ordColAt OrdPal.PeriodFn.least c =>
        ∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), NumC.val y (NumC.npow (hN c (a t) (b t)) (OrdPal.ordExpAt OrdPal.PeriodFn.least c t)))
      (fun v col => ∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), NumC.val y (momN c (OrdPal.ordExpAt OrdPal.PeriodFn.least c t) (G.degree (.inr v)) (col t))) x =
      SymPlGH.Decision.Negative.gval G (pwH c y) (fun v col => pmom c y (G.degree (.inr v)) col) x := by
    intro x
    rw [drawnEdge_eq Lf hL hr he, SymPlGH.Paper.OddMomentCode.gval_gauge G (gaugeP c y) (fun a b => pwH c y a b)]
    rw [Finset.prod_eq_one fun i _ => by rw [hdeg i]; exact gaugeP_pow Lf hL hr he hh _, one_mul]
    simp only [drawnWt_eq]
    rfl
  by_cases hz : ∃ v, ∀ col, pmom c y (G.degree (.inr v)) col = 0
  · obtain ⟨v, hv⟩ := hz
    refine ⟨fun _ => 0, 0, TSweep.zero _, ?_⟩
    rw [drawnTab_eq_smul c y G 0 (fun _ => 0) fun a b => ?_]
    · simp
    · rw [key, zero_mul]
      exact SymPlGH.Paper.OddMomentCode.gval_eq_zero_of_wt G _ _ v hv _
  · push Not at hz
    set wt : V → OrdPal.ordColAt OrdPal.PeriodFn.least c → ℂ := fun v => nmom c y (G.degree (.inr v) % OrdPal.ordLAt OrdPal.PeriodFn.least c)
    have hnz : ∀ v, ∃ a, pmom c y (G.degree (.inr v) % OrdPal.ordLAt OrdPal.PeriodFn.least c) a ≠ 0 := fun v => by
      obtain ⟨a, ha⟩ := hz v
      exact ⟨a, by rw [← pmom_mod Lf hL hr hc he]; exact ha⟩
    have hsplit : ∀ v col, pmom c y (G.degree (.inr v)) col =
        (pnorm c y (G.degree (.inr v) % OrdPal.ordLAt OrdPal.PeriodFn.least c) : ℂ) * wt v col := fun v col => by
      simp only [wt, nmom]
      rw [mul_div_cancel₀ _ (pnorm_ne_zero c y (hnz v)), pmom_mod Lf hL hr hc he]
    have hwt : ∀ v, TSweep (givT c y) [if portDeg G (.inr v) % 2 = 0 then .A else .X] (spiderEff (wt v)) := by
      intro v
      have hp : portDeg G (.inr v) % 2 = G.degree (.inr v) % OrdPal.ordLAt OrdPal.PeriodFn.least c % 2 := by
        rw [SymPlGH.Decision.Compile.Bal.OrdPal.portDeg_eq_degree, Nat.mod_mod_of_dvd _ h2]
      rw [hp]
      refine TSweep.given (List.mem_append_right _ (List.mem_map.2 ⟨_, ?_, rfl⟩))
      simp only [nzDeg, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨Nat.mod_lt _ (by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega), hnz v⟩
    have hmark : ∀ i, portDeg G (.inl i) % 2 = 0 := fun i => by
      rw [SymPlGH.Decision.Compile.Bal.OrdPal.portDeg_eq_degree, hdeg i]
      exact Nat.mod_eq_zero_of_dvd (dvd_trans h2 (Nat.dvd_of_mod_eq_zero hh))
    have hWs : (edgeT c y).transpose = edgeT c y := by
      rw [edgeT, Matrix.transpose_smul, pwH_symm Lf hr he]
    obtain ⟨t, ht, htv⟩ := twoMark_mem_tsweep (givT_TList c y) (edgeT c y) hWs (edge_mem c y) G hDr.some wt hwt hmark
    refine ⟨t, _, ht, drawnTab_eq_smul c y G
      ((∏ v, (pnorm c y (G.degree (.inr v) % OrdPal.ordLAt OrdPal.PeriodFn.least c) : ℂ)) * sqm c ^ Fintype.card E) t fun a b => ?_⟩
    rw [key, htv]
    simp only [hsplit]
    rw [SymPlGH.Paper.OddMomentCode.gval_smul_wt, pwH_eq_smul, SymPlGH.Paper.OddMomentCode.gval_smul_edge]
    ring

end Walk

/-! ### The vectors `ψ_a` have norm one -/

theorem star_eq_of_mul_self {ε : ℂ} (h : ε * ε = 1) : star ε = ε := by
  rcases mul_self_eq_one_iff.1 h with rfl | rfl <;> simp

section Psi

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lu : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  (hdiag : ∀ a, Lu.core a a = 1)

include Lu hL hr he in
theorem huC_unit (C C' : Fin (nCls c)) : huC c (envOf L) C C' * star (huC c (envOf L) C C') = 1 := by
  have ht : Tor (huC c (envOf L) C C') :=
    ⟨OrdPal.ordLAt OrdPal.PeriodFn.least c, by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega, huC_pow_ordL Lu hL hr he C C'⟩
  rw [mul_comm]; exact ht.star_mul_self

include Lu hL hr hc he hdiag in
/-- **The core of the choice with unit diagonal is the core of a lift with unit diagonal up to signs.** -/
theorem huC_lift : ∃ ε : Fin (nCls c) → ℂ, (∀ C, ε C * ε C = 1) ∧ ∀ C C', huC c (envOf L) C C' =
    ε C * ε C' * Lu.core (SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv Lu hL hr hc he C)
      (SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv Lu hL hr hc he C') := by
  refine ⟨fun C => SymPlGH.Decision.Compile.Bal.OrdPal.codeGauge Lu hr C / sqd c (envOf L) C, fun C => ?_,
    fun C C' => ?_⟩
  · have hs := sqd_ne_zero Lu hL hr he C
    have h2 := sqd_sq c (envOf L) C
    rw [hvC, SymPlGH.Decision.Compile.Bal.OrdPal.val_hN Lu hr he hdiag C C, hdiag, mul_one] at h2
    have hb := SymPlGH.Decision.Compile.Bal.OrdPal.codeGauge_ne_zero Lu hr C
    have h3 : sqd c (envOf L) C * sqd c (envOf L) C = SymPlGH.Decision.Compile.Bal.OrdPal.codeGauge Lu hr C *
        SymPlGH.Decision.Compile.Bal.OrdPal.codeGauge Lu hr C := by rw [← sq, h2]
    rw [div_mul_div_comm, h3, div_self (mul_ne_zero hb hb)]
  · have hs := sqd_ne_zero Lu hL hr he C
    have hs' := sqd_ne_zero Lu hL hr he C'
    rw [huC, hvC, SymPlGH.Decision.Compile.Bal.OrdPal.val_hN Lu hr he hdiag C C',
      SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv_apply, SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv_apply]
    field_simp

include Lu hL hr hc he in
theorem core_rows (C C' : Fin (nCls c)) :
    ∑ C'', Lu.core (SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv Lu hL hr hc he C)
        (SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv Lu hL hr hc he C'') *
      star (Lu.core (SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv Lu hL hr hc he C')
        (SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv Lu hL hr hc he C'')) =
      if C = C' then (nCls c : ℂ) else 0 := by
  set e := SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv Lu hL hr hc he
  have h := congrFun (congrFun Lu.hadamard (e C)) (e C')
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
  have hn : (Lu.order : ℂ) = nCls c := by
    exact_mod_cast (SymPlGH.Decision.Compile.Bal.OrdPal.nCls_eq_order Lu hL hr hc he).symm
  rw [Equiv.sum_comp e (fun b => Lu.core (e C) b * star (Lu.core (e C') b)), h, hn]
  by_cases hC : C = C'
  · subst hC; simp
  · simp [hC, e.injective.ne hC]

include Lu hL hr hc he hdiag in
theorem huC_rows (C C' : Fin (nCls c)) :
    ∑ C'', huC c (envOf L) C C'' * star (huC c (envOf L) C' C'') = if C = C' then (nCls c : ℂ) else 0 := by
  obtain ⟨ε, hε, hu⟩ := huC_lift Lu hL hr hc he hdiag
  have hs : ∀ C, star (ε C) = ε C := fun C => star_eq_of_mul_self (hε C)
  have hcr := core_rows Lu hL hr hc he C C'
  set e := SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv Lu hL hr hc he
  simp only [hu, star_mul, hs]
  have e1 : ∀ C'', ε C * ε C'' * Lu.core (e C) (e C'') * (star (Lu.core (e C') (e C'')) * (ε C'' * ε C')) =
      ε C * ε C' * (Lu.core (e C) (e C'') * star (Lu.core (e C') (e C''))) := fun C'' => by
    linear_combination (ε C * ε C' * Lu.core (e C) (e C'') * star (Lu.core (e C') (e C''))) * hε C''
  rw [Finset.sum_congr rfl fun C'' _ => e1 C'', ← Finset.mul_sum, hcr]
  split_ifs with h
  · subst h; rw [hε, one_mul]
  · rw [mul_zero]

include Lu hL hr hc he hdiag in
/-- **The columns of `pw(H_u)` are orthogonal** (the power is a Hadamard matrix of order `m'`): each digit
`H_u^{∘λ_t}` is Hadamard by Galois conjugation, `λ_t` being prime to the period. -/
theorem pwH_cols (a a' : OrdPal.ordColAt OrdPal.PeriodFn.least c) :
    ∑ b, star (pwH c (envOf L) b a) * pwH c (envOf L) b a' =
      if a = a' then (Fintype.card (OrdPal.ordColAt OrdPal.PeriodFn.least c) : ℂ) else 0 := by
  have hl : 0 < OrdPal.ordLAt OrdPal.PeriodFn.least c := by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega
  have hl1 : 1 < OrdPal.ordLAt OrdPal.PeriodFn.least c := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2
  have hdig : ∀ (t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c)) (C C' : Fin (nCls c)),
      ∑ β, (star (huC c (envOf L) β C) * huC c (envOf L) β C') ^ OrdPal.ordExpAt OrdPal.PeriodFn.least c t =
        if C = C' then (nCls c : ℂ) else 0 := by
    intro t C C'
    have hsum : ∑ β, star (huC c (envOf L) β C) * huC c (envOf L) β C' =
        (((if C' = C then (nCls c : ℚ) else 0 : ℚ)) : ℂ) := by
      have h := huC_rows Lu hL hr hc he hdiag C' C
      rw [show ∑ β, star (huC c (envOf L) β C) * huC c (envOf L) β C' =
          ∑ β, huC c (envOf L) C' β * star (huC c (envOf L) C β) from
        Finset.sum_congr rfl fun β _ => by rw [huC_symm Lu hr he β C, huC_symm Lu hr he β C', mul_comm], h]
      split_ifs <;> simp
    have h := SymPlGH.Evaluation.Odd.Structure.sum_pow_coprime_eq (OrdPal.ordLAt OrdPal.PeriodFn.least c) hl
      (fun β => star (huC c (envOf L) β C) * huC c (envOf L) β C')
      (fun β => by rw [mul_pow, ← star_pow, huC_pow_ordL Lu hL hr he, huC_pow_ordL Lu hL hr he]; simp) _ hsum
      (OrdPal.ordExpAt OrdPal.PeriodFn.least c t) (SymPlGH.Decision.Arithmetic.mixedExp_coprime hl1 t)
    rw [h]
    by_cases hC : C = C'
    · subst hC; simp
    · simp [hC, Ne.symm hC]
  have hprod : ∀ b : OrdPal.ordColAt OrdPal.PeriodFn.least c, star (pwH c (envOf L) b a) * pwH c (envOf L) b a' =
      ∏ t, (star (huC c (envOf L) (b t) (a t)) * huC c (envOf L) (b t) (a' t)) ^ OrdPal.ordExpAt OrdPal.PeriodFn.least c t := by
    intro b
    simp only [pwH, Matrix.of_apply]
    rw [show star (∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), huC c (envOf L) (b t) (a t) ^ OrdPal.ordExpAt OrdPal.PeriodFn.least c t) =
        ∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), star (huC c (envOf L) (b t) (a t) ^ OrdPal.ordExpAt OrdPal.PeriodFn.least c t) from map_prod (starRingEnd ℂ) _ _,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ => by rw [star_pow, mul_pow]
  simp only [hprod]
  have hsw := Finset.prod_univ_sum (fun _ : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) => (Finset.univ : Finset (Fin (nCls c))))
    (fun t β => (star (huC c (envOf L) β (a t)) * huC c (envOf L) β (a' t)) ^ OrdPal.ordExpAt OrdPal.PeriodFn.least c t)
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
theorem pwH_unit (a b : OrdPal.ordColAt OrdPal.PeriodFn.least c) : pwH c (envOf L) a b * star (pwH c (envOf L) a b) = 1 := by
  simp only [pwH, Matrix.of_apply]
  rw [show star (∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), huC c (envOf L) (a t) (b t) ^ OrdPal.ordExpAt OrdPal.PeriodFn.least c t) =
      ∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), star (huC c (envOf L) (a t) (b t) ^ OrdPal.ordExpAt OrdPal.PeriodFn.least c t) from map_prod (starRingEnd ℂ) _ _,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun t _ => by rw [star_pow, ← mul_pow, huC_unit Lu hL hr he, one_pow]

theorem mul_star_norm (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]; exact Complex.mul_conj' z

include Lu hL hr hc he hdiag in
/-- **The vectors `ψ_a` are unit vectors** when the moment at `r₀` is not zero. -/
theorem psiT_norm [NeZero (nCls c)] (h0 : ∃ a, pmom c (envOf L) (r0 c (envOf L)) a ≠ 0) (a : OrdPal.ordColAt OrdPal.PeriodFn.least c) :
    ∑ x, psiT c (envOf L) a x * star (psiT c (envOf L) a x) = 1 := by
  set y := envOf L
  set μ := pmom c y (r0 c y)
  have hZ := pnorm_ne_zero c y h0
  have hm := sqm_ne_zero c
  have e1 : ∀ x, psiT c y a x * star (psiT c y a x) = uvec c y x * star (uvec c y x) := fun x => by
    have hu := pwH_unit Lu hL hr he a x
    simp only [psiT, star_mul, star_star]
    linear_combination (uvec c y x * star (uvec c y x)) * hu
  simp only [e1]
  set S : OrdPal.ordColAt OrdPal.PeriodFn.least c → ℂ := fun x => ∑ b, pwH c y x b * star (μ b)
  have hS : ∑ x, S x * star (S x) = (Fintype.card (OrdPal.ordColAt OrdPal.PeriodFn.least c) : ℂ) * ∑ b, μ b * star (μ b) := by
    simp only [S, star_sum, star_mul, star_star, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
    have e2 : ∀ b b', ∑ x, pwH c y x b * star (μ b) * (μ b' * star (pwH c y x b')) =
        star (μ b) * μ b' * star (∑ x, star (pwH c y x b) * pwH c y x b') := fun b b' => by
      rw [star_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp only [star_mul, star_star]; ring
    have hc' : ∀ b b' : OrdPal.ordColAt OrdPal.PeriodFn.least c, star (∑ x, star (pwH c y x b) * pwH c y x b') =
        if b = b' then (Fintype.card (OrdPal.ordColAt OrdPal.PeriodFn.least c) : ℂ) else 0 := fun b b' => by
      rw [pwH_cols Lu hL hr hc he hdiag]; split_ifs <;> simp
    simp only [e2, hc', mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hu : ∀ x, uvec c y x * star (uvec c y x) = S x * star (S x) /
      ((Fintype.card (OrdPal.ordColAt OrdPal.PeriodFn.least c) : ℂ) * ∑ b, μ b * star (μ b)) := fun x => by
    have hsq : sqm c * star (sqm c) = (Fintype.card (OrdPal.ordColAt OrdPal.PeriodFn.least c) : ℂ) := by
      rw [mul_star_norm, sqm, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (Nat.cast_nonneg _)]; simp
    have hn : (pnorm c y (r0 c y) : ℂ) * star (pnorm c y (r0 c y) : ℂ) = ∑ b, μ b * star (μ b) := by
      rw [mul_star_norm, Complex.norm_real, Real.norm_eq_abs, sq_abs, pnorm,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
      push_cast
      exact Finset.sum_congr rfl fun b _ => by rw [mul_star_norm]; push_cast; rfl
    simp only [uvec, S, star_div₀, star_mul]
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

include Lu hL hr hc he in
/-- **The power has a nonzero moment at an odd degree** below the period, at a tuple of equal indices,
when the lift has one: the moment of the power at the constant tuple is the product of the moments at
the degrees `λ_t r`, each nonzero by Galois conjugation. -/
theorem exists_odd_pmom (hph : ∀ x, Lu.rowPhase x ^ OrdPal.ordLAt OrdPal.PeriodFn.least c = 1)
    (hodd : ∃ a n, Odd n ∧ SymPlGH.Evaluation.Parity.liftMoment Lu a n ≠ 0) :
    ∃ r, r < OrdPal.ordLAt OrdPal.PeriodFn.least c ∧ r % 2 = 1 ∧ ∃ a, pmom c (envOf L) r a ≠ 0 := by
  obtain ⟨a, n, hn, ha⟩ := hodd
  have hl : 0 < OrdPal.ordLAt OrdPal.PeriodFn.least c := by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega
  have hl1 : 1 < OrdPal.ordLAt OrdPal.PeriodFn.least c := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2
  have h2 : 2 ∣ OrdPal.ordLAt OrdPal.PeriodFn.least c := Nat.dvd_of_mod_eq_zero (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).1
  set e := SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv Lu hL hr hc he
  refine ⟨n % OrdPal.ordLAt OrdPal.PeriodFn.least c, Nat.mod_lt _ hl, ?_, fun _ => e.symm a, ?_⟩
  · rw [Nat.mod_mod_of_dvd _ h2]; exact Nat.odd_iff.1 hn
  · have ha' : SymPlGH.Evaluation.Parity.liftMoment Lu a (n % OrdPal.ordLAt OrdPal.PeriodFn.least c) ≠ 0 := by
      rw [SymPlGH.Evaluation.Parity.liftMoment_mod Lu hph]; exact ha
    unfold pmom umom
    refine Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero (pow_ne_zero _ (sqd_ne_zero Lu hL hr he _)) ?_
    rw [SymPlGH.Decision.Compile.Bal.OrdPal.val_momN Lu hL hr hc he, Equiv.apply_symm_apply]
    refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero (rowPhase_ne Lu.toPeriodicLift _))) ?_
    exact SymPlGH.Decision.Compile.Bal.OrdPal.liftMoment_mul_ne_zero Lu hl hph
      (SymPlGH.Decision.Arithmetic.mixedExp_coprime hl1 t) ha'

theorem r0_spec (c : SheetCode) (y : ℕ → ℝ) (h : ∃ r, r < OrdPal.ordLAt OrdPal.PeriodFn.least c ∧ r % 2 = 1 ∧ ∃ a, pmom c y r a ≠ 0) :
    r0 c y < OrdPal.ordLAt OrdPal.PeriodFn.least c ∧ r0 c y % 2 = 1 ∧ ∃ a, pmom c y (r0 c y) a ≠ 0 := by
  classical
  unfold r0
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
theorem setting_walk {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (L : List ℝ)
    (hb : SymPlGH.Decision.Branch.branchOf c = .ordinaryOdd) (hd : Denotes c (.ordinary P))
    (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L) [NeZero (nCls c)] :
    (∀ a, ∑ x, psiT c (envOf L) a x * star (psiT c (envOf L) a x) = 1) ∧
    TList (givT c (envOf L)) ∧
    ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E) (h : ℕ),
      Nonempty (OrderedBoundaryDrawing G) → (∀ i, G.degree (.inl i) = h) → h % OrdPal.ordLAt OrdPal.PeriodFn.least c = 0 →
      ∃ (u : List (OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ) (κ : ℂ), TSweep (givT c (envOf L)) [.A, .A] u ∧
        OrdPal.drawnTabAt OrdPal.PeriodFn.least c (envOf L) G = κ • flat (C := OrdPal.ordColAt OrdPal.PeriodFn.least c) 2 0 fun z _ => star (u z) := by
  obtain ⟨Lu, hU⟩ := SymPlGH.Paper.OddMomentSharp.exists_lift_powPeriod hd hS
  obtain ⟨ho, hr, hc, -⟩ := id hd
  change c.rows = q at hr
  change c.cols = q at hc
  change c.ordinary = true at ho
  have hL := hD.1
  have he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L) (c.entry x y) := fun x y => hD.2 x y
  obtain ⟨-, -, hdiag, hph, -⟩ := hU
  rw [← OrdPal.PeriodFn.least_per] at hph
  have hoddB : oddB c = true := ((branchOf_of_ordinary ho).2.1 hb).2
  have hodd : ∃ a n, Odd n ∧ SymPlGH.Evaluation.Parity.liftMoment Lu a n ≠ 0 := by
    by_contra hno
    push Not at hno
    have hv : SymPlGH.Evaluation.Parity.OddMomentsVanish Lu := fun a n hn => hno a n hn
    rw [← ordinary_oddB_iff hd Lu] at hv
    rw [hv] at hoddB
    exact Bool.false_ne_true hoddB
  have h0 := (r0_spec c (envOf L) (exists_odd_pmom Lu hL hr hc he hph hodd)).2.2
  exact ⟨psiT_norm Lu hL hr hc he hdiag h0, givT_TList c _, fun V E _ _ G h hDr hdeg hh =>
    walk_drawn Lu hL hr hc he G hDr hdeg hh⟩

end SymPlGH.Paper.OddMomentCertificate
