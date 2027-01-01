module

public import SymPlGH.Decision.RealTest.Formula
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Algebraic witnesses and isolating descriptions

Section 45 and Lemma 17.29: a nonempty set so defined has a real algebraic point. For a nonempty definable set
one projects away one coordinate, chooses an algebraic point of the projection by induction, and uses the
resulting univariate sign test; a required real root at these coefficients is algebraic, and an open interval
contains a rational number.

* `exists_alg_conj`: one coordinate, by the dichotomy "a nonzero tested
  polynomial vanishes at the point" (then the point is algebraic) or "all
  signs are locally constant" (then a rational point nearby works).
* `exists_alg_formula`: all coordinates, by elimination of the first one
  (`elimEx_holds`) and induction.
* `Iso`, `Describes`: an integer polynomial with an open interval with
  rational endpoints containing exactly one of its roots;
  `exists_describes` gives one for every real algebraic number.
* `describes ds φ`: the sentence "the numbers described by `ds` satisfy `φ`",
  with `describes_holds` and the witness theorem `exists_describes_formula`.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Polynomial Frac Filter Topology

/-- The real algebraic numbers. -/
noncomputable abbrev AlgR : IntermediateField ℚ ℝ := algebraicClosure ℚ ℝ

/-- A real number is an algebraic real exactly when it is algebraic over `ℚ`. -/
theorem mem_algR {x : ℝ} : x ∈ AlgR ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff

/-- Every rational is a real algebraic number. -/
theorem ratCast_mem_algR (q : ℚ) : (q : ℝ) ∈ AlgR := by
  rw [mem_algR]; exact isAlgebraic_algebraMap q

/-- A monomial evaluated at algebraic reals is an algebraic real. -/
theorem monoEval_mem {y : ℕ → ℝ} (hy : ∀ i, y i ∈ AlgR) (e : List ℕ) :
    MPoly.monoEval y e ∈ AlgR := by
  induction e generalizing y with
  | nil => exact AlgR.one_mem
  | cons k e ih =>
    exact AlgR.mul_mem (AlgR.pow_mem (hy 0) k) (ih fun i => hy (i + 1))

/-- A polynomial at algebraic values is algebraic. -/
theorem eval_mem_algR {y : ℕ → ℝ} (hy : ∀ i, y i ∈ AlgR) (p : MPoly) : MPoly.eval y p ∈ AlgR := by
  induction p with
  | nil => exact AlgR.zero_mem
  | cons m p ih =>
    simp only [MPoly.eval, List.map_cons, List.sum_cons] at ih ⊢
    exact AlgR.add_mem (AlgR.mul_mem (AlgR.intCast_mem _) (monoEval_mem hy _)) ih

/-- A root of a nonzero polynomial with algebraic coefficients is algebraic. -/
theorem mem_algR_of_root {p : ℝ[X]} (hp : p ≠ 0) (hc : ∀ n, p.coeff n ∈ AlgR) {x : ℝ}
    (hx : p.eval x = 0) : x ∈ AlgR := by
  have hl : p ∈ lifts (algebraMap AlgR ℝ) :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq⟩ := hl
  rw [coe_mapRingHom] at hq
  have halg : IsAlgebraic AlgR x := by
    refine ⟨q, fun h => hp (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, hq, hx]
  rw [mem_algR]
  exact halg.restrictScalars ℚ

/-- The polynomial in `x₀` of an atom at the remaining coordinates `y`. -/
noncomputable def atomPoly (y : ℕ → ℝ) (a : Atom) : ℝ[X] :=
  toPoly (sh y ((MPoly.coeffs a.1).map ofMP))

/-- The coefficients of the polynomial of an atom at algebraic values are algebraic. -/
theorem atomPoly_coeff_mem {y : ℕ → ℝ} (hy : ∀ i, y i ∈ AlgR) (a : Atom) (n : ℕ) :
    (atomPoly y a).coeff n ∈ AlgR := by
  rw [atomPoly, coeff_toPoly, getD_sh]
  rw [List.getD_eq_getElem?_getD]
  cases h : ((MPoly.coeffs a.1).map ofMP)[n]? with
  | none => simp
  | some c =>
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? h)
    simpa using eval_mem_algR hy p

/-- The sign of an atom's polynomial is locally constant at a point where it
does not vanish, and constant when it is the zero polynomial. -/
theorem eventually_atom (y : ℕ → ℝ) (a : Atom) (x : ℝ)
    (h : atomPoly y a = 0 ∨ (atomPoly y a).eval x ≠ 0) (ha : Atom.Holds (scons x y) a) :
    ∀ᶠ t in 𝓝 x, Atom.Holds (scons t y) a := by
  have he : ∀ t, MPoly.eval (scons t y) a.1 = (atomPoly y a).eval t := fun t =>
    (toPoly_coeffs_eval t y a.1).symm
  unfold Atom.Holds at ha ⊢
  rw [he] at ha
  rcases h with h0 | hne
  · exact Eventually.of_forall fun t => by rw [he, h0]; simpa [h0] using ha
  · rcases lt_or_gt_of_ne hne with hneg | hpos
    · filter_upwards [((atomPoly y a).continuous.tendsto x).eventually (gt_mem_nhds hneg)]
        with t ht
      rw [he]
      simpa [sgn, sign_neg ht, sign_neg hneg] using ha
    · filter_upwards [((atomPoly y a).continuous.tendsto x).eventually (lt_mem_nhds hpos)]
        with t ht
      rw [he]
      simpa [sgn, sign_pos ht, sign_pos hpos] using ha

/-- **One coordinate** (Lemma 17.29): a conjunction satisfiable at `x` over
algebraic remaining coordinates is satisfiable at an algebraic `x'`. -/
theorem exists_alg_conj (c : List Atom) {y : ℕ → ℝ} (hy : ∀ i, y i ∈ AlgR) {x : ℝ}
    (h : Conj.Holds (scons x y) c) : ∃ x' ∈ AlgR, Conj.Holds (scons x' y) c := by
  by_cases hroot : ∃ a ∈ c, atomPoly y a ≠ 0 ∧ (atomPoly y a).eval x = 0
  · obtain ⟨a, -, hne, hx⟩ := hroot
    exact ⟨x, mem_algR_of_root hne (atomPoly_coeff_mem hy a) hx, h⟩
  · push Not at hroot
    have hev : ∀ᶠ t in 𝓝 x, Conj.Holds (scons t y) c := by
      have key : ∀ l : List Atom, (∀ a ∈ l, a ∈ c) → ∀ᶠ t in 𝓝 x, ∀ a ∈ l, Atom.Holds (scons t y) a := by
        intro l
        induction l with
        | nil => intro _; exact Eventually.of_forall fun _ a ha => absurd ha (by simp)
        | cons a l ih =>
          intro hl
          have ha := hl a (by simp)
          have h1 : atomPoly y a = 0 ∨ (atomPoly y a).eval x ≠ 0 := by
            by_cases h0 : atomPoly y a = 0
            · exact Or.inl h0
            · exact Or.inr (hroot a ha h0)
          filter_upwards [eventually_atom y a x h1 (h a ha), ih fun b hb => hl b (by simp [hb])]
            with t h2 h3
          intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact h2
          · exact h3 b hb
      exact key c fun _ h => h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    refine ⟨q, ratCast_mem_algR q, hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- The environment `xs₀, xs₁, …, 0, 0, …`. -/
noncomputable def envOf (xs : List ℝ) : ℕ → ℝ := fun i => xs.getD i 0

/-- The assignment of a list with a head prepends the head. -/
theorem envOf_cons (x : ℝ) (xs : List ℝ) : envOf (x :: xs) = scons x (envOf xs) := by
  funext i; cases i <;> rfl

/-- **Algebraic points** (Lemma 17.29): a formula satisfiable at `n` real
coordinates (the others zero) is satisfiable at `n` algebraic ones. -/
theorem exists_alg_dnf (n : ℕ) : ∀ (D : DNF) (xs : List ℝ), xs.length = n →
    DNF.Holds (envOf xs) D → ∃ xs' : List ℝ, xs'.length = n ∧ (∀ x ∈ xs', x ∈ AlgR) ∧
      DNF.Holds (envOf xs') D := by
  induction n with
  | zero =>
    intro D xs hl h
    refine ⟨[], rfl, by simp, ?_⟩
    rwa [List.length_eq_zero_iff.1 hl] at h
  | succ n ih =>
    intro D xs hl h
    obtain ⟨x, rest, rfl⟩ : ∃ x rest, xs = x :: rest := by
      cases xs with
      | nil => simp at hl
      | cons x rest => exact ⟨x, rest, rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [envOf_cons] at h
    have he : DNF.Holds (envOf rest) (elimEx D) := (elimEx_holds D _).2 ⟨x, h⟩
    obtain ⟨rest', hl', halg, he'⟩ := ih _ rest hl he
    obtain ⟨x0, c, hc, hx0⟩ := (elimEx_holds D _).1 he'
    have hy : ∀ i, envOf rest' i ∈ AlgR := by
      intro i
      unfold envOf
      rw [List.getD_eq_getElem?_getD]
      cases hi : rest'[i]? with
      | none => exact AlgR.zero_mem
      | some r => exact halg r (List.mem_of_getElem? hi)
    obtain ⟨x', hx', hc'⟩ := exists_alg_conj c hy hx0
    refine ⟨x' :: rest', by simp [hl'], ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hx'
      · exact halg z hz
    · rw [envOf_cons]; exact ⟨c, hc, hc'⟩

/-- If a formula holds at some reals, it holds at algebraic reals of the same number. -/
theorem exists_alg_formula (φ : RFormula) (xs : List ℝ) (h : φ.Holds (envOf xs)) :
    ∃ xs' : List ℝ, xs'.length = xs.length ∧ (∀ x ∈ xs', x ∈ AlgR) ∧ φ.Holds (envOf xs') := by
  obtain ⟨xs', hl, ha, hh⟩ := exists_alg_dnf xs.length (qe φ) xs rfl ((qe_holds φ _).2 h)
  exact ⟨xs', hl, ha, (qe_holds φ _).1 hh⟩

/-! ### Isolating descriptions -/

/-- An integer polynomial (coefficients, constant term first) with an open
interval `(a, b)`, `a = a₁ / a₂`, `b = b₁ / b₂`, written as the conditions
`a₂ x - a₁ > 0` and `b₁ - b₂ x > 0`. -/
abbrev Iso := List ℤ × (ℤ × ℕ) × (ℤ × ℕ)

/-- Value of an integer coefficient list. -/
noncomputable def evalZ (f : List ℤ) (x : ℝ) : ℝ := (toPoly (f.map (Int.cast : ℤ → ℝ))).eval x

/-- In the interval of `d`. -/
def InIso (d : Iso) (x : ℝ) : Prop :=
  0 < (d.2.1.2 : ℝ) * x - d.2.1.1 ∧ 0 < (d.2.2.1 : ℝ) - d.2.2.2 * x

/-- `d` describes `x`: the only root of the polynomial in the interval. -/
def Describes (d : Iso) (x : ℝ) : Prop :=
  evalZ d.1 x = 0 ∧ InIso d x ∧ ∀ z, evalZ d.1 z = 0 → InIso d z → z = x

/-- An isolating description describes at most one real number. -/
theorem describes_unique {d : Iso} {x x' : ℝ} (h : Describes d x) (h' : Describes d x') : x = x' :=
  (h.2.2 x' h'.1 h'.2.1).symm

/-- **Isolating descriptions** exist for every real algebraic number. -/
theorem exists_describes {x : ℝ} (hx : x ∈ AlgR) : ∃ d : Iso, Describes d x := by
  classical
  rw [mem_algR, ← IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ] at hx
  obtain ⟨g, hg, hgx⟩ := hx
  let f : List ℤ := (List.range (g.natDegree + 1)).map g.coeff
  have hfpoly : toPoly (f.map (Int.cast : ℤ → ℝ)) = g.map (Int.castRingHom ℝ) := by
    ext n
    rw [coeff_toPoly, coeff_map]
    simp only [f, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hn : n < g.natDegree + 1
    · rw [List.getElem?_range hn]; simp
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [coeff_eq_zero_of_natDegree_lt (show g.natDegree < n by omega)]
  have hP0 : g.map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hg
  have hroot : ∀ z, evalZ f z = 0 ↔ z ∈ (g.map (Int.castRingHom ℝ)).roots := by
    intro z
    rw [evalZ, hfpoly, mem_roots hP0, IsRoot.def]
  have hfx : evalZ f x = 0 := by
    rw [evalZ, hfpoly, eval_map, ← hgx, aeval_def, algebraMap_int_eq]
  -- a positive distance to the other roots
  set S := ((g.map (Int.castRingHom ℝ)).roots.toFinset.erase x).image fun r => |r - x|
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, δ ≤ s := by
    by_cases hS : S.Nonempty
    · refine ⟨S.min' hS, ?_, fun s hs => S.min'_le s hs⟩
      obtain ⟨r, hr, hr'⟩ := Finset.mem_image.1 (S.min'_mem hS)
      rw [← hr']
      have := (Finset.mem_erase.1 hr).1
      exact abs_pos.2 (sub_ne_zero.2 this)
    · exact ⟨1, one_pos, fun s hs => absurd ⟨s, hs⟩ hS⟩
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - δ < x by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x + δ by linarith)
  have hin : ∀ z : ℝ, InIso (f, (a.num, a.den), (b.num, b.den)) z ↔ (a : ℝ) < z ∧ z < b := by
    intro z
    have ha0 : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos
    have hb0 : (0 : ℝ) < b.den := by exact_mod_cast b.den_pos
    have hae : (a : ℝ) = a.num / a.den := by exact_mod_cast (Rat.num_div_den a).symm
    have hbe : (b : ℝ) = b.num / b.den := by exact_mod_cast (Rat.num_div_den b).symm
    simp only [InIso]
    rw [hae, hbe, div_lt_iff₀ ha0, lt_div_iff₀ hb0]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨(f, (a.num, a.den), (b.num, b.den)), hfx, (hin x).2 ⟨ha2, hb1⟩, ?_⟩
  intro z hz hzin
  rw [hin] at hzin
  by_contra hne
  have hmem : |z - x| ∈ S :=
    Finset.mem_image.2 ⟨z, Finset.mem_erase.2 ⟨hne, Multiset.mem_toFinset.2 ((hroot z).1 hz)⟩, rfl⟩
  have h1 := hδS _ hmem
  have h2 : |z - x| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

/-! ### The sentence "the described numbers satisfy `φ`" -/

/-- `∑ₖ f[k] xⱼᵏ`. -/
def polyAt (f : List ℤ) (j : ℕ) : MPoly :=
  (List.range f.length).map fun k => (f.getD k 0, List.replicate j 0 ++ [k])

/-- `a₂ xⱼ - a₁`. -/
def lowerAt (d : Iso) (j : ℕ) : MPoly :=
  [((d.2.1.2 : ℤ), List.replicate j 0 ++ [1]), (-d.2.1.1, [])]

/-- `b₁ - b₂ xⱼ`. -/
def upperAt (d : Iso) (j : ℕ) : MPoly :=
  [(d.2.2.1, []), (-(d.2.2.2 : ℤ), List.replicate j 0 ++ [1])]

/-- `x₀ - x_{j+1}`. -/
def diffAt (j : ℕ) : MPoly := [(1, [1]), (-1, List.replicate (j + 1) 0 ++ [1])]

/-- Zero, positive, nonzero. -/
def zeroC : Cond := (false, true, false)
/-- The condition "positive". -/
def posC : Cond := (false, false, true)
/-- The condition "nonzero". -/
def neC : Cond := (true, false, true)

/-- `xⱼ` lies in the interval of `d`. -/
def inIsoF (d : Iso) (j : ℕ) : RFormula := .and (.atom (lowerAt d j) posC) (.atom (upperAt d j) posC)

/-- `d` describes `xⱼ`. -/
def rootF (d : Iso) (j : ℕ) : RFormula :=
  .and (.and (.atom (polyAt d.1 j) zeroC) (inIsoF d j))
    (.not (.ex (.and (.and (.atom (polyAt d.1 0) zeroC) (inIsoF d 0)) (.atom (diffAt j) neC))))

/-- `ds[i]` describes `x_{j+i}` for all `i`. -/
def rootsF : List Iso → ℕ → RFormula
  | [], _ => .tt
  | d :: ds, j => .and (rootF d j) (rootsF ds (j + 1))

/-- `n` existential quantifiers. -/
def exN : ℕ → RFormula → RFormula
  | 0, ψ => ψ
  | n + 1, ψ => .ex (exN n ψ)

/-- The sentence: the numbers described by `ds` satisfy `φ`. -/
def describes (ds : List Iso) (φ : RFormula) : RFormula :=
  exN ds.length (.and φ (rootsF ds 0))

/-- The monomial `y_j^k` evaluates to `y j ^ k`. -/
theorem monoEval_varPow (y : ℕ → ℝ) (j k : ℕ) :
    MPoly.monoEval y (List.replicate j 0 ++ [k]) = y j ^ k := by
  induction j generalizing y with
  | zero => simp [MPoly.monoEval]
  | succ j ih => simp [List.replicate_succ, MPoly.monoEval, ih]

/-- The polynomial at variable `j` evaluates to the integer polynomial at `y j`. -/
theorem eval_polyAt (y : ℕ → ℝ) (f : List ℤ) (j : ℕ) :
    MPoly.eval y (polyAt f j) = evalZ f (y j) := by
  rw [evalZ]
  by_cases hf : f = []
  · subst hf; simp [polyAt, MPoly.eval]
  have hl : f.map (Int.cast : ℤ → ℝ) = (List.range f.length).map fun k => ((f.getD k 0 : ℤ) : ℝ) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]
  rw [hl, eval_toPoly_map_range _ _ (List.length_pos_of_ne_nil hf)]
  simp only [MPoly.eval, polyAt, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp [monoEval_varPow]

/-- The zero atom holds exactly when the polynomial vanishes. -/
theorem holds_zeroC (y : ℕ → ℝ) (p : MPoly) :
    Atom.Holds y (p, zeroC) ↔ MPoly.eval y p = 0 := by
  unfold Atom.Holds
  rcases lt_trichotomy (MPoly.eval y p) 0 with h | h | h
  · simp [zeroC, Cond.holds, sgn, sign_neg h, h.ne]
  · simp [zeroC, Cond.holds, sgn, h]
  · simp [zeroC, Cond.holds, sgn, sign_pos h, h.ne']

/-- The positivity atom holds exactly when the polynomial is positive. -/
theorem holds_posC (y : ℕ → ℝ) (p : MPoly) :
    Atom.Holds y (p, posC) ↔ 0 < MPoly.eval y p := by
  unfold Atom.Holds
  rcases lt_trichotomy (MPoly.eval y p) 0 with h | h | h
  · simp [posC, Cond.holds, sgn, sign_neg h, not_lt.2 h.le]
  · simp [posC, Cond.holds, sgn, h]
  · simp [posC, Cond.holds, sgn, sign_pos h, h]

/-- The nonvanishing atom holds exactly when the polynomial is nonzero. -/
theorem holds_neC (y : ℕ → ℝ) (p : MPoly) :
    Atom.Holds y (p, neC) ↔ MPoly.eval y p ≠ 0 := by
  unfold Atom.Holds
  rcases lt_trichotomy (MPoly.eval y p) 0 with h | h | h
  · simp [neC, Cond.holds, sgn, sign_neg h, h.ne]
  · simp [neC, Cond.holds, sgn, h]
  · simp [neC, Cond.holds, sgn, sign_pos h, h.ne']

/-- The lower bound polynomial evaluates to `a₂ y_j - a₁`. -/
theorem eval_lowerAt (y : ℕ → ℝ) (d : Iso) (j : ℕ) :
    MPoly.eval y (lowerAt d j) = (d.2.1.2 : ℝ) * y j - d.2.1.1 := by
  simp [lowerAt, MPoly.eval, monoEval_varPow]; ring

/-- The upper bound polynomial evaluates to `b₁ - b₂ y_j`. -/
theorem eval_upperAt (y : ℕ → ℝ) (d : Iso) (j : ℕ) :
    MPoly.eval y (upperAt d j) = (d.2.2.1 : ℝ) - d.2.2.2 * y j := by
  simp [upperAt, MPoly.eval, monoEval_varPow]; ring

/-- The difference polynomial evaluates to `z - y_j`. -/
theorem eval_diffAt (z : ℝ) (y : ℕ → ℝ) (j : ℕ) :
    MPoly.eval (scons z y) (diffAt j) = z - y j := by
  have h := monoEval_varPow (scons z y) (j + 1) 1
  simp only [scons_succ, pow_one] at h
  simp [diffAt, MPoly.eval, MPoly.monoEval, h]; ring

/-- The interval formula holds exactly when `y j` lies in the isolating interval. -/
theorem holds_inIsoF (y : ℕ → ℝ) (d : Iso) (j : ℕ) : (inIsoF d j).Holds y ↔ InIso d (y j) := by
  simp only [inIsoF, RFormula.Holds, holds_posC, eval_lowerAt, eval_upperAt, InIso]

/-- The root formula holds exactly when `y j` is described by the isolating code. -/
theorem holds_rootF (y : ℕ → ℝ) (d : Iso) (j : ℕ) : (rootF d j).Holds y ↔ Describes d (y j) := by
  simp only [rootF, RFormula.Holds, holds_zeroC, holds_inIsoF, holds_neC, eval_polyAt,
    eval_diffAt, scons_zero, Describes]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun z hz hzi => by
      by_contra hne; exact h3 ⟨z, ⟨hz, hzi⟩, sub_ne_zero.2 hne⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun ⟨z, ⟨hz, hzi⟩, hne⟩ => hne (sub_eq_zero.2 (h3 z hz hzi))⟩

/-- The root formula holds exactly when the variables from `j` on are the numbers described by
    `ds`. -/
theorem holds_rootsF (ds : List Iso) (j : ℕ) (y : ℕ → ℝ) :
    (rootsF ds j).Holds y ↔ ∀ i (h : i < ds.length), Describes ds[i] (y (j + i)) := by
  induction ds generalizing j with
  | nil => simp [rootsF, RFormula.Holds]
  | cons d ds ih =>
    simp only [rootsF, RFormula.Holds, holds_rootF, ih, List.length_cons]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i =>
        have := h i (by omega)
        rw [show j + 1 + i = j + (i + 1) by omega] at this
        simpa using this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      have := h (i + 1) (by omega)
      rw [show j + (i + 1) = j + 1 + i by omega] at this
      simpa using this

/-- The environment `L₀, …, L_{n-1}, y₀, y₁, …`. -/
noncomputable def prepend (L : List ℝ) (y : ℕ → ℝ) : ℕ → ℝ :=
  fun i => if h : i < L.length then L[i] else y (i - L.length)

/-- Prepending `L` to `x` prepended to `y` is prepending `L ++ [x]`. -/
theorem prepend_concat (L : List ℝ) (x : ℝ) (y : ℕ → ℝ) :
    prepend L (scons x y) = prepend (L ++ [x]) y := by
  funext i
  simp only [prepend, List.length_append, List.length_singleton]
  by_cases h1 : i < L.length
  · simp [h1, show i < L.length + 1 by omega, List.getElem_append_left h1]
  · by_cases h2 : i = L.length
    · subst h2; simp
    · obtain ⟨k, rfl⟩ : ∃ k, i = L.length + 1 + k := ⟨i - L.length - 1, by omega⟩
      simp [show ¬ (L.length + 1 + k < L.length + 1) by omega,
        show ¬ (L.length + 1 + k < L.length) by omega,
        show L.length + 1 + k - L.length = k + 1 by omega]

/-- Prepending the empty list does nothing. -/
theorem prepend_nil (y : ℕ → ℝ) : prepend [] y = y := by
  funext i; simp [prepend]

/-- The formula `exN n ψ` holds exactly when `ψ` holds after prepending some list of `n` reals. -/
theorem holds_exN (n : ℕ) (ψ : RFormula) (y : ℕ → ℝ) :
    (exN n ψ).Holds y ↔ ∃ L : List ℝ, L.length = n ∧ ψ.Holds (prepend L y) := by
  induction n generalizing y with
  | zero =>
    simp only [exN]
    constructor
    · intro h; exact ⟨[], rfl, by rwa [prepend_nil]⟩
    · rintro ⟨L, hL, h⟩
      rw [List.length_eq_zero_iff.1 hL, prepend_nil] at h
      exact h
  | succ n ih =>
    simp only [exN, RFormula.Holds, ih]
    constructor
    · rintro ⟨x, L, hL, h⟩
      exact ⟨L ++ [x], by simp [hL], by rwa [← prepend_concat]⟩
    · rintro ⟨L', hL', h⟩
      obtain ⟨L, x, rfl⟩ : ∃ L x, L' = L ++ [x] := by
        rcases List.eq_nil_or_concat L' with h0 | ⟨L, x, h0⟩
        · subst h0; simp at hL'
        · exact ⟨L, x, by rw [h0, List.concat_eq_append]⟩
      exact ⟨x, L, by simpa using hL', by rwa [prepend_concat]⟩

/-- Prepending `L` to the zero assignment gives the assignment of `L`. -/
theorem prepend_zero (L : List ℝ) : prepend L (fun _ => 0) = envOf L := by
  funext i
  simp only [prepend, envOf, List.getD_eq_getElem?_getD]
  split_ifs with h
  · simp [List.getElem?_eq_getElem h]
  · have : L.length ≤ i := by omega
    simp [List.getElem?_eq_none this]

/-- **Semantics of the description sentence.** -/
theorem describes_holds (ds : List Iso) (φ : RFormula) :
    (describes ds φ).Holds (fun _ => 0) ↔
      ∃ L : List ℝ, List.Forall₂ Describes ds L ∧ φ.Holds (envOf L) := by
  rw [describes, holds_exN]
  simp only [RFormula.Holds, holds_rootsF, prepend_zero, zero_add]
  constructor
  · rintro ⟨L, hL, hφ, hr⟩
    refine ⟨L, List.forall₂_iff_get.2 ⟨hL.symm, fun i h1 h2 => ?_⟩, hφ⟩
    have := hr i h1
    simpa [envOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] using this
  · rintro ⟨L, hF, hφ⟩
    have hlen := hF.length_eq
    refine ⟨L, hlen.symm, hφ, fun i hi => ?_⟩
    have h2 : i < L.length := hlen ▸ hi
    have := (List.forall₂_iff_get.1 hF).2 i hi h2
    simpa [envOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] using this

/-- **Algebraic witnesses with isolating descriptions** (Lemma 17.29): a
formula satisfiable at `n` real coordinates has `n` descriptions whose
numbers satisfy it. -/
theorem exists_describes_formula (φ : RFormula) (L : List ℝ) (h : φ.Holds (envOf L)) :
    ∃ ds : List Iso, ds.length = L.length ∧ (describes ds φ).Holds (fun _ => 0) := by
  obtain ⟨L', hl, halg, hφ⟩ := exists_alg_formula φ L h
  have key : ∀ L' : List ℝ, (∀ x ∈ L', x ∈ AlgR) → ∃ ds : List Iso, List.Forall₂ Describes ds L' := by
    intro L' hL'
    induction L' with
    | nil => exact ⟨[], List.Forall₂.nil⟩
    | cons x L' ih =>
      obtain ⟨d, hd⟩ := exists_describes (hL' x (by simp))
      obtain ⟨ds, hds⟩ := ih fun z hz => hL' z (by simp [hz])
      exact ⟨d :: ds, List.Forall₂.cons hd hds⟩
  obtain ⟨ds, hds⟩ := key L' halg
  exact ⟨ds, by rw [hds.length_eq, hl], (describes_holds ds φ).2 ⟨L', hds, hφ⟩⟩

end SymPlGH.Decision.RealTest
