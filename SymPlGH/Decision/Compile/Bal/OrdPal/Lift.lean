module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Literal
public import SymPlGH.Decision.Arithmetic.Torsion
public import SymPlGH.Decision.Arithmetic.Degree

/-!
# The palette of a code at a periodic lift of the denoted sheet

Section 6 and Section 43 (all entries of this palette and of the normalized
lift belong to `ℚ(ζ_l)`). At a code whose rows `x < q` carry the entries `D x y` of a periodic lift:

* the twin test of the code is equality of classes (`twin_iff`); the representatives of the code are
  pairwise not twins (`rep_inj`), and every row is a twin of the representative of its class
  (`twin_rep_clsN`);
* every root of unity of the field of the code has `l / 2`-th power one, `l = ordL c` (`pow_half_ordL`);
* the entries factor through the classes of the code: `D x y = c₀ α_x α_y H'(C(x), C(y))` with `α` and
  `H'` read from the code and of finite order (`entry_factor`, `alpha_torsion`, `hN_torsion`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Arithmetic SymPlGH.Decision.RealTest
open SymPlGH.Assembly

/-! ### First elements -/

/-- The right fold that keeps the first match is `find?` with a default. -/
theorem foldr_first {p : ℕ → Bool} {z : ℕ} :
    ∀ l : List ℕ, l.foldr (fun C acc => if p C then C else acc) z = (l.find? p).getD z
  | [] => rfl
  | x :: l => by
    simp only [List.foldr_cons, List.find?_cons, foldr_first l]
    cases p x <;> rfl

/-- `find?` returns the unique member satisfying the predicate. -/
theorem find?_unique {p : ℕ → Bool} {C₀ : ℕ} :
    ∀ l : List ℕ, C₀ ∈ l → p C₀ = true → (∀ C ∈ l, p C = true → C = C₀) → l.find? p = some C₀
  | [], h, _, _ => absurd h List.not_mem_nil
  | x :: l, h, hp, hu => by
    rw [List.find?_cons]
    by_cases hx : p x = true
    · rw [hx, hu x List.mem_cons_self hx]
    · have hne : x ≠ C₀ := fun e => hx (e ▸ hp)
      rw [Bool.not_eq_true] at hx
      rw [hx]
      exact find?_unique l ((List.mem_cons.mp h).resolve_left (Ne.symm hne)) hp
        fun C hC => hu C (List.mem_cons_of_mem _ hC)

section Classes

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))

include hL hc he in
/-- **Twins of the code are rows of one class.** -/
theorem twin_iff (x y : Fin q) : twinB c x y = true ↔ Lf.rowClass x = Lf.rowClass y := by
  unfold twinB
  rw [hc]
  exact sameB_iff Lf hL he x y

/-- A row is a representative exactly when no earlier row is its twin. -/
theorem mem_reps {x : ℕ} : x ∈ reps c ↔ x < c.rows ∧ ∀ y < x, twinB c y x = false := by
  simp [reps]

/-- The representatives are distinct. -/
theorem reps_nodup : (reps c).Nodup := (List.nodup_range).filter _

/-- The representative of every class lies in the list of representatives. -/
theorem rep_mem {C : ℕ} (hC : C < nCls c) : rep c C ∈ reps c := by
  rw [rep, List.getD_eq_getElem _ _ hC]
  exact List.getElem_mem hC

/-- The representative of every class is a row of the code. -/
theorem rep_lt {C : ℕ} (hC : C < nCls c) : rep c C < c.rows := (mem_reps.mp (rep_mem hC)).1

include Lf hL hr hc he in
/-- **The representatives are pairwise not twins.** -/
theorem rep_inj {C C' : ℕ} (hC : C < nCls c) (hC' : C' < nCls c)
    (h : twinB c (rep c C) (rep c C') = true) : C = C' := by
  have h1 := rep_lt hC; have h2 := rep_lt hC'
  rw [hr] at h1 h2
  have hsymm : twinB c (rep c C') (rep c C) = true := by
    rw [twin_iff Lf hL hc he ⟨_, h2⟩ ⟨_, h1⟩]
    exact ((twin_iff Lf hL hc he ⟨_, h1⟩ ⟨_, h2⟩).mp h).symm
  have heq : rep c C = rep c C' := by
    rcases Nat.lt_trichotomy (rep c C) (rep c C') with hlt | heq | hgt
    · have := (mem_reps.mp (rep_mem hC')).2 _ hlt
      rw [this] at h; exact absurd h (by simp)
    · exact heq
    · have := (mem_reps.mp (rep_mem hC)).2 _ hgt
      rw [this] at hsymm; exact absurd hsymm (by simp)
  rw [rep, rep, List.getD_eq_getElem _ _ hC, List.getD_eq_getElem _ _ hC'] at heq
  exact (reps_nodup.getElem_inj_iff).mp heq

include Lf hL hr hc he in
/-- **Every row has a representative among its twins.** -/
theorem exists_rep (x : Fin q) : ∃ C < nCls c, twinB c x (rep c C) = true := by
  classical
  let p : ℕ → Prop := fun y => ∃ hy : y < q, Lf.rowClass ⟨y, hy⟩ = Lf.rowClass x
  have hex : ∃ y, p y := ⟨x, x.isLt, rfl⟩
  let r := Nat.find hex
  obtain ⟨hrq, hrc⟩ := Nat.find_spec hex
  have hmem : r ∈ reps c := by
    refine mem_reps.mpr ⟨hr ▸ hrq, fun y hy => ?_⟩
    by_contra hyt
    rw [Bool.not_eq_false] at hyt
    have hyq : y < q := hy.trans hrq
    have := (twin_iff Lf hL hc he ⟨y, hyq⟩ ⟨r, hrq⟩).mp hyt
    exact Nat.find_min hex hy ⟨hyq, this.trans hrc⟩
  obtain ⟨C, hC, hCr⟩ := List.getElem_of_mem hmem
  refine ⟨C, hC, ?_⟩
  rw [rep, List.getD_eq_getElem _ _ hC, hCr, twin_iff Lf hL hc he x ⟨r, hrq⟩]
  exact hrc.symm

include Lf hL hr hc he in
/-- **The class of a row** is the representative among its twins. -/
theorem clsN_spec (x : Fin q) : clsN c x < nCls c ∧ twinB c x (rep c (clsN c x)) = true := by
  obtain ⟨C, hC, ht⟩ := exists_rep Lf hL hr hc he x
  have hx : clsN c x = C := by
    rw [clsN, foldr_first, find?_unique (List.range (nCls c)) (List.mem_range.mpr hC)
      (by simpa using ht)]
    · rfl
    · intro C' hC' hp
      have hC'' := List.mem_range.mp hC'
      have h1 := rep_lt hC; have h2 := rep_lt hC''
      rw [hr] at h1 h2
      refine rep_inj Lf hL hr hc he hC'' hC ?_
      rw [twin_iff Lf hL hc he ⟨_, h2⟩ ⟨_, h1⟩]
      have a1 := (twin_iff Lf hL hc he x ⟨_, h2⟩).mp (by simpa using hp)
      have a2 := (twin_iff Lf hL hc he x ⟨_, h1⟩).mp ht
      exact a1.symm.trans a2
  rw [hx]
  exact ⟨hC, ht⟩

end Classes

/-! ### Roots of unity of the field of the code -/

/-- A complex number of finite order. -/
def Tor (z : ℂ) : Prop := ∃ n, 0 < n ∧ z ^ n = 1

/-- Products of roots of unity are roots of unity. -/
theorem Tor.mul {z w : ℂ} (hz : Tor z) (hw : Tor w) : Tor (z * w) := by
  obtain ⟨n, hn, hzn⟩ := hz; obtain ⟨m, hm, hwm⟩ := hw
  exact ⟨n * m, Nat.mul_pos hn hm, by rw [mul_pow, pow_mul, hzn, one_pow, mul_comm n m, pow_mul, hwm, one_pow,
    one_mul]⟩

/-- Inverses of roots of unity are roots of unity. -/
theorem Tor.inv {z : ℂ} (hz : Tor z) : Tor z⁻¹ := by
  obtain ⟨n, hn, hzn⟩ := hz
  exact ⟨n, hn, by rw [inv_pow, hzn, inv_one]⟩

/-- Quotients of roots of unity are roots of unity. -/
theorem Tor.div {z w : ℂ} (hz : Tor z) (hw : Tor w) : Tor (z / w) := by
  rw [div_eq_mul_inv]; exact hz.mul hw.inv

/-- Every root of unity has norm one. -/
theorem Tor.norm_eq_one {z : ℂ} (hz : Tor z) : ‖z‖ = 1 := by
  obtain ⟨n, hn, hzn⟩ := hz
  have h : ‖z‖ ^ n = 1 := by rw [← norm_pow, hzn, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp h

/-- Every root of unity satisfies `z̄ z = 1`. -/
theorem Tor.star_mul_self {z : ℂ} (hz : Tor z) : star z * z = 1 := by
  have h := hz.norm_eq_one
  rw [show star z = starRingEnd ℂ z from rfl, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  simp

/-- The conjugate of a root of unity is its inverse. -/
theorem Tor.star_eq_inv {z : ℂ} (hz : Tor z) : star z = z⁻¹ := by
  have h := hz.star_mul_self
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact zero_ne_one h
  field_simp
  exact h

/-- **Every root of unity of the field of the code has `l / 2`-th power one.** -/
theorem pow_half_ordL {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L) {z : ℂ}
    (hz : z ∈ genField L) (ht : Tor z) : z ^ (ordL c / 2) = 1 := by
  obtain ⟨hfd, hdeg⟩ := finrank_genField_le hL
  have e : ordL c / 2 = torsionExp (degBound c.vars) := by simp [ordL_def]
  rw [e]
  obtain ⟨n, hn, hzn⟩ := ht
  have hfo : IsOfFinOrder (⟨z, hz⟩ : genField L) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext (by simpa using hzn)⟩
  have := pow_torsionExp_eq_one hdeg hfo
  simpa using congrArg Subtype.val this

/-! ### The values of the code at the lift -/

section Values

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase)

/-- The representative of a class as a row. -/
def repF (hr : c.rows = q) {C : ℕ} (hC : C < nCls c) : Fin q := ⟨rep c C, hr ▸ rep_lt hC⟩

include Lf in
/-- Every entry of the table is nonzero. -/
theorem D_ne (x y : Fin q) : D x y ≠ 0 := by
  rw [Lf.entry]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero Lf.scale_ne_zero (rowPhase_ne Lf x)) (colPhase_ne Lf y))
    (core_ne Lf _ _)

include he in
/-- The value of every entry of the code is the corresponding entry of the table. -/
theorem entry_val (x y : Fin q) : NumC.val (envOf L) (c.entry x y) = D x y := (he x y).2.symm

include Lf hL hr hc he hcl hph in
/-- **The entries factor through the classes of the code**:
`D x y = c₀ α_x α_y H'(C(x), C(y))`. -/
theorem entry_factor (x y : Fin q) :
    D x y = NumC.val (envOf L) (c0N c) * NumC.val (envOf L) (alphaN c x) *
      NumC.val (envOf L) (alphaN c y) * NumC.val (envOf L) (hN c (clsN c x) (clsN c y)) := by
  obtain ⟨hx, htx⟩ := clsN_spec Lf hL hr hc he x
  obtain ⟨hy, hty⟩ := clsN_spec Lf hL hr hc he y
  have h0 : 0 < nCls c := lt_of_le_of_lt (Nat.zero_le _) hx
  set r0 := repF hr h0
  set rx := repF hr hx
  set ry := repF hr hy
  have cx : Lf.rowClass rx = Lf.rowClass x := ((twin_iff Lf hL hc he x rx).mp htx).symm
  have cy : Lf.rowClass ry = Lf.rowClass y := ((twin_iff Lf hL hc he y ry).mp hty).symm
  have v1 : NumC.val (envOf L) (c0N c) = D r0 r0 := entry_val he r0 r0
  have v2 : NumC.val (envOf L) (alphaN c x) = D x r0 / D rx r0 := by
    simp only [alphaN, NumC.val_mul, NumC.val_inv]
    rw [div_eq_mul_inv, ← entry_val he x r0, ← entry_val he rx r0]; rfl
  have v3 : NumC.val (envOf L) (alphaN c y) = D y r0 / D ry r0 := by
    simp only [alphaN, NumC.val_mul, NumC.val_inv]
    rw [div_eq_mul_inv, ← entry_val he y r0, ← entry_val he ry r0]; rfl
  have v4 : NumC.val (envOf L) (hN c (clsN c x) (clsN c y)) = D rx ry / D r0 r0 := by
    simp only [hN, NumC.val_mul, NumC.val_inv]
    rw [v1, div_eq_mul_inv, ← entry_val he rx ry]; rfl
  rw [v1, v2, v3, v4]
  have p1 := rowPhase_ne Lf rx; have p2 := rowPhase_ne Lf ry; have p0 := rowPhase_ne Lf r0
  have s0 := Lf.scale_ne_zero
  have k0 := core_ne Lf (Lf.rowClass r0) (Lf.rowClass r0)
  have kx := core_ne Lf (Lf.rowClass x) (Lf.rowClass r0)
  have ky := core_ne Lf (Lf.rowClass y) (Lf.rowClass r0)
  simp only [Lf.entry, hcl, hph, cx, cy]
  field_simp

include Lf hr he hcl hph in
/-- **The core read from the code has finite order.** -/
theorem hN_tor {C C' : ℕ} (hC : C < nCls c) (hC' : C' < nCls c) : Tor (NumC.val (envOf L) (hN c C C')) := by
  have h0 : 0 < nCls c := lt_of_le_of_lt (Nat.zero_le _) hC
  set r0 := repF hr h0
  set r1 := repF hr hC
  set r2 := repF hr hC'
  have v : NumC.val (envOf L) (hN c C C') = D r1 r2 / D r0 r0 := by
    simp only [hN, NumC.val_mul, NumC.val_inv, c0N]
    rw [div_eq_mul_inv, ← entry_val he r1 r2, ← entry_val he r0 r0]; rfl
  rw [v]
  have n0 := D_ne Lf r0 r0
  have e : D r1 r2 / D r0 r0 = (Lf.rowPhase r1 * Lf.rowPhase r2 * Lf.core (Lf.rowClass r1) (Lf.rowClass r2)) /
      (Lf.rowPhase r0 * Lf.rowPhase r0 * Lf.core (Lf.rowClass r0) (Lf.rowClass r0)) := by
    have s0 := Lf.scale_ne_zero
    have p0 := rowPhase_ne Lf r0
    have k0 := core_ne Lf (Lf.rowClass r0) (Lf.rowClass r0)
    simp only [Lf.entry, hcl, hph]
    field_simp
  rw [e]
  have t1 : Tor (Lf.rowPhase r1) := Lf.rowPhase_torsion r1
  have t2 : Tor (Lf.rowPhase r2) := Lf.rowPhase_torsion r2
  have t0 : Tor (Lf.rowPhase r0) := Lf.rowPhase_torsion r0
  exact ((t1.mul t2).mul (Lf.core_torsion _ _)).div ((t0.mul t0).mul (Lf.core_torsion _ _))

include Lf hL hr hc he hcl hph in
/-- **The phases read from the code have finite order.** -/
theorem alpha_tor (x : Fin q) : Tor (NumC.val (envOf L) (alphaN c x)) := by
  obtain ⟨hx, htx⟩ := clsN_spec Lf hL hr hc he x
  have h0 : 0 < nCls c := lt_of_le_of_lt (Nat.zero_le _) hx
  set r0 := repF hr h0
  set rx := repF hr hx
  have cx : Lf.rowClass rx = Lf.rowClass x := ((twin_iff Lf hL hc he x rx).mp htx).symm
  have v : NumC.val (envOf L) (alphaN c x) = D x r0 / D rx r0 := by
    simp only [alphaN, NumC.val_mul, NumC.val_inv]
    rw [div_eq_mul_inv, ← entry_val he x r0, ← entry_val he rx r0]; rfl
  rw [v]
  have e : D x r0 / D rx r0 = Lf.rowPhase x / Lf.rowPhase rx := by
    have s0 := Lf.scale_ne_zero
    have p0 := rowPhase_ne Lf r0
    have p1 := rowPhase_ne Lf rx
    have k0 := core_ne Lf (Lf.rowClass x) (Lf.rowClass r0)
    simp only [Lf.entry, hcl, hph, cx]
    field_simp
  rw [e]
  exact (show Tor _ from Lf.rowPhase_torsion x).div (show Tor _ from Lf.rowPhase_torsion rx)

include hL in
/-- A described number whose value is a root of unity of the palette has value with `(ordL c /
    2)`-th power one. -/
theorem val_pow_half (a : NumC) (ht : Tor (NumC.val (envOf L) a)) :
    NumC.val (envOf L) a ^ (ordL c / 2) = 1 :=
  pow_half_ordL hL (val_mem_genField L a) ht

/-- The period `ordL c` is twice its half. -/
theorem ordL_eqAt (c : SheetCode) : ordLAt pf c = 2 * (ordLAt pf c / 2) := by
  have := (ordLAt_even_one_lt pf c).1
  omega

/-- `ordL_eqAt` at the period of the procedure. -/
theorem ordL_eq (c : SheetCode) : ordL c = 2 * (ordL c / 2) :=
  ordL_eqAt codePeriod (c := c)

include Lf hL hr hc he in
/-- Every phase number code is defined. -/
theorem good_alphaN (x : Fin q) : NumC.Good (envOf L) (alphaN c x) := by
  obtain ⟨hx, -⟩ := clsN_spec Lf hL hr hc he x
  have h0 : 0 < nCls c := lt_of_le_of_lt (Nat.zero_le _) hx
  refine NumC.good_mul _ (he x (repF hr h0)).1 (NumC.good_inv _ ?_)
  rw [show (c.entry (rep c (clsN c x)) (rep c 0)) = c.entry (repF hr hx) (repF hr h0) from rfl,
    entry_val he]
  exact D_ne Lf _ _

/-- The rows of a class of the code. -/
def filt (c : SheetCode) (C : ℕ) : List ℕ := (List.range c.rows).filter fun x => twinB c x (rep c C)

include Lf hL hr hc he in
/-- **The class moment computed from the code** at the exponent `a` is the sum of the powers of the `a`-th powers of
the phases of its rows. -/
theorem momN_val (a n C : ℕ) : NumC.Good (envOf L) (momN c a n C) ∧
    NumC.val (envOf L) (momN c a n C) =
      ((filt c C).map fun x => (NumC.val (envOf L) (alphaN c x) ^ a) ^ n).sum := by
  have hg : ∀ u ∈ (filt c C).map (fun x => NumC.npow (NumC.npow (alphaN c x) a) n), NumC.Good (envOf L) u := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    have hxq : x < q := hr ▸ List.mem_range.mp (List.mem_filter.mp hx).1
    exact NumC.good_npow _ (NumC.good_npow _ (good_alphaN Lf hL hr hc he ⟨x, hxq⟩) a) n
  obtain ⟨g, v⟩ := sumC_spec (envOf L) _ hg
  refine ⟨g, ?_⟩
  rw [momN, ← filt, v, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp [NumC.val_npow]

/-- An exponent divisible by `2 l` gives the halved exponent as a multiple of `l`. -/
theorem exp_half {n d' l₂ : ℕ} (h : (n + d') % (2 * l₂) = 0) :
    ∃ t, (n + 1) / 2 + d' / 2 = l₂ * t ∧ n + d' = 2 * l₂ * t := by
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
  refine ⟨t, ?_, ht⟩
  have : n + d' = 2 * (l₂ * t) := by rw [ht]; ring
  omega

include hL hr he in
/-- **The test of a period on the code gives the equations of the period** on the entries of the lift:
`D(x, y)^l = D(0, 0)^l` and `D(x, x)^(l/2) = D(0, 0)^(l/2)`. -/
theorem periodB_eqs (h0 : 0 < q) {l : ℕ} (hT : periodB c l = true) :
    (∀ x y : Fin q, D x y ^ l = D ⟨0, h0⟩ ⟨0, h0⟩ ^ l) ∧ ∀ x : Fin q, D x x ^ (l / 2) = D ⟨0, h0⟩ ⟨0, h0⟩ ^ (l / 2) := by
  let x₀ : Fin q := ⟨0, h0⟩
  have hg : ∀ (x y : Fin q) (k : ℕ), NumC.Good (envOf L) (NumC.npow (c.entry x y) k) :=
    fun x y k => NumC.good_npow _ (he x y).1 k
  rw [periodB, Spec.decideAt_iff hL] at hT
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · have := (holds_eqAtoms _ (hg x y l) (hg x₀ x₀ l)).1 fun t ht => hT t
      (List.mem_flatMap.2 ⟨x.1, List.mem_range.2 (hr ▸ x.2),
        List.mem_append_right _ (List.mem_flatMap.2 ⟨y.1, List.mem_range.2 (hr ▸ y.2), ht⟩)⟩)
    rw [NumC.val_npow, NumC.val_npow, ← (he x y).2, ← (he x₀ x₀).2] at this
    exact this
  · have := (holds_eqAtoms _ (hg x x (l / 2)) (hg x₀ x₀ (l / 2))).1 fun t ht => hT t
      (List.mem_flatMap.2 ⟨x.1, List.mem_range.2 (hr ▸ x.2), List.mem_append_left _ ht⟩)
    rw [NumC.val_npow, NumC.val_npow, ← (he x x).2, ← (he x₀ x₀).2] at this
    exact this

include Lf hL hr hc he hcl hph in
/-- **The phases read from the code are `l`-th roots of unity** at the period of `pf`. -/
theorem alpha_pow_ordLAt (x : Fin q) : NumC.val (envOf L) (alphaN c x) ^ ordLAt pf c = 1 := by
  rcases ordLAt_cases pf c with h | h
  · obtain ⟨hx, -⟩ := clsN_spec Lf hL hr hc he x
    have h0 : 0 < nCls c := lt_of_le_of_lt (Nat.zero_le _) hx
    set r0 := repF hr h0
    set rx := repF hr hx
    obtain ⟨E1, -⟩ := periodB_eqs hL hr he (lt_of_le_of_lt (Nat.zero_le _) r0.isLt) h
    have v : NumC.val (envOf L) (alphaN c x) = D x r0 / D rx r0 := by
      simp only [alphaN, NumC.val_mul, NumC.val_inv]
      rw [div_eq_mul_inv, ← entry_val he x r0, ← entry_val he rx r0]; rfl
    rw [v, div_pow, E1 x r0, E1 rx r0, div_self (pow_ne_zero _ (D_ne Lf _ _))]
  · rw [h, ordL_eq c, pow_mul', val_pow_half (c := c) hL _ (alpha_tor Lf hL hr hc he hcl hph x), one_pow]

include he in
/-- The core read from the code as a ratio of entries of the lift. -/
theorem val_hN_eq {C C' : ℕ} (h0 : 0 < nCls c) (hC : C < nCls c) (hC' : C' < nCls c) :
    NumC.val (envOf L) (hN c C C') = D (repF hr hC) (repF hr hC') / D (repF hr h0) (repF hr h0) := by
  simp only [hN, NumC.val_mul, NumC.val_inv, c0N]
  rw [div_eq_mul_inv, ← entry_val he (repF hr hC) (repF hr hC'), ← entry_val he (repF hr h0) (repF hr h0)]; rfl

include Lf hL hr he hcl hph in
/-- **The core read from the code is an `l`-th root of unity** at the period of `pf`. -/
theorem hN_pow_ordLAt {C C' : ℕ} (hC : C < nCls c) (hC' : C' < nCls c) :
    NumC.val (envOf L) (hN c C C') ^ ordLAt pf c = 1 := by
  rcases ordLAt_cases pf c with h | h
  · have h0 : 0 < nCls c := lt_of_le_of_lt (Nat.zero_le _) hC
    obtain ⟨E1, -⟩ := periodB_eqs hL hr he (lt_of_le_of_lt (Nat.zero_le _) (repF hr h0).isLt) h
    rw [val_hN_eq hr he h0 hC hC', div_pow, E1 (repF hr hC) (repF hr hC'), E1 (repF hr h0) (repF hr h0),
      div_self (pow_ne_zero _ (D_ne Lf _ _))]
  · rw [h, ordL_eq c, pow_mul', val_pow_half (c := c) hL _ (hN_tor Lf hr he hcl hph hC hC'), one_pow]

include Lf hL hr he hcl hph in
/-- **The diagonal of the core read from the code has `l / 2`-th power one** at the period of `pf`. -/
theorem hN_pow_halfAt {C : ℕ} (hC : C < nCls c) : NumC.val (envOf L) (hN c C C) ^ (ordLAt pf c / 2) = 1 := by
  rcases ordLAt_cases pf c with h | h
  · have h0 : 0 < nCls c := lt_of_le_of_lt (Nat.zero_le _) hC
    obtain ⟨-, E2⟩ := periodB_eqs hL hr he (lt_of_le_of_lt (Nat.zero_le _) (repF hr h0).isLt) h
    rw [val_hN_eq hr he h0 hC hC, div_pow, E2 (repF hr hC), E2 (repF hr h0),
      div_self (pow_ne_zero _ (D_ne Lf _ _))]
  · rw [h]
    exact val_pow_half (c := c) hL _ (hN_tor Lf hr he hcl hph hC hC)

include Lf hL hr hc he hcl hph in
/-- **Conjugate class moments**: `conj W_C(n) = W_C(d')` at every exponent `a` when `n + d' ≡ 0 (mod l)`. -/
theorem star_momNAt {n d' : ℕ} (hn : (n + d') % ordLAt pf c = 0) (a C : ℕ) :
    star (NumC.val (envOf L) (momN c a n C)) = NumC.val (envOf L) (momN c a d' C) := by
  rw [(momN_val Lf hL hr hc he a n C).2, (momN_val Lf hL hr hc he a d' C).2]
  rw [ordL_eqAt pf c] at hn
  obtain ⟨t, -, ht⟩ := exp_half hn
  rw [show star (((filt c C).map fun x => (NumC.val (envOf L) (alphaN c x) ^ a) ^ n).sum) =
      ((filt c C).map fun x => star ((NumC.val (envOf L) (alphaN c x) ^ a) ^ n)).sum from by
    rw [show star (((filt c C).map fun x => (NumC.val (envOf L) (alphaN c x) ^ a) ^ n).sum) =
        starRingEnd ℂ (((filt c C).map fun x => (NumC.val (envOf L) (alphaN c x) ^ a) ^ n).sum) from rfl,
      map_list_sum, List.map_map]
    rfl]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  have hxq : x < q := hr ▸ List.mem_range.mp (List.mem_filter.mp hx).1
  have ha1 := alpha_tor Lf hL hr hc he hcl hph ⟨x, hxq⟩
  have hp1 := alpha_pow_ordLAt pf Lf hL hr hc he hcl hph ⟨x, hxq⟩
  set z := NumC.val (envOf L) (alphaN c x)
  have ha : Tor (z ^ a) := by
    obtain ⟨m, hm, hzm⟩ := ha1
    exact ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul, hzm, one_pow]⟩
  have hp : (z ^ a) ^ ordLAt pf c = 1 := by rw [← pow_mul, mul_comm, pow_mul, hp1, one_pow]
  have hnd : (z ^ a) ^ n * (z ^ a) ^ d' = 1 := by
    rw [← pow_add, ht, ← ordL_eqAt pf c, pow_mul, hp, one_pow]
  rw [star_pow, ha.star_eq_inv, inv_pow]
  exact inv_eq_of_mul_eq_one_right hnd

include Lf hL hr he hcl hph in
/-- Every class mark raised to a multiple of `l/2` is one. -/
theorem conjH_powAt {C : ℕ} (hC : C < nCls c) (a t : ℕ) :
    NumC.val (envOf L) (mN c a C) ^ (ordLAt pf c / 2 * t) = 1 := by
  have hp := hN_pow_halfAt pf Lf hL hr he hcl hph hC
  rw [mN, NumC.val_conj, NumC.val_npow, ← map_pow, ← pow_mul, mul_comm a, pow_mul, pow_mul, hp, one_pow,
    one_pow, map_one]

include Lf hL hr hc he hcl hph in
/-- **The spider identity at one class** at every exponent `a`: the products merging `d'` odd legs carry
`m_C^⌊d'/2⌋`, and with the conjugate of the gauged weight of index `n ≡ -d' (mod l)` they give the class moment
`W_C(d')`. -/
theorem spider_classAt {C : ℕ} (hC : C < nCls c) {n d' : ℕ} (hn : (n + d') % ordLAt pf c = 0) (a : ℕ) :
    NumC.val (envOf L) (mN c a C) ^ (d' / 2) * star (NumC.val (envOf L) (wN c a n C)) =
      NumC.val (envOf L) (momN c a d' C) := by
  rw [← star_momNAt pf Lf hL hr hc he hcl hph hn a C]
  have hn' := hn
  rw [ordL_eqAt pf c] at hn'
  obtain ⟨t, ht, -⟩ := exp_half hn'
  have e : star (NumC.val (envOf L) (wN c a n C)) =
      NumC.val (envOf L) (mN c a C) ^ ((n + 1) / 2) * star (NumC.val (envOf L) (momN c a n C)) := by
    simp only [wN, mN, NumC.val_mul, NumC.val_npow, NumC.val_conj, star_mul', star_pow, map_pow]
    rfl
  rw [e, ← mul_assoc, ← pow_add, show d' / 2 + (n + 1) / 2 = ordLAt pf c / 2 * t by omega,
    conjH_powAt pf Lf hL hr he hcl hph hC, one_mul]

include Lf hL hr hc he hcl hph in
/-- **The spider identity of the replica** (for Theorem 43.4), at digit exponents `e`: at every replicated
colour, `m^⌊d'/2⌋ · conj w_n = Π_t W_{c_t}(d')` (the moment of digit `t` at the exponent `e t`) for
`n ≡ -d' (mod l)`. -/
theorem spider_repAt {d : ℕ} (e : Fin d → ℕ) {n d' : ℕ} (hn : (n + d') % ordLAt pf c = 0) (col : Fin d → Fin (nCls c)) :
    (repData fun t => valData c (envOf L) (e t)).m col ^ (d' / 2) *
        star ((repData fun t => valData c (envOf L) (e t)).w n col) =
      ∏ t, NumC.val (envOf L) (momN c (e t) d' (col t)) := by
  simp only [repData, valData, ← Finset.prod_pow]
  rw [show star (∏ t, NumC.val (envOf L) (wN c (e t) n (col t))) =
      ∏ t, star (NumC.val (envOf L) (wN c (e t) n (col t))) from map_prod (starRingEnd ℂ) _ _,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun t _ => spider_classAt pf Lf hL hr hc he hcl hph (col t).isLt hn (e t)

include Lf hL hr he hcl hph in
/-- **At a mark of degree `h ≡ 0 (mod l)`** the products merging its legs carry the factor one, at digit exponents
`e`. -/
theorem mark_repAt {d : ℕ} (e : Fin d → ℕ) {h : ℕ} (hh : h % ordLAt pf c = 0) (col : Fin d → Fin (nCls c)) :
    (repData fun t => valData c (envOf L) (e t)).m col ^ (h / 2) = 1 := by
  have hn : (0 + h) % ordLAt pf c = 0 := by simpa using hh
  rw [ordL_eqAt pf c] at hn
  obtain ⟨t, ht, -⟩ := exp_half hn
  simp only [repData, valData, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [show h / 2 = ordLAt pf c / 2 * t by omega]
  exact conjH_powAt pf Lf hL hr he hcl hph (col i).isLt (e i) t

include Lf hr he hcl hph in
/-- The replicated edge has unimodular diagonal (the cup of the odd sort is unitary), at digit exponents `e`. -/
theorem H_unit_rep {d : ℕ} (e : Fin d → ℕ) (col : Fin d → Fin (nCls c)) :
    star ((repData fun t => valData c (envOf L) (e t)).H col col) *
      (repData fun t => valData c (envOf L) (e t)).H col col = 1 := by
  simp only [repData, valData, NumC.val_npow]
  rw [show star (∏ t, NumC.val (envOf L) (hN c (col t) (col t)) ^ e t) =
      ∏ t, star (NumC.val (envOf L) (hN c (col t) (col t)) ^ e t) from map_prod (starRingEnd ℂ) _ _,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [star_pow, ← mul_pow, (hN_tor Lf hr he hcl hph (col i).isLt (col i).isLt).star_mul_self, one_pow]

end Values

end SymPlGH.Decision.Compile.Bal.OrdPal
