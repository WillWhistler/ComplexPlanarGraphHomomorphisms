module

public import SymPlGH.Decision.RealTest.MPoly

/-!
# Branching computations on sign conditions

Section 45: all divisions, degree branches
and signs reduce to polynomial tests on the remaining variables by
retaining the nonzero denominators.  A computation that tests signs of
polynomials in the remaining variables is represented by the list of its
branches: each branch records the sign conditions it assumed and its result.

* `Br α` is the list of branches; `Br.bind` runs a computation in every branch
  and conjoins the conditions; `Br.query p` branches on the sign of `p`.
* `Br.Sim y m P` says: at the point `y` every branch whose conditions hold
  has a result satisfying `P`, and some branch's conditions hold.  It is the
  correctness notion of every parametric routine: the branch selected by `y`
  computes what the one-variable algorithm computes at the coefficients
  evaluated at `y`.
* Coefficient lists of fractions (`List Frac`) with their values
  `sh y l = l.map (Frac.ev y)` ("shadows"): sum, scalar multiple, product,
  derivative, leading entry, powers; each shadow is the list operation of
  `RealTest/ListPoly` on the shadows.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Polynomial

/-- Allowed signs: negative, zero, positive. -/
abbrev Cond := Bool × Bool × Bool

/-- Whether a sign `s ∈ {-1, 0, 1}` is allowed. -/
def Cond.holds (c : Cond) (s : ℤ) : Bool :=
  if s < 0 then c.1 else if s = 0 then c.2.1 else c.2.2

/-- The complementary condition. -/
def Cond.compl (c : Cond) : Cond := (!c.1, !c.2.1, !c.2.2)

/-- The complement of a sign condition holds exactly when the condition fails. -/
theorem Cond.holds_compl (c : Cond) (s : ℤ) : c.compl.holds s = !c.holds s := by
  unfold holds compl; split_ifs <;> rfl

/-- A sign condition on a polynomial. -/
abbrev Atom := MPoly × Cond

/-- The sign of a real number as an integer. -/
noncomputable def sgn (x : ℝ) : ℤ := ((SignType.sign x : SignType) : ℤ)

/-- An atom holds at `y`. -/
def Atom.Holds (y : ℕ → ℝ) (a : Atom) : Prop := a.2.holds (sgn (MPoly.eval y a.1)) = true

/-- A conjunction of atoms holds at `y`. -/
def Conj.Holds (y : ℕ → ℝ) (l : List Atom) : Prop := ∀ a ∈ l, Atom.Holds y a

/-- The empty conjunction holds. -/
@[simp] theorem Conj.holds_nil (y : ℕ → ℝ) : Conj.Holds y [] := by simp [Conj.Holds]

/-- A concatenated conjunction holds exactly when both parts hold. -/
theorem Conj.holds_append {y : ℕ → ℝ} {l m : List Atom} :
    Conj.Holds y (l ++ m) ↔ Conj.Holds y l ∧ Conj.Holds y m := by
  simp only [Conj.Holds, List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

/-- A branching computation: its branches with their conditions and results. -/
abbrev Br (α : Type) := List (List Atom × α)

namespace Br

variable {α β γ : Type}

/-- No branching. -/
def pure (a : α) : Br α := [([], a)]

/-- Sequencing. -/
def bind (m : Br α) (f : α → Br β) : Br β :=
  m.flatMap fun b => (f b.2).map fun c => (b.1 ++ c.1, c.2)

/-- Apply a function to every result. -/
def map (f : α → β) (m : Br α) : Br β := List.map (fun b => (b.1, f b.2)) m

/-- Branch on the sign of `p`: results `-1`, `0`, `1`. -/
def query (p : MPoly) : Br ℤ :=
  [([(p, (true, false, false))], -1), ([(p, (false, true, false))], 0),
    ([(p, (false, false, true))], 1)]

/-- Correctness at a point. -/
def Sim (y : ℕ → ℝ) (m : Br α) (P : α → Prop) : Prop :=
  (∀ b ∈ m, Conj.Holds y b.1 → P b.2) ∧ ∃ b ∈ m, Conj.Holds y b.1

variable {y : ℕ → ℝ}

/-- A pure value satisfying `P` simulates `P`. -/
theorem sim_pure {P : α → Prop} {a : α} (h : P a) : Sim y (pure a) P :=
  ⟨by simp [pure, h], ⟨([], a), by simp [pure]⟩⟩

/-- Simulation is compatible with binding. -/
theorem sim_bind {m : Br α} {f : α → Br β} {Q : α → Prop} {P : β → Prop}
    (hm : Sim y m Q) (hf : ∀ a, Q a → Sim y (f a) P) : Sim y (bind m f) P := by
  refine ⟨?_, ?_⟩
  · intro c hc hcond
    simp only [bind, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨b, hb, c', hc', rfl⟩ := hc
    rw [Conj.holds_append] at hcond
    exact (hf _ (hm.1 b hb hcond.1)).1 c' hc' hcond.2
  · obtain ⟨b, hb, hcond⟩ := hm.2
    obtain ⟨c, hc, hcond'⟩ := (hf _ (hm.1 b hb hcond)).2
    exact ⟨(b.1 ++ c.1, c.2), List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨c, hc, rfl⟩⟩,
      Conj.holds_append.2 ⟨hcond, hcond'⟩⟩

/-- Simulation is monotone in the predicate. -/
theorem sim_mono {m : Br α} {P Q : α → Prop} (h : Sim y m P) (hPQ : ∀ a, P a → Q a) :
    Sim y m Q := ⟨fun b hb hc => hPQ _ (h.1 b hb hc), h.2⟩

/-- Simulation passes through `map`. -/
theorem sim_map {m : Br α} {f : α → β} {P : β → Prop} (h : Sim y m fun a => P (f a)) :
    Sim y (map f m) P := by
  refine ⟨?_, ?_⟩
  · intro c hc hcond
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    exact h.1 b hb hcond
  · obtain ⟨b, hb, hcond⟩ := h.2
    exact ⟨(b.1, f b.2), List.mem_map.2 ⟨b, hb, rfl⟩, hcond⟩

/-- A sign query computes the sign of the polynomial. -/
theorem sim_query (p : MPoly) : Sim y (query p) fun s => s = sgn (MPoly.eval y p) := by
  have hs : sgn (MPoly.eval y p) = -1 ∨ sgn (MPoly.eval y p) = 0 ∨
      sgn (MPoly.eval y p) = 1 := by
    unfold sgn
    rcases SignType.sign (MPoly.eval y p) with _ | _ | _ <;> simp
  refine ⟨?_, ?_⟩
  · intro b hb hc
    simp only [query, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;>
      · have := hc _ (List.mem_singleton_self _)
        simp only [Atom.Holds, Cond.holds] at this
        rcases hs with h | h | h <;> simp_all
  · rcases hs with h | h | h
    · exact ⟨([(p, (true, false, false))], -1), by simp [query],
        by simp [Conj.Holds, Atom.Holds, Cond.holds, h]⟩
    · exact ⟨([(p, (false, true, false))], 0), by simp [query],
        by simp [Conj.Holds, Atom.Holds, Cond.holds, h]⟩
    · exact ⟨([(p, (false, false, true))], 1), by simp [query],
        by simp [Conj.Holds, Atom.Holds, Cond.holds, h]⟩

/-- A computation for every entry of a list, collecting the results. -/
def mapM (f : α → Br β) (l : List α) : Br (List β) :=
  l.foldr (fun a acc => bind acc fun bs => bind (f a) fun b => pure (b :: bs)) (pure [])

/-- Mapping a simulated function over a list simulates mapping its value. -/
theorem sim_mapM {f : α → Br β} {g : α → β} (l : List α)
    (h : ∀ a ∈ l, Sim y (f a) fun b => b = g a) : Sim y (mapM f l) fun bs => bs = l.map g := by
  induction l with
  | nil => exact sim_pure rfl
  | cons a l ih =>
    show Sim y (bind (mapM f l) fun bs => bind (f a) fun b => pure (b :: bs)) _
    refine sim_bind (ih fun a' ha' => h a' (by simp [ha'])) fun bs hbs =>
      sim_bind (h a (by simp)) fun b hb => sim_pure ?_
    simp [hb, hbs]

/-- Iterate a step `n` times. -/
def iter (n : ℕ) (step : ℕ → α → Br α) (init : α) : Br α :=
  Nat.rec (motive := fun _ => Br α) (pure init) (fun i acc => bind acc (step i)) n

/-- An invariant preserved by every simulated step holds after `n` steps. -/
theorem sim_iter {I : ℕ → α → Prop} {step : ℕ → α → Br α} {init : α} (n : ℕ)
    (h0 : I 0 init) (hs : ∀ i s, I i s → Sim y (step i s) (I (i + 1))) :
    Sim y (iter n step init) (I n) := by
  induction n with
  | zero => exact sim_pure h0
  | succ n ih => exact sim_bind ih (hs n)

end Br

namespace Frac

variable {y : ℕ → ℝ}

/-- The sign of a fraction. -/
def signB (a : Frac) : Br ℤ := Br.query (MPoly.mul a.1 a.2)

/-- The sign branch of a well-defined fraction simulates its sign. -/
theorem sim_signB {a : Frac} (ha : Good y a) : Br.Sim y (signB a) fun s => s = sgn (ev y a) := by
  refine Br.sim_mono (Br.sim_query _) fun s hs => ?_
  rw [hs, MPoly.eval_mul, sgn, sgn, sign_ev ha]

/-- Whether a fraction vanishes. -/
def isZeroB (a : Frac) : Br Bool := Br.map (fun s => s == 0) (Br.query a.1)

/-- The zero branch of a well-defined fraction simulates the zero test. -/
theorem sim_isZeroB {a : Frac} (ha : Good y a) :
    Br.Sim y (isZeroB a) fun b => b = decide (ev y a = 0) := by
  refine Br.sim_map (Br.sim_mono (Br.sim_query _) fun s hs => ?_)
  subst hs
  have key : (ev y a = 0) ↔ MPoly.eval y a.1 = 0 := ev_eq_zero_iff ha
  rcases lt_trichotomy (MPoly.eval y a.1) 0 with h | h | h
  · have : ¬ ev y a = 0 := fun h' => h.ne (key.1 h')
    simp [sgn, sign_neg h, this]
  · have : ev y a = 0 := key.2 h
    simp [sgn, h, this]
  · have : ¬ ev y a = 0 := fun h' => h.ne' (key.1 h')
    simp [sgn, sign_pos h, this]

end Frac

/-! ### Coefficient lists of fractions -/

section Lists

open Frac

variable {R : Type*} [Field R] {y : ℕ → R}

/-- The values of a coefficient list. -/
def sh (y : ℕ → R) (l : List Frac) : List R := l.map (ev y)

/-- All entries are good. -/
def LGood (y : ℕ → R) (l : List Frac) : Prop := ∀ c ∈ l, Good y c

/-- The value list of the empty list is empty. -/
@[simp] theorem sh_nil : sh y [] = [] := rfl
/-- The value list of `c :: l` is the value of `c` followed by the value list of `l`. -/
@[simp] theorem sh_cons (c : Frac) (l : List Frac) : sh y (c :: l) = ev y c :: sh y l := rfl
/-- The value list of a concatenation is the concatenation of the value lists. -/
@[simp] theorem sh_append (l m : List Frac) : sh y (l ++ m) = sh y l ++ sh y m := by
  simp [sh]
/-- The value list has the length of the list. -/
@[simp] theorem length_sh (l : List Frac) : (sh y l).length = l.length := by simp [sh]

/-- The lookup in the value list is the value of the lookup. -/
theorem getD_sh (l : List Frac) (i : ℕ) : (sh y l).getD i 0 = ev y (l.getD i zero) := by
  simp only [sh, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

/-- The empty list of fractions is well defined. -/
@[simp] theorem lgood_nil : LGood y [] := by simp [LGood]

/-- `c :: l` is well defined exactly when `c` and `l` are. -/
theorem lgood_cons {c : Frac} {l : List Frac} : LGood y (c :: l) ↔ Good y c ∧ LGood y l := by
  simp [LGood]

/-- A concatenation is well defined exactly when both parts are. -/
theorem lgood_append {l m : List Frac} : LGood y (l ++ m) ↔ LGood y l ∧ LGood y m := by
  simp only [LGood, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

/-- Every lookup in a well-defined list is well defined. -/
theorem LGood.getD {l : List Frac} (h : LGood y l) (i : ℕ) : Good y (l.getD i zero) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some c => exact h c (List.mem_of_getElem? hi)

/-- A list of zeros is well defined. -/
theorem lgood_replicate (k : ℕ) : LGood y (List.replicate k zero) := by
  intro c hc; rw [(List.mem_replicate.1 hc).2]; exact good_zero y

/-- The value list of a list of zero fractions is a list of zeros. -/
@[simp] theorem sh_replicate (k : ℕ) : sh y (List.replicate k zero) = List.replicate k 0 := by
  simp [sh]

/-- Dropping the last entry keeps a list well defined. -/
theorem LGood.dropLast {l : List Frac} (h : LGood y l) : LGood y l.dropLast :=
  fun c hc => h c (List.mem_of_mem_dropLast hc)

/-- Dropping the last entry commutes with taking values. -/
@[simp] theorem sh_dropLast (l : List Frac) : sh y l.dropLast = (sh y l).dropLast := by
  simp [sh, List.map_dropLast]

/-- Sum of coefficient lists. -/
def addLF (l m : List Frac) : List Frac :=
  (List.range (max l.length m.length)).map fun i => add (l.getD i zero) (m.getD i zero)

/-- Adding coefficient lists of well-defined fractions is well defined and adds the values. -/
theorem addLF_spec {l m : List Frac} (hl : LGood y l) (hm : LGood y m) :
    LGood y (addLF l m) ∧ sh y (addLF l m) = addL (sh y l) (sh y m) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [addLF, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    exact (hl.getD i).add (hm.getD i)
  · apply List.ext_getElem
    · simp [addLF, length_addL]
    · intro i h1 h2
      have hi : i < max l.length m.length := by simpa [addLF] using h1
      rw [← List.getD_eq_getElem _ 0 h2, getD_addL, getD_sh, getD_sh]
      simp only [sh, addLF, List.getElem_map, List.getElem_range]
      exact ev_add (hl.getD i) (hm.getD i)

/-- Scalar multiple. -/
def smulLF (c : Frac) (l : List Frac) : List Frac := l.map (mul c)

/-- Scaling a coefficient list multiplies each entry. -/
theorem smulL_eq_map {K : Type*} [Field K] (c : K) (l : List K) : smulL c l = l.map (c * ·) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [smulL, ih]

/-- Scaling a well-defined coefficient list by a well-defined fraction is well defined and scales
    the values. -/
theorem smulLF_spec {c : Frac} {l : List Frac} (hc : Good y c) (hl : LGood y l) :
    LGood y (smulLF c l) ∧ sh y (smulLF c l) = smulL (ev y c) (sh y l) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    simp only [smulLF, List.mem_map] at hd
    obtain ⟨e, he, rfl⟩ := hd
    exact hc.mul (hl e he)
  · simp [smulLF, sh, smulL_eq_map, ev_mul]

/-- Difference. -/
def subLF (l m : List Frac) : List Frac := addLF l (smulLF (ofInt (-1)) m)

/-- Subtracting coefficient lists of well-defined fractions is well defined and subtracts the
    values. -/
theorem subLF_spec {l m : List Frac} (hl : LGood y l) (hm : LGood y m) :
    LGood y (subLF l m) ∧ sh y (subLF l m) = subL (sh y l) (sh y m) := by
  obtain ⟨g1, s1⟩ := smulLF_spec (good_ofInt y (-1)) hm
  obtain ⟨g2, s2⟩ := addLF_spec hl g1
  refine ⟨g2, ?_⟩
  rw [subLF, s2, s1, subL]
  simp

/-- Product. -/
def mulLF (l m : List Frac) : List Frac :=
  l.foldr (fun a acc => addLF (smulLF a m) (zero :: acc)) []

/-- Multiplying coefficient lists of well-defined fractions is well defined and multiplies the
    values. -/
theorem mulLF_spec {l m : List Frac} (hl : LGood y l) (hm : LGood y m) :
    LGood y (mulLF l m) ∧ sh y (mulLF l m) = mulL (sh y l) (sh y m) := by
  induction l with
  | nil => simp [mulLF, mulL]
  | cons a l ih =>
    rw [lgood_cons] at hl
    obtain ⟨g1, s1⟩ := ih hl.2
    obtain ⟨g2, s2⟩ := smulLF_spec hl.1 hm
    have g3 : LGood y (zero :: mulLF l m) := lgood_cons.2 ⟨good_zero y, g1⟩
    obtain ⟨g4, s4⟩ := addLF_spec g2 g3
    refine ⟨g4, ?_⟩
    change sh y (addLF (smulLF a m) (zero :: mulLF l m)) = _
    rw [s4, s2, sh_cons, s1, ev_zero]
    rfl

/-- Derivative by coefficients. -/
def derivLF (l : List Frac) : List Frac :=
  (List.range (l.length - 1)).map fun i => mul (ofInt ((i + 1 : ℕ) : ℤ)) (l.getD (i + 1) zero)

/-- The derivative of a well-defined coefficient list is well defined and represents the
    derivative. -/
theorem derivLF_spec {l : List Frac} (hl : LGood y l) :
    LGood y (derivLF l) ∧ toPoly (sh y (derivLF l)) = derivative (toPoly (sh y l)) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [derivLF, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    exact (good_ofInt y _).mul (hl.getD _)
  · ext i
    rw [coeff_derivative, coeff_toPoly, coeff_toPoly, getD_sh, getD_sh]
    by_cases hi : i < l.length - 1
    · simp only [derivLF, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some, ev_mul, ev_ofInt]
      push_cast; ring
    · rw [List.getD_eq_default _ _ (by simp [derivLF]; omega),
        List.getD_eq_default _ _ (by omega)]
      simp

/-- The last entry. -/
def leadLF (l : List Frac) : Frac := l.getD (l.length - 1) zero

/-- The value of the leading fraction is the leading value. -/
theorem ev_leadLF (l : List Frac) : ev y (leadLF l) = leadL (sh y l) := by
  rw [leadL, getD_sh, length_sh]; rfl

/-- The leading fraction of a well-defined list is well defined. -/
theorem LGood.lead {l : List Frac} (h : LGood y l) : Good y (leadLF l) := h.getD _

/-- `X ^ k`. -/
def xpowLF (k : ℕ) : List Frac := List.replicate k zero ++ [one]

/-- The coefficient list of `X^k` is well defined with values `X^k`. -/
theorem xpowLF_spec (k : ℕ) : LGood y (xpowLF k) ∧ sh y (xpowLF k) = xpowL k := by
  refine ⟨lgood_append.2 ⟨lgood_replicate k, by simp [LGood]⟩, ?_⟩
  simp [xpowLF, xpowL]

/-- Product of a list of coefficient lists. -/
def prodLF (F : List (List Frac)) : List Frac := F.foldr mulLF [one]

/-- A product of well-defined coefficient lists is well defined with the product of the values. -/
theorem prodLF_spec {F : List (List Frac)} (hF : ∀ p ∈ F, LGood y p) :
    LGood y (prodLF F) ∧ sh y (prodLF F) = prodL (F.map (sh y)) := by
  induction F with
  | nil => simp [prodLF, prodL, LGood]
  | cons p F ih =>
    obtain ⟨g1, s1⟩ := ih fun q hq => hF q (by simp [hq])
    obtain ⟨g2, s2⟩ := mulLF_spec (hF p (by simp)) g1
    refine ⟨g2, ?_⟩
    change sh y (mulLF p (prodLF F)) = _
    rw [s2, s1]; rfl

/-- `p ^ e`. -/
def powLF (p : List Frac) (e : ℕ) : List Frac :=
  Nat.rec (motive := fun _ => List Frac) [one] (fun _ acc => mulLF p acc) e

/-- A power of a well-defined coefficient list is well defined and represents the power. -/
theorem powLF_spec {p : List Frac} (hp : LGood y p) (e : ℕ) :
    LGood y (powLF p e) ∧ toPoly (sh y (powLF p e)) = toPoly (sh y p) ^ e := by
  induction e with
  | zero => simp [powLF, LGood]
  | succ e ih =>
    obtain ⟨g, s⟩ := mulLF_spec hp ih.1
    refine ⟨g, ?_⟩
    change toPoly (sh y (mulLF p (powLF p e))) = _
    rw [s, toPoly_mulL, ih.2, pow_succ, mul_comm]

end Lists

end SymPlGH.Decision.RealTest
