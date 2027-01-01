module

public import SymPlGH.Decision.RealTest.Eliminate
public import Mathlib.Data.List.Sections

/-!
# First-order formulas over the reals and quantifier elimination

Section 45: a finite first-order formula on real numbers with real algebraic constants, polynomial equalities
and inequalities is decidable, universal quantifiers following by negation.

* `RFormula`: atoms (an integer polynomial with a set of allowed signs),
  Boolean connectives and both quantifiers, with de Bruijn variables: the
  quantifier binds variable `0` and shifts the others (`RFormula.Holds`).
  Rational coefficients enter after clearing positive denominators, and an
  algebraic parameter as a bound variable with its polynomial and isolating
  interval.
* `DNF`: lists of conjunctions of atoms; `dnfAnd`, `dnfNot` (by `sections`).
* `elimConj`: one existential elimination on a conjunction, from the
  parametric sign test (`elimConj_holds`).
* `qe`: quantifier elimination by induction (`qe_holds`).
* `Token`, `qeTokens`: the same on the postfix code of a formula (a list of
  first-order tokens), with the semantics `tokenSem`; `decideTokens` decides
  the truth of a code at the zero environment (`decideTokens_iff`), and
  `RFormula.code` maps a formula to its code (`tokenSem_code`).
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Polynomial Frac

/-- Formulas over ordered rings with integer coefficients. -/
inductive RFormula where
  | atom (p : MPoly) (c : Cond)
  | tt
  | ff
  | and (φ ψ : RFormula)
  | or (φ ψ : RFormula)
  | not (φ : RFormula)
  | ex (φ : RFormula)
  | all (φ : RFormula)

namespace RFormula

/-- Truth at an environment. -/
def Holds : RFormula → (ℕ → ℝ) → Prop
  | atom p c, y => Atom.Holds y (p, c)
  | tt, _ => True
  | ff, _ => False
  | and φ ψ, y => φ.Holds y ∧ ψ.Holds y
  | or φ ψ, y => φ.Holds y ∨ ψ.Holds y
  | not φ, y => ¬ φ.Holds y
  | ex φ, y => ∃ x : ℝ, φ.Holds (scons x y)
  | all φ, y => ∀ x : ℝ, φ.Holds (scons x y)

end RFormula

/-- Disjunctive normal form. -/
abbrev DNF := List (List Atom)

/-- Truth of a disjunctive normal form. -/
def DNF.Holds (y : ℕ → ℝ) (D : DNF) : Prop := ∃ c ∈ D, Conj.Holds y c

/-- Conjunction. -/
def dnfAnd (D E : DNF) : DNF := D.flatMap fun c => E.map fun d => c ++ d

/-- Negation of an atom. -/
def negAtom (a : Atom) : Atom := (a.1, a.2.compl)

/-- Negation: one negated atom from every conjunction. -/
def dnfNot (D : DNF) : DNF := (D.map fun c => c.map negAtom).sections

section DNF

variable {y : ℕ → ℝ}

/-- The conjunction of two disjunctive normal forms holds exactly when both hold. -/
theorem holds_dnfAnd (D E : DNF) : DNF.Holds y (dnfAnd D E) ↔ DNF.Holds y D ∧ DNF.Holds y E := by
  simp only [DNF.Holds, dnfAnd, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, d, hd, rfl⟩, h⟩
    rw [Conj.holds_append] at h
    exact ⟨⟨c, hc, h.1⟩, ⟨d, hd, h.2⟩⟩
  · rintro ⟨⟨c, hc, h1⟩, ⟨d, hd, h2⟩⟩
    exact ⟨c ++ d, ⟨c, hc, d, hd, rfl⟩, Conj.holds_append.2 ⟨h1, h2⟩⟩

/-- A concatenation of disjunctive normal forms holds exactly when one of them holds. -/
theorem holds_append (D E : DNF) : DNF.Holds y (D ++ E) ↔ DNF.Holds y D ∨ DNF.Holds y E := by
  simp only [DNF.Holds, List.mem_append]
  constructor
  · rintro ⟨c, hc | hc, h⟩
    · exact Or.inl ⟨c, hc, h⟩
    · exact Or.inr ⟨c, hc, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, Or.inl hc, h⟩
    · exact ⟨c, Or.inr hc, h⟩

/-- The negated atom holds exactly when the atom fails. -/
theorem holds_negAtom (a : Atom) : Atom.Holds y (negAtom a) ↔ ¬ Atom.Holds y a := by
  simp [Atom.Holds, negAtom, Cond.holds_compl]

/-- The negation of a disjunctive normal form holds exactly when it fails. -/
theorem holds_dnfNot (D : DNF) : DNF.Holds y (dnfNot D) ↔ ¬ DNF.Holds y D := by
  simp only [DNF.Holds, dnfNot, List.mem_sections]
  induction D with
  | nil => simp [Conj.Holds]
  | cons c D ih =>
    simp only [List.map_cons, List.forall₂_cons_right_iff]
    constructor
    · rintro ⟨_, ⟨a, l, ha, hl, rfl⟩, h⟩ ⟨d, hd, hdh⟩
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      have hna : Atom.Holds y (negAtom a') := h _ (by simp)
      rcases List.mem_cons.1 hd with rfl | hd
      · exact (holds_negAtom a').1 hna (hdh a' ha')
      · exact ih.1 ⟨l, hl, fun b hb => h b (by simp [hb])⟩ ⟨d, hd, hdh⟩
    · intro h
      have h1 : ¬ Conj.Holds y c := fun hc => h ⟨c, by simp, hc⟩
      have h2 : ¬ ∃ d ∈ D, Conj.Holds y d := fun ⟨d, hd, hh⟩ => h ⟨d, by simp [hd], hh⟩
      obtain ⟨l, hl, hlh⟩ := ih.2 h2
      simp only [Conj.Holds, not_forall] at h1
      obtain ⟨a, ha, hna⟩ := h1
      refine ⟨negAtom a :: l, ⟨negAtom a, l, List.mem_map.2 ⟨a, ha, rfl⟩, hl, rfl⟩, ?_⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (holds_negAtom a).2 hna
      · exact hlh b hb

end DNF

/-- The coefficient lists in variable `0` of the polynomials of a conjunction. -/
def conjPolys (c : List Atom) : List (List Frac) := c.map fun a => (MPoly.coeffs a.1).map ofMP

/-- Eliminate `∃ x₀` from a conjunction: the conditions of the accepting
branches of the parametric sign test. -/
def elimConj (c : List Atom) : DNF :=
  ((decideSignsB (conjPolys c) (c.map Prod.snd)).filter fun b => b.2).map Prod.fst

/-- Eliminate `∃ x₀` from a disjunctive normal form. -/
def elimEx (D : DNF) : DNF := D.flatMap elimConj

section Elim

/-- The polynomial of the coefficients `f 0, …, f (N-1)` evaluates to `∑ f k xᵏ`. -/
theorem eval_toPoly_map_range (f : ℕ → ℝ) (N : ℕ) (hN : 0 < N) (x : ℝ) :
    (toPoly ((List.range N).map f)).eval x = ((List.range N).map fun k => f k * x ^ k).sum := by
  have hdeg : (toPoly ((List.range N).map f)).natDegree < N := by
    have h := degree_toPoly_lt ((List.range N).map f)
    rw [List.length_map, List.length_range] at h
    by_cases h0 : toPoly ((List.range N).map f) = 0
    · rw [h0, natDegree_zero]; exact hN
    · rw [degree_eq_natDegree h0] at h; exact_mod_cast h
  rw [eval_eq_sum_range' hdeg, list_sum_range_eq]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coeff_toPoly, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Finset.mem_range.1 hk)]
  rfl

/-- The polynomial in the first variable read from a multivariate polynomial evaluates as the
    multivariate polynomial. -/
theorem toPoly_coeffs_eval (x : ℝ) (y : ℕ → ℝ) (p : MPoly) :
    (toPoly (sh y ((MPoly.coeffs p).map ofMP))).eval x = MPoly.eval (scons x y) p := by
  rw [MPoly.eval_coeffs, MPoly.coeffs, sh, List.map_map, List.map_map,
    eval_toPoly_map_range _ _ (by omega)]
  simp

/-- The sign conditions of a conjunction hold at `x` exactly when the conjunction holds with `x`
    prepended. -/
theorem condsHoldZ_conj (c : List Atom) (y : ℕ → ℝ) (x : ℝ) :
    condsHoldZ (c.map Prod.snd) (sgnsAt y (conjPolys c) x) = true ↔
      Conj.Holds (scons x y) c := by
  induction c with
  | nil => simp [condsHoldZ, sgnsAt, conjPolys]
  | cons a c ih =>
    simp only [List.map_cons, conjPolys, sgnsAt] at ih ⊢
    rw [condsHoldZ_cons, Bool.and_eq_true, ih, toPoly_coeffs_eval]
    simp [Conj.Holds, Atom.Holds]

/-- The elimination of a conjunction holds exactly when some real `x` satisfies it. -/
theorem elimConj_holds (c : List Atom) (y : ℕ → ℝ) :
    DNF.Holds y (elimConj c) ↔ ∃ x : ℝ, Conj.Holds (scons x y) c := by
  have hs := sim_decideSignsB (y := y) (conjPolys c) (c.map Prod.snd) (by
    intro p hp
    simp only [conjPolys, List.mem_map] at hp
    obtain ⟨a, -, rfl⟩ := hp
    intro d hd
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hd
    exact good_ofMP y q)
  simp only [DNF.Holds, elimConj, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨b, ⟨hb, hb2⟩, rfl⟩, hh⟩
    obtain ⟨x, hx⟩ := (hs.1 b hb hh).1 hb2
    exact ⟨x, (condsHoldZ_conj c y x).1 hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨b, hb, hh⟩ := hs.2
    exact ⟨b.1, ⟨b, ⟨hb, (hs.1 b hb hh).2 ⟨x, (condsHoldZ_conj c y x).2 hx⟩⟩, rfl⟩, hh⟩

/-- Eliminating an existential from a disjunctive normal form gives a quantifier-free form
    equivalent to the existential. See Section 45. -/
theorem elimEx_holds (D : DNF) (y : ℕ → ℝ) :
    DNF.Holds y (elimEx D) ↔ ∃ x : ℝ, DNF.Holds (scons x y) D := by
  simp only [elimEx, DNF.Holds, List.mem_flatMap]
  constructor
  · rintro ⟨d, ⟨c, hc, hd⟩, hh⟩
    obtain ⟨x, hx⟩ := (elimConj_holds c y).1 ⟨d, hd, hh⟩
    exact ⟨x, c, hc, hx⟩
  · rintro ⟨x, c, hc, hx⟩
    obtain ⟨d, hd, hh⟩ := (elimConj_holds c y).2 ⟨x, hx⟩
    exact ⟨d, ⟨c, hc, hd⟩, hh⟩

/-- **Quantifier elimination** (Lemma 17.29). -/
def qe : RFormula → DNF
  | .atom p c => [[(p, c)]]
  | .tt => [[]]
  | .ff => []
  | .and φ ψ => dnfAnd (qe φ) (qe ψ)
  | .or φ ψ => qe φ ++ qe ψ
  | .not φ => dnfNot (qe φ)
  | .ex φ => elimEx (qe φ)
  | .all φ => dnfNot (elimEx (dnfNot (qe φ)))

/-- Quantifier elimination: the quantifier-free form `qe φ` holds exactly when the formula `φ`
    holds. See Section 45. -/
theorem qe_holds (φ : RFormula) (y : ℕ → ℝ) : DNF.Holds y (qe φ) ↔ φ.Holds y := by
  induction φ generalizing y with
  | atom p c => simp only [qe, DNF.Holds, Conj.Holds, RFormula.Holds, List.mem_singleton,
      exists_eq_left, forall_eq]
  | tt => simp [qe, DNF.Holds, RFormula.Holds]
  | ff => simp [qe, DNF.Holds, RFormula.Holds]
  | and φ ψ ih1 ih2 => rw [qe, holds_dnfAnd, ih1, ih2]; rfl
  | or φ ψ ih1 ih2 => rw [qe, holds_append, ih1, ih2]; rfl
  | not φ ih => rw [qe, holds_dnfNot, ih]; rfl
  | ex φ ih => simp only [qe, elimEx_holds, ih]; rfl
  | all φ ih =>
    simp only [qe, holds_dnfNot, elimEx_holds, ih, not_exists, not_not]; rfl

end Elim

/-! ### Codes of formulas -/

/-- A token of the postfix code of a formula: a tag and an atom.  Tags:
`0` atom, `1` true, `2` false, `3` and, `4` or, `5` not, `6` exists,
`7` for all. -/
abbrev Token := ℕ × Atom

/-- The default payload of a connective. -/
def noAtom : Atom := ([], (false, false, false))

/-- The postfix code of a formula. -/
def RFormula.code : RFormula → List Token
  | .atom p c => [(0, (p, c))]
  | .tt => [(1, noAtom)]
  | .ff => [(2, noAtom)]
  | .and φ ψ => φ.code ++ ψ.code ++ [(3, noAtom)]
  | .or φ ψ => φ.code ++ ψ.code ++ [(4, noAtom)]
  | .not φ => φ.code ++ [(5, noAtom)]
  | .ex φ => φ.code ++ [(6, noAtom)]
  | .all φ => φ.code ++ [(7, noAtom)]

/-- A generic step of a stack machine over postfix codes. -/
def stackStep {α : Type*} (atom : Atom → α) (tt ff : α) (and or : α → α → α) (not ex all : α → α)
    (st : Option (List α)) (t : Token) : Option (List α) :=
  match st with
  | none => none
  | some s =>
    if t.1 = 0 then some (atom t.2 :: s) else
    if t.1 = 1 then some (tt :: s) else
    if t.1 = 2 then some (ff :: s) else
    if t.1 = 3 then (match s with | a :: b :: r => some (and b a :: r) | _ => none) else
    if t.1 = 4 then (match s with | a :: b :: r => some (or b a :: r) | _ => none) else
    if t.1 = 5 then (match s with | a :: r => some (not a :: r) | _ => none) else
    if t.1 = 6 then (match s with | a :: r => some (ex a :: r) | _ => none) else
    if t.1 = 7 then (match s with | a :: r => some (all a :: r) | _ => none) else none

/-- Quantifier elimination on codes. -/
def qeStep : Option (List DNF) → Token → Option (List DNF) :=
  stackStep (fun a => [[a]]) [[]] [] dnfAnd (· ++ ·) dnfNot elimEx
    (fun D => dnfNot (elimEx (dnfNot D)))

/-- The semantics of codes: a stack of predicates on environments. -/
def semStep : Option (List ((ℕ → ℝ) → Prop)) → Token → Option (List ((ℕ → ℝ) → Prop)) :=
  stackStep (fun a y => Atom.Holds y a) (fun _ => True) (fun _ => False)
    (fun P Q y => P y ∧ Q y) (fun P Q y => P y ∨ Q y) (fun P y => ¬ P y)
    (fun P y => ∃ x, P (scons x y)) (fun P y => ∀ x, P (scons x y))

/-- The truth of a code at the zero environment; `False` for an ill-formed
code. -/
def TokenHolds (ts : List Token) : Prop :=
  match ts.foldl semStep (some []) with
  | some [P] => P fun _ => 0
  | _ => False

/-- The value of a polynomial at the zero environment. -/
def evalZero (p : MPoly) : ℤ := ((p.filter fun m => m.2.all (· == 0)).map Prod.fst).sum

/-- Truth of a disjunctive normal form at the zero environment. -/
def evalDNF0 (D : DNF) : Bool := D.any fun c => c.all fun a => a.2.holds (Int.sign (evalZero a.1))

/-- **The decision procedure for real sentences** (Lemma 17.29). -/
def decideTokens (ts : List Token) : Bool :=
  match ts.foldl qeStep (some []) with
  | some [D] => evalDNF0 D
  | _ => false

section Tokens

/-- A monomial at the zero point is one if all exponents vanish and zero otherwise. -/
theorem monoEval_zero (e : List ℕ) :
    MPoly.monoEval (fun _ => (0 : ℝ)) e = if e.all (· == 0) then 1 else 0 := by
  induction e with
  | nil => simp [MPoly.monoEval]
  | cons k e ih =>
    simp only [MPoly.monoEval, ih, List.all_cons, Bool.and_eq_true, beq_iff_eq]
    by_cases hk : k = 0 <;> simp [hk]

/-- A polynomial at the zero point is its constant term. -/
theorem eval_zero_env (p : MPoly) : MPoly.eval (fun _ => (0 : ℝ)) p = evalZero p := by
  induction p with
  | nil => simp [MPoly.eval, evalZero]
  | cons m p ih =>
    simp only [MPoly.eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, monoEval_zero]
    unfold evalZero
    by_cases h : m.2.all (· == 0) = true <;> simp [h]

/-- The sign of an integer as a real is its sign. -/
theorem sgn_intCast (z : ℤ) : sgn (z : ℝ) = Int.sign z := by
  rcases lt_trichotomy z 0 with h | h | h
  · rw [sgn, sign_neg (by exact_mod_cast h), Int.sign_eq_neg_one_of_neg h]; rfl
  · subst h; simp [sgn]
  · rw [sgn, sign_pos (by exact_mod_cast h), Int.sign_eq_one_of_pos h]; rfl

/-- The closed evaluation of a disjunctive normal form is its truth at the zero point. -/
theorem evalDNF0_iff (D : DNF) : evalDNF0 D = true ↔ DNF.Holds (fun _ => 0) D := by
  simp [evalDNF0, DNF.Holds, Conj.Holds, Atom.Holds, eval_zero_env, sgn_intCast]

/-- Two stack contents that agree pointwise. -/
def StackRel (o1 : Option (List DNF)) (o2 : Option (List ((ℕ → ℝ) → Prop))) : Prop :=
  (o1 = none ∧ o2 = none) ∨ ∃ s1 s2, o1 = some s1 ∧ o2 = some s2 ∧
    List.Forall₂ (fun D P => ∀ y, DNF.Holds y D ↔ P y) s1 s2

/-- One step of quantifier elimination is matched by one step of the semantics. -/
theorem stackRel_step {o1 : Option (List DNF)} {o2 : Option (List ((ℕ → ℝ) → Prop))}
    (h : StackRel o1 o2) (t : Token) : StackRel (qeStep o1 t) (semStep o2 t) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨s1, s2, rfl, rfl, hs⟩
  · left; exact ⟨rfl, rfl⟩
  have push : ∀ (D : DNF) (P : (ℕ → ℝ) → Prop), (∀ y, DNF.Holds y D ↔ P y) →
      StackRel (some (D :: s1)) (some (P :: s2)) :=
    fun D P hDP => Or.inr ⟨_, _, rfl, rfl, List.Forall₂.cons hDP hs⟩
  unfold qeStep semStep stackStep
  simp only
  split_ifs
  · exact push _ _ fun y => by
      simp only [DNF.Holds, Conj.Holds, List.mem_singleton, exists_eq_left, forall_eq]
  · exact push _ _ fun y => by simp [DNF.Holds]
  · exact push _ _ fun y => by simp [DNF.Holds]
  · rcases hs with _ | ⟨h1, hs⟩
    · left; exact ⟨rfl, rfl⟩
    rcases hs with _ | ⟨h2, hs⟩
    · left; exact ⟨rfl, rfl⟩
    exact Or.inr ⟨_, _, rfl, rfl, List.Forall₂.cons
      (fun y => by rw [holds_dnfAnd, h1, h2]) hs⟩
  · rcases hs with _ | ⟨h1, hs⟩
    · left; exact ⟨rfl, rfl⟩
    rcases hs with _ | ⟨h2, hs⟩
    · left; exact ⟨rfl, rfl⟩
    exact Or.inr ⟨_, _, rfl, rfl, List.Forall₂.cons
      (fun y => by rw [holds_append, h1, h2]) hs⟩
  · rcases hs with _ | ⟨h1, hs⟩
    · left; exact ⟨rfl, rfl⟩
    exact Or.inr ⟨_, _, rfl, rfl, List.Forall₂.cons (fun y => by rw [holds_dnfNot, h1]) hs⟩
  · rcases hs with _ | ⟨h1, hs⟩
    · left; exact ⟨rfl, rfl⟩
    exact Or.inr ⟨_, _, rfl, rfl, List.Forall₂.cons
      (fun y => by rw [elimEx_holds]; simp only [h1]) hs⟩
  · rcases hs with _ | ⟨h1, hs⟩
    · left; exact ⟨rfl, rfl⟩
    exact Or.inr ⟨_, _, rfl, rfl, List.Forall₂.cons
      (fun y => by
        rw [holds_dnfNot, elimEx_holds]
        simp only [holds_dnfNot, h1, not_exists, not_not]) hs⟩
  · left; exact ⟨rfl, rfl⟩

/-- **Correctness of the decision procedure for real sentences.** -/
theorem decideTokens_iff (ts : List Token) : decideTokens ts = true ↔ TokenHolds ts := by
  have h : StackRel (ts.foldl qeStep (some [])) (ts.foldl semStep (some [])) := by
    have key : ∀ (ts : List Token) o1 o2, StackRel o1 o2 →
        StackRel (ts.foldl qeStep o1) (ts.foldl semStep o2) := by
      intro ts
      induction ts with
      | nil => intro o1 o2 h; exact h
      | cons t ts ih => intro o1 o2 h; exact ih _ _ (stackRel_step h t)
    exact key ts _ _ (Or.inr ⟨[], [], rfl, rfl, List.Forall₂.nil⟩)
  unfold decideTokens TokenHolds
  rcases h with ⟨h1, h2⟩ | ⟨s1, s2, h1, h2, hs⟩
  · rw [h1, h2]; simp
  · rw [h1, h2]
    rcases hs with _ | ⟨hDP, hs⟩
    · simp
    rcases hs with _ | ⟨_, _⟩
    · simp only
      rw [evalDNF0_iff, hDP]
    · simp

/-- Running the token semantics over the code of a formula pushes its truth function. -/
theorem foldl_semStep_code (φ : RFormula) (s : List ((ℕ → ℝ) → Prop)) :
    φ.code.foldl semStep (some s) = some (φ.Holds :: s) := by
  induction φ generalizing s with
  | atom p c => rfl
  | tt => simp [RFormula.code, semStep, stackStep]; rfl
  | ff => simp [RFormula.code, semStep, stackStep]; rfl
  | and φ ψ ih1 ih2 => rw [RFormula.code, List.foldl_append, List.foldl_append, ih1, ih2]; rfl
  | or φ ψ ih1 ih2 => rw [RFormula.code, List.foldl_append, List.foldl_append, ih1, ih2]; rfl
  | not φ ih => rw [RFormula.code, List.foldl_append, ih]; rfl
  | ex φ ih => rw [RFormula.code, List.foldl_append, ih]; rfl
  | all φ ih => rw [RFormula.code, List.foldl_append, ih]; rfl

/-- The code of a formula holds iff the formula holds at the zero
environment. -/
theorem tokenHolds_code (φ : RFormula) : TokenHolds φ.code ↔ φ.Holds fun _ => 0 := by
  unfold TokenHolds
  rw [foldl_semStep_code]

/-- The decision of the code of a formula is true exactly when the formula holds.
    See Section 45. -/
theorem decideTokens_code (φ : RFormula) : decideTokens φ.code = true ↔ φ.Holds fun _ => 0 :=
  (decideTokens_iff _).trans (tokenHolds_code φ)

end Tokens

end SymPlGH.Decision.RealTest
