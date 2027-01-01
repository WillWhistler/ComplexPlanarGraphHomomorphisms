module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.WellFounded
public import Mathlib.Logic.Relation
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.Ring
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.List.Perm
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Int.DivMod
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TermCongr
public import Mathlib.Tactic.TypeStar

/-!
# Strings in a finitely generated abelian group

See Section 44. Take finitely many cyclic factors, each infinite or of order at least two,
in a fixed order (`Factors`: `ord i = 0` for an infinite factor). An infinite factor has a positive and
a negative letter, a finite factor just a positive one (`GLetter`, `Factors.Valid`). The rules
(`Rule`) exchange adjacent letters in decreasing factor order, cancel adjacent opposites and delete runs
of the indicated finite orders. Each step decreases (length, inversion count) lexicographically
(`step_measure_lt`), so every string reduces to an irreducible one (`exists_irreducible`). The rules
preserve the reduced exponent vector (`step_grade`), and two irreducible strings with the same reduced
exponent vector are equal (`eq_of_irreducible`): strings of equal grade have one and the same
reduct (`reduce_unique`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Spaces.Graded

/-- **The cyclic factors** (for Corollary 13.8): `ord i = 0` for an infinite factor, otherwise its order,
at least two. -/
structure Factors where
  n : ℕ
  ord : Fin n → ℕ
  ord_ne_one : ∀ i, ord i ≠ 1

/-- A grading letter: a factor and a sign (`true` positive). -/
abbrev GLetter (n : ℕ) := Fin n × Bool

namespace Factors

variable (Φ : Factors)

/-- A string is valid when its negative letters belong to infinite factors. -/
def Valid (w : List (GLetter Φ.n)) : Prop := ∀ a ∈ w, a.2 = false → Φ.ord a.1 = 0

/-- The exponent of a letter. -/
def sgn (a : GLetter Φ.n) : ℤ := if a.2 then 1 else -1

/-- The exponent vector of a string. -/
def expo (w : List (GLetter Φ.n)) (i : Fin Φ.n) : ℤ :=
  (w.map fun a => if a.1 = i then Φ.sgn a else 0).sum

/-- **The grade**: the exponent vector reduced modulo the finite orders (`Int.emod` by `0` is the
identity, so infinite factors are not reduced). -/
def grade (w : List (GLetter Φ.n)) (i : Fin Φ.n) : ℤ := Φ.expo w i % (Φ.ord i : ℤ)

/-- The exponents of a concatenation are the sums of the exponents. -/
theorem expo_append (u v : List (GLetter Φ.n)) (i : Fin Φ.n) :
    Φ.expo (u ++ v) i = Φ.expo u i + Φ.expo v i := by
  simp [expo, List.map_append, List.sum_append]

/-- The exponent of `a :: u` at `i` adds the sign of `a` when `a` is a letter of `i`. -/
theorem expo_cons (a : GLetter Φ.n) (u : List (GLetter Φ.n)) (i : Fin Φ.n) :
    Φ.expo (a :: u) i = (if a.1 = i then Φ.sgn a else 0) + Φ.expo u i := by
  simp [expo]

/-- The empty string has zero exponents. -/
@[simp] theorem expo_nil (i : Fin Φ.n) : Φ.expo [] i = 0 := by simp [expo]

/-- The exponent of `k` copies of `a` is `k` times its signed contribution. -/
theorem expo_replicate (k : ℕ) (a : GLetter Φ.n) (i : Fin Φ.n) :
    Φ.expo (List.replicate k a) i = k * (if a.1 = i then Φ.sgn a else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, expo_cons, ih]; push_cast; ring

end Factors

/-- **The rules** of Section 44: the exchange of two adjacent letters, the cancellation of an adjacent
pair of opposite letters of an infinite factor and the deletion of a run of a finite order. -/
inductive Rule (n : ℕ) where
  | exch (a b : GLetter n)
  | cancel (i : Fin n) (s : Bool)
  | del (i : Fin n)
  deriving DecidableEq

namespace Rule

variable {Φ : Factors}

/-- The left side of a rule. -/
def lhs (Φ : Factors) : Rule Φ.n → List (GLetter Φ.n)
  | exch a b => [a, b]
  | cancel i s => [(i, s), (i, !s)]
  | del i => List.replicate (Φ.ord i) (i, true)

/-- The right side of a rule. -/
def rhs : Rule Φ.n → List (GLetter Φ.n)
  | exch a b => [b, a]
  | cancel _ _ => []
  | del _ => []

/-- The rules that apply: exchanges in decreasing factor order, cancellations at infinite factors,
deletions at finite factors. -/
def Legal (Φ : Factors) : Rule Φ.n → Prop
  | exch a b => b.1 < a.1
  | cancel i _ => Φ.ord i = 0
  | del i => 2 ≤ Φ.ord i

instance (Φ : Factors) (r : Rule Φ.n) : Decidable (r.Legal Φ) := by
  cases r <;> unfold Legal <;> infer_instance

end Rule

namespace Factors

variable (Φ : Factors)

/-- **One reduction step**: a legal rule applied at a bare occurrence of its left side. -/
def Step (w w' : List (GLetter Φ.n)) : Prop :=
  ∃ (u v : List (GLetter Φ.n)) (r : Rule Φ.n), r.Legal Φ ∧ w = u ++ r.lhs Φ ++ v ∧ w' = u ++ r.rhs ++ v

/-- An irreducible string: no rule applies. -/
def Irreducible (w : List (GLetter Φ.n)) : Prop := ∀ w', ¬ Φ.Step w w'

/-! ### The grade is invariant -/

/-- Every legal rule keeps the exponents modulo the orders. -/
theorem rule_expo (r : Rule Φ.n) (hr : r.Legal Φ) (i : Fin Φ.n) :
    Φ.expo (r.lhs Φ) i ≡ Φ.expo r.rhs i [ZMOD (Φ.ord i : ℤ)] := by
  cases r with
  | exch a b =>
    simp only [Rule.lhs, Rule.rhs, expo_cons, expo_nil]
    exact congrArg (· % _) (by ring)
  | cancel j s =>
    simp only [Rule.lhs, Rule.rhs, expo_cons, expo_nil, sgn]
    exact congrArg (· % _) (by cases s <;> by_cases h : j = i <;> simp [h])
  | del j =>
    simp only [Rule.lhs, Rule.rhs, expo_replicate, expo_nil, sgn, ite_true]
    by_cases h : j = i
    · subst h
      simp [Int.ModEq]
    · simp [h]

/-- Steps keep the grade. -/
theorem step_grade {w w' : List (GLetter Φ.n)} (h : Φ.Step w w') : Φ.grade w = Φ.grade w' := by
  obtain ⟨u, v, r, hr, rfl, rfl⟩ := h
  funext i
  simp only [grade, expo_append]
  exact ((Int.ModEq.refl _).add (Φ.rule_expo r hr i)).add (Int.ModEq.refl _)

/-- Reduction keeps the grade. -/
theorem reduce_grade {w w' : List (GLetter Φ.n)} (h : Relation.ReflTransGen Φ.Step w w') :
    Φ.grade w = Φ.grade w' := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (Φ.step_grade hs)

/-! ### Validity is invariant -/

/-- A concatenation is valid exactly when both parts are. -/
theorem valid_append {u v : List (GLetter Φ.n)} : Φ.Valid (u ++ v) ↔ Φ.Valid u ∧ Φ.Valid v := by
  simp only [Valid, List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

/-- Steps keep validity. -/
theorem step_valid {w w' : List (GLetter Φ.n)} (h : Φ.Step w w') (hw : Φ.Valid w) : Φ.Valid w' := by
  obtain ⟨u, v, r, hr, rfl, rfl⟩ := h
  rw [valid_append, valid_append] at hw ⊢
  refine ⟨⟨hw.1.1, ?_⟩, hw.2⟩
  have hl := hw.1.2
  cases r with
  | exch a b =>
    intro x hx
    simp only [Rule.rhs, List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hl x (by simp only [Rule.lhs, List.mem_cons, List.not_mem_nil, or_false]; tauto)
  | cancel _ _ => intro x hx; simp [Rule.rhs] at hx
  | del _ => intro x hx; simp [Rule.rhs] at hx

/-! ### Termination -/

/-- The inversion count: pairs in decreasing factor order. -/
def inv : List (GLetter Φ.n) → ℕ
  | [] => 0
  | a :: w => w.countP (fun b => decide (b.1 < a.1)) + inv w

/-- Swapping an inverted adjacent pair lowers the inversion count by one. -/
theorem inv_append_swap (u v : List (GLetter Φ.n)) (a b : GLetter Φ.n) (h : b.1 < a.1) :
    Φ.inv (u ++ a :: b :: v) = Φ.inv (u ++ b :: a :: v) + 1 := by
  induction u with
  | nil =>
    simp only [List.nil_append, inv, List.countP_cons, decide_eq_true h,
      show ¬ a.1 < b.1 from fun h' => lt_asymm h h', decide_false]
    simp; omega
  | cons x u ih =>
    simp only [List.cons_append, inv]
    have hc : (u ++ a :: b :: v).countP (fun c => decide (c.1 < x.1)) =
        (u ++ b :: a :: v).countP (fun c => decide (c.1 < x.1)) :=
      List.Perm.countP_eq _ (List.Perm.append_left u (List.Perm.swap b a v))
    rw [hc, ih]; omega

/-- The measure of a string: length, then inversions. -/
def measure (w : List (GLetter Φ.n)) : ℕ ×ₗ ℕ := toLex (w.length, Φ.inv w)

/-- Every step lowers the termination measure. -/
theorem step_measure_lt {w w' : List (GLetter Φ.n)} (h : Φ.Step w w') : Φ.measure w' < Φ.measure w := by
  obtain ⟨u, v, r, hr, rfl, rfl⟩ := h
  cases r with
  | exch a b =>
    simp only [Rule.lhs, Rule.rhs, measure, List.append_assoc, List.cons_append, List.nil_append]
    have hl : (u ++ b :: a :: v).length = (u ++ a :: b :: v).length := by simp
    rw [hl]
    exact Prod.Lex.right _ (by rw [Φ.inv_append_swap u v a b hr]; omega)
  | cancel i s =>
    simp only [Rule.lhs, Rule.rhs, measure]
    exact Prod.Lex.left _ _ (by simp; omega)
  | del i =>
    simp only [Rule.lhs, Rule.rhs, measure]
    exact Prod.Lex.left _ _ (by simp [Rule.Legal] at hr; simp; omega)

/-- **Every string reduces to an irreducible string.** -/
theorem exists_irreducible (w : List (GLetter Φ.n)) :
    ∃ w', Relation.ReflTransGen Φ.Step w w' ∧ Φ.Irreducible w' := by
  induction w using (InvImage.wf Φ.measure wellFounded_lt).induction with
  | h w ih =>
    by_cases hw : Φ.Irreducible w
    · exact ⟨w, .refl, hw⟩
    · simp only [Irreducible, not_forall, not_not] at hw
      obtain ⟨w₁, h₁⟩ := hw
      obtain ⟨w', h', hi⟩ := ih w₁ (Φ.step_measure_lt h₁)
      exact ⟨w', Relation.ReflTransGen.head h₁ h', hi⟩

end Factors

/-! ### Irreducible strings are determined by their grade -/

/-- A sorted list of naturals is the part below `x`, the copies of `x`, and the part above. -/
theorem sorted_split (x : ℕ) : ∀ l : List ℕ, l.Pairwise (· ≤ ·) →
    l = l.filter (· < x) ++ List.replicate (l.count x) x ++ l.filter (x < ·)
  | [], _ => rfl
  | a :: t, h => by
    rw [List.pairwise_cons] at h
    have ih := sorted_split x t h.2
    rcases lt_trichotomy a x with hax | rfl | hxa
    · have hne : a ≠ x := ne_of_lt hax
      simp only [List.filter_cons, List.count_cons, decide_eq_true hax, ite_true,
        show ¬ x < a from fun h' => lt_asymm hax h', decide_false, beq_iff_eq, hne, ite_false]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, List.cons_append]
      exact congrArg (a :: ·) ih
    · have h1 : t.filter (· < a) = [] := List.filter_eq_nil_iff.2 fun b hb => by
        simp [not_lt.2 (h.1 b hb)]
      simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.count_cons_self, h1, List.nil_append, List.replicate_succ, List.cons_append]
      rw [h1, List.nil_append] at ih
      exact congrArg (a :: ·) ih
    · have h1 : t.filter (· < x) = [] := List.filter_eq_nil_iff.2 fun b hb => by
        simp [not_lt.2 (le_trans hxa.le (h.1 b hb))]
      have h2 : t.count x = 0 := List.count_eq_zero.2 fun hb => absurd (h.1 x hb) (not_le.2 hxa)
      have h3 : t.filter (x < ·) = t := List.filter_eq_self.2 fun b hb => by
        simpa using lt_of_lt_of_le hxa (h.1 b hb)
      have hne : a ≠ x := (ne_of_lt hxa).symm
      simp only [List.filter_cons, show ¬ a < x from fun h' => lt_asymm hxa h', decide_false,
        Bool.false_eq_true, ↓reduceIte, h1, List.count_cons, beq_iff_eq, hne, h2,
        decide_eq_true hxa, h3, List.nil_append, List.replicate_zero, add_zero]

namespace Factors

variable (Φ : Factors)

/-- The sorting key of a letter: factor first, the negative letter before the positive one. -/
def key (a : GLetter Φ.n) : ℕ := 2 * a.1.val + if a.2 then 1 else 0

/-- The key of graded letters is injective. -/
theorem key_injective : Function.Injective Φ.key := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  simp only [key] at h
  have hij : i.val = j.val := by cases s <;> cases t <;> simp at h <;> omega
  have hst : s = t := by cases s <;> cases t <;> simp at h <;> first | rfl | omega
  exact Prod.ext (Fin.ext hij) hst

/-- A string whose keys contain the keys of `N` as a factor contains `N` as a factor. -/
theorem split_of_map {w : List (GLetter Φ.n)} {L₁ L₂ : List ℕ} (N : List (GLetter Φ.n))
    (h : w.map Φ.key = L₁ ++ N.map Φ.key ++ L₂) : ∃ u v, w = u ++ N ++ v := by
  rw [List.append_assoc, List.map_eq_append_iff] at h
  obtain ⟨u, r, rfl, -, hr⟩ := h
  rw [List.map_eq_append_iff] at hr
  obtain ⟨m, v, rfl, hm, -⟩ := hr
  rw [(List.map_injective_iff.2 Φ.key_injective) hm]
  exact ⟨u, v, by simp⟩

variable {Φ}

/-- The keys of a valid irreducible string increase weakly. -/
theorem chain_of_irreducible {w : List (GLetter Φ.n)} (hv : Φ.Valid w) (hi : Φ.Irreducible w) :
    List.IsChain (fun a b => Φ.key a ≤ Φ.key b) w := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro a b u v hw
  by_contra hlt
  rw [not_le] at hlt
  rcases lt_or_ge b.1 a.1 with hf | hf
  · exact hi _ ⟨u, v, .exch a b, hf, by simp [hw, Rule.lhs], rfl⟩
  · have hfe : a.1 = b.1 := by
      have : a.1.val ≤ b.1.val ∨ True := Or.inr trivial
      simp only [key] at hlt
      apply Fin.ext
      have := Fin.le_def.1 hf
      split_ifs at hlt <;> omega
    have ha : a.2 = true := by simp only [key] at hlt; rw [hfe] at hlt; split_ifs at hlt <;> simp_all
    have hb : b.2 = false := by simp only [key] at hlt; rw [hfe] at hlt; split_ifs at hlt <;> simp_all
    have hord : Φ.ord a.1 = 0 := by
      rw [hfe]; exact hv b (by rw [hw]; simp) hb
    refine hi _ ⟨u, v, .cancel a.1 true, hord, ?_, rfl⟩
    rw [hw]
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    simp only at ha hb hfe; subst ha hb hfe
    simp [Rule.lhs]

/-- The keys of a valid irreducible string are sorted. -/
theorem sorted_of_irreducible {w : List (GLetter Φ.n)} (hv : Φ.Valid w) (hi : Φ.Irreducible w) :
    (w.map Φ.key).Pairwise (· ≤ ·) := by
  exact List.isChain_iff_pairwise.1 ((List.isChain_map Φ.key).2 (chain_of_irreducible hv hi))

/-- The count of the key of a letter is the count of the letter. -/
theorem count_map_key (w : List (GLetter Φ.n)) (a : GLetter Φ.n) :
    (w.map Φ.key).count (Φ.key a) = w.count a :=
  List.count_map_of_injective _ _ Φ.key_injective _

/-- The key of a negative letter is twice its factor. -/
theorem key_neg (i : Fin Φ.n) : Φ.key (i, false) = 2 * i.val := by simp [key]
/-- The key of a positive letter is twice its factor plus one. -/
theorem key_pos (i : Fin Φ.n) : Φ.key (i, true) = 2 * i.val + 1 := by simp [key]

/-- In an irreducible string the two letters of a factor do not both occur. -/
theorem count_pos_or_neg {w : List (GLetter Φ.n)} (hv : Φ.Valid w) (hi : Φ.Irreducible w)
    (i : Fin Φ.n) : w.count (i, true) = 0 ∨ w.count (i, false) = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hp, hm⟩ := hc
  set l := w.map Φ.key
  have hs := sorted_of_irreducible hv hi
  have e1 := sorted_split (Φ.key (i, true)) l hs
  have hs' : (l.filter (· < Φ.key (i, true))).Pairwise (· ≤ ·) := hs.filter _
  have e2 := sorted_split (Φ.key (i, false)) _ hs'
  have hA2 : (l.filter (· < Φ.key (i, true))).filter (Φ.key (i, false) < ·) = [] := by
    rw [List.filter_filter, List.filter_eq_nil_iff]
    intro b _
    simp only [key_neg, key_pos, Bool.and_eq_true, decide_eq_true_eq, not_and]
    omega
  have hcx : (l.filter (· < Φ.key (i, true))).count (Φ.key (i, false)) = w.count (i, false) := by
    rw [List.count_filter (by simp [key_neg, key_pos]), count_map_key]
  rw [hA2, List.append_nil, hcx] at e2
  rw [count_map_key] at e1
  obtain ⟨cx, hcx'⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  obtain ⟨cy, hcy'⟩ := Nat.exists_eq_add_one_of_ne_zero hp
  rw [e2, hcx', hcy'] at e1
  have e3 : l = ((l.filter (· < Φ.key (i, true))).filter (· < Φ.key (i, false)) ++
      List.replicate cx (Φ.key (i, false))) ++
      ([(i, false), (i, true)] : List (GLetter Φ.n)).map Φ.key ++
      (List.replicate cy (Φ.key (i, true)) ++ l.filter (Φ.key (i, true) < ·)) := by
    conv_lhs => rw [e1]
    rw [List.replicate_succ', List.replicate_succ]
    simp only [List.append_assoc, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
  obtain ⟨u, v, hw⟩ := Φ.split_of_map _ e3
  have hord : Φ.ord i = 0 := hv (i, false) (List.count_pos_iff.1 (by omega)) rfl
  exact hi _ ⟨u, v, .cancel i false, hord, by simp [hw, Rule.lhs], rfl⟩

/-- In an irreducible string a finite factor occurs fewer times than its order. -/
theorem count_lt_ord {w : List (GLetter Φ.n)} (hv : Φ.Valid w) (hi : Φ.Irreducible w)
    (i : Fin Φ.n) (hi0 : Φ.ord i ≠ 0) : w.count (i, true) < Φ.ord i := by
  by_contra hc
  rw [not_lt] at hc
  have hs := sorted_of_irreducible hv hi
  have e1 := sorted_split (Φ.key (i, true)) _ hs
  rw [count_map_key] at e1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hc
  have e3 : w.map Φ.key = (w.map Φ.key).filter (· < Φ.key (i, true)) ++
      (List.replicate (Φ.ord i) (i, true)).map Φ.key ++
      (List.replicate k (Φ.key (i, true)) ++ (w.map Φ.key).filter (Φ.key (i, true) < ·)) := by
    conv_lhs => rw [e1]
    rw [hk, List.replicate_add, List.map_replicate]
    simp only [List.append_assoc]
  obtain ⟨u, v, hw⟩ := Φ.split_of_map _ e3
  have h2 : 2 ≤ Φ.ord i := by have := Φ.ord_ne_one i; omega
  exact hi _ ⟨u, v, .del i, h2, by simp [hw, Rule.lhs], rfl⟩

/-- The exponent at `i` is the number of positive letters of `i` minus the number of negative
    letters of `i`. -/
theorem expo_eq_count (w : List (GLetter Φ.n)) (i : Fin Φ.n) :
    Φ.expo w i = (w.count (i, true) : ℤ) - w.count (i, false) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [expo_cons, ih, List.count_cons, List.count_cons]
    obtain ⟨j, s⟩ := a
    by_cases h : j = i
    · subst h; cases s <;> simp [sgn] <;> ring
    · have h1 : ((j, s) == (i, true)) = false := by simp [h]
      have h2 : ((j, s) == (i, false)) = false := by simp [h]
      simp [h, h1, h2]

/-- The counts of an irreducible valid string are functions of its grade. -/
theorem counts_of_grade {w : List (GLetter Φ.n)} (hv : Φ.Valid w) (hi : Φ.Irreducible w)
    (i : Fin Φ.n) :
    w.count (i, true) = (Φ.grade w i).toNat ∧ w.count (i, false) = (-Φ.grade w i).toNat := by
  have he := expo_eq_count w i
  by_cases h0 : Φ.ord i = 0
  · have hg : Φ.grade w i = Φ.expo w i := by simp [grade, h0]
    rw [hg, he]
    rcases count_pos_or_neg hv hi i with h | h <;> rw [h] <;> omega
  · have hm : w.count (i, false) = 0 :=
      List.count_eq_zero.2 fun hm => h0 (hv _ hm rfl)
    have hlt := count_lt_ord hv hi i h0
    have hg : Φ.grade w i = w.count (i, true) := by
      rw [grade, he, hm]
      simp only [Nat.cast_zero, sub_zero]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hg, hm]; omega

/-- **Two irreducible valid strings with the same grade are equal** (Section 44: the irreducible
string lists the exponents in order). -/
theorem eq_of_irreducible {w w' : List (GLetter Φ.n)} (hv : Φ.Valid w) (hi : Φ.Irreducible w)
    (hv' : Φ.Valid w') (hi' : Φ.Irreducible w') (hg : Φ.grade w = Φ.grade w') : w = w' := by
  have hp : w.Perm w' := by
    rw [List.perm_iff_count]
    rintro ⟨i, s⟩
    have h1 := counts_of_grade hv hi i
    have h2 := counts_of_grade hv' hi' i
    rw [hg] at h1
    cases s
    · rw [h1.2, h2.2]
    · rw [h1.1, h2.1]
  have hm : w.map Φ.key = w'.map Φ.key :=
    (hp.map _).eq_of_pairwise' (r := (· ≤ ·)) (sorted_of_irreducible hv hi) (sorted_of_irreducible hv' hi')
  exact (List.map_injective_iff.2 Φ.key_injective) hm

/-- **Two valid strings of the same grade reduce to the same irreducible string** (Section 44). -/
theorem reduce_unique {w₁ w₂ v₁ v₂ : List (GLetter Φ.n)} (h₁ : Φ.Valid w₁) (h₂ : Φ.Valid w₂)
    (hg : Φ.grade w₁ = Φ.grade w₂) (r₁ : Relation.ReflTransGen Φ.Step w₁ v₁)
    (r₂ : Relation.ReflTransGen Φ.Step w₂ v₂) (i₁ : Φ.Irreducible v₁) (i₂ : Φ.Irreducible v₂) :
    v₁ = v₂ := by
  have hv : ∀ {w v}, Φ.Valid w → Relation.ReflTransGen Φ.Step w v → Φ.Valid v := by
    intro w v hw r
    induction r with
    | refl => exact hw
    | tail _ hs ih => exact Φ.step_valid hs ih
  exact eq_of_irreducible (hv h₁ r₁) i₁ (hv h₂ r₂) i₂
    ((Φ.reduce_grade r₁).symm.trans (hg.trans (Φ.reduce_grade r₂)))

end Factors

end SymPlGH.Decision.Spaces.Graded
