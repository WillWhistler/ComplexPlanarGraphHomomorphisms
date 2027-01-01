module

public import SymPlGH.Decision.Loops.Cut.RuleObjects
public import SymPlGH.Decision.Loops.LoopFactors

/-!
# The rule paths of the loop factors have bounded chain length (Section 44)

Section 44 (Smith reduction with transformation matrices supplies the cyclic factors of
the grading, a based edge word for each factor generator and the normal string for every based word. Trivial
factors are dropped, and inverse representatives are used for the negative letters of infinite factors), with the rule
objects being cut paths of trivial formal label in the loop group. Each use takes the derivation of
the count map and the neutral bound.

From the cyclic factors of the loop group at a base vertex (`exists_loopFactors`): the factors `loopΦ`, the edge word
of a grading letter (the generator loop, or its inverse for a negative letter, `ewL`), and the word of a string
(`EL`). No generator loop is empty (`getD_ne_nil`), since no factor is trivial. The normal vector of the word of a
string is its exponent vector modulo the orders (`normal_EL`); a legal rule preserves it (`rule_expo`), so the word
of its left side followed by the inverse of the word of its right side has a derivation of length at most `Nbound`
(`exists_rule_derivation`). A cut path whose edge string is that word, the concatenation of the paths of the left
side and the reversed dual paths of the right side, has chain length at most `cutBound` by the neutral bound
(`CL_rulePath`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops

open SymPlGH.Decision.Spaces.Graded

namespace LoopGraph

variable {g : LoopGraph} {b : Fin g.nv} {k ℓ : ℕ} {fac : List ℕ} {gens : List (List g.Letter)}
  {normal : List g.Letter → Fin fac.length → ℤ}

/-- **The cyclic factors of the loop group** (for Lemma 15.17), without trivial factors. -/
abbrev loopΦ (fac : List ℕ) (hne : ∀ f ∈ fac, f ≠ 1) : Factors where
  n := fac.length
  ord i := fac.get i
  ord_ne_one i := hne _ (List.get_mem fac i)

variable (gens) in
/-- The edge word of a grading letter: the generator loop, or its inverse for a negative letter. -/
def ewL {n : ℕ} (x : Fin n × Bool) : List g.Letter :=
  if x.2 then gens.getD x.1 [] else g.inv (gens.getD x.1 [])

variable (gens) in
/-- The edge word of a string of grading letters. -/
def EL {n : ℕ} (w : List (Fin n × Bool)) : List g.Letter := w.flatMap (ewL gens)

/-- Every listed generator, or the empty word, is a loop at the base. -/
theorem path_getD (hgen : ∀ v ∈ gens, g.Path b b v) (i : ℕ) : g.Path b b (gens.getD i []) := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : gens[i]? with _ | v
  · rfl
  · exact hgen v (List.mem_of_getElem? h)

/-- If all generators are loops at the base, so is the word of every graded letter. -/
theorem path_ewL (hgen : ∀ v ∈ gens, g.Path b b v) {n : ℕ} (x : Fin n × Bool) : g.Path b b (ewL gens x) := by
  unfold ewL
  split
  · exact path_getD hgen _
  · exact Path.inv (path_getD hgen _)

/-- Every listed generator has length at most `k`. -/
theorem length_getD_le (hgen : ∀ v ∈ gens, v.length ≤ k) (i : ℕ) : (gens.getD i []).length ≤ k := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : gens[i]? with _ | v
  · simp
  · exact hgen v (List.mem_of_getElem? h)

/-- If all generators have length at most `k`, so does the word of every graded letter. -/
theorem length_ewL_le (hgen : ∀ v ∈ gens, v.length ≤ k) {n : ℕ} (x : Fin n × Bool) : (ewL gens x).length ≤ k := by
  unfold ewL
  split
  · exact length_getD_le hgen _
  · rw [length_inv]; exact length_getD_le hgen _

variable (hgenP : ∀ v ∈ gens, g.Path b b v)
  (hadd : ∀ w w', g.Path b b w → g.Path b b w' → ∀ i,
    (normal (w ++ w') i - (normal w i + normal w' i)) % (fac.get i : ℤ) = 0)
  (htriv : ∀ w w', g.Path b b w → g.Path b b w' →
    ((∀ i, (normal w i - normal w' i) % (fac.get i : ℤ) = 0) ↔ ∃ N, g.StepIn b b N (w ++ g.inv w') []))
  (hsingle : ∀ i : Fin fac.length, normal (gens.getD i []) = Pi.single i 1)

include hadd in
/-- Modulo the factor order, the normal exponent of a concatenation of loops is the sum of the
    exponents. -/
theorem normal_append {w w' : List g.Letter} (hw : g.Path b b w) (hw' : g.Path b b w') (i : Fin fac.length) :
    normal (w ++ w') i ≡ normal w i + normal w' i [ZMOD (fac.get i : ℤ)] :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (hadd w w' hw hw' i)

include hadd in
/-- The normal exponent of the empty word is zero modulo the factor order. -/
theorem normal_nil (i : Fin fac.length) : normal [] i % (fac.get i : ℤ) = 0 := by
  have h := hadd [] [] rfl rfl i
  simp only [List.append_nil] at h
  have e : normal [] i - (normal [] i + normal [] i) = -normal [] i := by ring
  rw [e] at h
  exact Int.emod_eq_zero_of_dvd ((dvd_neg).1 (Int.dvd_of_emod_eq_zero h))

include hadd htriv in
/-- Modulo the factor order, the normal exponent of the inverse loop is the negated exponent. -/
theorem normal_inv {w : List g.Letter} (hw : g.Path b b w) (i : Fin fac.length) :
    normal (g.inv w) i ≡ -normal w i [ZMOD (fac.get i : ℤ)] := by
  have hwi : g.Path b b (g.inv w) := Path.inv hw
  -- `w ++ inv w` is trivial, so its normal vector is that of the empty word
  obtain ⟨N, hN⟩ := (htriv w w hw hw).1 fun j => by simp
  have h1 : (normal (w ++ g.inv w) i - normal [] i) % (fac.get i : ℤ) = 0 :=
    (htriv (w ++ g.inv w) [] (Path.append hw hwi) rfl).2 ⟨N, by simpa [LoopGraph.inv] using hN⟩ i
  have h2 := normal_nil hadd i
  have h3 := hadd w (g.inv w) hw hwi i
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.2
  apply Int.emod_eq_zero_of_dvd
  have e : normal (g.inv w) i - -normal w i =
      (normal (w ++ g.inv w) i - normal [] i) - (normal (w ++ g.inv w) i - (normal w i + normal (g.inv w) i)) +
        normal [] i := by ring
  rw [e]
  exact dvd_add (dvd_sub (Int.dvd_of_emod_eq_zero h1) (Int.dvd_of_emod_eq_zero h3)) (Int.dvd_of_emod_eq_zero h2)

include hadd hsingle in
/-- **No generator loop is empty**: its normal vector is a unit vector, and no factor is trivial. -/
theorem getD_ne_nil (hne : ∀ f ∈ fac, f ≠ 1) (i : Fin fac.length) : gens.getD i [] ≠ [] := by
  intro h
  have h0 := normal_nil hadd i
  have h1 := hsingle i
  rw [h] at h1
  rw [h1, Pi.single_eq_same] at h0
  have hd : ((fac.get i : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) := Int.dvd_of_emod_eq_zero (by exact_mod_cast h0)
  exact hne _ (List.get_mem fac i) (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 hd))

include hadd hsingle in
/-- If no factor is `1`, the word of every graded letter is nonempty. -/
theorem ewL_ne_nil (hne : ∀ f ∈ fac, f ≠ 1) (x : Fin fac.length × Bool) : ewL gens x ≠ [] := by
  have h := getD_ne_nil hadd hsingle hne x.1
  unfold ewL
  split
  · exact h
  · intro h'
    apply h
    have := congrArg List.length h'
    rw [length_inv] at this
    exact List.eq_nil_of_length_eq_zero (by simpa using this)

include hgenP hadd htriv hsingle in
/-- The normal vector of the edge word of a grading letter is its exponent. -/
theorem normal_ewL (hne : ∀ f ∈ fac, f ≠ 1) (x : GLetter (loopΦ fac hne).n) (j : Fin fac.length) :
    normal (ewL gens x) j ≡ (if x.1 = j then (loopΦ fac hne).sgn x else 0) [ZMOD (fac.get j : ℤ)] := by
  have hP := path_getD hgenP (b := b) x.1
  have h1 := congrFun (hsingle x.1) j
  rw [Pi.single_apply] at h1
  obtain ⟨i, s⟩ := x
  cases s
  · have h := normal_inv hadd htriv hP j
    show normal (g.inv (gens.getD i [])) j ≡ _ [ZMOD _]
    refine h.trans ?_
    simp only [Factors.sgn] at h1 ⊢
    by_cases hij : i = j
    · subst hij
      simp only [ite_true] at h1 ⊢
      rw [h1]
      rfl
    · simp only [hij, ite_false, Ne.symm hij] at h1 ⊢
      rw [h1]
      rfl
  · show normal (gens.getD i []) j ≡ _ [ZMOD _]
    simp only [Factors.sgn] at h1 ⊢
    by_cases hij : i = j
    · subst hij
      simp only [ite_true] at h1 ⊢
      rw [h1]
    · simp only [hij, ite_false, Ne.symm hij] at h1 ⊢
      rw [h1]

/-- The sides of a legal rule have at most `4 + facBound` letters in total. -/
theorem length_rule_le (hne : ∀ f ∈ fac, f ≠ 1) (hfac : ∀ f ∈ fac, f ≤ facBound k ℓ)
    (r : Rule (loopΦ fac hne).n) :
    (r.lhs (loopΦ fac hne)).length + r.rhs.length ≤ 4 + facBound k ℓ := by
  cases r with
  | exch a b => simp only [Rule.lhs, Rule.rhs, List.length_cons, List.length_nil]; omega
  | cancel i s => simp only [Rule.lhs, Rule.rhs, List.length_cons, List.length_nil]; omega
  | del i =>
    simp only [Rule.lhs, Rule.rhs, List.length_replicate, List.length_nil, Nat.add_zero]
    have := hfac _ (List.get_mem fac i)
    omega

end LoopGraph

namespace Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {g : LoopGraph}
  {S : CutSetting g d} {k ℓ : ℕ}

/-- The edge string of a `flatMap` is the `flatMap` of the edge strings. -/
theorem edgeStr_flatMap {T : Type v} {L ι : Type} (lab : T → Option L) (Xp : ι → List T) :
    ∀ u : List ι, edgeStr lab (u.flatMap Xp) = u.flatMap fun x => edgeStr lab (Xp x)
  | [] => rfl
  | x :: u => by
    rw [List.flatMap_cons, List.flatMap_cons, ChainLengths.edgeStr_append, edgeStr_flatMap lab Xp u]

/-- If every `Xp x` has length at most `c`, then `u.flatMap Xp` has length at most `c |u|`. -/
theorem length_flatMap_le {T ι : Type*} (Xp : ι → List T) {c : ℕ} (h : ∀ x, (Xp x).length ≤ c) :
    ∀ u : List ι, (u.flatMap Xp).length ≤ c * u.length
  | [] => by simp
  | x :: u => by
    have h1 := h x
    have h2 := length_flatMap_le Xp h u
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [Nat.mul_succ]
    omega

end Cut

end SymPlGH.Decision.Loops
