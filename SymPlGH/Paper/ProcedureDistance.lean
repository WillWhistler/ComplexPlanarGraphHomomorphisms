module

public import SymPlGH.Paper.Choices.Cube
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.SetTheory.Ordinal.Principal

/-!
# Reading the bits from distances

Step 5 of the procedure reads the bit vectors from the graph of adjacent
classes. Here, abstractly: let every colour carry a word, all words occurring,
and let two colours be joined exactly when their words are at Hamming
distance one. Then the graph distance between colours with different words
is the Hamming distance of the words (`dist_eq_hammingDist`). Fix a root `o`
and a neighbour `o_j` for every bit `j` of the word of `o`, given by a
bijection `π` of the bits; the rule "the bit `j` of `x` is set when `x` is
nearer to `o_j` than to `o`", applied to representatives of the classes of
words, gives the word of `x` translated by the word of `o` and permuted by
`π` (`distanceWord_eq`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Paper.Choices

variable {X E : Type} [Fintype E] [DecidableEq E] (w : X → E → Bool) (G : SimpleGraph X)

/-- The graph joins exactly the colours whose words are at Hamming distance one. -/
def IsCubeGraph : Prop := ∀ x x', G.Adj x x' ↔ hammingDist (w x) (w x') = 1

variable {w G}

omit [DecidableEq E] in
theorem hammingDist_le_length (hG : IsCubeGraph w G) {x x' : X} (p : G.Walk x x') :
    hammingDist (w x) (w x') ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have h1 := (hG a b).mp h
    have := hammingDist_triangle (w a) (w b) (w c)
    omega

theorem exists_walk_of_hammingDist (hG : IsCubeGraph w G) (hw : Function.Surjective w) :
    ∀ (n : ℕ) (x x' : X), hammingDist (w x) (w x') = n + 1 →
      ∃ p : G.Walk x x', p.length = n + 1 := by
  intro n
  induction n with
  | zero =>
    intro x x' h
    exact ⟨SimpleGraph.Walk.cons ((hG x x').mpr h) SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro x x' h
    obtain ⟨j, hj⟩ : ∃ j, w x j ≠ w x' j := by
      by_contra hall
      push Not at hall
      rw [hammingDist_eq_zero.mpr (funext hall)] at h
      omega
    obtain ⟨z, hz⟩ := hw (flipBit (w x) j)
    have hzx' : hammingDist (w z) (w x') = n + 1 := by
      have h3 := hammingDist_flipBit_of_ne (w := w x') (v := w x) (j := j) (Ne.symm hj)
      rw [hammingDist_comm (w x') (w x), h] at h3
      rw [hz, hammingDist_comm]
      omega
    have hadj : G.Adj x z := (hG x z).mpr (by rw [hz]; exact hammingDist_flipBit_self _ _)
    obtain ⟨p, hp⟩ := ih z x' hzx'
    exact ⟨SimpleGraph.Walk.cons hadj p, by rw [SimpleGraph.Walk.length_cons, hp]⟩

/-- **The graph distance is the Hamming distance** for colours with different
words. -/
theorem dist_eq_hammingDist (hG : IsCubeGraph w G) (hw : Function.Surjective w) {x x' : X}
    (hne : w x ≠ w x') : G.dist x x' = hammingDist (w x) (w x') := by
  obtain ⟨n, hn⟩ : ∃ n, hammingDist (w x) (w x') = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (fun h => hne (hammingDist_eq_zero.mp h))
  obtain ⟨p, hp⟩ := exists_walk_of_hammingDist hG hw n x x' hn
  apply le_antisymm
  · rw [hn, ← hp]; exact SimpleGraph.dist_le p
  · obtain ⟨q, hq⟩ := (SimpleGraph.Walk.reachable p).exists_walk_length_eq_dist
    rw [← hq]; exact hammingDist_le_length hG q

/-- Distances between colours whose words are equal only when the colours are. -/
theorem dist_eq_hammingDist' (hG : IsCubeGraph w G) (hw : Function.Surjective w) {x x' : X}
    (hrep : w x = w x' → x = x') : G.dist x x' = hammingDist (w x) (w x') := by
  by_cases h : w x = w x'
  · obtain rfl := hrep h
    simp
  · exact dist_eq_hammingDist hG hw h

/-- **The rule of Step 5**: the bit `j` of `x` is set when its representative is
nearer to the neighbour `o_j` than to the root `o`. -/
def distanceWord (G : SimpleGraph X) (rep : X → X) (o : X) {e' : ℕ} (nb : Fin e' → X) (x : X) :
    Fin e' → Bool :=
  fun j => decide (G.dist (rep x) (nb j) < G.dist (rep x) o)

/-- With representatives `rep` of the classes of words, a root `o` among them,
and neighbours `o_j` among them whose words are those of `o` with the bit
`π j` flipped, the rule reads the word of `x` plus that of `o`, permuted. -/
theorem distanceWord_eq (hG : IsCubeGraph w G) (hw : Function.Surjective w) (rep : X → X)
    (hrep : ∀ x, w (rep x) = w x) (o : X) (ho : ∀ x, w (rep x) = w o → rep x = o)
    {e' : ℕ} (nb : Fin e' → X) (hnb : ∀ x j, w (rep x) = w (nb j) → rep x = nb j)
    (π : Fin e' → E) (hπ : ∀ j, w (nb j) = flipBit (w o) (π j)) (x : X) (j : Fin e') :
    distanceWord G rep o nb x j = xor (w x (π j)) (w o (π j)) := by
  have d1 : G.dist (rep x) (nb j) = hammingDist (w x) (w (nb j)) := by
    rw [← hrep x]
    exact dist_eq_hammingDist' hG hw (hnb x j)
  have d2 : G.dist (rep x) o = hammingDist (w x) (w o) := by
    rw [← hrep x]
    exact dist_eq_hammingDist' hG hw (ho x)
  unfold distanceWord
  rw [d1, d2, hπ]
  have key := flipBit_lt_iff (w x) (w o) (π j)
  simp only [key]
  cases w x (π j) <;> cases w o (π j) <;> simp

end SymPlGH.Paper.Procedure
