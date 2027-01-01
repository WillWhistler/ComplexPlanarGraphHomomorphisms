module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# A connected graph of degree at most two has at most two ends (Lemma 14.36)

Let a symmetric relation `R` be given, a point `x`, and a finite set holding every point reached from `x`. If every
point reached from `x` has at most two neighbours other than itself, then at most two of the points reached from `x`
have at most one neighbour other than itself (`three_ends_false`): a connected graph on `n` points has at least
`n - 1` edges, and the degrees add up to twice the number of edges.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Classical

section Graph

variable {α : Type} (R : α → α → Prop)

/-- **The neighbours of a point are at most two.** -/
def AtMostTwoNbrs (v : α) : Prop :=
  ∀ y₁ y₂ y₃, R v y₁ → R v y₂ → R v y₃ → y₁ ≠ v → y₂ ≠ v → y₃ ≠ v → y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃

/-- **The neighbours of a point are at most one.** -/
def AtMostOneNbr (v : α) : Prop :=
  ∀ y₁ y₂, R v y₁ → R v y₂ → y₁ ≠ v → y₂ ≠ v → y₁ = y₂

variable {R}

/-- **Three ends in one component of a graph of degree at most two are impossible.** -/
theorem three_ends_false (hsymm : ∀ a b, R a b → R b a) {x : α} (U : Finset α)
    (hU : ∀ y, Relation.ReflTransGen R x y → y ∈ U)
    (hdeg : ∀ v, Relation.ReflTransGen R x v → AtMostTwoNbrs R v)
    {a b c : α} (ha : Relation.ReflTransGen R x a) (hb : Relation.ReflTransGen R x b)
    (hc : Relation.ReflTransGen R x c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha1 : AtMostOneNbr R a) (hb1 : AtMostOneNbr R b) (hc1 : AtMostOneNbr R c) : False := by
  let V := {y : α // y ∈ U ∧ Relation.ReflTransGen R x y}
  have : Fintype V := Fintype.subtype (U.filter fun y => Relation.ReflTransGen R x y)
    (fun y => by simp only [Finset.mem_filter])
  let G : SimpleGraph V :=
    { Adj := fun u w => u ≠ w ∧ R u.1 w.1
      symm := ⟨fun u w h => ⟨h.1.symm, hsymm _ _ h.2⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  let x' : V := ⟨x, hU x Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  have hreach : ∀ y (hy : Relation.ReflTransGen R x y), G.Reachable x' ⟨y, hU y hy, hy⟩ := by
    intro y hy
    induction hy with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail u w huv hR ih =>
        refine ih.trans ?_
        by_cases e : u = w
        · subst e; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ⟨fun h => e (congrArg Subtype.val h), hR⟩
  have : Nonempty V := ⟨x'⟩
  have hconn : G.Connected := by
    refine ⟨fun u w => ?_⟩
    exact (hreach u.1 u.2.2).symm.trans (hreach w.1 w.2.2)
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hcard
  -- the degrees
  have hdeg2 : ∀ v : V, G.degree v ≤ 2 := by
    intro v
    by_contra hlt
    push Not at hlt
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hlt
    obtain ⟨s, hs, hs3⟩ := Finset.exists_subset_card_eq (show 3 ≤ (G.neighborFinset v).card by omega)
    obtain ⟨y₁, y₂, y₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hs3
    have m : ∀ y, y ∈ ({y₁, y₂, y₃} : Finset V) → G.Adj v y := fun y hy =>
      (SimpleGraph.mem_neighborFinset _ _ _).mp (hs hy)
    have a1 := m y₁ (by simp); have a2 := m y₂ (by simp); have a3 := m y₃ (by simp)
    rcases hdeg v.1 v.2.2 y₁.1 y₂.1 y₃.1 a1.2 a2.2 a3.2 (fun h => a1.1 (Subtype.ext h).symm)
      (fun h => a2.1 (Subtype.ext h).symm) (fun h => a3.1 (Subtype.ext h).symm) with e | e | e
    · exact h12 (Subtype.ext e)
    · exact h13 (Subtype.ext e)
    · exact h23 (Subtype.ext e)
  have hdeg1 : ∀ v : V, AtMostOneNbr R v.1 → G.degree v ≤ 1 := by
    intro v h1
    by_contra hlt
    push Not at hlt
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hlt
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp hlt
    have a1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₁
    have a2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₂
    exact hne (Subtype.ext (h1 _ _ a1.2 a2.2 (fun h => a1.1 (Subtype.ext h).symm)
      (fun h => a2.1 (Subtype.ext h).symm)))
  let a' : V := ⟨a, hU a ha, ha⟩
  let b' : V := ⟨b, hU b hb, hb⟩
  let c' : V := ⟨c, hU c hc, hc⟩
  let E3 : Finset V := {a', b', c'}
  have hE3 : E3.card = 3 := by
    refine Finset.card_eq_three.mpr ⟨a', b', c', ?_, ?_, ?_, rfl⟩
    · exact fun h => hab (congrArg Subtype.val h)
    · exact fun h => hac (congrArg Subtype.val h)
    · exact fun h => hbc (congrArg Subtype.val h)
  have hle : ∑ v, G.degree v ≤ ∑ v : V, (if v ∈ E3 then 1 else 2) := by
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with hv
    · simp only [E3, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hdeg1 _ ha1
      · exact hdeg1 _ hb1
      · exact hdeg1 _ hc1
    · exact hdeg2 v
  have hg : ∑ v : V, (if v ∈ E3 then 1 else 2) + 3 = 2 * Fintype.card V := by
    have h1 : ∑ v : V, (if v ∈ E3 then 1 else 2) + ∑ v : V, (if v ∈ E3 then 1 else 0) =
        ∑ v : V, 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> rfl
    have h2 : ∑ v : V, (if v ∈ E3 then 1 else 0) = 3 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one, hE3]
    rw [h2, Finset.sum_const, smul_eq_mul, Finset.card_univ] at h1
    omega
  omega

end Graph

end SymPlGH.Paper.Section14Record
