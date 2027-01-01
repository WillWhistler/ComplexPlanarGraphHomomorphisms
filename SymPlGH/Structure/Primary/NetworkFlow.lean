module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Abel
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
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
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Flows with prescribed divergence

See Lemma 10.3 (at each other row, from the leaves to the root, the transfer to
its parent gives that row its required residue, and the terminal absorbs the total). On a
finite graph in which every vertex reaches a set of sinks, every demand at the vertices
outside the sinks is the divergence of some flow on the edges, with values in any additive
group. The proof makes one vertex next to a sink into a sink, solves the smaller problem and
corrects the flow on the edge to the sink.

* `exists_flow`: the statement for a set of sinks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open scoped Classical BigOperators

variable {W D : Type} [Fintype W] [Fintype D] (s t : D → W)

/-- Two vertices joined by an edge in either direction. -/
def Joined (u v : W) : Prop := ∃ d, (s d = u ∧ t d = v) ∨ (s d = v ∧ t d = u)

/-- The divergence of a flow at a vertex: outflow minus inflow. -/
def divergence {R : Type} [AddCommGroup R] (f : D → R) (w : W) : R :=
  (∑ d ∈ Finset.univ.filter (fun d => s d = w), f d) - ∑ d ∈ Finset.univ.filter (fun d => t d = w), f d

omit [Fintype W] [Fintype D] in
/-- A path from outside a finite set to a point of the set crosses it along some edge with one end
    outside and one end inside. -/
theorem exists_crossing (S : Finset W) {w : W} (hw : w ∉ S) {z : W} (hz : z ∈ S)
    (path : Relation.ReflTransGen (Joined s t) w z) :
    ∃ u v d, u ∉ S ∧ v ∈ S ∧ ((s d = u ∧ t d = v) ∨ (s d = v ∧ t d = u)) := by
  induction path with
  | refl => exact absurd hz hw
  | @tail b c _ step ih =>
      by_cases hb : b ∈ S
      · exact ih hb
      · obtain ⟨d, hd⟩ := step
        exact ⟨b, c, d, hb, hz, hd⟩

omit [Fintype W] in
/-- Adding a value on one edge changes the divergence at its two ends. -/
theorem divergence_add_single {R : Type} [AddCommGroup R] (f : D → R) (d0 : D) (δ : R) (w : W) :
    divergence s t (f + Pi.single d0 δ) w =
      divergence s t f w + ((if s d0 = w then δ else 0) - if t d0 = w then δ else 0) := by
  have single (p : D → Prop) [DecidablePred p] :
      (∑ x ∈ Finset.univ.filter p, Pi.single d0 δ x) = if p d0 then δ else 0 := by
    by_cases h : p d0
    · rw [Finset.sum_eq_single d0 (fun b _ hb => by simp [hb])
        (fun h' => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) h')]
      simp [h]
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun x hx => ?_
      have : x ≠ d0 := fun e => h (e ▸ (Finset.mem_filter.mp hx).2)
      simp [this]
  unfold divergence
  simp only [Pi.add_apply, Finset.sum_add_distrib, single]
  abel

/-- **Flows with prescribed divergence.** If every vertex reaches a sink, every demand outside
the sinks is the divergence of a flow. -/
theorem exists_flow {R : Type} [AddCommGroup R] (demand : W → R) :
    ∀ (k : ℕ) (S : Finset W), (Finset.univ \ S).card = k →
      (∀ w, ∃ z ∈ S, Relation.ReflTransGen (Joined s t) w z) →
      ∃ f : D → R, ∀ w, w ∉ S → divergence s t f w = demand w := by
  intro k
  induction k with
  | zero =>
      intro S card _
      refine ⟨0, fun w hw => absurd ?_ hw⟩
      have : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp card
      by_contra h
      have : w ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
      simp_all
  | succ k ih =>
      intro S card reach
      obtain ⟨w0, hw0⟩ : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
      have w0S : w0 ∉ S := (Finset.mem_sdiff.mp hw0).2
      obtain ⟨z, hz, path⟩ := reach w0
      obtain ⟨u, v, d0, hu, hv, hd⟩ := exists_crossing s t S w0S hz path
      have card' : (Finset.univ \ insert u S).card = k := by
        have sub : Finset.univ \ insert u S = (Finset.univ \ S).erase u := by
          ext x
          simp [Finset.mem_sdiff, Finset.mem_erase]
        rw [sub, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩), card]
        rfl
      obtain ⟨f, hf⟩ := ih (insert u S) card' (fun w => by
        obtain ⟨z, hz, p⟩ := reach w
        exact ⟨z, Finset.mem_insert_of_mem hz, p⟩)
      have uv : u ≠ v := fun e => hu (e ▸ hv)
      rcases hd with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · let δ := demand u - divergence s t f u
        refine ⟨f + Pi.single d0 δ, fun w hw => ?_⟩
        rw [divergence_add_single]
        by_cases wu : w = u
        · subst wu
          have : t d0 ≠ w := by rw [ht]; exact Ne.symm uv
          rw [ite_eq_left hs, ite_eq_right this]
          simp [δ]
        · have hwS : w ∉ insert u S := by simp [wu, hw]
          have h1 : s d0 ≠ w := by rw [hs]; exact Ne.symm wu
          have h2 : t d0 ≠ w := by rw [ht]; exact fun e => hw (e ▸ hv)
          rw [ite_eq_right h1, ite_eq_right h2, hf w hwS]
          simp
      · let δ := divergence s t f u - demand u
        refine ⟨f + Pi.single d0 δ, fun w hw => ?_⟩
        rw [divergence_add_single]
        by_cases wu : w = u
        · subst wu
          have : s d0 ≠ w := by rw [hs]; exact Ne.symm uv
          rw [ite_eq_right this, ite_eq_left ht]
          simp [δ]
        · have hwS : w ∉ insert u S := by simp [wu, hw]
          have h1 : s d0 ≠ w := by rw [hs]; exact fun e => hw (e ▸ hv)
          have h2 : t d0 ≠ w := by rw [ht]; exact Ne.symm wu
          rw [ite_eq_right h1, ite_eq_right h2, hf w hwS]
          simp

end SymPlGH.Structure.Primary
