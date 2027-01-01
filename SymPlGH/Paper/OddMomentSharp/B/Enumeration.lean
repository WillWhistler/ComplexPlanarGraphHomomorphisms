module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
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
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# A finite list of representatives: the enumeration

The combinatorial part of Step 2 of the proof of Theorem 43.9. Vectors are formed by three operations: a given
vector, the juxtaposition of two vectors and a vector with a wire bent round it; a formed vector may also be
normalised. Each nonzero formed vector has a key (in the paper, its restricted passage), and the keys of the
nonzero formed vectors lie in a finite set `S`. Starting from the empty list we add a normalised vector whenever
one operation, applied to listed vectors, gives a nonzero vector with a new key. This ends after at most `|S|`
additions (`exists_saturated_list`). The resulting list has pairwise distinct keys, and every nonzero vector
obtained by one operation from it has the key of a listed vector.

The lengths: a gs vector has length at most `g ≥ 2`, a juxtaposition at most adds two lengths and a bent wire
adds two. So the listed vectors have length at most `g · 2 ^ |S|`, and a vector obtained by one operation from the
list has length at most twice that (`oneStep_len_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentSharp

variable {V P : Type*}

/-- The vectors formed from the given ones by juxtaposition, bending and normalisation. -/
inductive Formed (gs : List V) (juxt : V → V → V) (bend : V → V) (nrm : V → V) : V → Prop
  | giv {v : V} : v ∈ gs → Formed gs juxt bend nrm v
  | jux {a b : V} : Formed gs juxt bend nrm a → Formed gs juxt bend nrm b →
      Formed gs juxt bend nrm (juxt a b)
  | bnd {a : V} : Formed gs juxt bend nrm a → Formed gs juxt bend nrm (bend a)
  | nrm {a : V} : Formed gs juxt bend nrm a → Formed gs juxt bend nrm (nrm a)

/-- The vectors obtained by one operation from the vectors of a list `L`: a gs vector, the juxtaposition of two
listed vectors, or a listed vector with a wire bent round it. -/
def OneStep (gs : List V) (juxt : V → V → V) (bend : V → V) (L : List V) (v : V) : Prop :=
  v ∈ gs ∨ (∃ a ∈ L, ∃ b ∈ L, v = juxt a b) ∨ ∃ a ∈ L, v = bend a

section

variable (gs : List V) (juxt : V → V → V) (bend : V → V) (nrm : V → V)

theorem OneStep.formed {L : List V} (hL : ∀ r ∈ L, Formed gs juxt bend nrm r) {v : V}
    (hv : OneStep gs juxt bend L v) : Formed gs juxt bend nrm v := by
  rcases hv with h | ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, rfl⟩
  · exact .giv h
  · exact .jux (hL a ha) (hL b hb)
  · exact .bnd (hL a ha)

variable {gs juxt bend}

/-- **One operation at most doubles a length**: if the listed vectors have length at most `l ≥ g ≥ 2`, and the given
ones at most `g`, then a vector obtained by one operation from the list has length at most `2 l`. -/
theorem oneStep_len_le (len : V → ℕ) {g l : ℕ} (hg : 2 ≤ g) (hgl : g ≤ l) (hgiven : ∀ v ∈ gs, len v ≤ g)
    (hjuxt : ∀ a b, len (juxt a b) ≤ len a + len b) (hbend : ∀ a, len (bend a) ≤ len a + 2)
    {L : List V} (hL : ∀ r ∈ L, len r ≤ l) {v : V} (hv : OneStep gs juxt bend L v) : len v ≤ 2 * l := by
  rcases hv with h | ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, rfl⟩
  · have := hgiven v h; omega
  · have := hjuxt a b; have := hL a ha; have := hL b hb; omega
  · have := hbend a; have := hL a ha; omega

end

variable {gs : List V} {juxt : V → V → V} {bend : V → V} {nrm : V → V}
variable {nz : V → Prop} {key : V → P} {len : V → ℕ} {S : Finset P} {g : ℕ}

/-- The invariant of the enumeration. -/
private def Inv (gs : List V) (juxt : V → V → V) (bend : V → V) (nrm : V → V) (nz : V → Prop) (key : V → P)
    (len : V → ℕ) (g : ℕ) (L : List V) : Prop :=
  (L.map key).Nodup ∧
    ∀ r ∈ L, Formed gs juxt bend nrm r ∧ nz r ∧ (∃ v, r = nrm v) ∧ len r ≤ g * 2 ^ L.length

/-- A list of formed nonzero vectors with distinct keys in `S` has at most `|S|` members. -/
private theorem length_le_card [DecidableEq P] (hS : ∀ v, Formed gs juxt bend nrm v → nz v → key v ∈ S)
    {L : List V} (h : Inv gs juxt bend nrm nz key len g L) : L.length ≤ S.card := by
  have h1 : (L.map key).toFinset.card = L.length := by
    rw [List.toFinset_card_of_nodup h.1, List.length_map]
  rw [← h1]
  apply Finset.card_le_card
  intro p hp
  rw [List.mem_toFinset, List.mem_map] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  obtain ⟨hf, hnz, -⟩ := h.2 r hr
  exact hS r hf hnz

/-- One addition: a nonzero vector obtained by one operation, with a new key, is normalised and added. -/
private theorem inv_cons (hg : 2 ≤ g) (hgiven : ∀ v ∈ gs, len v ≤ g)
    (hjuxt : ∀ a b, len (juxt a b) ≤ len a + len b) (hbend : ∀ a, len (bend a) ≤ len a + 2)
    (hnrm : ∀ v, nz v → nz (nrm v) ∧ key (nrm v) = key v ∧ len (nrm v) ≤ len v)
    {L : List V} (hL : Inv gs juxt bend nrm nz key len g L) {v : V} (hv : OneStep gs juxt bend L v)
    (hnz : nz v) (hnew : ∀ r ∈ L, key r ≠ key v) :
    Inv gs juxt bend nrm nz key len g (nrm v :: L) := by
  obtain ⟨hnz', hkey, hlen⟩ := hnrm v hnz
  have hpow : g * 2 ^ L.length ≤ g * 2 ^ (L.length + 1) :=
    Nat.mul_le_mul_left g (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  have hgl : g ≤ g * 2 ^ L.length := Nat.le_mul_of_pos_right g (Nat.two_pow_pos _)
  have hvlen : len v ≤ 2 * (g * 2 ^ L.length) :=
    oneStep_len_le len hg hgl hgiven hjuxt hbend (fun r hr => ((hL.2 r hr).2.2.2)) hv
  refine ⟨?_, ?_⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, hL.1⟩
    rw [hkey, List.mem_map]
    rintro ⟨r, hr, he⟩
    exact hnew r hr he
  · intro r hr
    rw [List.length_cons]
    rcases List.mem_cons.1 hr with rfl | hr
    · refine ⟨.nrm (hv.formed gs juxt bend nrm fun r hr => (hL.2 r hr).1), hnz', ⟨v, rfl⟩, ?_⟩
      rw [pow_succ]
      calc len (nrm v) ≤ len v := hlen
        _ ≤ 2 * (g * 2 ^ L.length) := hvlen
        _ = g * (2 ^ L.length * 2) := by ring
    · obtain ⟨h1, h2, h3, h4⟩ := hL.2 r hr
      exact ⟨h1, h2, h3, h4.trans hpow⟩

private theorem saturate [DecidableEq P] (hg : 2 ≤ g) (hgiven : ∀ v ∈ gs, len v ≤ g)
    (hjuxt : ∀ a b, len (juxt a b) ≤ len a + len b) (hbend : ∀ a, len (bend a) ≤ len a + 2)
    (hnrm : ∀ v, nz v → nz (nrm v) ∧ key (nrm v) = key v ∧ len (nrm v) ≤ len v)
    (hS : ∀ v, Formed gs juxt bend nrm v → nz v → key v ∈ S) :
    ∀ k : ℕ, ∀ L : List V, Inv gs juxt bend nrm nz key len g L → S.card - L.length ≤ k →
      ∃ L' : List V, Inv gs juxt bend nrm nz key len g L' ∧
        ∀ v, OneStep gs juxt bend L' v → nz v → ∃ r ∈ L', key r = key v := by
  intro k
  induction k with
  | zero =>
    intro L hL hk
    refine ⟨L, hL, ?_⟩
    intro v hv hnz
    by_contra hne
    push Not at hne
    have h' := length_le_card hS (inv_cons hg hgiven hjuxt hbend hnrm hL hv hnz hne)
    rw [List.length_cons] at h'
    omega
  | succ k ih =>
    intro L hL hk
    by_cases hc : ∀ v, OneStep gs juxt bend L v → nz v → ∃ r ∈ L, key r = key v
    · exact ⟨L, hL, hc⟩
    · push Not at hc
      obtain ⟨v, hv, hnz, hne⟩ := hc
      have h' := inv_cons hg hgiven hjuxt hbend hnrm hL hv hnz hne
      have hlen := length_le_card hS h'
      rw [List.length_cons] at hlen
      exact ih _ h' (by rw [List.length_cons]; omega)

/-- **The enumeration of Step 2 of Theorem 43.9.** Suppose the gs vectors have length at most `g ≥ 2`, that a
juxtaposition at most adds lengths and a bent wire adds at most two, that normalisation keeps a nonzero vector
nonzero with its key and does not lengthen it, and that the keys of the nonzero formed vectors lie in a finite set
`S`. Then there is a list of normalised nonzero formed vectors with pairwise distinct keys, at most `|S|` of them,
each of length at most `g · 2 ^ |S|`, such that every nonzero vector obtained by one operation from the list has
the key of a listed vector. -/
theorem exists_saturated_list [DecidableEq P] (hg : 2 ≤ g) (hgiven : ∀ v ∈ gs, len v ≤ g)
    (hjuxt : ∀ a b, len (juxt a b) ≤ len a + len b) (hbend : ∀ a, len (bend a) ≤ len a + 2)
    (hnrm : ∀ v, nz v → nz (nrm v) ∧ key (nrm v) = key v ∧ len (nrm v) ≤ len v)
    (hS : ∀ v, Formed gs juxt bend nrm v → nz v → key v ∈ S) :
    ∃ L : List V, L.length ≤ S.card ∧ (L.map key).Nodup ∧
      (∀ r ∈ L, Formed gs juxt bend nrm r ∧ nz r ∧ (∃ v, r = nrm v) ∧ len r ≤ g * 2 ^ S.card) ∧
      ∀ v, OneStep gs juxt bend L v → nz v → ∃ r ∈ L, key r = key v := by
  have h0 : Inv gs juxt bend nrm nz key len g [] := ⟨List.nodup_nil, by simp⟩
  obtain ⟨L, hL, hc⟩ := saturate hg hgiven hjuxt hbend hnrm hS S.card [] h0 (Nat.sub_le _ _)
  have hcard := length_le_card hS hL
  refine ⟨L, hcard, hL.1, fun r hr => ?_, hc⟩
  obtain ⟨h1, h2, h3, h4⟩ := hL.2 r hr
  exact ⟨h1, h2, h3, h4.trans (Nat.mul_le_mul_left g (Nat.pow_le_pow_right (by norm_num) hcard))⟩

end SymPlGH.Paper.OddMomentSharp
