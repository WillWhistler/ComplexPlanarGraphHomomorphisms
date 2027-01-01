module

public import SymPlGH.Decision.PlaneEnumeration
public import SymPlGH.Geometry.ApexSublist

/-!
# Candidates of the negative search

The negative search enumerates graphs with two marks; it succeeds exactly at infinite type
(Theorem 7.1). A candidate lists a graph with two marks together with an apex joined
to both marks, a rotation table on the darts of that apex graph, sorts of the inner vertices
and two pairs of colours:

* vertex codes: `0`, `1` the marks, `2 + j` the inner vertex `j`, `k + 2` the apex;
* edges: the listed inner edges `e < m`, then the two apex edges `m`, `m + 1` from the apex
  to the marks `0`, `1`;
* darts: `2 e` is the source end of the edge `e`, `2 e + 1` its target end; the pairing
  exchanges them (`pairN`).

`Cand.Valid` is a finite check: the inner edges join vertex codes below `k + 2`, the rotation
table is a permutation of the darts whose orbits are exactly the darts at each vertex, and the
Euler test `MapTables.Planar` holds for the rotation and the pairing.

`Cand.graph` is the apex graph on `Option (Fin 2 ⊕ Fin k)` (`none` the apex); `Cand.map` the
combinatorial map of the rotation and the pairing, well formed (`Cand.map_wellFormed`) and
planar (`Cand.map_isPlanar`) on a valid candidate.
-/

@[expose] public section

namespace SymPlGH.Decision.Negative

open SymPlGH.Source SymPlGH.Decision.MapTables PlanarHom

/-- **A candidate**: the number `k` of inner vertices, the inner edges on vertex codes, the
sorts of the inner vertices, the rotation table of the apex graph, and two pairs of colours. -/
abbrev Cand := ℕ × List (ℕ × ℕ) × List Bool × List ℕ × (ℕ × ℕ) × (ℕ × ℕ)

/-- The other end of a dart. -/
def pairN (d : ℕ) : ℕ := if d % 2 = 0 then d + 1 else d - 1

namespace Cand

variable (c : Cand)

/-- The number of inner vertices. -/
def k : ℕ := c.1
/-- The inner edges. -/
def edges : List (ℕ × ℕ) := c.2.1
/-- The sorts of the inner vertices. -/
def sorts : List Bool := c.2.2.1
/-- The rotation table. -/
def rot : List ℕ := c.2.2.2.1
/-- The two pairs of colours. -/
def cols : (ℕ × ℕ) × (ℕ × ℕ) := c.2.2.2.2

/-- The number of inner edges. -/
def m : ℕ := c.edges.length
/-- The number of darts of the apex graph. -/
def D : ℕ := 2 * (c.m + 2)

/-- The vertex code at a dart. -/
def hostN (d : ℕ) : ℕ :=
  if d / 2 < c.m then
    (if d % 2 = 0 then (c.edges.getD (d / 2) (0, 0)).1 else (c.edges.getD (d / 2) (0, 0)).2)
  else if d % 2 = 0 then c.k + 2 else d / 2 - c.m

/-- The darts met from `a` along the rotation table in fewer than `D` steps. -/
def orbitList (a : ℕ) : List ℕ := (List.range c.D).map fun i => (entry c.rot)^[i] a

/-- The pairing table. -/
def pairTable : List ℕ := (List.range c.D).map pairN

/-- **The finite check of a candidate.** -/
def Valid : Prop :=
  (∀ p ∈ c.edges, p.1 < c.k + 2 ∧ p.2 < c.k + 2) ∧ c.rot.length = c.D ∧
    (∀ d < c.D, entry c.rot d < c.D) ∧
    (∀ d < c.D, ∀ d' < c.D, entry c.rot d = entry c.rot d' → d = d') ∧
    (∀ a < c.D, ∀ b < c.D, b ∈ c.orbitList a ↔ c.hostN a = c.hostN b) ∧
    Planar c.D c.rot c.pairTable

/-- The vertex of a vertex code. -/
def vtx (v : ℕ) : Option (Fin 2 ⊕ Fin c.k) :=
  if h : v < 2 then some (.inl ⟨v, h⟩)
  else if h' : v < c.k + 2 then some (.inr ⟨v - 2, by omega⟩) else none

/-- **The apex graph** of a candidate. -/
def graph : MultiGraph (Option (Fin 2 ⊕ Fin c.k)) (Fin (c.m + 2)) where
  src e := c.vtx (c.hostN (2 * e.val))
  dst e := c.vtx (c.hostN (2 * e.val + 1))

/-- **The map** of the rotation table and the pairing. -/
def map : MapCode where
  dartCount := c.D
  rotation d := if h : entry c.rot d.val < c.D then ⟨_, h⟩ else d
  pairing d := ⟨pairN d.val, by
    have := d.isLt
    unfold pairN D at *
    split <;> omega⟩

variable {c}

/-- The vertex numbering of a candidate is injective on numbers below `k + 3`. -/
theorem vtx_injective {a b : ℕ} (ha : a < c.k + 3) (hb : b < c.k + 3) (h : c.vtx a = c.vtx b) :
    a = b := by
  unfold vtx at h
  split_ifs at h <;> simp_all <;> omega

/-- Every in-range lookup of a candidate edge is a listed edge. -/
theorem getD_mem_edges {i : ℕ} (hi : i < c.m) : c.edges.getD i (0, 0) ∈ c.edges := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- In a valid candidate, every host number is below `k + 3`. -/
theorem hostN_lt (hv : c.Valid) {d : ℕ} (hd : d < c.D) : c.hostN d < c.k + 3 := by
  unfold hostN
  have hD : d / 2 < c.m + 2 := by unfold D at hd; omega
  split_ifs with h1 h2 h3
  · have := (hv.1 _ (getD_mem_edges h1)).1
    omega
  · have := (hv.1 _ (getD_mem_edges h1)).2
    omega
  · omega
  · omega

/-- In a valid candidate, the rotation of the map reads the rotation table. -/
theorem map_rotation_val (hv : c.Valid) (d : Fin c.map.dartCount) :
    (c.map.rotation d).val = entry c.rot d.val := by
  have h := hv.2.2.1 d.val d.isLt
  show (if h : entry c.rot d.val < c.D then (⟨_, h⟩ : Fin c.D) else d).val = _
  simp [h]

/-- The pairing of the map pairs each dart with its partner number. -/
theorem map_pairing_val (d : Fin c.map.dartCount) : (c.map.pairing d).val = pairN d.val := rfl

/-- The map of a valid candidate is well formed. -/
theorem map_wellFormed (hv : c.Valid) : c.map.WellFormed := by
  refine ⟨Finite.injective_iff_bijective.mp fun a b h => ?_, fun a => ?_, fun a h => ?_⟩
  · have := congrArg Fin.val h
    rw [map_rotation_val hv, map_rotation_val hv] at this
    exact Fin.ext (hv.2.2.2.1 a.val a.isLt b.val b.isLt this)
  · apply Fin.ext
    simp only [map_pairing_val, pairN]
    split_ifs <;> omega
  · have := congrArg Fin.val h
    simp only [map_pairing_val, pairN] at this
    split_ifs at this <;> omega

/-- The table of the rotation of a valid candidate is its rotation table. -/
theorem ofFunction_rotation (hv : c.Valid) : ofFunction c.map.rotation = c.rot := by
  apply List.ext_getElem
  · simp [ofFunction, map, hv.2.1]
  · intro i h1 h2
    simp only [ofFunction, List.getElem_ofFn]
    rw [map_rotation_val hv]
    simp [entry, List.getElem?_eq_getElem h2]

/-- The pairing table of a candidate is the table of its pairing. -/
theorem ofFunction_pairing : ofFunction c.map.pairing = c.pairTable := by
  apply List.ext_getElem
  · simp [ofFunction, map, pairTable]
  · intro i h1 h2
    simp [ofFunction, map_pairing_val, pairTable]

/-- The map of a valid candidate is planar. -/
theorem map_isPlanar (hv : c.Valid) : c.map.IsPlanar := by
  rw [← planar_iff c.map (map_wellFormed hv), ofFunction_rotation hv, ofFunction_pairing]
  exact hv.2.2.2.2.2

end Cand

end SymPlGH.Decision.Negative
