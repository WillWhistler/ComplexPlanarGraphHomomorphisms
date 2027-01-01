module

public import SymPlGH.Geometry.DartGraphMirror
public import SymPlGH.Hardness.Sorted.ThreadNetCharge

/-!
# Thread: the threaded map and its network graph

Theorem 29.2. `ThreadedMap` is the threaded gadget
`G^ω` as a plane map on darts, with an apex in the face of the four terminals (Lemma 29.4)
joined to the four terminals in their cyclic order, and the reading of its
vertices and edges as the rows, parts and edges of the threaded network
`H.N h`:

* the map: darts `D`, rotation `T.left`, edge involution `T.right`, plane;
  the vertex of a dart (`none` the apex, `inl p` the port `p`, `inr w` a
  private vertex), whose fibres are the cycles of the rotation; the apex
  darts ending at the ports `0, 1, 2, 3`, in the reverse rotation order at
  the apex (the order of the corners of the face `T.left * T.right` in
  which the apex is placed);
* the kinds of the edges: `0` a `K`-edge of sign `+`, `1` of sign `-` (the
  bundle of a signed edge of Section 51, one edge), `2` a column tie, `3` a block tie, `4` an
  apex edge;
* `role`: the non-apex vertices are the old rows, the thread rows and the
  parts of `H.N h`, the ports being `r₁, ρ_0, r₂, ρ_h` in the order `π`;
* the `K`-darts at the part `i` (`kDarts i`) carry exactly the edges of the
  part, with the row at their other end (`kRowOf`) and their sign;
* the column ties join parts of one column and connect the parts of every
  column; every column has a part;
* the block ties `ρ_m — λ_m` (`tieDart m` at `ρ_m`).

`ThreadedMap.net` is the network graph (`ThreadNet`) of the map without
the apex, and `ThreadedMap.drawing` its ordered-boundary drawing.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Thread

open Finset SymPlGH.Hardness.Sorted.Channel PlanarHom SymPlGH SymPlGH.DartGraph
open SymPlGH.Source

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K} [Fintype κ] [DecidableEq κ]

/-- **The threaded map** (Theorem 29.2 and Lemma 29.4): the plane threaded gadget with
the apex at its four terminals, read as the threaded network `H.N h`. -/
structure ThreadedMap (O : OldRows ι) {h : ℕ} (H : History κ R h O.base) (π : Fin 4 ≃ Fin 4) where
  D : Type
  [fintypeD : Fintype D]
  [decEqD : DecidableEq D]
  T : PermutationSystem D
  plane : T.planarEulerMeasure = 0
  inv : Function.Involutive T.right
  fix : ∀ z, T.right z ≠ z
  W : Type
  [fintypeW : Fintype W]
  [decEqW : DecidableEq W]
  vtx : D → Option (Fin 4 ⊕ W)
  host : ∀ a b, T.left.SameCycle a b ↔ vtx a = vtx b
  apexDart : Fin 4 → D
  apex_rot : ∀ i, T.left (apexDart (i + 1)) = apexDart i
  apex_vtx : ∀ z, vtx z = none ↔ ∃ i, z = apexDart i
  apex_dst : ∀ i, vtx (T.right (apexDart i)) = some (.inl i)
  kind : D → Fin 5
  kind_right : ∀ z, kind (T.right z) = kind z
  kind_apex : ∀ z, kind z = 4 ↔ (vtx z = none ∨ vtx (T.right z) = none)
  role : Fin 4 ⊕ W ≃ RowIx O.base h ⊕ Fin (H.N h).length
  role_port : ∀ p, role (.inl p) = .inl (canonRow O h (π p))
  k_part : ∀ z, (kind z = 0 ∨ kind z = 1) → ∀ i, vtx z = some (role.symm (.inr i)) →
    ∃ q, vtx (T.right z) = some (role.symm (.inl q))
  k_row : ∀ z, (kind z = 0 ∨ kind z = 1) → ∀ q, vtx z = some (role.symm (.inl q)) →
    ∃ i, vtx (T.right z) = some (role.symm (.inr i))
  kDarts : Fin (H.N h).length → List D
  kDarts_nodup : ∀ i, (kDarts i).Nodup
  kDarts_mem : ∀ i z, z ∈ kDarts i ↔ (kind z = 0 ∨ kind z = 1) ∧ vtx z = some (role.symm (.inr i))
  kRowOf : D → RowIx O.base h
  kRowOf_spec : ∀ i z, z ∈ kDarts i → vtx (T.right z) = some (role.symm (.inl (kRowOf z)))
  kDarts_edges : ∀ i, ((kDarts i).map fun z => (rowNat (kRowOf z), decide (kind z = 0))).Perm
    (H.N h)[i].edgesOf
  t_part : ∀ z, kind z = 2 → ∃ i, vtx z = some (role.symm (.inr i))
  t_col : ∀ z i j, kind z = 2 → vtx z = some (role.symm (.inr i)) →
    vtx (T.right z) = some (role.symm (.inr j)) → (H.N h)[i].colOf = (H.N h)[j].colOf
  t_conn : ∀ i j : Fin (H.N h).length, (H.N h)[i].colOf = (H.N h)[j].colOf →
    Relation.EqvGen (fun i j => ∃ z, kind z = 2 ∧ vtx z = some (role.symm (.inr i)) ∧
      vtx (T.right z) = some (role.symm (.inr j))) i j
  col_used : ∀ q : κ, ∃ i : Fin (H.N h).length, (H.N h)[i].colOf = q
  tieDart : Fin (h + 1) → D
  tie_kind : ∀ m, kind (tieDart m) = 3
  tie_src : ∀ m, vtx (tieDart m) = some (role.symm (.inl (.inr m)))
  tie_dst : ∀ m, vtx (T.right (tieDart m)) = some (role.symm (.inl (rowOfNat O.base h (H.hub' m))))
  tie_all : ∀ z, kind z = 3 → ∃ m, z = tieDart m ∨ z = T.right (tieDart m)
  threaded : Threaded H
  stages : 0 < h

attribute [instance] ThreadedMap.fintypeD ThreadedMap.decEqD ThreadedMap.fintypeW ThreadedMap.decEqW

namespace ThreadedMap

variable {O : OldRows ι} {h : ℕ} {H : History κ R h O.base} {π : Fin 4 ≃ Fin 4}
  (M : ThreadedMap O H π)

/-- After a step, the part list is nonempty. -/
theorem _root_.SymPlGH.Hardness.Sorted.Thread.Step.length_pos {N N' : List (Part ι κ)} {f t : Edge}
    {r r' : ℕ} (hs : Step N N' f t r r') : 0 < N'.length := by
  cases hs <;> simp

include M in
/-- The network has a part. -/
theorem length_pos : 0 < (H.N h).length := by
  have hh := M.stages
  have := (H.step (h - 1) (by omega)).length_pos
  rwa [show h - 1 + 1 = h by omega] at this

/-- A dart at a row. -/
def IsRow (z : M.D) : Prop := ∃ q, M.vtx z = some (M.role.symm (.inl q))

instance (z : M.D) : Decidable (M.IsRow z) := by unfold IsRow; infer_instance

/-- **The orientation of the edges**: apex edges from the apex, `K`-edges
from the row, ties by a fixed enumeration of the darts. -/
def orient (z : M.D) : Bool :=
  if M.kind z = 4 then decide (M.vtx z = none)
  else if M.kind z = 0 ∨ M.kind z = 1 then decide (M.IsRow z)
  else decide (Fintype.equivFin M.D z < Fintype.equivFin M.D (M.T.right z))

/-- Every dart off the apex has a vertex. -/
theorem vtx_ne_none {z : M.D} (hz : M.kind z ≠ 4) : M.vtx z ≠ none :=
  fun h0 => hz ((M.kind_apex z).mpr (Or.inl h0))

/-- The partner of every dart off the apex has a vertex. -/
theorem vtx_right_ne_none {z : M.D} (hz : M.kind z ≠ 4) : M.vtx (M.T.right z) ≠ none :=
  fun h0 => hz ((M.kind_apex z).mpr (Or.inr h0))

/-- Every vertex of the threaded map is a port or a private vertex. -/
theorem role_cases (v : Fin 4 ⊕ M.W) :
    (∃ q, v = M.role.symm (.inl q)) ∨ ∃ i, v = M.role.symm (.inr i) := by
  rcases hv : M.role v with q | i
  · exact Or.inl ⟨q, by rw [← hv, Equiv.symm_apply_apply]⟩
  · exact Or.inr ⟨i, by rw [← hv, Equiv.symm_apply_apply]⟩

/-- For a dart of kind zero or one, exactly one of it and its partner lies at a row. -/
theorem isRow_right {z : M.D} (hk : M.kind z = 0 ∨ M.kind z = 1) :
    M.IsRow (M.T.right z) ↔ ¬ M.IsRow z := by
  have hz4 : M.kind z ≠ 4 := by rcases hk with h | h <;> rw [h] <;> decide
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (M.vtx_ne_none hz4)
  rcases M.role_cases v with ⟨q, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨i, hi⟩ := M.k_row z hk q hv
    constructor
    · rintro ⟨q', hq'⟩
      rw [hi] at hq'
      exact absurd (M.role.symm.injective (Option.some_injective _ hq')) (by simp)
    · intro hn; exact absurd ⟨q, hv⟩ hn
  · obtain ⟨q, hq⟩ := M.k_part z hk i hv
    refine ⟨fun _ => ?_, fun _ => ⟨q, hq⟩⟩
    rintro ⟨q', hq'⟩
    rw [hv] at hq'
    exact absurd (M.role.symm.injective (Option.some_injective _ hq')) (by simp)

/-- Edge partners have opposite orientations. -/
theorem orient_right (z : M.D) : M.orient (M.T.right z) = !M.orient z := by
  unfold orient
  rw [M.kind_right]
  by_cases h4 : M.kind z = 4
  · rw [ite_eq_left h4, ite_eq_left h4]
    rcases (M.kind_apex z).mp h4 with h0 | h0
    · obtain ⟨i, rfl⟩ := (M.apex_vtx _).mp h0
      simp [h0, M.apex_dst]
    · have : M.vtx z ≠ none := by
        intro hz
        obtain ⟨i, rfl⟩ := (M.apex_vtx _).mp hz
        rw [M.apex_dst] at h0; cases h0
      simp [h0, this]
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases hk : M.kind z = 0 ∨ M.kind z = 1
  · rw [ite_eq_left hk, ite_eq_left hk, ← decide_not]
    exact decide_eq_decide.mpr (M.isRow_right hk)
  rw [ite_eq_right hk, ite_eq_right hk]
  have hne : Fintype.equivFin M.D z ≠ Fintype.equivFin M.D (M.T.right z) :=
    fun h' => M.fix z ((Fintype.equivFin M.D).injective h').symm
  rw [M.inv z]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · simp [hlt, not_lt_of_gt hlt]
  · simp [hlt, not_lt_of_gt hlt]

/-- Every apex dart is oriented positively. -/
theorem orient_apex (i : Fin 4) : M.orient (M.apexDart i) = true := by
  have h0 : M.vtx (M.apexDart i) = none := (M.apex_vtx _).mpr ⟨i, rfl⟩
  have h4 : M.kind (M.apexDart i) = 4 := (M.kind_apex _).mpr (Or.inl h0)
  simp [orient, h4, h0]

/-- The multigraph of the map, with the apex. -/
abbrev graph0 : MultiGraph (Option (Fin 4 ⊕ M.W)) (OEdge M.orient) := dartGraph M.T M.orient M.vtx

/-- The edges away from the apex. -/
abbrev Edge' : Type := {e : OEdge M.orient // M.graph0.src e ≠ none ∧ M.graph0.dst e ≠ none}

/-- **The drawing of the threaded gadget**: the graph without the apex has
an ordered-boundary drawing with the ports in the order of the apex. -/
theorem drawing : Nonempty (OrderedBoundaryDrawing (apexFreeGraph M.graph0)) :=
  dartGraph_orderedBoundaryDrawing_rev M.inv M.orient_right M.host M.apexDart M.apex_rot M.apex_vtx
    M.apex_dst M.orient_apex M.plane

end ThreadedMap

end SymPlGH.Hardness.Sorted.Thread
