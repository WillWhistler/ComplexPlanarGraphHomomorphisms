module

public import SymPlGH.Hardness.Sorted.ThreadMap

/-!
# Thread: the network graph of the threaded map

Theorem 29.2. The multigraph of a threaded map
without its apex (`apexFreeGraph`, its edges oriented by
`ThreadedMap.orient`) is a network graph of the threaded network
(`ThreadedMap.net : ThreadNet O H π`): a `K`-edge runs from its row to its
part, and its column dart is a dart of the part (`k_edges`); the column
ties and the block ties are read off the darts.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Thread

open Finset SymPlGH.Hardness.Sorted.Channel PlanarHom SymPlGH SymPlGH.DartGraph SymPlGH.ApexCut
open SymPlGH.Source

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K} [Fintype κ] [DecidableEq κ]

namespace ThreadedMap

variable {O : OldRows ι} {h : ℕ} {H : History κ R h O.base} {π : Fin 4 ≃ Fin 4}
  (M : ThreadedMap O H π)

/-- The graph without the apex. -/
abbrev graph' : MultiGraph (Fin 4 ⊕ M.W) M.Edge' := apexFreeGraph M.graph0

/-- The source of an edge of the apex-free graph is the vertex of its dart. -/
theorem some_src (ε : M.Edge') : some (M.graph'.src ε) = M.vtx ε.1.1 := some_unwrap ε.2.1

/-- The target of an edge of the apex-free graph is the vertex of its partner dart. -/
theorem some_dst (ε : M.Edge') : some (M.graph'.dst ε) = M.vtx (M.T.right ε.1.1) :=
  some_unwrap ε.2.2

/-- No edge of the apex-free graph is an apex edge. -/
theorem kind_ne (ε : M.Edge') : M.kind ε.1.1 ≠ 4 := fun h4 => by
  rcases (M.kind_apex _).mp h4 with h0 | h0
  · exact ε.2.1 h0
  · exact ε.2.2 h0

/-- The kind of an edge away from the apex. -/
def kind' (ε : M.Edge') : Fin 4 := ⟨(M.kind ε.1.1).val, by
  have := M.kind_ne ε
  have h5 := (M.kind ε.1.1).isLt
  have : (M.kind ε.1.1).val ≠ 4 := fun h' => this (Fin.ext h')
  omega⟩

/-- The kind of an edge of the apex-free graph is the kind of its dart. -/
theorem kind'_eq (ε : M.Edge') (j : Fin 4) : M.kind' ε = j ↔ M.kind ε.1.1 = j.castSucc := by
  simp [kind', Fin.ext_iff]

/-- The edge of a dart oriented from it. -/
def mkEdge (d : M.D) (ho : M.orient d = true) (h4 : M.kind d ≠ 4) : M.Edge' :=
  ⟨⟨d, ho⟩, M.vtx_ne_none h4, M.vtx_right_ne_none h4⟩

/-- Two edges of the apex-free graph with the same dart are equal. -/
theorem edge_ext {ε ε' : M.Edge'} (h' : ε.1.1 = ε'.1.1) : ε = ε' :=
  Subtype.ext (Subtype.ext h')

/-- The row of a vertex. -/
def rowOf (v : Fin 4 ⊕ M.W) : RowIx O.base h :=
  match M.role v with
  | .inl q => q
  | .inr _ => .inr 0

/-- The part of a vertex. -/
def partOf (v : Fin 4 ⊕ M.W) : Fin (H.N h).length :=
  match M.role v with
  | .inr i => i
  | .inl _ => ⟨0, M.length_pos⟩

/-- The row of the vertex of a row index is that index. -/
theorem rowOf_symm (q : RowIx O.base h) : M.rowOf (M.role.symm (.inl q)) = q := by
  simp [rowOf]

/-- The part of the vertex of a part index is that index. -/
theorem partOf_symm (i : Fin (H.N h).length) : M.partOf (M.role.symm (.inr i)) = i := by
  simp [partOf]

/-- An edge whose dart has a given vertex has that vertex as source. -/
theorem src_eq {ε : M.Edge'} {x : RowIx O.base h ⊕ Fin (H.N h).length}
    (hx : M.vtx ε.1.1 = some (M.role.symm x)) : M.graph'.src ε = M.role.symm x :=
  Option.some_injective _ ((M.some_src ε).trans hx)

/-- An edge whose partner dart has a given vertex has that vertex as target. -/
theorem dst_eq {ε : M.Edge'} {x : RowIx O.base h ⊕ Fin (H.N h).length}
    (hx : M.vtx (M.T.right ε.1.1) = some (M.role.symm x)) : M.graph'.dst ε = M.role.symm x :=
  Option.some_injective _ ((M.some_dst ε).trans hx)

/-- The part of a dart at a part. -/
def pidx (z : M.D) : Fin (H.N h).length :=
  match M.vtx z with
  | some v => M.partOf v
  | none => ⟨0, M.length_pos⟩

/-- A dart at the vertex of part `i` has part index `i`. -/
theorem pidx_eq {z : M.D} {i : Fin (H.N h).length} (hz : M.vtx z = some (M.role.symm (.inr i))) :
    M.pidx z = i := by
  simp [pidx, hz, partOf_symm]

/-- An edge of kind zero or one comes from a dart of kind zero or one. -/
theorem isK_of {ε : M.Edge'} (hk : M.kind' ε = 0 ∨ M.kind' ε = 1) :
    M.kind ε.1.1 = 0 ∨ M.kind ε.1.1 = 1 := by
  rcases hk with hk | hk
  · exact Or.inl ((M.kind'_eq ε 0).mp hk)
  · exact Or.inr ((M.kind'_eq ε 1).mp hk)

/-- The dart of a `K`-edge is at its row. -/
theorem isRow_of {ε : M.Edge'} (hk : M.kind ε.1.1 = 0 ∨ M.kind ε.1.1 = 1) : M.IsRow ε.1.1 := by
  have ho := ε.1.2
  have h4 : M.kind ε.1.1 ≠ 4 := M.kind_ne ε
  simp only [orient, h4, ↓reduceIte, hk, decide_eq_true_eq] at ho
  exact ho

/-! ### Block ties -/

/-- Tie darts are not apex darts. -/
theorem tie_ne4 (m : Fin (h + 1)) : M.kind (M.tieDart m) ≠ 4 := by rw [M.tie_kind]; decide

/-- Partners of tie darts are not apex darts. -/
theorem tie_right_ne4 (m : Fin (h + 1)) : M.kind (M.T.right (M.tieDart m)) ≠ 4 := by
  rw [M.kind_right, M.tie_kind]; decide

/-- The edge of the block tie of `ρ_m`. -/
def tieEdge (m : Fin (h + 1)) : M.Edge' :=
  if ho : M.orient (M.tieDart m) = true then M.mkEdge _ ho (M.tie_ne4 m)
  else M.mkEdge (M.T.right (M.tieDart m)) (by rw [M.orient_right]; simpa using ho) (M.tie_right_ne4 m)

/-- The tie edge has the tie dart or its partner as its dart, according to orientation. -/
theorem tieEdge_cases (m : Fin (h + 1)) :
    ((M.tieEdge m).1.1 = M.tieDart m ∧ M.orient (M.tieDart m) = true) ∨
      ((M.tieEdge m).1.1 = M.T.right (M.tieDart m) ∧ M.orient (M.tieDart m) = false) := by
  unfold tieEdge
  split_ifs with ho
  · exact Or.inl ⟨rfl, ho⟩
  · exact Or.inr ⟨rfl, by simpa using ho⟩

/-- The tie darts are injective in the stage. -/
theorem tieDart_inj {m m' : Fin (h + 1)} (he : M.tieDart m = M.tieDart m') : m = m' := by
  have := M.tie_src m
  rw [he, M.tie_src m'] at this
  have := M.role.symm.injective (Option.some_injective _ this)
  simp only [Sum.inl.injEq, Sum.inr.injEq] at this
  exact this.symm

include M in
/-- The row number of the hub row is the hub. -/
theorem hub_row (m : Fin (h + 1)) : rowNat (rowOfNat O.base h (H.hub' m)) = H.hub' m := by
  have := M.threaded.hub_lt m (Fin.is_le m)
  exact rowNat_rowOfNat (by omega)

/-- No tie dart is the partner of a tie dart. -/
theorem tieDart_ne_right (m m' : Fin (h + 1)) : M.tieDart m ≠ M.T.right (M.tieDart m') := by
  intro he
  have he' : M.T.right (M.tieDart m) = M.tieDart m' := by rw [he, M.inv]
  have v1 := M.tie_src m
  rw [he, M.tie_dst m'] at v1
  have v2 := M.tie_src m'
  rw [← he', M.tie_dst m] at v2
  have r1 := congrArg rowNat (Sum.inl.inj (M.role.symm.injective (Option.some_injective _ v1)))
  have r2 := congrArg rowNat (Sum.inl.inj (M.role.symm.injective (Option.some_injective _ v2)))
  rw [M.hub_row] at r1 r2
  simp only [rowNat] at r1 r2
  have h1 := M.threaded.hub_lt m (Fin.is_le m)
  have h2 := M.threaded.hub_lt m' (Fin.is_le m')
  omega

/-- The tie edges are injective in the stage. -/
theorem tieEdge_inj : Function.Injective M.tieEdge := by
  intro m m' he
  have hd := congrArg (fun ε : M.Edge' => ε.1.1) he
  rcases M.tieEdge_cases m with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rcases M.tieEdge_cases m' with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] at hd
  · exact M.tieDart_inj hd
  · exact absurd hd (M.tieDart_ne_right m m')
  · exact absurd hd.symm (M.tieDart_ne_right m' m)
  · exact M.tieDart_inj (M.T.right.injective hd)

/-! ### Column ties -/

/-- Parts connected through darts of kind two are connected through edges of kind two. -/
theorem conn_edges {i j : Fin (H.N h).length}
    (hr : Relation.EqvGen (fun i j => ∃ z, M.kind z = 2 ∧ M.vtx z = some (M.role.symm (.inr i)) ∧
      M.vtx (M.T.right z) = some (M.role.symm (.inr j))) i j) :
    Relation.EqvGen (fun i j => ∃ ε : M.Edge', M.kind' ε = 2 ∧ M.partOf (M.graph'.src ε) = i ∧
      M.partOf (M.graph'.dst ε) = j) i j := by
  induction hr with
  | rel i j hz =>
    obtain ⟨z, hk, hi, hj⟩ := hz
    have h4 : M.kind z ≠ 4 := by rw [hk]; decide
    by_cases ho : M.orient z = true
    · refine Relation.EqvGen.rel _ _ ⟨M.mkEdge z ho h4, (M.kind'_eq _ 2).mpr hk, ?_, ?_⟩
      · rw [M.src_eq (ε := M.mkEdge z ho h4) hi, partOf_symm]
      · rw [M.dst_eq (ε := M.mkEdge z ho h4) hj, partOf_symm]
    · have ho' : M.orient (M.T.right z) = true := by rw [M.orient_right]; simpa using ho
      have h4' : M.kind (M.T.right z) ≠ 4 := by rw [M.kind_right]; exact h4
      refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        ⟨M.mkEdge _ ho' h4', (M.kind'_eq _ 2).mpr (by rw [mkEdge]; simp [M.kind_right, hk]), ?_, ?_⟩)
      · rw [M.src_eq (ε := M.mkEdge _ ho' h4') hj, partOf_symm]
      · rw [M.dst_eq (ε := M.mkEdge _ ho' h4') (by simp only [mkEdge]; rw [M.inv]; exact hi),
          partOf_symm]
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ### The `K`-edges -/

/-- The edge of a `K`-dart, read at the part. -/
def keyOf (z : M.D) : Edge := (rowNat (M.kRowOf z), decide (M.kind z = 0))

/-- A product over the `K`-edges is a product over the edges of the parts. -/
theorem k_edges_prod (Mo : Type) [CommMonoid Mo] (φ : Fin (H.N h).length × Edge → Mo) :
    ∏ ε ∈ univ.filter (fun ε : M.Edge' => M.kind' ε = 0 ∨ M.kind' ε = 1),
        φ (M.partOf (M.graph'.dst ε), (rowNat (M.rowOf (M.graph'.src ε)), decide (M.kind' ε = 0))) =
      ∏ i : Fin (H.N h).length, ((H.N h)[i].edgesOf.map fun x => φ (i, x)).prod := by
  -- the parts, dart by dart
  have hpart : ∀ i : Fin (H.N h).length, ((H.N h)[i].edgesOf.map fun x => φ (i, x)).prod =
      ∏ z ∈ univ.filter (fun z => (M.kind z = 0 ∨ M.kind z = 1) ∧ M.vtx z = some (M.role.symm (.inr i))),
        φ (i, M.keyOf z) := by
    intro i
    rw [← ((M.kDarts_edges i).map fun x => φ (i, x)).prod_eq, List.map_map,
      ← List.prod_toFinset _ (M.kDarts_nodup i)]
    refine Finset.prod_congr ?_ fun z _ => rfl
    ext z
    simp [M.kDarts_mem]
  simp_rw [hpart]
  -- the column darts of the `K`-edges
  let Q : M.D → Prop := fun z => (M.kind z = 0 ∨ M.kind z = 1) ∧ ¬ M.IsRow z
  have hfib : ∀ i : Fin (H.N h).length,
      univ.filter (fun z => (M.kind z = 0 ∨ M.kind z = 1) ∧ M.vtx z = some (M.role.symm (.inr i))) =
        (univ.filter Q).filter (fun z => M.pidx z = i) := by
    intro i
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q]
    constructor
    · rintro ⟨hk, hz⟩
      refine ⟨⟨hk, ?_⟩, M.pidx_eq hz⟩
      rintro ⟨q, hq⟩
      rw [hz] at hq
      exact absurd (M.role.symm.injective (Option.some_injective _ hq)) (by simp)
    · rintro ⟨⟨hk, hr⟩, hp⟩
      have h4 : M.kind z ≠ 4 := by rcases hk with hk | hk <;> rw [hk] <;> decide
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (M.vtx_ne_none h4)
      rcases M.role_cases v with ⟨q, rfl⟩ | ⟨i', rfl⟩
      · exact absurd ⟨q, hv⟩ hr
      · rw [M.pidx_eq hv] at hp
        subst hp
        exact ⟨hk, hv⟩
  simp_rw [hfib]
  rw [show (∏ i : Fin (H.N h).length, ∏ z ∈ (univ.filter Q).filter (fun z => M.pidx z = i),
      φ (i, M.keyOf z)) = ∏ i : Fin (H.N h).length, ∏ z ∈ (univ.filter Q).filter (fun z => M.pidx z = i),
      φ (M.pidx z, M.keyOf z) from Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun z hz => by
        rw [(Finset.mem_filter.mp hz).2],
    Finset.prod_fiberwise (univ.filter Q) M.pidx (fun z => φ (M.pidx z, M.keyOf z))]
  -- the bijection from the edges to their column darts
  symm
  refine Finset.prod_bij' (fun z hz => M.mkEdge (M.T.right z) ?_ ?_)
    (fun ε _ => M.T.right ε.1.1) ?_ ?_ ?_ ?_ ?_
  · have hz' := (Finset.mem_filter.mp hz).2
    have h4 : M.kind z ≠ 4 := by rcases hz'.1 with hk | hk <;> rw [hk] <;> decide
    simp only [orient, M.kind_right, h4, ↓reduceIte, hz'.1, decide_eq_true_eq]
    exact (M.isRow_right hz'.1).mpr hz'.2
  · rw [M.kind_right]; rcases (Finset.mem_filter.mp hz).2.1 with hk | hk <;> rw [hk] <;> decide
  · intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, kind'_eq, mkEdge, M.kind_right]
    exact hz'.1
  · intro ε hε
    have hk := M.isK_of (Finset.mem_filter.mp hε).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, M.kind_right]
    exact ⟨hk, (M.isRow_right hk).not.mpr (not_not.mpr (M.isRow_of hk)) |> fun h' => by
      intro hr; exact (M.isRow_right hk).mp hr (M.isRow_of hk)⟩
  · intro z hz
    simp [mkEdge, M.inv z]
  · intro ε hε
    apply M.edge_ext
    simp [mkEdge, M.inv ε.1.1]
  · intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    have h4 : M.kind z ≠ 4 := by rcases hz'.1 with hk | hk <;> rw [hk] <;> decide
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (M.vtx_ne_none h4)
    obtain ⟨i, rfl⟩ : ∃ i, v = M.role.symm (.inr i) := by
      rcases M.role_cases v with ⟨q, rfl⟩ | h'
      · exact absurd ⟨q, hv⟩ hz'.2
      · exact h'
    have hmem : z ∈ M.kDarts i := (M.kDarts_mem i z).mpr ⟨hz'.1, hv⟩
    have hrow := M.kRowOf_spec i z hmem
    simp only [keyOf, M.pidx_eq hv]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [M.dst_eq (ε := M.mkEdge _ _ _) (by simp only [mkEdge]; rw [M.inv]; exact hv), partOf_symm]
    · rw [M.src_eq (ε := M.mkEdge _ _ _) (by simp only [mkEdge]; exact hrow), rowOf_symm]
    · refine decide_eq_decide.mpr ?_
      rw [kind'_eq, Fin.castSucc_zero]
      show _ ↔ M.kind (M.T.right z) = 0
      rw [M.kind_right]

/-! ### The network graph -/

/-- **The network graph of the threaded map.** -/
abbrev net : ThreadNet O H π where
  W := M.W
  E := M.Edge'
  graph := M.graph'
  kind := M.kind'
  role := M.role
  role_port := M.role_port
  kRow ε := M.rowOf (M.graph'.src ε)
  kPart ε := M.partOf (M.graph'.dst ε)
  k_src ε hk := by
    obtain ⟨q, hq⟩ := M.isRow_of (M.isK_of hk)
    simp [M.src_eq hq, rowOf]
  k_dst ε hk := by
    obtain ⟨q, hq⟩ := M.isRow_of (M.isK_of hk)
    obtain ⟨i, hi⟩ := M.k_row _ (M.isK_of hk) q hq
    simp [M.dst_eq hi, partOf]
  k_edges := M.k_edges_prod
  tA ε := M.partOf (M.graph'.src ε)
  tB ε := M.partOf (M.graph'.dst ε)
  t_src ε hk := by
    obtain ⟨i, hi⟩ := M.t_part _ ((M.kind'_eq ε 2).mp hk)
    simp [M.src_eq hi, partOf]
  t_dst ε hk := by
    have hk' : M.kind (M.T.right ε.1.1) = 2 := by rw [M.kind_right]; exact (M.kind'_eq ε 2).mp hk
    obtain ⟨i, hi⟩ := M.t_part _ hk'
    simp [M.dst_eq hi, partOf]
  t_col ε hk := by
    have hk2 := (M.kind'_eq ε 2).mp hk
    obtain ⟨i, hi⟩ := M.t_part _ hk2
    obtain ⟨j, hj⟩ := M.t_part _ (by rw [M.kind_right]; exact hk2)
    have e1 : i = M.partOf (M.graph'.src ε) := by rw [M.src_eq hi, partOf_symm]
    have e2 : j = M.partOf (M.graph'.dst ε) := by rw [M.dst_eq hj, partOf_symm]
    have := M.t_col _ i j hk2 hi hj
    rw [e1, e2] at this
    exact this
  t_conn i j hij := M.conn_edges (M.t_conn i j hij)
  col_used := M.col_used
  bt := M.tieEdge
  bt_kind m := by
    rw [kind'_eq]
    rcases M.tieEdge_cases m with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · exact M.tie_kind m
    · rw [M.kind_right]; exact M.tie_kind m
  bt_inj := M.tieEdge_inj
  bt_surj ε hε := by
    have hk : M.kind ε.1.1 = 3 := (M.kind'_eq ε 3).mp hε
    obtain ⟨m, hm⟩ := M.tie_all _ hk
    refine ⟨m, M.edge_ext ?_⟩
    have ho := ε.1.2
    rcases M.tieEdge_cases m with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hm with hm | hm <;> rw [h1]
    · exact hm.symm
    · rw [hm, M.orient_right, h2] at ho; cases ho
    · rw [hm, h2] at ho; cases ho
    · exact hm.symm
  bt_ends m := by
    rcases M.tieEdge_cases m with ⟨h1, -⟩ | ⟨h1, -⟩
    · left
      constructor
      · rw [M.src_eq (by rw [h1]; exact M.tie_src m), Equiv.apply_symm_apply]
      · rw [M.dst_eq (by rw [h1]; exact M.tie_dst m), Equiv.apply_symm_apply]
    · right
      constructor
      · rw [M.src_eq (by rw [h1]; exact M.tie_dst m), Equiv.apply_symm_apply]
      · rw [M.dst_eq (by rw [h1, M.inv]; exact M.tie_src m), Equiv.apply_symm_apply]
  threaded := M.threaded

end ThreadedMap

end SymPlGH.Hardness.Sorted.Thread
