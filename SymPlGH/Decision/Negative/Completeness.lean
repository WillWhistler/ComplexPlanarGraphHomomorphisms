module

public import SymPlGH.Decision.Negative.CandDrawing
public import SymPlGH.Decision.Negative.CandValue
public import SymPlGH.Geometry.PlaneRows
public import SymPlGH.Problem.Ordered.OrderedBoundaryAdjacentEdge
public import SymPlGH.Statement.PlaneGraphSelectiveSubdivision
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import PlanarHom.PlaneDrawingSelectiveReverse

/-!
# Every drawn two-mark graph is a candidate

See Section 43. Let `G` be a graph with two marks in order on one face
(`OrderedBoundaryDrawing`). Number its inner vertices and its edges (`candOf`). Joining the two
marks by an edge on the outer side (`addAdjacentEdge`) and subdividing that edge gives an apex
of degree two; with one half reversed this is the apex graph of the candidate, which is
therefore planar. Plane rotation rows of it (`exists_planeRows`) give a rotation table that
passes the finite check (`exists_rot_valid`). The inner graph of the candidate is `G`
relabelled (`candOf_innerGraph_src`, `candOf_innerGraph_dst`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Negative

open SymPlGH.Source SymPlGH.Decision.MapTables PlanarHom PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationContour
open scoped Classical

/-! ### Permutations of `Fin n` and their orbits -/

/-- Two points of `Fin n` lie in the same cycle exactly when a power below `n` sends one to the
    other. -/
theorem sameCycle_iff_exists_pow_lt {n : ℕ} (P : Equiv.Perm (Fin n)) (a b : Fin n) :
    P.SameCycle a b ↔ ∃ i < n, (P ^ i) a = b := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have pos := Function.minimalPeriod_pos_of_mem_periodicPts (P.injective.mem_periodicPts a)
    have le : Function.minimalPeriod P a ≤ n := by
      have := Function.minimalPeriod_le_card (f := P) (x := a)
      simpa using this
    refine ⟨k % Function.minimalPeriod P a, by have := Nat.mod_lt k pos; omega, ?_⟩
    rw [← Equiv.Perm.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq,
      Equiv.Perm.iterate_eq_pow, hk]
  · rintro ⟨i, -, hi⟩
    exact ⟨(i : ℤ), by rw [zpow_natCast, hi]⟩

/-- Iterating the table of a permutation is applying its powers. -/
theorem iterate_entry_ofFunction {n : ℕ} (P : Equiv.Perm (Fin n)) (i : ℕ) (a : Fin n) :
    (entry (ofFunction P))^[i] a.val = ((P ^ i) a).val := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply, entry_ofFunction]

/-! ### Rotation rows: orbits are vertices -/

/-- Powers of the rotation keep the host of a dart. -/
theorem rotation_pow_host {V E : Type} [DecidableEq (Dart E)] {G : MultiGraph V E}
    (R : RotationRows G) (n : ℕ) (a : Dart E) :
    (G.dartPair ((R.rotation ^ n) a)).1 = (G.dartPair a).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change (G.dartPair ((R.row (G.dartPair _).1).formPerm _)).1 = _
      rw [R.next_host, ih]

/-- Powers of the cycle of a list keep its members in the list. -/
theorem formPerm_pow_mem {α : Type} [DecidableEq α] (l : List α) {a : α} (ha : a ∈ l) (n : ℕ) :
    (l.formPerm ^ n) a ∈ l := by
  induction n with
  | zero => exact ha
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact List.formPerm_apply_mem_of_mem ih

/-- On the row of a vertex the powers of the rotation are the powers of the cycle of the row. -/
theorem rotation_pow_eq_formPerm {V E : Type} [DecidableEq (Dart E)] {G : MultiGraph V E}
    (R : RotationRows G) (v : V) (n : ℕ) (a : Dart E) (ha : a ∈ R.row v) :
    (R.rotation ^ n) a = ((R.row v).formPerm ^ n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      have hm : ((R.row v).formPerm ^ n) a ∈ R.row v := formPerm_pow_mem _ ha n
      have hv : (G.dartPair (((R.row v).formPerm ^ n) a)).1 = v := (R.mem _ _).mp hm
      change (R.row (G.dartPair _).1).formPerm _ = _
      rw [hv]

/-- Two darts lie on the same rotation cycle exactly when they have the same vertex. -/
theorem rotation_sameCycle_iff {V E : Type} [Finite E] [DecidableEq (Dart E)]
    {G : MultiGraph V E} (R : RotationRows G) (a b : Dart E) :
    R.rotation.SameCycle a b ↔ (G.dartPair a).1 = (G.dartPair b).1 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← hn, rotation_pow_host]
  · intro h
    obtain ⟨v, hv⟩ : ∃ v, (G.dartPair a).1 = v := ⟨_, rfl⟩
    have ha : a ∈ R.row v := (R.mem _ _).mpr hv
    have hb : b ∈ R.row v := (R.mem _ _).mpr (h.symm.trans hv)
    obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp hb
    refine ⟨((j + (R.row v).length - i : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, rotation_pow_eq_formPerm R v _ _ ha, ← hia,
      List.formPerm_pow_apply_getElem _ (R.nodup v), ← hjb]
    congr 1
    have : i + (j + (R.row v).length - i) = j + (R.row v).length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-! ### The candidate of a graph -/

section Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E)

/-- The vertex code of a vertex. -/
def codeOf (v : Fin 2 ⊕ V) : ℕ := Sum.elim (fun i => i.val) (fun v => 2 + (Fintype.equivFin V v).val) v

/-- The edges of a graph on vertex codes. -/
def candEdges : List (ℕ × ℕ) :=
  List.ofFn fun e : Fin (Fintype.card E) =>
    (codeOf (G.src ((Fintype.equivFin E).symm e)), codeOf (G.dst ((Fintype.equivFin E).symm e)))

/-- **The candidate of a graph** with a rotation table, sorts and colours. -/
def candOf (rot : List ℕ) (sorts : List Bool) (cols : (ℕ × ℕ) × (ℕ × ℕ)) : Cand :=
  (Fintype.card V, candEdges G, sorts, rot, cols)

variable {G} {rot : List ℕ} {sorts : List Bool} {cols : (ℕ × ℕ) × (ℕ × ℕ)}

/-- The candidate of a drawing has one edge per edge of the graph. -/
theorem candOf_m : (candOf G rot sorts cols).m = Fintype.card E := by
  simp [candOf, Cand.m, Cand.edges, candEdges]

/-- The edges of the graph as edges of its candidate. -/
def edgeIndex : E ≃ Fin (candOf G rot sorts cols).m :=
  (Fintype.equivFin E).trans (finCongr candOf_m.symm)

/-- The edges of the candidate of a drawing are the coded ends of the edges. -/
theorem candOf_edge (e : Fin (candOf G rot sorts cols).m) :
    (candOf G rot sorts cols).edges.getD e.val (0, 0) =
      (codeOf (G.src ((edgeIndex (G := G) (rot := rot) (sorts := sorts) (cols := cols)).symm e)),
        codeOf (G.dst ((edgeIndex (G := G) (rot := rot) (sorts := sorts) (cols := cols)).symm e))) := by
  have he : e.val < (candEdges G).length := e.isLt
  simp only [candOf, Cand.edges]
  rw [List.getD_eq_getElem _ _ he]
  simp only [candEdges, List.getElem_ofFn]
  rfl

/-- Decoding the code of a vertex gives the vertex. -/
theorem dec_codeOf (v : Fin 2 ⊕ V) :
    (candOf G rot sorts cols).dec (codeOf v) = Sum.map id (Fintype.equivFin V) v := by
  rcases v with i | v
  · simp only [Cand.dec, codeOf, Sum.elim_inl, i.isLt, ↓reduceDIte, Sum.map_inl, id]
    rfl
  · have := (Fintype.equivFin V v).isLt
    have hk : (candOf G rot sorts cols).k = Fintype.card V := rfl
    have h1 : ¬ (2 + (Fintype.equivFin V v).val < 2) := by omega
    have h2 : 2 + (Fintype.equivFin V v).val < (candOf G rot sorts cols).k + 2 := by
      rw [hk]; omega
    simp only [Cand.dec, codeOf, Sum.elim_inr, Sum.map_inr, h1, h2, ↓reduceDIte]
    congr 1
    exact Fin.ext (by simp)

/-- The code of every vertex is below `k + 2`. -/
theorem codeOf_lt (v : Fin 2 ⊕ V) : codeOf v < (candOf G rot sorts cols).k + 2 := by
  rcases v with i | v
  · simp [codeOf]; omega
  · have := (Fintype.equivFin V v).isLt
    simp [codeOf, candOf, Cand.k]; omega

/-- The candidate of a drawn graph has its edges in range. -/
theorem candOf_edgesIn : (candOf G rot sorts cols).EdgesIn := by
  intro p hp
  obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨codeOf_lt _, codeOf_lt _⟩

/-- **The inner graph of the candidate is the graph**, relabelled. -/
theorem candOf_innerGraph_src (e : E) :
    (candOf G rot sorts cols).innerGraph.src (edgeIndex e) =
      Sum.map id (Fintype.equivFin V) (G.src e) := by
  simp only [Cand.innerGraph]
  rw [candOf_edge]
  simp only [Equiv.symm_apply_apply]
  exact dec_codeOf _

/-- The inner graph of the candidate of a graph has the renumbered targets of the graph. -/
theorem candOf_innerGraph_dst (e : E) :
    (candOf G rot sorts cols).innerGraph.dst (edgeIndex e) =
      Sum.map id (Fintype.equivFin V) (G.dst e) := by
  simp only [Cand.innerGraph]
  rw [candOf_edge]
  simp only [Equiv.symm_apply_apply]
  exact dec_codeOf _

end Graph

/-! ### Planarity of the apex graph -/

section Plane

variable {V E : Type} [Fintype V] [Fintype E]

/-- The selected edge: the edge between the marks. -/
def selApex {E : Type} : E ⊕ Unit → Bool := Sum.elim (fun _ => false) (fun _ => true)

/-- The subdivided graph with marks joined through a midpoint. -/
def apexHost (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) :=
  (PlanarCounting.Statement.toPlanarHomGraph
    ((PlanarCounting.Statement.fromPlanarHomGraph
      (G.withEdge (.inl (Fisher.pathSource (0 : Fin (2 - 1))))
        (.inl (Fisher.pathTarget (0 : Fin (2 - 1)))))).subdivideSelected selApex)).reverseWhere
    (Sum.elim (fun _ => false) (fun p => !p.2))

omit [Fintype V] [Fintype E] in
/-- The apex host of a graph with an ordered boundary drawing is planar. -/
theorem apexHost_planar {G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E}
    (D : SymPlGH.OrderedBoundaryDrawing G) : (apexHost G).Planar := by
  have D1 := D.addAdjacentEdge (0 : Fin (2 - 1))
  refine Planar.reverseWhere ⟨PlanarCounting.Statement.toPlanarHomDrawing
    ((PlanarCounting.Statement.fromPlanarHomDrawing D1.drawing).subdivideSelected selApex)⟩ _

variable (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (rot : List ℕ) (sorts : List Bool)
  (cols : (ℕ × ℕ) × (ℕ × ℕ))

/-- The vertices of the apex graph in the host. -/
def hostVertex : Option (Fin 2 ⊕ Fin (candOf G rot sorts cols).k) →
    (Fin 2 ⊕ V) ⊕ PlanarCounting.Statement.SelectedEdge (selApex (E := E))
  | none => .inr ⟨.inr (), rfl⟩
  | some u => .inl (Sum.map id (Fintype.equivFin V).symm u)

/-- The edges of the apex graph in the host. -/
def hostEdge (e : Fin ((candOf G rot sorts cols).m + 2)) :
    PlanarCounting.Statement.UnselectedEdge (selApex (E := E)) ⊕
      (PlanarCounting.Statement.SelectedEdge (selApex (E := E)) × Bool) :=
  if h : e.val < (candOf G rot sorts cols).m then
    .inl ⟨.inl ((edgeIndex (G := G) (rot := rot) (sorts := sorts) (cols := cols)).symm ⟨e.val, h⟩), rfl⟩
  else .inr (⟨.inr (), rfl⟩, decide (e.val = (candOf G rot sorts cols).m + 1))

/-- The host vertex map is injective. -/
theorem hostVertex_injective : Function.Injective (hostVertex G rot sorts cols) := by
  rintro (_ | u) (_ | u') h
  · rfl
  · simp [hostVertex] at h
  · simp [hostVertex] at h
  · simp only [hostVertex, Sum.inl.injEq] at h
    congr 1
    exact (Sum.map_injective.mpr ⟨Function.injective_id, (Fintype.equivFin V).symm.injective⟩) h

/-- The host edge map is injective. -/
theorem hostEdge_injective : Function.Injective (hostEdge G rot sorts cols) := by
  intro e e' h
  unfold hostEdge at h
  split_ifs at h with h1 h2 h2
  · have h3 := Sum.inl.inj (Subtype.ext_iff.mp (Sum.inl.inj h))
    have h4 := (Equiv.injective _) h3
    exact Fin.ext (Fin.mk.inj_iff.mp h4)
  all_goals simp at h
  have := e.isLt
  have := e'.isLt
  apply Fin.ext
  by_cases h3 : e.val = (candOf G rot sorts cols).m + 1
  · have h4 : e'.val = (candOf G rot sorts cols).m + 1 := by simp_all
    omega
  · have h4 : ¬ e'.val = (candOf G rot sorts cols).m + 1 := by simp_all
    omega

/-- The candidate graph of an ordered boundary drawing is planar. -/
theorem apex_planar (D : SymPlGH.OrderedBoundaryDrawing G) : (candOf G rot sorts cols).graph.Planar := by
  have hE := candOf_edgesIn (G := G) (rot := rot) (sorts := sorts) (cols := cols)
  refine PlanarCounting.Statement.planarHom_of_injectiveGraphMap (apexHost_planar D)
    (hostVertex G rot sorts cols) (hostEdge G rot sorts cols) (hostVertex_injective G rot sorts cols)
    (hostEdge_injective G rot sorts cols) (fun e => ?_) (fun e => ?_)
  · by_cases h : e.val < (candOf G rot sorts cols).m
    · have hs := Cand.graph_src_inner hE ⟨e.val, h⟩
      have e_eq : (⟨e.val, by omega⟩ : Fin ((candOf G rot sorts cols).m + 2)) = e := rfl
      rw [e_eq] at hs
      rw [hs]
      have := candOf_innerGraph_src (G := G) (rot := rot) (sorts := sorts) (cols := cols)
        ((edgeIndex (G := G) (rot := rot) (sorts := sorts) (cols := cols)).symm ⟨e.val, h⟩)
      rw [Equiv.apply_symm_apply] at this
      rw [this]
      simp [apexHost, hostEdge, hostVertex, h, reverseWhere, selApex,
        PlanarCounting.Statement.toPlanarHomGraph, PlanarCounting.Statement.fromPlanarHomGraph,
        PlanarCounting.Statement.MultiGraph.subdivideSelected, withEdge]
    · rw [Cand.graph_src_apex e (by omega)]
      rw [show hostEdge G rot sorts cols e = .inr (⟨.inr (), rfl⟩,
        decide (e.val = (candOf G rot sorts cols).m + 1)) by simp [hostEdge, h]]
      by_cases h' : e.val = (candOf G rot sorts cols).m + 1
      · simp [apexHost, hostVertex, h', reverseWhere, selApex,
          PlanarCounting.Statement.toPlanarHomGraph, PlanarCounting.Statement.fromPlanarHomGraph,
          PlanarCounting.Statement.MultiGraph.subdivideSelected, withEdge]
      · simp [apexHost, hostVertex, h', reverseWhere, selApex,
          PlanarCounting.Statement.toPlanarHomGraph, PlanarCounting.Statement.fromPlanarHomGraph,
          PlanarCounting.Statement.MultiGraph.subdivideSelected, withEdge]
  · by_cases h : e.val < (candOf G rot sorts cols).m
    · have hs := Cand.graph_dst_inner hE ⟨e.val, h⟩
      have e_eq : (⟨e.val, by omega⟩ : Fin ((candOf G rot sorts cols).m + 2)) = e := rfl
      rw [e_eq] at hs
      rw [hs]
      have := candOf_innerGraph_dst (G := G) (rot := rot) (sorts := sorts) (cols := cols)
        ((edgeIndex (G := G) (rot := rot) (sorts := sorts) (cols := cols)).symm ⟨e.val, h⟩)
      rw [Equiv.apply_symm_apply] at this
      rw [this]
      simp [apexHost, hostEdge, hostVertex, h, reverseWhere, selApex,
        PlanarCounting.Statement.toPlanarHomGraph, PlanarCounting.Statement.fromPlanarHomGraph,
        PlanarCounting.Statement.MultiGraph.subdivideSelected, withEdge]
    · have hi : e = Cand.outerEdge (candOf G rot sorts cols)
          ⟨e.val - (candOf G rot sorts cols).m, by have := e.isLt; omega⟩ :=
        Fin.ext (by simp [Cand.outerEdge]; omega)
      rw [hi, Cand.outer_dst, ← hi]
      rw [show hostEdge G rot sorts cols e = .inr (⟨.inr (), rfl⟩,
        decide (e.val = (candOf G rot sorts cols).m + 1)) by simp [hostEdge, h]]
      by_cases h' : e.val = (candOf G rot sorts cols).m + 1
      · simp [apexHost, hostVertex, h', reverseWhere, selApex,
          PlanarCounting.Statement.toPlanarHomGraph, PlanarCounting.Statement.fromPlanarHomGraph,
          PlanarCounting.Statement.MultiGraph.subdivideSelected, withEdge, Fisher.pathTarget]
        rfl
      · simp [apexHost, hostVertex, h', reverseWhere, selApex,
          PlanarCounting.Statement.toPlanarHomGraph, PlanarCounting.Statement.fromPlanarHomGraph,
          PlanarCounting.Statement.MultiGraph.subdivideSelected, withEdge, Fisher.pathSource]
        congr 1; apply Fin.ext; simp; omega

end Plane

/-! ### The rotation table of plane rows -/

namespace Cand

variable {c : Cand}

/-- When the edges lie within the vertices, every host lies below `k + 3`. -/
theorem hostN_lt_of_edgesIn (hE : c.EdgesIn) {d : ℕ} (hd : d < c.D) : c.hostN d < c.k + 3 := by
  unfold hostN
  have hD : d / 2 < c.m + 2 := by unfold D at hd; omega
  split_ifs with h1 h2 h3
  · have := (hE _ (getD_mem_edges h1)).1
    omega
  · have := (hE _ (getD_mem_edges h1)).2
    omega
  · omega
  · omega

/-- Powers of a transported permutation are the transported powers. -/
theorem permCongr_pow_apply {α β : Type} (e : α ≃ β) (ρ : Equiv.Perm α) (n : ℕ) (x : β) :
    ((e.permCongr ρ) ^ n) x = e ((ρ ^ n) (e.symm x)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      simp [Equiv.permCongr_apply]

/-- Two points lie in the same cycle of a transported permutation exactly when their preimages do. -/
theorem permCongr_sameCycle_iff {α β : Type} [Finite α] [Finite β] (e : α ≃ β)
    (ρ : Equiv.Perm α) (x y : β) :
    (e.permCongr ρ).SameCycle x y ↔ ρ.SameCycle (e.symm x) (e.symm y) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    rw [permCongr_pow_apply] at hn
    rw [← hn, Equiv.symm_apply_apply]
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, permCongr_pow_apply, hn, Equiv.apply_symm_apply]

/-- **Plane rotation rows of the apex graph give a valid candidate.** -/
theorem valid_of_rows (hE : c.EdgesIn) (R : RotationRows c.graph)
    (hR : (rotationSystem R).planarEulerMeasure = 0)
    (hrot : c.rot = ofFunction (c.dartEquiv.symm.permCongr R.rotation)) : c.Valid := by
  set P : Equiv.Perm (Fin c.D) := c.dartEquiv.symm.permCongr R.rotation with hP
  have hentry : ∀ d : Fin c.D, entry c.rot d.val = (P d).val := fun d => by
    rw [hrot, entry_ofFunction]
  have hmapRot : c.map.rotation = P := by
    funext d
    apply Fin.ext
    show (if h : entry c.rot d.val < c.D then (⟨_, h⟩ : Fin c.D) else d).val = _
    rw [hentry d]
    simp
  have wf : c.map.WellFormed := by
    refine ⟨?_, fun a => ?_, fun a h => ?_⟩
    · rw [hmapRot]; exact P.bijective
    · apply Fin.ext
      simp only [map_pairing_val, pairN]
      split_ifs <;> omega
    · have := congrArg Fin.val h
      simp only [map_pairing_val, pairN] at this
      split_ifs at this <;> omega
  refine ⟨hE, by rw [hrot]; simp [ofFunction, D, m]; omega, fun d hd => ?_, fun d hd d' hd' h => ?_,
    fun a ha b hb => ?_, ?_⟩
  · rw [hentry ⟨d, hd⟩]; exact (P _).isLt
  · rw [hentry ⟨d, hd⟩, hentry ⟨d', hd'⟩] at h
    exact congrArg Fin.val (P.injective (Fin.ext h))
  · have horbit : b ∈ c.orbitList a ↔ P.SameCycle ⟨a, ha⟩ ⟨b, hb⟩ := by
      rw [sameCycle_iff_exists_pow_lt]
      simp only [orbitList, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, hib⟩
        refine ⟨i, hi, Fin.ext ?_⟩
        rw [← iterate_entry_ofFunction, ← hrot]
        exact hib
      · rintro ⟨i, hi, hib⟩
        refine ⟨i, hi, ?_⟩
        have := iterate_entry_ofFunction P i ⟨a, ha⟩
        rw [← hrot] at this
        rw [this, hib]
    rw [horbit, hP, permCongr_sameCycle_iff, Equiv.symm_symm, rotation_sameCycle_iff,
      host_dart, host_dart]
    constructor
    · exact vtx_injective (hostN_lt_of_edgesIn hE ha) (hostN_lt_of_edgesIn hE hb)
    · intro h; rw [h]
  · have iso : (rotationSystem R).Isomorphism (c.map.componentPermutationSystem wf) :=
      { pointEquiv := c.dartEquiv.symm
        left_commutes := fun p => by
          change c.dartEquiv.symm (R.rotation p) = c.map.rotation (c.dartEquiv.symm p)
          rw [hmapRot, hP]
          simp [Equiv.permCongr_apply]
        right_commutes := fun p => by
          apply Fin.ext
          change (c.dartEquiv.symm (reversePerm _ p)).val = pairN (c.dartEquiv.symm p).val
          obtain ⟨e, b⟩ := p
          rw [dartEquiv_symm_val, dartEquiv_symm_val]
          simp only [reversePerm, Equiv.coe_fn_mk, pairN]
          cases b <;> simp }
    have hplanar : c.map.IsPlanar := by
      rw [c.map.isPlanar_iff_componentEulerMeasure_eq_zero wf,
        ← c.map.componentPermutationSystem_planarEulerMeasure wf, ← iso.planarEulerMeasure_eq]
      exact hR
    have := (planar_iff c.map wf).mpr hplanar
    rw [ofFunction_pairing] at this
    have e1 : ofFunction c.map.rotation = c.rot := by rw [hrot]; congr 1
    rw [e1] at this
    exact this

end Cand

section Exists

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph (Fin 2 ⊕ V) E}

/-- **Every drawn two-mark graph has a valid candidate**, for all sorts and colours. -/
theorem exists_rot_valid (D : SymPlGH.OrderedBoundaryDrawing G) :
    ∃ rot : List ℕ, ∀ sorts cols, (candOf G rot sorts cols).Valid := by
  let c0 := candOf G [] [] ((0, 0), (0, 0))
  obtain ⟨R, hR⟩ := SymPlGH.exists_planeRows c0.graph (apex_planar G [] [] _ D)
  refine ⟨ofFunction (c0.dartEquiv.symm.permCongr R.rotation), fun sorts cols => ?_⟩
  exact Cand.valid_of_rows (c := candOf G (ofFunction (c0.dartEquiv.symm.permCongr R.rotation))
    sorts cols) candOf_edgesIn R hR rfl

/-- **The inner graph of the candidate is the graph**, for the two-mark sum. -/
theorem gval_candOf {C K : Type} [Fintype C] [CommSemiring K] (rot : List ℕ) (sorts : List Bool)
    (cols : (ℕ × ℕ) × (ℕ × ℕ)) (W : Matrix C C K) (wt : V → C → K) (x : Fin 2 → C) :
    gval (candOf G rot sorts cols).innerGraph W (fun j => wt ((Fintype.equivFin V).symm j)) x =
      gval G W wt x :=
  gval_iso G _ (Fintype.equivFin V) edgeIndex (fun e => candOf_innerGraph_src e)
    (fun e => candOf_innerGraph_dst e) W wt _ (fun v c => by simp) x

end Exists

end SymPlGH.Decision.Negative
