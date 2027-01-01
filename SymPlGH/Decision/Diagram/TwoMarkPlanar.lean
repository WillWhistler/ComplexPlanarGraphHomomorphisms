module

public import SymPlGH.Decision.Diagram.TwoMarkValue
public import SymPlGH.Decision.Negative.Completeness

/-!
# Drawn two-mark tables lie in every planar class

Theorem 41.3 (for any passing candidate the spaces contain the relevant replica
diagrams) and Lemma 43.1 (each diagram is a finite expression in the listed maps), for
the drawn two-mark graphs of Theorem 7.1 (`ordinaryExactTables`, `sortedExactTables`).

A graph `G` with two marks in order on one face is read as a closed network on the apex graph of
its candidate (Section 41): the marks are joined by two edges of weight one to an apex of
degree two, every edge carries its two end colours as one variable in `C × C`, summed with the
edge weight `W`, every vertex carries a spider (`spiderState`: all its ends share one colour, with
the vertex weight), and the apex carries a generic matrix `Q` (`apexState`), so that values lie in
the ring `Matrix C C K → K`. The closed value is `Σ_{x,y} Q x y · gval G W wt ![x, y]`.

* `twoMark_mem_of_planarClass`: **the closed value lies in every planar class containing the
  spider states at the rotation rows of the vertices and the apex state.** The map of the candidate is planar
  (`Negative.exists_rot_valid`), so `planarClass_value_of_isPlanar` applies; the closed value is
  computed by `sum_prod_portState`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Diagram

open PlanarHom SymPlGH SymPlGH.Record.Direct SymPlGH.Decision.Negative
open PlanarHom.PlanarityLRRealization PlanarHom.MultiGraph.Kasteleyn SymPlGH.Source.Rows
open scoped BigOperators

section States

variable {E0 C K : Type} [Fintype C] [DecidableEq C] [CommRing K]

/-- The ports of the apex network: an end (`true` the source end) of an edge of the graph
(`inl`) or of the apex edge to a mark (`inr`). -/
abbrev Port (E0 : Type) := (E0 ⊕ Fin 2) × Bool

/-- The edge weights of the apex network: `W` on the edges of the graph, one on the apex
edges, as scalars of the ring `Matrix C C K → K`. -/
def apexWeight (W : Matrix C C K) (e : E0 ⊕ Fin 2) (v : C × C) : Matrix C C K → K :=
  fun _ => (Sum.elim (fun _ => W) (fun _ => (1 : Matrix C C K)) e) v.1 v.2

/-- A spider: all listed ends share one colour, weighted by `u`. -/
def spiderState (u : C → K) (w : List (Port E0)) (a : E0 ⊕ Fin 2 → C × C) : Matrix C C K → K :=
  ∑ col, (fun _ => u col) *
    (w.map fun p => if readEnd p.2 (a p.1) = col then (1 : Matrix C C K → K) else 0).prod

/-- The apex state: the generic matrix `Q` at the colours of the apex ends of the two apex
edges. -/
def apexState (a : E0 ⊕ Fin 2 → C × C) : Matrix C C K → K :=
  fun Q => Q (a (.inr 0)).1 (a (.inr 1)).1

end States

section Apex

variable {V E0 : Type} [Fintype V] [Fintype E0] (G : MultiGraph (Fin 2 ⊕ V) E0)

/-- The graph with its inner vertices numbered. -/
def innerG : MultiGraph (Fin 2 ⊕ Fin (Fintype.card V)) E0 where
  src e := Sum.map id (Fintype.equivFin V) (G.src e)
  dst e := Sum.map id (Fintype.equivFin V) (G.dst e)

/-- **The apex graph** of a two-mark graph: an apex `none` and the apex edge `inr i` from the
apex to the mark `i`. -/
def apexOf {X : Type} (H : MultiGraph (Fin 2 ⊕ X) E0) : MultiGraph (Option (Fin 2 ⊕ X)) (E0 ⊕ Fin 2) where
  src := Sum.elim (fun e => some (H.src e)) (fun _ => none)
  dst := Sum.elim (fun e => some (H.dst e)) (fun i => some (.inl i))

/-- The apex graph of the numbered graph. -/
abbrev apexGraph : MultiGraph (Option (Fin 2 ⊕ Fin (Fintype.card V))) (E0 ⊕ Fin 2) := apexOf (innerG G)

/-- The candidate of the graph with the rotation table `rot`. -/
abbrev candR (rot : List ℕ) : Cand := candOf G rot [] ((0, 0), (0, 0))

/-- The edges of the candidate as edges of the apex graph. -/
def toE (e : Fin ((candR G []).m + 2)) : E0 ⊕ Fin 2 :=
  if h : e.val < (candR G []).m then
    .inl ((edgeIndex (G := G) (rot := []) (sorts := []) (cols := ((0, 0), (0, 0)))).symm ⟨e.val, h⟩)
  else .inr ⟨e.val - (candR G []).m, by have := e.isLt; omega⟩

/-- The edge relabelling is injective. -/
theorem toE_injective : Function.Injective (toE G) := by
  intro e e' h
  have := e.isLt
  have := e'.isLt
  by_cases h1 : e.val < (candR G []).m <;> by_cases h2 : e'.val < (candR G []).m <;>
    simp only [toE, h1, h2, ↓reduceDIte, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at h
  · exact Fin.ext h
  · exact Fin.ext (by simp only [candR] at *; omega)

/-- The edge relabelling is surjective. -/
theorem toE_surjective : Function.Surjective (toE G) := by
  rintro (e | i)
  · let x := edgeIndex (G := G) (rot := []) (sorts := []) (cols := ((0, 0), (0, 0))) e
    have hx : x.val < (candR G []).m := x.isLt
    refine ⟨⟨x.val, by omega⟩, ?_⟩
    simp only [toE, hx, ↓reduceDIte]
    simp [x]
  · refine ⟨⟨(candR G []).m + i.val, by omega⟩, ?_⟩
    have hn : ¬ (candR G []).m + i.val < (candR G []).m := by omega
    simp only [toE, hn, ↓reduceDIte]
    congr 1
    exact Fin.ext (by simp)

/-- The source of an edge of the candidate graph is the source of its relabelled apex edge. -/
theorem graph_src_toE (e : Fin ((candR G []).m + 2)) :
    (candR G []).graph.src e = (apexGraph G).src (toE G e) := by
  have hE := candOf_edgesIn (G := G) (rot := []) (sorts := []) (cols := ((0, 0), (0, 0)))
  by_cases h : e.val < (candR G []).m
  · have hs := Cand.graph_src_inner hE ⟨e.val, h⟩
    have e_eq : (⟨e.val, by omega⟩ : Fin ((candR G []).m + 2)) = e := rfl
    rw [e_eq] at hs
    rw [hs]
    have := candOf_innerGraph_src (G := G) (rot := []) (sorts := []) (cols := ((0, 0), (0, 0)))
      ((edgeIndex (G := G) (rot := []) (sorts := []) (cols := ((0, 0), (0, 0)))).symm ⟨e.val, h⟩)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    simp only [toE, h, ↓reduceDIte, apexGraph, apexOf, innerG, Sum.elim_inl]
    rfl
  · rw [Cand.graph_src_apex e (by omega)]
    simp only [toE, h, ↓reduceDIte, apexGraph, apexOf, Sum.elim_inr]
    rfl

/-- The target of an edge of the candidate graph is the target of its relabelled apex edge. -/
theorem graph_dst_toE (e : Fin ((candR G []).m + 2)) :
    (candR G []).graph.dst e = (apexGraph G).dst (toE G e) := by
  have hE := candOf_edgesIn (G := G) (rot := []) (sorts := []) (cols := ((0, 0), (0, 0)))
  by_cases h : e.val < (candR G []).m
  · have hs := Cand.graph_dst_inner hE ⟨e.val, h⟩
    have e_eq : (⟨e.val, by omega⟩ : Fin ((candR G []).m + 2)) = e := rfl
    rw [e_eq] at hs
    rw [hs]
    have := candOf_innerGraph_dst (G := G) (rot := []) (sorts := []) (cols := ((0, 0), (0, 0)))
      ((edgeIndex (G := G) (rot := []) (sorts := []) (cols := ((0, 0), (0, 0)))).symm ⟨e.val, h⟩)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    simp only [toE, h, ↓reduceDIte, apexGraph, apexOf, innerG, Sum.elim_inl]
    rfl
  · have hi : e = Cand.outerEdge (candR G [])
        ⟨e.val - (candR G []).m, by have := e.isLt; omega⟩ :=
      Fin.ext (by simp [Cand.outerEdge]; omega)
    rw [hi, Cand.outer_dst, ← hi]
    simp only [toE, h, ↓reduceDIte, apexGraph, apexOf, Sum.elim_inr]
    rfl

/-- The vertex at a port of the apex network: the end of an edge of the graph at its vertex, the
apex end of an apex edge at the apex (`none`), its other end at its mark. -/
def portAt : Port E0 → Option (Fin 2 ⊕ V)
  | (.inl e, true) => some (G.src e)
  | (.inl e, false) => some (G.dst e)
  | (.inr _, true) => none
  | (.inr i, false) => some (.inl i)

omit [Fintype E0] in
/-- The host of a port in the apex graph is its relabelled host. -/
theorem portHost_apexGraph (p : Port E0) :
    portHost (apexGraph G) p = (portAt G p).map (Sum.map id (Fintype.equivFin V)) := by
  rcases p with ⟨e | i, _ | _⟩ <;> rfl

omit [Fintype E0] in
/-- The host of a port in the apex graph is `u` exactly when its host is the relabelled `u`. -/
theorem portHost_apexGraph_eq_some (p : Port E0) (u : Fin 2 ⊕ Fin (Fintype.card V)) :
    portHost (apexGraph G) p = some u ↔ portAt G p = some (Sum.map id (Fintype.equivFin V).symm u) := by
  rw [portHost_apexGraph, Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [ha]
    rcases a with i | j <;> simp
  · intro h
    refine ⟨_, h, ?_⟩
    rcases u with i | j <;> simp

/-- The port of a dart of the candidate's apex graph. -/
def dartPort (a : Dart (Fin ((candR G []).m + 2))) : Port E0 := (toE G a.1, a.2)

/-- The port of a dart is injective. -/
theorem dartPort_injective : Function.Injective (dartPort G) := by
  rintro ⟨e, b⟩ ⟨e', b'⟩ h
  simp only [dartPort, Prod.mk.injEq] at h
  rw [toE_injective G h.1, h.2]

/-- The port of a dart is surjective. -/
theorem dartPort_surjective : Function.Surjective (dartPort G) := by
  rintro ⟨e, b⟩
  obtain ⟨e', rfl⟩ := toE_surjective G e
  exact ⟨(e', b), rfl⟩

/-- The host of the port of a dart is the first end of the dart. -/
theorem portHost_dartPort (a : Dart (Fin ((candR G []).m + 2))) :
    portHost (apexGraph G) (dartPort G a) = ((candR G []).graph.dartPair a).1 := by
  obtain ⟨e, b⟩ := a
  cases b <;> simp [portHost, dartPort, MultiGraph.dartPair, graph_src_toE, graph_dst_toE]

end Apex

section Collapse

variable {X E0 C K : Type} [Fintype X] [DecidableEq X] [Fintype E0] [DecidableEq E0] [Fintype C] [DecidableEq C] [CommRing K]

/-- The choice at a vertex of the apex network: a pair of colours at the apex, one colour
(repeated) elsewhere. -/
def apexKappa (wt : X → C → K) : Option (Fin 2 ⊕ X) → C × C → Matrix C C K → K
  | none, t => fun Q => Q t.1 t.2
  | some (.inl _), t => fun _ => if t.2 = t.1 then 1 else 0
  | some (.inr j), t => fun _ => if t.2 = t.1 then wt j t.1 else 0

/-- The colour at a port for a choice `t` at its vertex: the second colour at the apex end of
the apex edge to the mark `1`, the first one everywhere else. -/
def apexCol (t : C × C) (p : Port E0) : C := if p = (.inr 1, true) then t.2 else t.1

/-- Summing out the repeated colour of the choices at the vertices other than the apex. -/
theorem sum_diag_choice {U : Type} [Fintype U] [DecidableEq U] (w : U → C → K) (F : (U → C) → K) :
    ∑ τ : U → C × C, (∏ u, (if (τ u).2 = (τ u).1 then w u (τ u).1 else 0)) * F (fun u => (τ u).1) =
      ∑ σ : U → C, (∏ u, w u (σ u)) * F σ := by
  rw [← (Equiv.arrowProdEquivProdArrow U (fun _ => C) (fun _ => C)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  rw [← Finset.sum_mul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have h := Fintype.prod_sum (fun u (c : C) => if c = σ u then w u (σ u) else 0)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h]
  rfl

/-- The weight of a non-apex vertex: one at the marks, `wt` at the inner vertices. -/
def markWeight (wt : X → C → K) : Fin 2 ⊕ X → C → K := Sum.elim (fun _ _ => 1) wt

omit [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq E0] [Fintype E0] in
/-- The apex weight at a host is the mark weight on the diagonal and zero elsewhere. -/
theorem apexKappa_some (wt : X → C → K) (u : Fin 2 ⊕ X) (t : C × C) :
    apexKappa wt (some u) t = fun _ => if t.2 = t.1 then markWeight wt u t.1 else 0 := by
  rcases u with i | j <;> simp [apexKappa, markWeight]

/-- **The closed value of the apex network** is `Σ_{x,y} Q x y · gval`. -/
theorem apex_collapse (H : MultiGraph (Fin 2 ⊕ X) E0) (W : Matrix C C K) (wt : X → C → K)
    (Q : Matrix C C K) :
    (∑ τ : Option (Fin 2 ⊕ X) → C × C, (∏ v, apexKappa wt v (τ v)) *
      ∏ e, apexWeight W e (apexCol (τ ((apexOf H).src e)) (e, true),
        apexCol (τ ((apexOf H).dst e)) (e, false))) Q =
      ∑ x, ∑ y, Q x y * Negative.gval H W wt ![x, y] := by
  let E : C × C → (Fin 2 ⊕ X → C) → K := fun x σ =>
    (∏ e, W (σ (H.src e)) (σ (H.dst e))) *
      ((if x.1 = σ (.inl 0) then 1 else 0) * (if x.2 = σ (.inl 1) then 1 else 0))
  have step1 : (∑ τ : Option (Fin 2 ⊕ X) → C × C, (∏ v, apexKappa wt v (τ v)) *
      ∏ e, apexWeight W e (apexCol (τ ((apexOf H).src e)) (e, true),
        apexCol (τ ((apexOf H).dst e)) (e, false))) Q =
      ∑ x : C × C, Q x.1 x.2 * ∑ τ : Fin 2 ⊕ X → C × C,
        (∏ u, (if (τ u).2 = (τ u).1 then markWeight wt u (τ u).1 else 0)) * E x (fun u => (τ u).1) := by
    simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]
    rw [← (Equiv.piOptionEquivProd (β := fun _ : Option (Fin 2 ⊕ X) => C × C)).symm.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Fintype.prod_option, Equiv.piOptionEquivProd_symm_apply, apexKappa_some,
      Fintype.prod_sum_type, E, apexOf, apexWeight, apexCol, Sum.elim_inl, Sum.elim_inr,
      Fin.prod_univ_two, Matrix.one_apply, Prod.mk.injEq, reduceCtorEq, false_and, ite_false,
      Fin.isValue, true_and, and_true]
    simp only [apexKappa, Fin.isValue, zero_ne_one, ite_false, ite_true,
      Sum.inr.injEq, and_self]
    ring
  rw [step1]
  refine (Finset.sum_congr rfl fun x _ =>
    congrArg (Q x.1 x.2 * ·) (sum_diag_choice (markWeight wt) (E x))).trans ?_
  have rhs : ∑ x, ∑ y, Q x y * Negative.gval H W wt ![x, y] =
      ∑ σ : Fin 2 ⊕ X → C, Q (σ (.inl 0)) (σ (.inl 1)) *
        ((∏ u, markWeight wt u (σ u)) * ∏ e, W (σ (H.src e)) (σ (H.dst e))) := by
    rw [← (Equiv.sumArrowEquivProdArrow (Fin 2) X C).symm.sum_comp, Fintype.sum_prod_type,
      ← (piFinTwoEquiv fun _ => C).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Negative.gval, Finset.mul_sum]
    refine Finset.sum_congr (Finset.ext fun _ => by simp) fun f _ => ?_
    have hm : (piFinTwoEquiv fun _ => C).symm (x, y) = ![x, y] := by
      funext i; fin_cases i <;> rfl
    simp only [hm, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr, markWeight, Fintype.prod_sum_type,
      Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul]
    rfl
  rw [rhs]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (σ (.inl 0), σ (.inl 1))]
  · simp only [E, ite_true, mul_one]
  · intro x _ hx
    have : ¬ (x.1 = σ (.inl 0) ∧ x.2 = σ (.inl 1)) := fun h => hx (Prod.ext h.1 h.2)
    by_cases h1 : x.1 = σ (.inl 0)
    · simp [E, h1, show x.2 ≠ σ (.inl 1) from fun h2 => this ⟨h1, h2⟩]
    · simp [E, h1]
  · simp

end Collapse

section Rows

variable {E0 C K : Type} [DecidableEq E0] [Fintype C] [DecidableEq C] [CommRing K]

/-- A row with exactly two given ports is one of their two orders. -/
theorem eq_pair_of_mem {α : Type} [DecidableEq α] {l : List α} {a b : α} (hab : a ≠ b)
    (nd : l.Nodup) (mem : ∀ x, x ∈ l ↔ x = a ∨ x = b) : l = [a, b] ∨ l = [b, a] := by
  have hperm : l.Perm [a, b] := by
    rw [List.perm_ext_iff_of_nodup nd (by simp [hab])]
    intro x; rw [mem x]; simp
  have hlen := hperm.length_eq
  match l, hlen with
  | [x, y], _ =>
    have hx := (mem x).mp (by simp)
    have hy := (mem y).mp (by simp)
    have hxy : x ≠ y := by simpa using nd
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hxy

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] [Fintype X] in
/-- At a vertex other than the apex the port state is a spider. -/
theorem portState_some (wt : X → C → K) (u : Fin 2 ⊕ X) (w : List (Port E0))
    (away : (.inr 1, true) ∉ w) :
    portState (apexKappa wt (some u)) apexCol w = spiderState (markWeight wt u) w := by
  have hcol : ∀ t : C × C, ∀ p ∈ w, apexCol t p = t.1 := fun t p hp => by
    have hne : p ≠ (.inr 1, true) := fun h => away (h ▸ hp)
    simp only [apexCol, hne, ite_false]
  funext a
  simp only [portState, spiderState, apexKappa_some]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c1 _ => ?_
  rw [Finset.sum_eq_single c1]
  · simp only [ite_true]
    congr 1
    congr 1
    exact List.map_congr_left fun p hp => by rw [hcol _ p hp]
  · intro c2 _ h
    have h' : ¬ c2 = c1 := h
    simp only [h', ite_false]
    funext Q
    simp
  · simp

omit [Fintype X] [DecidableEq X] in
/-- At the apex the port state is the apex state. -/
theorem portState_none (wt : X → C → K) (w : List (Port E0))
    (hw : w = [(.inr 0, true), (.inr 1, true)] ∨ w = [(.inr 1, true), (.inr 0, true)]) :
    portState (apexKappa wt none) apexCol w = apexState := by
  funext a Q
  simp only [portState, apexState, Finset.sum_apply, Pi.mul_apply, apexKappa]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (a (.inr 0)).1]
  · rw [Finset.sum_eq_single (a (.inr 1)).1]
    · rcases hw with rfl | rfl <;> simp [apexCol, readEnd]
    · intro y _ hy
      rcases hw with rfl | rfl <;> simp [apexCol, readEnd, Ne.symm hy]
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    rcases hw with rfl | rfl <;> simp [apexCol, readEnd, Ne.symm hx]
  · simp

end Rows

section Main

variable {V E0 C K : Type} [Fintype V] [Fintype E0] [DecidableEq E0] [Fintype C]
  [DecidableEq C] [CommRing K]

/-- The vertex weights on the numbered inner vertices. -/
def numbered (wt : V → C → K) : Fin (Fintype.card V) → C → K :=
  fun j => wt ((Fintype.equivFin V).symm j)

/-- The apex graph of the candidate, on the numbered vertices. -/
abbrev candGraph (G : MultiGraph (Fin 2 ⊕ V) E0) :
    MultiGraph (Option (Fin 2 ⊕ Fin (Fintype.card V))) (Fin ((candR G []).m + 2)) :=
  (candR G []).graph

/-- The rows of plane rotation rows of the candidate's apex graph, as ports. -/
def rowsOf (G : MultiGraph (Fin 2 ⊕ V) E0) (R : RotationRows (candGraph G))
    (v : Option (Fin 2 ⊕ Fin (Fintype.card V))) : List (Port E0) :=
  (R.row v).map (dartPort G)

/-- The darts of the candidate's apex graph numbered by the candidate with rotation table `rot`. -/
def dartNum (G : MultiGraph (Fin 2 ⊕ V) E0) (rot : List ℕ) :
    Dart (Fin ((candR G []).m + 2)) ≃ Fin (candR G rot).map.dartCount :=
  (candR G rot).dartEquiv.symm

/-- **The closed value of a drawn two-mark graph lies in every planar class** of the apex
network containing the spider states and the apex state (Theorem 41.3 and Lemma 43.1). -/
theorem twoMark_mem_of_planarClass (G : MultiGraph (Fin 2 ⊕ V) E0) (D : OrderedBoundaryDrawing G)
    (W : Matrix C C K) (wt : V → C → K)
    (A : List (Port E0) → ((E0 ⊕ Fin 2 → C × C) → Matrix C C K → K) → Prop)
    (cls : PlanarClass (weightedSum (apexWeight W)) Prod.fst (fun p q : Port E0 => p.1 = q.1 ∧ p.2 = !q.2) A)
    (spider : ∀ (u : Fin 2 ⊕ V) (w : List (Port E0)), w.Nodup → (∀ p, p ∈ w ↔ portAt G p = some u) →
      A w (spiderState (markWeight wt u) w))
    (apex : A [(.inr 0, true), (.inr 1, true)] apexState) :
    A [] (fun _ Q => ∑ x, ∑ y, Q x y * Negative.gval G W wt ![x, y]) := by
  obtain ⟨R, hR⟩ := SymPlGH.exists_planeRows (candGraph G)
    (apex_planar G [] [] ((0, 0), (0, 0)) D)
  let rot := MapTables.ofFunction ((candR G []).dartEquiv.symm.permCongr R.rotation)
  have hv : (candR G rot).Valid :=
    Cand.valid_of_rows (c := candR G rot) candOf_edgesIn R hR rfl
  have plane := Cand.map_isPlanar hv
  have hrotMap : ∀ d, (candR G rot).map.rotation d =
      dartNum G rot (R.rotation ((dartNum G rot).symm d)) := by
    intro d
    apply Fin.ext
    rw [Cand.map_rotation_val hv]
    exact MapTables.entry_ofFunction _ d
  let c := candR G rot
  let port : Fin c.map.dartCount → Port E0 := fun d => dartPort G ((dartNum G rot).symm d)
  have fstEq : ∀ a : Fin c.map.dartCount, ((dartNum G rot).symm (c.map.pairing a)).1 = ((dartNum G rot).symm a).1 := by
    intro a
    apply Fin.ext
    change (pairN a.val) / 2 = a.val / 2
    unfold pairN; split <;> omega
  have labels : NetworkLabels Prod.fst (fun p q : Port E0 => p.1 = q.1 ∧ p.2 = !q.2) c.map port :=
    { paired := fun a => by
        refine ⟨by simp only [port, dartPort, fstEq], ?_⟩
        change decide (a.val % 2 = 0) = !decide ((pairN a.val) % 2 = 0)
        unfold pairN
        split <;> rename_i h <;> simp [h] <;> omega
      sameEdge := fun a => by simp only [port, dartPort, fstEq]
      unique := fun a b h => by
        have h1 : ((dartNum G rot).symm a).1 = ((dartNum G rot).symm b).1 := toE_injective G h
        have h2 : a.val / 2 = b.val / 2 := congrArg Fin.val h1
        rcases Nat.lt_or_ge a.val b.val with hab | hab
        · right; apply Fin.ext
          rw [Cand.map_pairing_val]; unfold pairN; split <;> omega
        · rcases Nat.lt_or_ge b.val a.val with hba | hba
          · right; apply Fin.ext
            rw [Cand.map_pairing_val]; unfold pairN; split <;> omega
          · left; exact Fin.ext (by omega) }
  have rowsNodup : ∀ v, (rowsOf G R v).Nodup := fun v => (R.nodup v).map (dartPort_injective G)
  have rowsMem : ∀ v p, p ∈ rowsOf G R v ↔ portHost (apexGraph G) p = v := by
    intro v p
    obtain ⟨a, rfl⟩ := dartPort_surjective G p
    show dartPort G a ∈ (R.row v).map (dartPort G) ↔ _
    refine (List.mem_map_of_injective (dartPort_injective G)).trans ((R.mem v a).trans ?_)
    rw [portHost_dartPort]
    exact Iff.rfl
  let vs := (Finset.univ : Finset (Option (Fin 2 ⊕ Fin (Fintype.card V)))).toList
  let net : List (List (Fin c.map.dartCount) × ((E0 ⊕ Fin 2 → C × C) → Matrix C C K → K)) :=
    vs.map fun v => ((R.row v).map (dartNum G rot),
      portState (apexKappa (numbered wt) v) apexCol (rowsOf G R v))
  have rows : VertexRows c.map.rotation (net.map Prod.fst) := by
    have hfst : net.map Prod.fst = vs.map fun v => (R.row v).map (dartNum G rot) := by
      simp only [net, List.map_map, Function.comp_def]
    rw [hfst]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_flatten]
      refine ⟨fun l hl => ?_, ?_⟩
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
        exact (R.nodup v).map (dartNum G rot).injective
      · rw [List.pairwise_map]
        refine (Finset.nodup_toList _).pairwise_of_forall_ne fun v _ w _ hvw => ?_
        rw [List.disjoint_left]
        intro d hd hd'
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
        obtain ⟨b, hb, hab⟩ := List.mem_map.mp hd'
        have := (dartNum G rot).injective hab
        subst this
        exact hvw (((R.mem v b).mp ha).symm.trans ((R.mem w b).mp hb))
    · intro d
      refine List.mem_flatten.mpr ⟨(R.row ((candGraph G).dartPair ((dartNum G rot).symm d)).1).map
        (dartNum G rot), List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, ?_⟩
      exact List.mem_map.mpr ⟨(dartNum G rot).symm d, (R.mem _ _).mpr rfl, by simp⟩
    · intro row hrow d hd
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
      rw [map_formPerm_apply _ (dartNum G rot).injective _ (R.nodup v) ha, hrotMap]
      simp only [Equiv.symm_apply_apply]
      congr 1
      rw [R.rotation_apply, (R.mem v a).mp ha]
  have apexMem : ∀ x : Port E0, portHost (apexGraph G) x = none ↔
      x = (.inr 0, true) ∨ x = (.inr 1, true) := by
    rintro ⟨e | i, b⟩ <;> cases b <;>
      simp [portHost, apexGraph, apexOf]
    fin_cases i <;> simp
  have members : ∀ p ∈ net, A (p.1.map port) p.2 := by
    intro p hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    have hmap : ((R.row v).map (dartNum G rot)).map port = rowsOf G R v := by
      simp only [List.map_map, Function.comp_def, port, Equiv.symm_apply_apply]
      rfl
    simp only [hmap]
    rcases v with _ | u
    · have hw := eq_pair_of_mem (a := ((.inr 0, true) : Port E0)) (b := (.inr 1, true))
        (by simp) (rowsNodup none) (fun x => by rw [rowsMem]; exact apexMem x)
      rw [portState_none (numbered wt) _ hw]
      rcases hw with h | h
      · rw [h]; exact apex
      · rw [h]; simpa using cls.rotate _ _ _ apex
    · have away : ((.inr 1, true) : Port E0) ∉ rowsOf G R (some u) := by
        rw [rowsMem]; simp [portHost, apexGraph, apexOf]
      rw [portState_some (numbered wt) u _ away]
      have hw : markWeight (numbered wt) u = markWeight wt (Sum.map id (Fintype.equivFin V).symm u) := by
        rcases u with i | j <;> rfl
      rw [hw]
      exact spider _ _ (rowsNodup _) fun p => (rowsMem _ p).trans (portHost_apexGraph_eq_some G p u)
  let es := (Finset.univ : Finset (E0 ⊕ Fin 2)).toList
  have cover : ∀ e, e ∈ es ↔ ∃ a, (port a).1 = e := by
    intro e
    simp only [es, Finset.mem_toList, Finset.mem_univ, true_iff]
    obtain ⟨e', rfl⟩ := toE_surjective G e
    exact ⟨dartNum G rot (e', true), by simp [port, dartPort]⟩
  have value := planarClass_value_of_isPlanar (weightedSum (apexWeight W)) Prod.fst
    (fun p q : Port E0 => p.1 = q.1 ∧ p.2 = !q.2) cls (weightedSum_comm _) plane port labels net rows members es
    (Finset.nodup_toList _) cover
  convert value using 1
  funext a
  symm
  rw [edgeSum_weightedSum _ es (Finset.nodup_toList _) (fun e => by simp [es])]
  have hprod : ∀ b, (net.map fun p => p.2 b).prod =
      ∏ v, portState (apexKappa (numbered wt) v) apexCol (rowsOf G R v) b := by
    intro b
    simp only [net, vs, List.map_map, Function.comp_def]
    exact Finset.prod_map_toList _ _
  refine (Finset.sum_congr rfl fun b _ => congrArg _ (hprod b)).trans ?_
  rw [sum_prod_portState (apexGraph G) (apexWeight W) (apexKappa (numbered wt)) apexCol (rowsOf G R) rowsNodup
    rowsMem]
  funext Q
  rw [apex_collapse (innerG G) W (numbered wt) Q]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Negative.gval_iso G (innerG G) (Fintype.equivFin V) (Equiv.refl E0) (fun e => rfl)
    (fun e => rfl) W wt (numbered wt) (fun v c => by simp [numbered])]

end Main

end SymPlGH.Decision.Diagram
