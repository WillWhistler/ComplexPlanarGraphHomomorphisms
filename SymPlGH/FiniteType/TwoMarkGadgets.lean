module

public import SymPlGH.FiniteType.ClosedComponents
public import PlanarHom.PlanarGadgetInsertion
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.TwoTerminalSeriesStrip
public import SymPlGH.Problem.Marked.MarkedBinaryStrip

/-!
# Plane two-mark gadgets with degrees and connectivity

Two-mark ordered boundary graphs are the outer-cofacial two-terminal
gadgets of `PlanarHom` (strip drawings). On these, series and parallel
composition are explicit, so the value, the degrees of the two marks and
connectivity are computed directly. This carries the bundle join and the
reset of Section 7.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Algorithm.Pfaffian
open PlanarCounting.Statement (Inside)
open scoped BigOperators Classical

/-- A finite outer-cofacial two-terminal gadget. -/
structure Gad where
  I : Type
  E : Type
  [fi : Fintype I]
  [fe : Fintype E]
  G : TwoTerminal I E
  plane : TwoTerminal.PlanarEdgeGadget G

attribute [instance] Gad.fi Gad.fe

namespace Gad

/-- Series composition: the second terminal of `A` meets the first of `B`. -/
abbrev series (A B : Gad) : Gad where
  I := PUnit ⊕ (A.I ⊕ B.I)
  E := A.E ⊕ B.E
  G := TwoTerminal.series A.G B.G
  plane := TwoTerminal.PlanarEdgeGadget.series A.plane B.plane

/-- Parallel composition: both terminals are shared. -/
abbrev parallel (A B : Gad) : Gad where
  I := A.I ⊕ B.I
  E := A.E ⊕ B.E
  G := TwoTerminal.parallel A.G B.G
  plane := TwoTerminal.PlanarEdgeGadget.parallel A.plane B.plane

/-- `k` parallel edges between the terminals. -/
abbrev edges (k : ℕ) : Gad where
  I := Empty
  E := Fin k
  G := TwoTerminal.parallelEdges k
  plane := TwoTerminal.StripDrawing.parallelEdges_planarEdgeGadget k

/-- `k + 1` parallel copies of a gadget. -/
def rep (A : Gad) : ℕ → Gad
  | 0 => A
  | k + 1 => (A.rep k).parallel A

/-- The value with unit weights at the internal vertices. -/
def sig {C K : Type} [Fintype C] [CommSemiring K] (A : Gad) (M : Matrix C C K) :
    Matrix C C K :=
  TwoTerminal.signature A.G M (fun _ => 1)

section Values

variable {C K : Type} [Fintype C] [CommSemiring K] (M : Matrix C C K)

/-- The signature of a series composition is the matrix product of the signatures. -/
theorem sig_series (A B : Gad) (i j : C) :
    (A.series B).sig M i j = ∑ k, A.sig M i k * B.sig M k j := by
  exact (TwoTerminal.signature_series A.G B.G M (fun _ => 1) i j).trans (by simp only [mul_one]; rfl)

/-- The signature of a parallel composition is the entrywise product of the signatures. -/
theorem sig_parallel (A B : Gad) (i j : C) :
    (A.parallel B).sig M i j = A.sig M i j * B.sig M i j := by
  exact TwoTerminal.signature_parallel A.G B.G M _ i j

/-- The signature of `k` parallel edges is the `k`-th entrywise power of `M`. -/
theorem sig_edges (k : ℕ) (i j : C) : (edges k).sig M i j = M i j ^ k := by
  exact congrFun (congrFun (TwoTerminal.signature_parallelEdges k M _) i) j

/-- The signature of the `(k + 1)`-fold parallel repetition of a gadget is the `(k + 1)`-th power
    of its signature. -/
theorem sig_rep (A : Gad) (i j : C) : ∀ k, (A.rep k).sig M i j = A.sig M i j ^ (k + 1)
  | 0 => by simp [rep]
  | k + 1 => by rw [rep, sig_parallel, sig_rep A i j k]; ring

end Values

section Degrees

/-- The degree of a terminal. -/
def deg (A : Gad) (b : Bool) : ℕ := A.G.degree (.inl b)

variable {I J : Type}

/-- The left series map takes the value `false` only at `false`. -/
theorem seriesLeft_eq_inl_false (u : Bool ⊕ I) :
    (TwoTerminal.seriesLeft (J := J) u = .inl false) ↔ u = .inl false := by
  rcases u with (_ | _) | _ <;> simp [TwoTerminal.seriesLeft]

/-- The left series map never takes the value `true`. -/
theorem seriesLeft_ne_inl_true (u : Bool ⊕ I) :
    TwoTerminal.seriesLeft (J := J) u ≠ .inl true := by
  rcases u with (_ | _) | _ <;> simp [TwoTerminal.seriesLeft]

/-- The right series map takes the value `true` only at `true`. -/
theorem seriesRight_eq_inl_true (u : Bool ⊕ J) :
    (TwoTerminal.seriesRight (I := I) u = .inl true) ↔ u = .inl true := by
  rcases u with (_ | _) | _ <;> simp [TwoTerminal.seriesRight]

/-- The right series map never takes the value `false`. -/
theorem seriesRight_ne_inl_false (u : Bool ⊕ J) :
    TwoTerminal.seriesRight (I := I) u ≠ .inl false := by
  rcases u with (_ | _) | _ <;> simp [TwoTerminal.seriesRight]

/-- The left parallel map fixes the terminals. -/
theorem parallelLeft_eq_inl (u : Bool ⊕ I) (b : Bool) :
    (TwoTerminal.parallelLeft (J := J) u = .inl b) ↔ u = .inl b := by
  rcases u with _ | _ <;> simp [TwoTerminal.parallelLeft]

/-- The right parallel map fixes the terminals. -/
theorem parallelRight_eq_inl (u : Bool ⊕ J) (b : Bool) :
    (TwoTerminal.parallelRight (I := I) u = .inl b) ↔ u = .inl b := by
  rcases u with _ | _ <;> simp [TwoTerminal.parallelRight]

/-- The first terminal degree of a series composition is that of the first gadget. -/
theorem deg_series_false (A B : Gad) : (A.series B).deg false = A.deg false := by
  simp only [deg, degree_eq_sum, series, TwoTerminal.series, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, seriesLeft_eq_inl_false, seriesRight_ne_inl_false, ite_false, add_zero,
    Finset.sum_const_zero]
  convert rfl

/-- The second terminal degree of a series composition is that of the second gadget. -/
theorem deg_series_true (A B : Gad) : (A.series B).deg true = B.deg true := by
  simp only [deg, degree_eq_sum, series, TwoTerminal.series, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, seriesRight_eq_inl_true, seriesLeft_ne_inl_true, ite_false, add_zero,
    Finset.sum_const_zero, zero_add]
  convert rfl

/-- The terminal degrees of a parallel composition add. -/
theorem deg_parallel (A B : Gad) (b : Bool) : (A.parallel B).deg b = A.deg b + B.deg b := by
  simp only [deg, degree_eq_sum, parallel, TwoTerminal.parallel, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, parallelLeft_eq_inl, parallelRight_eq_inl]
  convert rfl

/-- Each mark of `k` parallel edges has degree `k`. -/
theorem deg_edges (k : ℕ) (b : Bool) : (edges k).deg b = k := by
  cases b <;> simp [deg, degree_eq_sum, edges, TwoTerminal.parallelEdges]

/-- The degrees of the `(k + 1)`-fold repetition are `k + 1` times the degrees of the gadget. -/
theorem deg_rep (A : Gad) (b : Bool) : ∀ k, (A.rep k).deg b = (k + 1) * A.deg b
  | 0 => by simp [rep]
  | k + 1 => by rw [rep, deg_parallel, deg_rep A b k]; ring

end Degrees

section Connectivity

/-- Every vertex is joined to the first terminal. -/
def Conn (A : Gad) : Prop :=
  ∀ u, Relation.EqvGen (EndpointStep A.G.src A.G.dst) (.inl false) u

/-- Every vertex is joined to one of the terminals. -/
def Rooted (A : Gad) : Prop :=
  ∀ u, Relation.EqvGen (EndpointStep A.G.src A.G.dst) (.inl false) u ∨
    Relation.EqvGen (EndpointStep A.G.src A.G.dst) (.inl true) u

/-- A connected two-mark gadget is rooted. -/
theorem Conn.rooted {A : Gad} (h : A.Conn) : A.Rooted := fun u => .inl (h u)

/-- A positive number of parallel edges is connected. -/
theorem conn_edges {k : ℕ} (hk : 0 < k) : (edges k).Conn := by
  rintro ((_ | _) | v)
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ ⟨⟨0, hk⟩, rfl, rfl⟩
  · exact v.elim

/-- The series composition of connected gadgets is connected. -/
theorem conn_series {A B : Gad} (hA : A.Conn) (hB : B.Conn) : (A.series B).Conn := by
  have left (v : Bool ⊕ A.I) : Relation.EqvGen (EndpointStep (A.series B).G.src
      (A.series B).G.dst) (.inl false) (TwoTerminal.seriesLeft (J := B.I) v) :=
    eqvGen_map A.G (A.series B).G (TwoTerminal.seriesLeft (J := B.I)) Sum.inl (fun _ => rfl)
      (fun _ => rfl) (hA v)
  have right (v : Bool ⊕ B.I) : Relation.EqvGen (EndpointStep (A.series B).G.src
      (A.series B).G.dst) (.inl false) (TwoTerminal.seriesRight (I := A.I) v) :=
    (left (.inl true)).trans _ _ _
      (eqvGen_map B.G (A.series B).G (TwoTerminal.seriesRight (I := A.I)) Sum.inr (fun _ => rfl)
        (fun _ => rfl) (hB v))
  rintro ((_ | _) | (_ | (x | y)))
  · exact left (.inl false)
  · exact right (.inl true)
  · exact left (.inl true)
  · exact left (.inr x)
  · exact right (.inr y)

/-- The parallel composition of a rooted and a connected gadget is connected. -/
theorem conn_parallel {A B : Gad} (hA : A.Rooted) (hB : B.Conn) : (A.parallel B).Conn := by
  have link : Relation.EqvGen (EndpointStep (A.parallel B).G.src (A.parallel B).G.dst)
      (.inl false) (.inl true) :=
    eqvGen_map B.G (A.parallel B).G (TwoTerminal.parallelRight (I := A.I)) Sum.inr
      (fun _ => rfl) (fun _ => rfl) (hB (.inl true))
  have left (v : Bool ⊕ A.I) : Relation.EqvGen (EndpointStep (A.parallel B).G.src
      (A.parallel B).G.dst) (.inl false) (TwoTerminal.parallelLeft (J := B.I) v) := by
    rcases hA v with h | h
    · exact eqvGen_map A.G (A.parallel B).G (TwoTerminal.parallelLeft (J := B.I)) Sum.inl
        (fun _ => rfl) (fun _ => rfl) h
    · exact link.trans _ _ _
        (eqvGen_map A.G (A.parallel B).G (TwoTerminal.parallelLeft (J := B.I)) Sum.inl
          (fun _ => rfl) (fun _ => rfl) h)
  rintro (b | (x | y))
  · exact left (.inl b)
  · exact left (.inr x)
  · exact eqvGen_map B.G (A.parallel B).G (TwoTerminal.parallelRight (I := A.I)) Sum.inr
      (fun _ => rfl) (fun _ => rfl) (hB (.inr y))

/-- Every repetition of a connected gadget is connected. -/
theorem conn_rep {A : Gad} (hA : A.Conn) : ∀ k, (A.rep k).Conn
  | 0 => hA
  | k + 1 => conn_parallel (conn_rep hA k).rooted hA

end Connectivity

section Ordered

/-- The terminals as the two ordered marks. -/
def toGraph (A : Gad) : MultiGraph (Fin 2 ⊕ A.I) A.E :=
  A.G.reindex (Equiv.sumCongr finTwoEquiv.symm (Equiv.refl _)) (Equiv.refl _)

/-- The strip drawing of a gadget is an ordered boundary drawing. -/
theorem toGraph_drawing (A : Gad) : Nonempty (OrderedBoundaryDrawing A.toGraph) := by
  let strip := TwoSorted.binaryStripOrderedDrawing (Classical.choice A.plane.exists_stripDrawing)
  let compare := A.G.reindexEquiv (finTwoEquiv.symm.sumCongr (Equiv.refl _)) (Equiv.refl _)
  exact ⟨OrderedBoundaryDrawing.ofNonnegative (strip.drawing.transport compare)
    (fun v => strip.nonnegative (compare.vertex.symm v)) strip.curves strip.axis strip.order⟩

/-- The boundary value of the graph of a gadget is its signature. -/
theorem toGraph_value {C K : Type} [Fintype C] [CommSemiring K] (A : Gad) (M : Matrix C C K)
    (v : Fin 2 → C) :
    boundaryGraphValue A.toGraph (fun _ => M) (fun _ => 1) v = A.sig M (v 0) (v 1) := by
  simp only [boundaryGraphValue, sig, TwoTerminal.signature, TwoTerminal.assignmentWeight,
    TwoTerminal.edgeWeight, toGraph, MultiGraph.reindex]
  refine Finset.sum_congr rfl fun σ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  have key : ∀ u : Bool ⊕ A.I, Sum.elim v σ ((Equiv.sumCongr finTwoEquiv.symm (Equiv.refl _)) u) =
      TwoTerminal.extend (v 0) (v 1) σ u := by
    rintro ((_ | _) | x) <;> rfl
  simp only [Equiv.refl_symm, Equiv.refl_apply, key]

/-- The degree of a mark in the graph of a gadget is the gadget's degree at that mark. -/
theorem toGraph_degree (A : Gad) (i : Fin 2) :
    A.toGraph.degree (.inl i) = A.deg (finTwoEquiv i) := by
  simp only [deg, degree_eq_sum, toGraph, MultiGraph.reindex, Equiv.refl_symm, Equiv.refl_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  have key : ∀ u : Bool ⊕ A.I,
      ((Equiv.sumCongr finTwoEquiv.symm (Equiv.refl A.I)) u = .inl i) ↔ u = .inl (finTwoEquiv i) := by
    intro u
    rw [← Equiv.eq_symm_apply]
    rfl
  simp only [key]
  convert rfl

/-- The graph of a connected gadget is connected. -/
theorem toGraph_connected (A : Gad) (h : A.Conn) : GraphConnected A.toGraph := by
  have base : ∀ u, Relation.EqvGen (EndpointStep A.toGraph.src A.toGraph.dst) (.inl 0) u := by
    intro u
    have := eqvGen_map A.G A.toGraph (Equiv.sumCongr finTwoEquiv.symm (Equiv.refl _)) id
      (fun _ => rfl) (fun _ => rfl)
      (h ((Equiv.sumCongr finTwoEquiv.symm (Equiv.refl _)).symm u))
    rw [Equiv.apply_symm_apply] at this
    exact this
  exact fun u v => ((base u).symm _ _).trans _ _ _ (base v)

/-- A two-mark ordered boundary graph as a gadget. -/
def ofOrdered {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E)
    (D : OrderedBoundaryDrawing G) : Gad where
  I := V
  E := E
  G := G.reindex (Equiv.sumCongr finTwoEquiv (Equiv.refl _)) (Equiv.refl _)
  plane := by
    let i := G.reindexEquiv (Equiv.sumCongr finTwoEquiv (Equiv.refl V)) (Equiv.refl E)
    refine ⟨D.drawing.transport i, ?_⟩
    have hs : ∀ p ∈ D.drawing.support, 0 ≤ p.2 := by
      rintro p (⟨u, rfl⟩ | hp)
      · rcases u with j | v
        · exact (D.boundaryAxis j).ge
        · exact (D.privateVertices v).le
      · simp only [Set.mem_iUnion, Set.mem_range] at hp
        obtain ⟨e, t, rfl⟩ := hp
        by_cases ht : Inside t
        · exact (D.privateCurves e t ht).le
        · have : t = 0 ∨ t = 1 := by
            have h0 := t.2.1
            have h1 := t.2.2
            simp only [Inside, not_and_or, not_lt] at ht
            rcases ht with ht | ht
            · left; exact Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith)
            · right; exact Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)
          have hpt : ∀ u, 0 ≤ (D.drawing.point u).2 := by
            rintro (j | v)
            · exact (D.boundaryAxis j).ge
            · exact (D.privateVertices v).le
          rcases this with rfl | rfl
          · rw [D.drawing.curve_zero]; exact hpt _
          · rw [D.drawing.curve_one]; exact hpt _
    have := (D.drawing.outerCofacial_of_upperHalfPlane hs (.inl 0) (.inl 1)
      (D.boundaryAxis 0) (D.boundaryAxis 1))
    exact (MultiGraph.PlaneDrawing.outerCofacial_transport_iff D.drawing i _ _).mpr this

/-- The signature of the gadget read off an ordered drawing is the boundary value of the drawn
    graph. -/
theorem ofOrdered_sig {V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]
    (G : MultiGraph (Fin 2 ⊕ V) E) (D : OrderedBoundaryDrawing G) (M : Matrix C C K) (x y : C) :
    (ofOrdered G D).sig M x y = boundaryGraphValue G (fun _ => M) (fun _ => 1) ![x, y] := by
  simp only [boundaryGraphValue, sig, TwoTerminal.signature, TwoTerminal.assignmentWeight,
    TwoTerminal.edgeWeight, ofOrdered, MultiGraph.reindex]
  refine Finset.sum_congr rfl fun σ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  have key : ∀ u : Fin 2 ⊕ V, TwoTerminal.extend x y σ
      ((Equiv.sumCongr finTwoEquiv (Equiv.refl _)) u) = Sum.elim ![x, y] σ u := by
    rintro (j | v)
    · fin_cases j <;> rfl
    · rfl
  simp only [Equiv.refl_symm, Equiv.refl_apply, key]

/-- A two-terminal gadget from an ordered graph is rooted. -/
theorem ofOrdered_rooted {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E)
    (D : OrderedBoundaryDrawing G)
    (h : ∀ u, ∃ i, Relation.EqvGen (EndpointStep G.src G.dst) (.inl i) u) :
    (ofOrdered G D).Rooted := by
  intro u
  obtain ⟨i, hi⟩ := h ((Equiv.sumCongr finTwoEquiv (Equiv.refl V)).symm u)
  have := eqvGen_map G (ofOrdered G D).G (Equiv.sumCongr finTwoEquiv (Equiv.refl V)) id
    (fun _ => rfl) (fun _ => rfl) hi
  have e : (Equiv.sumCongr finTwoEquiv (Equiv.refl V))
      ((Equiv.sumCongr finTwoEquiv (Equiv.refl V)).symm u) = u := Equiv.apply_symm_apply _ u
  rw [e] at this
  fin_cases i
  · exact .inl this
  · exact .inr this

end Ordered

end Gad

end SymPlGH.FiniteType
