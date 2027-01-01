module

public import SymPlGH.Structure.Primary.FieldGadgetValue
public import SymPlGH.FiniteType.ClosedComponents
public import SymPlGH.Problem.Marked.MarkedBoundaryReadout
public import SymPlGH.Problem.TwoSorted.TwoSortedBoundaryDrawingBridge
public import SymPlGH.Problem.Ordered.OrderedBoundaryAdjacentEdge
public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedNormalization
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedSwap

@[expose] public section

attribute [local simp] Function.swap

/-!
# Field networks of the gadgets of a section

See Lemma 10.4. The section of a moment at an odd label is the problem with the
second factor `C` as block and the moments read at that odd label as column fields
(`sectionPalette`). A binary gadget of the section with its ports on the rows becomes a field
network: its closed components are deleted, its columns are the midpoints, its rows the old
vertices, and one extra column joins the two ports (`sectionNetwork`). The extra column carries
exponents that vanish on `C`; it connects the network without changing its value on `C`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph SymPlGH.FiniteType
open SymPlGH.Algorithm.Pfaffian PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationContour
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators

section Palette

variable {F : ExactFieldPresentation} {l r q m n : ℕ} (D : TwinPhaseCompletionData F l r q q)
  (C : Matrix (Fin n) (Fin n) F.K) (column : Fin q ≃ Fin m × Fin n) (sector : Fin m)

/-- The section of the column moments at the odd label `sector`: block `C`, no row fields, the
normalized column moments read at `column.symm (sector, ·)` as column fields. -/
abbrev sectionPresentation : Presentation n n where
  field := F
  block := C
  leftFields := []
  rightFields := List.ofFn fun k : Fin D.period => fun y => D.normalizedRightMoment k (column.symm (sector, y))

/-- The palette of the section at the order `gcd(o, D.gradeOrder)`: the grades of the
normalized palette reduced to that order. -/
def sectionPalette (o : ℕ) : ResiduePalette (sectionPresentation D C column sector) where
  leftOrder := Nat.gcd o D.gradeOrder
  rightOrder := Nat.gcd o D.gradeOrder
  leftPositive := Nat.gcd_pos_of_pos_right _ D.gradeOrder_pos
  rightPositive := Nat.gcd_pos_of_pos_right _ D.gradeOrder_pos
  left_grade _ := 0
  right_grade k := k.val % Nat.gcd o D.gradeOrder
  leftGrade_lt _ := Nat.gcd_pos_of_pos_right _ D.gradeOrder_pos
  rightGrade_lt _ := Nat.mod_lt _ (Nat.gcd_pos_of_pos_right _ D.gradeOrder_pos)

end Palette

namespace FieldNetwork

variable {n : ℕ} (N : FieldNetwork n)

/-- A midpoint at a vertex: the vertex itself, or a midpoint with a half-edge to it. -/
def Near (u : Fin n ⊕ (N.V ⊕ N.M)) (μ : N.M) : Prop :=
  u = .inr (.inr μ) ∨ ∃ h, N.mid h = μ ∧ halfDst (M := N.M) N.old h = u

/-- The source of a half-edge is near its midpoint. -/
theorem near_of_half (h : N.H) : N.Near (halfSrc (V := N.V) N.mid h) (N.mid h) := .inl rfl

/-- The end of a half-edge is near its midpoint. -/
theorem near_of_half' (h : N.H) : N.Near (halfDst (M := N.M) N.old h) (N.mid h) := .inr ⟨h, rfl, rfl⟩

/-- Midpoints near a common vertex share an old vertex. -/
theorem shareOld_of_near {u : Fin n ⊕ (N.V ⊕ N.M)} {μ μ' : N.M} (hμ : N.Near u μ) (hμ' : N.Near u μ') :
    Relation.EqvGen N.ShareOld μ μ' := by
  rcases hμ with rfl | ⟨h, rfl, hu⟩ <;> rcases hμ' with e | ⟨h', rfl, hu'⟩
  · cases e
    exact .refl _
  · exact absurd hu' (N.halfDst_ne_mid h' _)
  · exact absurd (hu.trans e) (N.halfDst_ne_mid h _)
  · refine .rel _ _ ⟨h, h', rfl, rfl, ?_⟩
    have := hu.trans hu'.symm
    unfold halfDst at this
    have inj : Function.Injective (oldVertex (n := n) (V := N.V) (M := N.M)) := by
      rintro (a | a) (b | b) e <;> simp_all [oldVertex]
    exact inj this

/-- Midpoints near two vertices joined in the half-edge graph are linked through shared old
vertices, and one vertex has a midpoint near it exactly when the other has. -/
theorem near_eqvGen {u w : Fin n ⊕ (N.V ⊕ N.M)}
    (hc : Relation.EqvGen (EndpointStep (halfSrc (V := N.V) N.mid) (halfDst (M := N.M) N.old)) u w) :
    (∀ μ μ', N.Near u μ → N.Near w μ' → Relation.EqvGen N.ShareOld μ μ') ∧
      ((∃ μ, N.Near u μ) ↔ ∃ μ', N.Near w μ') := by
  induction hc with
  | rel a b hab =>
    obtain ⟨h, rfl, rfl⟩ := hab
    refine ⟨fun μ μ' hμ hμ' => ?_, ⟨fun _ => ⟨_, N.near_of_half' h⟩, fun _ => ⟨_, N.near_of_half h⟩⟩⟩
    exact (N.shareOld_of_near hμ (N.near_of_half h)).trans _ _ _
      (N.shareOld_of_near (N.near_of_half' h) hμ')
  | refl a => exact ⟨fun μ μ' hμ hμ' => N.shareOld_of_near hμ hμ', Iff.rfl⟩
  | symm a b _ ih => exact ⟨fun μ μ' hμ hμ' => (ih.1 μ' μ hμ' hμ).symm, ih.2.symm⟩
  | trans a b c _ _ ih1 ih2 =>
    refine ⟨fun μ μ' hμ hμ' => ?_, ih1.2.trans ih2.2⟩
    obtain ⟨ν, hν⟩ := ih1.2.mp ⟨μ, hμ⟩
    exact (ih1.1 μ ν hμ hν).trans _ _ _ (ih2.1 ν μ' hν hμ')

/-- Midpoints all joined to one vertex in the half-edge graph are connected through shared old
vertices. -/
theorem connected_of_eqvGen (base : Fin n ⊕ (N.V ⊕ N.M))
    (reach : ∀ μ, Relation.EqvGen (EndpointStep (halfSrc (V := N.V) N.mid) (halfDst (M := N.M) N.old))
      base (.inr (.inr μ))) (μ μ' : N.M) : Relation.EqvGen N.ShareOld μ μ' := by
  have a := N.near_eqvGen (reach μ)
  have b := N.near_eqvGen (reach μ')
  obtain ⟨ν, hν⟩ := a.2.mpr ⟨μ, .inl rfl⟩
  exact (a.1 ν μ hν (.inl rfl)).symm.trans _ _ _ (b.1 ν μ' hν (.inl rfl))

/-- A midpoint without half-edges is joined to nothing else in the half-edge graph. -/
theorem eqvGen_isolated_mid {μ : N.M} (none : ∀ h, N.mid h ≠ μ) {x y : Fin n ⊕ (N.V ⊕ N.M)}
    (hc : Relation.EqvGen (EndpointStep (halfSrc (V := N.V) N.mid) (halfDst (M := N.M) N.old)) x y) :
    x = .inr (.inr μ) ↔ y = .inr (.inr μ) := by
  induction hc with
  | rel a b hab =>
    obtain ⟨h, rfl, rfl⟩ := hab
    constructor
    · intro e
      exact absurd (by simpa [halfSrc] using e) (none h)
    · intro e
      exact absurd e (N.halfDst_ne_mid h μ)
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- A vertex joined to a vertex with a near midpoint has a near midpoint. -/
theorem exists_near_of_eqvGen {u w : Fin n ⊕ (N.V ⊕ N.M)}
    (hc : Relation.EqvGen (EndpointStep (halfSrc (V := N.V) N.mid) (halfDst (M := N.M) N.old)) u w)
    (hu : ∃ μ, N.Near u μ) : ∃ μ, N.Near w μ :=
  (N.near_eqvGen hc).2.mp hu

end FieldNetwork

section Graph

variable (g : PlaneInput) (ports : Fin 2 ↪ ShoreVertices g.val)

/-- The graph of a plane input with the ports listed first. -/
abbrev portGraph := graphWithOrderedPorts g ports

/-- The live private vertices that are rows. -/
abbrev LiveRows := {p : LiveVertex (portGraph g ports) // p.val.val.isLeft = true}

/-- The live private vertices that are columns. -/
abbrev LiveCols := {p : LiveVertex (portGraph g ports) // ¬ p.val.val.isLeft = true}

/-- The live vertices as terminals, rows and columns. -/
def liveSplit : Fin 2 ⊕ LiveVertex (portGraph g ports) ≃ Bool ⊕ (LiveRows g ports ⊕ LiveCols g ports) :=
  Equiv.sumCongr finTwoEquiv (Equiv.sumCompl _).symm

/-- The live graph as a two-terminal graph on rows and columns. -/
def liveGadget : TwoTerminal (LiveRows g ports ⊕ LiveCols g ports) (LiveEdge (portGraph g ports)) :=
  (liveGraph (portGraph g ports)).reindex (liveSplit g ports) (Equiv.refl _)

variable (left : ∀ i, shoreSide (ports i) = false)

/-- Each edge of the port graph starts at its left endpoint. -/
theorem portGraph_src (e : Fin g.val.edges.length) :
    TwoSorted.orderedPortVertexEquiv ports ((portGraph g ports).src e) =
      (Sum.inl ⟨(g.val.edges.get e).1, (Classical.choose g.property e).1⟩ : ShoreVertices g.val) := by
  change TwoSorted.orderedPortVertexEquiv ports ((TwoSorted.orderedPortVertexEquiv ports).symm _) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Each edge of the port graph ends at its right endpoint. -/
theorem portGraph_dst (e : Fin g.val.edges.length) :
    TwoSorted.orderedPortVertexEquiv ports ((portGraph g ports).dst e) =
      (Sum.inr ⟨(g.val.edges.get e).2, (Classical.choose g.property e).2⟩ : ShoreVertices g.val) := by
  change TwoSorted.orderedPortVertexEquiv ports ((TwoSorted.orderedPortVertexEquiv ports).symm _) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Reachable row vertices split as rows. -/
theorem liveSplit_row (u : Fin 2 ⊕ {v : ShoreVertices g.val // v ∉ Set.range ports})
    (hu : Reach (portGraph g ports) u) (row : Fin g.val.leftVertices)
    (hs : TwoSorted.orderedPortVertexEquiv ports u = .inl row) :
    ∃ w : Fin 2 ⊕ LiveRows g ports, liveSplit g ports (liveVertex _ u hu) = rowLift w := by
  rcases u with i | p
  · refine ⟨.inl i, ?_⟩
    change Sum.inl (finTwoEquiv i) = Sum.inl (decide (i = 1))
    fin_cases i <;> rfl
  · have hp : p.val = .inl row := hs
    have isLeft : (⟨p, hu⟩ : LiveVertex (portGraph g ports)).val.val.isLeft = true := by
      change p.val.isLeft = true
      rw [hp]
      rfl
    refine ⟨Sum.inr (⟨⟨p, hu⟩, isLeft⟩ : LiveRows g ports), ?_⟩
    change Sum.inr ((Equiv.sumCompl _).symm (⟨p, hu⟩ : LiveVertex (portGraph g ports))) = _
    rw [Equiv.sumCompl_symm_apply_of_pos (p := fun x : LiveVertex (portGraph g ports) => x.val.val.isLeft = true) isLeft]
    rfl

include left in
/-- Reachable column vertices split as columns. -/
theorem liveSplit_col (u : Fin 2 ⊕ {v : ShoreVertices g.val // v ∉ Set.range ports})
    (hu : Reach (portGraph g ports) u) (col : Fin g.val.rightVertices)
    (hd : TwoSorted.orderedPortVertexEquiv ports u = .inr col) :
    ∃ c : LiveCols g ports, liveSplit g ports (liveVertex _ u hu) = .inr (.inr c) := by
  rcases u with i | p
  · exfalso
    change ports i = _ at hd
    have := left i
    rw [hd] at this
    exact Bool.noConfusion this
  · have hp : p.val = .inr col := hd
    have notLeft : ¬ (⟨p, hu⟩ : LiveVertex (portGraph g ports)).val.val.isLeft = true := by
      change ¬ p.val.isLeft = true
      rw [hp]
      simp
    refine ⟨(⟨⟨p, hu⟩, notLeft⟩ : LiveCols g ports), ?_⟩
    change Sum.inr ((Equiv.sumCompl _).symm (⟨p, hu⟩ : LiveVertex (portGraph g ports))) = _
    rw [Equiv.sumCompl_symm_apply_of_neg (p := fun x : LiveVertex (portGraph g ports) => x.val.val.isLeft = true) notLeft]

/-- Every live edge starts at a lifted row vertex. -/
theorem liveGadget_src (e : LiveEdge (portGraph g ports)) :
    ∃ w : Fin 2 ⊕ LiveRows g ports, (liveGadget g ports).src e = rowLift w :=
  liveSplit_row g ports _ e.property _ (portGraph_src g ports e.val)

include left in
/-- Every live edge ends at a column vertex. -/
theorem liveGadget_dst (e : LiveEdge (portGraph g ports)) :
    ∃ c : LiveCols g ports, (liveGadget g ports).dst e = .inr (.inr c) :=
  liveSplit_col g ports left _ (reach_dst e.val e.property) _ (portGraph_dst g ports e.val)

variable (order : g.HasOrderedBoundary ports)

include order in
/-- The live graph with an edge joining the two ports is planar. -/
theorem liveGadget_withEdge_planar : ((liveGadget g ports).withEdge (.inl false) (.inl true)).Planar := by
  let D := SymPlGH.FiniteType.OrderedBoundaryDrawing.live _
    (Classical.choice (exists_graphWithOrderedPorts_drawing g ports order))
  let D1 := D.addAdjacentEdge (0 : Fin (2 - 1))
  let i : IncidenceEquiv ((liveGraph (portGraph g ports)).withEdge (.inl (Fisher.pathSource (0 : Fin (2 - 1))))
      (.inl (Fisher.pathTarget (0 : Fin (2 - 1)))))
      ((liveGadget g ports).withEdge (.inl false) (.inl true)) :=
    { vertex := liveSplit g ports
      edge := Equiv.refl _
      src_eq := by rintro (e | u) <;> rfl
      dst_eq := by rintro (e | u) <;> rfl }
  exact ⟨D1.drawing.transport i⟩

include order in
/-- The live gadget is a planar edge gadget. -/
theorem liveGadget_plane : TwoTerminal.PlanarEdgeGadget (liveGadget g ports) :=
  planarEdgeGadget_of_withEdge_planar _ (liveGadget_withEdge_planar g ports order)

/-- The vertices of the live graph with the extra column. -/
def sectionVertexEquiv :
    (LiveRows g ports ⊕ LiveCols g ports) ⊕ (Unit ⊕ (Empty ⊕ Empty)) ≃
      LiveRows g ports ⊕ (LiveCols g ports ⊕ Unit) where
  toFun
    | .inl (.inl r) => .inl r
    | .inl (.inr c) => .inr (.inl c)
    | .inr (.inl _) => .inr (.inr ())
    | .inr (.inr (.inl x)) => x.elim
    | .inr (.inr (.inr x)) => x.elim
  invFun
    | .inl r => .inl (.inl r)
    | .inr (.inl c) => .inl (.inr c)
    | .inr (.inr _) => .inr (.inl ())
  left_inv := by
    rintro ((r | c) | (u | (x | x)))
    · rfl
    · rfl
    · rfl
    · exact x.elim
    · exact x.elim
  right_inv := by
    rintro (r | (c | u)) <;> rfl

/-- The live graph with the extra column joined to the two ports. -/
def sectionGadget : TwoTerminal (LiveRows g ports ⊕ (LiveCols g ports ⊕ Unit))
    (LiveEdge (portGraph g ports) ⊕ (Unit ⊕ Unit)) :=
  ((liveGadget g ports).parallel apexPath).reindexInternal (sectionVertexEquiv g ports) (Equiv.refl _)

include order in
/-- The section gadget is a planar edge gadget. -/
theorem sectionGadget_plane : TwoTerminal.PlanarEdgeGadget (sectionGadget g ports) :=
  TwoTerminal.reindexInternal_planar _ _ _ (TwoTerminal.PlanarEdgeGadget.parallel
    (liveGadget_plane g ports order)
    (TwoTerminal.PlanarEdgeGadget.series TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget
      TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget))

/-- The midpoint of a half-edge of the section network. -/
def sectionMid : LiveEdge (portGraph g ports) ⊕ (Unit ⊕ Unit) → LiveCols g ports ⊕ Unit
  | .inl e => .inl (liveGadget_dst g ports left e).choose
  | .inr _ => .inr ()

/-- The old vertex of a half-edge of the section network. -/
def sectionOld : LiveEdge (portGraph g ports) ⊕ (Unit ⊕ Unit) → Fin 2 ⊕ LiveRows g ports
  | .inl e => (liveGadget_src g ports e).choose
  | .inr (.inl _) => .inl 0
  | .inr (.inr _) => .inl 1

/-- The half-edge from the extra column to the second port is reversed in the gadget. -/
def sectionFlip : LiveEdge (portGraph g ports) ⊕ (Unit ⊕ Unit) → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true))

include order in
/-- The section apex graph is planar. -/
theorem sectionApex_planar :
    (apexGraph (halfSrc (V := LiveRows g ports) (sectionMid g ports left))
      (halfDst (M := LiveCols g ports ⊕ Unit) (sectionOld g ports))).Planar := by
  refine apexGraph_planar_of_bipartite (sectionGadget g ports) _ _ (sectionFlip g ports) ?_ ?_
    (sectionGadget_plane g ports order)
  · rintro (e | (u | u))
    · change (Equiv.sumCongr (Equiv.refl Bool) (sectionVertexEquiv g ports))
        (TwoTerminal.parallelLeft ((liveGadget g ports).src e)) = _
      have spec := (liveGadget_src g ports e).choose_spec
      rw [spec]
      change _ = rowLift (liveGadget_src g ports e).choose
      generalize (liveGadget_src g ports e).choose = w
      rcases w with k | r <;> rfl
    · rfl
    · rfl
  · rintro (e | (u | u))
    · change (Equiv.sumCongr (Equiv.refl Bool) (sectionVertexEquiv g ports))
        (TwoTerminal.parallelLeft ((liveGadget g ports).dst e)) = _
      rw [(liveGadget_dst g ports left e).choose_spec]
      rfl
    · rfl
    · rfl

/-- **The field network of a binary section gadget**: its live rows are the old vertices, its
live columns and the extra column the midpoints. -/
abbrev sectionNetwork : FieldNetwork 2 where
  V := LiveRows g ports
  M := LiveCols g ports ⊕ Unit
  H := LiveEdge (portGraph g ports) ⊕ (Unit ⊕ Unit)
  mid := sectionMid g ports left
  old := sectionOld g ports
  rows := Classical.choose (exists_planeRows _ (sectionApex_planar g ports left order))
  plane := Classical.choose_spec (exists_planeRows _ (sectionApex_planar g ports left order))
  apexRow := by
    refine isRotated_of_two ((Classical.choose (exists_planeRows _
      (sectionApex_planar g ports left order))).nodup none) (by simp) fun d => ?_
    rw [(Classical.choose (exists_planeRows _ (sectionApex_planar g ports left order))).mem]
    rcases d with ⟨(k | p), (_ | _)⟩
    · simp [MultiGraph.dartPair, apexGraph]
    · fin_cases k <;> simp [MultiGraph.dartPair, apexGraph]
    · simp [MultiGraph.dartPair, apexGraph]
    · simp [MultiGraph.dartPair, apexGraph]

/-- The live split sends a left live vertex to the row part. -/
theorem liveSplit_inr_pos (p : LiveVertex (portGraph g ports)) (h : p.val.val.isLeft = true) :
    liveSplit g ports (.inr p) = .inr (.inl ⟨p, h⟩) := by
  change Sum.inr ((Equiv.sumCompl _).symm p) = _
  rw [Equiv.sumCompl_symm_apply_of_pos (p := fun x : LiveVertex (portGraph g ports) =>
    x.val.val.isLeft = true) h]

/-- The live split sends a right live vertex to the column part. -/
theorem liveSplit_inr_neg (p : LiveVertex (portGraph g ports)) (h : ¬ p.val.val.isLeft = true) :
    liveSplit g ports (.inr p) = .inr (.inr ⟨p, h⟩) := by
  change Sum.inr ((Equiv.sumCompl _).symm p) = _
  rw [Equiv.sumCompl_symm_apply_of_neg (p := fun x : LiveVertex (portGraph g ports) =>
    x.val.val.isLeft = true) h]

/-- The vertices of the live graph as vertices of the section network. -/
def liveToSection : Fin 2 ⊕ LiveVertex (portGraph g ports) →
    Fin 2 ⊕ (LiveRows g ports ⊕ (LiveCols g ports ⊕ Unit)) := fun u =>
  match liveSplit g ports u with
  | .inl b => .inl (finTwoEquiv.symm b)
  | .inr (.inl r) => .inr (.inl r)
  | .inr (.inr c) => .inr (.inr (.inl c))

/-- Row vertices map to old section vertices. -/
theorem liveToSection_rowLift (u : Fin 2 ⊕ LiveVertex (portGraph g ports)) (w : Fin 2 ⊕ LiveRows g ports)
    (hu : liveSplit g ports u = rowLift w) :
    liveToSection g ports u = oldVertex w := by
  unfold liveToSection
  rw [hu]
  rcases w with k | r
  · fin_cases k <;> rfl
  · rfl

/-- Column vertices map to section columns. -/
theorem liveToSection_col (u : Fin 2 ⊕ LiveVertex (portGraph g ports)) (c : LiveCols g ports)
    (hu : liveSplit g ports u = .inr (.inr c)) :
    liveToSection g ports u = .inr (.inr (.inl c)) := by
  unfold liveToSection
  rw [hu]

/-- Every vertex of the section network is joined to the first port by half-edges. -/
theorem section_reach (x : Fin 2 ⊕ (LiveRows g ports ⊕ (LiveCols g ports ⊕ Unit))) :
    Relation.EqvGen (EndpointStep (halfSrc (V := LiveRows g ports) (sectionMid g ports left))
      (halfDst (M := LiveCols g ports ⊕ Unit) (sectionOld g ports))) (.inl 0) x := by
  let step := EndpointStep (halfSrc (V := LiveRows g ports) (sectionMid g ports left))
      (halfDst (M := LiveCols g ports ⊕ Unit) (sectionOld g ports))
  -- the extra column joins the two ports
  have zport (k : Fin 2) : Relation.EqvGen step (.inl 0) (.inl k) := by
    have z0 : Relation.EqvGen step (.inl 0) (.inr (.inr (.inr ()))) :=
      .symm _ _ (.rel _ _ ⟨.inr (.inl ()), rfl, rfl⟩)
    have z1 : Relation.EqvGen step (.inr (.inr (.inr ()))) (.inl 1) := .rel _ _ ⟨.inr (.inr ()), rfl, rfl⟩
    fin_cases k
    · exact .refl _
    · exact z0.trans _ _ _ z1
  -- live chains map to half-edge chains
  have live (u : Fin 2 ⊕ LiveVertex (portGraph g ports)) :
      Relation.EqvGen step (.inl 0) (liveToSection g ports u) := by
    obtain ⟨i, hi⟩ := live_rooted (portGraph g ports) u
    have mapped : ∀ {a b}, Relation.EqvGen (EndpointStep (liveGraph (portGraph g ports)).src
        (liveGraph (portGraph g ports)).dst) a b →
        Relation.EqvGen step (liveToSection g ports a) (liveToSection g ports b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        obtain ⟨e, rfl, rfl⟩ := hab
        have hs := liveToSection_rowLift g ports _ _ (liveGadget_src g ports e).choose_spec
        have hd := liveToSection_col g ports _ _ (liveGadget_dst g ports left e).choose_spec
        refine .symm _ _ (.rel _ _ ⟨.inl e, ?_, ?_⟩)
        · exact hd.symm
        · exact hs.symm
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
    have first : liveToSection g ports (.inl i) = .inl i := by
      change Sum.inl (finTwoEquiv.symm (finTwoEquiv i)) = _
      rw [Equiv.symm_apply_apply]
    exact (zport i).trans _ _ _ (first ▸ mapped hi)
  rcases x with k | (r | (c | u))
  · exact zport k
  · have := live (.inr r.val)
    have e : liveToSection g ports (.inr r.val) = .inr (.inl r) := by
      unfold liveToSection
      rw [liveSplit_inr_pos g ports r.val r.property]
    rwa [e] at this
  · have := live (.inr c.val)
    have e : liveToSection g ports (.inr c.val) = .inr (.inr (.inl c)) := by
      unfold liveToSection
      rw [liveSplit_inr_neg g ports c.val c.property]
    rwa [e] at this
  · exact .symm _ _ (.rel _ _ ⟨.inr (.inl ()), rfl, rfl⟩)

/-- The section network is connected. -/
theorem sectionNetwork_connected (μ μ' : (sectionNetwork g ports left order).M) :
    Relation.EqvGen (sectionNetwork g ports left order).ShareOld μ μ' :=
  (sectionNetwork g ports left order).connected_of_eqvGen (.inl 0)
    (fun _ => section_reach g ports left _) μ μ'

/-- Every edge of the section network is the middle of a half edge. -/
theorem sectionNetwork_midDegree (μ : (sectionNetwork g ports left order).M) :
    ∃ h, (sectionNetwork g ports left order).mid h = μ := by
  by_contra none
  push Not at none
  have := ((sectionNetwork g ports left order).eqvGen_isolated_mid none
    (section_reach g ports left (.inr (.inr μ)))).mpr rfl
  cases this

/-- Every section vertex has a half-edge. -/
theorem sectionNetwork_incident (w : Fin 2 ⊕ (sectionNetwork g ports left order).V) :
    ∃ h, (sectionNetwork g ports left order).halfEnd h = w := by
  let N := sectionNetwork g ports left order
  obtain ⟨μ, hμ⟩ := N.exists_near_of_eqvGen (section_reach g ports left (oldVertex w))
    ⟨.inr (), .inr ⟨.inr (.inl ()), rfl, rfl⟩⟩
  rcases hμ with e | ⟨h, _, hh⟩
  · rcases w with i | v <;> cases e
  · refine ⟨h, ?_⟩
    have inj : Function.Injective (oldVertex (n := 2) (V := N.V) (M := N.M)) := by
      rintro (a | a) (b | b) e <;> simp_all [oldVertex]
    exact inj hh

/-- Every inner vertex of the section network is an old end of a half edge. -/
theorem sectionNetwork_degree (v : (sectionNetwork g ports left order).V) :
    ∃ h, (sectionNetwork g ports left order).old h = .inr v :=
  sectionNetwork_incident g ports left order (.inr v)

/-- A live right vertex is the original right vertex. -/
theorem liveVertex_eq_inr {n' : ℕ} {W X : Type} {G : MultiGraph (Fin n' ⊕ W) X} (u : Fin n' ⊕ W)
    (hu : Reach G u) (x : LiveVertex G) (h : liveVertex G u hu = .inr x) : u = .inr x.val := by
  rcases u with i | p
  · cases h
  · exact congrArg Sum.inr (congrArg Subtype.val (Sum.inr_injective h))

/-- An original right vertex is live. -/
theorem liveVertex_of_eq_inr {n' : ℕ} {W X : Type} {G : MultiGraph (Fin n' ⊕ W) X} (u : Fin n' ⊕ W)
    (hu : Reach G u) (x : LiveVertex G) (h : u = .inr x.val) : liveVertex G u hu = .inr x := by
  subst h
  rfl

/-- The row lift is injective. -/
theorem rowLift_injective' : Function.Injective (rowLift (V := LiveRows g ports) (M := LiveCols g ports)) := by
  rintro (a | a) (b | b) h
  · fin_cases a <;> fin_cases b <;> first | rfl | cases h
  · cases h
  · cases h
  · cases h
    rfl

/-- The private vertex of the plane input under a live vertex. -/
abbrev liveShore (p : LiveVertex (portGraph g ports)) : ShoreVertices g.val := p.val.val

/-- **The old vertex of a half-edge** is the live row at the source of its edge. -/
theorem sectionOld_eq_row (e : LiveEdge (portGraph g ports)) (v : LiveRows g ports) :
    sectionOld g ports (.inl e) = .inr v ↔
      liveShore g ports v.val = .inl ⟨(g.val.edges.get e.val).1, (Classical.choose g.property e.val).1⟩ := by
  have spec := (liveGadget_src g ports e).choose_spec
  change liveSplit g ports (liveVertex _ ((portGraph g ports).src e.val) e.property) = _ at spec
  have hs := portGraph_src g ports e.val
  change (liveGadget_src g ports e).choose = .inr v ↔ _
  generalize (liveGadget_src g ports e).choose = w at spec ⊢
  have hv := liveSplit_inr_pos g ports v.val v.property
  constructor
  · rintro rfl
    have src := liveVertex_eq_inr _ _ _ ((liveSplit g ports).injective (spec.trans hv.symm))
    rw [src] at hs
    exact hs
  · intro hrow
    have src : (portGraph g ports).src e.val = .inr v.val.val := by
      apply (TwoSorted.orderedPortVertexEquiv ports).injective
      rw [hs]
      exact hrow.symm
    rw [liveVertex_of_eq_inr _ _ v.val src, hv] at spec
    exact (rowLift_injective' g ports spec.symm)

/-- **The midpoint of a half-edge** is the live column at the target of its edge. -/
theorem sectionMid_eq_col (e : LiveEdge (portGraph g ports)) (c : LiveCols g ports) :
    sectionMid g ports left (.inl e) = .inl c ↔
      liveShore g ports c.val = .inr ⟨(g.val.edges.get e.val).2, (Classical.choose g.property e.val).2⟩ := by
  have spec := (liveGadget_dst g ports left e).choose_spec
  change liveSplit g ports (liveVertex _ ((portGraph g ports).dst e.val) (reach_dst e.val e.property)) = _ at spec
  have hd := portGraph_dst g ports e.val
  change Sum.inl (liveGadget_dst g ports left e).choose = Sum.inl c ↔ _
  rw [Sum.inl.injEq]
  generalize (liveGadget_dst g ports left e).choose = w at spec ⊢
  have hc := liveSplit_inr_neg g ports c.val c.property
  constructor
  · rintro rfl
    have dst := liveVertex_eq_inr _ _ _ ((liveSplit g ports).injective (spec.trans hc.symm))
    rw [dst] at hd
    exact hd
  · intro hcol
    have dst : (portGraph g ports).dst e.val = .inr c.val.val := by
      apply (TwoSorted.orderedPortVertexEquiv ports).injective
      rw [hd]
      exact hcol.symm
    rw [liveVertex_of_eq_inr _ _ c.val dst, hc] at spec
    exact (Sum.inr_injective (Sum.inr_injective spec)).symm

/-- Every live row lies on the left shore. -/
theorem liveRow_index (v : LiveRows g ports) : ∃ i, liveShore g ports v.val = .inl i := by
  cases hx : v.val.val.val with
  | inl i => exact ⟨i, hx⟩
  | inr j =>
    have := v.property
    rw [hx] at this
    cases this

/-- Every live column lies on the right shore. -/
theorem liveCol_index (c : LiveCols g ports) : ∃ j, liveShore g ports c.val = .inr j := by
  cases hx : c.val.val.val with
  | inl i =>
    have := c.property
    rw [hx] at this
    exact absurd rfl this
  | inr j => exact ⟨j, hx⟩

/-- The row of the plane input under a live row. -/
def rowIndex (v : LiveRows g ports) : Fin g.val.leftVertices := (liveRow_index g ports v).choose

/-- The column of the plane input under a live column. -/
def colIndex (c : LiveCols g ports) : Fin g.val.rightVertices := (liveCol_index g ports c).choose

/-- An edge of the plane input with its row live is live. -/
theorem live_of_row (e : Fin g.val.edges.length) (v : LiveRows g ports)
    (he : (g.val.edges.get e).1 = (rowIndex g ports v).val) :
    Reach (portGraph g ports) ((portGraph g ports).src e) := by
  have src : (portGraph g ports).src e = .inr v.val.val := by
    apply (TwoSorted.orderedPortVertexEquiv ports).injective
    rw [portGraph_src]
    change _ = liveShore g ports v.val
    rw [(liveRow_index g ports v).choose_spec]
    exact congrArg Sum.inl (Fin.ext he)
  rw [src]
  exact v.val.property

/-- An edge of the plane input with its column live is live. -/
theorem live_of_col (e : Fin g.val.edges.length) (c : LiveCols g ports)
    (he : (g.val.edges.get e).2 = (colIndex g ports c).val) :
    Reach (portGraph g ports) ((portGraph g ports).src e) := by
  have dst : (portGraph g ports).dst e = .inr c.val.val := by
    apply (TwoSorted.orderedPortVertexEquiv ports).injective
    rw [portGraph_dst]
    change _ = liveShore g ports c.val
    rw [(liveCol_index g ports c).choose_spec]
    exact congrArg Sum.inr (Fin.ext he)
  have := c.val.property
  rw [← dst] at this
  exact this.of_eqvGen (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩))

/-- A function on the edges of the plane input, extended by zero on the extra half-edges. -/
def sectionLift {R : Type} [Zero R] (f : Fin g.val.edges.length → R) :
    LiveEdge (portGraph g ports) ⊕ (Unit ⊕ Unit) → R :=
  Sum.elim (fun e => f e.val) (fun _ => 0)

/-- Summing over live edges is summing over original edges. -/
theorem sum_liveEdges {R : Type} [AddCommMonoid R] (P : Fin g.val.edges.length → Prop) [DecidablePred P]
    (f : Fin g.val.edges.length → R) (live : ∀ e, P e → Reach (portGraph g ports) ((portGraph g ports).src e)) :
    (∑ e : LiveEdge (portGraph g ports), if P e.val then f e.val else 0) =
      ∑ e : Fin g.val.edges.length, if P e then f e else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun e => Reach (portGraph g ports) ((portGraph g ports).src e))
    (p := fun e => Reach (portGraph g ports) ((portGraph g ports).src e)) (by simp)
    (fun e => if P e then f e else 0), Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : P e
  · simp [he, live e he]
  · simp [he]

/-- **Sums over the half-edges at a live row** are sums over the edges at its row. -/
theorem sum_at_row {R : Type} [AddCommMonoid R] (f : Fin g.val.edges.length → R) (v : LiveRows g ports) :
    ∑ h ∈ Finset.univ.filter (fun h => sectionOld g ports h = .inr v), sectionLift g ports f h =
      ∑ e ∈ Finset.univ.filter (fun e : Fin g.val.edges.length =>
        (g.val.edges.get e).1 = (rowIndex g ports v).val), f e := by
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
  have z : (∑ u : Unit ⊕ Unit, if sectionOld g ports (.inr u) = .inr v then
      sectionLift g ports f (.inr u) else 0) = 0 :=
    Finset.sum_eq_zero fun u _ => by rcases u with _ | _ <;> simp [sectionOld]
  rw [z, add_zero]
  have key (e : LiveEdge (portGraph g ports)) :
      sectionOld g ports (.inl e) = .inr v ↔ (g.val.edges.get e.val).1 = (rowIndex g ports v).val := by
    rw [sectionOld_eq_row, (liveRow_index g ports v).choose_spec]
    constructor
    · intro h
      have := congrArg Fin.val (Sum.inl_injective h)
      exact this.symm
    · intro h
      exact congrArg Sum.inl (Fin.ext h.symm)
  refine Eq.trans ?_ (sum_liveEdges g ports _ f (fun e he => live_of_row g ports e v he))
  refine Finset.sum_congr rfl fun e _ => ?_
  exact if_congr (key e) rfl rfl

/-- **Sums over the half-edges at a live column** are sums over the edges at its column. -/
theorem sum_at_col {R : Type} [AddCommMonoid R] (f : Fin g.val.edges.length → R) (c : LiveCols g ports) :
    ∑ h ∈ Finset.univ.filter (fun h => sectionMid g ports left h = .inl c), sectionLift g ports f h =
      ∑ e ∈ Finset.univ.filter (fun e : Fin g.val.edges.length =>
        (g.val.edges.get e).2 = (colIndex g ports c).val), f e := by
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
  have z : (∑ u : Unit ⊕ Unit, if sectionMid g ports left (.inr u) = .inl c then
      sectionLift g ports f (.inr u) else 0) = 0 :=
    Finset.sum_eq_zero fun u _ => by simp [sectionMid]
  rw [z, add_zero]
  have key (e : LiveEdge (portGraph g ports)) :
      sectionMid g ports left (.inl e) = .inl c ↔ (g.val.edges.get e.val).2 = (colIndex g ports c).val := by
    rw [sectionMid_eq_col, (liveCol_index g ports c).choose_spec]
    constructor
    · intro h
      have := congrArg Fin.val (Sum.inr_injective h)
      exact this.symm
    · intro h
      exact congrArg Sum.inr (Fin.ext h.symm)
  refine Eq.trans ?_ (sum_liveEdges g ports _ f (fun e he => live_of_col g ports e c he))
  refine Finset.sum_congr rfl fun e _ => ?_
  exact if_congr (key e) rfl rfl

end Graph

section Legal

variable {F : ExactFieldPresentation} {l r q m n : ℕ} (D : TwinPhaseCompletionData F l r q q)
  (C : Matrix (Fin n) (Fin n) F.K) (column : Fin q ≃ Fin m × Fin n) (sector : Fin m) {o : ℕ}
  (G : ResidueBoundaryGadget (sectionPalette D C column sector o) (fun _ : Fin 2 => false))

/-- The field network of a binary section gadget. -/
abbrev gadgetSection : FieldNetwork 2 := sectionNetwork G.input.graph G.ports G.typed G.ordered

/-- The section presentation has as many right fields as the transposed normalized presentation has
    left fields. -/
theorem section_fields_length :
    (sectionPresentation D C column sector).rightFields.length =
      D.normalizedCompletedPresentation.transpose.leftFields.length := by
  simp [sectionPresentation, Presentation.transpose]

/-- The marks of the midpoints: the column marks of the gadget, none at the extra column. -/
def sectionMarks : (gadgetSection D C column sector G).M →
    List (Fin D.normalizedCompletedPresentation.transpose.leftFields.length) :=
  Sum.elim (fun c => (G.input.rightMarks (colIndex _ _ c)).map (Fin.cast (section_fields_length D C column sector)))
    (fun _ => [])

/-- The orientation residues on the second factor: one on the edges of the gadget, zero on the
half-edges of the extra column. -/
def sectionSigma : (gadgetSection D C column sector G).H → ℕ :=
  sectionLift G.input.graph G.ports (fun _ => 1)

/-- The section exponent reduces to the section lift. -/
theorem sectionSigma_cast {d : ℕ} (h : (gadgetSection D C column sector G).H) :
    ((sectionSigma D C column sector G h : ℕ) : ZMod d) =
      sectionLift G.input.graph G.ports (fun _ => (1 : ZMod d)) h := by
  rcases h with e | u
  · simp [sectionSigma, sectionLift]
  · simp [sectionSigma, sectionLift]

/-- The section mark grade reduces to the sum of mark grades. -/
theorem section_markGrade {d : ℕ} (hd : d ∣ Nat.gcd o D.gradeOrder) (c : LiveCols G.input.graph G.ports) :
    ((PlaneNetwork.markGrade D.normalizedCompletedPalette.transpose false
        (sectionMarks D C column sector G (.inl c)) : ℕ) : ZMod d) =
      (((G.input.rightMarks (colIndex _ _ c)).map (sectionPalette D C column sector o).right_grade).sum : ℕ) := by
  have elem (k N : ℕ) (hN : d ∣ N) : ((k % N : ℕ) : ZMod d) = (k : ZMod d) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr ((Nat.mod_modEq k N).of_dvd hN)
  change ((((List.map _ _).map _).sum : ℕ) : ZMod d) = _
  rw [List.map_map, Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  change ((k.val % D.gradeOrder : ℕ) : ZMod d) = ((k.val % Nat.gcd o D.gradeOrder : ℕ) : ZMod d)
  rw [elem _ _ (hd.trans (Nat.gcd_dvd_right _ _)), elem _ _ hd]

/-- **The vertex laws on the second factor** at the private rows. -/
theorem section_sigma_old {d : ℕ} (hd : d ∣ Nat.gcd o D.gradeOrder) (v : (gadgetSection D C column sector G).V) :
    ∑ h ∈ Finset.univ.filter (fun h => (gadgetSection D C column sector G).halfEnd h = .inr v),
      ((sectionSigma D C column sector G h : ℕ) : ZMod d) = 0 := by
  simp only [sectionSigma_cast]
  have := sum_at_row G.input.graph G.ports (fun _ => (1 : ZMod d)) v
  change ∑ h ∈ Finset.univ.filter (fun h => sectionOld _ _ h = .inr v), _ = _
  rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- the law of the gadget at a private row with no marks
  have priv : Sum.inl (rowIndex _ _ v) ∉ Set.range G.ports := by
    have := v.val.val.property
    change liveShore _ _ v.val ∉ _ at this
    rwa [(liveRow_index _ _ v).choose_spec] at this
  have law := G.legal.1 _ priv
  have empty : G.input.leftMarks (rowIndex _ _ v) = [] := by
    cases h : G.input.leftMarks (rowIndex _ _ v) with
    | nil => rfl
    | cons k _ => exact absurd k.isLt (by simp [sectionPresentation])
  rw [empty] at law
  have deg : (G.input.graph.val.leftDegree (rowIndex _ _ v) : ZMod d) = 0 := by
    have h0 : G.input.graph.val.leftDegree (rowIndex _ _ v) % Nat.gcd o D.gradeOrder = 0 := by
      have := law.symm
      simpa [sectionPalette] using this
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans (Nat.dvd_of_mod_eq_zero h0))
  simpa [GraphCode.leftDegree] using deg

/-- **The vertex laws on the second factor** at the midpoints. -/
theorem section_sigma_mid {d : ℕ} (hd : d ∣ Nat.gcd o D.gradeOrder) (μ : (gadgetSection D C column sector G).M) :
    ((PlaneNetwork.markGrade D.normalizedCompletedPalette.transpose false
        (sectionMarks D C column sector G μ) : ℕ) : ZMod d) =
      ∑ h ∈ Finset.univ.filter (fun h => (gadgetSection D C column sector G).mid h = μ),
        ((sectionSigma D C column sector G h : ℕ) : ZMod d) := by
  simp only [sectionSigma_cast]
  rcases μ with c | u
  · rw [section_markGrade D C column sector G hd]
    change _ = ∑ h ∈ Finset.univ.filter (fun h => sectionMid _ _ G.typed h = .inl c), _
    rw [sum_at_col G.input.graph G.ports G.typed (fun _ => (1 : ZMod d)) c, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    have notPort : Sum.inr (colIndex _ _ c) ∉ Set.range G.ports := by
      rintro ⟨i, hi⟩
      have := G.typed i
      rw [hi] at this
      cases this
    have law := G.legal.2 _ notPort
    have eq : (((G.input.rightMarks (colIndex _ _ c)).map (sectionPalette D C column sector o).right_grade).sum : ZMod d) =
        (G.input.graph.val.rightDegree (colIndex _ _ c) : ZMod d) := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
      have l2 : ((G.input.rightMarks (colIndex _ _ c)).map (sectionPalette D C column sector o).right_grade).sum
          ≡ G.input.graph.val.rightDegree (colIndex _ _ c) [MOD Nat.gcd o D.gradeOrder] := law
      exact (Nat.ModEq.of_dvd hd l2)
    rw [eq]
    simp [GraphCode.rightDegree]
  · refine Eq.trans (b := (0 : ZMod d)) ?_ ?_
    · change (((([] : List (Fin D.normalizedCompletedPresentation.transpose.leftFields.length)).map
        D.normalizedCompletedPalette.transpose.left_grade).sum : ℕ) : ZMod d) = 0
      simp
    · rw [Finset.sum_filter, Fintype.sum_sum_type]
      symm
      simp [sectionLift, sectionMid]

variable {T : ℕ} [NeZero T] (hco : Nat.Coprime o T) (hdiv : D.gradeOrder ∣ o * T)

include hco hdiv in
/-- The section network has a legal flow. -/
theorem section_exists_flow :
    ∃ f : (gadgetSection D C column sector G).H → ZMod T,
      ((gadgetSection D C column sector G).linkNetwork D.normalizedCompletedPresentation.transpose
        (fun h => crtExp hco (sectionSigma D C column sector G h) (f h).val)
        (fun _ => (crtExp hco 0 1, crtExp hco 0 (T - 1))) (sectionMarks D C column sector G)).Legal
          D.normalizedCompletedPalette.transpose ∧
      ∑ h ∈ Finset.univ.filter (fun h => (gadgetSection D C column sector G).halfEnd h = .inl 0), f h = 1 ∧
      ∀ v, ∑ h ∈ Finset.univ.filter (fun h => (gadgetSection D C column sector G).halfEnd h = .inr v), f h = 0 :=
  (gadgetSection D C column sector G).exists_legal_flow D.normalizedCompletedPresentation.transpose
    D.normalizedCompletedPalette.transpose hco hdiv hdiv (sectionSigma D C column sector G)
    (sectionMarks D C column sector G)
    (section_sigma_old D C column sector G (dvd_refl _))
    (section_sigma_mid D C column sector G (dvd_refl _))
    (sectionNetwork_connected G.input.graph G.ports G.typed G.ordered)
    (sectionNetwork_incident G.input.graph G.ports G.typed G.ordered) 0 1 (by decide)

/-- The flow of a section gadget. -/
def sectionFlow : (gadgetSection D C column sector G).H → ZMod T :=
  Classical.choose (section_exists_flow D C column sector G hco hdiv)

/-- **The palette network of a binary section gadget** over the transposed normalized palette. -/
abbrev sectionPaletteNet : PlaneNetwork D.normalizedCompletedPresentation.transpose 2 :=
  (gadgetSection D C column sector G).linkNetwork D.normalizedCompletedPresentation.transpose
    (fun h => crtExp hco (sectionSigma D C column sector G h) (sectionFlow D C column sector G hco hdiv h).val)
    (fun _ => (crtExp hco 0 1, crtExp hco 0 (T - 1))) (sectionMarks D C column sector G)

/-- The section palette network satisfies the residue law of the transposed palette. -/
theorem sectionPaletteNet_legal :
    (sectionPaletteNet D C column sector G hco hdiv).Legal D.normalizedCompletedPalette.transpose :=
  (Classical.choose_spec (section_exists_flow D C column sector G hco hdiv)).1

/-- The section flow out of port 0 sums to 1. -/
theorem sectionFlow_first :
    ∑ h ∈ Finset.univ.filter (fun h => (gadgetSection D C column sector G).halfEnd h = .inl 0),
      sectionFlow D C column sector G hco hdiv h = 1 :=
  (Classical.choose_spec (section_exists_flow D C column sector G hco hdiv)).2.1

/-- The section flow has total zero at old vertices. -/
theorem sectionFlow_old (v : (gadgetSection D C column sector G).V) :
    ∑ h ∈ Finset.univ.filter (fun h => (gadgetSection D C column sector G).halfEnd h = .inr v),
      sectionFlow D C column sector G hco hdiv h = 0 :=
  (Classical.choose_spec (section_exists_flow D C column sector G hco hdiv)).2.2 v

variable (A : Fin m → Fin m → F.K) (row : Fin q ≃ Fin m × Fin n)

/-- The odd labels and the two-power labels exchanged on the rows of the transposed palette. -/
def sectionRow : Fin q ≃ Fin n × Fin m := column.trans (Equiv.prodComm _ _)

/-- The odd labels and the two-power labels exchanged on the columns of the transposed palette. -/
def sectionCol : Fin q ≃ Fin n × Fin m := row.trans (Equiv.prodComm _ _)

/-- The inner sum of the section network at the odd label `x0`. -/
def sectionInner (b0 b1 : Fin n) (x0 : Fin m) : F.K :=
  ∑ b : (gadgetSection D C column sector G).V → Fin n, ∏ μ, ∑ a' : Fin n,
    @id F.K (PlaneNetwork.markValue D.normalizedCompletedPresentation.transpose false
      (sectionMarks D C column sector G μ) (.inl (column.symm (x0, a')))) *
    ∏ h ∈ Finset.univ.filter (fun h => (gadgetSection D C column sector G).mid h = μ),
      C (Sum.elim ![b0, b1] b ((gadgetSection D C column sector G).halfEnd h)) a' ^ sectionSigma D C column sector G h

set_option maxHeartbeats 2000000 in
/-- When the core splits into a Hadamard part and an inner part, the section tensor at two right
    colours is a power scalar times the sum over Hadamard columns of the port factors and the inner
    section value. -/
theorem sectionPaletteNet_tensor
    (split : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (Aroot : ∀ a b, A a b ^ T = 1) (Croot : ∀ x y, C x y ^ o = 1)
    (orth : ∀ x x', ∑ y, A y x * A y x' ^ (T - 1) = if x = x' then (m : F.K) else 0)
    (xp : Fin 2 → Fin q) :
    @id F.K ((sectionPaletteNet D C column sector G hco hdiv).tensor (fun i => .inr (xp i))) =
      ((n : F.K) * m) ^ Fintype.card (gadgetSection D C column sector G).InnerLink *
        (m : F.K) ^ Fintype.card (gadgetSection D C column sector G).V *
        ∑ x0 : Fin m, (∏ i, ∏ h ∈ Finset.univ.filter
            (fun h => (gadgetSection D C column sector G).halfEnd h = .inl i),
            A (row (xp i)).1 x0 ^ (sectionFlow D C column sector G hco hdiv h).val) *
          sectionInner D C column sector G (row (xp 0)).2 (row (xp 1)).2 x0 := by
  let N := gadgetSection D C column sector G
  let f := sectionFlow D C column sector G hco hdiv
  let σ := sectionSigma D C column sector G
  let τ : N.H → ℕ := fun h => (f h).val
  let bexp : N.H → ℕ := fun h => crtExp hco (σ h) (f h).val
  let α : N.InnerLink → ℕ := fun _ => crtExp hco 0 1
  let β : N.InnerLink → ℕ := fun _ => crtExp hco 0 (T - 1)
  let AL : Fin n → Fin n → F.K := fun x y => C y x
  let CL : Fin m → Fin m → F.K := fun a b => A b a
  let W : N.M → Fin q → F.K := fun μ i =>
    @id F.K (PlaneNetwork.markValue D.normalizedCompletedPresentation.transpose false
      (sectionMarks D C column sector G μ) (.inl i))
  have split' : ∀ i j, D.normalizedCompletedPresentation.transpose.block i j =
      AL (sectionRow column i).1 (sectionCol row j).1 * CL (sectionRow column i).2 (sectionCol row j).2 := by
    intro i j
    change D.core j i = _
    rw [split]
    exact mul_comm _ _
  have toLink : @id F.K ((sectionPaletteNet D C column sector G hco hdiv).tensor (fun i => .inr (xp i))) =
      linkValue AL CL (sectionRow column) (sectionCol row) N.mid N.halfEnd N.linkSrcMid N.linkDstMid
        bexp α β W xp := by
    unfold id
    rw [FieldNetwork.linkNetwork_tensor]
    simp only [linkValue, splitBlock, split']
    rfl
  have orthLink : ∀ ℓ x x', ∑ y, CL x y ^ α ℓ * CL x' y ^ β ℓ = if x = x' then (m : F.K) else 0 := by
    intro ℓ x x'
    simp only [α, β, CL, pow_crtExp_right hco (Aroot _ _), pow_one]
    exact orth x x'
  have private_ : ∀ v x y', ∏ h ∈ Finset.univ.filter (fun h => N.halfEnd h = .inr v), CL x y' ^ τ h = 1 := by
    intro v x y'
    rw [Finset.prod_pow_eq_pow_sum, pow_eq_of_modEq (Aroot y' x) (b := 0) ?_, pow_zero]
    push_cast [τ, ZMod.natCast_zmod_val]
    exact sectionFlow_old D C column sector G hco hdiv v
  have μ0 : N.M := .inr ()
  rw [toLink, linkValue_eq AL CL (sectionRow column) (sectionCol row) N.mid N.halfEnd N.linkSrcMid N.linkDstMid
    bexp α β W xp σ τ
    (fun h a b => pow_crtExp_left hco (Croot b a) _ _) (fun h x y => pow_crtExp_right hco (Aroot y x) _ _)
    (fun ℓ a b => by simp only [α, AL, pow_crtExp_left hco (Croot b a), pow_zero])
    (fun ℓ a b => by simp only [β, AL, pow_crtExp_left hco (Croot b a), pow_zero]) orthLink
    (N.midpoints_linked (sectionNetwork_connected G.input.graph G.ports G.typed G.ordered)) μ0 private_]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun x0 _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  unfold sectionInner
  refine Finset.sum_congr rfl fun b _ => Finset.prod_congr rfl fun μ _ => Finset.sum_congr rfl fun a' _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  simp only [AL, oldFirst]
  congr 2
  generalize N.halfEnd h = w
  rcases w with i | v
  · fin_cases i <;> rfl
  · rfl

end Legal

end SymPlGH.Structure.Primary
