module

public import SymPlGH.Problem.HolantRootedCompile

/-!
# Connectivity of the rooted compiled network

Two vertices of a multigraph are connected when a chain of edges joins them
(`Conn`). In a drawing with its rim the consecutive ports are connected; when
every vertex of the drawing is connected to a port (`PortConnected`), every
vertex of the rimmed and stemmed templates is connected to a port
(`stemmed_rim_conn`, `ofDrawing_rim_conn`). The compiled network with the free
root is then connected: the root reaches the first variable of every component
of the variable graph, consecutive ports of a row are joined inside its gate,
and every private vertex reaches a port (`rootNetwork_connected`,
`rootedGraph_connected`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork SymPlGH.OrderedGateFamily SymPlGH.Statement Fisher
open scoped Classical

/-- Vertices joined by a chain of edges. -/
def Conn {V E : Type} (G : PlanarHom.MultiGraph V E) : V → V → Prop :=
  Relation.EqvGen fun a b => ∃ e, G.src e = a ∧ G.dst e = b

/-- The endpoints of an edge are connected. -/
theorem Conn.edge {V E : Type} (G : PlanarHom.MultiGraph V E) (e : E) : Conn G (G.src e) (G.dst e) :=
  Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩

/-- Connectivity is symmetric. -/
theorem Conn.symm' {V E : Type} {G : PlanarHom.MultiGraph V E} {a b : V} (h : Conn G a b) : Conn G b a :=
  Relation.EqvGen.symm _ _ h

/-- Connectivity is transitive. -/
theorem Conn.trans' {V E : Type} {G : PlanarHom.MultiGraph V E} {a b c : V} (h : Conn G a b) (h' : Conn G b c) :
    Conn G a c :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Graph maps preserve connectivity. -/
theorem Conn.map {V E W F : Type} {G : PlanarHom.MultiGraph V E} {H : PlanarHom.MultiGraph W F} (f : V → W)
    (hf : ∀ e, ∃ e', H.src e' = f (G.src e) ∧ H.dst e' = f (G.dst e)) {a b : V} (h : Conn G a b) :
    Conn H (f a) (f b) := by
  induction h with
  | rel x y step =>
    obtain ⟨e, rfl, rfl⟩ := step
    obtain ⟨e', h1, h2⟩ := hf e
    exact Relation.EqvGen.rel _ _ ⟨e', h1, h2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Reindexing preserves connectivity. -/
theorem Conn.reindex {V E W F : Type} {G : PlanarHom.MultiGraph V E} (v : V ≃ W) (e : E ≃ F) {a b : V}
    (h : Conn G a b) : Conn (G.reindex v e) (v a) (v b) :=
  Conn.map v (fun x => ⟨e x, by simp [MultiGraph.reindex], by simp [MultiGraph.reindex]⟩) h

/-- Every vertex of a drawing is connected to a port. -/
def PortConnected {n : ℕ} {V E : Type} (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) : Prop :=
  ∀ v : V, ∃ p, Conn G (.inr v) (.inl p)

section Templates

variable {n : ℕ} {V E : Type} (G : PlanarHom.MultiGraph (Fin n ⊕ V) E)

/-- Consecutive ports are connected in the rim graph. -/
theorem rim_conn_ports (k : Fin (n - 1)) : Conn (rimGraph G) (.inl (pathSource k)) (.inl (pathTarget k)) :=
  Conn.edge (rimGraph G) (.inr ⟨k.val, k.isLt⟩)

/-- Connections in a graph persist in its rim graph. -/
theorem rim_conn_of {a b : Fin n ⊕ V} (h : Conn G a b) : Conn (rimGraph G) a b :=
  Conn.map id (fun e => ⟨.inl e, rfl, rfl⟩) h

/-- A new stem keeps the gadget connected. -/
theorem stem_conn_new (i : Fin n) : Conn (portStemGraph G) (.inl i) (.inr (.inl i)) :=
  Conn.edge (portStemGraph G) (.inr i)

/-- Stemming a connected gadget keeps it connected. -/
theorem stem_conn_of {a b : Fin n ⊕ V} (h : Conn G a b) : Conn (portStemGraph G) (.inr a) (.inr b) :=
  Conn.map Sum.inr (fun e => ⟨.inl e, rfl, rfl⟩) h

end Templates

/-- Every template vertex is connected to a port, and consecutive ports are connected. -/
def TemplateConn {b n : ℕ} (D : DrawnTemplate b n) : Prop :=
  (∀ x : Fin n ⊕ Fin D.privateCount, ∃ i, Conn D.graph x (.inl i)) ∧
    ∀ k : Fin (n - 1), Conn D.graph (.inl (pathSource k)) (.inl (pathTarget k))

/-- The stemmed rim template of a port-connected graph is connected. -/
theorem stemmed_rim_conn {b n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E)
    (D : OrderedBoundaryDrawing G) (label : E ⊕ Fin (n - 1) → Fin b) (tie : Fin b) (hG : PortConnected G) :
    TemplateConn (DrawnTemplate.stemmed (rimGraph G) D.rim label tie) := by
  let vtx := (Equiv.refl (Fin n)).sumCongr (Fintype.equivFin (Fin n ⊕ V))
  let ed := Fintype.equivFin ((E ⊕ Fin (n - 1)) ⊕ Fin n)
  have tr : ∀ {a c}, Conn (portStemGraph (rimGraph G)) a c →
      Conn (DrawnTemplate.stemmed (rimGraph G) D.rim label tie).graph (vtx a) (vtx c) :=
    fun h => Conn.reindex vtx ed h
  have toPort : ∀ y : Fin n ⊕ V, ∃ i, Conn (portStemGraph (rimGraph G)) (.inr y) (.inl i) := by
    rintro (k | v)
    · exact ⟨k, (stem_conn_new _ k).symm'⟩
    · obtain ⟨p, hp⟩ := hG v
      exact ⟨p, (stem_conn_of _ (rim_conn_of G hp)).trans' (stem_conn_new _ p).symm'⟩
  refine ⟨?_, fun k => ?_⟩
  · rintro (i | x)
    · exact ⟨i, Relation.EqvGen.refl _⟩
    · obtain ⟨i, hi⟩ := toPort ((Fintype.equivFin _).symm x)
      refine ⟨i, ?_⟩
      have := tr hi
      have e : vtx (.inr ((Fintype.equivFin _).symm x)) = .inr x :=
        congrArg Sum.inr ((Fintype.equivFin _).apply_symm_apply x)
      rw [e] at this
      exact this
  · have h := ((stem_conn_new (rimGraph G) (pathSource k)).trans'
      (stem_conn_of _ (rim_conn_ports G k))).trans' (stem_conn_new (rimGraph G) (pathTarget k)).symm'
    exact tr h

/-- The rim template of a port-connected graph is connected. -/
theorem ofDrawing_rim_conn {b n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E)
    (D : OrderedBoundaryDrawing G) (label : E ⊕ Fin (n - 1) → Fin b) (hG : PortConnected G) :
    TemplateConn (DrawnTemplate.ofDrawing (rimGraph G) D.rim label) := by
  let vtx := (Equiv.refl (Fin n)).sumCongr (Fintype.equivFin V)
  let ed := Fintype.equivFin (E ⊕ Fin (n - 1))
  have tr : ∀ {a c}, Conn (rimGraph G) a c →
      Conn (DrawnTemplate.ofDrawing (rimGraph G) D.rim label).graph (vtx a) (vtx c) :=
    fun h => Conn.reindex vtx ed h
  refine ⟨?_, fun k => tr (rim_conn_ports G k)⟩
  rintro (i | x)
  · exact ⟨i, Relation.EqvGen.refl _⟩
  · obtain ⟨p, hp⟩ := hG ((Fintype.equivFin _).symm x)
    refine ⟨p, ?_⟩
    have := tr (rim_conn_of G hp)
    have e : vtx (.inr ((Fintype.equivFin _).symm x)) = .inr x :=
      congrArg Sum.inr ((Fintype.equivFin _).apply_symm_apply x)
    rw [e] at this
    exact this

/-- Every edge of a code joins two vertices reachable in its support. -/
theorem support_reachable_edge {bt ut : ℕ} (g : MixedCode) (hg : g.Valid bt ut) (i : Fin g.edges.length) :
    (GraphComponentCode.support g).Reachable ((g.toMultiGraph hg).src i) ((g.toMultiGraph hg).dst i) := by
  by_cases h : (g.toMultiGraph hg).src i = (g.toMultiGraph hg).dst i
  · rw [h]
  · apply SimpleGraph.Adj.reachable
    refine ⟨fun e => h (Fin.ext e), g.edges.get i, List.get_mem _ _, Or.inl ⟨rfl, rfl⟩⟩

section Rooted

variable {A K C : Type} [CommSemiring A] [Field K] [Fintype C] {d b : ℕ}
variable {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d ≃ C} (pal : Palette A d)
variable (drawLeft : ∀ i : Fin pal.left.length, BinaryDrawing ι M colour (pal.left.get i))
variable (drawRight : ∀ i : Fin pal.right.length, BinaryDrawing ι M colour (pal.right.get i))
variable (tie bt : Fin b)
variable (hconnL : ∀ i, PortConnected (drawLeft i).graph) (hconnR : ∀ i, PortConnected (drawRight i).graph)

include hconnL hconnR in
/-- Every template of the rooted family is connected. -/
theorem rootedFamily_conn : ∀ k, TemplateConn (rootedFamily pal drawLeft drawRight tie bt k).2 := by
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [show rootedFamily pal drawLeft drawRight tie bt (Fin.castAdd _ i) =
        ⟨_, rootedLeftTemplate pal drawLeft tie bt i⟩ from family_left _ _ i]
    exact stemmed_rim_conn _ _ _ _ (hconnL i)
  · rw [show rootedFamily pal drawLeft drawRight tie bt (Fin.natAdd _ j) =
        ⟨_, rootedRightTemplate pal drawRight bt j⟩ from family_right _ _ j]
    exact ofDrawing_rim_conn _ _ _ (hconnR j)

end Rooted

section Generic

variable {b L Rn : ℕ} {arL : Fin L → ℕ} {arR : Fin Rn → ℕ}
variable (TL : (i : Fin L) → DrawnTemplate b (arL i)) (TR : (i : Fin Rn) → DrawnTemplate b (arR i))
variable (code : RawCode) (fits : Fits arL arR code) (tie : ℕ) (htie : tie < b)
variable {tgt : List ℕ → ℕ} (htgt : TargetIn code tgt)

include fits htie htgt in
/-- **The compiled network with the free root tied to a chosen variable of every
part is connected** when every template vertex is connected to a port and
consecutive ports are connected. -/
theorem rootNetworkBy_connected (hfam : ∀ k, TemplateConn (family arL arR TL TR k).2) :
    (GraphComponentCode.support (compile (templates (family arL arR TL TR)) (rootNetworkBy L tie tgt code))).Connected := by
  let T := family arL arR TL TR
  let w := rootNetworkBy L tie tgt code
  have hv : w.Valid (templates T) b 0 := valid1By TL TR code fits htgt tie htie
  let A := attached T w hv
  let vnum := attachedVertexEquiv T w hv
  let S := GraphComponentCode.support (compile (templates T) w)
  let eqv := compileIncidenceEquiv T w hv
  -- edges of the attached graph give reachability
  have edgeReach : ∀ ε, S.Reachable (vnum (A.src ε)) (vnum (A.dst ε)) := by
    intro ε
    have h := support_reachable_edge (compile (templates T) w) (compiled_valid T w hv) (eqv.edge ε)
    rw [eqv.src_eq, eqv.dst_eq] at h
    exact h
  have connReach : ∀ {a c}, Conn A a c → S.Reachable (vnum a) (vnum c) := by
    intro a c h
    induction h with
    | rel x y step =>
      obtain ⟨ε, rfl, rfl⟩ := step
      exact edgeReach ε
    | refl => exact SimpleGraph.Reachable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  -- a gate's template sits inside the attached graph
  have lift : ∀ (g : Fin w.gates.length) {a c}, Conn (T (gateIndex T w hv g)).2.graph a c →
      Conn A (Sum.elim (Sum.inl ∘ printedPorts T w hv g) (fun p => .inr ⟨g, p⟩) a)
        (Sum.elim (Sum.inl ∘ printedPorts T w hv g) (fun p => .inr ⟨g, p⟩) c) := by
    intro g a c h
    exact Conn.map _ (fun e => ⟨.inr ⟨g, e⟩, rfl, rfl⟩) h
  let root : Fin w.base.vertices ⊕ Σ g, Fin (T (gateIndex T w hv g)).2.privateCount :=
    .inl ⟨0, by simp [w, network]⟩
  have pp : ∀ g (i : Fin (arity T w hv g)), (printedPorts T w hv g i).val =
      1 + (slotEdge TL TR 1 (rootEdgesBy tie tgt code) code fits (rootEdgesBy_valid code tie htie htgt) g i).val :=
    fun g i => printedPorts_eq TL TR 1 (rootEdgesBy tie tgt code) code fits (rootEdgesBy_valid code tie htie htgt) g i
  let var : Fin code.edgeCount → Fin w.base.vertices ⊕ Σ g, Fin (T (gateIndex T w hv g)).2.privateCount :=
    fun e => .inl ⟨1 + e.val, by show 1 + e.val < 1 + code.edgeCount; omega⟩
  -- consecutive ports of a row are connected
  have rowStep : ∀ row ∈ code.left ++ code.right, ∀ k (hk : k + 1 < row.ports.length),
      Conn A (var row.ports[k]) (var row.ports[k + 1]) := by
    intro row hrow k hk
    have hl : w.gates.length = code.left.length + code.right.length :=
      gates_length (L := L) 1 (rootEdgesBy tie tgt code) code
    have hl' := gates_length (L := L) 1 (rootEdgesBy tie tgt code) code
    obtain ⟨g, hg⟩ : ∃ g : Fin w.gates.length, gateRow 1 (rootEdgesBy tie tgt code) code g = row := by
      rcases List.mem_append.mp hrow with h | h
      · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h
        exact ⟨⟨r, by omega⟩, gateRow_left 1 (rootEdgesBy tie tgt code) code ⟨r, by omega⟩ hr⟩
      · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h
        refine ⟨⟨code.left.length + r, by omega⟩, ?_⟩
        rw [gateRow_right 1 (rootEdgesBy tie tgt code) code _ (by simp)]
        simp
    have ar := arity_eq TL TR 1 (rootEdgesBy tie tgt code) code fits (rootEdgesBy_valid code tie htie htgt) g
    subst hg
    have hk' : k < arity T w hv g - 1 := by rw [ar]; omega
    have h := lift g ((hfam (gateIndex T w hv g)).2 ⟨k, hk'⟩)
    simp only [Sum.elim_inl, Function.comp_apply] at h
    have e1 : (Sum.inl (printedPorts T w hv g (pathSource ⟨k, hk'⟩)) : Fin w.base.vertices ⊕ _) =
        var (gateRow 1 (rootEdgesBy tie tgt code) code g).ports[k] := by
      apply congrArg Sum.inl; apply Fin.ext; rw [pp]; simp [slotEdge, pathSource]
    have e2 : (Sum.inl (printedPorts T w hv g (pathTarget ⟨k, hk'⟩)) : Fin w.base.vertices ⊕ _) =
        var (gateRow 1 (rootEdgesBy tie tgt code) code g).ports[k + 1] := by
      apply congrArg Sum.inl; apply Fin.ext; rw [pp]; simp [slotEdge, pathTarget]
    rw [e1, e2] at h
    exact h
  -- every variable is connected to the root
  have varConn : ∀ e, Conn A root (var e) := by
    intro e
    obtain ⟨part, hpart, hep⟩ := GraphComponentCode.vertex_mem_part (variableGraph code) e.val e.isLt
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpart
    let h0 : Fin code.edgeCount := ⟨_, target_lt htgt ⟨j, hj⟩⟩
    have tieEdge : Conn A root (var h0) := by
      have := Conn.edge A (.inl ⟨j, by simp [w, network, rootEdgesBy]; exact hj⟩)
      convert this using 1
      · apply congrArg Sum.inl; apply Fin.ext; simp [MixedCode.toMultiGraph, w,
          network, rootEdgesBy]
      · apply congrArg Sum.inl; apply Fin.ext; simp [MixedCode.toMultiGraph, w,
          network, rootEdgesBy, h0]
    have reach := GraphComponentCode.together_reach (variableGraph code)
      ⟨_, hpart, htgt ⟨j, hj⟩, hep⟩
    suffices key : ∀ n, GraphComponentCode.Reach (variableGraph code).edges h0.val n →
        ∀ hn : n < code.edgeCount, Conn A root (var ⟨n, hn⟩) from key e.val reach e.isLt
    intro n reach
    induction reach with
    | refl => intro hn; exact tieEdge
    | tail _ step ih =>
      rename_i u v _
      intro hv'
      obtain ⟨_, ed, hed, hst⟩ := step
      simp only [variableGraph, List.mem_flatMap, List.mem_map] at hed
      obtain ⟨row, hrow, pr, hpr, rfl⟩ := hed
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hpr
      have hk1 : k + 1 < row.ports.length := by simp at hk; omega
      have pr1 : pr.1 = row.ports[k] := by rw [← hkeq]; simp [List.getElem_zip]
      have pr2 : pr.2 = row.ports[k + 1] := by rw [← hkeq]; simp [List.getElem_zip, List.getElem_tail]
      have st := rowStep row hrow k hk1
      rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at h1 h2
        have hu : u < code.edgeCount := by rw [← h1]; exact pr.1.isLt
        have ihu := ih hu
        have e1 : (⟨u, hu⟩ : Fin code.edgeCount) = row.ports[k] := Fin.ext (by show u = _; rw [← h1, pr1])
        have e2 : (⟨v, hv'⟩ : Fin code.edgeCount) = row.ports[k + 1] := Fin.ext (by show v = _; rw [← h2, pr2])
        rw [e1] at ihu
        rw [e2]
        exact ihu.trans' st
      · simp only at h1 h2
        have hu : u < code.edgeCount := by rw [← h2]; exact pr.2.isLt
        have ihu := ih hu
        have e1 : (⟨u, hu⟩ : Fin code.edgeCount) = row.ports[k + 1] := Fin.ext (by show u = _; rw [← h2, pr2])
        have e2 : (⟨v, hv'⟩ : Fin code.edgeCount) = row.ports[k] := Fin.ext (by show v = _; rw [← h1, pr1])
        rw [e1] at ihu
        rw [e2]
        exact ihu.trans' st.symm'
  -- every vertex is connected to the root
  have allConn : ∀ x, Conn A root x := by
    rintro (v | ⟨g, p⟩)
    · by_cases hv0 : v.val = 0
      · have : v = ⟨0, by simp [w, network]⟩ := Fin.ext hv0
        rw [this]; exact Relation.EqvGen.refl _
      · have hvlt : v.val - 1 < code.edgeCount := by have := v.isLt; simp [w, network] at this; omega
        have := varConn ⟨v.val - 1, hvlt⟩
        convert this using 2
        apply Fin.ext; simp; omega
    · obtain ⟨i, hi⟩ := (hfam (gateIndex T w hv g)).1 (.inr p)
      have h := lift g hi
      simp only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply] at h
      have hport : (Sum.inl (printedPorts T w hv g i) : Fin w.base.vertices ⊕ _) =
          var (slotEdge TL TR 1 (rootEdgesBy tie tgt code) code fits (rootEdgesBy_valid code tie htie htgt) g i) := by
        apply congrArg Sum.inl; apply Fin.ext; rw [pp]
      rw [hport] at h
      exact (varConn _).trans' h.symm'
  have : Nonempty (Fin (compile (templates T) w).vertices) := ⟨vnum root⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨x, rfl⟩ := vnum.surjective u
  obtain ⟨y, rfl⟩ := vnum.surjective v
  exact (connReach (allConn x)).symm.trans (connReach (allConn y))

include fits htie in
/-- **The compiled network with the free root is connected** when every
template vertex is connected to a port and consecutive ports are connected. -/
theorem rootNetwork_connected (hfam : ∀ k, TemplateConn (family arL arR TL TR k).2) :
    (GraphComponentCode.support (compile (templates (family arL arR TL TR)) (rootNetwork L tie code))).Connected :=
  rootNetworkBy_connected TL TR code fits tie htie (head_target code) hfam

end Generic

/-- Every port of a stemmed template carries its stem. -/
theorem stemmed_port_edge {b n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E)
    (D : OrderedBoundaryDrawing G) (label : E → Fin b) (stem : Fin b) (p : Fin n) :
    ∃ ε, (DrawnTemplate.stemmed G D label stem).graph.src ε = .inl p ∨
      (DrawnTemplate.stemmed G D label stem).graph.dst ε = .inl p :=
  ⟨Fintype.equivFin _ (.inr p), Or.inl (by
    simp [DrawnTemplate.stemmed, DrawnTemplate.ofDrawing, PlanarHom.MultiGraph.reindex, portStemGraph])⟩

section RootedInstance

variable {A K C : Type} [CommSemiring A] [Field K] [Fintype C] {d b : ℕ}
variable {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d ≃ C} (pal : Palette A d)
variable (drawLeft : ∀ i : Fin pal.left.length, BinaryDrawing ι M colour (pal.left.get i))
variable (drawRight : ∀ i : Fin pal.right.length, BinaryDrawing ι M colour (pal.right.get i))
variable (tie bt : Fin b)

/-- **The rooted compiled graph of a plane code is plane.** -/
theorem rootedGraph_planarValid (code : RawCode) (well : code.WellFormed pal) (plane : code.IsPlane) :
    (rootedGraph pal drawLeft drawRight tie bt code).PlanarValid b 0 := by
  refine rootNetwork_planarValid (rootedLeftTemplate pal drawLeft tie bt) (rootedRightTemplate pal drawRight bt)
    code (fits_of_wellFormed pal code well) well.2.2.1 well.2.2.2 bt.val bt.isLt plane ?_
  intro k hk p
  induction k using Fin.addCases with
  | left i =>
    revert p
    rw [show family (fun i => (pal.left.get i).arity) (fun i => (pal.right.get i).arity)
        (rootedLeftTemplate pal drawLeft tie bt) (rootedRightTemplate pal drawRight bt) (Fin.castAdd _ i) =
      ⟨_, rootedLeftTemplate pal drawLeft tie bt i⟩ from family_left _ _ i]
    exact stemmed_port_edge _ _ _ _
  | right j => simp at hk

variable (hconnL : ∀ i, PortConnected (drawLeft i).graph) (hconnR : ∀ i, PortConnected (drawRight i).graph)

include hconnL hconnR in
/-- **The rooted compiled graph is connected** when every vertex of every
drawing is joined to a port. -/
theorem rootedGraph_connected (code : RawCode) (well : code.WellFormed pal) :
    (GraphComponentCode.support (rootedGraph pal drawLeft drawRight tie bt code)).Connected :=
  rootNetwork_connected (rootedLeftTemplate pal drawLeft tie bt) (rootedRightTemplate pal drawRight bt)
    code (fits_of_wellFormed pal code well) bt.val bt.isLt (rootedFamily_conn pal drawLeft drawRight tie bt hconnL hconnR)

end RootedInstance

end SymPlGH.HolantNetwork
