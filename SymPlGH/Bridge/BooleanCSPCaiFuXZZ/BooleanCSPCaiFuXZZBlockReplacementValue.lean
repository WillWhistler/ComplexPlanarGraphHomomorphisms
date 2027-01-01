module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZEdgeHistogram

/-!
# Vertex-cover value of an edge-block replacement

An edge of a finite host multigraph can be replaced by a finite graph
with two tagged terminals. Each replacement keeps its internal vertices
private. The cover assignments of the resulting graph split into one
host assignment and independent internal assignments for each edge.
This is the graph-side finite-sum identity needed for the XZZ blocks;
it makes no planarity or degree assertion about a replacement block.
-/

@[expose] public section

namespace SymPlGH.Bridge

noncomputable section

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

universe uI uF

variable {W T : Type*} [Fintype W] [Fintype T]
variable (H : MultiGraph W T)
variable (I F : T → Type*) [∀ t, Fintype (I t)]
variable (block : ∀ t, MultiGraph (Bool ⊕ I t) (F t))

/-- Send the two terminals of the block at edge `t` to the endpoints
of `t`; each internal vertex retains its edge occurrence label. -/
def xzzBlockEndpoint (t : T) : Bool ⊕ I t → W ⊕ (Σ t, I t)
  | .inl false => .inl (H.src t)
  | .inl true => .inl (H.dst t)
  | .inr i => .inr ⟨t, i⟩

/-- Literal edge substitution. Host edges disappear and each block
contributes its own edge labels and private internal vertices. -/
def xzzReplaceEdges :
    MultiGraph (W ⊕ (Σ t, I t)) (Σ t, F t) where
  src edge := xzzBlockEndpoint H I edge.1 ((block edge.1).src edge.2)
  dst edge := xzzBlockEndpoint H I edge.1 ((block edge.1).dst edge.2)

/-- The selected vertices cover every edge. -/
def XzzGraphCover {V E : Type*} (G : MultiGraph V E)
    (selected : V → Bool) : Prop :=
  ∀ e : E, selected (G.src e) = true ∨ selected (G.dst e) = true

/-- The colouring of a two-terminal block from its terminal bits and internal colouring. -/
def xzzTwoTerminalColor {A : Type*} (first second : Bool)
    (internal : A → Bool) : Bool ⊕ A → Bool
  | .inl false => first
  | .inl true => second
  | .inr i => internal i

/-- The colouring of the block at `t`. -/
def xzzBlockColor {t : T} (first second : Bool) (internal : I t → Bool) :
    Bool ⊕ I t → Bool :=
  xzzTwoTerminalColor first second internal

omit [Fintype W] [Fintype T] [∀ t, Fintype (I t)] in
/-- The selection at a block vertex is read from the block colouring of the endpoint selections. -/
theorem xzzBlockEndpoint_readout (selected : W ⊕ (Σ t, I t) → Bool)
    (t : T) (vertex : Bool ⊕ I t) :
    selected (xzzBlockEndpoint H I t vertex) =
      xzzBlockColor I (selected (.inl (H.src t)))
        (selected (.inl (H.dst t)))
        (fun i => selected (.inr ⟨t, i⟩)) vertex := by
  cases vertex with
  | inl side => cases side <;> rfl
  | inr i => rfl

/-- The colouring of the block at `t` is a vertex cover. -/
def XzzBlockCover (t : T) (first second : Bool)
    (internal : I t → Bool) : Prop :=
  XzzGraphCover (block t) (xzzBlockColor I first second internal)

/-- The number of internal colourings making the block at `t` a cover with the given terminal bits. -/
def xzzBlockCoverCount (t : T) (first second : Bool) : ℕ :=
  Nat.card {internal : I t → Bool //
    XzzBlockCover I F block t first second internal}

/-- A cover of the substituted graph is exactly a host selection plus
one valid internal selection for every edge occurrence. -/
noncomputable def xzzReplacementCoverEquiv :
    {selected : W ⊕ (Σ t, I t) → Bool //
      XzzGraphCover (xzzReplaceEdges H I F block) selected} ≃
    Σ host : W → Bool,
      ∀ t : T, {internal : I t → Bool //
        XzzBlockCover I F block t (host (H.src t)) (host (H.dst t)) internal} := by
  classical
  refine
    { toFun := fun selected =>
        ⟨(fun w => selected.1 (.inl w)),
          fun t => ⟨(fun i => selected.1 (.inr ⟨t, i⟩)), ?_⟩⟩
      invFun := fun pair =>
        ⟨(fun
          | .inl w => pair.1 w
          | .inr ⟨t, i⟩ => (pair.2 t).1 i), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro e
    simpa only [XzzGraphCover, XzzBlockCover, xzzReplaceEdges,
      xzzBlockEndpoint_readout] using selected.2 ⟨t, e⟩
  · rintro ⟨t, e⟩
    let chosen : W ⊕ (Σ t, I t) → Bool := fun
      | .inl w => pair.1 w
      | .inr ⟨t, i⟩ => (pair.2 t).1 i
    change chosen (xzzBlockEndpoint H I t ((block t).src e)) = true ∨
      chosen (xzzBlockEndpoint H I t ((block t).dst e)) = true
    rw [xzzBlockEndpoint_readout H I chosen t ((block t).src e),
      xzzBlockEndpoint_readout H I chosen t ((block t).dst e)]
    simpa only [XzzGraphCover, XzzBlockCover, chosen] using (pair.2 t).2 e
  · intro selected
    apply Subtype.ext
    funext vertex
    cases vertex with
    | inl w => rfl
    | inr pair => cases pair; rfl
  · rintro ⟨host, internal⟩
    rfl

/-- Exact cover-count factorization under arbitrary finite edge-block
replacement. No block symmetry is assumed. -/
theorem xzzReplacementCoverCount_eq_sum_prod [DecidableEq W] :
    Nat.card {selected : W ⊕ (Σ t, I t) → Bool //
      XzzGraphCover (xzzReplaceEdges H I F block) selected} =
    ∑ host : W → Bool,
      ∏ t : T, xzzBlockCoverCount I F block t
        (host (H.src t)) (host (H.dst t)) := by
  classical
  rw [Nat.card_congr (xzzReplacementCoverEquiv H I F block)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma,
    Fintype.card_pi, xzzBlockCoverCount]

variable {V E : Type} [DecidableEq (Dart E)]
variable {G : MultiGraph V E}

/-- The XZZ construction uses one internal vertex type for cycle-edge
blocks and another for doubled cross-edge blocks. -/
def xzzCycleCrossInternal (cycleInternal crossInternal : Type uI) :
    ((E × Fin 2) ⊕ Dart (E × Fin 2)) → Type uI
  | .inl _ => crossInternal
  | .inr _ => cycleInternal

/-- The edge type of the replacement at an edge: cross-edge blocks on original edges, cycle-edge
    blocks on darts. -/
def xzzCycleCrossBlockEdges (cycleEdges crossEdges : Type uF) :
    ((E × Fin 2) ⊕ Dart (E × Fin 2)) → Type uF
  | .inl _ => crossEdges
  | .inr _ => cycleEdges

/-- Every replacement block has finitely many internal vertices. -/
instance xzzCycleCrossInternal.fintype
    {cycleInternal crossInternal : Type uI}
    [Fintype cycleInternal] [Fintype crossInternal] :
    ∀ edge : (E × Fin 2) ⊕ Dart (E × Fin 2),
      Fintype (xzzCycleCrossInternal cycleInternal crossInternal edge)
  | .inl _ => inferInstanceAs (Fintype crossInternal)
  | .inr _ => inferInstanceAs (Fintype cycleInternal)

/-- The replacement block at an edge: the cross block on original edges and the cycle block on
    darts. -/
def xzzCycleCrossBlock {cycleInternal crossInternal : Type uI}
    {cycleEdges crossEdges : Type uF}
    (cycleBlock : MultiGraph (Bool ⊕ cycleInternal) cycleEdges)
    (crossBlock : MultiGraph (Bool ⊕ crossInternal) crossEdges) :
    ∀ edge : (E × Fin 2) ⊕ Dart (E × Fin 2),
      MultiGraph
        (Bool ⊕ xzzCycleCrossInternal (E := E) cycleInternal crossInternal edge)
        (xzzCycleCrossBlockEdges (E := E) cycleEdges crossEdges edge)
  | .inl _ => crossBlock
  | .inr _ => cycleBlock

/-- Literal doubled-polygon edge substitution by one cycle block and
one cross block species. Internal vertices remain private to each
physical edge occurrence. -/
def xzzCycleCrossReplacedGraph {cycleInternal crossInternal : Type uI}
    {cycleEdges crossEdges : Type uF}
    (R : RotationRows G)
    (cycleBlock : MultiGraph (Bool ⊕ cycleInternal) cycleEdges)
    (crossBlock : MultiGraph (Bool ⊕ crossInternal) crossEdges) :
    MultiGraph
      (Dart (E × Fin 2) ⊕
        (Σ edge, xzzCycleCrossInternal (E := E) cycleInternal crossInternal edge))
      (Σ edge, xzzCycleCrossBlockEdges (E := E) cycleEdges crossEdges edge) := by
  exact @xzzReplaceEdges
    (Dart (E × Fin 2)) ((E × Fin 2) ⊕ Dart (E × Fin 2))
    (caiFuXZZDoublePolygon (G := G) R)
    (xzzCycleCrossInternal (E := E) cycleInternal crossInternal)
    (xzzCycleCrossBlockEdges (E := E) cycleEdges crossEdges)
    (xzzCycleCrossBlock (E := E) cycleBlock crossBlock)

/-- The number of internal colourings making a two-terminal block a cover with the given terminal
    bits. -/
def xzzTwoTerminalCoverCount {I F : Type*}
    (block : MultiGraph (Bool ⊕ I) F) (first second : Bool) : ℕ :=
  Nat.card {internal : I → Bool //
    XzzGraphCover block (xzzTwoTerminalColor first second internal)}

/-- Replacing the actual doubled-polygon edges by two block species
gives the independent local-cover product at each host assignment. -/
theorem xzzCycleCrossReplacedGraph_coverCount_eq_sum
    [Fintype E] [DecidableEq E]
    {cycleInternal crossInternal : Type uI}
    [Fintype cycleInternal] [Fintype crossInternal]
    {cycleEdges crossEdges : Type uF}
    (R : RotationRows G)
    (cycleBlock : MultiGraph (Bool ⊕ cycleInternal) cycleEdges)
    (crossBlock : MultiGraph (Bool ⊕ crossInternal) crossEdges) :
    Nat.card {selected // XzzGraphCover
      (xzzCycleCrossReplacedGraph R cycleBlock crossBlock) selected} =
    ∑ τ : Dart (E × Fin 2) → Bool,
      (∏ a : Dart (E × Fin 2),
        xzzTwoTerminalCoverCount cycleBlock
          (τ ((caiFuXZZDoublePolygon R).src (.inr a)))
          (τ ((caiFuXZZDoublePolygon R).dst (.inr a)))) *
      ∏ e : E × Fin 2,
        xzzTwoTerminalCoverCount crossBlock
          (τ ((caiFuXZZDoublePolygon R).src (.inl e)))
          (τ ((caiFuXZZDoublePolygon R).dst (.inl e))) := by
  classical
  have hcross (e : E × Fin 2) (first second : Bool) :
      xzzBlockCoverCount
        (xzzCycleCrossInternal cycleInternal crossInternal)
        (xzzCycleCrossBlockEdges cycleEdges crossEdges)
        (xzzCycleCrossBlock cycleBlock crossBlock)
        (.inl e) first second =
      xzzTwoTerminalCoverCount crossBlock first second := by
        unfold xzzBlockCoverCount xzzTwoTerminalCoverCount XzzBlockCover
        dsimp only [xzzCycleCrossInternal, xzzCycleCrossBlock]
        apply Nat.card_congr
        apply Equiv.subtypeEquivRight
        intro internal
        simp only [xzzBlockColor, xzzCycleCrossBlockEdges]
        exact Iff.rfl
  have hcycle (a : Dart (E × Fin 2)) (first second : Bool) :
      xzzBlockCoverCount
        (xzzCycleCrossInternal cycleInternal crossInternal)
        (xzzCycleCrossBlockEdges cycleEdges crossEdges)
        (xzzCycleCrossBlock cycleBlock crossBlock)
        (.inr a) first second =
      xzzTwoTerminalCoverCount cycleBlock first second := by
        unfold xzzBlockCoverCount xzzTwoTerminalCoverCount XzzBlockCover
        dsimp only [xzzCycleCrossInternal, xzzCycleCrossBlock]
        apply Nat.card_congr
        apply Equiv.subtypeEquivRight
        intro internal
        simp only [xzzBlockColor, xzzCycleCrossBlockEdges]
        exact Iff.rfl
  rw [xzzCycleCrossReplacedGraph]
  rw [xzzReplacementCoverCount_eq_sum_prod]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [Fintype.prod_sum_type]
  simp only [hcross, hcycle]
  ac_rfl

/-- The three entries of a symmetric two-terminal block: neither,
exactly one, or both terminals selected. -/
def xzzTwoTerminalStateWeight {I F : Type*}
    (block : MultiGraph (Bool ⊕ I) F) : Fin 3 → ℕ :=
  ![xzzTwoTerminalCoverCount block false false,
    xzzTwoTerminalCoverCount block true false,
    xzzTwoTerminalCoverCount block true true]

/-- The two-terminal cover count of a block is the state weight of the terminal states. -/
theorem xzzTwoTerminalCoverCount_eq_stateWeight {I F : Type*}
    (block : MultiGraph (Bool ⊕ I) F)
    (hsymmetric : xzzTwoTerminalCoverCount block false true =
      xzzTwoTerminalCoverCount block true false)
    (first second : Bool) :
    xzzTwoTerminalCoverCount block first second =
      xzzTwoTerminalStateWeight block (caiFuXZZEdgeState first second) := by
  cases first <;> cases second <;>
    simp [xzzTwoTerminalStateWeight, caiFuXZZEdgeState, hsymmetric]

/-- The literal cover count after block substitution equals the
doubled-polygon host sum of two-terminal block weights. -/
theorem xzzCycleCrossReplacedGraph_coverCount_eq_BlockPartition
    [Fintype E] [DecidableEq E]
    {cycleInternal crossInternal : Type uI}
    [Fintype cycleInternal] [Fintype crossInternal]
    {cycleEdges crossEdges : Type uF}
    (R : RotationRows G)
    (cycleBlock : MultiGraph (Bool ⊕ cycleInternal) cycleEdges)
    (crossBlock : MultiGraph (Bool ⊕ crossInternal) crossEdges)
    (hcycle : xzzTwoTerminalCoverCount cycleBlock false true =
      xzzTwoTerminalCoverCount cycleBlock true false)
    (hcross : xzzTwoTerminalCoverCount crossBlock false true =
      xzzTwoTerminalCoverCount crossBlock true false) :
    Nat.card {selected // XzzGraphCover
      (xzzCycleCrossReplacedGraph R cycleBlock crossBlock) selected} =
    ∑ τ : Dart (E × Fin 2) → Bool,
      caiFuXZZBlockWeight R τ
        (xzzTwoTerminalStateWeight cycleBlock)
        (xzzTwoTerminalStateWeight crossBlock) := by
  rw [xzzCycleCrossReplacedGraph_coverCount_eq_sum R cycleBlock crossBlock]
  apply Finset.sum_congr rfl
  intro τ hτ
  unfold caiFuXZZBlockWeight
  congr 1
  · apply Finset.prod_congr rfl
    intro a ha
    exact xzzTwoTerminalCoverCount_eq_stateWeight cycleBlock hcycle _ _
  · apply Finset.prod_congr rfl
    intro e he
    exact xzzTwoTerminalCoverCount_eq_stateWeight crossBlock hcross _ _

/-- The actual graph made from symmetric cycle and cross-edge blocks
has exactly the six-count partition value. This is the graph-side
semantic equation used before XZZ's interpolation. -/
theorem xzzCycleCrossReplacedGraph_coverCount_eq_histogramSum
    [Fintype E] [DecidableEq E]
    {cycleInternal crossInternal : Type uI}
    [Fintype cycleInternal] [Fintype crossInternal]
    {cycleEdges crossEdges : Type uF}
    (R : RotationRows G)
    (cycleBlock : MultiGraph (Bool ⊕ cycleInternal) cycleEdges)
    (crossBlock : MultiGraph (Bool ⊕ crossInternal) crossEdges)
    (hcycle : xzzTwoTerminalCoverCount cycleBlock false true =
      xzzTwoTerminalCoverCount cycleBlock true false)
    (hcross : xzzTwoTerminalCoverCount crossBlock false true =
      xzzTwoTerminalCoverCount crossBlock true false) :
    Nat.card {selected // XzzGraphCover
      (xzzCycleCrossReplacedGraph R cycleBlock crossBlock) selected} =
    ∑ key ∈ Finset.univ.image (caiFuXZZHistogramKey R),
      (Finset.univ.filter
        (fun τ : Dart (E × Fin 2) → Bool =>
          caiFuXZZHistogramKey R τ = key)).card •
        caiFuXZZHistogramMonomial key
          (xzzTwoTerminalStateWeight cycleBlock)
          (xzzTwoTerminalStateWeight crossBlock) := by
  rw [xzzCycleCrossReplacedGraph_coverCount_eq_BlockPartition R
    cycleBlock crossBlock hcycle hcross]
  exact caiFuXZZBlockPartition_eq_histogramSum R
    (xzzTwoTerminalStateWeight cycleBlock)
    (xzzTwoTerminalStateWeight crossBlock)


end

end SymPlGH.Bridge
