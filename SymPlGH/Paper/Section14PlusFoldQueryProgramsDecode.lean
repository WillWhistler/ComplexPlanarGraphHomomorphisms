module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsKeys

/-!
# The diagram of Lemma 14.47 read back from its code (proof of Lemma 14.36)

The code of the data of Lemma 14.47 (`RibbonDiagram.code`) is read back by `decodeDiagram`, and the diagram of the
code of a diagram is the diagram (`decodeDiagram_code`). The codes of the nodes printed from any context of the
chains are codes of nodes (`ribbonCodeP_nodes_valid`), so the diagram of the printed code has the printed codes of the
nodes at every input (`plusDiagram_nodes`), and it is the diagram of `D⁺` at the outcome of the run
(`plusDiagram_outcome`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
  SymPlGH.Paper.Section14Record

/-- The node of a code. -/
def PNode.decode (c : NodeC) : PNode :=
  if c.1 = 1 then .leaf else if c.1 = 2 then .cat c.2.1 c.2.2 else if c.1 = 3 then .dual c.2.1 else .empty

theorem PNode.decode_code (p : PNode) : PNode.decode p.code = p := by
  cases p <;> simp [PNode.decode, PNode.code]

/-- A code of a node: the empty string, a leaf, a concatenation or a dual. -/
def NodeValid (c : NodeC) : Prop :=
  c = (0, 0, 0) ∨ c = (1, 0, 0) ∨ c.1 = 2 ∨ (c.1 = 3 ∧ c.2.2 = 0)

theorem PNode.code_decode {c : NodeC} (h : NodeValid c) : (PNode.decode c).code = c := by
  obtain ⟨t, a, b⟩ := c
  rcases h with h | h | h | ⟨h, hb⟩
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · simp only at h; subst h; rfl
  · simp only at h hb; subst h; subst hb; rfl

/-- The piece of a code. -/
def PathSeg.decode (c : SegC) : PathSeg := if c.1 = 1 then .portion c.2.1 c.2.2.1 c.2.2.2 else .own c.2.1

theorem PathSeg.decode_code (p : PathSeg) : PathSeg.decode p.code = p := by
  cases p <;> simp [PathSeg.decode, PathSeg.code]

/-- The factor of a code. -/
def atomDecode (c : AtomC) : Atom × Bool := (if c.1 = 1 then .disc c.2.1 else .leaf c.2.1, c.2.2)

theorem atomDecode_code (a : Atom × Bool) : atomDecode (atomCode a) = a := by
  obtain ⟨a, i⟩ := a
  cases a <;> simp [atomDecode, atomCode]

/-- **The diagram of a code.** -/
def decodeDiagram (c : DCode) : RibbonDiagram where
  nodes := c.1.map PNode.decode
  desc := c.2.1.map (·.map PathSeg.decode)
  trans := c.2.2.1.map (·.map (·.map atomDecode))
  discs := c.2.2.2.1.map (·.map atomDecode)
  startEnd := c.2.2.2.2.1
  startTr := c.2.2.2.2.2.map (·.map atomDecode)

/-- **The diagram of the code of a diagram is the diagram.** -/
theorem decodeDiagram_code (D : RibbonDiagram) : decodeDiagram D.code = D := by
  obtain ⟨nodes, desc, trans, discs, startEnd, startTr⟩ := D
  simp [decodeDiagram, RibbonDiagram.code, List.map_map, Function.comp_def, PNode.decode_code,
    PathSeg.decode_code, atomDecode_code]

/-- **The codes of the nodes of the decoded diagram** are the codes of the code, when these are codes of nodes. -/
theorem decodeDiagram_nodes (c : DCode) (h : ∀ n ∈ c.1, NodeValid n) :
    (decodeDiagram c).nodes.map PNode.code = c.1 := by
  simp only [decodeDiagram, List.map_map]
  conv_rhs => rw [← List.map_id c.1]
  exact List.map_congr_left fun n hn => PNode.code_decode (h n hn)

theorem nodeOfW_valid (w : ℕ × ℕ × ℕ) : NodeValid (nodeOfW w) := by
  unfold nodeOfW NodeValid
  split_ifs <;> simp

/-- **The codes of the nodes printed from any context of the chains are codes of nodes.** -/
theorem ribbonCodeP_nodes_valid {n : ℕ} (S : CouponSignature n) (cc : CCtx) :
    ∀ c ∈ ((ribbonCodeP S).run cc).1, NodeValid c := by
  intro c hc
  simp only [ribbonCodeP, Program.fanout_run, rcNodes, SymPlGH.Record.Direct.CoreProg.mapWithProgram_run, List.mem_map] at hc
  obtain ⟨i, -, rfl⟩ := hc
  rw [nodeOfWP_run]
  exact nodeOfW_valid _

end SymPlGH.Paper.Decorations

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

/-- **The diagram of Lemma 14.47 at an input**: the diagram of the printed code. -/
def plusDiagram (x : Input D) : RibbonDiagram := decodeDiagram ((plusRibbonCodeP X S).run x)

/-- **At every input the printed codes of the nodes are those of the diagram.** -/
theorem plusDiagram_nodes (x : Input D) : (plusNodesP X S).run x = (plusDiagram X S x).nodes.map PNode.code := by
  rw [plusNodesP, nodesLP_run, plusDiagram, plusRibbonCodeP, Program.comp_run,
    decodeDiagram_nodes _ (ribbonCodeP_nodes_valid _ _)]
  rfl

/-- **At the outcome the diagram is the diagram of `D⁺`.** -/
theorem plusDiagram_outcome {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) :
    plusDiagram X S x = Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r := by
  rw [plusDiagram, plusRibbonCodeP_run X S h, decodeDiagram_code]

end SymPlGH.Paper.Section14Record
