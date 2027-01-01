module

public import SymPlGH.Paper.Section14RecordMoveWLPRunInvTrees
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvShape
public import SymPlGH.Paper.Section14RecordKitFormOpsInst
public import SymPlGH.Paper.Section14RecordKitFormOpsHold

/-!
# The emitted vector of the unshaded doubled leaf (Lemma 14.11, (B2), (B5))

At an unshaded doubled leaf at `d` the content of the bigon has a stored base-vector form `J(β_{N'} ⊗ β_N)`
(Lemma 14.20(a)). The move writes the emitted vector of the term (B5) with the readout of (B2):

* the stored form is first rotated, by the items of the reading of the bigon before the near side of the string `U`
  of the hub (before the first hanging end of the stretch when there is no `U`), so that its string is `U Y`
  (`Record.leafAligned`);
* the displacement wire `M` of the side of the hub is taken out of the aligned form and its leg is bent, with the
  constant `c_M` of (B2) on the map (`emitStep`): on the left side the map
  `c_M (J ⊗ 1_{M^∨})(1_{N'} ⊗ cup of M)` from `N'` to `U Y M^∨`, on the right side the map
  `c_M (1_{M^∨} ⊗ J)(cup of M^∨ ⊗ 1_N)` from `N` to `M^∨ U Y`, applied to the base vector of the other side (the box
  `1` when it is absent); the program gets the letter of `M`, its dual (the string of the readout of (B2)) and the
  letter of the other wire;
* the vector is rotated so that its string is `Y M^∨ U` (`Record.leafRun`).

Without a wire `M` the aligned form is rotated so that its string is `Y U`, and there is no readout. The listed
readout of (B2) is the decoder of the bank of `M` on the node of `M^∨` (`leafEmission`). At the matrix of the datum
the constant is the fixed scalar `vacScalar` and the decoder of the bank wire type `b` is `2 ⌊b/8⌋ + 1`
(`routeLeafEmission`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The bigon -/

namespace Record

variable (r : Record) (d : ℕ)

/-- The shore of the hub. -/
def hubSide : Bool := r.graph.shore.getD (r.graph.leafR₂ d) false

/-- **The stored form of the content of the bigon.** -/
def bigonForm : BVForm :=
  (r.forms.find? fun h => decide (h.node = (r.faceWith d).2.2)).getD ⟨(r.faceWith d).2.2, none, none, 0⟩

/-- Two items are the same. -/
def sameItem (x y : RItem) : Bool := decide (x.key = y.key) && decide (x.side = y.side) && decide (x.node = y.node)

/-- **The items of the reading of the bigon before the string `U`**: before the near side of `U`, or, without `U`,
before the first hanging end of the stretch. -/
def bigonPre : List RItem :=
  match (leafNear (r.leafU d) ++ (r.leafInterval d).flatMap (fun t => t.2.ritems)).head? with
  | none => []
  | some it => (Record.faceReading (r.faceWith d)).take ((Record.faceReading (r.faceWith d)).findIdx (sameItem it))

end Record

section Emission

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The aligned form of the bigon**: the stored form rotated by the letters of the items before `U`. -/
def Record.leafAligned (ops : KitFormOps K Kt letters bank Gen) (r : Record) (d : ℕ) : Record × BVForm :=
  wlpRotStep ops r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair)

/-- The wire of a form on the side `side` (the right side for `true`). -/
def BVForm.sideWire (f : BVForm) (side : Bool) : Option ℕ := if side then f.right else f.left

/-- **The program nodes of the emission**, written after `b` nodes: the letter of the exposed wire `m` (at `b`), its
dual (at `b + 1`) and the letter of the other wire (at `b + 2`). -/
def emitWords (K : RecordKit) (b m : ℕ) (o : Option ℕ) : List (WordNode ℕ ℕ) :=
  [.letter (K.wire m).1 (K.wire m).2, .dual b] ++ o.toList.map fun a => .letter (K.wire a).1 (K.wire a).2

/-- **The expression nodes of the emission**, written after `n` nodes, for the map `j` of the aligned form, the
fixed scalar `ci`, the nodes `pM`, `pD`, `pA` of the program and the other wire: the gathering map of the other wire
alone (a fixed map of the kit from its base vector to itself), the cup, the two side by side, the bent map, its scalar
multiple, the base vector of the other wire (the box `1` without it) and the map applied to it. -/
def emitNodes (ops : KitFormOps K Kt letters bank Gen) (side : Bool) (ci n j pM pD pA : ℕ) : Option ℕ → List ENode
  | some a => [.fixedMap (ops.holdTag (!side) a) [pA] [pA], if side then .cup pD else .cup pM,
      if side then .mtensor (n + 1) n else .mtensor n (n + 1), .ident pD,
      if side then .mtensor (n + 3) j else .mtensor j (n + 3), .mcomp (n + 2) (n + 4), .scalar ci (n + 5),
      .fixed (ops.baseTag a) [] [pA], .apply (n + 6) (n + 7)]
  | none => [if side then .cup pD else .cup pM, .ident pD,
      if side then .mtensor (n + 1) j else .mtensor j (n + 1), .mcomp n (n + 2), .scalar ci (n + 3),
      .fixed ops.unitTag [] [], .apply (n + 4) (n + 5)]

/-- The form of the emitted vector, written after `n` nodes: the other wire stays on its side. -/
def emitForm (side : Bool) (n : ℕ) : Option ℕ → BVForm
  | some a => if side then ⟨n + 8, none, some a, n + 6⟩ else ⟨n + 8, some a, none, n + 6⟩
  | none => ⟨n + 6, none, none, n + 4⟩

/-- **The emission on the aligned form** `f` at a hub of the shore `side`, with the fixed scalar `cT m` of the exposed
wire `m`; nothing without an exposed wire. -/
def emitStep (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) :
    Record × BVForm :=
  match f.sideWire side with
  | none => (s, f)
  | some m =>
    ((({ s with program := s.program ++ emitWords K s.program.length m (f.sideWire !side) } : Record)).pushExprs
        (emitNodes ops side (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
          (s.program.length + 2) (f.sideWire !side)),
      emitForm side s.exprs.length (f.sideWire !side))

/-- **The items moved to the end by the last rotation**: the dual of the exposed wire (at `pD`) on the right side,
then the near side of `U`. -/
def Record.emitMoved (r : Record) (d : ℕ) (side : Bool) (M : Option ℕ) (pD : ℕ) : List (ℕ × Bool) :=
  (if side && M.isSome then [(pD, false)] else []) ++ (leafNear (r.leafU d)).map r.wlpItemPair

/-- **The run of the emission**: alignment, emission, and the last rotation. -/
def Record.leafRun (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (r : Record) (d : ℕ) : Record × BVForm :=
  wlpRotStep ops (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1
    (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).2
    (r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
      ((r.leafAligned ops d).1.program.length + 1))

/-- **The emission of the kit** (B5) with the readout of (B2): the fixed scalar `cT m` of the constant of (B2) and the
listed decoder `dT s m` of the bank wire `m` of the side `s`. -/
def leafEmission (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) : LeafEmission where
  prog r d := (r.leafRun ops cT d).1.program.drop r.program.length
  exprs r d := (r.leafRun ops cT d).1.exprs.drop r.exprs.length
  forms r d := [(r.leafRun ops cT d).2]
  readout r d := ((r.leafAligned ops d).2.sideWire (r.hubSide d)).map fun m =>
    (dT (r.hubSide d) m, (r.leafAligned ops d).1.program.length + 1)

end Emission

/-! ## At the matrix of the datum -/

section Route

open SymPlGH.TwoSorted SymPlGH.CopyPartition FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (r : ℕ)

/-- The listed decoder of the bank wire type `b` (Lemma 14.13, (B2)). -/
def routeDecoder (_s : Bool) (b : ℕ) : ℕ := 2 * (b / 4 / 2) + 1

/-- **The emission of the kit at the matrix of the datum.** -/
def routeLeafEmission : LeafEmission := leafEmission (routeFormOps X r) vacScalar routeDecoder

end Route

end SymPlGH.Paper.Section14Record
