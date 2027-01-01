module

public import SymPlGH.Paper.Section14DecorationsParts
public import SymPlGH.Paper.Section14DecorationsRecordComputed
public import SymPlGH.Paper.Section14RecordAssemblyPartsEvery
public import SymPlGH.Paper.WireSystemRouteReplica
public import SymPlGH.Paper.Section14DecorationsOccProgram

/-!
# Lemma 14.47 as printed

Lemma 14.47 (decorations) at the closed diagram of every instance. The datum is read at its replica of order one at
roots (`replicaAtRoots`), with the same matrix; there the construction of Lemma 14.23 (`Section14ConcreteParts.concrete`,
at an entrance of the route and a wire system) runs to a closed record `r`, and the lemma holds for its expansion `D⁺`
with the data `Record.ribbonDiagram` and, for every tuple `y` of labels, the lists of the leaves `Record.leafVals y` and
the names compared along the chains of letters of `D⁺` (`Record.namesJ y`, `Record.namesSt y`):

* `ν_Y` is the names at the reference occurrence `x₀` of `Y`, and the names at every occurrence `x` are their images
  under the bijection `aOcc x`;
* at a leaf of the program the label at the start of its run is moved by the bijection `wLeaf`;
* at a slot of a concatenation or a dual, with child `Y_i`, `ν_Y = b ∘ ν_{Y_i}` with the bijection `bSlot`;
* `aOcc`, `bSlot`, `wLeaf` are products of the lists of the leaves and their inverses in an order fixed by `D⁺`
  (the evaluation of a word of the free group that does not depend on `y`);
* they are obtained by the multiplications of the sequence `slp`, of length at most six times the size of the diagram,
  which does not depend on `y` and is computed from `D⁺` in polynomial time (`slpRecordP`); for `aOcc` at an
  occurrence the sequence is `slp` followed by the multiplications of the occurrence (`occCode`), also computed from
  `D⁺` and the address of the occurrence in polynomial time (`occRecordP`).

* `lemma_14_47_full_at`: at a route entrance and a route wire system.
* `lemma_14_47_full`: at every even datum of finite raw type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Complexity SymPlGH.Complexity.Structured RibbonDiagram

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **Lemma 14.47 at the closed records of the construction of Lemma 14.23**, at a route entrance and a route wire
system: at every closed record of the run, the sequence of the multiplications is computed in polynomial time from
`D⁺` (for the bijection of an occurrence, from `D⁺` and the address of the occurrence), has length at most six
times the size of the diagram, and for every tuple `y` of labels the decorations of the printed statement hold. -/
theorem lemma_14_47_full_at {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) :
    PolytimeComputable CCtxB (listBitEncoding InstrB)
      (slpRecordP (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature).run ∧
    PolytimeComputable (prodBitEncoding CCtxB OccB) (listBitEncoding InstrB)
      (occRecordP (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature).run ∧
    ∀ (x : Input D) (r : Record) (root : ℕ), (H.concrete.pieces.run x).outcome = some (r, root) →
      (slpRecordP (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature).run
          (Record.cctx (concreteCat X) (recordKit X Cp.tagPeriod) r) =
        (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).slp.map Instr.code ∧
      (∀ (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ),
        (occRecordP (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature).run
            (Record.cctx (concreteCat X) (recordKit X Cp.tagPeriod) r, Y, s, o) =
          ((Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).slp ++
            (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).occCode Y s o).map Instr.code) ∧
      (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).slp.length ≤
        6 * (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).diagSize ∧
      ∀ y : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
        let Dg := Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r
        let lst := Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
          (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) y
        let J := Record.namesJ (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
          (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) y
        let St := Record.namesSt (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
          (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) y
        -- the ribbons are paths, and the names satisfy the facts of Lemma 14.45 used by the proof
        Dg.PathsWF ∧ Dg.Names lst J St ∧
        -- the names at every occurrence, from the names `ν_Y` at the reference occurrence
        (∀ Y x0, (Dg.path Y).head? = some x0 → ∀ x ∈ Dg.path Y, J Y x0 x (Dg.aOcc lst Y x.1 x.2)) ∧
        -- a leaf of the program: the label at the start of its run, moved by a bijection
        (∀ Y, Dg.progNode Y = .leaf → ∀ x0, (Dg.path Y).head? = some x0 → St Y x0 (Dg.wLeaf lst Y)) ∧
        -- a slot of a concatenation or of a dual: `ν_Y = b ∘ ν_{Y_i}` on the letters of `Y_i`
        (∀ Y c ch, Y < Dg.nNodes → Dg.slotChild Y c = some ch → 0 < Dg.len ch → ∀ x0 xc,
          (Dg.path Y).head? = some x0 → (Dg.path ch).head? = some xc →
          J ch xc (partOcc Y c x0) (Dg.bSlot lst Y c ch)) ∧
        -- products of the lists of the leaves, in an order fixed by the diagram
        (∀ Y s o, Dg.aOcc lst Y s o = FreeGroup.lift lst (Dg.aOcc FreeGroup.of Y s o)) ∧
        (∀ Y c ch, Dg.bSlot lst Y c ch = FreeGroup.lift lst (Dg.bSlot FreeGroup.of Y c ch)) ∧
        (∀ Y, Dg.wLeaf lst Y = FreeGroup.lift lst (Dg.wLeaf FreeGroup.of Y)) ∧
        -- obtained by the multiplications of the sequence, which the diagram fixes
        (∀ Y c ch, Y < Dg.nNodes → Dg.slotChild Y c = some ch →
          runInstrs Dg.slp (env0 lst) (8, Y, c, 0) = Dg.bSlot lst Y c ch) ∧
        (∀ Y, Y < Dg.nNodes → Dg.progNode Y = .leaf → runInstrs Dg.slp (env0 lst) (9, Y, 0, 0) = Dg.wLeaf lst Y) ∧
        (∀ Y, Y < Dg.nNodes → ∀ x ∈ Dg.path Y,
          runInstrs (Dg.slp ++ Dg.occCode Y x.1 x.2) (env0 lst) (10, 0, 0, x.1.length) = Dg.aOcc lst Y x.1 x.2 ∧
            (Dg.occCode Y x.1 x.2).length ≤ Dg.nNodes) := by
  refine ⟨slpRecord_polytime, occRecord_polytime _, fun x r root h =>
    ⟨slpRecordP_run _ _ r, fun Y s o => occRecordP_run _ _ r Y s o, length_slp, fun y => ?_⟩⟩
  obtain ⟨hD, hN, -⟩ := lemma_14_47_of_parts H h y
  obtain ⟨-, h47⟩ := lemma_14_47_core _ hD
  exact ⟨hD, hN, h47 _ _ _ hN⟩

end Route

/-- **Lemma 14.47 (decorations)**, at every even datum of finite raw type, read at its replica of order one at roots:
there is an entrance of the route with a route wire system, and at every route wire system the construction of
Lemma 14.23 runs; at every closed record `r` of its run the sequence of the multiplications of the expansion `D⁺` is
computed in polynomial time from `D⁺` (for the bijection of an occurrence, from `D⁺` and its address), has length
at most six times the size of the diagram, does not depend on the labels, and for every tuple `y` of labels gives the decorations: the names `ν_Y` at the reference occurrences, the
bijections `a_o` of the occurrences, `wLeaf` of the leaves of the program and `b` of the slots of concatenations and
duals, products of the lists of the leaves in an order fixed by `D⁺`. -/
theorem lemma_14_47_full {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (Cy : FramedCyclicPresentation D period) (even : FramedCyclicPresentation.IsEvenDatum D period)
    (raw : Cy.HasFiniteRawType) :
    ∃ E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1), letI := E.nonempty;
      Nonempty (RouteWireSystem E.X) ∧ ∀ W : RouteWireSystem E.X,
      ∃ H : Section14ConcreteParts E.X (Cy.replicaAtRoots 1) W,
      PolytimeComputable CCtxB (listBitEncoding InstrB)
        (slpRecordP (plusDataKit E.X (routeBlocks E.X) (routeBanks E.X)).R.signature).run ∧
      PolytimeComputable (prodBitEncoding CCtxB OccB) (listBitEncoding InstrB)
        (occRecordP (plusDataKit E.X (routeBlocks E.X) (routeBanks E.X)).R.signature).run ∧
      ∀ (x : Input (D.replica 1 (Cy.rootCoefficients 1))) (r : Record) (root : ℕ),
        (H.concrete.pieces.run x).outcome = some (r, root) →
        (slpRecordP (plusDataKit E.X (routeBlocks E.X) (routeBanks E.X)).R.signature).run
            (Record.cctx (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r) =
          (Record.ribbonDiagram (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r).slp.map
            Instr.code ∧
        (∀ (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ),
          (occRecordP (plusDataKit E.X (routeBlocks E.X) (routeBanks E.X)).R.signature).run
              (Record.cctx (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r, Y, s, o) =
            ((Record.ribbonDiagram (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r).slp ++
              (Record.ribbonDiagram (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r).occCode
                Y s o).map Instr.code) ∧
        (Record.ribbonDiagram (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r).slp.length ≤
          6 * (Record.ribbonDiagram (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r).diagSize ∧
        ∀ y : List (Fin (textLabelCount (plusTDatum E.X (routeTyping E.X) (concExtra E.X)))),
          let Dg := Record.ribbonDiagram (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r
          let lst := Record.leafVals (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r
            (concTL E.X) (concHτ E.X) (textLabelCode (plusTDatum E.X (routeTyping E.X) (concExtra E.X))) y
          let J := Record.namesJ (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r
            (concTL E.X) (concHτ E.X) (textLabelCode (plusTDatum E.X (routeTyping E.X) (concExtra E.X))) y
          let St := Record.namesSt (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r
            (concTL E.X) (concHτ E.X) (textLabelCode (plusTDatum E.X (routeTyping E.X) (concExtra E.X))) y
          Dg.PathsWF ∧ Dg.Names lst J St ∧
          (∀ Y x0, (Dg.path Y).head? = some x0 → ∀ x ∈ Dg.path Y, J Y x0 x (Dg.aOcc lst Y x.1 x.2)) ∧
          (∀ Y, Dg.progNode Y = .leaf → ∀ x0, (Dg.path Y).head? = some x0 → St Y x0 (Dg.wLeaf lst Y)) ∧
          (∀ Y c ch, Y < Dg.nNodes → Dg.slotChild Y c = some ch → 0 < Dg.len ch → ∀ x0 xc,
            (Dg.path Y).head? = some x0 → (Dg.path ch).head? = some xc →
            J ch xc (partOcc Y c x0) (Dg.bSlot lst Y c ch)) ∧
          (∀ Y s o, Dg.aOcc lst Y s o = FreeGroup.lift lst (Dg.aOcc FreeGroup.of Y s o)) ∧
          (∀ Y c ch, Dg.bSlot lst Y c ch = FreeGroup.lift lst (Dg.bSlot FreeGroup.of Y c ch)) ∧
          (∀ Y, Dg.wLeaf lst Y = FreeGroup.lift lst (Dg.wLeaf FreeGroup.of Y)) ∧
          (∀ Y c ch, Y < Dg.nNodes → Dg.slotChild Y c = some ch →
            runInstrs Dg.slp (env0 lst) (8, Y, c, 0) = Dg.bSlot lst Y c ch) ∧
          (∀ Y, Y < Dg.nNodes → Dg.progNode Y = .leaf →
            runInstrs Dg.slp (env0 lst) (9, Y, 0, 0) = Dg.wLeaf lst Y) ∧
          (∀ Y, Y < Dg.nNodes → ∀ x ∈ Dg.path Y,
            runInstrs (Dg.slp ++ Dg.occCode Y x.1 x.2) (env0 lst) (10, 0, 0, x.1.length) = Dg.aOcc lst Y x.1 x.2 ∧
              (Dg.occCode Y x.1 x.2).length ≤ Dg.nNodes) := by
  have hev' : FramedCyclicPresentation.IsEvenDatum (D.replica 1 (Cy.rootCoefficients 1)) period :=
    FramedCyclicPresentation.isEvenDatum_replica one_pos _ even
  have hraw' := Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) raw
  obtain ⟨E, hW, -⟩ := exists_routeWireSystem_of_finiteRawType Cy even raw
  let _ := E.nonempty
  refine ⟨E, hW, fun W => ?_⟩
  have H := partsEvery (Cy.replicaAtRoots 1) hev' hraw' (Cy.replicaAtRoots_conjugationRoots 1) E W
  exact ⟨H, lemma_14_47_full_at H⟩

end SymPlGH.Paper.Decorations
