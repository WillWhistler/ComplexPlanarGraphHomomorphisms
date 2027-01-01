module

public import SymPlGH.Paper.Section14RecordWiringLemma
public import SymPlGH.Paper.Section14ClosedDiagramEveryField
public import SymPlGH.Paper.Section14CrossingSystemPrinted
public import SymPlGH.Paper.Section14WireSystemPrinted
public import SymPlGH.Paper.Section14StepsSystemDatum

/-!
# Lemmas 14.39 and 14.42 with no condition on the field

The statements of Section 14.6 ask for an even datum of finite raw type; the number field in which the entries are
written is chosen in the proof (Section 14, "The number field"). As for Lemmas 14.23 and 14.40
(`lemma14_17_everyField`, `lemma14_40_everyField`), the datum is read at its replica of order one at roots, which has
a conjugation compatible with the complex embedding and the square roots, and the same matrix.

* `Section14Record.lemma14_39_everyField`: **Lemma 14.39** along the run of `lemma14_17_everyField`, at every even
  datum of finite raw type, read on the instances of the datum.
* `StepsCrossingSystem.lemma_14_42_printed`: **Lemma 14.42** at every even datum of finite raw type, at a frame `D′`
  that presents the datum at the degrees modulo the period (`CarriesWeights`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Decision.ReplicaDatum

/-- **Lemma 14.39 (Step 1: the wiring record) at every even datum of finite raw type, with no condition on the
field**, along the run of Lemma 14.23 (the run at the replica of order one at roots, read on the instances `x` of the
datum). After the entrance and after every move:
(a) every wire at which a tree ends is a leaf of the program, used for no other wire: every letter of the string of a
readout leaf is an occurrence of a letter of a leaf of the program, two letters of leaves of the program whose
occurrences lie on one run are the same letter of the same leaf, and a leaf shared by the displacement wires of its
type does not occur;
(b) the program and the expressions are written backwards, every node of the program has a nonempty string, every node
of the expressions is used once; the entrance writes no concatenation and only duals of leaves, and every
concatenation and every dual that a move writes is written for items consecutive in a round; and consecutive records
are joined by rows of steps, each writing the program after the one before it and leaving its nodes as they are, so
that the program of a record is a prefix of the program of the next;
(c) the cups, the pairings of the closings and the rotations stand at the items given by the nodes, between
consecutive items, and the legs of the content of every face stand at the items of its reading;
(d) every step acts on the runs in series (a subdivision, a removal, a regrouping or an addition), joining no two runs
and copying no wire, and such operations keep the runs of the diagram;
and the counts of Lemma 14.23 are those of this description. -/
theorem lemma14_39_everyField {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀} {period : ℕ} (Cy : FramedCyclicPresentation D period)
    (hev : FramedCyclicPresentation.IsEvenDatum D period) (hraw : Cy.HasFiniteRawType)
    (E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1)) :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let S := (partsEvery (Cy.replicaAtRoots 1)
        (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
        (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
        (Cy.replicaAtRoots_conjugationRoots 1) E W).concrete.pieces
      let lift := D.replicaOneConnected (Cy.rootCoefficients 1)
      -- (b), (d): consecutive records are joined by rows of steps, and the program is written after the one before
      (∀ x : Input D, List.IsChain (Record.RunRow S.cat S.K) (S.run (lift x)).records) ∧
      (∀ x : Input D, List.IsChain (fun r r' : Record => r.program <+: r'.program) (S.run (lift x)).records) ∧
      -- (b): the entrance writes no concatenation and only duals of leaves; every concatenation and every dual that a
      -- move writes is written for items consecutive in a round
      (∀ x : Input D, (S.run (lift x)).records.head? = some (S.entrance (lift x)) ∧
        (S.entrance (lift x)).EntranceLeafDuals ∧
        List.IsChain (Record.NodesConsecutive S.cat S.K) (S.run (lift x)).records) ∧
      -- (a), (b), (c), the counts
      (∀ x : Input D, ∀ r ∈ (S.run (lift x)).records,
        (∀ κ k, Record.WLetter S.cat S.K r (.side κ 2 k) →
          ∃ ℓ a, IsProgLeaf r.program ℓ ∧ Record.WOcc S.cat S.K r ℓ a (.side κ 2 k)) ∧
        (∀ q < r.program.length, ∀ q' < r.program.length,
          (∃ c o, r.program.getD q .empty = .letter c o) → (∃ c o, r.program.getD q' .empty = .letter c o) →
          ∀ p p' a b, Record.WOcc S.cat S.K r q p a → Record.WOcc S.cat S.K r q' p' b →
            Record.WLinked S.cat S.K r a b → q = q' ∧ p = p') ∧
        (∀ q < r.program.length, Record.SharedLeaf S.K r q → ∀ p a, ¬ Record.WOcc S.cat S.K r q p a) ∧
        (Backward r.program ∧ (∀ p < r.program.length, r.program.word p ≠ []) ∧ r.ExprsLinear ∧
          r.ExprsBackward) ∧
        (r.ContentItems S.K ∧ ∀ f ∈ r.faces, (nodeValue S.K r f.2.2).tgt = (Record.faceReading f).flatMap r.itemWord) ∧
        Bounded (gsize D x) r) ∧
      -- (c): the cups, closings and rotations
      (∀ x : Input D, ∀ r ∈ (S.run (lift x)).records, ∀ i (hi : i < r.exprs.length),
        (∀ p, r.exprs[i] = .cup p → r.exprLegs S.K i = some ([], [Item.node p false, Item.node p true])) ∧
        (∀ p a k, r.exprs[i] = .placeCup p a k → ∀ y, r.exprLegs S.K i = some y →
          ∃ x c, r.exprLegs S.K a = some x ∧ splitItems r.program k x.2 = some c ∧
            y = (x.1, c.1 ++ [Item.node p false, Item.node p true] ++ c.2)) ∧
        (∀ a k p, r.exprs[i] = .close a k p → ∀ y, r.exprLegs S.K i = some y →
          ∃ x c d, r.exprLegs S.K a = some x ∧ splitItems r.program k x.2 = some c ∧
            splitItems r.program (2 * (r.program.word p).length) c.2 = some d ∧
            itemsWord r.program d.1 = r.program.word p ++ WordNode.dualWord (r.program.word p) ∧
            y = (x.1, c.1 ++ d.2)) ∧
        (∀ a k, r.exprs[i] = .rotate a k → ∀ y, r.exprLegs S.K i = some y →
          ∃ x c, r.exprLegs S.K a = some x ∧ x.1 = [] ∧ splitItems r.program k x.2 = some c ∧
            y = (x.1, c.2 ++ c.1))) ∧
      -- (d): operations in series, and rows of the operations of the moves, keep the runs
      (∀ r r', PlusRunInvW S.cat S.K r → Record.RunSeries S.cat S.K r r' → PlusRunInvW S.cat S.K r') ∧
      (∀ r rs, PlusRunInvW S.cat S.K r → List.IsChain (Record.RunLink S.cat S.K) (r :: rs) →
        PlusRunInvW S.cat S.K (rs.getLastD r)) := by
  let _ := E.nonempty
  intro W
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lemma_14_39 (Cy.replicaAtRoots 1)
    (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
    (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw) (Cy.replicaAtRoots_conjugationRoots 1) E W
  let lift := D.replicaOneConnected (Cy.rootCoefficients 1)
  exact ⟨fun x => h1 (lift x), fun x => h2 (lift x), fun x => h3 (lift x), fun x => h4 (lift x),
    fun x => h5 (lift x), h6, h7⟩

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.StepsCrossingSystem

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsCarriedThrough
  SymPlGH.Paper.StepsCrossingLabels SymPlGH.Paper.StepsCrossingStrings SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsClassChannel SymPlGH.Paper.StepsClassChannelAt
  SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsCrossingRight SymPlGH.Paper.StepsCrossingRightDisp
  SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsRuns
open scoped Kronecker
open SymPlGH SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsSquareClassWire
  SymPlGH.Paper.StepsCrossingSquaresAt FieldReaderCycle SymPlGH.Paper.StepsSystemDatum

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **Lemma 14.42** (`lemm:14.s.crossing`), in the printed setting: at an even datum `W` of finite raw type there is a
frame `D′` that presents `W` at the degrees modulo the period (`CarriesWeights`), whose framed orders divide the period
`2 ≤ period`, whose entries are roots of unity of the period and whose matrix is Hadamard, such that for all square
classes `Q` there are encoder controls of both sides with the following property. For every wire type `X` of the system
and every crossing of `X`, the passage of the colour through `X` commutes with the passages of `𝔻` through the colour
wire and through `X`, `𝔻_c` on the one side being `𝔻_{c^X}` on the other; and the algebra of either side passes every
wire `X` that its colour passes, the inverse of that passage commuting with the passages of the colours through `X 𝒜`
and `𝒜 X`. -/
theorem lemma_14_42_printed_core {period : ℕ} (C : FramedCyclicPresentation D period)
    (even : FramedCyclicPresentation.IsEvenDatum D period) (raw : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R'),
      CarriesWeights D period D' ∧
      ∃ (wide : 2 ≤ period) (leftDivides : D'.residuePalette.leftOrder ∣ period)
        (rightDivides : D'.residuePalette.rightOrder ∣ period) (positive : 0 < q ^ 1)
        (torsion : ∀ i j, D'.presentation.block i j ^ period = 1) (had : (blockMatrix D').IsHadamard)
        (periodPositive : 0 < period)
        (finiteCols : (ResidueBoundaryGadget.rays D'.residuePalette (fun _ : Fin 2 => true)).Finite),
      ∀ {Cl : Type} [Fintype Cl] [DecidableEq Cl] (Q : SquareClasses (blockMatrix D') Cl),
      ∃ (lc : CheckerboardEncoderControl D'.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
          D'.presentation.field.complexEmbedding)
        (rc : CheckerboardEncoderControl D'.residuePalette true (rightCarryColour (q ^ 1) (q ^ 1))
          D'.presentation.field.complexEmbedding),
        (∀ (fW : (ResidueBoundaryGadget.rays D'.residuePalette
            (operatorContour (squareWire D' positive lc Q).matrices.word
              (squareWire D' positive lc Q).matrices.word)).Finite)
          (e : WireExpr (SystemFactor D' Q lc rc periodPositive)),
          (e.eval (SystemFactor.wire D' wide leftDivides rightDivides positive torsion had Q lc rc
            (chordCols_of_finite D' Q had periodPositive (roots_of_torsion D' torsion) leftDivides rightDivides
              finiteCols) fW periodPositive)).Crosses (RDmat D' Q)ᴴ) ∧
        AlgebraCrossing D' lc (blockMatrix D') ∧ AlgebraCrossing D' rc (blockMatrix D')ᵀ := by
  obtain ⟨CE⟩ := SymPlGH.TwoSorted.FullDegree.exists_fullDegreeCyclic C
  have evE := SymPlGH.TwoSorted.FullDegree.isEvenDatum_fullDegreeFrame C even
  have rawE := SymPlGH.TwoSorted.FullDegree.hasFiniteRawType_fullDegree C raw CE
  obtain ⟨pos, -, -, torsion, had, finite⟩ := replicaAtRoots_inputs CE evE rawE
  have hev' := FramedCyclicPresentation.isEvenDatum_replica one_pos (CE.rootCoefficients 1) evE
  have roots := CE.replicaAtRoots_conjugationRoots 1
  set D' := (SymPlGH.TwoSorted.FullDegree.fullDegreeFrame C).replica 1 (CE.rootCoefficients 1)
  obtain ⟨wide, -⟩ := two_le_period_even hev' (dvd_refl period) (dvd_refl period)
  have pp : 0 < period := by omega
  exact ⟨_, _, _, carriesWeights_fullDegree C CE, wide, dvd_refl period, dvd_refl period, pos, torsion, had, pp,
    finite _ _, fun Q => lemma_14_42_frame D' wide (dvd_refl period) (dvd_refl period) pos torsion had Q
      (finite _ _) (finite _ _) pp roots (finite _ _) (finite _ _) (finite _ _) (finite _ _)⟩

end SymPlGH.Paper.StepsCrossingSystem
