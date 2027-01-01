module

public import SymPlGH.Evaluation.Odd.Record.PhaseStepFour
public import SymPlGH.Evaluation.Odd.Record.Cut.CutMembersAt
public import SymPlGH.Evaluation.Odd.Record.CheckEntriesProgramAt
public import SymPlGH.Evaluation.Odd.Record.ColourSpanningAt
public import SymPlGH.Evaluation.Odd.Record.RationalReadingAt
public import SymPlGH.Evaluation.Odd.Record.JoinTopAt
public import SymPlGH.Evaluation.Odd.Record.PairingCornerAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerFamilyAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerProof

/-!
# The facts of the cut members at a realization of a member

See Section 15.

At any realization of a member of the phase calculation, the cut members of the canonical family of a spanning family
at the colour alphabet (one exists: `PhaseComp.colourSpanningIn`) have the facts that the program of Lemma 15.24 asks of
them (`PhaseComp.cutMemberFacts`): their checking entries are printed by one program, they are corner states, the
cut by a corner projection of a realized state is a corner state in their span, the cut keeps the checking entries at
tuples constant on the classes, and the realization is multiplicative on products of realized states. With the
laws of the action and of the member, the compression of the corner tables given the tuples follows from the printer
of the tree of intervals, the tables of the cut members and the vector table of the cap system
(`PhaseComp.cornerTablesFromTuples_of_laws`), and the physical identities of Step 4 from the selection of the pieces
and the trace comparison (`PhaseComp.physicalPhaseAt_of_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped Matrix BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} {P : PhaseRecipe R laws}
  {E : TreeEncoding P}

/-- **The facts of the cut members at a realization** (Section 15): the cut members of the
canonical family of a spanning family `gens` at the colour alphabet, over all transposition variants, have their
checking entries printed by one program, are corner states, span the cuts of the realized states by the corner
projections, which are corner states keeping the checking entries at tuples constant on the classes, and the
realization is multiplicative on products of realized states. -/
theorem cutMemberFacts (Rl : C.Realizes P E) (gens : List (C.ColouredGen V.Colour V.colourLetter))
    (hsp : C.SpanningForIn (fun U => (Rl.realization.dom [] U : Set (R.OMap (A.nw []) (A.nw U)))) gens) :
    let ms : CutMembersFn C := fun U cls D =>
      cutMembers C gens (Finset.univ : Finset (V.Colour → Bool)).toList U cls D
    CheckEntriesProgram Rl ms ∧
      (∀ (U : List (Fin V.pieces)) (cls : Fin U.length → V.Colour),
        (∀ i j, cls i = cls j → U.get i = U.get j) → C.LiveWord U →
        ∀ D : C.NMor [] U, D.ω = V.opCoords U (V.classAverageOp U cls) →
          ∀ m ∈ ms U cls D, CornerState Rl.realization U D m) ∧
      (∀ (U : List (Fin V.pieces)) (cls : Fin U.length → V.Colour),
        (∀ i j, cls i = cls j → U.get i = U.get j) → C.LiveWord U →
        ∀ D : C.NMor [] U, D.ω = V.opCoords U (V.classAverageOp U cls) →
          ∀ f : C.NMor [] U, f.1 ∈ Rl.realization.dom [] U → CornerState Rl.realization U D (cornerCut D f).1) ∧
      (∀ (U : List (Fin V.pieces)) (cls : Fin U.length → V.Colour),
        (∀ i, V.colourLetter (cls i) = U.get i) → C.LiveWord U →
        ∀ D : C.NMor [] U, D.ω = V.opCoords U (V.classAverageOp U cls) →
          ∀ f : C.NMor [] U, f.1 ∈ Rl.realization.dom [] U →
            (cornerCut D f).1 ∈ Submodule.span L.K (Set.range fun j : Fin (ms U cls D).length => (ms U cls D)[j])) ∧
      (∀ (U : List (Fin V.pieces)) (cls : Fin U.length → V.Colour),
        (∀ i j, cls i = cls j → U.get i = U.get j) → C.LiveWord U → ∀ s s' : WordIdx V.spin U,
        (∀ i j, cls i = cls j → (V.wordFun U s i).val = (V.wordFun U s j).val) →
        (∀ i j, cls i = cls j → (V.wordFun U s' i).val = (V.wordFun U s' j).val) →
        ∀ D : C.NMor [] U, D.ω = V.opCoords U (V.classAverageOp U cls) →
          ∀ f : C.NMor [] U, f.1 ∈ Rl.realization.dom [] U →
            chkAt s s' (Rl.realization.omega' [] U (cornerCut D f).1) =
              chkAt s s' (Rl.realization.omega' [] U f.1)) ∧
      (∀ (U : List (Fin V.pieces)), C.LiveWord U → ∀ p q : C.NMor [] U, p.1 ∈ Rl.realization.dom [] U →
        q.1 ∈ Rl.realization.dom [] U →
          opOfK (Rl.realization.omega' [] U (wordProd p q).1) =
            opOfK (Rl.realization.omega' [] U p.1) * opOfK (Rl.realization.omega' [] U q.1)) := by
  intro ms
  let bs : List (V.Colour → Bool) := (Finset.univ : Finset (V.Colour → Bool)).toList
  obtain ⟨chk, hchk⟩ := Rl.realization.checkEntriesProgram_cutMembers gens hsp.1 bs
  refine ⟨⟨chk, hchk⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun U cls hcls hU D hD => Rl.realization.cutMembers_cornerState hU gens hsp.1 bs cls hcls D hD
  · exact fun U cls hcls hU D hD f hf => Rl.realization.cornerState_cut hU cls hcls D hD f hf
  · exact fun U cls hcls hU D hD f hf => Rl.realization.mem_span_cutMembers gens hsp bs
      (fun b => Finset.mem_toList.mpr (Finset.mem_univ b)) hU cls hcls D hD f hf
  · exact fun U cls hcls hU s s' hs hs' D hD f hf =>
      Rl.realization.chkAt_cornerCut hU cls hcls s s' hs hs' D f hD hf
  · exact fun U hU p q hp hq => Rl.realization.opOfK_wordProd hU hp hq

/-- **The compression of the corner tables given the tuples from the printer and the tables, by the laws of the
member** (Section 15): for the cut members of a spanning family at the colour alphabet, the
corner projections exist (`cornerFacts'`), the squares of the vector tables are the tables of the root
(`squares_rootOps`), the block components are left-linear and fixed by the corner projection
(`cornerBlockComponent_pairing`), and a family whose columns span those of the corner gives the corner tables
(`cornerTablesAtL_of_cols`, the cut members being corner states). -/
theorem cornerTablesFromTuples_of_laws (hA : A.Laws) (hAL : C.ActionLaws) (Rl : C.Realizes P E)
    (gens : List (C.ColouredGen V.Colour V.colourLetter))
    (hsp : C.SpanningForIn (fun U => (Rl.realization.dom [] U : Set (R.OMap (A.nw []) (A.nw U)))) gens) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) (hcent : ∀ α, R.IsCentral (blockIdem α))
    (hp : JoinTreePrinter Rl blockIdem)
    (hm : CutMemberTables Rl fun U cls D => cutMembers C gens (Finset.univ : Finset (V.Colour → Bool)).toList U cls D)
    (hc : CapSystemTables Rl) :
    CornerTablesFromTuples Rl (fun U cls D => cutMembers C gens (Finset.univ : Finset (V.Colour → Bool)).toList U cls D)
      blockIdem :=
  cornerTablesFromTuples_of_printer Rl _ blockIdem hcent
    (fun U cls hcls hU => (C.cornerFacts' U V.Colour cls hcls hU).imp fun _ h => by exact h.1)
    (squares_rootOps hA hAL Rl _ blockIdem)
    (fun x hin cls hcls hlive D hD _ hz =>
      cornerBlockComponent_pairing hA hAL x (Rl.pieceWord x) (Rl.input_base hin) hlive cls hcls D hD hz)
    (fun U cls hcls hU hR D hD Pst Qst _ Ms hMs _ f hf =>
      cornerTablesAtL_of_cols hA hAL Rl.realization hU hR cls hcls D hD _
        ((cutMemberFacts Rl gens hsp).2.1 U cls hcls hU D hD) Pst Qst Ms hMs f hf)
    hp hm hc

/-- **The physical identities of Step 4 by the laws of the member** (Section 15): at an input
of the realization whose word of pieces is live with its readers not cut to zero, for the cut members of a spanning
family at the colour alphabet, the actions multiply, are faithful and bimodule maps, the realization multiplies the
operators of products of realized states, the cut members are actual, and the cut by the corner projection keeps the
checking entries of the product of the tree state and the cup state; with the selection of the pieces, the trace
comparison and the reading of the block after `α_g⁻¹`, `PhysicalPhaseAt` holds (`physicalPhaseAt_of`). -/
theorem physicalPhaseAt_of_laws (hA : A.Laws) (hAL : C.ActionLaws) (Rl : C.Realizes P E)
    (gens : List (C.ColouredGen V.Colour V.colourLetter))
    (hsp : C.SpanningForIn (fun U => (Rl.realization.dom [] U : Set (R.OMap (A.nw []) (A.nw U)))) gens) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) (hb : PhaseMember.BlockIdems C.comp blockIdem)
    (hconj2 : ∀ c, P.conj' (P.conj' c) = c) (x : ShapedInput R) (hx : x.gate) (hin : Rl.inputs x)
    (hl : C.LiveWord (Rl.pieceWord x)) (hR : ocut R C.comp (readerWord laws V.reader (Rl.pieceWord x)) ≠ 0)
    (sx sy : WordIdx V.spin (Rl.pieceWord x)) (Dst : C.NMor [] (Rl.pieceWord x))
    (hD : Dst.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)))
    (hread : ∑ i, R.reading i * (R.slotAction (R.topLabel x.tree x.treeLabels)⁻¹ *ᵥ C.comp) i = 1)
    (hsel : ocomp laws (pieceProj laws V.reader C.comp (Rl.pieceWord x))
        (ocut R C.comp (ocast R rfl (Rl.input_base hin).symm (termOf R laws x.tree x.treeLabels))) =
      ocut R C.comp (ocast R rfl (Rl.input_base hin).symm (termOf R laws x.tree x.treeLabels)))
    (htr : ∀ z : R.Reg → L.K, R.IsCentral z → ∀ y₁ ∈ C.actual [] (Rl.pieceWord x),
      ∀ y₂ ∈ C.actual [] (Rl.pieceWord x),
        Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (A.act (Rl.pieceWord x) y₁))
          (ocut R z (A.act (Rl.pieceWord x) y₂)))) =
        Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (ocomp laws (oadj laws y₁) y₂)))) :
    PhysicalPhaseAt Rl (fun U cls D => cutMembers C gens (Finset.univ : Finset (V.Colour → Bool)).toList U cls D)
      blockIdem x (Rl.inputs_dom x hin) sx sy Dst := by
  have hcls : ∀ i j, V.colourOf (Rl.pieceWord x) sx sy i = V.colourOf (Rl.pieceWord x) sx sy j →
      (Rl.pieceWord x).get i = (Rl.pieceWord x).get j := fun i j h =>
    (V.colourOf_const (Rl.pieceWord x) sx sy i j h).1
  exact physicalPhaseAt_of hA Rl _ blockIdem hb x hx hin sx sy Dst hread hconj2 (hAL.act_wordProd _)
    (fun p => hAL.act_faithful _ p hR) (fun y hy => hA.obimod_act _ y (C.actual_bimodule y hy)) hsel htr
    (fun _ _ hp hq => Rl.realization.opOfK_wordProd hl hp hq)
    (fun m hm => Rl.realization.dom_le _ _ ((cutMemberFacts Rl gens hsp).2.1 _ _ hcls hl Dst hD m hm).1)
    (Rl.realization.chkAt_cornerCut hl _ hcls sx sy
      (fun i j h => (V.colourOf_const (Rl.pieceWord x) sx sy i j h).2.1)
      (fun i j h => (V.colourOf_const (Rl.pieceWord x) sx sy i j h).2.2) Dst _ hD
      (Rl.realization.wordProd_mem (Rl.treeState_mem x) (Rl.capState_mem x)))

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
