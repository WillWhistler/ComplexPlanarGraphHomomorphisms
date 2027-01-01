module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutMemberOfFoldAt
public import SymPlGH.Evaluation.Odd.Record.Cut.CutMemberPer

/-!
# The tables of the cut members, each read through its own corner family, at a member

Lemma 15.24 (each cut member is computed along its own routing, so
its action is printed in the corner family at the end of that routing; the change of brackets in one space).

At a member `C` of the phase calculation over an abstract action and for a list `ms` of cut members at every word,
class map and corner projection, `PhaseComp.MemberTablesPer` states what the computation of
Lemma 15.24 supplies member by
member: one program printing, for every cut member, the tables of a corner family of its own at the action of the
member and the identity, and the vector tables of that family at the ambient vectors of the labels. The table readout
of every entry, with the table of the identity dropped, gives the tables of the family of the labels at the member
(`PhaseComp.cutMemberTables_of_memberPer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput physTreeInputBits)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

local notation "NL" => listBitEncoding natBitEncoding

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} {P : PhaseRecipe R laws}
  {E : TreeEncoding P}

/-- **The tables of the cut members, each in a corner family of its own, at a member** (Lemma 15.24;
statement): one program from the tree input of a gated read shaped input whose tree and cup tree are both actual, two
basis tuples and a list of labels to, for every cut member, the tables of a corner family of the corner projection `D`
of the colour class map at the action of the member and the identity, the index `1` of the identity, and the vector
tables of that family at the ambient vectors of the labels. -/
def MemberTablesPer (Rl : C.Realizes P E) (ms : CutMembersFn C) : Prop :=
  ∃ prog : Program ((PhysTreeInput (F := E.frame) E.T P.spinors.size × (List ℕ × List ℕ)) × List (List (ℕ × ℕ)))
      (List ((Tab L.K × ℕ) × VTab L.K))
      (prodBitEncoding (prodBitEncoding (physTreeInputBits (F := E.frame) E.T P.spinors.size) (prodBitEncoding NL NL))
        labelsBits) (listBitEncoding (CapRead.readInBits (recPres L))),
    ∀ x : ShapedInput R, x.gate → x.IsRead → ∀ _ : P.dom x,
      (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome →
      ∀ sx sy : WordIdx V.spin (Rl.pieceWord x),
      ∀ D : C.NMor [] (Rl.pieceWord x), D.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) →
      ∀ labs : List (List (ℕ × ℕ)),
        ∃ (ks : Fin ((ms (Rl.pieceWord x) (V.colourOf _ sx sy) D).map
              fun m => atUnit (R.regAlgebra laws) (A.act _ m)).length → ℕ)
          (gs : ∀ j, Fin (ks j) →
            Matrix (R.Reg × WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) (R.Reg × Unit) L.K),
          (∀ j, IsCornerFamily laws (stateMat (Rl.pieceWord x) D) (gs j)) ∧
          prog.run ((E.raw x, (wordIdxNats sx, wordIdxNats sy)), labs) =
            List.ofFn fun j => ((semTab R (gs j)
                [((ms (Rl.pieceWord x) (V.colourOf _ sx sy) D).map
                  fun m => atUnit (R.regAlgebra laws) (A.act _ m)).get j, 1], 1),
              vTab R (gs j) (labs.map (ambVec laws ((Rl.pieceWord x).map V.base))))

/-- **The tables of the cut members from their tables in their own corner families, at a member**
(Section 15): the table readout of every entry, the table of the identity dropped, concatenated. -/
theorem cutMemberTables_of_memberPer (hAL : C.ActionLaws) (Rl : C.Realizes P E) (ms : CutMembersFn C)
    (h : MemberTablesPer Rl ms) : CutMemberTables Rl ms := by
  obtain ⟨prog, hprog⟩ := h
  let K4 := listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (recPres L).bitEncoding)))
  refine ⟨(flattenFramedList K4).comp ((mapFramedList ((dropLastFramedList K4).comp
      (CapRead.tabReadoutProgram (recPres L) R.conj (Fintype.card R.Reg)))).comp prog),
    fun x hx hr hdx hact sx sy D hD labs => ?_⟩
  obtain ⟨ks, gs, hg, hrun⟩ := hprog x hx hr hdx hact sx sy D hD labs
  have hcls : ∀ i j, V.colourOf (Rl.pieceWord x) sx sy i = V.colourOf (Rl.pieceWord x) sx sy j →
      (Rl.pieceWord x).get i = (Rl.pieceWord x).get j := fun i j h => by
    have := congrArg V.colourLetter h
    simpa only [VerShared.colourLetter_colourOf] using this
  have hDadj := stateMat_corner_adj hAL (V.colourOf (Rl.pieceWord x) sx sy) hcls D hD
  generalize hacts : (ms (Rl.pieceWord x) (V.colourOf _ sx sy) D).map
    (fun m => atUnit (R.regAlgebra laws) (A.act _ m)) = acts at ks gs hg hrun ⊢
  rw [Program.comp_run, Program.comp_run, hrun, mapFramedList_run, flattenFramedList_run, List.map_ofFn]
  have hj : ∀ j : Fin acts.length,
      ((dropLastFramedList K4).comp (CapRead.tabReadoutProgram (recPres L) R.conj (Fintype.card R.Reg))).run
        ((semTab R (gs j) [acts.get j, 1], 1), vTab R (gs j) (labs.map (ambVec laws ((Rl.pieceWord x).map V.base)))) =
        [encBlk (blocksOf R (labelFamily (Rl.pieceWord x) D labs) (acts.get j))] := by
    intro j
    rw [Program.comp_run, dropLastFramedList_run]
    have key := tabReadoutProgram_labelFamily (Rl.pieceWord x) D hDadj (gs j) (hg j) labs
      [acts.get j, 1] ⟨1, by simp⟩ rfl
    rw [key]
    rfl
  simp only [Function.comp_def, hj]
  rw [flatten_ofFn_singleton]
  exact (map_eq_ofFn acts fun X => encBlk (blocksOf R (labelFamily (Rl.pieceWord x) D labs) X)).symm

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
