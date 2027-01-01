module

public import SymPlGH.Evaluation.Odd.Record.JoinLabelsAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerNodeAt

/-!
# The squares of the vector tables are the tables of the root at a member

Lemma 15.24 (`D u` and `D v` are computed along the trees, and the ordinary matrix `M_0 := (D u)(D v)^*` on the
compressed right module is then available; the cap system along its own tree, read in the labels by
`⟨P e_i, g_j⟩ = ⟨e_i, g_j⟩`).

`PhaseComp.squares_rootOps`: at a member `C` of the phase calculation over an abstract action, at an input of the
realization of the realization condition, on a family of right-linear maps fixed by the action of a
corner projection, the squares of the
vector tables of the tree state and of the cap system, followed by the tables of the cut members, are the tables at
the keys of the root (`PhaseComp.rootOps`): the cut densities of the tree state and of the cup state have the blocks
of `(Π u)(Π u)^*` and `(Π c^*)(Π c^*)^*`, the block components those of `(z_α u)(Π c^*)^*`, and the square of two
vector blocks is the block table of `Y Z^*` (`sqVec_vBlk`). This is the hypothesis `hsq` of
`PhaseComp.cornerTablesFromTuples_of_printer`: `squares_rootOps hA hAL Rl ms blockIdem` has its type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinCore JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}
  {P : PhaseRecipe R laws} {E : TreeEncoding P}

/-- **The squares of the vector tables are the tables of the root at all keys** (Section 15) at a member: at an
input of the realization, for a corner projection `D` of a class map refining the letters and a family of right-linear
maps fixed by its action, the squares of the vector tables of the tree state and of the cap system, followed by the
tables of the cut members, are the tables at `rootOps`. -/
theorem squares_rootOps (hA : A.Laws) (hAL : C.ActionLaws) (Rl : C.Realizes P E) (ms : CutMembersFn C) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) (x : ShapedInput R) (hin : Rl.inputs x)
    (cls : Fin (Rl.pieceWord x).length → V.Colour)
    (hcls : ∀ i j, cls i = cls j → (Rl.pieceWord x).get i = (Rl.pieceWord x).get j)
    (D : C.NMor [] (Rl.pieceWord x)) (hD : D.ω = V.opCoords (Rl.pieceWord x) (V.classAverageOp (Rl.pieceWord x) cls))
    {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) (R.Reg × Unit) L.K)
    (hf : ∀ j, R.RightLinVec laws (f j) ∧ stateMat (Rl.pieceWord x) D * f j = f j) :
    (sqVecProgram (recPres L) R.conj).run
        ((vTab R f (C.stateVecs x (Rl.pieceWord x) (Rl.input_base hin) blockIdem))[0]?.getD [],
          (vTab R f (C.stateVecs x (Rl.pieceWord x) (Rl.input_base hin) blockIdem))[0]?.getD []) ::
      (sqVecProgram (recPres L) R.conj).run
          ((vTab R f (C.costateVecs x (Rl.pieceWord x) (Rl.input_base hin)))[0]?.getD [],
            (vTab R f (C.costateVecs x (Rl.pieceWord x) (Rl.input_base hin)))[0]?.getD []) ::
        (((vTab R f (C.stateVecs x (Rl.pieceWord x) (Rl.input_base hin) blockIdem)).drop 1).map
            (fun B => (sqVecProgram (recPres L) R.conj).run
              (B, (vTab R f (C.costateVecs x (Rl.pieceWord x) (Rl.input_base hin)))[0]?.getD [])) ++
          semTab R f ((ms (Rl.pieceWord x) cls D).map
            fun m => atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) m))) =
      semTab R f (C.rootOps x (Rl.pieceWord x) (Rl.input_base hin) D (ms (Rl.pieceWord x) cls D)
        (cornerCut D (Rl.treeState x)).1 (cornerCut D (Rl.capState x)).1 blockIdem) := by
  have hadj := stateMat_corner_adj hAL cls hcls D hD
  simp only [vTab, PhaseComp.stateVecs, PhaseComp.costateVecs, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero,
    List.map_map, PhaseComp.rootOps, semTab, List.map_append, List.map_ofFn, List.cons_append, List.nil_append]
  rw [sqVec_vBlk laws, sqVec_vBlk laws, blocksOf_cutTree hA hAL Rl x hin D hadj f hf,
    blocksOf_cutCap hA hAL Rl x hin D hadj f hf]
  congr 2
  congr 1
  refine congrArg List.ofFn (funext fun α => ?_)
  simp only [Function.comp_apply]
  rw [sqVec_vBlk laws, blocksOf_blockComponent hA Rl x hin D hadj f hf]

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
