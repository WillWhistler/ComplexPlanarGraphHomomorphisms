module

public import SymPlGH.Evaluation.Odd.Record.TabReadout
public import SymPlGH.Evaluation.Odd.Record.PhaseTablesAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tables of the family of a list of labels, read through a corner family, at a member

Lemma 15.24 (inner products and basis changes are computed by projecting a specified
ambient vector through either tree; for changing brackets in one space, the inner product
of `P e_i` and a column `v` of another basis of the same range is `⟨e_i, v⟩`, and the resulting cross
Gram is multiplied by the inverse target Gram; the coordinate of a projected ambient vector is `G^{-1}B^*e_i`).

At a member `C` of the phase calculation over an abstract action, for a state `D` whose action `𝔇 = stateMat U D` at
the unit is self-adjoint: from the tables of a corner family of `𝔇` at a list of keys containing the identity and its
vector tables at the ambient vectors of a list of labels, the table readout `CapRead.tabReadoutProgram` returns the
tables of the family of the labels at the same keys (`PhaseComp.tabReadoutProgram_labelFamily`): the projected ambient
vectors `𝔇 a_j` are combinations of the flagged members of the corner family (`tabReadoutProgram_correct`, for every
self-adjoint `𝔇`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **The table readout in the family of a list of labels at a member** (the family of `CutMemberTables`, Lemma 15.24):
from the tables of a corner family of a self-adjoint `𝔇 = stateMat U D` at keys `ops` with the identity at `gram`, and
its vector tables at the ambient vectors of the labels, the program returns the tables of the family of the labels at
the same keys. -/
theorem tabReadoutProgram_labelFamily (U : List (Fin V.pieces)) (D : C.NMor [] U)
    (hD : R.adj (stateMat U D) = stateMat U D) {k : ℕ}
    (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hg : IsCornerFamily laws (stateMat U D) g) (labs : List (List (ℕ × ℕ)))
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K))
    (gram : Fin ops.length) (hgram : ops.get gram = 1) :
    (CapRead.tabReadoutProgram (recPres L) R.conj (Fintype.card R.Reg)).run
        ((semTab R g ops, gram.val), vTab R g (labs.map (ambVec laws (U.map V.base)))) =
      semTab R (labelFamily U D labs) ops := by
  rw [tabReadoutProgram_correct laws (stateMat U D) hD g hg _
    (fun a ha => by obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp ha; exact RecordDatum.rightLinVec_ambVec laws _ ℓ)
    ops gram hgram]
  rw [semTab, semTab]
  refine List.map_congr_left fun X _ => ?_
  unfold encBlk blocksOf
  rw [List.ofFn_congr (List.length_map _)]
  refine congrArg List.ofFn (funext fun j => ?_)
  simp [labelFamily]

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
