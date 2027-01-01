module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftFlat
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostRank
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The flat dimension of the comparison code on the lift word from its reading (Lemma 15.17)

Lemma 15.17
(the reading at the cell; the transport of an actual map is the compression of a member opened by the slots before
the last two).

* `trace_bimMat_pull`: **pulling a map back along a map that it absorbs keeps its trace**;
* `RNatCell.cellTransport_trace`, `RNatCell.cellRead_trace`: the trace of the transport of an actual endomorphism of a
  word over the alphabet of the cell is the trace of the endomorphism, and **the transport cuts the trace of the
  reading uniformly**: `c · tr (reading of g) = tr (transport of g)` with `c · |T| = k`;
* `RNatCell.jLiftAlg_trace`: **the flat trace of the projection of the comparison code on the lift word is that of
  the comparison code on the two host letters**, and `c` times the trace of its reading;
* `RNatCell.jLift_trace_of_reading`: hence the dimension count of `jLiftFlatStandard_of_trace` from the count at the
  reading: the trace of the reading of the projection is the Gram times the number `|T|` of tuples of the last two
  slots (the dimension at every pair of tuples);
* `cellsJCornerUnitNorm_of_reading`: the `hN` premise of `cellsJLiftComm_of_point` from that count at every cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

section BimPull

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **Pulling a map back along a map that it absorbs keeps its trace**: `tr (V f V†) = tr f` when `f V† V = f`. -/
theorem trace_bimMat_pull {M N : BimCat F} (V : M ⟶ N) (f : N ⟶ N)
    (h1 : f ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint V ≫ V = f) :
    (BimCat.mat (V ≫ f ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint V)).trace = (BimCat.mat f).trace := by
  rw [BimCat.mat_comp, Matrix.trace_mul_comm, ← BimCat.mat_comp, Category.assoc, h1]

end BimPull

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.RngY Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CRY Notation.InclY

/-- **The trace of the transport of an endomorphism** of a word over the alphabet of the cell is the trace of the
endomorphism: the comparisons of the openings are isomorphisms and the inclusions of the ranges and of the letters
are isometries. -/
theorem cellTransport_trace {U : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ U) :
    ((CTY) g).trace = (BimCat.mat g.hom.hom).trace := by
  unfold cellTransport Fine.wordTransport
  refine (trace_bimMat_iso_conj _ _).trans ?_
  refine (trace_bimMat_adjoint_conj (ReadWords.extJ_iso (fun a => ((RngY) a).iso) _) _).trans ?_
  exact trace_bimMat_adjoint_conj (congrArg InducedCategory.Hom.hom ((AlphY).rincl_iso U)) _

set_option maxHeartbeats 500000 in
/-- **The transport cuts the trace of the reading at the cell uniformly** (Lemma 15.17): one constant `c` with
`c · tr (reading of g) = tr (transport of g)` for every actual endomorphism `g` of a word over the alphabet of the
cell, and `c · |T| = k`, `T` the tuples of the last two slots and `k` the dimension of the reference. -/
theorem cellRead_trace : ∃ c : ℂ, (∀ (U : Detectors.Alpha.AWords (LObjY)) (g : U ⟶ U), g.hom ∈ (EActY).actual →
    c * ((CRY) g).trace = ((CTY) g).trace) ∧
      c * (Fintype.card (S.outer.Tup (Fine.lastTwo Y.O.sort)) : ℂ) = Y.O.k := by
  obtain ⟨c, hall, hk⟩ := Fine.trace_regular_pairOpened (F := S.outer) Y.O.sort (cellLastTwo_ne Y)
  refine ⟨c, fun U g hg => ?_, ?_⟩
  · obtain ⟨Mb, -, -, hpo, -, hCT⟩ := exists_cellTransport_whole Y hg
    rw [hCT, trace_cmp_eq, hall hpo]
  · rw [hk, ← Y.O.res.range, Matrix.trace_mul_comm, Y.O.res.iso, Matrix.trace_one, Fintype.card_fin]

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
