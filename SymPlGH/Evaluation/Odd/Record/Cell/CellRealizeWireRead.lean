module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCabRealized
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPassRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptOld
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realization of a map of words of the cell read at the pair (Section 15)

Lemma 15.16 (the letters `W`, `Wᵛ` are realized in their one-letter words), Lemma 15.17 (the reading at the pair of
slots of the cell; old naturality).

For a map `g : U ⟶ W` of words over the alphabet of the cell, its realization `realizeWire g` between the words of the
realization lists of `U` and `W` in the reading at the pair:

* `realize_realizeWire`: its realization is the realization of `g`, between the coherences of the realization words
  (the realization of the word of a list is a coherence);
* `realizeWire_read`: its reading at the pair, in the coordinates of the opened words of the lists, is the reading of
  `g` in the coordinates of the opened words of `U` and `W`;
* `realizeWire_act`: it is actual when `g` is;
* `realizeWire_oldNatural`: its reading is natural for the outer codes passing the opened words.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.AWY Notation.RY Notation.CRY_2
  Notation.CRLY Notation.RngY Notation.BWY Notation.YB Notation.EWY Notation.WTY Notation.ExtCY_2 Notation.PBY

variable {U W : Detectors.Alpha.AWords (LObjY)}

/-- The word of a list in the reading at the pair is the word of the list over the alphabet of the cell. -/
theorem pairWire_obj (l : List Bool) : ((RY).wire l).obj = wire (LObjY) l :=
  wire_obj (LObjY) (cellWireWords Y) (fun _ => rfl) _

/-- The reading of the word of a list in the reading at the pair is the word of its realization list. -/
theorem pairWire_aread (l : List Bool) : Detectors.Alpha.aread (LObjY) ((RY).wire l).obj =
    (ExtCY).wordObj ((AlphY).rword ((RY).wire l).obj) := by
  rw [Y.pairWire_obj l]
  exact Record.aread_wire_rword _ _ _ _ _ l

/-- The realization of the word of a list in the reading at the pair is a coherence isomorphism. -/
theorem rincl_pairWire (l : List Bool) : (AlphY).rincl ((RY).wire l).obj = eqToHom (Y.pairWire_aread l) :=
  rincl_of_eq_wire Y _ _ (Y.pairWire_obj l)

set_option maxHeartbeats 1130000 in
/-- The adjoint of the realization of the word of a list is the inverse coherence. -/
theorem adjoint_rincl_pairWire (l : List Bool) :
    (EDagY).adjoint ((AlphY).rincl ((RY).wire l).obj) = eqToHom (Y.pairWire_aread l).symm := by
  rw [rincl_pairWire]
  exact adjoint_eqToHom _ _

set_option maxHeartbeats 4100000 in
/-- **The realization of the realization of a map at the pair is the realization of the map**, between the coherences
of the realization words. -/
theorem realize_realizeWire (g : U ⟶ W) :
    (AlphY).realize (Y.realizeWire g).hom.hom =
      eqToHom (Y.pairWire_aread _).symm ≫ (eqToHom (Y.wire_aread _) ≫ (AlphY).realize g.hom ≫
        eqToHom (Y.wire_aread _).symm) ≫ eqToHom (Y.pairWire_aread _) := by
  unfold Realized.realize
  rw [Y.adjoint_rincl_pairWire, rincl_pairWire]
  conv_lhs => simp only [realizeWire, ObjectProperty.homMk_hom, InducedCategory.homMk_hom]
  rfl

set_option maxHeartbeats 1740000 in
/-- **The reading at the pair of the realization of a map**, in the coordinates of the opened words of the
realization lists, is the reading of the map in the coordinates of the opened words of its words. -/
theorem realizeWire_read (g : U ⟶ W) :
    ((RY).read (Y.realizeWire g)).submatrix (Prod.map id (wireWordCoords (RY) ((AlphY).rword W) rfl).symm)
        (Prod.map id (wireWordCoords (RY) ((AlphY).rword U) rfl).symm) =
      (pairReadAll Y g).submatrix (Prod.map id (cellKeptEquiv Y W)) (Prod.map id (cellKeptEquiv Y U)) := by
  ext ⟨p, x⟩ ⟨p', x'⟩
  have h := congrFun (congrFun ((congrArg (CRY) (Y.realize_realizeWire g)).trans (Y.cellRead_eqToHom_conj' _ _ _))
    (cellPairEquiv Y p, (wireWordCoords (RY) ((AlphY).rword W) rfl).symm x))
    (cellPairEquiv Y p', (wireWordCoords (RY) ((AlphY).rword U) rfl).symm x')
  rw [Y.cellRead_eqToHom_conj'] at h
  simp only [Matrix.submatrix_apply, Prod.map_apply, id_eq] at h
  refine h.trans ?_
  exact congrArg₂ ((CRLY) g)
    (Prod.ext rfl (eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (sortCoords_heq Y _ x)))))
    (Prod.ext rfl (eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (sortCoords_heq Y _ x')))))

/-- **The realization of an actual map at the pair is actual.** -/
theorem realizeWire_act {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) : (RY).act (Y.realizeWire g) :=
  (EActY).comp_mem (ReadWords.eqToHom_mem (EActY) _)
    ((EActY).comp_mem (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hg)
      (ReadWords.eqToHom_mem (EActY) _))

/-- **The reading at the pair of the realization of an actual map is natural for the outer codes passing the opened
words** (old naturality, Lemma 15.17), in the coordinates of the opened words of the realization lists. -/
theorem realizeWire_oldNatural {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    CodeFamily.Carrier.Hom (oldCarrier S (wireKept period ((AlphY).rword U)))
      (oldCarrier S (wireKept period ((AlphY).rword W)))
      (((RY).read (Y.realizeWire g)).submatrix (Prod.map id (wireWordCoords (RY) ((AlphY).rword W) rfl).symm)
        (Prod.map id (wireWordCoords (RY) ((AlphY).rword U) rfl).symm)) := by
  rw [Y.realizeWire_read g]
  exact rhat_oldNatural Y hg

end RNatCell

end SymPlGH.Evaluation.Odd.Record
