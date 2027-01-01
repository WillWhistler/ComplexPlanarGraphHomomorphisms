module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeSyntax
public import SymPlGH.Evaluation.Odd.Record.Verification

/-!
# Generators of the neutral category on the pieces of the shared data

Lemma 15.17 (the neutral category of the whole letters at a member, with its further
generators and their fibre readings), Lemma 15.24 (the actual span).

Further generators on the pieces of the shared data `S`, between the neutral words of the whole types of the local
charts, with their fibre values in the coordinates of the spin dimensions and parities of `S` (`WholeLifts.GenData`),
give the generators of the neutral category (`WholeLifts.GenData.gens`); the actual states at an atom `e` on a word
`U` are the span over the record field of the readings at `e` of the diagrams from the empty word to `U`
(`WholeLifts.actualAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {S : VerShared R laws} {rd : R.PieceReaders S.base}

/-- **Further generators on the pieces of `S`**, between the neutral words of the whole types of the charts, with
their fibre values in the coordinates of the spin dimensions and parities of `S`. -/
structure GenData (Ch : W.LocalCharts rd) where
  idx : Type
  src : idx → List (Fin S.pieces)
  tgt : idx → List (Fin S.pieces)
  val : ∀ k, R.OMap (W.wword ((src k).map Ch.ty)) (W.wword ((tgt k).map Ch.ty))
  wval : ∀ k, SiteMatrix ℂ (pieceSites S.spin S.parity) (src k) (tgt k)

/-- **The generators of the neutral category of the data**: the pieces of `S` with the whole types of the charts, the
spin dimensions and parities of `S`, and the further generators. -/
abbrev GenData.gens {Ch : W.LocalCharts rd} (Γ : GenData Ch) : W.Gens :=
  ⟨S.pieces, Ch.ty, S.spin, S.parity, Γ.idx, Γ.src, Γ.tgt, Γ.val, Γ.wval⟩

/-- **The actual states at an atom on a word of pieces**: the span over the record field of the readings at `e` of
the diagrams from the empty word to `U`. -/
abbrev actualAt {Ch : W.LocalCharts rd} (Γ : GenData Ch) (e : W.Atom) (U : List (Fin S.pieces)) :
    Submodule L.K (R.OMap [] (W.wword (U.map Ch.ty))) :=
  genSpan Γ.gens e.1 [] U

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
