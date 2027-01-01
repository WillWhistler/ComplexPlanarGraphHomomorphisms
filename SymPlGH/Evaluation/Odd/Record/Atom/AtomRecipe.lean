module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomReadingLaws
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeGenData
public import SymPlGH.Evaluation.Odd.Record.PhaseInterface

/-!
# The phase data at an atom

Lemma 15.24 (the phase data over the field `L′` chosen with the physical data, and the product pair of each input),
Theorem 15.22 (the site alphabet, the spinor list and the actual collection).

The phase data of Lemma 15.24 at an atom (`WholeLifts.atomRecipe`): the field `L′` of the algebraic reading with the
embedding of the record field and its conjugation; the sites are the pieces of the shared data with their spin
dimensions and parities, every piece being read at an atom; the spinor list is that of the block spinors over `L′`
(`spinorListOf`); the actual collection is that of the reading of the diagrams at the transferred values
(`diagCollection`), in which the block spinors are actual (`spinorsActual_diagCollection`); the product pair of each
shaped input, valid, and lying over its word on a given domain, is given; the letter under a site is the letter of
the piece.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix RawProductPair OverlapValid)
open RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {S : VerShared R laws} {rd₀ : R.PieceReaders S.base} {Ch : W.LocalCharts rd₀}

variable (S) in
/-- **The phase data at an atom** (Section 15): over the field `L′` of the algebraic
reading, the sites of the pieces of `S`, the block spinors over `L′`, the actual collection of the reading of the
diagrams of `Γ`, the given domain of shaped inputs and the given product pairs of the shaped inputs. -/
def atomRecipe (Γ : GenData Ch) (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
    {rd : ∀ {U V : List (Fin S.pieces)}, Diag Γ.gens U V → SiteMatrix L'.K (pieceSites S.spin S.parity) U V}
    (hrd : DiagReading conj' rd)
    (hconj : ∀ c, L'.complexEmbedding (conj' c) = starRingEnd ℂ (L'.complexEmbedding c))
    (hfin : ∀ U V : List (Fin S.pieces), (SymPlGH.projectiveRay L'.K '' Set.range (rd (U := U) (V := V))).Finite)
    {n : ℕ} (sites : Fin n → List (Fin S.pieces)) (ψ : ∀ b, WordIdx S.spin (sites b) → L'.K)
    (dg : ∀ b, Diag Γ.gens [] (sites b)) (μ : Fin n → L'.K) (hμ : ∀ b, μ b ≠ 0)
    (hdg : ∀ b, rd (dg b) = μ b • gradedDensity conj' (sites b) (ψ b))
    (overlapInput : ShapedInput R → RawProductPair (pieceSites S.spin S.parity) n)
    (overlapValid : ∀ x, OverlapValid (spinorListOf (G := Γ.gens) L' sites ψ) (overlapInput x))
    (dom : ShapedInput R → Prop) (overlap_word : ∀ x, dom x → (overlapInput x).1.map S.base = x.word) :
    PhaseRecipe R laws where
  L' := L'
  ι := ι
  conj' := conj'
  sites := pieceSites S.spin S.parity
  spinors := spinorListOf (G := Γ.gens) L' sites ψ
  collection := diagCollection hrd hconj hfin
  spinorsActual := spinorsActual_diagCollection hrd hconj hfin sites ψ dg μ hμ hdg
  overlapInput := overlapInput
  overlapValid := overlapValid
  siteLetter := S.base
  dom := dom
  overlap_word := overlap_word

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
