module

public import SymPlGH.Evaluation.Odd.Record.HostSideMirrorOf
public import SymPlGH.Evaluation.Odd.Record.R.RNatCapTestInputsRoute
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRecord
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedCoordsSys

/-!
# The contractions of the host are mirrors of each other at the cell (Lemma 15.17)

Lemma 15.17 (the physical
bends are standard).

With pivotal bends the adjoint of the cup of a letter is the cap of its dual (`RecordDatum.adjoint_wordRd_ocup`). The
fused datum with the wire has pivotal bends (`ResolvedChargedData.adjoinWireDatum_pivotalBends'`), so for the letter
pairings of the snake identities of the wire letters the contractions of every host of four pairs `[wireDual, wire]`
are mirrors of each other (`ResolvedChargedData.cell_hostSideMirror`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

/-- **The fused datum with the wire has pivotal bends** (Section 15). -/
theorem adjoinWireDatum_pivotalBends' (s : Bool) : (X.adjoinWireDatum E s).PivotalBends' :=
  adjoinWire_pivotalBends' _ (X.fused_pivotalBends'Sys E.srt E.rs E.readerL) (X.fusedBendWire_capsSys E.srt E.rs
      E.readerL s).1
    (X.fusedBendWire_capsSys E.srt E.rs E.readerL s).2

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
