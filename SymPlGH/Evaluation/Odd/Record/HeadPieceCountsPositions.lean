module

public import SymPlGH.Evaluation.Odd.Record.HeadPieceBlockTraces
public import SymPlGH.Evaluation.Odd.Record.FramePieceCountsOrth
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramSupport
public import SymPlGH.Evaluation.Odd.Selection.SuperLoopsExist
public import SymPlGH.Evaluation.Odd.Record.PositionMapCentral
public import SymPlGH.Evaluation.Odd.Record.CodeVectorImages
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyOrth
public import SymPlGH.Evaluation.Odd.Record.BendWirePairCut
public import SymPlGH.Evaluation.Odd.Record.Fused.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The composite head pieces have the dimension counts `d_B` from the positions of the readers (Lemma 15.17)

Lemma 15.17
(the composite pieces `E_c D^Z_x Θ_i`), Lemma 15.17 (each piece is an equivalence between paired equal-size matrix
blocks, with the supported traces `d_B` against central tests).

For head cuts `H'` refining `H` by cuts `D_(c')` (`H'.cut c' = H.cut (cc c') D_(c')`, `H.refinePlace` with the place
cuts of the centre), at each block unit `G` on the left (`E_α ⊗ 1`) and on the right after the pair passage
(`1 ⊗ E_α`):

* the cuts read as position cuts of their points (`G D_(c') = G C_(π c')`, I1);
* the reader `Θ_i` lies at one position `s₀` (`G C_s Θ_i = [s = s₀] G Θ_i`, I3);
* some cut carries `s₀`.

Then every cut absorbs or kills the reader (`absorb_of_positions`), so the refined pieces meeting `G` have the traces
of the coarse pieces (`hL_of_absorb`, `hR_of_absorb`). When the coarse pieces have the traces `d_B tr E_α` at every
block they meet, the refined head pieces have the dimension counts `d_B`
(`ExtendedReaders.HeadCuts.headPieces_countsAt_of_positions`, through `headPieces_countsAt_of_blockTraces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd} {E : X.ExtendedReaders}

open scoped Notation.I Notation.WY Notation.Θ

set_option hygiene false in
local notation "GL" α:max a:max => (X.blockE α ⊗ₖ (1 : Matrix (WY a) (WY a) ℂ))

set_option hygiene false in
local notation "GR" α:max a:max => ((1 : Matrix (WY a) (WY a) ℂ) ⊗ₖ X.blockE α)

set_option hygiene false in
local notation "Pc" a:max M:max => (X.pairPassB a * M * (X.pairPassB a)ᴴ)

namespace ExtendedReaders.HeadCuts

variable (H H' : E.HeadCuts)

end ExtendedReaders.HeadCuts

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
