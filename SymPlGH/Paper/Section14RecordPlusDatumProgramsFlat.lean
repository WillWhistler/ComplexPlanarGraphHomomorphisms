module

public import SymPlGH.Paper.Section14RecordPlusDatumProgramsTables
public import SymPlGH.Paper.Section14RecordPlusDecoRunFlat

/-!
# The flattened program of the catalogue at the matrix of the datum, as programs (Section 14.10)

The program of the strings of a record with its wire types spelled out (`flatD`) is the decorated program of the
strings without its labels and decorations, so its length is that of the decorated program, printed by
`decoFlatP` (`datumFlatLenP`); the address of a node is the sum of the lengths of the blocks up to it (`addrsP`,
`datumFlatAddrP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (PB)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The length of the flattened program**, by a machine. -/
def datumFlatLenP : Program WordProgram ℕ programBits NB :=
  lengthProgram (decoFlatP (Program.identity programBits) (datumWlP X)
    (constant (prodBitEncoding LabB programBits) LabB (0, 0)))

theorem datumFlatLenP_run (ws : WordProgram) :
    (datumFlatLenP X).run ws = ((plusCatalogue X (routeBlocks X) (routeBanks X)).flat ws).length := by
  rw [datumFlatLenP, lengthProgram_run, decoFlatP_run (routeBlocks X).wl _ _ _ (datumWlP_run X)]
  show _ = (eraseDecorated (decoFlat (routeBlocks X).wl (fun _ _ => (0, 0)) ws)).length
  simp [eraseDecorated, constant_run]

/-- **The address of a node in the flattened program**, by a machine. -/
def datumFlatAddrP : Program (WordProgram × ℕ) ℕ (prodBitEncoding programBits NB) NB :=
  getDP (projectSecond programBits NB) (addrsP (projectFirst programBits NB) (datumWlP X)) 0

theorem datumFlatAddrP_run (ws : WordProgram) (i : ℕ) :
    (datumFlatAddrP X).run (ws, i) = (plusCatalogue X (routeBlocks X) (routeBanks X)).flatAddr ws i := by
  rw [datumFlatAddrP, getDP_run, addrsP_run (routeBlocks X).wl _ _ (datumWlP_run X)]
  show _ = (addrsFrom (routeBlocks X).wl 1 ws).getD i 0
  rw [addrsFrom_eq]
  simp only [projectFirst_run, projectSecond_run]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_mapIdx]
    omega

end SymPlGH.Paper.Section14Record
