module

public import SymPlGH.Paper.Section14PlusFoldQueryPrograms

/-!
# The variable at the start of the run of a leaf of the program, as a program (proof of Lemma 14.36)

The name of the letter of a leaf `Y` of the program of `D⁺` is read at the variable of the text that carries the label
at the start of the run of the leaf (`Record.namesSt`): the label `Record.startLabel` of the normalised start of the
search of `Y` (`Record.startWalkN`), `0` without one (`plusStartVar`). At the outcome of the run it is a program on
the input and the leaf (`plusStartVarP`, `plusStartVarP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run inProgram inProgram_run entProgram entProgram_run)

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The variable at the start of the run of the leaf `Y`**: the label of the normalised start of its search, `0`
without one. -/
def Record.startVar (Y : ℕ) : ℕ := ((Record.startWalkN Cat K r Y).map fun p => Record.startLabel Cat K r p.1).getD 0

variable {Z : Type} {eZ : BitEncoding Z} (sx : Program Z SrC eZ SrCB) (Y : Program Z ℕ eZ NB)

/-- The variable at the start of the run of a leaf, as a program on the context of the search. -/
def startVarS : Program Z ℕ eZ NB :=
  EvenProg.optCaseE (startWalkNS (P := P) sx Y)
    (startLabelS (inProgram sx) ((projectFirst _ _).comp (entProgram _))) (natProgram 0)

theorem startVarS_record (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (startVarS (P := P) sx Y).run z = Record.startVar Cat K r (Y.run z) := by
  unfold startVarS Record.startVar
  rw [EvenProg.optCaseE_run, startWalkNS_record Cat K r sx Y z hsx]
  cases Record.startWalkN Cat K r (Y.run z) with
  | none => simp
  | some w =>
    simp only [Option.map_some, Option.getD_some]
    rw [startLabelS_record Cat K r (inProgram sx) _ _ (by simpa using hsx)]
    simp [chainCode]

end Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

/-- **The context of the search of `D⁺` of the outcome**, as a program. -/
def plusSrP : Program (Input D) SrC (InputBits D) SrCB :=
  (srP (concreteCat X) (plusTagCP X (Cp := Cp)) (plusWithCP X (Cp := Cp)) (datumWlP X)).comp (plusRecP X S)

theorem plusSrP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) :
    (plusSrP X S).run x = Record.srCtx (concreteCat X) (recordKit X Cp.tagPeriod) r := by
  obtain ⟨htag, hwith⟩ := plus_outcome_programs X S h
  rw [plusSrP, Program.comp_run, plusRecP_run X S h]
  exact srP_run (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) _ _ (datumWlP X) r (datumWlP_run X) rfl
    htag hwith

/-- **The variable at the start of the run of a leaf of the program of `D⁺` of the outcome**, as a program. -/
def plusStartVarP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB :=
  startVarS (P := plusDataKit X (routeBlocks X) (routeBanks X)) ((plusSrP X S).comp (projectFirst _ _))
    (projectSecond _ _)

theorem plusStartVarP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (Y : ℕ) :
    (plusStartVarP X S).run (x, Y) = Record.startVar (concreteCat X) (recordKit X Cp.tagPeriod) r Y := by
  rw [plusStartVarP, startVarS_record (concreteCat X) (recordKit X Cp.tagPeriod) r _ _ (x, Y)
    (by rw [Program.comp_run, projectFirst_run, plusSrP_run X S h])]
  rfl

end SymPlGH.Paper.Section14Record
