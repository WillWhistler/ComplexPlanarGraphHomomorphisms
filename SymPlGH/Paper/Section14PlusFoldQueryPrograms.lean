module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsBase
public import SymPlGH.Paper.Section14DecorationsOccProgram
public import SymPlGH.Paper.Section14DecorationsConcrete
public import SymPlGH.Paper.Section14RecordPlusPrintedExpansions
public import SymPlGH.Paper.Section14RecordPlusDatumProgramsMain
public import SymPlGH.Paper.Section14RecordPlusDatumProgramsKit
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitStrip
public import SymPlGH.Paper.Section14RecordOutcomeFacts

/-!
# The programs of the queries of the fold of Lemma 14.36: the record, the contexts and the diagram

The query program of the fold of Lemma 14.36 reads the outcome of the run at its input (Lemma 14.23). On the inputs
the record of the outcome is a program (`plusRecP`), and so are, at every outcome, the context of the chains of
`D⁺` (`plusCctxP`), the full context of the values of `D⁺` at a text tuple (`plusFullCtxP`), the code of the data
of Lemma 14.47 (`plusRibbonCodeP`), the multiplications of an occurrence (`plusOccCodeP`, on the code of a diagram),
and the pair of a band (`plusBandP`):

* `plusRecP_run`: the record of the outcome;
* `plusCctxP_run`, `plusFullCtxP_run`: the contexts of the outcome;
* `plusRibbonCodeP_run`: **the code of the data of Lemma 14.47 at `D⁺`**;
* `plusOccCodeP_run`: **the multiplications of an occurrence**, at every diagram;
* `plusBandP_run`: **the pair of a band**, at the record of the outcome and a text tuple.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## The value of a step of a chain from a start, read at a full context -/

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G]
  [Fintype G] (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K}
  {act : G → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)

/-- **The value of the step of a tuple read off a full context.** -/
theorem stepValSCP_comp_run {I : Type} {eI : BitEncoding I} (kP : Program I SSC eI SSCB)
    (fc : Program I (FC G (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) eI (fcB G (RT.Perms ⋊[actHom hτ.act hτ.mul] G)))
    (z : I) (r : Record) (y : List (Fin d)) (hfc : fc.run z = Record.fullCtx Cat K TL hτ code r y) :
    ((stepValSCP TL hτ letterP letter_run).comp (kP.fanout fc)).run z =
      stepValSC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program)) (kP.run z) := by
  rw [Program.comp_run, Program.fanout_run, hfc, stepValSCP_run]

end Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (𝐓𝐃)
/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The signature of the expansion. -/
local notation "𝐒𝐠" => (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature

/-! ## The record and the contexts of the outcome -/

section Outcome

variable (S : Section14Concrete X Cp)

/-- **The outcome of the run as a program** (Lemma 14.23). -/
def plusOutP : Program (Input D) (Option (Record × ℕ)) (InputBits D)
    (optionBitEncoding (prodBitEncoding recordData natBitEncoding)) :=
  Classical.choose S.pieces.run_spec.2.2.2.2.1

theorem plusOutP_run (x : Input D) : (plusOutP X S).run x = (S.pieces.run x).outcome :=
  Classical.choose_spec S.pieces.run_spec.2.2.2.2.1 x

/-- The blank record. -/
def plusBlankRecord : Record := ⟨⟨0, [], [], [], [], []⟩, [], [], [], [], [], [], 0⟩

/-- **The record of the outcome of the run as a program**, the blank record without an outcome. -/
def plusRecP : Program (Input D) Record (InputBits D) recordData :=
  (projectFirst recordData natBitEncoding).comp
    ((optionGetD (prodBitEncoding recordData natBitEncoding) (plusBlankRecord, 0)).comp (plusOutP X S))

theorem plusRecP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) :
    (plusRecP X S).run x = r := by
  simp [plusRecP, Program.comp_run, optionGetD_run, plusOutP_run, h, projectFirst_run]

/-- The expansion tagged for the starts of the runs, as a program on the records. -/
abbrev plusTagCP : Program Record (CExpr 𝐒𝐠) recordData compressBits :=
  plusTaggedP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod)

/-- The expansion with the starts of the runs, as a program on the records. -/
abbrev plusWithCP : Program Record (CExpr 𝐒𝐠) recordData compressBits :=
  plusRunsP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)

/-- **The facts of the closed record of an outcome that the programs of the expansion read.** -/
theorem plus_outcome_programs {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) :
    (plusTagCP X (Cp := Cp)).run r = (Record.plusTagged 𝐂 𝐊 r).2 ∧
      (plusWithCP X (Cp := Cp)).run r = (Record.plusWith 𝐂 (Record.runStarts 𝐂 𝐊 r) 𝐊 r).2 := by
  obtain ⟨-, hcl, -, -, -, -, hinv, hp, -⟩ := S.pieces.run_spec.2.2.1 x r root h
  obtain ⟨-, hcov, hroot, -, -⟩ := outcome_facts 𝐂 𝐊 hinv hp hcl
  have hf : r.faces ≠ [] := by rw [hcl.2.2.2]; exact List.cons_ne_nil _ _
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hold := kit_oldWords X (routeBlocks X) (routeBanks X) r.program
  exact ⟨plusTaggedP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) r hinv hf hl hold hcov hroot,
    plusRunsP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X) r hinv hf hl
      hold hcov hroot (datumLetterOfP_run X)⟩

/-- **The full context of the values of `D⁺` at the record of the outcome and a text tuple**, as a program. -/
def plusFullCtxP : Program (Input D × List (Fin 𝐝)) (FC (Equiv.Perm (ClassVariant D DL DR C)) 𝔊)
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding 𝐝)))
    (fcB (Equiv.Perm (ClassVariant D DL DR C)) 𝔊) :=
  (fullCtxP 𝐂 (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) (datumLetterOfP X) (datumLetterOfP_run X)
      (plusTagCP X (Cp := Cp)) (plusWithCP X (Cp := Cp)) (datumWlP X)).comp
    (((plusRecP X S).comp (projectFirst _ _)).fanout (projectSecond _ _))

theorem plusFullCtxP_def : plusFullCtxP X S =
    (fullCtxP 𝐂 (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) (datumLetterOfP X) (datumLetterOfP_run X)
      (plusTagCP X (Cp := Cp)) (plusWithCP X (Cp := Cp)) (datumWlP X)).comp
    (((plusRecP X S).comp (projectFirst _ _)).fanout (projectSecond _ _)) := by
  unfold plusFullCtxP; with_reducible rfl

theorem plusFullCtxP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (y : List (Fin 𝐝)) :
    (plusFullCtxP X S).run (x, y) = Record.fullCtx 𝐂 𝐊 (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) r y := by
  obtain ⟨htag, hwith⟩ := plus_outcome_programs X S h
  have hflat : 𝐂.flat r.program = flatD (routeBlocks X).wl r.program := rfl
  rw [plusFullCtxP_def, Program.comp_run, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, plusRecP_run X S h]
  dsimp only
  have hh := fullCtxP_run 𝐂 (routeBlocks X).wl 𝐊 (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) (datumLetterOfP X)
    (datumLetterOfP_run X) (plusTagCP X (Cp := Cp)) (plusWithCP X (Cp := Cp)) (datumWlP X) r y (datumWlP_run X) hflat
    htag hwith
  exact hh

/-- **The context of the chains of `D⁺` at the record of the outcome**, as a program. -/
def plusCctxP : Program (Input D) CCtx (InputBits D) CCtxB :=
  (ccJP (d := 𝐝) 𝐂 (plusTagCP X (Cp := Cp)) (plusWithCP X (Cp := Cp)) (datumWlP X)).comp
    ((plusRecP X S).fanout (constant _ _ []))

theorem plusCctxP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) :
    (plusCctxP X S).run x = Record.cctx 𝐂 𝐊 r := by
  obtain ⟨htag, hwith⟩ := plus_outcome_programs X S h
  rw [plusCctxP, Program.comp_run, Program.fanout_run, plusRecP_run X S h, constant_run]
  exact ccJP_run 𝐂 (routeBlocks X).wl 𝐊 _ _ (datumWlP X) r [] (datumWlP_run X) rfl htag hwith

end Outcome

/-! ## The code of the diagram, the multiplications of an occurrence and the pair of a band -/

section Diagram

variable (S : Section14Concrete X Cp)

/-- **The code of the data of Lemma 14.47 at `D⁺` of the outcome**, as a program on the inputs. -/
def plusRibbonCodeP : Program (Input D) DCode (InputBits D) DB :=
  (ribbonCodeP 𝐒𝐠).comp (plusCctxP X S)

/-- **At every outcome the program computes the code of the data of Lemma 14.47 at `D⁺`.** -/
theorem plusRibbonCodeP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) :
    (plusRibbonCodeP X S).run x = (Record.ribbonDiagram 𝐂 𝐊 r).code := by
  rw [plusRibbonCodeP, Program.comp_run, plusCctxP_run X S h, ribbonCodeP_record]

end Diagram

/-- **The multiplications of an occurrence, as a program on the code of a diagram and the address.** -/
def plusOccCodeP : Program (DCode × (ℕ × List (ℕ × ℕ) × ℕ)) (List InstrC)
    (prodBitEncoding DB (prodBitEncoding NB (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) NB)))
    (listBitEncoding InstrB) :=
  occProgram

/-- **The program computes the multiplications of the occurrence** at every diagram. -/
theorem plusOccCodeP_run (Dg : RibbonDiagram) (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ) :
    plusOccCodeP.run (Dg.code, (Y, s, o)) = (Dg.occCode Y s o).map Instr.code := by
  rw [plusOccCodeP, occProgram_run, RibbonDiagram.occC_code]

section Band

variable (S : Section14Concrete X Cp)

/-- The tuple of the step of the band `(i, k)`, read forwards. -/
def plusBandKeyP : Program ((Input D × (ℕ × ℕ)) × List (Fin 𝐝)) SSC
    (prodBitEncoding (prodBitEncoding (InputBits D) (prodBitEncoding NB NB)) (listBitEncoding (finBitEncoding 𝐝)))
    SSCB :=
  (constant _ NB 0).fanout (((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))).fanout
    (((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))).fanout (constant _ BB true)))

theorem plusBandKeyP_run (x : Input D) (i k : ℕ) (y : List (Fin 𝐝)) :
    (plusBandKeyP X).run ((x, (i, k)), y) = (0, i, k, true) := by
  simp [plusBandKeyP]

/-- The input and the text tuple of a band query. -/
def plusBandInP : Program ((Input D × (ℕ × ℕ)) × List (Fin 𝐝)) (Input D × List (Fin 𝐝))
    (prodBitEncoding (prodBitEncoding (InputBits D) (prodBitEncoding NB NB)) (listBitEncoding (finBitEncoding 𝐝)))
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding 𝐝))) :=
  ((projectFirst _ _).comp (projectFirst _ _)).fanout (projectSecond _ _)

theorem plusBandInP_run (x : Input D) (i k : ℕ) (y : List (Fin 𝐝)) :
    (plusBandInP X).run ((x, (i, k)), y) = (x, y) := by
  simp [plusBandInP]

/-- **The pair of a band at the outcome and a text tuple**, as a program: the value of the step of the band. -/
def plusBandP : Program ((Input D × (ℕ × ℕ)) × List (Fin 𝐝)) 𝔊
    (prodBitEncoding (prodBitEncoding (InputBits D) (prodBitEncoding NB NB)) (listBitEncoding (finBitEncoding 𝐝)))
    (finTypeBits 𝔊) :=
  (stepValSCP (concTL X) (concHτ X) (datumLetterOfP X) (datumLetterOfP_run X)).comp
    ((plusBandKeyP X).fanout ((plusFullCtxP X S).comp (plusBandInP X)))

theorem plusBandP_def : plusBandP X S =
    (stepValSCP (concTL X) (concHτ X) (datumLetterOfP X) (datumLetterOfP_run X)).comp
      ((plusBandKeyP X).fanout ((plusFullCtxP X S).comp (plusBandInP X))) := by
  unfold plusBandP; with_reducible rfl

/-- **At every outcome the program computes the pair of the band.** -/
theorem plusBandP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (i k : ℕ) (y : List (Fin 𝐝)) :
    (plusBandP X S).run ((x, (i, k)), y) =
      bandPair (concHτ X) (textLabelCode (𝐓𝐃))
        (inProgram := inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws 𝐂 𝐊 r))
        (outP := outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws 𝐂 𝐊 r))
        (X := (plusDataKit X (routeBlocks X) (routeBanks X)).X) (ws := Record.tws 𝐂 𝐊 r) 1
        (Record.plusD 𝐂 𝐊 r) y i k := by
  have hfc : ((plusFullCtxP X S).comp (plusBandInP X)).run ((x, (i, k)), y) =
      Record.fullCtx 𝐂 𝐊 (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) r y := by
    rw [Program.comp_run, plusBandInP_run, plusFullCtxP_run X S h]
  rw [plusBandP_def, stepValSCP_comp_run 𝐂 𝐊 (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) (datumLetterOfP X)
    (datumLetterOfP_run X) _ _ _ r y hfc, plusBandKeyP_run]
  exact stepValSC_eq 𝐂 𝐊 (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) r y (.step (.band i k) true)

end Band

end SymPlGH.Paper.Section14Record
