module

public import SymPlGH.Paper.Section14PlusFoldQueryPrograms
public import SymPlGH.Even.Direct.Route.RouteStatePrograms
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# The lists of the leaves of Lemma 14.47 at `D⁺` as programs (Lemma 14.36)

The lists of the leaves of Lemma 14.47 at `D⁺` (`Record.leafVals`) are the values of the joints of the ribbons and the
values of the chains from the starts of the runs of the letter nodes. Both are read off the full context of the values
of `D⁺` at a text tuple: the value of a joint from the chain of the node, the ends of two consecutive pieces and the
value of the step between them (`jointValC`, `jointValC_eq`, `jointValP`, `jointValP_run`); the value of a chain
from a start by the program of the chains from the starts. So the list of a leaf is a program on the input, the text
tuple and the number of the leaf (`plusLeafValP`, `plusLeafValP_run`), and the lists of the leaves below a bound are
a program on the input, the text tuple and the bound (`plusLeafValsP`, `plusLeafValsP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run inProgram inProgram_run entProgram entProgram_run
  lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run idxsProgram idxsProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run addP addP_run
  andBP andBP_run)

/-! ## The value of a joint from the contexts -/

section Joint

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G]
  [Fintype G] (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K}
  {act : G → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- The ends of the piece `k` of the chain of `X`, from the context of the chains. -/
def pieceEndsAtC (cc : CCtx) (X : ℕ) (pcs : List PC) (k : ℕ) : Option (OB × OB) :=
  pcs[k]?.bind fun pc => (pieceEndsP P.R.signature).run ((X, pc), cc)

/-- **The value of the joint after the piece `k` of the ribbon of `X`**, from the contexts. -/
def jointValC (cc : CCtx) (cx : SVC G VG) (X k : ℕ) : VG :=
  match (chainOfFP P.R.signature).run (X, cc) with
  | some Cc => match pieceEndsAtC (P := P) cc X Cc.1 k, pieceEndsAtC (P := P) cc X Cc.1 (k + 1) with
    | some e, some e' => stepC TL hτ cx X e.2 e'.1
    | _, _ => 1
  | none => 1

theorem pieceEndsAtC_record (r : Record) (X : ℕ) (ps : List Piece) (k : ℕ) :
    pieceEndsAtC (P := P) (Record.cctx Cat K r) X (ps.map Piece.code) k =
      (ps[k]?.bind (Record.pieceEnds Cat K r X)).map fun e => (e.1.code, e.2.code) := by
  unfold pieceEndsAtC
  rw [List.getElem?_map]
  cases ps[k]? with
  | none => rfl
  | some p => exact pieceEndsP_record Cat K r X p

/-- **At a record the value of a joint from the contexts is the value of the joint.** -/
theorem jointValC_eq (r : Record) (y : List (Fin d)) (X k : ℕ) :
    jointValC TL hτ (Record.cctx Cat K r) (Record.valCtx Cat K TL hτ code r y) X k =
      Record.jointVal Cat K r TL hτ code y X k := by
  unfold jointValC Record.jointVal
  rw [chainOfFP_record]
  cases Record.chainOfF Cat K r X with
  | none => rfl
  | some C =>
    simp only [Option.map_some, Chain.code]
    rw [pieceEndsAtC_record, pieceEndsAtC_record]
    cases (C.1[k]?).bind (Record.pieceEnds Cat K r X) <;>
      cases (C.1[k + 1]?).bind (Record.pieceEnds Cat K r X) <;> try rfl
    simp only [Option.map_some]
    exact stepC_eq Cat K TL hτ code r y X _ _

/-- The default tuple of a piece. -/
abbrev pc0 : PC := ((false, ob0, (0, 0)), false)

/-- The ends of a piece of a chain, read off the list of its tuples, as a program. -/
def pieceEndsAtP {I : Type} {eI : BitEncoding I} (cc : Program I CCtx eI CCtxB) (X : Program I ℕ eI NB)
    (pcs : Program I (List PC) eI (listBitEncoding PCB)) (k : Program I ℕ eI NB) :
    Program I (Option (OB × OB)) eI (optionBitEncoding OB2B) :=
  ifProgram (ltP k (lengthProgram pcs))
    ((pieceEndsP P.R.signature).comp ((X.fanout (getDP k pcs pc0)).fanout cc))
    (constant _ _ none)

theorem pieceEndsAtP_run {I : Type} {eI : BitEncoding I} (cc : Program I CCtx eI CCtxB) (X : Program I ℕ eI NB)
    (pcs : Program I (List PC) eI (listBitEncoding PCB)) (k : Program I ℕ eI NB) (z : I) :
    (pieceEndsAtP (P := P) cc X pcs k).run z = pieceEndsAtC (P := P) (cc.run z) (X.run z) (pcs.run z) (k.run z) := by
  unfold pieceEndsAtP pieceEndsAtC
  simp only [ifProgram_run, ltP_run, lengthProgram_run, Program.comp_run, Program.fanout_run, getDP_run,
    constant_run]
  by_cases hk : k.run z < (pcs.run z).length
  · simp [hk]
  · have hn : (pcs.run z)[k.run z]? = none := List.getElem?_eq_none (by omega)
    simp [hk]

/-- The value of the joint, once the ends of the two pieces are known, as a program. -/
def jointStepP {I : Type} {eI : BitEncoding I} (X : Program I ℕ eI NB) (cx : Program I (SVC G VG) eI (svcB G VG))
    (e e' : Program I (Option (OB × OB)) eI (optionBitEncoding OB2B)) : Program I VG eI (valB VG) :=
  ifProgram (andBP ((optionIsSome OB2B).comp e) ((optionIsSome OB2B).comp e'))
    ((stepValP TL hτ letterP letter_run).comp
      ((X.fanout (((projectSecond _ _).comp (optGetDP e (ob0, ob0))).fanout
        ((projectFirst _ _).comp (optGetDP e' (ob0, ob0))))).fanout cx))
    (constant _ _ 1)

theorem jointStepP_run {I : Type} {eI : BitEncoding I} (X : Program I ℕ eI NB)
    (cx : Program I (SVC G VG) eI (svcB G VG)) (e e' : Program I (Option (OB × OB)) eI (optionBitEncoding OB2B))
    (z : I) (r : Record) (y : List (Fin d)) (hcx : cx.run z = Record.valCtx Cat K TL hτ code r y) :
    (jointStepP TL hτ letterP letter_run X cx e e').run z =
      match e.run z, e'.run z with
      | some b, some b' => stepC TL hτ (Record.valCtx Cat K TL hτ code r y) (X.run z) b.2 b'.1
      | _, _ => 1 := by
  unfold jointStepP
  simp only [ifProgram_run, andBP_run, Program.comp_run, optionIsSome_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, optGetDP_run, constant_run, hcx]
  cases e.run z <;> cases e'.run z <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_and,
    Bool.and_false, Bool.and_self, Bool.false_eq_true, ite_false, ite_true, Option.getD_some]
  unfold Record.valCtx stepC
  rw [stepValP_run TL hτ letterP letter_run]

/-- **The value of the joint after the piece `k` of the ribbon of `X`**, as a program on the contexts. -/
def jointValP {I : Type} {eI : BitEncoding I} (X k : Program I ℕ eI NB) (cc : Program I CCtx eI CCtxB)
    (cx : Program I (SVC G VG) eI (svcB G VG)) : Program I VG eI (valB VG) :=
  EvenProg.optCaseE ((chainOfFP P.R.signature).comp (X.fanout cc))
    (jointStepP TL hτ letterP letter_run (inProgram X) (inProgram cx)
      (pieceEndsAtP (P := P) (inProgram cc) (inProgram X) ((projectFirst _ _).comp (entProgram CCB)) (inProgram k))
      (pieceEndsAtP (P := P) (inProgram cc) (inProgram X) ((projectFirst _ _).comp (entProgram CCB))
        (addP (inProgram k) (natProgram 1))))
    (constant _ _ 1)

/-- **The program computes the value of the joint** at a record and a text tuple. -/
theorem jointValP_run {I : Type} {eI : BitEncoding I} (X k : Program I ℕ eI NB) (cc : Program I CCtx eI CCtxB)
    (cx : Program I (SVC G VG) eI (svcB G VG)) (z : I) (r : Record) (y : List (Fin d))
    (hcc : cc.run z = Record.cctx Cat K r) (hcx : cx.run z = Record.valCtx Cat K TL hτ code r y) :
    (jointValP (P := P) TL hτ letterP letter_run X k cc cx).run z =
      Record.jointVal Cat K r TL hτ code y (X.run z) (k.run z) := by
  rw [← jointValC_eq Cat K TL hτ code r y, jointValP, EvenProg.optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, hcc]
  unfold jointValC
  cases (chainOfFP P.R.signature).run (X.run z, Record.cctx Cat K r) with
  | none => rfl
  | some Cc =>
    dsimp only
    rw [jointStepP_run Cat K TL hτ code letterP letter_run _ _ _ _ _ r y (by simpa [inProgram_run] using hcx)]
    simp only [pieceEndsAtP_run, inProgram_run, entProgram_run, Program.comp_run, projectFirst_run, addP_run,
      natProgram_run, hcc]

/-- **The list of a leaf of Lemma 14.47 at `D⁺`**, as a program on the number of the leaf and the full context. -/
def leafValP {I : Type} {eI : BitEncoding I} (l : Program I ℕ eI NB) (fc : Program I (FC G VG) eI (fcB G VG)) :
    Program I VG eI (valB VG) :=
  let u : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB) := unpairProgram.comp l
  let rest : Program I ℕ eI NB := (projectSecond _ _).comp u
  let u₂ : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB) := unpairProgram.comp rest
  ifProgram (isNatProgram ((projectFirst _ _).comp u) 0)
    (jointValP (P := P) TL hτ letterP letter_run ((projectFirst _ _).comp u₂) ((projectSecond _ _).comp u₂)
      (fCc fc) (fSvc fc))
    (startValP TL hτ letterP letter_run (startCodesP (P := P) TL hτ rest fc) fc)

/-- **The program computes the list of the leaf** at a record and a text tuple. -/
theorem leafValP_run {I : Type} {eI : BitEncoding I} (l : Program I ℕ eI NB) (fc : Program I (FC G VG) eI (fcB G VG))
    (z : I) (r : Record) (y : List (Fin d)) (hfc : fc.run z = Record.fullCtx Cat K TL hτ code r y) :
    (leafValP (P := P) TL hτ letterP letter_run l fc).run z = Record.leafVals Cat K r TL hτ code y (l.run z) := by
  have hcc : (fCc fc).run z = Record.cctx Cat K r := by simp [hfc, Record.fullCtx]
  have hcx : (fSvc fc).run z = Record.valCtx Cat K TL hτ code r y := by simp [hfc, Record.fullCtx]
  unfold leafValP Record.leafVals
  simp only [ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, unpairProgram_run]
  by_cases h0 : (Nat.unpair (l.run z)).1 = 0
  · simp only [h0, decide_true, ite_true]
    rw [jointValP_run Cat K TL hτ code letterP letter_run _ _ _ _ z r y hcc hcx]
    simp [unpairProgram_run]
  · simp only [h0, decide_false, ite_false, Bool.false_eq_true]
    rw [startValP_run Cat K TL hτ code letterP letter_run _ fc z r y hfc,
      startCodesP_run Cat K TL hτ code _ fc z r y hfc, startValK_eq]
    simp [unpairProgram_run]

end Joint

/-! ## At the outcome of the run -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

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

/-- **The list of a leaf of Lemma 14.47 at `D⁺` of the outcome**, as a program on the input, the text tuple and the
number of the leaf. -/
def plusLeafValP : Program ((Input D × List (Fin 𝐝)) × ℕ) 𝔊
    (prodBitEncoding (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding 𝐝))) NB) (finTypeBits 𝔊) :=
  leafValP (P := plusDataKit X (routeBlocks X) (routeBanks X)) (concTL X) (concHτ X) (datumLetterOfP X)
    (datumLetterOfP_run X) (projectSecond _ NB) ((plusFullCtxP X S).comp (projectFirst _ NB))

/-- **At every outcome the program computes the list of the leaf.** -/
theorem plusLeafValP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (y : List (Fin 𝐝)) (j : ℕ) :
    (plusLeafValP X S).run ((x, y), j) =
      Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) y j := by
  have hfc : ((plusFullCtxP X S).comp (projectFirst _ NB)).run ((x, y), j) =
      Record.fullCtx 𝐂 𝐊 (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) r y := by
    rw [Program.comp_run, projectFirst_run, plusFullCtxP_run X S h]
  exact leafValP_run 𝐂 𝐊 (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) (datumLetterOfP X) (datumLetterOfP_run X)
    (projectSecond _ _) _ ((x, y), j) r y hfc

/-- **The lists of the leaves below a bound**, as a program on the input, the text tuple and the bound (in unary: the
list has one entry for every number below it). -/
def plusLeafValsP : Program ((Input D × List (Fin 𝐝)) × ℕ) (List 𝔊)
    (prodBitEncoding (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding 𝐝))) unaryNatBitEncoding)
    (listBitEncoding (finTypeBits 𝔊)) :=
  mapWithProgram (unaryRange.comp (projectSecond _ _))
    ((plusLeafValP X S).comp ((inProgram (projectFirst _ _)).fanout (entProgram NB)))

/-- **At every outcome the entries below the bound are the lists of the leaves.** -/
theorem plusLeafValsP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (y : List (Fin 𝐝)) (N : ℕ) :
    (plusLeafValsP X S).run ((x, y), N) =
      (List.range N).map (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) y) := by
  rw [plusLeafValsP, mapWithProgram_run, Program.comp_run, projectSecond_run, unaryRange_run]
  apply List.map_congr_left
  intro j _
  rw [Program.comp_run, Program.fanout_run, inProgram_run, entProgram_run, projectFirst_run,
    plusLeafValP_run X S h]

end SymPlGH.Paper.Section14Record
