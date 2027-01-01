module

public import SymPlGH.Paper.Section14PlusHidTurnMapOn

/-!
# The names of the disc of the root at coordinates witnessed without the search (Lemma 14.36, Lemma 14.47)

The pair index of a coordinate witnessed on a set `Z` of tuples and the name of the disc of the root there use neither
the names from the search nor that the turn index is read: a coordinate witnessed by a letter on a labelled run,
reached on `Z` from the reader of a variable, has the pair index twice its turn index (`plusTurnTau_of_witOnN`), and the
name of the disc there is the name of the expansion at that pair index (`plusTurnName_witOnN`). A witness of
`PlusTurnWitOn` is one of `PlusTurnWitOnN` (`PlusTurnWitOn.toN`).
-/
@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC addP addP_run)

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

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The turn coordinates of the text. -/
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
/-- The typed datum. -/
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The letters carrying the turn coordinates of the text. -/
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
/-- The defaults of the starts of the layout. -/
local notation "𝐃𝐟" => (s : Fin (plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).starts) →
    Fin (((𝐃).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).code s))
/-- The flattened term of the disc of a closed text of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
/-- The turn coordinates of the closed text of the disc. -/
local notation "𝐰𝐜𝐃" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐃)
/-- The chains of letters of a text with their pairs. -/
local notation "𝐏𝐂" => PairChainOK (𝐓𝐋𝐔) (textLabelCode (𝐃)) (plusAct X (routeTyping X) (concExtra X))
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1
/-- The matchings of the steps of the chains of the expansion in the disc. -/
local notation "𝐒𝐢𝐦" => LetterStepSimOnS (𝐓𝐋𝐔) (textLabelCode (𝐃)) (plusAct X (routeTyping X) (concExtra X))
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1
/-- The input of the program of the pair indices: an input and a coordinate. -/
local notation "𝐈𝐂" => prodBitEncoding (InputBits D) NB

/-! ## The coordinates witnessed by a letter -/

set_option maxHeartbeats 4000000

/-- **A coordinate of `D` witnessed at the turn index `mT` of `T` on the set `Z` of tuples of `T`, by a letter**: as
`PlusTurnWitOn`, without the reading of the turn index by the search. -/
def PlusTurnWitOnN {r : Record} (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (Z : plusTextTupleOf t.hE → Prop)
    (lm : ℕ × ℕ → ℕ × ℕ) (jD mT : ℕ) : Prop :=
  ∃ m, ∃ hm : m < (𝐰𝐜𝐃).length, (𝐰𝐜𝐃)[m] = jD ∧ ∃ ℓT : ℕ × ℕ, Record.labRun 𝐂 𝐊 r ℓT ∧
    mT < (𝐰𝐜).length ∧ (ℓT, mT) ∈ (𝐓𝐬) ∧ (lm ℓT, m) ∈ turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐃) 0 0 ∧
    ∀ zT : plusTextTupleOf t.hE, Z zT →
      ∃ (x₀T : ℕ × ℕ) (vT : ℕ) (Φ : Equiv.Perm (Σ s, Fin ((𝐃).slots s))), (x₀T, vT) ∈ varLetters (𝐜𝐭) 0 0 ∧
        𝐏𝐂 (𝐜𝐭) (List.ofFn (plusCodes (𝐰) t.hE zT)) x₀T ℓT Φ

/-- A coordinate witnessed with the reading of its turn index is witnessed by its letter. -/
theorem PlusTurnWitOn.toN {r : Record} {t : PlusClosedText X Cp r} {tD : PlusDiscText X Cp r}
    {Z : plusTextTupleOf t.hE → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {jD mT : ℕ} (hw : PlusTurnWitOn X t tD Z lm jD mT) :
    PlusTurnWitOnN X t tD Z lm jD mT := by
  obtain ⟨m, hm, hj, ℓT, hrun, hmT, hcarT, hcar, -, hreach⟩ := hw
  exact ⟨m, hm, hj, ℓT, hrun, hmT, hcarT, hcar, hreach⟩

/-- A coordinate witnessed by its letter, with its turn index read, is witnessed with the reading. -/
theorem PlusTurnWitOnN.toOn {r : Record} {t : PlusClosedText X Cp r} {tD : PlusDiscText X Cp r}
    {Z : plusTextTupleOf t.hE → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {jD mT : ℕ} (hw : PlusTurnWitOnN X t tD Z lm jD mT)
    (hok : PlusHidTurnOK X Cp r mT) : PlusTurnWitOn X t tD Z lm jD mT := by
  obtain ⟨m, hm, hj, ℓT, hrun, hmT, hcarT, hcar, hreach⟩ := hw
  exact ⟨m, hm, hj, ℓT, hrun, hmT, hcarT, hcar, hok, hreach⟩

/-- At a coordinate witnessed by its letter the pair index is twice the turn index. -/
theorem plusTurnTau_of_witOnN {r : Record} {t : PlusClosedText X Cp r} {tD : PlusDiscText X Cp r}
    (B : PlusTextBridge t.hE tD.hE) (Z : plusTextTupleOf t.hE → Prop) (lm : ℕ × ℕ → ℕ × ℕ) (f : ℕ → ℕ) {jD : ℕ}
    (hw : PlusTurnWitOnN X t tD Z lm jD (f jD)) : plusTurnTau X B f jD = some (2 * f jD) := by
  obtain ⟨m, hm, hj, -⟩ := hw
  have hmem : jD ∈ 𝐰𝐜𝐃 := hj ▸ List.getElem_mem hm
  unfold plusTurnTau
  rw [plusHidTau_turn B _ hmem]
  rfl

/-- **The name of the disc of the root at a coordinate witnessed by its letter on `Z` is the name of the expansion at
its pair index, at every tuple of `Z`** (Lemma 14.47, Lemma 14.36), under the hypotheses of `plusTurnName_witOn`. -/
theorem plusTurnName_witOnN {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE)
    (words : List GroupWordNode) (dflt : 𝐃𝐟) (honeD : PlusOneStart X (𝐰) (𝐜𝐃)) (lm : ℕ × ℕ → ℕ × ℕ)
    (Z : plusTextTupleOf t.hE → Prop) (hZ : ∀ zT, Z zT → plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hsim : ∀ zT, Z zT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) (List.ofFn (plusCodes (𝐰) t.hE zT))
      (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) lm (Record.labRun 𝐂 𝐊 r))
    (hvar : ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ plusKappaRel X B vD v)
    (hcodes : ∀ zT, Z zT → ∀ vD vT, plusKappaRel X B vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT)
    (f : ℕ → ℕ) {jD i : ℕ} (hw : PlusTurnWitOnN X t tD Z lm jD (f jD)) (hi : plusTurnTau X B f jD = some i)
    {zT : plusTextTupleOf t.hE} (hz : Z zT) :
    plusTextHidOf (𝐰) tD.hE (B.tuple zT) jD = plusPairName (𝐰) t.hE zT i := by
  rw [plusTurnTau_of_witOnN X B Z lm f hw, Option.some.injEq] at hi
  subst hi
  obtain ⟨m, hm, hj, ℓT, hrun, hmT, hcarT, hcar, hreach⟩ := hw
  obtain ⟨x₀T, vT, Φ, hv, hpc⟩ := hreach zT hz
  subst hj
  exact plusTurnName_letter X S h t tD B words dflt honeD lm (hZ zT hz) (hsim zT hz) hvar (hcodes zT hz)
    hrun hv hpc hmT hcarT hm hcar

/-- **The names of a local label at witnessed turns are the names of the disc of the root** (Lemma 14.36, Lemma
14.47): under the hypotheses of `plusTurnName_witOnN`, when every listed turn `m` is witnessed by its letter on `Z`
with the pair index `iOf m` and the local label gives the names of the expansion at these pair indices (`hnmT`, the
decoder `c1Q1NameDec_plusPairLab`), it gives the names of the disc of the root at the turn coordinates `wc`. -/
theorem c1Hnm_of_pairName {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE)
    (words : List GroupWordNode) (dflt : 𝐃𝐟) (honeD : PlusOneStart X (𝐰) (𝐜𝐃)) (lm : ℕ × ℕ → ℕ × ℕ)
    (Z : plusTextTupleOf t.hE → Prop) (hZ : ∀ zT, Z zT → plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hsim : ∀ zT, Z zT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) (List.ofFn (plusCodes (𝐰) t.hE zT))
      (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) lm (Record.labRun 𝐂 𝐊 r))
    (hvar : ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ plusKappaRel X B vD v)
    (hcodes : ∀ zT, Z zT → ∀ vD vT, plusKappaRel X B vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT)
    (f : ℕ → ℕ) (wc js : List ℕ) (iOf : ℕ → ℕ)
    (hw : ∀ m ∈ js, PlusTurnWitOnN X t tD Z lm (wc.getD m 0) (f (wc.getD m 0)))
    (hi : ∀ m ∈ js, plusTurnTau X B f (wc.getD m 0) = some (iOf m))
    {Y : Type} (dom : Y → Prop) (zT : Y → plusTextTupleOf t.hE) (hdZ : ∀ y, dom y → Z (zT y))
    {Λs : Type} (loc : Y → Λs) (nmF : Λs → ℕ → Fin (textLabelCount 𝐃))
    (hnmT : ∀ y, dom y → ∀ m ∈ js, nmF (loc y) m = plusPairName (𝐰) t.hE (zT y) (iOf m)) :
    ∀ y, dom y → ∀ m ∈ js, nmF (loc y) m = plusTextHidOf (𝐰) tD.hE (B.tuple (zT y)) (wc.getD m 0) := by
  intro y hy m hm
  rw [hnmT y hy m hm]
  exact (plusTurnName_witOnN X S h t tD B words dflt honeD lm Z hZ hsim hvar hcodes f (hw m hm) (hi m hm)
    (hdZ y hy)).symm

end SymPlGH.Paper.Section14Record
