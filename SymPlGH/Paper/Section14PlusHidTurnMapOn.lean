module

public import SymPlGH.Paper.Section14PlusHidTurnMapD

/-!
# The names of the disc of the root at its turns on a set of tuples of the expansion (Lemma 14.36, Lemma 14.47)

The name law of `plusTurnName_letter` holds at every tuple `zT` of `Inv` of `T` at which the letter map matches the
steps at the codes of `zT` and of `B.tuple zT`, related variables have one code and the letter is reached from the
reader of a variable by a chain with a pair: nothing of the support of the table of `T` is used. So on any set `Z` of
tuples inside `Inv` with these facts the names from the search at the pair index of a coordinate witnessed on `Z`
(`PlusTurnWitOn`) are the names of `D` there (`plusHidR_eq_discOn`).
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

/-! ## The witnessed coordinates on a set of tuples -/

set_option maxHeartbeats 4000000

/-- **A coordinate of `D` witnessed at the turn index `mT` of `T` on the set `Z` of tuples of `T`**: as `PlusTurnWit`,
with the chains from the readers of the variables at every tuple of `Z`. -/
def PlusTurnWitOn {r : Record} (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (Z : plusTextTupleOf t.hE → Prop)
    (lm : ℕ × ℕ → ℕ × ℕ) (jD mT : ℕ) : Prop :=
  ∃ m, ∃ hm : m < (𝐰𝐜𝐃).length, (𝐰𝐜𝐃)[m] = jD ∧ ∃ ℓT : ℕ × ℕ, Record.labRun 𝐂 𝐊 r ℓT ∧
    mT < (𝐰𝐜).length ∧ (ℓT, mT) ∈ (𝐓𝐬) ∧ (lm ℓT, m) ∈ turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐃) 0 0 ∧
    PlusHidTurnOK X Cp r mT ∧
    ∀ zT : plusTextTupleOf t.hE, Z zT →
      ∃ (x₀T : ℕ × ℕ) (vT : ℕ) (Φ : Equiv.Perm (Σ s, Fin ((𝐃).slots s))), (x₀T, vT) ∈ varLetters (𝐜𝐭) 0 0 ∧
        𝐏𝐂 (𝐜𝐭) (List.ofFn (plusCodes (𝐰) t.hE zT)) x₀T ℓT Φ

/-- At a coordinate witnessed on `Z` the pair index is twice the turn index. -/
theorem plusTurnTau_of_witOn {r : Record} {t : PlusClosedText X Cp r} {tD : PlusDiscText X Cp r}
    (B : PlusTextBridge t.hE tD.hE) (Z : plusTextTupleOf t.hE → Prop) (lm : ℕ × ℕ → ℕ × ℕ) (f : ℕ → ℕ) {jD : ℕ}
    (hw : PlusTurnWitOn X t tD Z lm jD (f jD)) : plusTurnTau X B f jD = some (2 * f jD) := by
  obtain ⟨m, hm, hj, -⟩ := hw
  have hmem : jD ∈ 𝐰𝐜𝐃 := hj ▸ List.getElem_mem hm
  unfold plusTurnTau
  rw [plusHidTau_turn B _ hmem]
  rfl

/-- The support of the table of `T` as the set of tuples: `PlusTurnWit` is `PlusTurnWitOn` there. -/
theorem plusTurnWitOn_support {r : Record} {t : PlusClosedText X Cp r} {tD : PlusDiscText X Cp r}
    {lm : ℕ × ℕ → ℕ × ℕ} {jD mT : ℕ} :
    PlusTurnWitOn X t tD (fun zT => plusLiftedTable (𝐰) t.hE zT ≠ 0) lm jD mT ↔ PlusTurnWit X t tD lm jD mT :=
  Iff.rfl

/-- **The name of the disc of the root at a coordinate witnessed on `Z` is the name of the expansion at its pair index,
at every tuple of `Z`** (Lemma 14.47, Lemma 14.36): at a closed record of the run, with `Z` inside `Inv` of `T`, a
letter map `lm` matching the steps of the chains on the runs at the codes of every tuple of `Z` and of its tuple of
`D` (`hsim`) and the readers of the variables (`hvar`), related variables having one code on `Z` (`hcodes`). -/
theorem plusTurnName_witOn {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE)
    (words : List GroupWordNode) (dflt : 𝐃𝐟) (honeD : PlusOneStart X (𝐰) (𝐜𝐃)) (lm : ℕ × ℕ → ℕ × ℕ)
    (Z : plusTextTupleOf t.hE → Prop) (hZ : ∀ zT, Z zT → plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hsim : ∀ zT, Z zT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) (List.ofFn (plusCodes (𝐰) t.hE zT))
      (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) lm (Record.labRun 𝐂 𝐊 r))
    (hvar : ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ plusKappaRel X B vD v)
    (hcodes : ∀ zT, Z zT → ∀ vD vT, plusKappaRel X B vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT)
    (f : ℕ → ℕ) {jD i : ℕ} (hw : PlusTurnWitOn X t tD Z lm jD (f jD)) (hi : plusTurnTau X B f jD = some i)
    {zT : plusTextTupleOf t.hE} (hz : Z zT) :
    plusTextHidOf (𝐰) tD.hE (B.tuple zT) jD = plusPairName (𝐰) t.hE zT i := by
  rw [plusTurnTau_of_witOn X B Z lm f hw, Option.some.injEq] at hi
  subst hi
  obtain ⟨m, hm, hj, ℓT, hrun, hmT, hcarT, hcar, -, hreach⟩ := hw
  obtain ⟨x₀T, vT, Φ, hv, hpc⟩ := hreach zT hz
  subst hj
  exact plusTurnName_letter X S h t tD B words dflt honeD lm (hZ zT hz) (hsim zT hz) hvar (hcodes zT hz)
    hrun hv hpc hmT hcarT hm hcar

variable (x₀ : 𝐒𝐥)

/-- **The names from the search at the pair index of a coordinate witnessed on `Z` are the names of the disc of the
root there, at every tuple of `Z`** (Lemma 14.36, Lemma 14.55 (b)), at a closed text `t` of an outcome of the fold. -/
theorem plusHidR_eq_discOn (words : List GroupWordNode) {x : Input D} {r : Record} {t : PlusClosedText X Cp r}
    (ho : plusFoldText X S x = some ⟨r, t⟩) (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE)
    (dflt : 𝐃𝐟) (honeD : PlusOneStart X (𝐰) (𝐜𝐃)) (lm : ℕ × ℕ → ℕ × ℕ)
    (Z : plusTextTupleOf t.hE → Prop) (hZ : ∀ zT, Z zT → plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hsim : ∀ zT, Z zT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) (List.ofFn (plusCodes (𝐰) t.hE zT))
      (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) lm (Record.labRun 𝐂 𝐊 r))
    (hvar : ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ plusKappaRel X B vD v)
    (hcodes : ∀ zT, Z zT → ∀ vD vT, plusKappaRel X B vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT)
    (f : ℕ → ℕ) {jD i : ℕ} (hw : PlusTurnWitOn X t tD Z lm jD (f jD)) (hi : plusTurnTau X B f jD = some i)
    {z : PlusTextTuple X r t} (hz : Z z) :
    hidR X (plusHidR X x₀) r t z i = plusTextHidOf (runWs X Cp r) tD.hE (B.tuple z) jD := by
  obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
  have hok : i % 2 = 0 → PlusHidTurnOK X Cp r (i / 2) := by
    intro _
    have hi' := hi
    rw [plusTurnTau_of_witOn X B Z lm f hw, Option.some.injEq] at hi'
    subst hi'
    obtain ⟨-, -, -, -, -, -, -, -, hok, -⟩ := hw
    rwa [show 2 * f jD / 2 = f jD by omega]
  rw [hidR_plusHidR_eq X S x₀ hout t words (hZ z hz) hok,
    plusTurnName_witOn X S hout t tD B words dflt honeD lm Z hZ hsim hvar hcodes f hw hi hz]

end SymPlGH.Paper.Section14Record
