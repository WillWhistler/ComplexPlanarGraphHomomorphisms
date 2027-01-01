module

public import SymPlGH.Paper.Section14PlusHidTurnLetter

/-!
# The names of the disc of the root at its turns, read at the expansion (Lemma 14.36, Lemma 14.47, Lemma 14.55 (b))

At an outcome of the run, with the closed text `t` of the expansion, a closed text `tD` of the disc of the root and a
bridge `B` from `t` to `tD`, the turn coordinates `jD` of `D` are read at the turn indices of `T` printed by a program
`fP` on the input and the coordinate. The coordinate is **witnessed** at `mT` (`PlusTurnWit`) when it is the turn
coordinate of a turn index `m` of `D` carried by the image under the letter map `lm` of a letter `ℓT` of `T` on the
runs, carrying `mT`, reached on the support of the table of `T` from the reader of a variable by a chain with a pair,
with `mT` read by the search (`PlusHidTurnOK`).

* `plusTurnTau`: the pair indices `plusHidTau B` with the turn indices given by `f`;
* `plusTurnMap_wit`: **the names of `D` at the witnessed coordinates are read off `T`** (`PlusTurnMap`);
* `plusHidR_eq_disc`: **the names from the search at the pair index of a witnessed coordinate are the names of `D`
  there**, on the support of the table of `T`;
* `plusTurnTauP`, `plusTurnTauP_run`, `plusTurnTauP_eq`: the program of the pair indices and its run law;
* `plusHidTauP_wit`: the program of the names of the root at these pair indices prints the names of `D`.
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

/-! ## The witnessed coordinates -/

set_option maxHeartbeats 4000000

/-- **A coordinate of `D` witnessed at the turn index `mT` of `T`**: the turn coordinate of a turn index `m` of `D`
carried by the image under `lm` of a letter `ℓT` of `T` on the runs carrying `mT`, reached, at every tuple of the
support of the table of `T`, from the reader of a variable by a chain with a pair, with `mT` read by the search. -/
def PlusTurnWit {r : Record} (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (lm : ℕ × ℕ → ℕ × ℕ)
    (jD mT : ℕ) : Prop :=
  ∃ m, ∃ hm : m < (𝐰𝐜𝐃).length, (𝐰𝐜𝐃)[m] = jD ∧ ∃ ℓT : ℕ × ℕ, Record.labRun 𝐂 𝐊 r ℓT ∧
    mT < (𝐰𝐜).length ∧ (ℓT, mT) ∈ (𝐓𝐬) ∧ (lm ℓT, m) ∈ turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐃) 0 0 ∧
    PlusHidTurnOK X Cp r mT ∧
    ∀ zT : plusTextTupleOf t.hE, plusLiftedTable (𝐰) t.hE zT ≠ 0 →
      ∃ (x₀T : ℕ × ℕ) (vT : ℕ) (Φ : Equiv.Perm (Σ s, Fin ((𝐃).slots s))), (x₀T, vT) ∈ varLetters (𝐜𝐭) 0 0 ∧
        𝐏𝐂 (𝐜𝐭) (List.ofFn (plusCodes (𝐰) t.hE zT)) x₀T ℓT Φ

/-- **The pair indices of the coordinates of `D`**: `plusHidTau B` with the turn index `f jD` at every turn
coordinate `jD`. -/
def plusTurnTau {r : Record} {t : PlusClosedText X Cp r} {tD : PlusDiscText X Cp r} (B : PlusTextBridge t.hE tD.hE)
    (f : ℕ → ℕ) : ℕ → Option ℕ :=
  plusHidTau B fun j => some (f j)

/-- At a witnessed coordinate the pair index is twice the turn index. -/
theorem plusTurnTau_of_wit {r : Record} {t : PlusClosedText X Cp r} {tD : PlusDiscText X Cp r}
    (B : PlusTextBridge t.hE tD.hE) (lm : ℕ × ℕ → ℕ × ℕ) (f : ℕ → ℕ) {jD : ℕ} (hw : PlusTurnWit X t tD lm jD (f jD)) :
    plusTurnTau X B f jD = some (2 * f jD) := by
  obtain ⟨m, hm, hj, -⟩ := hw
  have hmem : jD ∈ 𝐰𝐜𝐃 := hj ▸ List.getElem_mem hm
  unfold plusTurnTau
  rw [plusHidTau_turn B _ hmem]
  rfl

/-- **The names of the disc of the root at the witnessed coordinates are read off the expansion** (`PlusTurnMap` at
the pair indices `plusTurnTau B f` and the coordinates witnessed at `f`; Lemma 14.47, Lemma 14.36): at a closed record
of the run, with a letter map `lm` matching the steps of the chains on the runs at every admissible pair (`hsim`,
`LetterStepSimOnS`) and the readers of the variables (`hvar`), related variables having one code on the support of the
table of `T` (`hcodes`). -/
theorem plusTurnMap_wit {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE)
    (words : List GroupWordNode) (dflt : 𝐃𝐟) (honeD : PlusOneStart X (𝐰) (𝐜𝐃)) (lm : ℕ × ℕ → ℕ × ℕ)
    (hsim : ∀ y yT, plusAdm X B y yT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) yT y lm (Record.labRun 𝐂 𝐊 r))
    (hvar : ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ plusKappaRel X B vD v)
    (hcodes : ∀ zT : plusTextTupleOf t.hE, plusLiftedTable (𝐰) t.hE zT ≠ 0 → ∀ vD vT, plusKappaRel X B vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT)
    (f : ℕ → ℕ) :
    PlusTurnMap B (plusTurnTau X B f) (fun jD => PlusTurnWit X t tD lm jD (f jD)) := by
  refine ⟨fun jD hw => by rw [plusTurnTau_of_wit X B lm f hw]; rfl, fun zT hl jD i hw hi => ?_⟩
  rw [plusTurnTau_of_wit X B lm f hw, Option.some.injEq] at hi
  subst hi
  obtain ⟨m, hm, hj, ℓT, hrun, hmT, hcarT, hcar, -, hreach⟩ := hw
  obtain ⟨x₀T, vT, Φ, hv, hpc⟩ := hreach zT hl
  have hz := plusLiftedTable_support_inv _ t.hE words zT hl
  subst hj
  exact plusTurnName_letter X S h t tD B words dflt honeD lm hz (hsim _ _ ⟨zT, hl, rfl, rfl⟩) hvar (hcodes zT hl)
    hrun hv hpc hmT hcarT hm hcar

variable (x₀ : 𝐒𝐥)

/-- **The names from the search at the pair index of a witnessed coordinate are the names of the disc of the root
there** (Lemma 14.36, Lemma 14.55 (b)): at a closed text `t` of an outcome of the fold, a closed text `tD` of the disc
of the root with one start per run and a bridge `B` from `t` to `tD`, with a letter map `lm` as in `plusTurnMap_wit`:
at a coordinate `jD` witnessed at `f jD` with the pair index `i` (`plusTurnTau B f jD = some i`), at every tuple `z`
of the support of the table of `t`, `hidR` at the names from the search at `i` is the name of `D` at `jD` at
`B.tuple z`. -/
theorem plusHidR_eq_disc (words : List GroupWordNode) {x : Input D} {r : Record} {t : PlusClosedText X Cp r}
    (ho : plusFoldText X S x = some ⟨r, t⟩) (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE)
    (dflt : 𝐃𝐟) (honeD : PlusOneStart X (𝐰) (𝐜𝐃)) (lm : ℕ × ℕ → ℕ × ℕ)
    (hsim : ∀ y yT, plusAdm X B y yT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) yT y lm (Record.labRun 𝐂 𝐊 r))
    (hvar : ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ plusKappaRel X B vD v)
    (hcodes : ∀ zT : plusTextTupleOf t.hE, plusLiftedTable (𝐰) t.hE zT ≠ 0 → ∀ vD vT, plusKappaRel X B vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT)
    (f : ℕ → ℕ) {jD i : ℕ} (hw : PlusTurnWit X t tD lm jD (f jD)) (hi : plusTurnTau X B f jD = some i)
    {z : PlusTextTuple X r t} (hl : plusLiftedTable (runWs X Cp r) t.hE z ≠ 0) :
    hidR X (plusHidR X x₀) r t z i = plusTextHidOf (runWs X Cp r) tD.hE (B.tuple z) jD := by
  obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
  have hz := plusLiftedTable_support_inv _ t.hE words z hl
  have hTM := plusTurnMap_wit X S hout t tD B words dflt honeD lm hsim hvar hcodes f
  have hok : i % 2 = 0 → PlusHidTurnOK X Cp r (i / 2) := by
    intro _
    rw [plusTurnTau_of_wit X B lm f hw, Option.some.injEq] at hi
    subst hi
    obtain ⟨-, -, -, -, -, -, -, -, hok, -⟩ := hw
    rwa [show 2 * f jD / 2 = f jD by omega]
  rw [hidR_plusHidR_eq X S x₀ hout t words hz hok, hTM.name z hl jD i hw hi]

/-! ## The program of the pair indices -/

variable (fP : Program (Input D × ℕ) ℕ (𝐈𝐂) NB)

/-- **The program of the pair indices at the turn coordinates**: twice the turn index printed by `fP`. -/
def plusTurnTauP : Program (Input D × ℕ) ℕ (𝐈𝐂) NB := addP fP fP

omit [Nonempty (Fin q)] in
@[simp] theorem plusTurnTauP_run (y : Input D × ℕ) : (plusTurnTauP fP).run y = 2 * fP.run y := by
  simp only [plusTurnTauP, addP_run]
  omega

/-- **The program prints the pair index of every witnessed coordinate**, at the turn indices printed by `fP` at the
input `x`. -/
theorem plusTurnTauP_eq {x : Input D} {r : Record} {t : PlusClosedText X Cp r} {tD : PlusDiscText X Cp r}
    (B : PlusTextBridge t.hE tD.hE) (lm : ℕ × ℕ → ℕ × ℕ) {jD : ℕ}
    (hw : PlusTurnWit X t tD lm jD (fP.run (x, jD))) {i : ℕ}
    (hi : plusTurnTau X B (fun j => fP.run (x, j)) jD = some i) : (plusTurnTauP fP).run (x, jD) = i := by
  rw [plusTurnTau_of_wit X B lm (fun j => fP.run (x, j)) hw, Option.some.injEq] at hi
  rw [plusTurnTauP_run, ← hi]

/-- **The program of the names of the root at the pair index of a query prints the names of the disc of the root at
every witnessed coordinate** (`plusHidTauP` at `plusTurnTauP fP`; Lemma 14.36, Lemma 14.55 (b)), on the support of the
table of `t`. -/
theorem plusHidTauP_wit (words : List GroupWordNode) {x : Input D} {r : Record} {t : PlusClosedText X Cp r}
    (ho : plusFoldText X S x = some ⟨r, t⟩) (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE)
    (dflt : 𝐃𝐟) (honeD : PlusOneStart X (𝐰) (𝐜𝐃)) (lm : ℕ × ℕ → ℕ × ℕ)
    (hsim : ∀ y yT, plusAdm X B y yT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) yT y lm (Record.labRun 𝐂 𝐊 r))
    (hvar : ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ plusKappaRel X B vD v)
    (hcodes : ∀ zT : plusTextTupleOf t.hE, plusLiftedTable (𝐰) t.hE zT ≠ 0 → ∀ vD vT, plusKappaRel X B vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT)
    {jD : ℕ} (hw : PlusTurnWit X t tD lm jD (fP.run (x, jD)))
    {z : PlusTextTuple X r t} (hl : plusLiftedTable (runWs X Cp r) t.hE z ≠ 0) :
    (plusHidTauP X S x₀ (plusTurnTauP fP)).run ((x, jD), List.ofFn z) =
      plusTextHidOf (runWs X Cp r) tD.hE (B.tuple z) jD := by
  have hz := plusLiftedTable_support_inv _ t.hE words z hl
  obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
  refine plusHidTauP_eq X S x₀ (plusTurnTauP fP) words ho B
    (plusTurnMap_wit X S hout t tD B words dflt honeD lm hsim hvar hcodes (fun j => fP.run (x, j)))
    (fun j hj i hi => plusTurnTauP_eq X fP B lm hj hi) (fun j hj i hi _ => ?_) hz hl hw
  rw [plusTurnTau_of_wit X B lm _ hj, Option.some.injEq] at hi
  subst hi
  obtain ⟨-, -, -, -, -, -, -, -, hok, -⟩ := hj
  rwa [show 2 * fP.run (x, j) / 2 = fP.run (x, j) by omega]

end SymPlGH.Paper.Section14Record
