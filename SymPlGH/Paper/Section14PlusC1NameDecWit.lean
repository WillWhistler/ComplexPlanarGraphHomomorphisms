module

public import SymPlGH.Paper.Section14PlusHidTurnWitOnName
public import SymPlGH.Paper.Section14PlusC1Q1NameChain
public import SymPlGH.Paper.Section14PlusC1LabNames
public import SymPlGH.Paper.Section14PlusC1PresProg

/-!
# The name decoded at a witnessed turn is the name of the disc of the root (Lemma 14.36, Lemma 14.47)

At a coordinate `jD` of the closed text of the disc of the root witnessed on a set `Z` of tuples of `T` by a letter
(`PlusTurnWitOnN`) whose turn index `f jD` of `T` is carried by the letter `0` of a labelled leaf `Y` at an occurrence
`xo` listed in the key with names, the name decoded from the label of the key (`c1Q1NameDec`) at a tuple of `Z` is the
name of the disc at `jD` at the tuple carried by the bridge (`c1Q1NameDec_witOnN`): no name from the search is read.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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
/-- The diagram of the record. -/
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r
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
/-- The typed datum. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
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
/-- The slot width. -/
local notation "𝐬𝐰" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The number of the label codes. -/
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
/-- The flattened term of the disc of a closed text of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
/-- The matchings of the steps of the chains of the expansion in the disc. -/
local notation "𝐒𝐢𝐦" => LetterStepSimOnS (𝐓𝐋𝐔) (textLabelCode (𝐃)) (plusAct X (routeTyping X) (concExtra X))
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1

set_option maxHeartbeats 8000000 in
/-- **The name decoded at a witnessed turn is the name of the disc of the root there** (Lemma 14.47, Lemma 14.36):
under the hypotheses of `plusTurnName_witOnN` at the coordinate `jD` witnessed on `Z` at the turn index `f jD` of `T`,
carried by the letter `0` of the labelled leaf `Y` at the occurrence `xo` at the place `k` of `q1`, and those of
`c1Q1NameDec_plusPairLab`, at every tuple `zT` of `Z` the name decoded from the label of the key at `zT` is the name
of the disc at `jD` at `B.tuple zT`. -/
theorem c1Q1NameDec_witOnN {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE)
    (words : List GroupWordNode) (dflt : 𝐃𝐟) (honeD : PlusOneStart X (𝐰) (𝐜𝐃)) (lm : ℕ × ℕ → ℕ × ℕ)
    (Z : plusTextTupleOf t.hE → Prop) (hZ : ∀ zT, Z zT → plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hsim : ∀ zT, Z zT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) (List.ofFn (plusCodes (𝐰) t.hE zT))
      (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) lm (Record.labRun 𝐂 𝐊 r))
    (hvar : ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ plusKappaRel X B vD v)
    (hcodes : ∀ zT, Z zT → ∀ vD vT, plusKappaRel X B vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT)
    (f : ℕ → ℕ) {jD : ℕ} (hw : PlusTurnWitOnN X t tD Z lm jD (f jD))
    {Y : ℕ} (hYn : Y < (𝐃𝐠).nNodes) (hY : (𝐃𝐠).progNode Y = .leaf)
    (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y) {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y)
    (hmT : f jD < (𝐰𝐜).length) (hcarT : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0, f jD) ∈ (𝐓𝐬))
    {zT : plusTextTupleOf t.hE} (hz : Z zT)
    {r₁ r₂ r' K M : ℕ} (hK : 𝐬𝐰 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) (ti js : List ℕ) {k v : ℕ}
    (hk : q1[k]? = some ((Y, xo), v)) (hv : Record.startVar 𝐂 𝐊 r Y = v)
    (hKl : (c1Q1Atoms X q1).length ≤ K)
    (hMl : (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length ≤ M)
    (hidt : PlusTextTuple X r t → ℕ → Fin 𝐭𝐥) (hodd : hidt zT (2 * v + 1) = plusRootAtom X r t zT v)
    (s : (𝐓𝐃).sorts)
    (hs : ∀ b, ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD v 0) .unit = .reader b → (𝐓𝐃).letterSort b = s) :
    c1Q1NameDec X r₁ r₂ (c1Q1Atoms X q1).length (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length k
        ((ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length + k) s
        (plusPairLab X r t.hE words hK hM h12 hidt (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)) zT) =
      plusTextHidOf (𝐰) tD.hE (B.tuple zT) jD := by
  rw [c1Q1NameDec_plusPairLab X r t words S h dflt hYn hY hlab hxo hmT hcarT (hZ zT hz) hK hM h12 q1 ti js hk hv hKl
    hMl hidt hodd s hs]
  exact (plusTurnName_witOnN X S h t tD B words dflt honeD lm Z hZ hsim hvar hcodes f hw
    (plusTurnTau_of_witOnN X B Z lm f hw) hz).symm

set_option maxHeartbeats 8000000 in
/-- **The names read off the label of the key of an entry of Rule 1 at its listed turns are the names of the disc of
the root** (Lemma 14.47, Lemma 14.36, the clause of the names of the facts of the programs of Rule 1): for the names
`c1NameF` read off a local label with the kept hidden readers `hL` (local coordinates after `o`), the sorts `sL`, and
the key `c1KeyT (c1Q1Atoms q1) ti (js ++ q1.map Prod.snd)`, when at every listed turn `m` the local coordinate of the
turn coordinate `wc[m]` is kept, at the place `i` of `hL`, the place `i` of `q1` is the occurrence of a labelled leaf
whose letter `0` carries the turn index `f (wc[m])` of `T` with the sort `sL[i]` at its start, and `wc[m]` is witnessed
on `Z` at that turn index: at every tuple of `Z` the name read off the label at `wc[m]` is the name of the disc there at
the tuple carried by the bridge. -/
theorem c1NameF_witOnN {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE)
    (words : List GroupWordNode) (dflt : 𝐃𝐟) (honeD : PlusOneStart X (𝐰) (𝐜𝐃)) (lm : ℕ × ℕ → ℕ × ℕ)
    (Z : plusTextTupleOf t.hE → Prop) (hZ : ∀ zT, Z zT → plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hsim : ∀ zT, Z zT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) (List.ofFn (plusCodes (𝐰) t.hE zT))
      (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) lm (Record.labRun 𝐂 𝐊 r))
    (hvar : ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ plusKappaRel X B vD v)
    (hcodes : ∀ zT, Z zT → ∀ vD vT, plusKappaRel X B vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT)
    (f : ℕ → ℕ) {r₁ r₂ r' K M : ℕ} (hK : 𝐬𝐰 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) (ti js : List ℕ)
    (hKl : (c1Q1Atoms X q1).length ≤ K)
    (hMl : (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length ≤ M)
    (hid : (r : Record) → (t : PlusClosedText X Cp r) → PlusTextTuple X r t → ℕ → Fin 𝐭𝐥)
    (wc ms hL : List ℕ) (sL : List (𝐓𝐃).sorts) (s₀ : (𝐓𝐃).sorts) (o : ℕ)
    (hQ : ∀ m ∈ ms, wc.getD m 0 - 1 - o ∈ hL ∧
      ∃ (Y : ℕ) (xo : Occ) (v : ℕ), q1[hL.idxOf (wc.getD m 0 - 1 - o)]? = some ((Y, xo), v) ∧
        Record.startVar 𝐂 𝐊 r Y = v ∧ Y < (𝐃𝐠).nNodes ∧ (𝐃𝐠).progNode Y = .leaf ∧
        Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y ∧ xo ∈ (𝐃𝐠).path Y ∧
        f (wc.getD m 0) < (𝐰𝐜).length ∧
        (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0, f (wc.getD m 0)) ∈ (𝐓𝐬) ∧
        (∀ b, ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD v 0) .unit = .reader b →
          (𝐓𝐃).letterSort b = sL.getD (hL.idxOf (wc.getD m 0 - 1 - o)) s₀) ∧
        PlusTurnWitOnN X t tD Z lm (wc.getD m 0) (f (wc.getD m 0)))
    {zT : plusTextTupleOf t.hE} (hz : Z zT) {m : ℕ} (hm : m ∈ ms) :
    c1NameF X r₁ r₂ (c1Q1Atoms X q1).length (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length
        ((ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length) hL sL s₀ o
        (plusPairLab X r t.hE words hK hM h12 (hidR X hid r t) (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd))
          zT) (wc.getD m 0) =
      plusTextHidOf (𝐰) tD.hE (B.tuple zT) (wc.getD m 0) := by
  obtain ⟨hkL, Y, xo, v, hk, hv, hYn, hY, hlab, hxo, hmT, hcarT, hs, hw⟩ := hQ m hm
  unfold c1NameF c1NameDecW
  rw [ite_eq_left_of_eq_true _ _ (eq_true hkL)]
  exact c1Q1NameDec_witOnN X S h t tD B words dflt honeD lm Z hZ hsim hvar hcodes f hw hYn hY hlab hxo hmT hcarT hz
    hK hM h12 q1 ti js hk hv hKl hMl (hidR X hid r t) (hidR_var X hid r t zT v) _ hs

end SymPlGH.Paper.Section14Record
