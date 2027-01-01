module

public import SymPlGH.Paper.Section14PlusC1NameDecWit
public import SymPlGH.Paper.Section14PlusLeafDescentKeyBend

/-!
# The numbers of the front of a key of Rule 1 at its legs, read off its label (Lemma 14.36, Lemma 14.47)

The legs of the front of a key of Rule 1 stand at readers of the caps of the enclosing pairings, off the variables of
the text. The numbers of the front read off a local label at the leg at the position `m` (`c1NumOfQ`) are the slots
of the name decoded (`c1Q1NameDec`) at the place `k_m` of the occurrences listed in the key, with the sort `s_m` of the
start, both carried per leg in leg order. At a leg whose coordinate is witnessed at the turn index of `T` carried by the
letter `0` of the labelled leaf at that place, they are the numbers of the front at the tuple of the disc carried by the
bridge (`c1NumOfQ_witOnN`).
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

/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a

/-- **The numbers of the front read off a local label at the legs**: at the leg at the position `m` (the place
`legPos.idxOf m` among the legs) the slot of every letter named by the name decoded at the place `k_m` of the
occurrences of the key with the sort `s_m`, `(k_m, s_m)` the entry of `ks` at the place of the leg; the names of the key
with `nA` atoms and `nN` names, the codes at the starts from the place `P1`. -/
def c1NumOfQ (r₁ r₂ nA nN P1 : ℕ) (legPos : List ℕ) (ks : List (ℕ × (𝐓𝐃).sorts)) (s₀ : (𝐓𝐃).sorts) {r' : ℕ}
    (l : Fin r') (m : ℕ) (a : Fin (plusRD X (routeTyping X) (concExtra X)).letters) : Fin ((𝐫𝐝) a) :=
  decSlot (plusRD_readerCount_pos X (routeTyping X) (concExtra X)) a
    (c1Q1NameDec X r₁ r₂ nA nN (ks.getD (legPos.idxOf m) (0, s₀)).1 (P1 + (ks.getD (legPos.idxOf m) (0, s₀)).1)
      (ks.getD (legPos.idxOf m) (0, s₀)).2 l)

set_option maxHeartbeats 8000000 in
/-- **The numbers of the front at the legs of a key of Rule 1 are read off its label** (Lemma 14.36, Lemma 14.47,
the clause of the numbers of the facts of the programs of Rule 1): when at the leg at the position `m` the coordinate
`fv[m]` is a reader off the variables of the disc, witnessed on `Z` at the turn index `f (fv[m])` of `T` carried by
the letter `0` of the labelled leaf `Y` at the occurrence `xo` at the place `k_m` of `q1`, with the sort `s_m` at its
start, at every tuple of `Z` the numbers of the front at the tuple of the disc carried by the bridge at the leg are the
numbers read off the label of the key (`c1NumOfQ`). -/
theorem c1NumOfQ_witOnN {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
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
    (fv legPos : List ℕ) (ks : List (ℕ × (𝐓𝐃).sorts)) (s₀ : (𝐓𝐃).sorts)
    (hQ : ∀ m ∈ legPos, fv.getD m 0 ∉ tD.ps ∧ (∃ y, (𝐓𝐋𝐔).kindAt 1 tD.E (fv.getD m 0) = .reader y) ∧
      ∃ (Y : ℕ) (xo : Occ) (v : ℕ), q1[(ks.getD (legPos.idxOf m) (0, s₀)).1]? = some ((Y, xo), v) ∧
        Record.startVar 𝐂 𝐊 r Y = v ∧ Y < (𝐃𝐠).nNodes ∧ (𝐃𝐠).progNode Y = .leaf ∧
        Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y ∧ xo ∈ (𝐃𝐠).path Y ∧
        f (fv.getD m 0) < (𝐰𝐜).length ∧
        (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0, f (fv.getD m 0)) ∈ (𝐓𝐬) ∧
        (∀ b, ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD v 0) .unit = .reader b →
          (𝐓𝐃).letterSort b = (ks.getD (legPos.idxOf m) (0, s₀)).2) ∧
        PlusTurnWitOnN X t tD Z lm (fv.getD m 0) (f (fv.getD m 0)))
    {zT : plusTextTupleOf t.hE} (hz : Z zT) {m : ℕ} (hm : m ∈ legPos) :
    (fun a => plusPresNum (𝐰) tD.hE (plusTextHidOf (𝐰) tD.hE) (B.tuple zT) (fv.getD m 0) a) =
      c1NumOfQ X r₁ r₂ (c1Q1Atoms X q1).length (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length
        ((ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length) legPos ks s₀
        (plusPairLab X r t.hE words hK hM h12 (hidR X hid r t) (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd))
          zT) m := by
  obtain ⟨hvps, ⟨y, hy⟩, Y, xo, v, hk, hv, hYn, hY, hlab, hxo, hmT, hcarT, hs, hw⟩ := hQ m hm
  funext a
  have hn : ¬ ∃ j : Fin tD.ps.length, tD.ps.get j = fv.getD m 0 := by
    rintro ⟨j, hj⟩
    exact hvps (hj ▸ List.get_mem tD.ps j)
  unfold plusPresNum c1NumOfQ
  rw [plusRootPres_hidden (plusTextHidOf (𝐰) tD.hE) (B.tuple zT) hn hy,
    ← c1Q1NameDec_witOnN X S h t tD B words dflt honeD lm Z hZ hsim hvar hcodes f hw hYn hY hlab hxo hmT hcarT hz
      hK hM h12 q1 ti js hk hv hKl hMl (hidR X hid r t) (hidR_var X hid r t zT v) _ hs]
  rfl

set_option maxHeartbeats 8000000 in
/-- **The numbers of the front at the legs of a key of Rule 1 are read off its label, at the entries of the letters of
the caps and cups of the legs** (`c1NumOfQ_witOnN` at the entries `c1Q1DescP` of the letters): when at the leg at the
position `m` the coordinate `fv[m]` is a reader off the variables of the disc, witnessed on `Z` at the turn index
`f (fv[m])` of `T` carried by the letter `ℓ` of a cup or cap of a port word of a node of the flattened program, off the
colours, and the place `k_m` of `q1` is the entry of `ℓ`, with the sort `s_m` at its start. -/
theorem c1NumOfQ_desc {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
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
    (fv legPos : List ℕ) (ks : List (ℕ × (𝐓𝐃).sorts)) (s₀ : (𝐓𝐃).sorts)
    (hQ : ∀ m ∈ legPos, fv.getD m 0 ∉ tD.ps ∧ (∃ y, (𝐓𝐋𝐔).kindAt 1 tD.E (fv.getD m 0) = .reader y) ∧
      ∃ (ℓ : ℕ × ℕ) (w : ℕ) (b : Bool) (a : Letter) (e₀ : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature),
        q1[(ks.getD (legPos.idxOf m) (0, s₀)).1]? = some ((c1Q1DescP X S).run (x, ℓ)) ∧
        (ℓ.1, e₀) ∈ leavesFrom (𝐜𝐭) 0 ∧ (e₀ = .cup (w, b) ∨ e₀ = .cap (w, b)) ∧ w < (𝐂).n0 r.program ∧
        (portWordAt (𝐰) (w, b))[ℓ.2]? = some a ∧ (𝐂).isColour a = false ∧
        f (fv.getD m 0) < (𝐰𝐜).length ∧ (ℓ, f (fv.getD m 0)) ∈ (𝐓𝐬) ∧
        (∀ b', ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD ((c1Q1DescP X S).run (x, ℓ)).2 0) .unit = .reader b' →
          (𝐓𝐃).letterSort b' = (ks.getD (legPos.idxOf m) (0, s₀)).2) ∧
        PlusTurnWitOnN X t tD Z lm (fv.getD m 0) (f (fv.getD m 0)))
    {zT : plusTextTupleOf t.hE} (hz : Z zT) {m : ℕ} (hm : m ∈ legPos) :
    (fun a => plusPresNum (𝐰) tD.hE (plusTextHidOf (𝐰) tD.hE) (B.tuple zT) (fv.getD m 0) a) =
      c1NumOfQ X r₁ r₂ (c1Q1Atoms X q1).length (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length
        ((ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length) legPos ks s₀
        (plusPairLab X r t.hE words hK hM h12 (hidR X hid r t) (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd))
          zT) m := by
  refine c1NumOfQ_witOnN X S h t tD B words dflt honeD lm Z hZ hsim hvar hcodes f hK hM h12 q1 ti js hKl hMl hid fv
    legPos ks s₀ (fun m' hm' => ?_) hz hm
  obtain ⟨hvps, hy, ℓ, w, b, a, e₀, hk, hcup, hb₀, hwn, ha, hcol, hmT, hcar, hs, hw⟩ := hQ m' hm'
  obtain ⟨hYn, hY, hlab, hxo, hv, hbl⟩ := c1Q1DescP_spec_bend X S h hcup hb₀ hwn ha hcol
  have hcar' : (blockLetter (𝐰) ((c1Q1DescP X S).run (x, ℓ)).1.1
      (Record.occOf 𝐂 𝐊 r ((c1Q1DescP X S).run (x, ℓ)).1.2) 0, f (fv.getD m' 0)) ∈ (𝐓𝐬) := by
    rw [hbl]; exact hcar
  exact ⟨hvps, hy, _, _, _, hk, hv, hYn, hY, hlab, hxo, hmT, hcar', hs, hw⟩

set_option maxHeartbeats 8000000 in
/-- **The names read off the label of the key of an entry of Rule 1 at its listed turns, at the entries of the letters
of the cups and caps of the turns** (`c1NameF_witOnN` at the entries `c1Q1DescP` of the letters). -/
theorem c1NameF_desc {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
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
      ∃ (ℓ : ℕ × ℕ) (w : ℕ) (b : Bool) (a : Letter) (e₀ : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature),
        q1[hL.idxOf (wc.getD m 0 - 1 - o)]? = some ((c1Q1DescP X S).run (x, ℓ)) ∧
        (ℓ.1, e₀) ∈ leavesFrom (𝐜𝐭) 0 ∧ (e₀ = .cup (w, b) ∨ e₀ = .cap (w, b)) ∧ w < (𝐂).n0 r.program ∧
        (portWordAt (𝐰) (w, b))[ℓ.2]? = some a ∧ (𝐂).isColour a = false ∧
        f (wc.getD m 0) < (𝐰𝐜).length ∧ (ℓ, f (wc.getD m 0)) ∈ (𝐓𝐬) ∧
        (∀ b', ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD ((c1Q1DescP X S).run (x, ℓ)).2 0) .unit = .reader b' →
          (𝐓𝐃).letterSort b' = sL.getD (hL.idxOf (wc.getD m 0 - 1 - o)) s₀) ∧
        PlusTurnWitOnN X t tD Z lm (wc.getD m 0) (f (wc.getD m 0)))
    {zT : plusTextTupleOf t.hE} (hz : Z zT) {m : ℕ} (hm : m ∈ ms) :
    c1NameF X r₁ r₂ (c1Q1Atoms X q1).length (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length
        ((ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length) hL sL s₀ o
        (plusPairLab X r t.hE words hK hM h12 (hidR X hid r t) (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd))
          zT) (wc.getD m 0) =
      plusTextHidOf (𝐰) tD.hE (B.tuple zT) (wc.getD m 0) := by
  refine c1NameF_witOnN X S h t tD B words dflt honeD lm Z hZ hsim hvar hcodes f hK hM h12 q1 ti js hKl hMl hid wc ms
    hL sL s₀ o (fun m' hm' => ?_) hz hm
  obtain ⟨hkL, ℓ, w, b, a, e₀, hk, hcup, hb₀, hwn, ha, hcol, hmT, hcar, hs, hw⟩ := hQ m' hm'
  obtain ⟨hYn, hY, hlab, hxo, hv, hbl⟩ := c1Q1DescP_spec_bend X S h hcup hb₀ hwn ha hcol
  have hcar' : (blockLetter (𝐰) ((c1Q1DescP X S).run (x, ℓ)).1.1
      (Record.occOf 𝐂 𝐊 r ((c1Q1DescP X S).run (x, ℓ)).1.2) 0, f (wc.getD m' 0)) ∈ (𝐓𝐬) := by
    rw [hbl]; exact hcar
  exact ⟨hkL, _, _, _, hk, hv, hYn, hY, hlab, hxo, hmT, hcar', hs, hw⟩

end SymPlGH.Paper.Section14Record
