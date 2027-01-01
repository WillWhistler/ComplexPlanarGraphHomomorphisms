module

public import SymPlGH.Paper.Section14PlusLeafDescentKeyBend
public import SymPlGH.Paper.Section14PlusHidTurnWitOnName
public import SymPlGH.Paper.Section14PlusC1EntryFacts

/-!
# The names at the hidden front readers of a wrap of a band, read off the labels (Lemma 14.36, Lemma 14.47)

A hidden reader at a front variable of the key of a wrap of a band carries the name of the disc of the root at a turn
coordinate witnessed by a letter `ℓT` of a cup of the text. From the input and the letter, the entry of the labelled
leaf of the letter with the variable at the start of its run (`c1Q1DescP`) is computed (`wrapQ1DescP`,
`wrapQ1DescP_run`, `c1Q1DescP_spec_bend`); the decoder of the names reads the name of the expansion
at twice the turn index of `ℓT` there (`c1Q1NameDec_descP_plusPairLab`); this name is the prescribed label of the root
at the reader, at every tuple of the disc naming the same labels as the image of the tuple of the text
(`plusRootPres_wrapQ1`), so the number at the reader is its slot (`plusPresNum_wrapQ1`, `plusSeamFrZ_wrapQ1`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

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
/-- The readers of the variables of the text. -/
local notation "𝐯𝐬" => varLetters (𝐜𝐭) 0 0
/-- The defaults of the starts of the layout. -/
local notation "𝐃𝐟" => (s : Fin (plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).starts) →
    Fin (((𝐃).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).code s))
/-- The lists of the leaves at a text tuple. -/
local notation "𝐋𝐯" => Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
  (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
/-- The fixed slots. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The slot width. -/
local notation "𝐬𝐰" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The number of the label codes. -/
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
/-- The global slots. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The fixed slot of a global slot. -/
local notation "𝐬𝐟" => (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ
/-- The number of the fixed slots. -/
local notation "𝐧𝐒" => (discSlotsL (Sl := 𝐒𝐥)).length
/-- The permutations of the global slots. -/
local notation "𝐋𝐇" => listHom (concHτ X).act (concHτ X).mul

/-- The flattened term of the disc of a closed text of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
/-- The turn coordinates of the closed text of the disc. -/
local notation "𝐰𝐜𝐃" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐃)
/-- The matchings of the steps of the chains of the expansion in the disc. -/
local notation "𝐒𝐢𝐦" => LetterStepSimOnS (𝐓𝐋𝐔) (textLabelCode (𝐃)) (plusAct X (routeTyping X) (concExtra X))
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1

/-! ## The names of a closed text depend on the labels named -/

/-- **The names of the runs of a closed text at two tuples naming the same labels agree.** -/
theorem plusHidOn_congr_lab (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (tc : ClosedTextOn X ws c) {z z' : tc.Tuple} (hzz : plusLab ws tc.hE z = plusLab ws tc.hE z') (j : ℕ) :
    plusHidOn X r₀ tc z j = plusHidOn X r₀ tc z' j := by
  have hc : plusCodes ws tc.hE z = plusCodes ws tc.hE z' := by
    unfold plusCodes
    rw [hzz]
  unfold plusHidOn plusHiddenName plusDiscTurns
  simp only [hc]

variable (S : Section14Concrete X Cp)

/-! ## The entries of the leaves of the letters, as programs -/

/-- **The entry of the labelled leaf of the letter printed by `wlP`, as a program**: the entry program `c1Q1DescP`
at the input and the letter. -/
def wrapQ1DescP {α : Type} {eα : BitEncoding α}
    (wlP : Program (Input D × α) (ℕ × ℕ) (prodBitEncoding (InputBits D) eα) (prodBitEncoding NB NB)) :
    Program (Input D × α) ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ) (prodBitEncoding (InputBits D) eα)
      (prodBitEncoding OccB NB) :=
  (c1Q1DescP X S).comp ((projectFirst (InputBits D) eα).fanout wlP)

theorem wrapQ1DescP_run {α : Type} {eα : BitEncoding α}
    (wlP : Program (Input D × α) (ℕ × ℕ) (prodBitEncoding (InputBits D) eα) (prodBitEncoding NB NB))
    (x : Input D) (a : α) :
    (wrapQ1DescP X S wlP).run (x, a) = (c1Q1DescP X S).run (x, wlP.run (x, a)) := by
  simp only [wrapQ1DescP, Program.comp_run, Program.fanout_run, projectFirst_run]

variable (r : Record) (t : PlusClosedText X Cp r) (words : List GroupWordNode)

set_option maxHeartbeats 8000000 in
/-- **The name at the turn of a letter of a cup or a cap, read off the label at its entry** (Lemma 14.47, Lemma
14.36): when the place `k` of `q1` is the entry `c1Q1DescP` of a letter `ℓ` of a cup or a cap of the text carrying the turn index `m`, the
name decoded from the label is the name of the expansion at the pair index `2 m`. -/
theorem c1Q1NameDec_descP_plusPairLab {x : Input D} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (dflt : 𝐃𝐟) {ℓ : ℕ × ℕ} {w : ℕ} {b : Bool} {a : Letter} {e₀ : _} (hcup : (ℓ.1, e₀) ∈ leavesFrom (𝐜𝐭) 0)
    (hb₀ : e₀ = .cup (w, b) ∨ e₀ = .cap (w, b)) (hwn : w < (𝐂).n0 r.program) (ha : (portWordAt (𝐰) (w, b))[ℓ.2]? = some a) (hcol : (𝐂).isColour a = false)
    {m : ℕ} (hm : m < (𝐰𝐜).length) (hcar : (ℓ, m) ∈ (𝐓𝐬))
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {r₁ r₂ r' K M : ℕ} (hK : 𝐬𝐰 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) (ti js : List ℕ) {k : ℕ}
    (hk : q1[k]? = some ((c1Q1DescP X S).run (x, ℓ)))
    (hKl : (c1Q1Atoms X q1).length ≤ K)
    (hMl : (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length ≤ M)
    (hidt : PlusTextTuple X r t → ℕ → Fin 𝐭𝐥)
    (hodd : hidt z (2 * ((c1Q1DescP X S).run (x, ℓ)).2 + 1) = plusRootAtom X r t z ((c1Q1DescP X S).run (x, ℓ)).2)
    (s : (𝐓𝐃).sorts)
    (hs : ∀ b', ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD ((c1Q1DescP X S).run (x, ℓ)).2 0) .unit =
      .reader b' → (𝐓𝐃).letterSort b' = s) :
    c1Q1NameDec X r₁ r₂ (c1Q1Atoms X q1).length (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length k
        ((ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length + k) s
        (plusPairLab X r t.hE words hK hM h12 hidt (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)) z) =
      plusPairName (𝐰) t.hE z (2 * m) := by
  obtain ⟨hn, hY, hlab, hx, hv, hbl⟩ := c1Q1DescP_spec_bend X S h hcup hb₀ hwn ha hcol
  generalize (c1Q1DescP X S).run (x, ℓ) = d at hn hY hlab hx hv hbl hk hodd hs
  obtain ⟨⟨Y, xo⟩, v⟩ := d
  rw [← hbl] at hcar
  exact c1Q1NameDec_plusPairLab X r t words S h dflt hn hY hlab hx hm hcar hz hK hM h12 q1 ti js hk hv hKl hMl
    hidt hodd s hs

/-! ## The prescribed labels at the hidden front readers -/

set_option maxHeartbeats 8000000 in
/-- **The prescribed label of the root at a hidden reader carrying a witnessed name** (Lemma 14.36, Lemma 14.47):
under the hypotheses of `plusTurnName_witOnN`, when the coordinate `jD` is witnessed on `Z` at the turn index `mT` of
the text and the reader `v` of the disc, off its variables, carries the name of `jD`, at every tuple `zD` of the disc
naming the labels of the image of a tuple `zT` of `Z`, the prescribed label at `v` is the name of the expansion at the
pair index `2 mT` at `zT`. -/
theorem plusRootPres_wrapQ1 {x : Input D} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE) (dflt : 𝐃𝐟) (honeD : PlusOneStart X (𝐰) (𝐜𝐃))
    (lm : ℕ × ℕ → ℕ × ℕ) (Z : plusTextTupleOf t.hE → Prop)
    (hZ : ∀ zT, Z zT → plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hsim : ∀ zT, Z zT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) (List.ofFn (plusCodes (𝐰) t.hE zT))
      (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) lm (Record.labRun 𝐂 𝐊 r))
    (hvar : ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ plusKappaRel X B vD v)
    (hcodes : ∀ zT, Z zT → ∀ vD vT, plusKappaRel X B vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT)
    {jD mT : ℕ} (hw : PlusTurnWitOnN X t tD Z lm jD mT)
    {v : ℕ} (hvps : v ∉ tD.ps) (hvr : ∃ y, (𝐓𝐋𝐔).kindAt 1 tD.E v = .reader y)
    (hhid : ∀ z : tD.toOn.Tuple, plusHidOn X r tD.toOn z v = plusHidOn X r tD.toOn z jD)
    {zT : plusTextTupleOf t.hE} (hzT : Z zT) {zD : plusTextTupleOf tD.hE}
    (hzD : plusLab (𝐰) tD.hE zD = plusLab (𝐰) tD.hE (B.tuple zT)) :
    plusRootPres (𝐰) tD.hE (plusHidOn X r tD.toOn) zD v = some (plusPairName (𝐰) t.hE zT (2 * mT)) := by
  obtain ⟨y, hy⟩ := hvr
  have hn : ¬ ∃ j : Fin tD.ps.length, tD.ps.get j = v := by
    rintro ⟨j, hj⟩
    exact hvps (hj ▸ List.get_mem tD.ps j)
  have e1 : plusRootPres (𝐰) tD.hE (plusHidOn X r tD.toOn) zD v = some (plusHidOn X r tD.toOn zD v) :=
    plusRootPres_hidden (plusHidOn X r tD.toOn) zD hn hy
  rw [e1, hhid zD,
    plusHidOn_congr_lab X r tD.toOn (z := zD) (z' := B.tuple zT) hzD jD]
  have hi : plusTurnTau X B (fun _ => mT) jD = some (2 * mT) := plusTurnTau_of_witOnN X B Z lm (fun _ => mT) hw
  exact congrArg some (plusTurnName_witOnN X S h t tD B words dflt honeD lm Z hZ hsim hvar hcodes (fun _ => mT) hw hi
    hzT)

set_option maxHeartbeats 8000000 in
/-- **The number at a hidden reader carrying a witnessed name is the slot of the name decoded at the entry of the
letter** (Lemma 14.36, Lemma 14.47): under the hypotheses of `plusRootPres_wrapQ1` and of
`c1Q1NameDec_descP_plusPairLab` at the letter `ℓT` of a cup carrying the turn index `mT`, at every tuple `zD` of the
disc naming the labels of the image of `zT`, the number at the reader `v` is the slot of the decoded name. -/
theorem plusPresNum_wrapQ1 {x : Input D} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE) (dflt : 𝐃𝐟) (honeD : PlusOneStart X (𝐰) (𝐜𝐃))
    (lm : ℕ × ℕ → ℕ × ℕ) (Z : plusTextTupleOf t.hE → Prop)
    (hZ : ∀ zT, Z zT → plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hsim : ∀ zT, Z zT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) (List.ofFn (plusCodes (𝐰) t.hE zT))
      (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) lm (Record.labRun 𝐂 𝐊 r))
    (hvar : ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ plusKappaRel X B vD v)
    (hcodes : ∀ zT, Z zT → ∀ vD vT, plusKappaRel X B vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT)
    {jD mT : ℕ} (hw : PlusTurnWitOnN X t tD Z lm jD mT)
    {v : ℕ} (hvps : v ∉ tD.ps) (hvr : ∃ y, (𝐓𝐋𝐔).kindAt 1 tD.E v = .reader y)
    (hhid : ∀ z : tD.toOn.Tuple, plusHidOn X r tD.toOn z v = plusHidOn X r tD.toOn z jD)
    {ℓT : ℕ × ℕ} {w : ℕ} {b : Bool} {a : Letter} (hcup : (ℓT.1, CExpr.cup (w, b)) ∈ leavesFrom (𝐜𝐭) 0)
    (hwn : w < (𝐂).n0 r.program) (ha : (portWordAt (𝐰) (w, b))[ℓT.2]? = some a) (hcol : (𝐂).isColour a = false)
    (hm : mT < (𝐰𝐜).length) (hcar : (ℓT, mT) ∈ (𝐓𝐬))
    {zT : plusTextTupleOf t.hE} (hzT : Z zT) {zD : plusTextTupleOf tD.hE}
    (hzD : plusLab (𝐰) tD.hE zD = plusLab (𝐰) tD.hE (B.tuple zT))
    {r₁ r₂ r' K M : ℕ} (hK : 𝐬𝐰 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) (ti js : List ℕ) {k : ℕ}
    (hk : q1[k]? = some ((c1Q1DescP X S).run (x, ℓT)))
    (hKl : (c1Q1Atoms X q1).length ≤ K)
    (hMl : (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length ≤ M)
    (hidt : PlusTextTuple X r t → ℕ → Fin 𝐭𝐥)
    (hodd : hidt zT (2 * ((c1Q1DescP X S).run (x, ℓT)).2 + 1) =
      plusRootAtom X r t zT ((c1Q1DescP X S).run (x, ℓT)).2)
    (s : (𝐓𝐃).sorts)
    (hs : ∀ b', ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD ((c1Q1DescP X S).run (x, ℓT)).2 0) .unit =
      .reader b' → (𝐓𝐃).letterSort b' = s)
    (c : Fin (plusRD X (routeTyping X) (concExtra X)).letters) :
    plusPresNum (𝐰) tD.hE (plusHidOn X r tD.toOn) zD v c =
      decSlot (plusRD_readerCount_pos X (routeTyping X) (concExtra X)) c
        (c1Q1NameDec X r₁ r₂ (c1Q1Atoms X q1).length (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length k
          ((ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length + k) s
          (plusPairLab X r t.hE words hK hM h12 hidt (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)) zT)) := by
  rw [c1Q1NameDec_descP_plusPairLab X S r t words h dflt hcup (Or.inl rfl) hwn ha hcol hm hcar (hZ zT hzT) hK hM h12 q1 ti js hk
    hKl hMl hidt hodd s hs]
  unfold plusPresNum
  rw [plusRootPres_wrapQ1 X S r t words h tD B dflt honeD lm Z hZ hsim hvar hcodes hw hvps hvr hhid hzT hzD]
  rfl

end SymPlGH.Paper.Section14Record
