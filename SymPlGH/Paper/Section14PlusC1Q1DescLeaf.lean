module

public import SymPlGH.Paper.Section14PlusC1Q1NameChain
public import SymPlGH.Paper.Section14PlusLeafDescent
public import SymPlGH.Paper.Section14PlusWrapAddress
public import SymPlGH.Paper.Section14PlusLeafSeedNames

/-!
# The hidden turns of an entry of Rule 1 at the labelled leaf of their letter (Lemma 14.47, Lemma 14.36)

A hidden turn of the local tensor of an entry of Rule 1 is carried, in the text of the expansion, by the letter `j` of
a cup `(q, b)` of a node `q` of the flattened program, at its own occurrence `⟨o, 0, 0, b⟩`. The descent along the
child slots (`leafDescOf`, `leafDesc_spec`) takes the node `q` at the position `j` and its own occurrence to a labelled
leaf `L` of the program, an occurrence of `L` on its path, and the letter `0` there, which is the same letter of the
text. The entry of the leaf with the variable at the start of its run (`c1Q1Desc`) is so read off `(q, o, b, j)`
without the labels, and the hypotheses of the decoder of the names (`c1Q1NameDec_plusPairLab`, `c1Q1NameDec_hidR`)
hold at it (`c1Q1Desc_spec`, `c1Q1NameDec_desc_plusPairLab`, `c1Q1NameDec_desc_hidR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CoreProg (wordLens)

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

/-! ## The entry of the leaf of a letter -/

/-- **The entry of the leaf of a letter, for a word program**: from the node `w` at the occurrence `x` and the position
`p`, the leaf reached by the descent (`leafDescOf`), the occurrence `x` with the slots of the descent, and the value of
`sv` at the leaf. -/
def c1Q1DescW (ws : WordProgram) (lens : List ℕ) (sv : ℕ → ℕ) (e : (ℕ × List (ℕ × ℕ) × ℕ) × ℕ) :
    (ℕ × List (ℕ × ℕ) × ℕ) × ℕ :=
  (((leafDescOf ws lens e.1.1 e.2).1, ((leafDescOf ws lens e.1.1 e.2).2.2 ++ e.1.2.1, e.1.2.2)),
    sv (leafDescOf ws lens e.1.1 e.2).1)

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
    Fin (((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).code s))
/-- The fixed slots. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The slot width. -/
local notation "𝐬𝐰" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The number of the label codes. -/
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))

variable (Cp) (r : Record)

/-- **The entry of the leaf of a letter of a record** (Lemma 14.47): the labelled leaf of the letter `p` of the node
`w` at the occurrence `x`, its occurrence reached by the descent, and the variable `startVar` at the start of its run. -/
def c1Q1Desc (e : (ℕ × List (ℕ × ℕ) × ℕ) × ℕ) : (ℕ × List (ℕ × ℕ) × ℕ) × ℕ :=
  c1Q1DescW (Record.tws 𝐂 𝐊 r) (wordLens (Record.tws 𝐂 𝐊 r)) (Record.startVar 𝐂 𝐊 r) e

variable {Cp}

/-- The own occurrence `⟨o, 0, 0, b⟩` of a cup as an occurrence of the model. -/
abbrev c1OwnOcc (o : ℕ) (b : Bool) : List (ℕ × ℕ) × ℕ := ([], encB ⟨o, 0, 0, b⟩)

variable (S : Section14Concrete X Cp)

set_option maxHeartbeats 4000000 in
/-- **The leaf entry of a letter of a cup carrying a turn** (Lemma 14.47): at a closed record of the run, for a cup
`(w, b)` of the text at the leaf `o` with `w` a node of the flattened program, a position `j` of its word whose letter is
no colour letter and a turn index `m` carried by the letter `j` of the own occurrence `⟨o, 0, 0, b⟩`, the entry
`c1Q1Desc` of `((w, own occurrence), j)` is an occurrence `(Y, xo)` of a labelled leaf on its path with the variable
`startVar Y` at the start, and the letter `0` of `Y` at `xo` carries the turn index `m`. -/
theorem c1Q1Desc_spec {x : Input D} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {o w j : ℕ} {b : Bool} (hleaf : (o, CExpr.cup (w, b)) ∈ leavesFrom (𝐜𝐭) 0) (hw : w < (𝐂).n0 r.program)
    (hj : j < ((𝐰).word w).length) (hcol : ∀ a, ((𝐰).word w)[j]? = some a → (𝐂).isColour a = false)
    {m : ℕ} (hcar : (blockLetter (𝐰) w ⟨o, 0, 0, b⟩ j, m) ∈ (𝐓𝐬)) :
    (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).1.1 < (𝐃𝐠).nNodes ∧
      (𝐃𝐠).progNode (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).1.1 = .leaf ∧
      Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).1.1 ∧
      (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).1.2 ∈ (𝐃𝐠).path (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).1.1 ∧
      Record.startVar 𝐂 𝐊 r (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).1.1 =
        (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).2 ∧
      (blockLetter (𝐰) (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).1.1
        (Record.occOf 𝐂 𝐊 r (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).1.2) 0, m) ∈ (𝐓𝐬) := by
  obtain ⟨hcl, -, -, -, -, hplus, -, -, -, -, -⟩ := S.pieces.outcome_spec h
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, (concreteCat X).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl hf ha r.program
  have hpw := closed_pathsWF htr hplus.covered hcl hplus.runs hflat
  have hL : 0 < Record.flen 𝐂 𝐊 r w := by unfold Record.flen; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  obtain ⟨-, hxp, hocc⟩ := bend_own_mem_path_closed htr hplus.covered hcl hplus.runs hflat (Or.inl rfl) hleaf hw hL
  obtain ⟨hn, hY, hlab, hx, -, hbl⟩ := leafDesc_spec hpw hw hj hxp hcol
  refine ⟨hn, hY, hlab, hx, rfl, ?_⟩
  have e : blockLetter (𝐰) (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).1.1
      (Record.occOf 𝐂 𝐊 r (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).1.2) 0 = blockLetter (𝐰) w ⟨o, 0, 0, b⟩ j := by
    exact hbl.trans (congrArg (fun B => blockLetter (𝐰) w B j) hocc)
  rw [e]
  exact hcar

variable (t : PlusClosedText X Cp r) (words : List GroupWordNode)

set_option maxHeartbeats 8000000 in
/-- **The name at a hidden turn carried by the letter of a cup, read off the label** (Lemma 14.47, Lemma 14.36): as
`c1Q1NameDec_plusPairLab`, when the place `k` of `q1` is the entry `c1Q1Desc` of the letter `j` of the cup `(w, b)` at
its own occurrence, carrying the turn index `m`: the name decoded from the label is the name at the pair index
`2 m`. -/
theorem c1Q1NameDec_desc_plusPairLab {x : Input D} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (dflt : 𝐃𝐟) {o w j : ℕ} {b : Bool} (hleaf : (o, CExpr.cup (w, b)) ∈ leavesFrom (𝐜𝐭) 0)
    (hw : w < (𝐂).n0 r.program) (hj : j < ((𝐰).word w).length)
    (hcol : ∀ a, ((𝐰).word w)[j]? = some a → (𝐂).isColour a = false)
    {m : ℕ} (hm : m < (𝐰𝐜).length) (hcar : (blockLetter (𝐰) w ⟨o, 0, 0, b⟩ j, m) ∈ (𝐓𝐬))
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {r₁ r₂ r' K M : ℕ} (hK : 𝐬𝐰 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) (ti js : List ℕ) {k : ℕ}
    (hk : q1[k]? = some (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)))
    (hKl : (c1Q1Atoms X q1).length ≤ K)
    (hMl : (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length ≤ M)
    (hidt : PlusTextTuple X r t → ℕ → Fin 𝐭𝐥)
    (hodd : hidt z (2 * (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).2 + 1) =
      plusRootAtom X r t z (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).2)
    (s : (𝐓𝐃).sorts)
    (hs : ∀ b', ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).2 0) .unit =
      .reader b' → (𝐓𝐃).letterSort b' = s) :
    c1Q1NameDec X r₁ r₂ (c1Q1Atoms X q1).length (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length k
        ((ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length + k) s
        (plusPairLab X r t.hE words hK hM h12 hidt (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)) z) =
      plusPairName (𝐰) t.hE z (2 * m) := by
  obtain ⟨hn, hY, hlab, hx, hv, hcarL⟩ := c1Q1Desc_spec X r S h hleaf hw hj hcol hcar
  exact c1Q1NameDec_plusPairLab X r t words S h dflt hn hY hlab hx hm hcarL hz hK hM h12 q1 ti js hk hv hKl hMl
    hidt hodd s hs

set_option maxHeartbeats 8000000 in
/-- **The name decoded at a hidden turn carried by the letter of a cup is the extended name from the search** at the
pair index `2 m` (`c1Q1NameDec_hidR` at the entry `c1Q1Desc`). -/
theorem c1Q1NameDec_desc_hidR {x : Input D} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (dflt : 𝐃𝐟) (y₀ : 𝐒𝐥) {o w j : ℕ} {b : Bool} (hleaf : (o, CExpr.cup (w, b)) ∈ leavesFrom (𝐜𝐭) 0)
    (hw : w < (𝐂).n0 r.program) (hj : j < ((𝐰).word w).length)
    (hcol : ∀ a, ((𝐰).word w)[j]? = some a → (𝐂).isColour a = false)
    {m : ℕ} (hm : m < (𝐰𝐜).length) (hcar : (blockLetter (𝐰) w ⟨o, 0, 0, b⟩ j, m) ∈ (𝐓𝐬))
    (hok : PlusHidTurnOK X Cp r m)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {r₁ r₂ r' K M : ℕ} (hK : 𝐬𝐰 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) (ti js : List ℕ) {k : ℕ}
    (hk : q1[k]? = some (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)))
    (hKl : (c1Q1Atoms X q1).length ≤ K)
    (hMl : (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length ≤ M)
    (s : (𝐓𝐃).sorts)
    (hs : ∀ b', ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD (c1Q1Desc X Cp r ((w, c1OwnOcc o b), j)).2 0) .unit =
      .reader b' → (𝐓𝐃).letterSort b' = s) :
    c1Q1NameDec X r₁ r₂ (c1Q1Atoms X q1).length (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length k
        ((ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length + k) s
        (plusPairLab X r t.hE words hK hM h12 (hidR X (plusHidR X y₀) r t)
          (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)) z) =
      hidR X (plusHidR X y₀) r t z (2 * m) := by
  obtain ⟨hn, hY, hlab, hx, hv, hcarL⟩ := c1Q1Desc_spec X r S h hleaf hw hj hcol hcar
  exact c1Q1NameDec_hidR X r t words S h dflt y₀ hn hY hlab hx hm hcarL hok hz hK hM h12 q1 ti js hk hv hKl hMl s hs

end SymPlGH.Paper.Section14Record
