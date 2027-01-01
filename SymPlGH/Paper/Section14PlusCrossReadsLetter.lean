module

public import SymPlGH.Paper.Section14PlusCrossReadsNames
public import SymPlGH.Paper.Section14PlusCrossChiWires
public import SymPlGH.Paper.Section14PlusBendCupNames
public import SymPlGH.Paper.Section14PlusWrapKeyWiring
public import SymPlGH.Paper.Section14PlusDiscFamilyBandFront
public import SymPlGH.Paper.Section14PlusDiscLetterPlace
public import SymPlGH.Paper.Section14PlusWrapBandLetterSlots

/-!
# The names wired to the letters of the string of a crossing wrap (Lemma 14.47, Lemma 14.36)

At a crossing wrap `.wrap p Y χ da` standing in a closed text with one label per run and every turn letter off the
colour wires linked to a variable, the cup of the letter `u` of `Y` (an old letter) carries a turn with a chain from a
variable; its dual runs with no move to the front place `|Y| + |vd| + (|Y| - 1 - u)` (`WireBands.crossWrap_right`). So
every turn reached with no move from the cup of the letter `u` has the name of the run at the front variable of that
place, the number prescribed there (`plusCross_letter_name`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

/-- **The identities of the leaf ports of a listed string read its letters.** -/
theorem length_idPorts_leafPorts {P : PlusData} (Cat : PlusCatalogue P) (wsr : WordProgram) {w : Word}
    (hl : Cat.Listed w) (o : ℕ) :
    (runSrc (Cat.plusProgram wsr) (Cat.idPorts wsr (Section14Composite.leafPorts Cat wsr w)) o).length = w.length ∧
      (runTgt (Cat.plusProgram wsr) (Cat.idPorts wsr (Section14Composite.leafPorts Cat wsr w)) o).length =
        w.length := by
  obtain ⟨_, _, hs, ht, _⟩ := tangle_idPorts (Cat := Cat) (ws := wsr) o (Section14Composite.leafPorts Cat wsr w)
  have e := congrArg List.length (Section14Composite.pws_leafPorts (Cat := Cat) (ws := wsr) w hl)
  simp only [PlusCatalogue.pws, List.length_flatMap] at e
  rw [hs, ht]
  simp only [portsLenT]
  exact ⟨e, e⟩

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L₀ : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L₀} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ws) c
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => ws
local notation "𝐜𝐭" => c
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
local notation "𝐯𝐬" => varLetters (𝐜𝐭) 0 0
local notation "𝐜𝐡" => LetterChainOK (𝐰) (plusPasses (𝐰)) (𝐜𝐭)

open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐀" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐕" => WireMove (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀)
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1 (𝐜𝐭)
  (List.ofFn (plusCodes (𝐰) hE z))
local notation "𝐡" => plusHiddenName ws hE (plusDiscTurns ws hE) z
local notation "𝐧" => plusPresNum (𝐰) hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

local notation "𝐂" => concreteCat X

set_option maxHeartbeats 16000000 in
/-- **Every turn reached with no move from the cup of the letter `u` of the string of a crossing wrap has the number
prescribed at the front place `|Y| + |vd| + (|Y| - 1 - u)`** (Lemma 14.47): at a crossing wrap standing at `p` in a
closed text with one label per run and every turn letter off the colour wires linked to a variable, whose string `Y`
is of old letters, whose front feeds the front variables `fr` with the kinds of the letters of the front. -/
theorem plusCross_letter_name {r₀ : Record} (hws : ws = (𝐂).plusProgram r₀.program)
    (hone : PlusOneStart X (𝐰) (𝐜𝐭)) (hlink : PlusTurnsLinkedOn X r₀ ws c)
    {words : List GroupWordNode} {z : 𝒵} (hz : plusInv (le_refl _) (𝐗) (𝐰) hE words z)
    {p : List Step} {pW Y : Word} {chiF b : CExpr (𝐔).signature}
    (hp : compressedSub c p = some (.comp (.tensor ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program pW))
      ((𝐂).cupPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Y)))
      (.comp (.tensor chiF ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program (WordNode.dualWord Y))))
        (.tensor ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Y))
          (.tensor b ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program (WordNode.dualWord Y))))))))
    (hY : Y ≠ []) (hl : (𝐂).Listed Y) (hld : (𝐂).Listed (WordNode.dualWord Y))
    (hold : ∀ a ∈ Y, a.1 ∈ (𝐂).oldNames)
    {np nb : ℕ} {vd : List (Fin (𝐔).letters)}
    (hIp : ∀ t, (runTgt ws ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program pW)) t).length = np)
    (hinχ : inLen ws chiF = np + Y.length) (htχ : ∀ t, (runTgt ws chiF t).length = Y.length + nb)
    (hinb : inLen ws b = nb) (htb : ∀ t, (runTgt ws b t).length = vd.length)
    {fr : List ℕ}
    (hfr : FrontFeeds ws (FeedsTurn (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀) (inPC (𝐓𝐋𝐔) (𝐗) ws)
      (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (plusPasses ws) 1 c (List.ofFn (plusCodes ws hE z))
      (fun w j => ∃ n, (𝐰𝐜)[n]? = some j ∧ (w, n) ∈ 𝐓𝐬))
      (.comp (.tensor ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program pW))
      ((𝐂).cupPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Y)))
      (.comp (.tensor chiF ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program (WordNode.dualWord Y))))
        (.tensor ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Y))
          (.tensor b ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program (WordNode.dualWord Y)))))))
      (compressedBase c p 0) fr)
    {ρ' : 𝐇} (hk : FrontKinds (𝐓𝐋𝐔) E 1 ρ'
      (bandLeftW (𝐥𝐨) Y ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Y)) fr)
    {u : ℕ} (hu : u < Y.length) {v : ℕ × ℕ} {n C : ℕ}
    (hw : (𝐕) (compressedBase c p 0 + leafCount ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program pW))
      + 2 * u, 0) v 1)
    (hv : (v, n) ∈ 𝐓𝐬) (hn : (𝐰𝐜)[n]? = some C) :
    (𝐡 C).val = (𝐧 (fr.getD (Y.length + vd.length + (Y.length - 1 - u)) 0) (𝐥𝐨 (dualLetter Y[u]))).val := by
  subst hws
  obtain ⟨i, vb, l, hpos⟩ := posAtL_of_compressedSub (outPC (𝐓𝐋𝐔) (𝐗) ((𝐂).plusProgram r₀.program)) 1 hp
  have hact : ∀ t, (𝐀) t 1 = 1 := plusAct_unit X (routeTyping X) (concExtra X)
  have hb := hpos.wireBands (T := 𝐓𝐋𝐔) (code := textLabelCode (𝐃)) (act := 𝐀)
    (inProgram := inPC (𝐓𝐋𝐔) (𝐗) ((𝐂).plusProgram r₀.program)) (X := 𝐗) (ws := (𝐂).plusProgram r₀.program)
    (passes := plusPasses ((𝐂).plusProgram r₀.program)) (y := List.ofFn (plusCodes ((𝐂).plusProgram r₀.program) hE z))
  have hp1 : ∀ w ∈ Section14Composite.leafPorts (𝐂) r₀.program Y,
      (portWordAt ((𝐂).plusProgram r₀.program) w).length = 1 := by
    intro w hw
    simp only [Section14Composite.leafPorts, List.mem_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    simp [portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) r₀.program a (hl a ha)]
  have hlenY : (Section14Composite.leafPorts (𝐂) r₀.program Y).length = Y.length := by
    simp [Section14Composite.leafPorts]
  have hldY := length_idPorts_leafPorts (𝐂) r₀.program hld
  have hlY := length_idPorts_leafPorts (𝐂) r₀.program hl
  have hdl : (WordNode.dualWord Y).length = Y.length := by simp [WordNode.dualWord]
  -- the right end of the letter
  have hR := hb.crossWrap_right (𝐂) r₀.program ((𝐂).plusProgram r₀.program) hact hp1 (hIp _)
    (by rw [hlenY]; exact hinχ) (fun t => by rw [hlenY]; exact htχ t) (rotPos_idFree _ _ _) (rotPos_ends _ _ _)
    (by rw [← length_runSrc _ _ 0, (hldY 0).1, hdl, hlenY])
    (by rw [← length_runSrc _ _ 0, (hlY 0).1, hlenY]) (fun t => by rw [(hlY t).2, hlenY]) hinb htb
    (rotPos_idFree _ _ _) (rotPos_ends _ _ _) (by rw [← length_runSrc _ _ 0, (hldY 0).1, hdl, hlenY]) hfr
    (by rw [hlenY]; exact hu)
  rw [hlenY] at hR
  obtain ⟨w, hwR, n', hn', hw'⟩ := hR
  -- the cup of the letter
  have hpC : compressedSub c (p ++ [Step.compL, Step.tens_r]) =
      some ((𝐂).cupPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Y)) := by
    rw [compressedSub_append_of _ hp]
    simp only [compressedSub]
    exact compressedSub_nil' _
  have hbase : compressedBase c (p ++ [Step.compL, Step.tens_r]) 0 = compressedBase c p 0 +
      leafCount ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program pW)) := by
    rw [compressedBase_append_at _ hp]
    simp only [compressedBase]
    exact compressedBase_nil' _ _
  have hcup := (plusCupPorts_turnLetters X r₀.program Y hY hl u hu
    (0 + compressedTurnBase (nTurns (𝐗) ((𝐂).plusProgram r₀.program) (𝐜𝐮)) c (p ++ [Step.compL, Step.tens_r]))
    (compressedBase c (p ++ [Step.compL, Step.tens_r]) 0)).1
  have hcupT := compressedSub_turnLetter_at hpC hcup
  rw [hbase] at hcupT
  have hnc := plusCupPorts_not_colourTurnC X (r₀ := r₀) hl hpC hu (hold _ (List.getElem_mem hu))
  erw [hbase] at hnc
  have hstart := plusTurn_chainAt_isSome X hlink hcupT hnc
  obtain ⟨i₁, hi₁⟩ := plusTurn_coord X (hE := hE) hcupT
  have h1 := plusName_of_wire X hone z hi₁ hcupT hstart hn hv hw
  have h2 := plusName_of_wire X hone z hi₁ hcupT hstart hn' hw' hwR
  obtain ⟨-, l₄, hk₄⟩ := hk.band_ends (List.getElem?_eq_getElem hu)
  rw [plusPresNum_turn X hz hn' hk₄, h1, h2]

end SymPlGH.Paper.Section14Record
