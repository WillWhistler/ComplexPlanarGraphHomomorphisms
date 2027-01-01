module

public import SymPlGH.Paper.Section14PlusC1TurnWit
public import SymPlGH.Paper.Section14PlusHidTurnWitOnName
public import SymPlGH.Paper.Section14PlusDiscFamilyTurnHelp

/-!
# The turn index of `T` at a hidden turn of an entry of Rule 1 is witnessed without the reading of names (Lemma 14.36, Lemma 14.47, Lemma 14.55 (b))

At a hidden turn of the local tensor of an entry of Rule 1 of the disc with seams of the root, the turn index printed by
`c1fP` is witnessed in the form `PlusTurnWitOnN` on every set `Z` of tuples of `T`: the letter of `T` printed at the
cup of the carrier lies at a cup of a node of the program, so it lies on a labelled run and is reached from the reader of
a variable by a chain with a pair at every tuple (Lemma 14.47, `c1TurnCup_lab_reach`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run mapWithProgram mapWithProgram_run idxOfProgram
  idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC getDP getDP_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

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

local notation "𝐖𝐜𝐃" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r))
  (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program)))

set_option maxHeartbeats 4000000

section WitN

variable (entP : Program (Input D × ℕ) (ℕ × ℕ) (prodBitEncoding (InputBits D) NB) (prodBitEncoding NB NB))
  (posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits)
  (LTP : Program (Input D × ℕ) (List (ℕ × (ℕ × ℕ))) (prodBitEncoding (InputBits D) NB) (listBitEncoding c1TurnB))
  (tlP : Program (Input D × (List Step × ℕ)) (ℕ × ℕ) (prodBitEncoding (InputBits D) (prodBitEncoding stepsBits NB))
    (prodBitEncoding NB NB))
  (tiP : Program (Input D × (ℕ × ℕ)) ℕ (prodBitEncoding (InputBits D) (prodBitEncoding NB NB)) NB)

/-- The flattened term of the disc of the root. -/
local notation "𝐜𝐑" => flatten (concreteCat X) r.program (Disc.term (plusKinds (concreteCat X) r.program) tD.Δ)
/-- The turn coordinates of the flattened term of the disc of the root. -/
local notation "𝐖𝐜𝐑" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐑)

set_option maxHeartbeats 16000000 in
open Classical in
/-- **The turn index printed at a hidden turn of an entry of Rule 1 is witnessed on `Z`, without the reading of names**
(the form `PlusTurnWitOnN`): at a turn `m` of `c1HidTurns` of the entry, in the window of its local tensor off the colour
turns, the coordinate `𝐖𝐜𝐑[m]` is witnessed at the turn index printed by `c1fP`, when `entP` finds the entry and the
local coordinate in the window, `posP` prints the position of the entry, `LTP` the turns of its local tensor, `tlP` the
letters of `T` at its one-letter cups off the colour (whose images under `lm` are the letters of the disc, at cups of
nodes of the program) and `tiP` the turn index carried by a letter. -/
theorem c1fP_witOnN {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    (Z : plusTextTupleOf t.hE → Prop) (lm : ℕ × ℕ → ℕ × ℕ)
    {tix : ℕ} {u : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {p : List Step}
    (hfamt : tD.Δ.family[tix]? = some (Disc.local u (some l) b, p))
    {a b' : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)}
    {el : Expr (plusRD X (routeTyping X) (concExtra X)).signature a b'} {qs : List ℕ}
    (hl : CExpr.expandVars (𝐗) (𝐰) (flatten 𝐂 r.program l) = some (⟨a, b', el⟩, qs))
    (hent : ∀ jD, offAt tD.E p + 1 ≤ jD → jD < offAt tD.E p + 1 + Expr.arity el →
      entP.run (x, jD) = (tix, jD - 1 - offAt tD.E p))
    (hpos : posP.run (x, tix) = p)
    (hLT : LTP.run (x, tix) = (wordCoords (𝐰) (𝐗) (plusWp X (routeTyping X) (concExtra X) (𝐰)) (flatten 𝐂 r.program l)).zip
      (hidCarriers X (routeTyping X) (concExtra X) (𝐰) (flatten 𝐂 r.program l) 0))
    (htl : ∀ {jloc : ℕ} {a : Letter}, (jloc, CExpr.cup (𝐂.leafAddr r.program a, false)) ∈
        leavesFrom (flatten 𝐂 r.program l) 0 → a ∈ 𝐂.letters → 𝐂.isColour a = false →
      lm (tlP.run (x, (p, jloc))) = (compressedBase (𝐜𝐑) (p ++ [.compL]) 0 + jloc, 0) ∧
        ∃ w bb, ((tlP.run (x, (p, jloc))).1, CExpr.cup (w, bb)) ∈ leavesFrom (𝐜𝐭) 0 ∧ w < (𝐂).n0 r.program ∧
          (portWordAt (𝐰) (w, bb))[(tlP.run (x, (p, jloc))).2]? = some a)
    (hti : ∀ ℓ, tiP.run (x, ℓ) = (plusTurnIdxAt X (routeTyping X) (concExtra X) (𝐰) (𝐜𝐭) ℓ).getD 0)
    {m : ℕ} (hm : m ∈ c1HidTurns (𝐖𝐜𝐑) (plusColourCoords X (routeTyping X) (concExtra X) 𝐂 r.program (𝐰) (𝐜𝐑))
      (offAt tD.E p) (Expr.arity el)) :
    PlusTurnWitOnN X t tD Z lm ((𝐖𝐜𝐑).getD m 0) ((c1fP entP posP LTP tlP tiP).run (x, (𝐖𝐜𝐑).getD m 0)) := by
  have hfam : (Disc.local u (some l) b, p) ∈ tD.Δ.family := List.mem_of_getElem? hfamt
  obtain ⟨i, y, z, hy, hz, hmi, hj, hc, ht⟩ := c1HidReader_root X H h tD hΔ hfam hl hm
  have hm' := hm
  rw [← arityC_eq (𝐰) hl] at hm'
  obtain ⟨X', j, a₀, o', -, -, hal, hcol, hleaf, -, huniq, hml, -⟩ := c1HidTurns_on_cup X H h tD hΔ hfam hm'
  have hzc := huniq _ ht
  simp only [Prod.mk.injEq] at hzc
  obtain ⟨hz1, hz2⟩ := hzc
  -- the local leaf of the carrier
  have hzm : z ∈ hidCarriers X (routeTyping X) (concExtra X) (𝐰) (flatten 𝐂 r.program l) 0 := List.mem_of_getElem? hz
  obtain ⟨e, he, hez⟩ := hidCarriers_leaf X (routeTyping X) (concExtra X) (𝐰) _ hzm
  obtain ⟨hdv, -, -⟩ := c1HidTurns_root_facts X H h tD hΔ
  obtain ⟨hsub, -⟩ := Disc.family_sub _ _ hdv _ hfam
  have hp : compressedSub (𝐜𝐑) p = some (.comp (flatten 𝐂 r.program l)
      (flatten 𝐂 r.program (Body.term (plusKinds 𝐂 r.program) b))) := compressedSub_flatten hsub
  have hp' : compressedSub (𝐜𝐑) (p ++ [.compL]) = some (flatten 𝐂 r.program l) := by
    rw [compressedSub_append_bind, hp]; simp [compressedSub]
  have hge : (compressedBase (𝐜𝐑) (p ++ [.compL]) 0 + e.1, e.2) ∈ leavesFrom (𝐜𝐑) 0 := by
    refine compressedSub_leaves _ _ 0 hp' _ ?_
    rw [leavesFrom_offset]
    exact List.mem_map.mpr ⟨e, he, by simp [Nat.add_comm]⟩
  have hee : (compressedBase (𝐜𝐑) (p ++ [.compL]) 0 + e.1, e.2) =
      (o' + 2 * j, CExpr.cup (𝐂.leafAddr r.program a₀, false)) :=
    List.inj_on_of_nodup_map (leavesFrom_nodup _ 0) hge hleaf (by simp only; rw [hez]; exact hz1)
  simp only [Prod.mk.injEq] at hee
  have hloc : (z.1, CExpr.cup (𝐂.leafAddr r.program a₀, false)) ∈ leavesFrom (flatten 𝐂 r.program l) 0 := by
    rw [← hez, ← hee.2]; exact he
  -- the entry and the carrier printed
  have hml' : m < (𝐖𝐜𝐑).length := List.mem_range.mp (List.mem_filter.mp hm).1
  have hwin := (List.mem_filter.mp hm).2
  simp only [decide_eq_true_eq] at hwin
  have hjD : (𝐖𝐜𝐑).getD m 0 = y + 1 + offAt tD.E p := hj
  have hen : entP.run (x, (𝐖𝐜𝐑).getD m 0) = (tix, y) := by
    rw [hent _ hwin.1 hwin.2.1, hjD]; congr 1; omega
  have hlen : (hidCarriers X (routeTyping X) (concExtra X) (𝐰) (flatten 𝐂 r.program l) 0).length =
      (wordCoords (𝐰) (𝐗) (plusWp X (routeTyping X) (concExtra X) (𝐰)) (flatten 𝐂 r.program l)).length :=
    (turnLetters_carriers (X := X) (R := routeTyping X) (ex := concExtra X) (ws := 𝐰) _ 0 0 hl).2
  have hnd := nodup_wordCoords (𝐗) (𝐰) (turnCoords_lt (fun _ => rfl))
    (fun g _ => turnCoords_nodup (𝐗) _ (𝐰) g) (flatten 𝐂 r.program l) hl
  have hi : i < (wordCoords (𝐰) (𝐗) (plusWp X (routeTyping X) (concExtra X) (𝐰)) (flatten 𝐂 r.program l)).length :=
    (List.getElem?_eq_some_iff.mp hy).1
  have hfst : ((wordCoords (𝐰) (𝐗) (plusWp X (routeTyping X) (concExtra X) (𝐰)) (flatten 𝐂 r.program l)).zip
      (hidCarriers X (routeTyping X) (concExtra X) (𝐰) (flatten 𝐂 r.program l) 0)).map Prod.fst =
      wordCoords (𝐰) (𝐗) (plusWp X (routeTyping X) (concExtra X) (𝐰)) (flatten 𝐂 r.program l) :=
    List.map_fst_zip (by omega)
  have hsnd : ((wordCoords (𝐰) (𝐗) (plusWp X (routeTyping X) (concExtra X) (𝐰)) (flatten 𝐂 r.program l)).zip
      (hidCarriers X (routeTyping X) (concExtra X) (𝐰) (flatten 𝐂 r.program l) 0)).map Prod.snd =
      hidCarriers X (routeTyping X) (concExtra X) (𝐰) (flatten 𝐂 r.program l) 0 :=
    List.map_snd_zip (by omega)
  have hidx : (wordCoords (𝐰) (𝐗) (plusWp X (routeTyping X) (concExtra X) (𝐰)) (flatten 𝐂 r.program l)).idxOf y = i := by
    obtain ⟨_, hyi⟩ := List.getElem?_eq_some_iff.mp hy
    rw [← hyi]; exact hnd.idxOf_getElem _ _
  rw [c1fP_run]
  simp only [hen, hpos, hLT, hfst, hsnd, hidx]
  have hzd : (hidCarriers X (routeTyping X) (concExtra X) (𝐰) (flatten 𝐂 r.program l) 0).getD i (0, 0) = z := by
    rw [List.getD_eq_getElem?_getD, hz, Option.getD_some]
  rw [hzd]
  -- the letter of `T`
  obtain ⟨hlm, w, bb, hTl, hwn, hTw⟩ := htl hloc hal hcol
  obtain ⟨hlab, hrch⟩ := c1TurnCup_lab_reach X H.concrete h hTl hwn hTw hcol
  have hlt : (tlP.run (x, (p, z.1))).2 < (portWordAt (𝐰) (w, bb)).length := (List.getElem?_eq_some_iff.mp hTw).1
  obtain ⟨mT, hmT⟩ := Option.isSome_iff_exists.mp (plusTurnIdxAt_of_mem (X := X) (R := routeTyping X)
    (ex := concExtra X) (ws := 𝐰) (c := 𝐜𝐭) (mem_hidCarriers_cup hTl hlt))
  rw [hti, hmT, Option.getD_some]
  obtain ⟨hcarT, hmTl, -⟩ := plusTurnIdxAt_spec t.hE hmT
  refine ⟨m, hml', (List.getD_eq_getElem _ _ hml').symm, _, hlab, hmTl, hcarT, ?_,
    fun zT _ => hrch _⟩
  have ht' := ht
  rw [hz2] at ht'
  rw [hlm]
  exact ht'

end WitN

end SymPlGH.Paper.Section14Record
