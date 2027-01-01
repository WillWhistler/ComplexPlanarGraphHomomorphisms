module

public import SymPlGH.Paper.Section14PlusC1HidQ1

/-!
# At a hidden turn of an entry of Rule 1 the entry at its place is that of a letter of `T` carrying its turn index
(proof of Lemma 14.36, Lemma 14.47)

At a hidden turn `m` of the window of the local tensor of an entry of Rule 1 of the disc with seams of the root, off the
colour turns, the local coordinate of the turn is a hidden reader kept, and the entry at its place among the entries of
the hidden turns is the entry `c1Q1DescP` of a letter of a cup of `T` at a node of the program, off the colour, which
carries the turn index printed by `c1fP` at the coordinate of the turn; the coordinate is witnessed there
(`c1HidTurn_desc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB BB TB)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run mapWithProgram mapWithProgram_run takeP takeP_run)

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

/-- The stations. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The inputs of the programs of an entry. -/
local notation "𝐉" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D
/-- The encoding of the inputs of the programs of an entry. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)
/-- The catalogue of the expansion. -/
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
/-- The pieces. -/
local notation "𝐀" => Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))
/-- The list at the root with seams. -/
local notation "𝐋" => plusRunList' X H.concrete (plusSeamCands X)
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The flattening at the record. -/
local notation "𝐟𝐥" => flatten (concreteCat X) r.program
/-- The turn coordinates of the text. -/
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
/-- The letters carrying the turn coordinates of the text. -/
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
/-- The flattened term of the disc of the root. -/
local notation "𝐜𝐑" => flatten (concreteCat X) r.program (Disc.term (plusKinds (concreteCat X) r.program) tD.Δ)
/-- The turn coordinates of the flattened term of the disc of the root. -/
local notation "𝐖𝐜𝐑" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐑)
/-- The turns of the written-out local tensor. -/
local notation "𝐋𝐓" l:max => (wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (flatten (concreteCat X) r.program l)).zip
  (hidCarriers X (routeTyping X) (concExtra X) (runWs X Cp r) (flatten (concreteCat X) r.program l) 0)
/-- The colour bits of the carriers of the written-out local tensor. -/
local notation "𝐜𝐨𝐥" l:max => colAt (concreteCat X) r.program (leavesFrom (flatten (concreteCat X) r.program l) 0)


set_option maxHeartbeats 16000000

section WitN

variable (entP : Program (Input D × ℕ) (ℕ × ℕ) (prodBitEncoding (InputBits D) NB) (prodBitEncoding NB NB))
  (posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits)
  (LTP : Program (Input D × ℕ) (List (ℕ × (ℕ × ℕ))) (prodBitEncoding (InputBits D) NB) (listBitEncoding c1TurnB))
  (tlP : Program (Input D × (List Step × ℕ)) (ℕ × ℕ) (prodBitEncoding (InputBits D) (prodBitEncoding stepsBits NB))
    (prodBitEncoding NB NB))
  (tiP : Program (Input D × (ℕ × ℕ)) ℕ (prodBitEncoding (InputBits D) (prodBitEncoding NB NB)) NB)

open Classical in
/-- **At a hidden turn of an entry of Rule 1 the entry at its place is that of a letter of `T` carrying its turn
index** (Lemma 14.47): at a turn `m` of `c1HidTurns` of the entry, in the window of its local tensor off the colour
turns, its local coordinate is a hidden reader kept, the entry at its place among the entries of the hidden turns (for
the letters printed by `tlP`) is the entry of a letter `ℓ` of a cup of `T` at a node of the program off the colour, the
turn index printed by `c1fP` at the coordinate of the turn is a turn of `T` carried by `ℓ`, and the coordinate is
witnessed there (`c1fP_witOnN`). -/
theorem c1HidTurn_desc {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    (Z : plusTextTupleOf t.hE → Prop) (lm : ℕ × ℕ → ℕ × ℕ)
    {tix : ℕ} {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step}
    (hfamt : tD.Δ.family[tix]? = some (Disc.local u (some l) b, p))
    {a b' : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)}
    {el : Expr (plusRD X (routeTyping X) (concExtra X)).signature a b'} {qs : List ℕ}
    (hl : CExpr.expandVars (𝐗) (𝐰) (𝐟𝐥 l) = some (⟨a, b', el⟩, qs))
    (hent : ∀ jD, offAt tD.E p + 1 ≤ jD → jD < offAt tD.E p + 1 + Expr.arity el →
      entP.run (x, jD) = (tix, jD - 1 - offAt tD.E p))
    (hpos : posP.run (x, tix) = p)
    (hLT : LTP.run (x, tix) = 𝐋𝐓 l)
    (htl : ∀ {jloc : ℕ} {a : Letter}, (jloc, CExpr.cup (𝐂.leafAddr r.program a, false)) ∈
        leavesFrom (𝐟𝐥 l) 0 → a ∈ 𝐂.letters → 𝐂.isColour a = false →
      lm (tlP.run (x, (p, jloc))) = (compressedBase (𝐜𝐑) (p ++ [.compL]) 0 + jloc, 0) ∧
        ∃ w bb, ((tlP.run (x, (p, jloc))).1, CExpr.cup (w, bb)) ∈ leavesFrom (𝐜𝐭) 0 ∧ w < (𝐂).n0 r.program ∧
          (portWordAt (𝐰) (w, bb))[(tlP.run (x, (p, jloc))).2]? = some a)
    (hti : ∀ ℓ, tiP.run (x, ℓ) = (plusTurnIdxAt X (routeTyping X) (concExtra X) (𝐰) (𝐜𝐭) ℓ).getD 0)
    {m : ℕ} (hm : m ∈ c1HidTurns (𝐖𝐜𝐑) (plusColourCoords X (routeTyping X) (concExtra X) 𝐂 r.program (𝐰) (𝐜𝐑))
      (offAt tD.E p) (Expr.arity el)) :
    (𝐖𝐜𝐑).getD m 0 - 1 - offAt tD.E p ∈ c1HidL (𝐜𝐨𝐥 l) (𝐋𝐓 l) ∧
      ∃ (ℓ : ℕ × ℕ) (w : ℕ) (bb : Bool) (a' : Letter),
        (c1Q1L (𝐜𝐨𝐥 l) (fun z => (c1Q1DescP X H.concrete).run (x, tlP.run (x, (p, z.1)))) (𝐋𝐓 l))[(c1HidL (𝐜𝐨𝐥 l)
          (𝐋𝐓 l)).idxOf ((𝐖𝐜𝐑).getD m 0 - 1 - offAt tD.E p)]? = some ((c1Q1DescP X H.concrete).run (x, ℓ)) ∧
        (ℓ.1, CExpr.cup (w, bb)) ∈ leavesFrom (𝐜𝐭) 0 ∧ w < (𝐂).n0 r.program ∧
        (portWordAt (𝐰) (w, bb))[ℓ.2]? = some a' ∧ (𝐂).isColour a' = false ∧
        (c1fP entP posP LTP tlP tiP).run (x, (𝐖𝐜𝐑).getD m 0) < (𝐰𝐜).length ∧
        (ℓ, (c1fP entP posP LTP tlP tiP).run (x, (𝐖𝐜𝐑).getD m 0)) ∈ (𝐓𝐬) ∧
        PlusTurnWitOnN X t tD Z lm ((𝐖𝐜𝐑).getD m 0) ((c1fP entP posP LTP tlP tiP).run (x, (𝐖𝐜𝐑).getD m 0)) := by
  have hW := c1fP_witOnN X H entP posP LTP tlP tiP h t tD hΔ Z lm hfamt hl hent hpos hLT htl hti hm
  have hfam : (Disc.local u (some l) b, p) ∈ tD.Δ.family := List.mem_of_getElem? hfamt
  obtain ⟨i, y, z, hy, hz, hmi, hj, hc, ht⟩ := c1HidReader_root X H h tD hΔ hfam hl hm
  obtain ⟨k, i', z', hk, hmi', hz', -, hkL, hq⟩ := c1Q1Order_root X H h tD hΔ hfam hl
    (fun z => (c1Q1DescP X H.concrete).run (x, tlP.run (x, (p, z.1)))) hm
  have hii : i = i' := by omega
  subst hii
  rw [hz] at hz'
  obtain rfl := Option.some.inj hz'
  have hk' : (𝐖𝐜𝐑).getD m 0 - 1 - offAt tD.E p = k := by omega
  rw [hk']
  have hm' := hm
  rw [← arityC_eq (𝐰) hl] at hm'
  obtain ⟨X', j, a₀, o', -, -, hal, hcol, hleaf, -, huniq, hml, -⟩ := c1HidTurns_on_cup X H h tD hΔ hfam hm'
  have hzc := huniq _ ht
  simp only [Prod.mk.injEq] at hzc
  obtain ⟨hz1, hz2⟩ := hzc
  have hzm : z ∈ hidCarriers X (routeTyping X) (concExtra X) (𝐰) (𝐟𝐥 l) 0 := List.mem_of_getElem? hz
  obtain ⟨e, he, hez⟩ := hidCarriers_leaf X (routeTyping X) (concExtra X) (𝐰) _ hzm
  obtain ⟨hdv, -, -⟩ := c1HidTurns_root_facts X H h tD hΔ
  obtain ⟨hsub, -⟩ := Disc.family_sub _ _ hdv _ hfam
  have hp : compressedSub (𝐜𝐑) p = some (.comp (𝐟𝐥 l)
      (𝐟𝐥 (Body.term (plusKinds 𝐂 r.program) b))) := compressedSub_flatten hsub
  have hp' : compressedSub (𝐜𝐑) (p ++ [.compL]) = some (𝐟𝐥 l) := by
    rw [compressedSub_append_bind, hp]; simp [compressedSub]
  have hge : (compressedBase (𝐜𝐑) (p ++ [.compL]) 0 + e.1, e.2) ∈ leavesFrom (𝐜𝐑) 0 := by
    refine compressedSub_leaves _ _ 0 hp' _ ?_
    rw [leavesFrom_offset]
    exact List.mem_map.mpr ⟨e, he, by simp [Nat.add_comm]⟩
  have hee : (compressedBase (𝐜𝐑) (p ++ [.compL]) 0 + e.1, e.2) =
      (o' + 2 * j, CExpr.cup (𝐂.leafAddr r.program a₀, false)) :=
    List.inj_on_of_nodup_map (leavesFrom_nodup _ 0) hge hleaf (by simp only; rw [hez]; exact hz1)
  simp only [Prod.mk.injEq] at hee
  have hloc : (z.1, CExpr.cup (𝐂.leafAddr r.program a₀, false)) ∈ leavesFrom (𝐟𝐥 l) 0 := by
    rw [← hez, ← hee.2]; exact he
  -- the turn index printed
  have hml' : m < (𝐖𝐜𝐑).length := List.mem_range.mp (List.mem_filter.mp hm).1
  have hwin := (List.mem_filter.mp hm).2
  simp only [decide_eq_true_eq] at hwin
  have hjD : (𝐖𝐜𝐑).getD m 0 = y + 1 + offAt tD.E p := hj
  have hen : entP.run (x, (𝐖𝐜𝐑).getD m 0) = (tix, y) := by
    rw [hent _ hwin.1 hwin.2.1, hjD]; congr 1; omega
  have hlen : (hidCarriers X (routeTyping X) (concExtra X) (𝐰) (𝐟𝐥 l) 0).length =
      (wordCoords (𝐰) (𝐗) (plusWp X (routeTyping X) (concExtra X) (𝐰)) (𝐟𝐥 l)).length :=
    (turnLetters_carriers (X := X) (R := routeTyping X) (ex := concExtra X) (ws := 𝐰) _ 0 0 hl).2
  have hnd := nodup_wordCoords (𝐗) (𝐰) (turnCoords_lt (fun _ => rfl))
    (fun g _ => turnCoords_nodup (𝐗) _ (𝐰) g) (𝐟𝐥 l) hl
  have hfst : (𝐋𝐓 l).map Prod.fst = wordCoords (𝐰) (𝐗) (plusWp X (routeTyping X) (concExtra X) (𝐰)) (𝐟𝐥 l) :=
    List.map_fst_zip (by omega)
  have hsnd : (𝐋𝐓 l).map Prod.snd = hidCarriers X (routeTyping X) (concExtra X) (𝐰) (𝐟𝐥 l) 0 :=
    List.map_snd_zip (by omega)
  have hidx : (wordCoords (𝐰) (𝐗) (plusWp X (routeTyping X) (concExtra X) (𝐰)) (𝐟𝐥 l)).idxOf y = i := by
    obtain ⟨_, hyi⟩ := List.getElem?_eq_some_iff.mp hy
    rw [← hyi]; exact hnd.idxOf_getElem _ _
  have hzd : (hidCarriers X (routeTyping X) (concExtra X) (𝐰) (𝐟𝐥 l) 0).getD i (0, 0) = z := by
    rw [List.getD_eq_getElem?_getD, hz, Option.getD_some]
  have hf : (c1fP entP posP LTP tlP tiP).run (x, (𝐖𝐜𝐑).getD m 0) = tiP.run (x, tlP.run (x, (p, z.1))) := by
    rw [c1fP_run]
    simp only [hen, hpos, hLT, hfst, hsnd, hidx, hzd]
  obtain ⟨-, w, bb, hTl, hwn, hTw⟩ := htl hloc hal hcol
  have hlt : (tlP.run (x, (p, z.1))).2 < (portWordAt (𝐰) (w, bb)).length := (List.getElem?_eq_some_iff.mp hTw).1
  obtain ⟨mT, hmT⟩ := Option.isSome_iff_exists.mp (plusTurnIdxAt_of_mem (X := X) (R := routeTyping X)
    (ex := concExtra X) (ws := 𝐰) (c := 𝐜𝐭) (mem_hidCarriers_cup hTl hlt))
  obtain ⟨hcarT, hmTl, -⟩ := plusTurnIdxAt_spec t.hE hmT
  have hf' : (c1fP entP posP LTP tlP tiP).run (x, (𝐖𝐜𝐑).getD m 0) = mT := by
    rw [hf, hti, hmT, Option.getD_some]
  rw [hf'] at hW ⊢
  exact ⟨hkL, tlP.run (x, (p, z.1)), w, bb, a₀, hq, hTl, hwn, hTw, hcol, hmTl, hcarT, hW⟩

end WitN

end SymPlGH.Paper.Section14Record
