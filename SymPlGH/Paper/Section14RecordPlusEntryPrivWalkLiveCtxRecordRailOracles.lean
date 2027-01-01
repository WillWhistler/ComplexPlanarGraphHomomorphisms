module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRecordRail
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupRecordKit
public import SymPlGH.Paper.Section14RecordPlusEntryTurnFit

/-!
# The match of the context of the sites at the oracles of the two walks (Section 14.10, Lemma 14.47; proof of
Lemma 14.23)

`ctx_plus_eval_kitRail` and `flowMatch_plus_eval_kitRail` at the oracles of the two walks: on the public side the typed
oracle of `D⁺` (`tdOracleL` at the members of the oracle table of `D⁺`, `Record.plusTurnsR`), which fits `D⁺` since it
has one datum per turn slot at every word node (`plusTurns_fit_kit`, `oracleFits_tdOracleL_of_nodeData`); on the
private side the turn oracle of the tuple (`plusTupOr`) over the input printing the evaluation expression with the
decorated program of its walk, which fits the evaluation expression (`kit_hfit`) over the word program of the input,
and so over the evaluation program it extends, the ports of the expression lying in it (`oracleFits_append_ws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Paper.Section14RecordKit SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (permsBits)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]

/-- **The turn coordinates of a word node read only the words of its ports**: over a program and an extension of it,
when the ports lie in the program. -/
theorem turnCoords_append (X : CompressedExpansion R₀.signature)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]) (ws m : WordProgram) :
    ∀ (J : CExpr R₀.signature), J.PortsBelow ws.length →
      turnCoords X letterCup (ws ++ m) J = turnCoords X letterCup ws J
  | .table l s t, h => by
      simp only [turnCoords]
      split
      · rename_i e₁ h₁
        split
        · rename_i e₂ h₂
          revert e₁ h₁
          rw [portWordAt_append ws m h.1, portWordAt_append ws m h.2]
          intro e₁ h₁
          rw [h₁] at h₂
          cases h₂
          rfl
        · rename_i h₂
          revert e₁ h₁
          rw [portWordAt_append ws m h.1, portWordAt_append ws m h.2]
          intro e₁ h₁
          rw [h₁] at h₂
          cases h₂
      · rename_i h₁
        split
        · rename_i e₂ h₂
          revert h₁
          rw [portWordAt_append ws m h.1, portWordAt_append ws m h.2]
          intro h₁
          rw [h₁] at h₂
          cases h₂
        · rfl
  | .cup q, h => by
      simp only [turnCoords]
      rw [portWordAt_append ws m h]
  | .cap q, h => by
      simp only [turnCoords]
      split
      · rename_i e₁ h₁
        split
        · rename_i e₂ h₂
          revert e₁ h₁
          rw [portWordAt_append ws m h]
          intro e₁ h₁
          rw [h₁] at h₂
          cases h₂
          rfl
        · rename_i h₂
          revert e₁ h₁
          rw [portWordAt_append ws m h]
          intro e₁ h₁
          rw [h₁] at h₂
          cases h₂
      · rename_i h₁
        split
        · rename_i e₂ h₂
          revert h₁
          rw [portWordAt_append ws m h]
          intro h₁
          rw [h₁] at h₂
          cases h₂
        · rfl
  | .identity _, _ => rfl
  | .comp _ _, _ => rfl
  | .tensor _ _, _ => rfl
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl

/-- **An oracle fitting an expression over an extension of a program fits it over the program**, when the ports of the
expression lie in the program. -/
theorem oracleFits_append_ws (X : CompressedExpansion R₀.signature)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]) (ws m : WordProgram)
    (A : SelAlg RT) (O : ℕ → A.Sel) (Q : CExpr R₀.signature → A.Sel → Prop) :
    ∀ (c : CExpr R₀.signature) (off : ℕ), c.PortsBelow ws.length →
      OracleFits (turnCoords X letterCup (ws ++ m)) A O Q c off → OracleFits (turnCoords X letterCup ws) A O Q c off
  | .comp f g, off, hp, h => ⟨oracleFits_append_ws X letterCup ws m A O Q f off hp.1 h.1,
      oracleFits_append_ws X letterCup ws m A O Q g _ hp.2 h.2⟩
  | .tensor f g, off, hp, h => ⟨oracleFits_append_ws X letterCup ws m A O Q f off hp.1 h.1,
      oracleFits_append_ws X letterCup ws m A O Q g _ hp.2 h.2⟩
  | .table l s t, off, hp, h => by
      simp only [OracleFits] at h ⊢
      rw [turnCoords_append X letterCup ws m _ hp] at h
      exact h
  | .identity q, off, hp, h => by
      simp only [OracleFits] at h ⊢
      rw [turnCoords_append X letterCup ws m _ hp] at h
      exact h
  | .cup q, off, hp, h => by
      simp only [OracleFits] at h ⊢
      rw [turnCoords_append X letterCup ws m _ hp] at h
      exact h
  | .cap q, off, hp, h => by
      simp only [OracleFits] at h ⊢
      rw [turnCoords_append X letterCup ws m _ hp] at h
      exact h
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial

variable [Fintype H] (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-- **The typed oracle fits an expression with one datum per turn slot at every word node**: the value at the offset
of a word node has one selected letter per datum of its turn slots. -/
theorem oracleFits_tdOracleL_of_nodeData (X : CompressedExpansion R₀.signature) (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (P : DecoProgram) (D : DecoReading RT) (turns : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms)
    (lifts : List (List H)) :
    ∀ (c : CExpr R₀.signature) (off o : ℕ),
      (∀ e ∈ wordNodesFrom c off o, (nodeData T lo tl hreaders₀ turns lifts P e).length = nTurns X ws letterCup e.2.2) →
      OracleFits (turnCoords X letterCup ws) (decoAlg (typedDecoProgram T lo tl P) D)
        (fun off => tdOracleL T lo hreaders₀ P (tableOracle turns val) lifts off) (fun _ _ => True) c off
  | .comp f g, off, o, h =>
      ⟨oracleFits_tdOracleL_of_nodeData X ws letterCup P D turns val lifts f off o
        (fun e he => h e (List.mem_append_left _ he)),
        oracleFits_tdOracleL_of_nodeData X ws letterCup P D turns val lifts g _ (o + leafCount f)
          (fun e he => h e (List.mem_append_right _ he))⟩
  | .tensor f g, off, o, h =>
      ⟨oracleFits_tdOracleL_of_nodeData X ws letterCup P D turns val lifts f off o
        (fun e he => h e (List.mem_append_left _ he)),
        oracleFits_tdOracleL_of_nodeData X ws letterCup P D turns val lifts g _ (o + leafCount f)
          (fun e he => h e (List.mem_append_right _ he))⟩
  | .table l s t, off, o, h =>
      ⟨(length_den_typedSelL_map (T := T) (lo := lo) (tl := tl) hreaders₀ P D val _ _).trans
        (h (off, o, .table l s t) (by simp [wordNodesFrom])), trivial⟩
  | .identity q, off, o, h =>
      ⟨(length_den_typedSelL_map (T := T) (lo := lo) (tl := tl) hreaders₀ P D val _ _).trans
        (h (off, o, .identity q) (by simp [wordNodesFrom])), trivial⟩
  | .cup q, off, o, h =>
      ⟨(length_den_typedSelL_map (T := T) (lo := lo) (tl := tl) hreaders₀ P D val _ _).trans
        (h (off, o, .cup q) (by simp [wordNodesFrom])), trivial⟩
  | .cap q, off, o, h =>
      ⟨(length_den_typedSelL_map (T := T) (lo := lo) (tl := tl) hreaders₀ P D val _ _).trans
        (h (off, o, .cap q) (by simp [wordNodesFrom])), trivial⟩
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial

end Generic

section Kit

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {Ctx : Type} (cb : BitEncoding Ctx)
  (exprDecoP : Program Ctx (CExpr (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature ×
    DecoProgram) cb (prodBitEncoding compressBits decoProgramBits))

set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐭𝐛𝐥" => plusEvalTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  (kitIslandTable X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐢𝐬𝐥" => islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
  ((plusDataKit X (routeBlocks X) (routeBanks X)).code
    (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms))
set_option hygiene false in
local notation "𝐋𝐭" => (fun l : ℕ => l = plusTrLabel X (routeTyping X))


set_option hygiene false in
local notation "𝐬𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r
set_option hygiene false in
local notation "𝐞𝐯" => (Record.evalWith (plusCatalogue X (routeBlocks X) (routeBanks X))
  (kitEvalData X (routeBlocks X) (routeBanks X)) (recordKit X r')
  (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) r).2
set_option hygiene false in
local notation "𝐰𝐬" => Record.tws (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r
set_option hygiene false in
local notation "𝐰𝐬𝐩" => (Record.evalWith (plusCatalogue X (routeBlocks X) (routeBanks X))
  (kitEvalData X (routeBlocks X) (routeBanks X)) (recordKit X r')
  (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) r).1
set_option hygiene false in
local notation "𝐗𝐩" => { (plusDataKit X (routeBlocks X) (routeBanks X)).X with
  table := plusEvalTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
    (kitIslandTable X (routeBlocks X) (routeBanks X)) }
set_option hygiene false in
local notation "𝐭𝐅" => T.liftTabF I laws hreaders (plusDataKit X (routeBlocks X) (routeBanks X)).X
  (Record.tws (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) couponOutL
set_option hygiene false in
local notation "𝐗𝐫" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
  (plusIslandTableI X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐭𝐅𝐫" => T.liftTabF I laws hreaders (𝐗𝐫) (𝐰𝐬𝐩) couponOutL
set_option hygiene false in
local notation "𝐒𝐒" => Record.SpecSite (plusCatalogue X (routeBlocks X) (routeBanks X))
  ((plusCatalogue X (routeBlocks X) (routeBanks X)).stdLegS r.program
    (Record.fwdOut (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) (𝐬𝐭))
  (recordKit X r') (kitEvalData X (routeBlocks X) (routeBanks X)) r
set_option hygiene false in
local notation "𝐲𝐩" =>
  fillTuple dflt (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X (𝐰𝐬)
    (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((plusDataKit X (routeBlocks X) (routeBanks X)).code
        (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)))
    (Record.plusD (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) (𝐞𝐯)).1 y w

set_option hygiene false in
local notation "𝐊" => recordKit X r'
set_option hygiene false in
local notation "𝐑𝐓" => plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
  (plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (routeTyping X)
  (kitExtra X (routeBlocks X) (routeBanks X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) l a
set_option hygiene false in
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐬𝐥" => coreStripL 𝐤
set_option hygiene false in
local notation "𝐝𝐥" => coreLeafL 𝐤
set_option hygiene false in
local notation "𝐏𝐝" => privDecoPrefix (Record.privPlusDeco 𝐂 wl 𝐊 varOf r) (Record.privIsl 𝐂 𝐄 𝐊 r)
set_option hygiene false in
local notation "𝐐𝐜" => Record.privLeafCopies 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r ++
  stripsFrom (Record.privStripBase 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r) (Record.privStripCores 𝐂 𝐄 𝐊 (𝐬𝐭) 𝐬𝐥 r) ++
  Record.privInNodes 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r
set_option hygiene false in
local notation "𝐃𝐩" => plusIslandC X (routeBlocks X) (routeBanks X) NT
set_option hygiene false in
local notation "𝐖𝐒" => eraseDecorated (exprDecoP.run x).2
set_option hygiene false in
local notation "𝐏𝐓" => typedDecoProgram 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 (exprDecoP.run x).2
set_option hygiene false in
local notation "𝐃𝐓" => tdReading (marksReading (plusLo X 𝐑 𝐱) slot0 (marksProgram.run (x, ys)) ys vals₀)
  (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) (fun h => (vzP.run (x, ys)).getD h 1)
  (exprDecoP.run x).2 (plusAct X 𝐑 𝐱) (fun i => (kappaP.run (x, ys)).getD i 1)
set_option hygiene false in
local notation "𝐀𝐫" => decoAlg 𝐏𝐓 𝐃𝐓
set_option hygiene false in
local notation "𝐎𝐫" => plusTupOr X 𝐑 𝐱 (plusIslandTableI X (routeBlocks X) (routeBanks X)) (routeRail X) cb exprDecoP
  turnsProgram tvP leafFP x ys
set_option hygiene false in
local notation "𝐐𝐫" => fun (g : CExpr (plusRD X 𝐑 𝐱).signature) (σ : DecoSel 𝐑𝐓 𝐑𝐓.Perms) =>
  StripPairW 𝐖𝐒 𝐃𝐩.stripL g (DecoSel.den 𝐏𝐓 𝐃𝐓 σ) ∧
    StripRefAt 𝐖𝐒 𝐏𝐓 (fun y => routeUntyped X 𝐑 (𝐃𝐓.lo y)) 𝐃𝐩.stripL 𝐃𝐩.stripOf g σ
set_option hygiene false in
local notation "𝐏𝐑" => Record.plusP0R 𝐂 (routeBlocks X).wl 𝐊 r
set_option hygiene false in
local notation "𝐓𝐮" => renameMembers (· + Mp) (Record.plusTurnsR 𝐂 (routeBlocks X).wl 𝐊 r)
set_option hygiene false in
local notation "𝐀𝐩" => decoAlg (typedDecoProgram 𝐓𝐋𝐔 (𝐐).X.letterOf 𝐭𝐥 𝐏𝐑) DP
set_option hygiene false in
local notation "𝐎𝐩" => fun off => tdOracleL 𝐓𝐋𝐔 (𝐐).X.letterOf 𝐡𝐫𝐝 𝐏𝐑 (tableOracle 𝐓𝐮 valP) lifts off

attribute [local irreducible] plusCore plusTD in
/-- **The turn oracle of the tuple fits the evaluation expression over the evaluation program** at the closed record
at the end of the run (`kit_hfit` over the word program of the input, which extends the evaluation program, the ports
of the expression lying in it). -/
theorem kit_hfit_eval (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root)
    (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (varOf : ℕ → ℕ)
    (hflat : 𝐂.flat r.program = flatD wl r.program)
    (hY : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ 𝐂.transLabel → 𝐬𝐥 l = true → ∃ hh o q, Record.privStripSite 𝐂 𝐄 𝐊 (𝐬𝐭) 𝐬𝐥 r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram 𝐂 wl 𝐊 r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram 𝐂 wl 𝐊 r)) q =
          stripWord (portWordAt (Record.evalProgram 𝐂 𝐄 𝐊 r) t))
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin (textLabelCount 𝐑𝐓))) (List 𝐑𝐓.Perms)
      (prodBitEncoding cb (listBitEncoding (finBitEncoding (textLabelCount 𝐑𝐓))))
      (listBitEncoding (permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin (textLabelCount 𝐑𝐓))) (List (Equiv.Perm (ClassVariant D DL DR C)))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding (textLabelCount 𝐑𝐓))))
      (listBitEncoding (liftBits (Equiv.Perm (ClassVariant D DL DR C)))))
    (marksProgram : Program (Ctx × List (Fin (textLabelCount 𝐑𝐓))) (List ((ℕ × ℕ) × ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding (textLabelCount 𝐑𝐓))))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin (textLabelCount 𝐑𝐓))) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding (textLabelCount 𝐑𝐓))))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin (textLabelCount 𝐑𝐓))) (List 𝐑𝐓.Perms)
      (prodBitEncoding cb (listBitEncoding (finBitEncoding (textLabelCount 𝐑𝐓))))
      (listBitEncoding (permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin (textLabelCount 𝐑𝐓))) (hslot0 : ∀ a, (slot0 a : ℕ) = 0)
    (hrun : exprDecoP.run x = ((𝐞𝐯), Record.privP0I 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂 𝐄 𝐊 r) (routeRail X) (plusTrLabel X 𝐑) 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (𝐞𝐯))
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars (𝐗𝐫) 𝐖𝐒 (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) :
    OracleFits (L := (𝐐).L) (R := 𝐑𝐓) (turnCoords (𝐗𝐫) 𝐜𝐮 (𝐰𝐬𝐩)) 𝐀𝐫 𝐎𝐫 𝐐𝐫 (𝐞𝐯) 0 := by
  obtain ⟨hwt, hcov, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  have hpriv := kit_hfit X (routeBlocks X) (routeBanks X) cb exprDecoP NT slot0 vzP kappaP marksProgram turnsProgram insP tvP ivProgram
    leafFP hleafC vals₀ x ys hslot0 𝐏𝐝 (Record.evalProgram 𝐂 𝐄 𝐊 r) (Record.privExtraLab 𝐂 𝐄 𝐊 (𝐬𝐭) varOf r) 𝐐𝐜
    (Record.privCopyBase 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r)
    (rec_hP0 X (routeBlocks X) (routeBanks X) cb exprDecoP wl 𝐊 (𝐬𝐭) varOf r x hrun)
    (rec_hturns X (routeBlocks X) (routeBanks X) cb exprDecoP turnsProgram wl 𝐊 (𝐬𝐭) varOf r x ys hrun hturnsR)
    (eraseDecorated_privPd 𝐂 𝐄 wl 𝐊 varOf r hflat)
    (rec_hports X (routeBlocks X) (routeBanks X) cb exprDecoP 𝐊 (𝐬𝐭) r hcov hwt x hrun)
    (rec_hlp X (routeBlocks X) (routeBanks X) cb exprDecoP wl 𝐊 (𝐬𝐭) varOf r x hY hrun) hE₀
  obtain ⟨m, hm⟩ := rec_hws X (routeBlocks X) (routeBanks X) cb exprDecoP wl 𝐊 (𝐬𝐭) varOf r hflat x hrun
  have h2 : OracleFits (turnCoords (𝐗𝐫) 𝐜𝐮 (Record.evalProgram 𝐂 𝐄 𝐊 r ++ m)) 𝐀𝐫 𝐎𝐫 𝐐𝐫 (exprDecoP.run x).1 0 := by
    rw [← hm]
    exact hpriv
  have h3 := oracleFits_append_ws (𝐗𝐫) 𝐜𝐮 (Record.evalProgram 𝐂 𝐄 𝐊 r) m 𝐀𝐫 𝐎𝐫 𝐐𝐫 _ 0
    (rec_hports X (routeBlocks X) (routeBanks X) cb exprDecoP 𝐊 (𝐬𝐭) r hcov hwt x hrun) h2
  have hc : (exprDecoP.run x).1 = (𝐞𝐯) := by rw [hrun]
  rw [hc] at h3
  exact h3

/-- **At the closed record at the end of the run `D⁺` and the evaluation expression are the fillings of a context of
the sites matched along the public flow at the oracles of the two walks** over the expansion with unread rail caps
(`ctx_plus_eval_kitRail`): the public oracle is the typed oracle of `D⁺` at the members `Mp` on, any lifts, values and
reading of the decorations; the private one is the turn oracle of the tuple over an input printing the evaluation
expression with the decorated program of its walk (`Record.privP0I`), its oracle table the oracle table of the
evaluation expression over the copies, its closed expansion `hE₀`, the strip sites of its strip tables `hY`. Both
oracles fit (`plusTurns_fit_kit`, `kit_hfit`); the oracles have the same turns at the word nodes related by the site
map (`hnode`) and the two flows agree on every reached site (`hsite`). -/
theorem ctx_plus_eval_kitRail_oracles (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) {RT : RecordDatum (𝐐).L} {H : Type} [Group H]
    (T : LiftedLetters RT (𝐐).R.letters H)
    {mat : ∀ k, Matrix (WordIdx T.dim ((𝐐).R.signature.output k)) (WordIdx T.dim ((𝐐).R.signature.input k)) (𝐐).L.K}
    (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = (𝐐).R.readerCount a)
    (couponOutL : H → Fin (𝐐).R.signature.coupons → RT.Perms → TSel (𝐐).R.readerCount → TSel (𝐐).R.readerCount)
    (code : RT.Perms ↪ Fin (textLabelCount 𝐑𝐓)) (act : H → RT.Perms → RT.Perms)
    (carries : Fin (𝐐).R.signature.coupons → Bool)
    (letterCup : ∀ a : Letter, OExpr (𝐐).R.signature [] [(𝐐).X.letterOf a, (𝐐).X.letterOf (dualLetter a)])
    (dflt : Fin (textLabelCount 𝐑𝐓)) (y w : List (Fin (textLabelCount 𝐑𝐓)))
    (hy : y.length = nVars (Record.plusD 𝐂 (recordKit X r') r))
    (Mp : ℕ) (lifts : List (List (Equiv.Perm (ClassVariant D DL DR C)))) (valP : ℕ → 𝐑𝐓.Perms) (DP : DecoReading 𝐑𝐓)
    (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (varOf : ℕ → ℕ)
    (hflat : 𝐂.flat r.program = flatD wl r.program)
    (hY : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ 𝐂.transLabel → 𝐬𝐥 l = true → ∃ hh o q, Record.privStripSite 𝐂 𝐄 𝐊 (𝐬𝐭) 𝐬𝐥 r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram 𝐂 wl 𝐊 r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram 𝐂 wl 𝐊 r)) q =
          stripWord (portWordAt (Record.evalProgram 𝐂 𝐄 𝐊 r) t))
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin (textLabelCount 𝐑𝐓))) (List 𝐑𝐓.Perms)
      (prodBitEncoding cb (listBitEncoding (finBitEncoding (textLabelCount 𝐑𝐓))))
      (listBitEncoding (permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin (textLabelCount 𝐑𝐓))) (List (Equiv.Perm (ClassVariant D DL DR C)))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding (textLabelCount 𝐑𝐓))))
      (listBitEncoding (liftBits (Equiv.Perm (ClassVariant D DL DR C)))))
    (marksProgram : Program (Ctx × List (Fin (textLabelCount 𝐑𝐓))) (List ((ℕ × ℕ) × ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding (textLabelCount 𝐑𝐓))))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin (textLabelCount 𝐑𝐓))) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding (textLabelCount 𝐑𝐓))))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin (textLabelCount 𝐑𝐓))) (List 𝐑𝐓.Perms)
      (prodBitEncoding cb (listBitEncoding (finBitEncoding (textLabelCount 𝐑𝐓))))
      (listBitEncoding (permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin (textLabelCount 𝐑𝐓))) (hslot0 : ∀ a, (slot0 a : ℕ) = 0)
    (hrun : exprDecoP.run x = ((𝐞𝐯), Record.privP0I 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂 𝐄 𝐊 r) (routeRail X) (plusTrLabel X 𝐑) 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (𝐞𝐯))
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars (𝐗𝐫) 𝐖𝐒 (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀))
    (hnode : ∀ e' e, e' ∈ wordNodesFrom (𝐞𝐯) 0 0 →
      Record.privSiteMap 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r e' = some e →
      selTurns (fun a => readerCount_le_textLabelCount 𝐑𝐓 a) (𝐀𝐫.den (𝐎𝐫 e'.1)) =
        selTurns (fun a => readerCount_le_textLabelCount 𝐑𝐓 a) (𝐀𝐩.den (𝐎𝐩 e.1)))
    (hsite : ∀ {e e' : CExpr (𝐐).R.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel (𝐐).R.readerCount},
      PairReachT T hreaders code act couponOutL (𝐐).X (𝐗𝐫) (𝐰𝐬) (𝐰𝐬𝐩) letterCup 𝐜𝐮 (𝐭𝐅) y
        (oracleTurns (fun a => readerCount_le_textLabelCount 𝐑𝐓 a) 𝐀𝐩 𝐎𝐩 (Record.plusD 𝐂 (recordKit X r') r) 0)
        (Record.specNode r) (𝐒𝐒)
        (Record.plusD 𝐂 (recordKit X r') r) (Record.pubTags 𝐂 (recordKit X r') r) (𝐞𝐯)
        (Record.privTags 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r) 1 [] e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ →
      𝐒𝐒 e e' →
      SiteFrameAt T hreaders code act couponOutL (𝐐).X (𝐗𝐫) (𝐰𝐬) (𝐰𝐬𝐩) letterCup 𝐜𝐮 (𝐭𝐅) (𝐭𝐅𝐫) e e'
        ((y.drop vb).take (nVars e)) (((𝐲𝐩).drop vb').take (nVars e'))
        (((oracleTurns (fun a => readerCount_le_textLabelCount 𝐑𝐓 a) 𝐀𝐩 𝐎𝐩 (Record.plusD 𝐂 (recordKit X r') r) 0).drop
          tb).take (nTurns (𝐐).X (𝐰𝐬) letterCup e))
        (((oracleTurns (fun a => readerCount_le_textLabelCount 𝐑𝐓 a) 𝐀𝐫 𝐎𝐫 (𝐞𝐯) 0).drop tb').take
          (nTurns (𝐗𝐫) (𝐰𝐬𝐩) 𝐜𝐮 e')) ρ σ) :
    ∃ Kc : SiteCtx (𝐐).R.signature, Kc.fillL = Record.plusD 𝐂 (recordKit X r') r ∧ Kc.fillR = (𝐞𝐯) ∧
      Kc.HolesOK (𝐒𝐒) ∧ Record.StripSiteCtx 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r Kc ∧
      CtxMatch T hreaders code act couponOutL carries (𝐐).X (𝐗𝐫) (𝐰𝐬) (𝐰𝐬𝐩) letterCup 𝐜𝐮 (𝐭𝐅) (𝐭𝐅𝐫) y
        (𝐲𝐩) (oracleTurns (fun a => readerCount_le_textLabelCount 𝐑𝐓 a) 𝐀𝐩 𝐎𝐩 (Record.plusD 𝐂 (recordKit X r') r) 0)
        (oracleTurns (fun a => readerCount_le_textLabelCount 𝐑𝐓 a) 𝐀𝐫 𝐎𝐫 (𝐞𝐯) 0) Kc 0 0 0 0 1 [] ∧
      ∀ (k o : ℕ) (N : CExpr (𝐐).R.signature), (k, o, N) ∈ wordNodesFrom (𝐞𝐯) 0 0 → Kc.OffAtR 0 o →
        ∃ k', (k', Kc.offMapR 0 0 o, N) ∈ wordNodesFrom (Record.plusD 𝐂 (recordKit X r') r) 0 0 ∧
          Record.privSiteMap 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r (k, o, N) = some (k', Kc.offMapR 0 0 o, N) := by
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  have hEs := (kit_plus_root X (recordKit X r') r (𝐬𝐭) hwt hcov hroot).2
  have hfitP : OracleFits (turnCoords (𝐐).X letterCup (𝐰𝐬)) 𝐀𝐩 𝐎𝐩 (fun _ _ => True)
      (Record.plusD 𝐂 (recordKit X r') r) 0 :=
    oracleFits_tdOracleL_of_nodeData 𝐓𝐋𝐔 (𝐐).X.letterOf 𝐭𝐥 𝐡𝐫𝐝 (𝐐).X (𝐰𝐬) letterCup 𝐏𝐑 DP 𝐓𝐮 valP lifts _ 0 0
      (plusTurns_fit_kit X (routeBlocks X) (routeBanks X) (recordKit X r') r 𝐓𝐋𝐔 𝐭𝐥
        (fun y => plusWord_hmate X 𝐑 𝐱 y) (fun y l => plusWord_hdual X 𝐑 𝐱 y l) 𝐡𝐫𝐝 Mp lifts letterCup hwt hcov hEs)
  have h3 := kit_hfit_eval X cb exprDecoP r' h hp hcl NT wl varOf hflat hY slot0 vzP kappaP marksProgram turnsProgram insP tvP ivProgram
    leafFP hleafC vals₀ x ys hslot0 hrun hturnsR hE₀
  exact ctx_plus_eval_kitRail X r' h hp hcl T I laws hreaders couponOutL code act carries letterCup 𝐜𝐮 dflt y w hy
    𝐀𝐩 𝐀𝐫 𝐎𝐩 𝐎𝐫 (fun _ _ => True) 𝐐𝐫 hfitP h3 hnode hsite

end Kit

end SymPlGH.Paper.Section14Record
