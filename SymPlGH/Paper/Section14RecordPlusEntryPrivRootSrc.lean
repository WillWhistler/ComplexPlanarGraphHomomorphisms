module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivValueListP
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesSuffixS
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootHoleStrip
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootSiteCtx
public import SymPlGH.Paper.Section14RecordPlusEntryPrivSpliceInputs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivPublicStarts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTransportOffHoles
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSiteColours

/-!
# The sources of the input references of the private expression (Section 14.10,
Lemmas 14.46 and 14.47; Lemmas 14.37 and 14.43)

The decorated program of the private expression with the copies begins with the decorated program of `D⁺` at private
variables (`privP0C_eq_append`). At a transport of the evaluation expression whose travelling word is a port of a node
of `D⁺`, every letter of the input reference carries a label with the index `0` (`privP0I_inRef_lab2`): the fresh
letters by `privInLab_snd`, the letters of the travelling word as letters of `D⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (slL dlL : ℕ → Bool) (varOf : ℕ → ℕ)

/-- **The decorated program with the copies begins with the decorated program of `D⁺` at private variables.** -/
theorem privP0C_eq_append (r : Record) :
    ∃ m, Record.privP0C Cat Ev wl K starts slL dlL varOf r = Record.privPlusDeco Cat wl K varOf r ++ m := by
  unfold Record.privP0C Record.privP0 privDecoProgram privDecoPrefix
  simp only [List.append_assoc]
  exact ⟨_, rfl⟩

/-- **The letters of the input reference of a transport carry labels with the index `0`**, when its travelling word is
the word of a node of `D⁺`. -/
theorem privP0I_inRef_lab2 (r : Record) {u o : ℕ} {s t : ℕ × Bool} {x x' : ℕ}
    (he : (u, o, CExpr.table Cat.transLabel s t) ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hs : (eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).getD s.1 .empty = .cat x x')
    (hx : x < (Record.privPlusDeco Cat wl K varOf r).length) :
    ∀ k (hk : k < ((Record.privP0I Cat Ev wl K starts slL dlL varOf r).word
        ((Record.privP0C Cat Ev wl K starts slL dlL varOf r).length + 5 * u + 4)).length),
      (((Record.privP0I Cat Ev wl K starts slL dlL varOf r).word
        ((Record.privP0C Cat Ev wl K starts slL dlL varOf r).length + 5 * u + 4))[k]).2.1.2 = 0 := by
  obtain ⟨m, hm⟩ := privP0C_eq_append Cat Ev wl K starts slL dlL varOf r
  have hxP : x < (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length := by
    rw [hm, List.length_append]; omega
  have hwx : (Record.privP0C Cat Ev wl K starts slL dlL varOf r).word x =
      (Record.privPlusDeco Cat wl K varOf r).word x := by
    rw [hm]; exact DecoProgram.word_append _ _ hx
  have key : ∀ t ∈ (Record.privP0I Cat Ev wl K starts slL dlL varOf r).word
      ((Record.privP0C Cat Ev wl K starts slL dlL varOf r).length + 5 * u + 4), t.2.1.2 = 0 := by
    unfold Record.privP0I
    rw [word_inSuffix_cat_deco _ _ _ he hs hxP]
    intro t ht
    unfold inRefWord at ht
    rcases List.mem_append.mp ht with ht | ht
    · split_ifs at ht
      · rw [List.mem_singleton.mp ht]
        exact privInLab_snd Cat Ev wl K starts varOf r u o 0
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        rw [hwx] at ht'
        exact privPlusDeco_word_lab2 Cat wl K varOf r x t' ht'
    · rw [List.mem_singleton.mp ht]
      exact privInLab_snd Cat Ev wl K starts varOf r u o _
  intro k hk
  exact key _ (List.getElem_mem hk)



/-! ## The labels and values of the input references at a transport -/

section At

variable {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

/-- The site map reads the offset of a word node only. -/
theorem privSiteMap_offset (r : Record) (u o : ℕ) (N : CExpr P.R.signature) :
    Record.privSiteMap Cat Ev K starts r (u, 0, .select []) = Record.privSiteMap Cat Ev K starts r (u, o, N) := rfl

/-- **The label of a fresh letter of the input reference of a transport**, at its site: at the letter `0` of a
one-letter travelling word on a node that is no letter, the label of the letter of `x` in the decorated program of
`D⁺` at private variables; otherwise the label of the source letter at the leaf of the site. -/
theorem privInLab_at (r : Record) {u o k p x x' q : ℕ} {N : CExpr P.R.signature} {e' : ℕ × ℕ × CExpr P.R.signature}
    (hsite : Record.privSiteMap Cat Ev K starts r (u, o, N) = some e')
    (hport : Record.privInPort Cat Ev K starts r u = p)
    (hs : (Record.evalProgram Cat Ev K r).getD p .empty = .cat x x')
    (hq : (if x < Cat.n0 r.program then x else
      if (SymPlGH.Record.Direct.wordNodeCode ((Record.evalProgram Cat Ev K r).getD x .empty)).1 = 4 then
      (SymPlGH.Record.Direct.wordNodeCode ((Record.evalProgram Cat Ev K r).getD x .empty)).2.1 else x) = q) :
    Record.privInLab Cat Ev wl K starts varOf r u o k =
      if k = 0 ∧ ((Record.evalProgram Cat Ev K r).word x).length = 1 ∧
          ¬((SymPlGH.Record.Direct.wordNodeCode ((Record.evalProgram Cat Ev K r).getD q .empty)).1 = 1 ∨
            (SymPlGH.Record.Direct.wordNodeCode ((Record.evalProgram Cat Ev K r).getD q .empty)).1 = 2) then
        (decoLetterAt (Record.privPlusDeco Cat wl K varOf r) x 0).2.1
      else (varOf (Record.srcLab Cat K r e'.2.1 k).1, 0) := by
  unfold Record.privInLab
  rw [privSiteMap_offset Cat Ev K starts r u o N, hsite]
  dsimp only
  rw [hport, hs]
  have hc : SymPlGH.Record.Direct.wordNodeCode (WordNode.cat x x' : WordNode ℕ ℕ) = (3, x, x') := rfl
  simp only [hc, true_and]
  rw [hq]

/-- **The value of the decoration of the travelling word of the input reference of a transport**, at its site. -/
theorem privInVal_one (r : Record) (y : List (Fin d)) {u o p x x' q : ℕ} {b : Bool} {N : CExpr P.R.signature}
    {e' : ℕ × ℕ × CExpr P.R.signature}
    (hsite : Record.privSiteMap Cat Ev K starts r (u, o, N) = some e')
    (hport : Record.privInPort Cat Ev K starts r u = p)
    (hs : (eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).getD p .empty = .cat x x')
    (hq : (if x < Cat.n0 r.program then x else if (SymPlGH.Record.Direct.wordNodeCode
        ((eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).getD x .empty)).1 = 4 then
      (SymPlGH.Record.Direct.wordNodeCode
        ((eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).getD x .empty)).2.1 else x) = q)
    (hb : (if x < Cat.n0 r.program then false else decide ((SymPlGH.Record.Direct.wordNodeCode
        ((eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).getD x .empty)).1 = 4)) = b) :
    Record.privInVal Cat Ev wl K starts slL dlL TL hτ code varOf r y
        ((Record.privP0C Cat Ev wl K starts slL dlL varOf r).length + 5 * u + 1) =
      if ((eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).word x).length = 1 then
        (if (SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD q .empty)).1 = 1 ∨
            (SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD q .empty)).1 = 2 then
          Record.srcValM Cat K r TL hτ code y e'.2.1 0
        else Record.srcValY Cat K r TL hτ code y q b e'.2.1 *
          Record.decoProd Cat K r TL hτ code y (Record.startValOf Cat K TL hτ code r y)
            (decoLetterAt (Record.privP0C Cat Ev wl K starts slL dlL varOf r) x 0).2.2)
      else if (SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD q .empty)).1 = 1 ∨
          (SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD q .empty)).1 = 2 then 1
        else Record.srcValY Cat K r TL hτ code y q b e'.2.1 := by
  unfold Record.privInVal
  have h1 : (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length + 5 * u + 1 -
      (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length = 5 * u + 1 := by omega
  have h2 : (5 * u + 1) / 5 = u := by omega
  have h3 : (5 * u + 1) % 5 = 1 := by omega
  simp only [h1, h2, h3]
  rw [privSiteMap_offset Cat Ev K starts r u o N, hsite]
  dsimp only
  rw [hport, hs]
  have hc : SymPlGH.Record.Direct.wordNodeCode (WordNode.cat x x' : WordNode ℕ ℕ) = (3, x, x') := rfl
  simp only [hc, if_true, show (1 : ℕ) ≠ 3 from by omega, if_false]
  rw [hq, hb]

/-- **The value of the decoration of the current of the input reference of a transport**, at its site. -/
theorem privInVal_three (r : Record) (y : List (Fin d)) {u o p x x' : ℕ} {N : CExpr P.R.signature}
    {e' : ℕ × ℕ × CExpr P.R.signature}
    (hsite : Record.privSiteMap Cat Ev K starts r (u, o, N) = some e')
    (hport : Record.privInPort Cat Ev K starts r u = p)
    (hs : (eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).getD p .empty = .cat x x') :
    Record.privInVal Cat Ev wl K starts slL dlL TL hτ code varOf r y
        ((Record.privP0C Cat Ev wl K starts slL dlL varOf r).length + 5 * u + 3) =
      Record.srcValM Cat K r TL hτ code y e'.2.1
        ((eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).word x).length := by
  unfold Record.privInVal
  have h1 : (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length + 5 * u + 3 -
      (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length = 5 * u + 3 := by omega
  have h2 : (5 * u + 3) / 5 = u := by omega
  have h3 : (5 * u + 3) % 5 = 3 := by omega
  simp only [h1, h2, h3]
  rw [privSiteMap_offset Cat Ev K starts r u o N, hsite]
  dsimp only
  rw [hport, hs]
  have hc : SymPlGH.Record.Direct.wordNodeCode (WordNode.cat x x' : WordNode ℕ ℕ) = (3, x, x') := rfl
  simp only [hc, if_true]

end At

/-! ## The chains of `D⁺` spliced into the evaluation expression -/

section Kit

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐱" => concExtra X
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐂𝐚" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐫𝐤" => recordKit X Cp.tagPeriod
set_option hygiene false in
local notation "𝐬𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X Cp.tagPeriod) r
set_option hygiene false in
local notation "𝐞𝐯" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).2
set_option hygiene false in
local notation "𝐰𝐬" => Record.tws (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐰𝐬𝐩" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).1
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) (𝐰𝐬𝐩)
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)
set_option hygiene false in
local notation "𝐃𝐩" => Record.plusD (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐒𝐒" => Record.SpecSite (𝐂𝐚) ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) (𝐫𝐤) (𝐄) r
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).1
set_option hygiene false in
local notation "𝐲𝐩" => fillTuple dflt (𝐬𝐫𝐜𝐬) yP w
set_option hygiene false in
local notation "𝐭𝐮𝐫𝐧𝐬" => renameMembers (· + Record.publicM (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
  (Record.plusTurnsR (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
set_option hygiene false in
local notation "𝐏𝐩" => Record.plusP0R (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
set_option hygiene false in
local notation "𝐍𝐩" => Record.publicN (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
set_option hygiene false in
local notation "𝐥𝐞𝐚𝐟𝐏" => Record.publicLeaf (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (concTL X) (concHτ X)
  (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) r yP
set_option hygiene false in
local notation "𝐏𝐪" => Record.privP0I (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
  (Record.privVarOf (𝐬𝐫𝐜𝐬)) r
set_option hygiene false in
local notation "𝐕𝐪" => Record.privValues (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤))
  (concTL X) (concHτ X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r yP
set_option hygiene false in
local notation "𝐥𝐞𝐚𝐟𝐐" => leafOfList (concHτ X).act (concHτ X).mul (𝐕𝐪)
set_option hygiene false in
local notation "𝐭𝐮𝐫𝐧𝐬𝐪" => renameMembers (· + (𝐏𝐪).length)
  (privTurns (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) (routeRail X) (𝐂𝐚).transLabel (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
      (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
    (privDecoPrefix (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
      (Record.privIsl (𝐂𝐚) (𝐄) (𝐫𝐤) r)).length (𝐞𝐯))
set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝" => fun j : ℕ => ((concTL X).liftKinds 1 e').getD j .unit
set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝𝐏" => coordKind (concTL X) (outPC (concTL X) (𝐐).X (𝐰𝐬)) a₀ (𝐃𝐩) psC
set_option hygiene false in
local notation "𝐭𝐅" => (concTL X).liftTabF I laws (concReaders X) (𝐐).X (𝐰𝐬) couponOutL
set_option hygiene false in
local notation "𝐭𝐅𝐫" => (concTL X).liftTabF I laws (concReaders X) (𝐗) (𝐰𝐬𝐩) couponOutL
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬𝐅" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).2


set_option maxHeartbeats 8000000 in
/-- **A chain of `D⁺` from a reader to a letter of a common subterm is a chain with share steps of the evaluation
expression** at a closed record of the run (Lemma 14.47; Lemma 14.37): along the matched context of the sites,
from a letter reading the private copy of the variable, to the corresponding letter, with the same transport. -/
theorem route_privChain {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩)) (hForced : ForcedOK (𝐬𝐫𝐜𝐬𝐅) yP)
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin 𝐝) → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount} {tt tt' : List (Fin 𝐝)} {σ : TSel (𝐐).R.readerCount}
    (Kc : SiteCtx (𝐐).R.signature) (hKL : Kc.fillL = 𝐃𝐩) (hKR : Kc.fillR = 𝐞𝐯) (hHO : Kc.HolesOK (𝐒𝐒))
    (hStrip : Record.StripSiteCtx (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r Kc)
    (hM : CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩) (𝐜𝐮)
      (𝐜𝐮) tabF tabF' yP (𝐲𝐩) tt tt' Kc 0 0 0 0 1 σ)
    (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hsegS : ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd (𝐰𝐬) e oE bv jv = some v → holeBnd (𝐰𝐬𝐩) e' oE' bv jv = some v' →
        LetterChainIn (ws := (𝐰𝐬)) (passes := (plusPasses (𝐰𝐬))) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) Kc.fillL
          u s v →
        ∃ u' s', StartCorr u u' ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Kc.fillR u' s' v' ∧
          (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) ρE e' vbE' (𝐲𝐩) bv jv)⁻¹ *
              chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩))
                (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 Kc.fillR (𝐲𝐩) s' =
            (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bv jv)⁻¹ *
              chainTransport (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬))
                (outPC (concTL X) (𝐐).X (𝐰𝐬)) (𝐐).X (𝐰𝐬) 1 Kc.fillL yP s)
    (hhole : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters Kc.fillL 0 0 →
      ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
      ∀ u', StartCorr x₀ u' → (u', Record.privVarOf (𝐬𝐫𝐜𝐬) v) ∈ varLetters Kc.fillR 0 0)
    {x₀ z : ℕ × ℕ} {v : ℕ} {Φ : Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    (hv : (x₀, v) ∈ varLetters (𝐃𝐩) 0 0) (hz : Kc.OffAt 0 z.1)
    (hch : PairChainOK (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬))
      (𝐐).X (𝐰𝐬) (plusPasses (𝐰𝐬)) 1 (𝐃𝐩) yP x₀ z Φ) :
    ∃ x₀', (x₀', Record.privVarOf (𝐬𝐫𝐜𝐬) v) ∈ varLetters (𝐞𝐯) 0 0 ∧
      PairChainS (concTL X) (𝐜𝐨𝐝𝐞) (act := plusAct X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) (plusSm X 𝐑 𝐱) (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) (𝐞𝐯) (𝐲𝐩) x₀'
        (Kc.offMap 0 0 z.1, z.2) Φ := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hSiteT : ∀ (e e' : CExpr (𝐐).R.signature) (l : ℕ) (s t : ℕ × Bool), (𝐒𝐒) e e' → e' = .table l s t →
      l = plusTrLabel X 𝐑 := fun e e' l s t hS he =>
    specSite_not_table (𝐂𝐚) (𝐄) (𝐫𝐤) r _ (fun l : ℕ => l = plusTrLabel X 𝐑) e e' l s t hS he
  obtain ⟨more, hmore⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
  have hEpS := (kit_plus_root X (𝐫𝐤) r (𝐬𝐭) hwt hcov hroot).2
  obtain ⟨⟨Ep, psp⟩, hEp⟩ := Option.isSome_iff_exists.mp hEpS
  have hσ : ∀ s c, (concTL X).σ ((𝐐).X.letterOf ((𝐂𝐚).colourLetter s c)) = 1 := fun s c => by
    rw [kitCatalogue_colourLetter X (routeBlocks X) (routeBanks X) s c]
    exact kit_sigma_colour X 𝐑 𝐱 s c
  have hseg := route_hseg X H _ h rfl couponOutL carries dflt yP w hyl hForced
    (Option.isSome_iff_exists.mpr ⟨_, evalClosed_spec X H x h⟩) Kc hKL hKR hHO hStrip hM
  have hEpK : CExpr.expandVars (𝐐).X (𝐰𝐬) Kc.fillL = some (Ep, psp) := by rw [hKL]; exact hEp
  obtain ⟨-, -, hcrossP, hfree⟩ := privCtx_premises X (routeBlocks X) (routeBanks X) (𝐰𝐬𝐩) Kc (𝐰𝐬) more hmore
    hEpK (holesNotAtoms_specSite (𝐂𝐚) (𝐄) (𝐫𝐤) r _ hHO)
  have hvL : (x₀, v) ∈ varLetters Kc.fillL 0 0 := by rw [hKL]; exact hv
  have hchL : PairChainOK (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬))
      (outPC (concTL X) (𝐐).X (𝐰𝐬)) (𝐐).X (𝐰𝐬) (plusPasses (𝐰𝐬)) 1 Kc.fillL yP x₀ z Φ := by rw [hKL]; exact hch
  have hvOff : Kc.OffAt 0 x₀.1 → ((Kc.offMap 0 0 x₀.1, x₀.2), Record.privVarOf (𝐬𝐫𝐜𝐬) v) ∈ varLetters Kc.fillR 0 0 := by
    intro hx
    have H1 := privVarOf_root_outcome X Cp.tagPeriod hinv hplus hcl hSiteT Kc hHO hKL hKR x₀ v hx hvL
    rw [hKL, hKR] at H1
    rw [H1.2.2]
    exact varLetters_ctx Kc 0 0 0 0 x₀ v hx hvL
  have hsort : ∀ (a : Fin (plusTDatum X 𝐑 𝐱).letters),
      LeafEntry (concTL X) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬)) (𝐐).X (𝐰𝐬) 1 Kc.fillL 0 x₀ a →
      ∀ (u' : ℕ × ℕ) (a₁ : Fin (plusTDatum X 𝐑 𝐱).letters), (u', Record.privVarOf (𝐬𝐫𝐜𝐬) v) ∈ varLetters Kc.fillR 0 0 →
        LeafEntry (concTL X) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 Kc.fillR 0 u' a₁ →
        (plusTDatum X 𝐑 𝐱).letterSort a₁ = (plusTDatum X 𝐑 𝐱).letterSort a := by
    intro a ha u' a₁ hu ha₁
    rw [hKL] at ha
    rw [hKR] at hu ha₁
    rw [kit_leafEntry_privVarOf X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤)
      (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward more hmore (fun l : ℕ => l = plusTrLabel X 𝐑)
      hwt hcov hsQ hsP hEpS (privLetterOf_eq X (routeBlocks X) (routeBanks X)) hv hu ha ha₁]
  obtain ⟨x₀', hx', hc'⟩ := pairChainS_of_public (privLetterOf_eq X (routeBlocks X) (routeBanks X)) hM hcrossP hfree
    hseg StartCorr hsegS hvL hz hchL hvOff (fun e e' vbE vbE' ρE oE oE' hH h1 h2 u' hu' =>
      hhole x₀ v hvL e e' vbE vbE' ρE oE oE' hH h1 h2 u' hu') hsort
  refine ⟨x₀', ?_, ?_⟩
  · exact hKR ▸ hx'
  · exact hKR ▸ hc'

theorem getD_cons_drop_one {α : Type} (Lv : List α) (d : α) {h : ℕ} (hh : 0 < h) :
    (d :: Lv.drop 1).getD h d = Lv.getD h d := by
  cases h with
  | zero => omega
  | succ n => simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]

theorem getD_cons_drop_length {α : Type} (Lv : List α) (d : α) : (d :: Lv.drop 1).getD Lv.length d = d := by
  rcases Lv with _ | ⟨a, Lv⟩
  · rfl
  · simp only [List.length_cons, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    exact List.getD_eq_default _ _ (le_refl _)

set_option maxHeartbeats 16000000 in
/-- **The labels and the letter-wise values of the input reference of a transport of the evaluation expression** at
a closed record of the run (Lemmas 14.46 and 14.47; Lemmas 14.37 and 14.43): its letters
carry labels with the index `0` (`privP0I_inRef_lab2`), and at a public tuple with the forced values of the comparison
and the private tuple filled from it they have their letter-wise values along chains with share steps of the
evaluation expression, with the values of the private expression at the public tuple. The transport lies in a common subterm of
the context of the sites, so it is a transport of `D⁺` with the same source `.cat x x'`, `x` the port `(q, b)`: the
letters of `x` for a flattened `q` and the name of one letter are reached from the names of `q` (`namesAt_transport`),
the fresh letter of a letter `q` and the current from the starts of their runs (`srcStart_chain`), spliced into the
evaluation expression (`route_privChain`). -/
theorem route_srcInputs {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩)) (hForced : ForcedOK (𝐬𝐫𝐜𝐬𝐅) yP)
    (Lv : List ((plusTDatum X 𝐑 𝐱).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm 𝐕)) (hLv : Lv = 𝐕𝐪)
    {u o : ℕ} {s t' : ℕ × Bool}
    (he : (u, o, CExpr.table (plusTrLabel X 𝐑) s t') ∈ wordNodesFrom (𝐞𝐯) 0 0) :
    (∀ k (hk : k < ((𝐏𝐪).word ((Record.privP0C (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
        (Record.privVarOf (𝐬𝐫𝐜𝐬)) r).length + 5 * u + 4)).length),
      (((𝐏𝐪).word ((Record.privP0C (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
        (Record.privVarOf (𝐬𝐫𝐜𝐬)) r).length + 5 * u + 4))[k]).2.1.2 = 0) ∧
    SrcChainsS (concHτ X) (𝐜𝐨𝐝𝐞) (𝐗) (𝐰𝐬𝐩) (𝐏𝐒) (𝐏𝐪)
      (pairValue (concHτ X).act (concHτ X).mul (leafBase Lv.length) (leafOfList (concHτ X).act (concHτ X).mul Lv))
      (plusSm X 𝐑 𝐱) (𝐜𝐮) (𝐓𝐓) (𝐞𝐯) (𝐲𝐩) o
      ((Record.privP0C (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
        (Record.privVarOf (𝐬𝐫𝐜𝐬)) r).length + 5 * u + 4) Lv.length := by
  haveI : @RecordDatum.PrincipalReaders (𝐐).L (plusTDatum X 𝐑 𝐱) := concPrincipal X
  set P0 := Record.privP0C (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privVarOf (𝐬𝐫𝐜𝐬)) r with hP0
  set Pd := Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r with hPd
  set pv := pairValue (concHτ X).act (concHτ X).mul (leafBase Lv.length) (leafOfList (concHτ X).act (concHτ X).mul Lv)
    with hpvD
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hplus hcl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hflatT, hf, ha, -, -, -⟩ := publicStarts_facts X H.concrete h
  obtain ⟨hn0, htyp, hpass, hspec⟩ := publicStartHyps_concrete X H.concrete h
  have hflat : (𝐂𝐚).flat r.program = flatD (routeBlocks X).wl r.program := hf r.program
  obtain ⟨Kc, hKL, hKR, hHO, hStrip, hMc, hS, -, hsegS, hhole, -⟩ := privSiteCtx_route X H h
    (plusTypedImage X 𝐑 𝐱) (plusTD_laws X 𝐑 𝐱) (fun _ _ _ s => s) (fun _ => false) dflt yP w hyl hForced
  have hoff := kit_transport_offAtR X (routeBlocks X) (routeBanks X) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r hsP hsQ hStrip hKR he
  obtain ⟨k', hk', hsite⟩ := hS u o _ he hoff
  obtain ⟨hOffL, hoo⟩ := SiteCtx.offAt_offMapR Kc 0 0 o hoff
  set o' := Kc.offMapR 0 0 o with ho'
  have hD : (o', CExpr.table (plusTrLabel X 𝐑) s t') ∈ leavesFrom (𝐃𝐩) 0 := mem_leavesFrom_of_wordNodes _ hk'
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  obtain ⟨-, q₁, b₁, a, hq₁, ha₁, hnode, -⟩ := plusD_table_src (𝐂𝐚) (𝐫𝐤) r htr hwt hcov hD
  set xx := (𝐂𝐚).portNode r.program q₁ b₁ with hxx
  set xx' := (𝐂𝐚).leafAddr r.program a with hxx'
  have hsA := plusD_table_srcAddr (𝐂𝐚) (𝐫𝐤) r hwt hcov hD
  have hpn := (𝐂𝐚).portNode_lt r.program q₁ hq₁ b₁
  have hn01 := PlusCatalogue.n0_lt_n1 (Cat := 𝐂𝐚) (ws := r.program)
  have hs1 : s.1 < (𝐰𝐬).length := by
    by_contra hc
    rw [List.getD_eq_default _ _ (by omega)] at hnode
    cases hnode
  have hxs : xx < s.1 := by omega
  -- the programs extend `D⁺`
  obtain ⟨more, hmore⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
  have hW : (𝐰𝐬𝐩) = (𝐰𝐬) ++ more := hmore
  obtain ⟨m2, hm2⟩ := eraseDecorated_privP0C (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privVarOf (𝐬𝐫𝐜𝐬)) r hflat
  have hEP : eraseDecorated P0 = (𝐰𝐬) ++ (more ++ m2) := by
    rw [hm2]; show Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r ++ m2 = _; rw [hmore, List.append_assoc]; rfl
  have hEv : Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r = (𝐰𝐬) ++ more := hmore
  have hgetE : ∀ i, i < (𝐰𝐬).length → (eraseDecorated P0).getD i .empty = (𝐰𝐬).getD i .empty := fun i hi => by
    rw [hEP, List.getD_append _ _ _ _ hi]
  have hgetV : ∀ i, i < (𝐰𝐬).length → (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r).getD i .empty = (𝐰𝐬).getD i .empty :=
    fun i hi => by rw [hEv, List.getD_append _ _ _ _ hi]
  have hgetW : ∀ i, i < (𝐰𝐬).length → (𝐰𝐬𝐩).getD i .empty = (𝐰𝐬).getD i .empty := fun i hi => by
    rw [hW, List.getD_append _ _ _ _ hi]
  have hwordE : ∀ i, i < (𝐰𝐬).length → (eraseDecorated P0).word i = (𝐰𝐬).word i := fun i hi => by
    rw [hEP]; exact WordProgram.word_append _ _ hi
  have hwordV : ∀ i, i < (𝐰𝐬).length → (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r).word i = (𝐰𝐬).word i := fun i hi => by
    rw [hEv]; exact WordProgram.word_append _ _ hi
  have hwordW : ∀ i, i < (𝐰𝐬).length → (𝐰𝐬𝐩).word i = (𝐰𝐬).word i := fun i hi => by
    rw [hW]; exact WordProgram.word_append _ _ hi
  have hxl : xx < (𝐰𝐬).length := by omega
  have hsE : (eraseDecorated P0).getD s.1 .empty = .cat xx xx' := by rw [hgetE _ hs1]; exact hnode
  have hsV : (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r).getD s.1 .empty = .cat xx xx' := by rw [hgetV _ hs1]; exact hnode
  have hport : Record.privInPort (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r u = s.1 :=
    privInPort_of_mem (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r he
  -- the decorated program of `D⁺` in the private one
  have hPdl : xx < (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r).length := by
    rw [length_privPlusDeco, length_plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r hflat]; exact hxl
  obtain ⟨mP, hmP⟩ := privP0C_eq_append (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privVarOf (𝐬𝐫𝐜𝐬)) r
  have hxP : xx < P0.length := by rw [hP0, hmP, List.length_append]; omega
  have hwP : P0.word xx = (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r).word xx := by
    rw [hP0, hmP]; exact DecoProgram.word_append _ _ hPdl
  have hwP' : P0.word xx = (Pd.word xx).map (relabelLetterD fun p => (Record.privVarOf (𝐬𝐫𝐜𝐬) p.1, p.2)) := by
    rw [hwP, word_privPlusDeco]
  -- the source of the transport in `D⁺`
  obtain ⟨q, b, hq, hxq, hnames, hstart⟩ := transport_src_concrete X H.concrete h yP [] hk' hnode
  set len := ((𝐰𝐬).word xx).length with hlen
  have hqx : q ≤ xx := by
    rw [hxq]; cases b
    · simp [PlusCatalogue.portNode]
    · simp only [PlusCatalogue.portNode, PlusCatalogue.dualAddr, ↓reduceIte]; omega
  have hql : q < (𝐰𝐬).length := by omega
  -- reading the port: `q` and `b` back from the node `x`
  have hdec : ∀ E : WordProgram, E.getD xx .empty = (𝐰𝐬).getD xx .empty →
      (if xx < (𝐂𝐚).n0 r.program then xx else
        if (SymPlGH.Record.Direct.wordNodeCode (E.getD xx .empty)).1 = 4 then
          (SymPlGH.Record.Direct.wordNodeCode (E.getD xx .empty)).2.1 else xx) = q ∧
      (if xx < (𝐂𝐚).n0 r.program then false else
        decide ((SymPlGH.Record.Direct.wordNodeCode (E.getD xx .empty)).1 = 4)) = b := by
    intro E hE
    rw [hE]
    cases b with
    | false =>
      have hxe : xx = q := by rw [hxq]; simp [PlusCatalogue.portNode]
      rw [hxe]
      by_cases h0 : q < (𝐂𝐚).n0 r.program
      · simp [h0]
      · have hmid := PlusCatalogue.getD_srcMid (Cat := 𝐂𝐚) r.program (q := q) (by omega) hq
        have hc4 : (SymPlGH.Record.Direct.wordNodeCode ((𝐰𝐬).getD q .empty)).1 ≠ 4 := by
          rcases hmid with hm | ⟨c, dd, hm⟩
          · have hm' : (𝐰𝐬).getD q .empty = .empty := hm
            rw [hm']; simp [SymPlGH.Record.Direct.wordNodeCode]
          · have hm' : (𝐰𝐬).getD q .empty = .letter c dd := hm
            rw [hm']; cases dd <;> simp [SymPlGH.Record.Direct.wordNodeCode]
        exact ⟨by rw [if_neg h0, if_neg hc4], by rw [if_neg h0]; exact decide_eq_false hc4⟩
    | true =>
      have hxe : xx = (𝐂𝐚).dualAddr r.program q := by rw [hxq]; simp [PlusCatalogue.portNode]
      have h0 : ¬ xx < (𝐂𝐚).n0 r.program := by
        rw [hxe]; simp only [PlusCatalogue.dualAddr]; omega
      have hdu : (𝐰𝐬).getD xx .empty = .dual q := by
        rw [hxe]; exact PlusCatalogue.getD_dualAddr (Cat := 𝐂𝐚) r.program q hq
      rw [hdu]
      simp [h0, SymPlGH.Record.Direct.wordNodeCode]
  -- the code of the node `q`
  have hqcN : q < (𝐂𝐚).n0 r.program → 0 < len →
      ¬((SymPlGH.Record.Direct.wordNodeCode ((𝐰𝐬).getD q .empty)).1 = 1 ∨
        (SymPlGH.Record.Direct.wordNodeCode ((𝐰𝐬).getD q .empty)).1 = 2) := by
    intro hq0 hpos
    obtain ⟨C, -, -, hdr, -, -, -⟩ := hnames hq0 hpos
    have htop : ∃ i, (𝐂𝐚).flatAddr r.program i = q := by
      by_contra hn
      push_neg at hn
      rw [Record.directRoots_nonTop hcov hflatT.1 hn] at hdr
      cases hdr
    obtain ⟨i, hi⟩ := htop
    have hg : (𝐰𝐬).getD q .empty = (flatD (routeBlocks X).wl r.program).getD
        (flatAddrD (routeBlocks X).wl r.program i) .empty := by
      rw [tws_getD_flat (𝐂𝐚) (𝐫𝐤) r hq0, hf, ← hi, ha]
    rw [hg]
    have hnl := fun c o => flatD_flatAddrD_not_letter (routeBlocks X).wl r.program i (c := c) (o := o)
    generalize (flatD (routeBlocks X).wl r.program).getD (flatAddrD (routeBlocks X).wl r.program i) .empty = nd at hnl ⊢
    cases nd with
    | letter c o => exact absurd rfl (hnl c o)
    | _ => simp [SymPlGH.Record.Direct.wordNodeCode]
  have hqcL : (𝐂𝐚).n0 r.program ≤ q → len = 1 →
      ((SymPlGH.Record.Direct.wordNodeCode ((𝐰𝐬).getD q .empty)).1 = 1 ∨
        (SymPlGH.Record.Direct.wordNodeCode ((𝐰𝐬).getD q .empty)).1 = 2) := by
    intro hq0 h1
    have hmid := PlusCatalogue.getD_srcMid (Cat := 𝐂𝐚) r.program hq0 hq
    have hqw : ((𝐰𝐬).word q).length = len := by
      cases b with
      | false => rw [hlen, hxq]; simp [PlusCatalogue.portNode]
      | true =>
        have hd : (𝐰𝐬).getD ((𝐂𝐚).portNode r.program q true) .empty = .dual q :=
          PlusCatalogue.getD_dualAddr (Cat := 𝐂𝐚) r.program q hq
        have hlt : q < (𝐂𝐚).portNode r.program q true := by
          simp only [PlusCatalogue.portNode, PlusCatalogue.dualAddr, ↓reduceIte]; omega
        rw [hlen, hxq, word_eq_readBefore _ ((𝐂𝐚).portNode r.program q true), hd]
        simp [WordNode.read, hlt, length_dualWord]
    rcases hmid with hm | ⟨c, dd, hm⟩
    · exfalso
      have hm' : (𝐰𝐬).getD q .empty = .empty := hm
      have h0 : ((𝐰𝐬).word q).length = 0 := by
        rw [word_eq_readBefore _ q, hm']; rfl
      omega
    · have hm' : (𝐰𝐬).getD q .empty = .letter c dd := hm
      rw [hm']
      cases dd <;> simp [SymPlGH.Record.Direct.wordNodeCode]
  -- the values
  have hpvm : pv Lv.length = 1 := by
    rw [hpvD, pairValue_leafBase_list]; exact getD_cons_drop_length _ _
  have hpvh : ∀ hh, 0 < hh → pv hh = (𝐕𝐪).getD hh 1 := by
    intro hh hpos
    rw [hpvD, pairValue_leafBase_list, getD_cons_drop_one _ _ hpos, hLv]
  have hu : u < nWord (𝐞𝐯) := by
    obtain ⟨hl, -⟩ := getElem_wordNodesFrom _ he
    rw [length_wordNodesFrom] at hl; exact hl
  have hPIl : (𝐏𝐪).length = P0.length + 5 * nWord (𝐞𝐯) := by
    unfold Record.privP0I; rw [List.length_append, length_inSuffix]
  have hpdle : (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r).length ≤ P0.length := by
    rw [hP0, hmP, List.length_append]; omega
  have hpvIn : ∀ j, j < 5 → 0 < j → pv (P0.length + 5 * u + j) =
      Record.privInVal (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤)) (concTL X) (concHτ X)
        (𝐜𝐨𝐝𝐞) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r yP (P0.length + 5 * u + j) := by
    intro j hj hj0
    have hge : P0.length ≤ P0.length + 5 * u + j := by omega
    have hlt : P0.length + 5 * u + j < (𝐏𝐪).length := by rw [hPIl]; omega
    rw [hpvh _ (by omega)]
    exact privValues_in (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤)) (concTL X)
      (concHτ X) (𝐜𝐨𝐝𝐞) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r yP hge hlt hpdle
  have hdecoP : ∀ t ∈ P0.word xx, decoPairU (concHτ X).act (concHτ X).mul pv t =
      Record.decoProd (𝐂𝐚) (𝐫𝐤) r (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) yP
        (Record.startValOf (𝐂𝐚) (𝐫𝐤) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP) t.2.2 := by
    intro t ht
    unfold decoPairU Record.decoProd
    congr 1
    refine List.map_congr_left fun hh hmem => ?_
    rw [hwP] at ht
    have hd1 := mem_decos_of_word _ xx t ht hh hmem
    rw [decos_privPlusDeco] at hd1
    have hd2 : hh ∈ (Record.plusP0R (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).decos := by
      unfold Record.plusP0R; rw [decos_append]; exact List.mem_append_left _ hd1
    obtain ⟨hpos, hlt⟩ := Record.decos_plusP0R hd2
    rw [hpvh _ hpos, privValues_plusDeco (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤))
      (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r yP (by rw [length_privPlusDeco]; exact hlt)]
    unfold Record.decoVals
    rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
    simp only [List.getElem_map, List.getElem_range]
  have hlenmid : (𝐂𝐚).n0 r.program ≤ q → len ≤ 1 := by
    intro hq0
    have hmid := PlusCatalogue.getD_srcMid (Cat := 𝐂𝐚) r.program hq0 hq
    have hqw : ((𝐰𝐬).word q).length = len := by
      cases b with
      | false => rw [hlen, hxq]; simp [PlusCatalogue.portNode]
      | true =>
        have hd : (𝐰𝐬).getD ((𝐂𝐚).portNode r.program q true) .empty = .dual q :=
          PlusCatalogue.getD_dualAddr (Cat := 𝐂𝐚) r.program q hq
        have hlt : q < (𝐂𝐚).portNode r.program q true := by
          simp only [PlusCatalogue.portNode, PlusCatalogue.dualAddr, ↓reduceIte]; omega
        rw [hlen, hxq, word_eq_readBefore _ ((𝐂𝐚).portNode r.program q true), hd]
        simp [WordNode.read, hlt, length_dualWord]
    rw [← hqw, word_eq_readBefore _ q]
    rcases hmid with hm | ⟨c, dd, hm⟩
    · have hm' : (𝐰𝐬).getD q .empty = .empty := hm
      rw [hm']; simp [WordNode.read]
    · have hm' : (𝐰𝐬).getD q .empty = .letter c dd := hm
      rw [hm']; simp [WordNode.read]
  -- the names of a flattened node at the letters of `x`, spliced
  have hPxl : (Pd.word xx).length = len := by
    rw [← List.length_map (f := Prod.fst), word_eraseDecorated,
      eraseDecorated_recordPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r hflat]
    rfl
  have hP0l : (P0.word xx).length = len := by rw [hwP', List.length_map, hPxl]
  have hnameChain : q < (𝐂𝐚).n0 r.program → ∀ k (hk : k < (P0.word xx).length), ∃ x₀,
      (x₀, ((P0.word xx)[k]).2.1.1) ∈ varLetters (𝐞𝐯) 0 0 ∧
      PairChainS (concTL X) (𝐜𝐨𝐝𝐞) (act := plusAct X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) (plusSm X 𝐑 𝐱) (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) (𝐞𝐯) (𝐲𝐩) x₀
        (o, k) (listHom (concHτ X).act (concHτ X).mul
          (Record.srcValY (𝐂𝐚) (𝐫𝐤) r (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) yP q b o' *
            Record.decoProd (𝐂𝐚) (𝐫𝐤) r (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) yP
              (Record.startValOf (𝐂𝐚) (𝐫𝐤) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP) ((P0.word xx)[k]).2.2)) := by
    intro hq0 k hk
    obtain ⟨C, hC, hN, hB, -, -, hdw⟩ := hnames hq0 (by omega)
    simp only [List.append_nil] at hdw
    have hlq : (Pd.word q).length = Record.flen (𝐂𝐚) (𝐫𝐤) r q :=
      length_word_plusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r hflat q
    have hkx : k < (decoWordAt Pd q (!b)).length := by rw [← hdw, hPxl, ← hP0l]; exact hk
    have hkq : k < Record.flen (𝐂𝐚) (𝐫𝐤) r q := by
      rw [length_decoWordAt] at hkx
      have : Pd.len q = Record.flen (𝐂𝐚) (𝐫𝐤) r q := by
        show (Pd.word q).length = _
        rw [hlq]
      omega
    obtain ⟨x₀, hv, hch⟩ := namesAt_transport (𝐂𝐚) (𝐫𝐤) r (routeBlocks X).wl (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) htr hcov
      htyp hpass (plusLifts_mate X 𝐑 𝐱) (fun l x => plusLifts_dual X 𝐑 𝐱 l x) (plusTDatum_sort_dual X 𝐑 𝐱) hspec yP
      (Record.startValR (𝐂𝐚) (𝐫𝐤) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP) hq0 hC hN hB k hkq
    obtain ⟨x₀', hx', hc'⟩ := route_privChain X H h (fun _ _ _ s => s) (fun _ => false) dflt yP w hyl hForced Kc hKL
      hKR hHO hStrip hMc _ hsegS hhole hv hOffL hch
    rw [hoo] at hc'
    have hsnd := decoWordAt_getD_snd Pd q (!b) (i := k) (by rw [hlq]; exact hkq)
    rw [hlq] at hsnd
    have hif : (if (!b) = true then k else Record.flen (𝐂𝐚) (𝐫𝐤) r q - 1 - k) =
        (if b then Record.flen (𝐂𝐚) (𝐫𝐤) r q - 1 - k else k) := by cases b <;> rfl
    rw [hif] at hsnd
    have hkP : k < (Pd.word xx).length := by omega
    have hget : (P0.word xx)[k] =
        relabelLetterD (fun p => (Record.privVarOf (𝐬𝐫𝐜𝐬) p.1, p.2)) ((Pd.word xx)[k]) := by
      simp only [hwP', List.getElem_map]
    have hgetd : ((Pd.word xx)[k]).2 =
        ((Pd.word q).getD (if b then Record.flen (𝐂𝐚) (𝐫𝐤) r q - 1 - k else k) dfltDecoLetter).2 := by
      rw [← List.getD_eq_getElem _ portDflt hkP, hdw]
      exact hsnd
    refine ⟨x₀', ?_, ?_⟩
    · rw [hget]
      simp only [relabelLetterD]
      rw [congrArg (fun z => z.1.1) hgetd]
      exact hx'
    · rw [hget]
      simp only [relabelLetterD]
      rw [congrArg (fun z => z.2) hgetd]
      exact hc'
  -- the labels and values at the transport
  have hdE := hdec (eraseDecorated P0) (hgetE _ hxl)
  have hdV := hdec (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) (hgetV _ hxl)
  have hlenE : ((eraseDecorated P0).word xx).length = len := by rw [hwordE _ hxl]
  have hlenV : ((Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r).word xx).length = len := by rw [hwordV _ hxl]
  have hqcV : (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r).getD q .empty = (𝐰𝐬).getD q .empty := hgetV _ hql
  have hlab := fun k => privInLab_at (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r (k := k)
    hsite hport hsV hdV.1
  have hval1 := privInVal_one (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privVarOf (𝐬𝐫𝐜𝐬)) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP hsite hport hsE hdE.1 hdE.2
  have hval3 := privInVal_three (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privVarOf (𝐬𝐫𝐜𝐬)) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP hsite hport hsE
  rw [hqcV] at hlab
  have hstartChain : ∀ k, (Record.srcWalk (𝐂𝐚) (𝐫𝐤) r o' k).isSome → ∃ x₀,
      (x₀, Record.privVarOf (𝐬𝐫𝐜𝐬) (Record.srcLab (𝐂𝐚) (𝐫𝐤) r o' k).1) ∈ varLetters (𝐞𝐯) 0 0 ∧
      PairChainS (concTL X) (𝐜𝐨𝐝𝐞) (act := plusAct X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) (plusSm X 𝐑 𝐱) (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) (𝐞𝐯) (𝐲𝐩) x₀
        (o, k) (listHom (concHτ X).act (concHτ X).mul (Record.srcValM (𝐂𝐚) (𝐫𝐤) r (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) yP o' k)) := by
    intro k hw
    obtain ⟨x₀, hv, hch⟩ := srcStart_chain (𝐂𝐚) (𝐫𝐤) r (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) htr hcov hn0 htyp hpass
      (plusLifts_mate X 𝐑 𝐱) (fun l x => plusLifts_dual X 𝐑 𝐱 l x) (plusTDatum_sort_dual X 𝐑 𝐱) hspec yP hw
    obtain ⟨x₀', hx', hc'⟩ := route_privChain X H h (fun _ _ _ s => s) (fun _ => false) dflt yP w hyl hForced Kc hKL
      hKR hHO hStrip hMc _ hsegS hhole hv hOffL hch
    rw [hoo] at hc'
    exact ⟨x₀', hx', hc'⟩
  refine ⟨privP0I_inRef_lab2 (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privVarOf (𝐬𝐫𝐜𝐬)) r he hsE hPdl, ?_⟩
  show SrcChainsS (concHτ X) (𝐜𝐨𝐝𝐞) (𝐗) (𝐰𝐬𝐩) (𝐏𝐒) (P0 ++ inSuffix (eraseDecorated P0) (𝐂𝐚).transLabel P0.length
      (Record.privInLab (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r) (𝐞𝐯)) pv
    (plusSm X 𝐑 𝐱) (𝐜𝐮) (𝐓𝐓) (𝐞𝐯) (𝐲𝐩) o (P0.length + 5 * u + 4) Lv.length
  refine srcChainsS_inSuffix_split (concHτ X) (𝐜𝐨𝐝𝐞) (𝐗) (𝐰𝐬𝐩) (𝐏𝐒) pv (plusSm X 𝐑 𝐱) (𝐜𝐮) (𝐓𝐓)
    (eraseDecorated P0) (𝐂𝐚).transLabel P0 _ (𝐞𝐯) (𝐲𝐩) he hsE hxP (word_eraseDecorated P0 xx) Lv.length
    (q < (𝐂𝐚).n0 r.program) ?_ ?_ ?_ ?_
  · -- the letters of `x`, not one letter
    intro h1 k hk
    rw [hlenE] at h1
    have hq0 : q < (𝐂𝐚).n0 r.program := by
      by_contra hn
      have := hlenmid (by omega)
      rw [hP0l] at hk
      omega
    obtain ⟨x₀, hv, hc⟩ := hnameChain hq0 k hk
    refine ⟨x₀, hv, ?_⟩
    rw [hpvm, one_mul, hpvIn 1 (by omega) (by omega), hval1, if_neg (by rw [hlenE]; exact h1),
      if_neg (hqcN hq0 (by rw [hP0l] at hk; omega)), hdecoP _ (List.getElem_mem hk)]
    exact hc
  · -- a name of one letter
    intro h1 hn hk
    rw [hlenE] at h1
    have hk0 : 0 < (P0.word xx).length := hk
    have hdl : decoLetterAt (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r) xx 0 =
        (P0.word xx)[0] := by
      unfold decoLetterAt; rw [← hwP, List.getD_eq_getElem _ _ hk0]
    have hdl' : decoLetterAt P0 xx 0 = (P0.word xx)[0] := by
      unfold decoLetterAt; rw [List.getD_eq_getElem _ _ hk0]
    refine ⟨?_, ?_⟩
    · rw [hlab 0, if_pos ⟨rfl, by rw [hlenV]; exact h1, hqcN hn (by omega)⟩, hdl]
    · obtain ⟨x₀, hv, hc⟩ := hnameChain hn 0 hk0
      refine ⟨x₀, hv, ?_⟩
      rw [hpvm, one_mul, hpvIn 1 (by omega) (by omega), hval1, if_pos (by rw [hlenE]; exact h1),
        if_neg (hqcN hn (by omega)), hdl']
      exact hc
  · -- a fresh start of a run at a letter node
    intro h1 hn
    rw [hlenE] at h1
    have hq0 : (𝐂𝐚).n0 r.program ≤ q := by omega
    obtain ⟨x₀, hv, hc⟩ := hstartChain 0 (hstart hq0 h1)
    refine ⟨x₀, ?_, ?_⟩
    · rw [hlab 0, if_neg (fun hc' => hc'.2.2 (hqcL hq0 h1))]
      exact hv
    · rw [hpvm, one_mul, hpvIn 1 (by omega) (by omega), hval1, if_pos (by rw [hlenE]; exact h1),
        if_pos (hqcL hq0 h1)]
      exact hc
  · -- the current
    have hnce := kit_not_colourHead_privSiteMap X (routeBlocks X) (routeBanks X) (𝐄) (𝐫𝐤) (𝐬𝐭) r hwt hcov rfl hsP hsQ
      he hsite (Or.inr ⟨_, _, _, rfl⟩)
    have hw := srcWalk_current_concrete X H.concrete h hk' hnce hnode
    obtain ⟨x₀, hv, hc⟩ := hstartChain _ hw
    rw [hlenE]
    refine ⟨x₀, ?_, ?_⟩
    · rw [hlab len, if_neg (fun hc' => by rw [hlenV] at hc'; omega)]
      exact hv
    · rw [hpvm, one_mul, hpvIn 3 (by omega) (by omega), hval3, hlenE]
      exact hc

end Kit

end SymPlGH.Paper.Section14Record
