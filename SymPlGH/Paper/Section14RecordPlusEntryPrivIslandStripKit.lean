module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripHole
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripTreeKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripRootValid
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripRootPorts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLKit

/-!
# Every strip of an island core is reached along a chain following the value of its cup, at the kit (Section 14.10,
Lemma 14.47; Lemma 14.37)

At the kit of the route, let a hole of a matched context of the first filling hold a covered detached node of `D⁺` and
the hole of the second filling its island core, read at tuples matched on the island sites with the bank start. The
tree of the node and the enlarged tree of the island core have their strips matched (`kit_sRel_tree`), the tuples
split into those of the tree and of the enlarged tree (`validT_detached_root`), and every letter of the target of the
tree is joined to the letter at its place of the target of the node by a chain of move `1` (the crossing of the colour
wire and the equality tensor, `detachedTree_chain`). A strip table of the island core on the target `F Q Fᵛ` over the
source `Q` has the word `F` of the strip as its far word (`stripIn_placed`). So every far letter `k` of the strip `n`
of the island core is reached from every start whose chains splice, along a chain following the value of the chain to
the letter `k` of the cup `2n + 1` of the node (`kit_stripBranch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Legs

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem cupOffs_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true) :
    ∀ (o : ℕ) (w : Word) (o' : ℕ), cupOffs (Cat.readsAt ws lg o w) o' = []
  | _, [], _ => by simp [PlusCatalogue.readsAt, cupOffs, leavesFrom]
  | o, a :: rest, o' => by
      simp only [PlusCatalogue.readsAt, cupOffs_tensor, cupOffs_readsAt lg hlg (o + 1) rest, List.append_nil]
      have := hlg o a
      generalize lg o a = c at this
      cases c <;> simp_all [legPiece, cupOffs, leavesFrom]

theorem stripOffs_readsAt (stripL : ℕ → Bool) (lg : ℕ → Letter → CExpr P.R.signature)
    (hlg : ∀ o a, legPiece (lg o a) = true) :
    ∀ (o : ℕ) (w : Word) (o' : ℕ), stripOffs stripL (Cat.readsAt ws lg o w) o' = []
  | _, [], _ => by simp [PlusCatalogue.readsAt, stripOffs, leavesFrom]
  | o, a :: rest, o' => by
      simp only [PlusCatalogue.readsAt, stripOffs_tensor, stripOffs_readsAt stripL lg hlg (o + 1) rest,
        List.append_nil]
      have := hlg o a
      generalize lg o a = c at this
      cases c <;> simp_all [legPiece, stripOffs, leavesFrom]

theorem cupOffs_wrapOcc (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true)
    (k : Fin P.R.signature.coupons) (u v : Word) : cupOffs (Cat.wrapOcc ws lg k u v) 0 = [] := by
  simp only [PlusCatalogue.wrapOcc, cupOffs_comp, cupOffs_readsAt Cat ws lg hlg, List.nil_append, List.append_nil]
  simp [cupOffs, leavesFrom]

end Legs

theorem length_slice {α : Type} (l : List α) (a N : ℕ) (h : a + N ≤ l.length) : ((l.drop a).take N).length = N := by
  simp only [List.length_take, List.length_drop]
  omega

theorem slice_mid_strip {α : Type} (l : List α) (a N : ℕ) (pre mid post : List α)
    (h : (l.drop a).take N = pre ++ mid ++ post) (hN : a + N ≤ l.length) :
    (l.drop (a + pre.length)).take mid.length = mid := by
  have hl := congrArg List.length h
  simp only [List.length_take, List.length_drop, List.length_append] at hl
  rw [← slice_slice l a N pre.length mid.length (by omega), h]
  simp

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)

variable {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (X' : CompressedExpansion 𝐐.R.signature)
  (hlo : X'.letterOf = 𝐐.X.letterOf) (c₁ : Fin d) (hc₁ : Expr.decodePerm code c₁ = some 1)
  (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1) (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
  (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
  (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)

include hlo hc₁ hact1 hactOne hactMul hactComp hσ in
set_option maxHeartbeats 8000000 in
/-- **Every far letter of a strip of the island core in a hole is reached along a chain following the value of its
cup** at the kit (Lemma 14.47): at a hole of a matched context holding a covered detached node of `D⁺` and its
island core, read at tuples matched on the island sites with the bank start, the strip `n` of the island core at its
leaf `os` stands for the cup `2n + 1` of the node at its leaf `oc`: for every far letter `k` of the strip table there,
every chain of the first filling to the letter `k` of that cup following `Φ` from a start whose chains splice gives a
chain with share steps of the second filling to the letter `k` of the target of the strip table following `Φ`. -/
theorem kit_stripBranch (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram)
    (hmore : Record.evalProgram (𝐂) 𝐄 K r = (𝐂).plusProgram r.program ++ more)
    {i : ℕ} {t : RTree} {w : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .detached t w) (hcov : (𝐂).NodeCovered r.program K (.detached t w))
    {dP dE : CExpr 𝐐.R.signature}
    (hdP : (𝐂).nodePlus r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) (fun _ => none) i (.detached t w) = some dP)
    (hdE : evalIsland (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) r i t w =
      some dE)
    (htyp : LetTyped 𝐐.X ((𝐂).plusProgram r.program) dP)
    {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = 𝐐.R.readerCount a}
    {couponOutL : H → Fin 𝐐.R.signature.coupons → RT.Perms → TSel 𝐐.R.readerCount → TSel 𝐐.R.readerCount}
    {carries : Fin 𝐐.R.signature.coupons → Bool}
    {letterCup : ∀ a : Letter, OExpr 𝐐.R.signature [] [𝐐.X.letterOf a, 𝐐.X.letterOf (dualLetter a)]}
    {letterCup' : ∀ a : Letter, OExpr 𝐐.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel 𝐐.R.readerCount → TSel 𝐐.R.readerCount}
    {y y' tt tt' : List (Fin d)} {passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
    {sm : Fin 𝐐.R.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
    {Kc : SiteCtx 𝐐.R.signature} {σ : TSel 𝐐.R.readerCount}
    (hM : CtxMatch TL hreaders code act couponOutL carries 𝐐.X X' ((𝐂).plusProgram r.program)
      (Record.evalProgram (𝐂) 𝐄 K r) letterCup letterCup' tabF tabF' y y' tt tt' Kc 0 0 0 0 1 σ)
    {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole TL 𝐐.X ((𝐂).plusProgram r.program) Kc 0 0 1 0 0 dP dE vbE vbE' ρE oE oE')
    (hyl : vbE + nVars dP ≤ y.length) (hyl' : vbE' + nVars dE ≤ y'.length)
    (hok : ForcedOK (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).2 ((y.drop vbE).take (nVars dP)))
    (hsrc : SrcMatch (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).1 ((y.drop vbE).take (nVars dP))
      ((y'.drop vbE').take (nVars dE)))
    (stripL : ℕ → Bool) (hSl : ∀ s, stripL (𝐄.labSl s) = true) (hDp : ∀ s, stripL (𝐄.labDp s) = false)
    (hDl : ∀ s, stripL (𝐄.labDl s) = false) (hCl : ∀ s b, stripL (𝐄.labCl s b) = false)
    (hCu : ∀ s, stripL (𝐄.labCu s) = false)
    {n os : ℕ} (hn : (stripOffs stripL dE 0)[n]? = some os) :
    ∃ oc, (cupOffs dP 0)[2 * n + 1]? = some oc ∧
      (∀ (q : ℕ × Bool), (oc, CExpr.cup q) ∈ leavesFrom dP 0 → ∀ {l : ℕ} {s₁ t₁ : ℕ × Bool},
        (os, CExpr.table l s₁ t₁) ∈ leavesFrom dE 0 → ∀ k,
        k < ((portWordAt (Record.evalProgram (𝐂) 𝐄 K r) t₁).length -
          (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) s₁).length) / 2 →
        k < (portWordAt ((𝐂).plusProgram r.program) q).length) ∧ ∀ {l : ℕ} {s₁ t₁ : ℕ × Bool},
      (os, CExpr.table l s₁ t₁) ∈ leavesFrom dE 0 → ∀ k,
      k < ((portWordAt (Record.evalProgram (𝐂) 𝐄 K r) t₁).length -
        (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) s₁).length) / 2 →
      ∀ (x₀ : ℕ × ℕ) (Φ : Equiv.Perm (Σ s, Fin (RT.slots s))) (St : ℕ × ℕ → Prop),
        (∀ (s : List (FlowStep × Bool)) (z z' : ℕ × ℕ),
          LetterChainOK ((𝐂).plusProgram r.program) (plusPasses ((𝐂).plusProgram r.program)) Kc.fillL x₀ s z →
          EndCorr TL 𝐐.X ((𝐂).plusProgram r.program) (Record.evalProgram (𝐂) 𝐄 K r) Kc 1 z z' →
          ∃ u' s', St u' ∧
            LetterChainS sm X' (Record.evalProgram (𝐂) 𝐄 K r) letterCup' passes' tabTurns' Kc.fillR u' s' z' ∧
            chainTransportS TL code act (inPC TL X' (Record.evalProgram (𝐂) 𝐄 K r))
                (outPC TL X' (Record.evalProgram (𝐂) 𝐄 K r)) X' (Record.evalProgram (𝐂) 𝐄 K r) 1 Kc.fillR y' s' =
              chainTransport TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program))
                (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X ((𝐂).plusProgram r.program) 1 Kc.fillL y s) →
        PairChainOK TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program))
          𝐐.X ((𝐂).plusProgram r.program) (plusPasses ((𝐂).plusProgram r.program)) 1 Kc.fillL y x₀ (oE + oc, k) Φ →
        (∀ a, LeafEntry TL (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program))
            𝐐.X ((𝐂).plusProgram r.program) 1 Kc.fillL 0 x₀ a → ∀ u', St u' →
          ∃ a', LeafEntry TL (inPC TL X' (Record.evalProgram (𝐂) 𝐄 K r)) (outPC TL X' (Record.evalProgram (𝐂) 𝐄 K r))
              X' (Record.evalProgram (𝐂) 𝐄 K r) 1 Kc.fillR 0 u' a' ∧ RT.letterSort a' = RT.letterSort a) →
        ∃ (u' : ℕ × ℕ) (s' : List (Option FlowStep × Bool)) (a a' : Fin RT.letters), St u' ∧
          LetterChainS sm X' (Record.evalProgram (𝐂) 𝐄 K r) letterCup' passes' tabTurns' Kc.fillR u' s'
            (oE' + os, (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) s₁).length + k) ∧
          LeafEntry TL (inPC TL X' (Record.evalProgram (𝐂) 𝐄 K r)) (outPC TL X' (Record.evalProgram (𝐂) 𝐄 K r)) X'
            (Record.evalProgram (𝐂) 𝐄 K r) 1 Kc.fillR 0 u' a ∧
          Follows (chainTransportS TL code act (inPC TL X' (Record.evalProgram (𝐂) 𝐄 K r))
            (outPC TL X' (Record.evalProgram (𝐂) 𝐄 K r)) X' (Record.evalProgram (𝐂) 𝐄 K r) 1 Kc.fillR y' s') Φ a a' := by
  set lg := (𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r) with hlg
  have hpiece : ∀ i j o a, legPiece (lg i j o a) = true := fun i j o a =>
    legPiece_stdLegS (𝐂) r.program _ _ i j o a
  have hcov₀ := hcov
  obtain ⟨m, hm, hinc, -, -, htree⟩ := hcov
  obtain ⟨b, mb⟩ := m
  have hmb : mb = false := hK t r.program w (b, mb) hm
  subst hmb
  set s := (𝐂).side (b, false) with hs
  obtain ⟨kincl, hk⟩ := Option.isSome_iff_exists.mp hinc
  have hbank : b ∈ 𝐕.banks s := by
    by_contra hb'
    have h0 : (if b ∈ 𝐕.banks s then keyAt X (routeTyping X) 𝐱 (closureKey X 𝐁 𝐕 s b false)
        (flatLetter 𝐁.wl (b, false)) [colourAt X (routeTyping X) s true, kitColour X s] else none) = some kincl := hk
    rw [if_neg hb'] at h0
    cases h0
  have hwl : (𝐂).wl (b, false) = [((routeExtraction X).vacLetter (𝐕.vacOf b), true)] := 𝐕.bankWord s b hbank
  set x := ((routeExtraction X).vacLetter (𝐕.vacOf b), true) with hx
  -- the public node
  have hc₀ := hdP
  simp only [PlusCatalogue.nodePlus, hm, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    PlusCatalogue.occAt] at hdP
  obtain ⟨incl, ⟨kk, hkk, rfl⟩, one, hone', tm, htm, two, htwo', l, hl, rfl⟩ := hdP
  rw [← hs, hk] at hkk
  cases hkk
  have hfk : kitForced X 𝐁 𝐕 kincl = true := kitForced_inclusion X 𝐁 𝐕 s b hk
  -- the private node
  have hdet : evalDetached (𝐂) 𝐄 K r.program t w = some (s, b, (𝐂).detachedP r.program t) := by
    simp only [evalDetached, hm]
    rfl
  have hbw : evalBankWord (𝐂) K r.program t w = (𝐂).wl (b, false) := by simp only [evalBankWord, hm]
  have hdE₀ := hdE
  unfold evalIsland at hdE
  rw [hdet, Option.bind_some] at hdE
  obtain ⟨cc, hcc, rfl⟩ := Option.map_eq_some_iff.mp hdE
  unfold islandCore at hcc
  obtain ⟨body, hbody, rfl⟩ := Option.map_eq_some_iff.mp hcc
  simp only [hbw, hwl] at hH hok hsrc hyl hyl' hn ⊢
  rw [hwl] at htyp
  -- the ports of the island core
  set I := islandPortsAt (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) (evalBase (𝐂) 𝐄 K r i)
    ((𝐂).detachedP r.program t) ((𝐂).emptyAddr r.program, false) (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s)
    (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s) with hI
  have hlt : i < r.exprs.length := by
    by_contra h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
    cases hi
  obtain ⟨m', hm'⟩ := evalWords_prefix (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)
  have good : ∀ ξ ∈ islandPortLists (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s)
      ((𝐂).detachedP r.program t), ∀ e ∈ ξ.map Prod.fst, e < evalBase (𝐂) 𝐄 K r i := by
    intro ξ hξ e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hlt : p.1 < ((𝐂).plusProgram r.program).length := by
      rcases mem_islandPortLists (𝐂) r.program _ _ _ ξ hξ p hp with ⟨a, rfl⟩ | ⟨y, hy, he⟩
      · exact leafAddr_lt_plusProgram (𝐂) r.program a
      · rw [he]; exact (𝐂).detachedP_ports_lt r.program t y hy
    unfold evalBase
    rw [hm', List.length_append]
    omega
  have hpl := islandPlaced_evalIsland (𝐂) 𝐄 K r hlt hi hdet good ((𝐂).emptyAddr r.program, false)
    (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s) (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s)
  have hws₂ : ∀ p : ℕ × Bool, p.1 < ((𝐂).plusProgram r.program).length →
      portWordAt (Record.evalProgram (𝐂) 𝐄 K r) p = portWordAt ((𝐂).plusProgram r.program) p := fun p hp => by
    rw [hmore]; exact portWordAt_append_lt _ more p hp
  have hW : ∀ j < ((𝐂).plusProgram r.program).length,
      (evalWords (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)).word j =
        ((𝐂).plusProgram r.program).word j := fun j hj => by
    rw [hm']; exact word_prefix _ _ _ hj
  have hAmem := leaf_colourLetter_mem (𝐂) s false
  have hVmem := leaf_colourLetter_mem (𝐂) s true
  have hct := kitCatalogue_colourLetter X 𝐁 𝐕 s true
  have hcf := kitCatalogue_colourLetter X 𝐁 𝐕 s false
  have hAbar : (((𝐂).colourLetter s false).1, !((𝐂).colourLetter s false).2) = (𝐂).colourLetter s true := by
    rw [hct, hcf]; rfl
  have hleafW : ∀ c' : Bool, (evalWords (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)).word
      ((𝐂).leafAddr r.program ((𝐂).colourLetter s c')) = [(𝐂).colourLetter s c'] := fun c' => by
    rw [hW _ (leafAddr_lt_plusProgram (𝐂) r.program _),
      (𝐂).word_leafAddr r.program _ (leaf_colourLetter_mem (𝐂) s c')]
  have hlegW : portWordAt (Record.evalProgram (𝐂) 𝐄 K r) I.leg =
      [(𝐂).colourLetter s true, (𝐂).colourLetter s true, (𝐂).colourLetter s false] := by
    show (Record.evalProgram (𝐂) 𝐄 K r).word (islandAddr (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s)
      (evalBase (𝐂) 𝐄 K r i) ((𝐂).detachedP r.program t) 1) = _
    rw [word_evalProgram_island (𝐂) 𝐄 K r hlt hi hdet good 1 _ rfl]
    simp only [legPorts, SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      SymPlGH.Record.Direct.portWord, Bool.false_eq_true, ↓reduceIte]
    rw [show (𝐄.leafP r.program (((𝐂).colourLetter s false).1, !((𝐂).colourLetter s false).2)).1 =
        (𝐂).leafAddr r.program ((𝐂).colourLetter s true) by rw [hAbar]; rfl,
      show (𝐄.leafP r.program ((𝐂).colourLetter s false)).1 = (𝐂).leafAddr r.program ((𝐂).colourLetter s false) from rfl,
      hleafW true, hleafW false]
    rfl
  have hleg : ∀ a ∈ portWordAt (Record.evalProgram (𝐂) 𝐄 K r) I.leg, TL.σ (X'.letterOf a) = 1 := by
    intro a ha
    rw [hlegW] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rw [hlo]
    rcases ha with rfl | rfl | rfl <;> exact hσ _ _
  -- the tree and its enlarged tree
  obtain ⟨e, he, hSR⟩ := kit_sRel_tree X TL code act X' hlo c₁ hc₁ hact1 hactOne hactMul hactComp hσ K r hb
    (Record.runStarts (𝐂) K r) (startsAux_runStarts (𝐂) K r) hi hm (Record.evalProgram (𝐂) 𝐄 K r) hws₂ _ hW I
    (evalBase (𝐂) 𝐄 K r i) (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s) (𝐄.labSl s) rfl hleg hpl stripL (hSl s) (hDp s)
    (hDl s) htree htm
  have hTR := hSR.1
  obtain rfl : e = body := Option.some.inj (he.symm.trans hbody)
  -- the equality tensors of one and two legs
  obtain ⟨kone, hkone, rfl⟩ := hone'
  have hj' := treeMap_snd_eq_localWords (𝐂) r.program lg i s t 2 tm.1 tm.2 htm
  obtain ⟨ktwo, hktwo, rfl⟩ := htwo'
  have hone := occAt_eqOne_detached (𝐂) K r (startsAux_runStarts (𝐂) K r) hi hm
    ((𝐂).wrapOcc r.program (lg i 1) kone [] [(𝐂).colourLetter s false])
    (by simp only [PlusCatalogue.occAt, hkone, Option.map_some]; rfl)
  have htwo := occAt_eqTwo_detached (𝐂) K r (startsAux_runStarts (𝐂) K r) hi hm
    ((𝐂).wrapOcc r.program (lg i tm.2) ktwo [(𝐂).colourLetter s true, (𝐂).colourLetter s false] [])
    (by rw [← hj']; simp only [PlusCatalogue.occAt, hktwo, Option.map_some]; rfl)
  rw [hkone] at hone
  rw [hktwo] at htwo
  simp only [Option.map_some, Option.getD_some] at hone htwo
  rw [hone, htwo] at htyp ⊢
  rw [hone, htwo] at hH hok hsrc hyl
  -- the units of the rest
  obtain ⟨f, g, hfg, hf⟩ := treeMap_head (𝐂) r.program lg i s t 2 tm.1 tm.2 htm
  have h1 : wrapUnits (CExpr.comp ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone []
      [(𝐂).colourLetter s false]) tm.1) = wrapUnits ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone []
      [(𝐂).colourLetter s false]) ++ wrapUnits tm.1 := by
    rw [hfg]
    cases f with
    | occ k => exact absurd rfl (hf k)
    | _ => rfl
  set Y := (𝐂).ports r.program (dualItems l) with hY
  have hWU : wrapUnits (.comp (.tensor (.identity ((𝐂).colourPort r.program s true))
      (.tensor (.comp ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false]) tm.1)
        (.identity ((𝐂).colourPort r.program s false))))
      (.comp (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y))
        (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
          [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y)))) =
      [(kone, ([] : Word).map fun _ => false, [(𝐂).colourLetter s false].map fun _ => false)] ++
        (wrapUnits tm.1 ++ [(ktwo, [(𝐂).colourLetter s true, (𝐂).colourLetter s false].map fun _ => false,
          ([] : Word).map fun _ => false)]) := by
    show [] ++ (wrapUnits (CExpr.comp _ tm.1) ++ []) ++
      (([] ++ wrapUnits ((𝐂).crossLeft r.program s false _)) ++
        (wrapUnits ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo _ []) ++ wrapUnits ((𝐂).idPorts r.program _))) = _
    rw [h1, wrapUnits_noVars _ (cexprNoVars_crossLeft (𝐂) r.program _ _ _),
      wrapUnits_noVars _ (cexprNoVars_idPorts (𝐂) r.program _), wrapUnits_wrapOcc_idLegs, wrapUnits_wrapOcc_idLegs]
    simp
  -- the rail keeps the permutation
  have hbY := kit_portOK_dualItems X 𝐁 𝐕 r.program s t l htree hl
  have holdY := kit_old_portsWord X 𝐁 𝐕 r.program Y hbY
  obtain ⟨ERL, ERR, psR, hERL, hERR, -⟩ := kit_rail_value X 𝐁 𝐕 s r.program Y hbY holdY hktwo
  have hinRL := EvenProg.inLettersC_spec 𝐐.X ((𝐂).plusProgram r.program) _ hERL
  have houtRR := outLettersC_spec 𝐐.X ((𝐂).plusProgram r.program) _ hERR
  have hPQ : outPC TL 𝐐.X ((𝐂).plusProgram r.program)
      (.tensor (.identity ((𝐂).colourPort r.program s true))
        (.tensor (.comp ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false]) tm.1)
          (.identity ((𝐂).colourPort r.program s false)))) =
      outPC TL 𝐐.X ((𝐂).plusProgram r.program)
        (.comp (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y))
          (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
            [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y))) := by
    have ht := htyp.2.1.2.2
    simp only [outPC]
    rw [ht]
    show wordPerm TL.σ (inLettersC 𝐐.X ((𝐂).plusProgram r.program)
      (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y))) =
      wordPerm TL.σ (outLettersC 𝐐.X ((𝐂).plusProgram r.program)
        (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
          [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y)))
    rw [← hinRL, ← houtRR]
    simp only [List.map_append, List.map_cons, List.map_nil, wordPerm_append, wordPerm_cons, wordPerm_nil,
      hσ, one_mul, mul_one]
  -- the root
  have hT := stdLegS_detached_colour (𝐂) K r hi hm true
  have hF := stdLegS_detached_colour (𝐂) K r hi hm false
  rw [hwl] at hT hF
  simp only [↓reduceIte, Nat.add_zero, Bool.false_eq_true, List.length_singleton] at hT hF
  have hxleg : IsBankLeg (lg i 0 0 x) := by
    have hsel : Record.fwdOut (𝐂) K r i 0 0 = false := by
      unfold Record.fwdOut
      rw [fwdNode_detached_zero r hi, Bool.false_and]
    unfold IsBankLeg
    simp only [hlg, PlusCatalogue.stdLegS, hsel, Bool.false_eq_true, ↓reduceIte, PlusCatalogue.stdLeg]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hpC : outPC TL 𝐐.X ((𝐂).plusProgram r.program) (.identity ((𝐂).colourPort r.program s false)) = 1 := by
    simp only [outPC, outLettersC, PlusCatalogue.colourPort, portWordAt, Bool.false_eq_true, ↓reduceIte,
      (𝐂).word_leafAddr r.program _ hAmem, List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil, hσ, one_mul]
  have hRRTop : ∀ ρ : H, topCL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program))
      (outPC TL 𝐐.X ((𝐂).plusProgram r.program))
      (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
        [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y)) [c₁] ρ = 1 := by
    intro ρ'
    rw [topCL_tensor_free_right code act _ _ hactOne _ _
      (occFree_of_cexprNoVars _ (cexprNoVars_idPorts (𝐂) r.program _)), nVars_wrapOcc_idLegs]
    exact topCL_wrapOcc_idLegs (𝐂) r.program code act _ _ hactOne hc₁ ktwo _ _ _
  have hxmem : x ∈ (𝐂).letters := (𝐂).wl_listed (b, false) x (by rw [hwl]; exact List.mem_singleton_self _)
  have hxl : (𝐂).leafAddr r.program x < ((𝐂).plusProgram r.program).length := leafAddr_lt_plusProgram (𝐂) r.program x
  have hel : (𝐂).emptyAddr r.program < ((𝐂).plusProgram r.program).length := emptyAddr_lt_plusProgram (𝐂) r.program
  have hemp : portWordAt (Record.evalProgram (𝐂) 𝐄 K r) ((𝐂).emptyAddr r.program, false) = [] := by
    rw [hws₂ _ hel]; simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_emptyAddr r.program]
  -- the tuples of the tree and of the enlarged tree
  obtain ⟨yb, ytm, yb', z', hysE, hysE', hyb, hyb', hV⟩ := validT_detached_root (𝐂) r.program hact1 hactOne hc₁
    (lg i 0) (hpiece i 0) kincl hfk x
    ((𝐂).colourLetter s true) ((𝐂).colourLetter s false) hxleg ⟨_, hT⟩ ⟨_, hF⟩
    ((𝐂).colourPort r.program s true) ((𝐂).colourPort r.program s false) _ _ (kitForced_eqOne X 𝐁 𝐕 s hkone)
    (wrapUnit_idLegs_nVars (P := 𝐐) kone _ _) (kitForced_eqTwo X 𝐁 𝐕 s hktwo) (wrapUnit_idLegs_nVars (P := 𝐐) ktwo _ _)
    hWU (nVars_wrapOcc_idLegs (𝐂) r.program kone _ _)
    (fun ρ' => topCL_wrapOcc_idLegs (𝐂) r.program code act _ _ hactOne hc₁ kone _ _ ρ')
    (by simp only [cexprNoVars, cexprNoVars_crossLeft (𝐂) r.program, Bool.true_and])
    (by rw [EvenProg.nVars_tensor, nVars_wrapOcc_idLegs, nVars_of_cexprNoVars _ (cexprNoVars_idPorts (𝐂) r.program _)])
    hRRTop hpC hPQ _ _ _ _ _ _ _ hTR _ _ (length_slice y vbE _ hyl) (length_slice y' vbE' _ hyl') hok hsrc
  have hlen1 := congrArg List.length hysE
  have hlen2 := congrArg List.length hysE'
  simp only [List.length_take, List.length_drop, List.length_append, List.length_cons] at hlen1 hlen2
  have hVt := hV.1
  have hVb := hV.2.1
  have hone1 := nVars_wrapOcc_idLegs (𝐂) r.program kone [] [(𝐂).colourLetter s false]
  have hval : ValidT (kitForced X 𝐁 𝐕) c₁ tm.1 e
      ((y.drop (vbE + (nVars ((𝐂).wrapOcc r.program (lg i 0) kincl [x]
        [(𝐂).colourLetter s true, (𝐂).colourLetter s false]) +
          nVars ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false])))).take
        (nVars tm.1))
      ((y'.drop (vbE' + nVars ((𝐂).readsAt r.program (lg i 0) 0 [x]))).take (nVars e)) := by
    have e1 := slice_mid_strip y vbE _ (yb ++ [c₁, c₁]) ytm [c₁] (by rw [hysE]; simp) hyl
    have e2 := slice_mid_strip y' vbE' _ yb' z' [] (by rw [hysE']; simp) hyl'
    rw [hVt] at e1
    rw [hVb] at e2
    rw [show nVars ((𝐂).wrapOcc r.program (lg i 0) kincl [x] [(𝐂).colourLetter s true, (𝐂).colourLetter s false]) +
        nVars ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false]) =
        (yb ++ [c₁, c₁]).length by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      ← hyb', e1, e2]
    exact hV
  -- the target of the tree is the string of the rail
  have hout : outLettersC 𝐐.X ((𝐂).plusProgram r.program) tm.1 =
      ((Y.map (portWordAt ((𝐂).plusProgram r.program))).flatten).map 𝐐.X.letterOf := by
    have ht := htyp.2.1.2.2
    rw [show inLettersC 𝐐.X ((𝐂).plusProgram r.program)
        (.comp (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y))
          (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
            [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y))) =
        inLettersC 𝐐.X ((𝐂).plusProgram r.program)
          (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y)) from rfl,
      ← hinRL] at ht
    simp only [outLettersC, PlusCatalogue.colourPort, portWordAt, Bool.false_eq_true, ↓reduceIte,
      (𝐂).word_leafAddr r.program _ (leaf_colourLetter_mem (𝐂) _ _), List.map_cons, List.map_nil,
      List.map_append] at ht
    have ht' := List.append_cancel_left ht
    exact List.append_cancel_right ht'
  have htwoL := occAt_eqTwo_lens (𝐂) r.program (fun _ _ => (𝐂).idLegs r.program) i 0 (some ktwo)
    ((𝐂).colourLetter s true) ((𝐂).colourLetter s false) rfl (fun o => by
      simp [PlusCatalogue.idLegs, inLen, portWordAt, (𝐂).word_leafAddr r.program _ (leaf_colourLetter_mem (𝐂) _ _)])
  -- the strips
  obtain ⟨oc, Yw, k₁, osb, -, hb1, hb2, hoc, ⟨Yc, hYc, hYw⟩, he1, -, hch⟩ := stripBranch_hole (𝐂) hlo hM hactOne (kitForced X 𝐁 𝐕) c₁
    I stripL s hH (cupOffs_wrapOcc (𝐂) r.program (lg i 0) (hpiece i 0) kincl _ _)
    (cupOffs_wrapOcc_idLegs (𝐂) r.program kone _ _) (stripOffs_readsAt (𝐂) r.program stripL (lg i 0) (hpiece i 0) 0 [x] 0)
    (hCl s b) (hCu s) hpC hemp hSR.2 (fun q xx hq => by
      obtain ⟨⟨z, a⟩, hz, rfl⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨iE, -, hE, -⟩ := posAtL_ctxHole hlo hH hM
        (PosAtL.refl (outP := outPC TL 𝐐.X ((𝐂).plusProgram r.program)) (ρ := 1) (c := Kc.fillL))
        (PosAtL.refl (outP := outPC TL X' (Record.evalProgram (𝐂) 𝐄 K r)) (ρ := 1) (c := Kc.fillR))
      have hql : q < railPortsLen (𝐂) r.program Y := by
        have h1 := (List.getElem?_eq_some_iff.mp hz).1
        rw [length_runTgt_shift _ _ 0, length_runTgt_outLettersC 𝐐.X, hout] at h1
        simpa [railPortsLen, List.length_flatten, List.map_map, Function.comp_def] using h1
      exact detachedTree_chain (𝐂) r.program TL code act _ _ 𝐐.X hactOne s _ _ tm.1 _ Y (fun p hp => (hbY p hp).1)
        htwoL.1 htwoL.2 hE y hql (by simpa [Nat.add_assoc] using hz)) hval hn
  have hlegC : portWordAt (Record.evalProgram (𝐂) 𝐄 K r) I.leg =
      SymPlGH.Record.Direct.crossWord (evalWords (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)).word
        (legPorts (𝐄.leafP r.program) ((𝐂).colourLetter s false)) := by
    show (Record.evalProgram (𝐂) 𝐄 K r).word (islandAddr (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s)
      (evalBase (𝐂) 𝐄 K r i) ((𝐂).detachedP r.program t) 1) = _
    rw [word_evalProgram_island (𝐂) 𝐄 K r hlt hi hdet good 1 _ rfl]
  have hbound : ∀ k, k < ((portWordAt (Record.evalProgram (𝐂) 𝐄 K r) (I.wp (k₁ + 2))).length -
      (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) I.leg).length) / 2 →
      k < (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) (I.wp k₁)).length := by
    intro k hk
    obtain ⟨Y', k', c', ec', o₀, i₀, vb₀, p₀, -, hpos, -, ho₀, -, ht', hSI, -⟩ := islandBody_stripLeaf I stripL (hDp s)
      (fun _ => hDl s) (Record.evalProgram (𝐂) 𝐄 K r) _ 0 e hbody 0 hb1 (hSl s)
    have hid : (o₀ + 1, CExpr.identity (I.wp k')) ∈ leavesFrom e 0 :=
      leavesFrom_posAt hpos _ (by simp [stripNodeC, leavesFrom, leafCount])
    rw [ho₀, Nat.zero_add] at hb2
    have hw := leaf_unique hb2 hid
    simp only [CExpr.identity.injEq] at hw
    have hpl' : (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) (I.wp (k' + 2))).length =
        2 * (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) (I.wp k')).length +
          (SymPlGH.Record.Direct.crossWord
            (evalWords (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)).word
            (legPorts (𝐄.leafP r.program) ((𝐂).colourLetter s false))).length :=
      stripIn_placed ((𝐂).plusProgram r.program).word (𝐄.decL s) _ 0 hpl hSI
    rw [ht', hlegC] at hk
    rw [hw]
    omega
  have hT : ∀ {l : ℕ} {s₁ t₁ : ℕ × Bool}, (os, CExpr.table l s₁ t₁) ∈ leavesFrom
      (.tensor (.identity ((𝐂).emptyAddr r.program, false)) (.comp ((𝐂).readsAt r.program (lg i 0) 0 [x])
        (.comp (.table I.labCl (𝐄.bankP r.program b) I.root) (.comp (.table I.labCu I.root I.leg) e)))) 0 →
      s₁ = I.leg ∧ t₁ = I.wp (k₁ + 2) := by
    intro l s₁ t₁ hleaf
    have hu := leaf_unique hleaf he1
    simp only [CExpr.table.injEq] at hu
    exact ⟨hu.2.1, hu.2.2⟩
  refine ⟨oc, hoc, fun q hq l s₁ t₁ hleaf k hk => ?_, fun {l s₁ t₁} hleaf k hk x₀ Φ St hspl hpub hent => ?_⟩
  · obtain ⟨rfl, rfl⟩ := hT hleaf
    have hq' := leaf_unique hq hYc
    simp only [CExpr.cup.injEq] at hq'
    subst hq'
    rw [← hYw]
    exact hbound k hk
  · obtain ⟨rfl, rfl⟩ := hT hleaf
    exact hch k (hbound k hk) x₀ Φ St hspl hpub hent

end Kit

end SymPlGH.Paper.Section14Record
