module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripWordsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSiteHoles
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrdTables
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsLocals
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitShape

/-!
# The strips of the evaluation expression read the words of their cups in `D⁺` (Section 14.10, Lemma 14.47;
Lemma 14.37)

At the kit, every strip of the evaluation expression of a covered record stands for a cup of `D⁺` (`Record.privStripSite`)
on a port of `D⁺` whose word is the word `Y` of the strip (`kit_privStripWords`), the premise of `islNodes_privP0C`.
A table off the transport label lies in no ordinary node (`litAt_table_ordinary`), so its tag names a special node and
it lies in a hole of `D⁺` and the evaluation expression (`CtxTags.special_hole`); the hole is the expansion and the
island core of a detached tree, whose tree and enlarged tree read matching words (`kit_stripW_tree`), and its site in
`D⁺` is the cup `2n + 1` of the expansion for the strip `n` (`privStripSite_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

/-! ## The legs, the inclusions and the crossings write no cup and no strip -/

section Pieces

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem cupQs_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    cupQs (Cat.stdLegS ws sel starts i j o a) = [] := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg; split_ifs <;> rfl

theorem stripTs_stdLegS (stripL : ℕ → Bool) (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    stripTs stripL (Cat.stdLegS ws sel starts i j o a) = [] := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg; split_ifs <;> rfl

theorem cupQs_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, cupQs (lg o a) = []) :
    ∀ (o : ℕ) (w : Word), cupQs (Cat.readsAt ws lg o w) = []
  | _, [] => rfl
  | o, a :: rest => by simp [PlusCatalogue.readsAt, cupQs, hlg, cupQs_readsAt lg hlg (o + 1) rest]

theorem stripTs_readsAt (stripL : ℕ → Bool) (lg : ℕ → Letter → CExpr P.R.signature)
    (hlg : ∀ o a, stripTs stripL (lg o a) = []) :
    ∀ (o : ℕ) (w : Word), stripTs stripL (Cat.readsAt ws lg o w) = []
  | _, [] => rfl
  | o, a :: rest => by simp [PlusCatalogue.readsAt, stripTs, hlg, stripTs_readsAt stripL lg hlg (o + 1) rest]

theorem cupQs_wrapOcc (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, cupQs (lg o a) = [])
    (k : Fin P.R.signature.coupons) (u v : Word) : cupQs (Cat.wrapOcc ws lg k u v) = [] := by
  simp [PlusCatalogue.wrapOcc, cupQs, cupQs_readsAt Cat ws lg hlg]

theorem stripTs_wrapOcc (stripL : ℕ → Bool) (lg : ℕ → Letter → CExpr P.R.signature)
    (hlg : ∀ o a, stripTs stripL (lg o a) = []) (k : Fin P.R.signature.coupons) (u v : Word) :
    stripTs stripL (Cat.wrapOcc ws lg k u v) = [] := by
  simp [PlusCatalogue.wrapOcc, stripTs, stripTs_readsAt Cat ws stripL lg hlg]

theorem cupQs_idPorts : ∀ ps : List (ℕ × Bool), cupQs (Cat.idPorts ws ps) = []
  | [] => rfl
  | [_] => rfl
  | _ :: q :: qs => by simp [PlusCatalogue.idPorts, cupQs, cupQs_idPorts (q :: qs)]

theorem cupQs_crossLeftRev (s c : Bool) : ∀ ps : List (ℕ × Bool), cupQs (Cat.crossLeftRev ws s c ps) = []
  | [] => rfl
  | q :: rest => by
      simp [PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, cupQs, cupQs_idPorts,
        cupQs_crossLeftRev s c rest]

theorem cupQs_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : cupQs (Cat.crossLeft ws s c ps) = [] :=
  cupQs_crossLeftRev Cat ws s c ps.reverse

/-- **A table leaf of a class is among the strips.** -/
theorem mem_stripTs {n : ℕ} {S : CouponSignature n} (stripL : ℕ → Bool) (c : CExpr S) {os l : ℕ}
    {a t : ℕ × Bool} (h : (os, .table l a t) ∈ leavesFrom c 0) (hl : stripL l = true) : t ∈ stripTs stripL c := by
  rw [stripTs_eq stripL c 0]
  exact List.mem_filterMap.mpr ⟨_, h, by simp [stripTgtB, hl]⟩

end Pieces

/-! ## At the kit -/

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐂" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐐" => plusDataKit X B V
set_option hygiene false in
local notation "𝐄" => kitEvalData X B V

theorem coreStripL_coreLabel {k : CoreKind} (hk : k ∈ coreKinds 𝕋) :
    coreStripL 𝐤 (coreLabel 𝕋 (𝕋).islandLabel k) = (match k with | .sl _ => true | _ => false) := by
  unfold coreStripL
  rw [routeCoreOf_coreLabel (routeCoreNodup X 𝐑) hk]
  cases k <;> rfl

theorem coreStripL_trLabel : coreStripL 𝐤 (plusTrLabel X 𝐑) = false := by
  unfold coreStripL; rw [plusTrLabel_coreOf X]

/-- The strips of the evaluation expression at the kit: tables off the transport label with a strip label. -/
abbrev kitStripL (l : ℕ) : Bool := l != (𝐂).transLabel && coreStripL 𝐤 l

set_option maxHeartbeats 4000000 in
/-- **A strip of the island core of a detached tree reads the word of the cup `2n + 1` of its expansion in `D⁺`**:
the strip `n` of the evaluation of the node, on the target `Y [Aᵛ, Aᵛ, A] Yᵛ`, and the cup `2n + 1` of its expansion,
on a port of `D⁺` whose word is `Y`. -/
theorem kit_detached_stripWords (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (hcov : r.Covered (𝐂) K) (starts : ℕ → ℕ → ℕ → Bool)
    (hS : StartsAux (𝐂) K r starts) {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w)
    {e e' : CExpr 𝐐.R.signature}
    (hp : (𝐂).nodePlus r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) K (r.exprLegs K)
      (fun _ => none) i (.detached t w) = some e)
    (hq : evalIsland (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) r i t w = some e')
    {kk oo l : ℕ} {a tt : ℕ × Bool} (hk : (kk, oo, CExpr.table l a tt) ∈ wordNodesFrom e' 0 0)
    (hl : kitStripL X B V l = true) :
    ∃ n oc, (stripOffs (kitStripL X B V) e' 0)[n]? = some oo ∧ (cupOffs e 0)[2 * n + 1]? = some oc ∧
      ∀ q, (oc, CExpr.cup q) ∈ leavesFrom e 0 → q.1 < ((𝐂).plusProgram r.program).length ∧
        portWordAt ((𝐂).plusProgram r.program) q = stripWord (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) tt) := by
  have hlt : i < r.exprs.length := by
    by_contra h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
    cases hi
  have hmem : ENode.detached t w ∈ r.exprs := by
    rw [← hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
  obtain ⟨m, hm, hinc, -, -, htree⟩ := hcov _ hmem
  obtain ⟨b, mb⟩ := m
  have hmb : mb = false := hK t r.program w (b, mb) hm
  subst hmb
  set s := (𝐂).side (b, false) with hs
  obtain ⟨kincl, hkincl⟩ := Option.isSome_iff_exists.mp hinc
  have hbank : b ∈ V.banks s := by
    by_contra hb'
    have h0 : (if b ∈ V.banks s then keyAt X (routeTyping X) 𝐱 (closureKey X B V s b false)
        (flatLetter B.wl (b, false)) [colourAt X (routeTyping X) s true, kitColour X s] else none) = some kincl :=
      hkincl
    rw [if_neg hb'] at h0
    cases h0
  set lg := (𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts with hlg
  -- the public node
  simp only [PlusCatalogue.nodePlus, hm, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    PlusCatalogue.occAt] at hp
  obtain ⟨incl, ⟨k₀, -, hincl⟩, one, ⟨k₁, -, hone⟩, tm, htm, two, ⟨k₂, -, htwo⟩, its, -, he⟩ := hp
  subst hincl hone htwo
  have hwo : ∀ (i' j' : ℕ) (k : Fin 𝐐.R.signature.coupons) (u v : Word),
      cupQs ((𝐂).wrapOcc r.program (lg i' j') k u v) = [] := fun i' j' k u v =>
    cupQs_wrapOcc (𝐂) r.program _ (fun o a => cupQs_stdLegS (𝐂) r.program _ _ _ _ _ _) k u v
  have hcupE : cupQs e = cupQs tm.1 := by
    rw [← he]
    simp [cupQs, hwo, cupQs_crossLeft, cupQs_idPorts]
  -- the private node
  have hdet : evalDetached (𝐂) 𝐄 K r.program t w = some (s, b, (𝐂).detachedP r.program t) := by
    simp only [evalDetached, hm]
    rfl
  unfold evalIsland at hq
  rw [hdet, Option.bind_some] at hq
  obtain ⟨cc, hcc, hcc'⟩ := Option.map_eq_some_iff.mp hq
  unfold islandCore at hcc
  obtain ⟨body, hbody, hbody'⟩ := Option.map_eq_some_iff.mp hcc
  subst hbody'
  set I := islandPortsAt (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) (evalBase (𝐂) 𝐄 K r i)
    ((𝐂).detachedP r.program t) ((𝐂).emptyAddr r.program, false) (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s)
    (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s) with hI
  have hCl : kitStripL X B V (𝐄.labCl s b) = false := by
    have h := kitCloseLabel_coreOf X B V s hbank
    show (kitCloseLabel X B V s b != (𝐂).transLabel && coreStripL 𝐤 (kitCloseLabel X B V s b)) = false
    unfold coreStripL
    rw [h]
    simp
  have hkind : ∀ k : CoreKind, (match k with | .cl _ _ => False | _ => True) → k ∈ coreKinds 𝕋 →
      kitStripL X B V (coreLabel 𝕋 (𝕋).islandLabel k) = (match k with | .sl _ => true | _ => false) := by
    intro k hk hmem
    show (coreLabel 𝕋 (𝕋).islandLabel k != (𝐂).transLabel && coreStripL 𝐤 (coreLabel 𝕋 (𝕋).islandLabel k)) = _
    rw [coreStripL_coreLabel X hmem]
    have hne : coreLabel 𝕋 (𝕋).islandLabel k ≠ (𝐂).transLabel :=
      ne_plusTrLabel_of_coreOf X (routeCoreOf_coreLabel (routeCoreNodup X 𝐑) hmem)
    cases k <;> simp_all
  have hCu : kitStripL X B V (𝐄.labCu s) = false :=
    hkind (.cu s) trivial (by unfold coreKinds; cases s <;> simp)
  have hDp : kitStripL X B V (𝐄.labDp s) = false :=
    hkind (.dp s) trivial (by unfold coreKinds; cases s <;> simp)
  have hSl : kitStripL X B V (𝐄.labSl s) = true :=
    hkind (.sl s) trivial (by unfold coreKinds; cases s <;> simp)
  have hDl : kitStripL X B V (𝐄.labDl s) = false :=
    hkind (.dl s) trivial (by unfold coreKinds; cases s <;> simp)
  have hsts : ∀ (i' j' : ℕ) (o : ℕ) (u : Word), stripTs (kitStripL X B V) ((𝐂).readsAt r.program (lg i' j') o u) = [] :=
    fun i' j' o u => stripTs_readsAt (𝐂) r.program _ _ (fun o a => stripTs_stdLegS (𝐂) r.program _ _ _ _ _ _ _) o u
  have hstE : stripTs (kitStripL X B V) e' = stripTs (kitStripL X B V) body := by
    have hCl' : kitStripL X B V I.labCl = false := hCl
    have hCu' : kitStripL X B V I.labCu = false := hCu
    rw [← hcc']
    simp only [stripTs, hsts, hCl', hCu', Bool.false_eq_true, ↓reduceIte, List.nil_append]
  -- the words of the island core at their ports
  obtain ⟨m', hm'⟩ := evalWords_prefix (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)
  have good : ∀ ξ ∈ islandPortLists (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s)
      ((𝐂).detachedP r.program t), ∀ x ∈ ξ.map Prod.fst, x < evalBase (𝐂) 𝐄 K r i := by
    intro ξ hξ x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hlt : p.1 < ((𝐂).plusProgram r.program).length := by
      rcases mem_islandPortLists (𝐂) r.program _ _ _ ξ hξ p hp with ⟨a, rfl⟩ | ⟨y, hy, he⟩
      · exact leafAddr_lt_plusProgram (𝐂) r.program a
      · rw [he]; exact (𝐂).detachedP_ports_lt r.program t y hy
    unfold evalBase
    rw [hm', List.length_append]
    omega
  have hpl := islandPlaced_evalIsland (𝐂) 𝐄 K r hlt hi hdet good ((𝐂).emptyAddr r.program, false)
    (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s) (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s)
  have hW : ∀ j < ((𝐂).plusProgram r.program).length,
      (evalWords (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)).word j =
        ((𝐂).plusProgram r.program).word j := fun j hj => by
    rw [hm']; exact word_prefix _ _ _ hj
  obtain ⟨body₁, hbody₁, hSW⟩ := kit_stripW_tree X B V K r hb starts hS hi hm (Record.evalProgram (𝐂) 𝐄 K r) _ hW I
    (evalBase (𝐂) 𝐄 K r i) (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s) (𝐄.labSl s) rfl hpl (kitStripL X B V) hSl hDp hDl
    htree htm
  obtain rfl : body₁ = body := Option.some.inj (hbody₁.symm.trans hbody)
  -- the strip and the cup
  have hleaf := mem_leavesFrom_of_wordNodes e' hk
  obtain ⟨n, hn⟩ := exists_stripOffs (kitStripL X B V) e' hleaf hl
  have htn := stripTs_of_stripOffs (kitStripL X B V) e' hn hleaf
  have hgood : StripGood ((𝐂).plusProgram r.program) (Record.evalProgram (𝐂) 𝐄 K r) (cupQs e)
      (stripTs (kitStripL X B V) e') := by
    rw [hcupE, hstE]; exact hSW
  have hnl : n < (stripTs (kitStripL X B V) e').length := (List.getElem?_eq_some_iff.mp htn).1
  have hcl : 2 * n + 1 < (cupOffs e 0).length := by rw [length_cupOffs, hgood.1]; omega
  refine ⟨n, (cupOffs e 0)[2 * n + 1], hn, List.getElem?_eq_getElem hcl, fun q hq => ?_⟩
  exact hgood.2 n tt q htn (cupQs_of_cupOffs e (List.getElem?_eq_getElem hcl) hq)

theorem privTm_ordinary (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (r : Record) {k : ℕ}
    (hsp : Record.specNode r k = false) :
    Record.privTm (𝐂) 𝐄 K starts r k (r.exprs.getD k (.cup 0)) =
      (𝐂).nodeTemplate r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) K (r.exprLegs K) k
        (r.exprs.getD k (.cup 0)) := by
  unfold Record.specNode at hsp
  unfold Record.privTm
  generalize r.exprs.getD k (.cup 0) = E at hsp ⊢
  cases E <;> simp at hsp <;> rfl

set_option maxHeartbeats 4000000 in
/-- **Every strip of the evaluation expression reads the word of its cup in `D⁺`** (the premise of `islNodes_privP0C`)
at the kit: a table off the transport label with a strip label stands for a cup of `D⁺` (`Record.privStripSite`) on a
port of `D⁺` whose word is the word `Y` of the target `Y [Aᵛ, Aᵛ, A] Yᵛ` of the strip, for a covered record whose nodes
below the root are listed without repetition, under the hypotheses of `tsited_root`. -/
theorem kit_privStripWords (wl : ℕ → Word) (K : RecordKit)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (r : Record) (hb : Backward r.program)
    (hcov : r.Covered (𝐂) K) (hflat : (𝐂).flat r.program = flatD wl r.program) (starts : ℕ → ℕ → ℕ → Bool)
    (hst : starts = Record.runStarts (𝐂) K r)
    (hsome : ∀ i, Record.specNode r i = true →
      (((𝐂).nodePlus r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) K (r.exprLegs K)
          (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) r (r.exprLegs K) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome))
    (hsP : ((evalFrom (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : (((𝐂).plusFrom r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup) :
    ∀ e ∈ wordNodesFrom (Record.evalWith (𝐂) 𝐄 K starts r).2 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂).transLabel → coreStripL 𝐤 l = true → ∃ hh o q,
        Record.privStripSite (𝐂) 𝐄 K starts (coreStripL 𝐤) r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram (𝐂) wl K r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram (𝐂) wl K r)) q =
          stripWord (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) t) := by
  intro e₀ he₀ l s t hJ hltr hsl
  set c := (Record.evalWith (𝐂) 𝐄 K starts r).2 with hc
  have hkl : kitStripL X B V l = true := by simp [kitStripL, hltr, hsl]
  have h₀ := tsitedK_root (𝐂) 𝐄 K starts r hst hsome hsP hsQ
  obtain ⟨C, h1, h2, h3⟩ := exists_ctxTags h₀
  have hCS : Record.StripSiteCtx (𝐂) 𝐄 K starts r C :=
    stripSiteCtx_of_ctxTags (𝐂) 𝐄 K starts r hst hsP hsQ hbelow h1 h2 h3
  have hokP := privTags_tagOK (𝐂) 𝐄 K starts r hsP
  have hP : c.tokens.length ≤ (Record.privTags (𝐂) 𝐄 K starts r).length := le_of_eq hokP.1.1
  have hQ : (Record.plusD (𝐂) K r).tokens.length ≤ (Record.pubTags (𝐂) K r).length :=
    le_of_eq (pubTags_tagOK (𝐂) K r hsQ).1.1
  -- the tag of the strip names a special node
  have hfst := fst_wordTags_tokens c (Record.privTags (𝐂) 𝐄 K starts r) hP
  have hWl : (Record.privWordTags (𝐂) 𝐄 K starts r).length = nWord c := by
    have := congrArg List.length hfst
    simp only [List.length_map, List.length_range] at this
    exact this
  obtain ⟨hl₀, hg₀⟩ := getElem_wordNodesFrom c he₀
  have hlenc : (wordNodesFrom c 0 0).length = nWord c := by
    simpa using congrArg List.length (offsets_wordNodesFrom c 0 0)
  have hoff : e₀.1 < (Record.privWordTags (𝐂) 𝐄 K starts r).length := by
    show e₀.1 < (Record.privWordTags (𝐂) 𝐄 K starts r).length
    omega
  have hWPr : (Record.privWordTags (𝐂) 𝐄 K starts r).map Prod.fst =
      List.range (Record.privWordTags (𝐂) 𝐄 K starts r).length := by rw [hWl]; exact hfst
  set x := (Record.privWordTags (𝐂) 𝐄 K starts r)[e₀.1]'hoff with hx
  have hxm : x ∈ wordTagsFrom (c.tokens.zip (Record.privTags (𝐂) 𝐄 K starts r)) 0 0 := List.getElem_mem hoff
  have hx1 : x.1 = e₀.1 := by
    have := congrArg (fun l => l[e₀.1]?) hWPr
    simp only [List.getElem?_map, List.getElem?_eq_getElem hoff, List.getElem?_range hoff, Option.map_some,
      Option.some.injEq] at this
    exact this
  obtain ⟨e₁, -, hg₁, -, htk⟩ := wordTags_node c _ hP hxm
  have he₁ : e₁ = e₀ := by
    rw [hx1, List.getElem?_eq_getElem hl₀, hg₀] at hg₁; exact (Option.some.inj hg₁).symm
  have htok : x.2.2.1 = (2, l, s, t) := by rw [← htk, he₁, hJ]; rfl
  obtain ⟨p, hp1, hp2⟩ := mem_wordTagsFrom _ _ 0 0 x hxm
  obtain ⟨k, s', j, hτ, hlit⟩ := hokP.1.2 p _ hp2
  rw [hp1] at hlit
  beta_reduce at hlit
  have hspec : Record.specNode r k = true := by
    by_contra hns
    have hns' : Record.specNode r k = false := by simpa using hns
    rw [privTm_ordinary X B V K starts r hns'] at hlit
    by_cases hk : k < r.exprs.length
    · have := litAt_table_ordinary (𝐂) K _ r hcov hk hns' hlit.symm (by rw [htok])
      rw [htok] at this
      exact hltr this
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hlit
      simp only [Option.getD_none, PlusCatalogue.nodeTemplate, PlusCatalogue.nodePlus, Option.map_some, litAt,
        Option.bind_some] at hlit
      rw [htok] at hlit
      cases s' with
      | zero =>
          cases j with
          | zero => simp [CExpr.tokens, cupTok] at hlit
          | succ j => simp [CExpr.tokens] at hlit
      | succ s' => simp at hlit
  -- the strip lies in a hole
  have hwt : (wtags C.fillR (Record.privTags (𝐂) 𝐄 K starts r))[0 + e₀.1]? = some x.2.2.2 := by
    rw [h2, Nat.zero_add]
    have := tag_wordTagsFrom (c.tokens.zip (Record.privTags (𝐂) 𝐄 K starts r)) 0 0
    show (((c.tokens.zip (Record.privTags (𝐂) 𝐄 K starts r)).filter fun x => isWordTok x.1).map Prod.snd)[e₀.1]? = _
    rw [← this, List.getElem?_map]
    show (Option.map (fun x => x.2.2.2) ((Record.privWordTags (𝐂) 𝐄 K starts r)[e₀.1]?)) = _
    rw [List.getElem?_eq_getElem hoff]
    rfl
  obtain ⟨e, e', oE, oE', wE, wE', hH, hlo, hhi⟩ := h3.special_hole (o := 0) (o' := 0) (w := 0) hwt
    (by rw [hτ]; exact hspec)
  obtain ⟨i, hsi, hp, hq, hPb, hQb, hPi, hQi⟩ := hCS hH
  -- the strip in the evaluation of the node
  have hkN : e₀.1 - wE' < nWord e' := by omega
  have hblk := getElem?_wordNodes_block hPb (e₀.1 - wE') hkN
  rw [show wE' + (e₀.1 - wE') = e₀.1 by omega, List.getElem?_eq_getElem hl₀, hg₀] at hblk
  obtain ⟨y, hy, hyeq⟩ := Option.map_eq_some_iff.mp hblk.symm
  have hym : y ∈ wordNodesFrom e' 0 0 := List.mem_of_getElem? hy
  have hy1 : y.1 = e₀.1 - wE' := by
    have hlen' : e₀.1 - wE' < (wordNodesFrom e' 0 0).length := (List.getElem?_eq_some_iff.mp hy).1
    rw [List.getElem?_eq_getElem hlen', Option.some.injEq] at hy
    rw [← hy]; exact fst_getElem_wordNodesFrom e' _ hlen'
  have hy2 : y.2.2 = .table l s t := by rw [← hJ, ← hyeq]
  have hk' : (e₀.1 - wE', y.2.1, CExpr.table l s t) ∈ wordNodesFrom e' 0 0 := by
    rw [← hy1, ← hy2]; exact hym
  have hS : StartsAux (𝐂) K r starts := by rw [hst]; exact startsAux_runStarts (𝐂) K r
  have hsts : ∀ (i' j' o : ℕ) (u : Word), stripTs (kitStripL X B V)
      ((𝐂).readsAt r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts i' j') o u) = [] :=
    fun i' j' o u => stripTs_readsAt (𝐂) r.program _ _ (fun o a => stripTs_stdLegS (𝐂) r.program _ _ _ _ _ _ _) o u
  have hnofix : ∀ t₀ s₀ g₀, r.exprs.getD i (.cup 0) ≠ .fixed t₀ s₀ g₀ ∧ r.exprs.getD i (.cup 0) ≠ .fixedMap t₀ s₀ g₀ := by
    intro t₀ s₀ g₀
    have hmt : t ∈ stripTs (kitStripL X B V) e' := mem_stripTs _ e' (mem_leavesFrom_of_wordNodes e' hk') hkl
    constructor <;> intro hfx <;> rw [hfx] at hq <;> simp only [evalNode] at hq <;> unfold evalFixed at hq <;>
      obtain ⟨kf, -, rfl⟩ := Option.map_eq_some_iff.mp hq <;> simp [stripTs, hsts] at hmt
  cases hei : r.exprs.getD i (.cup 0) with
  | detached t' w' =>
      rw [hei] at hp hq
      obtain ⟨n, oc, hn, hc', hgood⟩ := kit_detached_stripWords X B V K hK r hb hcov starts hS hei hp hq hk' hkl
      obtain ⟨hh, q, hsite, -, hleafq⟩ := privStripSite_block (𝐂) 𝐄 K starts (coreStripL 𝐤) r i hP hQ hPb hQb hPi hQi
        hk' hkl hn hc'
      obtain ⟨hq1, hq2⟩ := hgood q hleafq
      have hE := eraseDecorated_recordPlusDeco (𝐂) wl K r hflat
      have hlenE : (Record.plusDecoProgram (𝐂) wl K r).length = ((𝐂).plusProgram r.program).length := by
        rw [← hE]; simp [eraseDecorated]
      refine ⟨hh, oE + oc, q, ?_, by omega, by rw [hE]; exact hq2⟩
      rw [show e₀.1 = wE' + (e₀.1 - wE') by omega]
      exact hsite
  | fixed t₀ s₀ g₀ => exact absurd hei (hnofix t₀ s₀ g₀).1
  | fixedMap t₀ s₀ g₀ => exact absurd hei (hnofix t₀ s₀ g₀).2
  | _ => rw [Record.specNode, hei] at hsi; cases hsi

end Kit

end SymPlGH.Paper.Section14Record
