module

public import SymPlGH.Even.Direct.Cut.CutOwnerRoute
public import SymPlGH.Even.Direct.Cut.CutKeyLifts
public import SymPlGH.Even.Direct.TD.TDOracleMoved
public import SymPlGH.Even.Direct.Cut.CutTableShapes
public import SymPlGH.Even.Direct.Cut.CutRunLabels
public import SymPlGH.Even.Direct.Cut.CutOriginsSpec
public import SymPlGH.Even.Direct.Cut.CutInputsKeys
public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.Route.RoutePortAddrs
public import SymPlGH.Even.Direct.Route.RouteEnvIn

/-!
# The lifts of the places of the inputs of the transports

Lemmas 14.22, 14.23 and 14.36, at the typed datum (Lemmas 14.24 and 14.37).

The key of the input of a transport of an owner recipe is the word node of its table in the compiled recipe: the first
word node of its coupon after the word nodes of the readers of its read inputs (`passInputReads_key`). At an input key
without rails holding a reference into the standalone nodes, the merged input is that reference moved past the program
(`mergedOracle_input_ref`), and the lifts it uses do not depend on its members (`usedLifts_map`). So when the reference
reads the source word of the transport and the input lifts are those of the table node in the expression of the owner at
the right lift of the vertex, the lift of the place `k` of the input is the lift of the end of the letter `k` of the
source (`usedLifts_input_transport`). The piece of the input is the whole source word, which carries no rail
(`inputPieces_railFree`), and the reference reads it (`inputs_build_portWord`); so at a terminal state the lifts of the
places of the inputs give the read letters the sorts the lifts of their ends give them (`inputLifts_route`). The
expression of an entry is the compiled expression with its ports moved to a program carrying their words, so its input
lifts are those of the tracking elimination (`inLiftsC_routeExpr_finalKt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Keys

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (transportLabel : ℕ) (p : MacroState)

/-- **The key of the input of a transport of an owner recipe is the word node of its table**: the first word node of
its coupon in the compiled recipe after the word nodes of the readers of its read inputs; its segment is the run of
the source word. -/
theorem passInputReads_key (rail : Letter → Bool) (vi : ℕ) (r₀ : Recipe) :
    ∀ (r : Recipe), r.addresses.Nodup → ∀ (offW : ℕ) {k : ℕ} {items : List (ReadItem R)},
    (k, items) ∈ passInputReads NT Dd transportLabel p r offW →
      ∃ c ∈ recipeTriples r, NT.listOne c.1 = true ∧ c.1 = transportLabel ∧
        k = offW + (atomWord (Dd.words p) NT (Dd.raOf p) (Dd.cutsAt p) r c.2.2 +
          inWords NT (Dd.words p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2)) ∧
        items = wordItems c.2.1 (Dd.segsAt p (Dd.raOf p c.2.1)).length false false ∧
        (k, wordRun rail p vi r₀ c.2.1 (Dd.segsAt p (Dd.raOf p c.2.1)).length false false false) ∈
          passInputSegs NT Dd transportLabel rail p vi r₀ r offW ∧
        (k, .inr (Dd.raOf p c.2.1, true, 0, (Dd.segsAt p (Dd.raOf p c.2.1)).length, true)) ∈
          passInputPieces NT Dd transportLabel p r offW
  | .coupon l s t, _, offW, k, items, h => by
      simp only [passInputReads] at h
      split_ifs at h with hl
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        refine ⟨(l, s, t), by simp [recipeTriples], hl.1, hl.2, ?_, h.2, ?_, ?_⟩
        · rw [h.1]
          simp [atomWord]
        · simp [passInputSegs, hl, h.1, hl.2 ▸ hl.1]
        · simp [passInputPieces, hl, h.1, hl.2 ▸ hl.1]
      · simp at h
  | .identity _, _, _, _, _, h => by simp [passInputReads] at h
  | .cup _, _, _, _, _, h => by simp [passInputReads] at h
  | .cap _, _, _, _, _, h => by simp [passInputReads] at h
  | .comp f g, hnd, offW, _, _, h => by
      simp only [passInputReads, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨c, hc, h1, h2, h3, h4, h5, h6⟩ := passInputReads_key rail vi r₀ f (List.nodup_append.mp hnd).1 offW h
        have hf := (recipeTriples_addresses f c hc).2
        refine ⟨c, List.mem_append_left _ hc, h1, h2, ?_, h4, List.mem_append_left _ h5, List.mem_append_left _ h6⟩
        rw [h3]
        simp only [atomWord, hf, ↓reduceIte]
      · obtain ⟨c, hc, h1, h2, h3, h4, h5, h6⟩ := passInputReads_key rail vi r₀ g (List.nodup_append.mp hnd).2.1 _ h
        have hg := (recipeTriples_addresses g c hc).2
        have hnf : c.2.2 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hg
        refine ⟨c, List.mem_append_right _ hc, h1, h2, ?_, h4, List.mem_append_right _ h5,
          List.mem_append_right _ h6⟩
        rw [h3]
        simp only [atomWord, hnf, ↓reduceIte]
        rw [nWord_eq_wordCount]
        omega
  | .tensor f g, hnd, offW, _, _, h => by
      simp only [passInputReads, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨c, hc, h1, h2, h3, h4, h5, h6⟩ := passInputReads_key rail vi r₀ f (List.nodup_append.mp hnd).1 offW h
        have hf := (recipeTriples_addresses f c hc).2
        refine ⟨c, List.mem_append_left _ hc, h1, h2, ?_, h4, List.mem_append_left _ h5, List.mem_append_left _ h6⟩
        rw [h3]
        simp only [atomWord, hf, ↓reduceIte]
      · obtain ⟨c, hc, h1, h2, h3, h4, h5, h6⟩ := passInputReads_key rail vi r₀ g (List.nodup_append.mp hnd).2.1 _ h
        have hg := (recipeTriples_addresses g c hc).2
        have hnf : c.2.2 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hg
        refine ⟨c, List.mem_append_right _ hc, h1, h2, ?_, h4, List.mem_append_right _ h5,
          List.mem_append_right _ h6⟩
        rw [h3]
        simp only [atomWord, hnf, ↓reduceIte]
        rw [nWord_eq_wordCount]
        omega

end Keys

section Merged

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (P : DecoProgram)

omit [RT.PrincipalReaders] in
/-- **The lifts used by a value do not depend on its members.** -/
theorem usedLifts_map {M M' : Type} (f : M → M') : ∀ (σ : DecoSel R₀ M) (ls : List H),
    usedLifts T lo P (σ.map f) ls = usedLifts T lo P σ ls
  | .lit _, _ => rfl
  | .ref _ _ _, _ => rfl
  | .cat x y, ls => by
      simp only [DecoSel.map, usedLifts, usedLifts_map f x, decoSelLetters_map, usedLifts_map f y]
  | .dupRef _ _ _ _, _ => rfl

end Merged

section Transport

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) {RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] (TL : LiftedLetters RT R.letters H)

/-- **The lift of the place `k` of the input of a transport is the lift of the end of the letter `k` of its source**
(Lemmas 14.22, 14.23 and 14.36); Lemma 14.24, the owners read at the right lifts of their vertices: at an input
key without rails holding a reference into the standalone nodes reading the source word of a transport of the owner
of the source, at the input lifts of the table node of the transport in the expression of the owner. -/
theorem usedLifts_input_transport (S : SharedPositions R) (P₀ : DecoProgram) {G : Type} [Group G] (pv : ℕ → G)
    (railM : Letter → Bool) (origI : ℕ → List (KeyPiece R)) (off : ℕ)
    (hfree : (origI off).any (pieceHasRail (compactProg S P₀) railM) = false) {j g : ℕ} {b : Bool}
    (hlk : S.inputs.lookup off = some (.ref j g b)) (lt : ℕ → ℕ → ℕ → H) {v s : ℕ} {r : Recipe}
    (hvr : (vertexAt p v).1 = .inr r) (hown : ownerOf p s = some (v, r)) (hnd : r.addresses.Nodup)
    {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) (hs : c.2.1 = s) (hl : NT.listOne c.1 = true)
    (hW : ((decoWordAt S.extra j b).map Prod.fst).map X.letterOf =
      outLettersC X (Dd.words p) (.identity (Dd.raOf p s, false) : CExpr R.signature))
    (ls : List H)
    (hls : ls = vertexInLifts X NT T Dd hpos transportLabel coreOf rail p TL v
      (atomWord (Dd.words p) NT (Dd.raOf p) (Dd.cutsAt p) r c.2.2 +
        inWords NT (Dd.words p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2)))
    {k : ℕ} (hk : k < (decoWordAt S.extra j b).length) :
    (usedLifts TL X.letterOf (compactProg S P₀)
        (mergedOracle (compactProg S P₀) pv railM (compactInputs S P₀.length) origI off) ls).getD k 1 =
      cutLift X NT Dd p TL (fun u => elimLift TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.segsOf p)
          (Dd.progOf p).length (Dd.addrOf p) (Dd.entOf p) p.1.ribbonNames.length
          ((initC X NT T Dd hpos transportLabel coreOf rail p).map projW) (vertexAt p u).2) lt (.own (s, k) false) := by
  have hdw : decoWordAt (compactProg S P₀) (j + P₀.length) b = decoWordAt S.extra j b :=
    decoWordAt_append_shiftRefs P₀ S.extra j b
  have hkey : atomWord (Dd.words p) NT (Dd.raOf p) (Dd.cutsAt p) r c.2.2 +
      inWords NT (Dd.words p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) <
        nWord (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r) := by
    refine atomWord_add_lt_nWord r hnd c hc _ ?_
    have := one_le_wordCount_tableExpr (NT := NT) (ws := Dd.words p) (l := c.1) (s := Dd.raOf p c.2.1)
      (t := Dd.raOf p c.2.2)
    rw [nWord_eq_wordCount, wordCount_couponExpr_listOne hl]
    omega
  rw [← usedLifts_map TL X.letterOf (compactProg S P₀) (fun _ : G => (1 : RT.Perms)),
    mergedOracle_input_ref pv (fun _ => (1 : RT.Perms)) S P₀ railM origI off hfree hlk]
  refine usedLifts_coupon_src X NT Dd p TL _ lt hown hnd hc hs hl (compactProg S P₀) (j + P₀.length) _ b
    (by rw [hdw]; exact hW) ls ?_ (by rw [hdw]; exact hk)
  rw [hls]
  exact inLiftsC_nodeExprReadsC_owner X NT T Dd p TL hvr _ hkey

end Transport

section Items

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState)

/-- **The item `k` read at an input with its key**: the origin of the key is a word node of an owner, and the item is
the item `k` of the letters read at the input of the owner there. -/
theorem inputRead_item_key {off k : ℕ} {e : CEnd} {d : Bool} {g : AccTerm}
    (h : (inputRead X NT T Dd hpos transportLabel coreOf rail p off)[k]? = some (.letter e d g)) :
    ∃ v r k' items, (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off = some (.word v k') ∧
      (vertexAt p v).1 = .inr r ∧ (passInputReads NT Dd transportLabel p r 0).lookup k' = some items ∧
      items[k]? = some (.letter e d g) := by
  unfold inputRead at h
  rcases ho : (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off with _ | o
  · simp [ho] at h
  · simp only [ho, Option.bind_some] at h
    cases o with
    | word v k' =>
        rcases hv : (vertexAt p v).1 with l | r
        · simp [hv] at h
        · simp only [hv] at h
          rcases hl : (passInputReads NT Dd transportLabel p r 0).lookup k' with _ | items
          · simp [hl] at h
          · simp only [hl, Option.getD_some] at h
            exact ⟨v, r, k', items, (by first | rfl | exact ho), (by first | rfl | exact hv),
              (by first | rfl | exact hl), h⟩
    | rotCup _ _ => simp at h
    | rotCap _ _ => simp at h
    | ribCap _ _ _ _ => simp at h

end Items

section Route

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (transportLabel : ℕ) (rail : Letter → Bool) (p : MacroState)

/-- The pieces of the inputs of an owner recipe have one piece per key, at the keys of the segments of its inputs. -/
theorem passInputPieces_nodup {vi : ℕ} {r : Recipe}
    (h : ((passInputSegs NT Dd transportLabel rail p vi r r 0).map Prod.fst).Nodup) :
    ((passInputPieces NT Dd transportLabel p r 0).map Prod.fst).Nodup := by
  have e := congrArg (List.map Prod.fst) (passInputPieces_keys NT Dd transportLabel rail p vi r r 0)
  simp only [List.map_map, Function.comp_def] at e
  rw [show (passInputPieces NT Dd transportLabel p r 0).map Prod.fst =
    (passInputSegs NT Dd transportLabel rail p vi r r 0).map Prod.fst from e]
  exact h

end Route

section RouteFree

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

set_option quotPrecheck false in
local notation "DT" => termDeco NT listOne tsrc rail p

/-- **The input of a transport carries no rail** (Lemmas 14.22 and 14.37): at the key of the input of a transport of an
owner, the piece of the input is the whole source word, which carries no rail, read in the compact program. -/
theorem inputPieces_railFree (S : SharedPositions R) {off v k' s' : ℕ} {r : Recipe}
    (hko : (finalKt X NT T DT hpos transportLabel coreOf rail p).2.2.1.lookup off = some (.word v k'))
    (hvr : (vertexAt p v).1 = .inr r) (hs' : s' ∈ r.addresses)
    (hpk : (passInputPieces NT DT transportLabel p r 0).lookup k' =
      some (.inr ((DT).raOf p s', true, 0, ((DT).segsAt p ((DT).raOf p s')).length, true)))
    (hsrc : ∀ j < (p.1.1.word s').length, rail (Expr.letterOf p.1.1 (s', j)) = false) :
    ((((finalKt X NT T DT hpos transportLabel coreOf rail p).2.2.1.lookup off).map
      (inputPieces NT DT transportLabel p)).getD []).any (pieceHasRail (compactProg S ((DT).prog p)) rail) = false := by
  have hv := lt_of_vertexAt_inr hvr
  have hQ : (DT).raOf p s' < ((DT).prog p).length := raOf_lt_derivedDeco NT _ p s'
  have hwd : ((DT).words p).word ((DT).raOf p s') = p.1.1.word s' :=
    words_derivedRa _ p (TrackW.mem_recipeAddrs_of_vertex p (vertexAt_mem p hv) hvr s' hs')
  have hdw : (decoWordAt (compactProg S ((DT).prog p)) ((DT).raOf p s') true).map Prod.fst =
      ((DT).words p).word ((DT).raOf p s') := by
    show ((compactProg S ((DT).prog p)).word _).map Prod.fst = _
    rw [compactProg, DecoProgram.word_append _ _ hQ]
    exact word_eraseDecorated _ _
  simp only [hko, Option.map_some, Option.getD_some, inputPieces, hvr, hpk, Option.toList, numberPieces,
    List.any_cons, List.any_nil, Bool.or_false, pieceHasRail]
  rw [railIn_letters, hdw, hwd, Nat.sub_zero, List.drop_zero]
  refine List.any_eq_false.mpr fun y hy => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take hy)
  have h := hsrc j hj
  rw [show Expr.letterOf p.1.1 (s', j) = (p.1.1.word s')[j] from List.getD_eq_getElem _ _ hj] at h
  rw [h]
  exact Bool.false_ne_true

end RouteFree

section RouteLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)
  {RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] (TL : LiftedLetters RT R.letters H)

set_option quotPrecheck false in
local notation "DT" => termDeco NT listOne tsrc rail p

set_option quotPrecheck false in
local notation "WS" => compressWords (termDeco NT listOne tsrc rail p).progOf (termDeco NT listOne tsrc rail p).addrOf p

include carries tableSrc stripL chartL in
/-- **The lifts of the places of the inputs of the transports give the read letters the sorts the lifts of their ends
give them** at a terminal state (Lemmas 14.22, 14.23 and 14.36; Lemmas 14.24 and 14.37; the hypothesis `hread` of
`inputPuts_of_ends`): the lift of the place `k` of the input at the key `off` is the lift used by the merged input there
at the lifts `ls`, the input lifts of the compiled expression at the lift one, and the lift of an end of an owner is
read at the lift of the row of its vertex in the elimination; when the sources of the transports carry no rail. -/
theorem inputLifts_route
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T DT hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT DT rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((DT).segsAt p ((DT).raOf p a)).length = (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT DT rail listOne tsrc p ss) (hrd : ReadsList NT DT p rd)
    (hT : TerminalState T p) (hP : (p.1.2.2.flatMap Prod.snd).Nodup)
    (empty : (WS).word ((DT).progOf p).length = [])
    (hout : ∀ v < p.1.2.2.length, OutOK X WS ((DT).addrOf p) (vertexAt p v).2
      (exprNodeW R (nodeExprReadsC X NT T (DT).progOf (DT).addrOf (DT).raOf (decoCapOf NT DT) p (vertexAt p v))))
    (hsrc : ∀ v r, (vertexAt p v).1 = .inr r → ∀ c ∈ recipeTriples r, c.1 = transportLabel →
      ∀ j < (p.1.1.word c.2.1).length, rail (Expr.letterOf p.1.1 (c.2.1, j)) = false)
    {G : Type} [Group G] (pv : ℕ → G) (origI : ℕ → List (KeyPiece R))
    (horigI : ∀ off, origI off = (((finalKt X NT T DT hpos transportLabel coreOf rail p).2.2.1.lookup off).map
      (inputPieces NT DT transportLabel p)).getD [])
    (ls : ℕ → List H)
    (hlsW : ∀ off, ls off = (inLiftsC (inPC TL X WS) (outPC TL X WS) 1
      (finalKt X NT T DT hpos transportLabel coreOf rail p).1).getD off [])
    (lt : ℕ → ℕ → ℕ → H) (q : Fin RT.letters → Bool) (leaf : ℕ → H) :
    ∀ off σ, (inputsOf X NT T DT hpos transportLabel coreOf rail p).lookup off = some σ →
      ∀ (k : ℕ) (e : CEnd) (d : Bool) (g : AccTerm),
        (inputRead X NT T DT hpos transportLabel coreOf rail p off)[k]? = some (.letter e d g) →
        q (TL.lo ((usedLifts TL X.letterOf (compactProg (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).build ((DT).prog p)) (mergedOracle (compactProg (cutReadsOf X NT T DT hpos transportLabel
            coreOf rail listOne tsrc p TP ss rd).build ((DT).prog p)) pv rail (compactInputs (cutReadsOf X NT T DT hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build ((DT).prog p).length) origI off)
            (ls off)).getD k 1)
          (X.letterOf (if d then dualLetter (endLetter DT p e).1 else (endLetter DT p e).1))) = false →
        RT.letterSort (TL.lo (cutLift X NT DT p TL (fun u => elimLift TL X WS ((DT).segsOf p) ((DT).progOf p).length
            ((DT).addrOf p) ((DT).entOf p) p.1.ribbonNames.length
            ((initC X NT T DT hpos transportLabel coreOf rail p).map projW) (vertexAt p u).2) lt e *
            (g.eval leaf (fun _ => 1))⁻¹) (X.letterOf (endLetter DT p e).1)) =
          RT.letterSort (TL.lo ((usedLifts TL X.letterOf (compactProg (cutReadsOf X NT T DT hpos transportLabel coreOf
            rail listOne tsrc p TP ss rd).build ((DT).prog p)) (mergedOracle (compactProg (cutReadsOf X NT T DT hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build ((DT).prog p)) pv rail (compactInputs (cutReadsOf
            X NT T DT hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build ((DT).prog p).length) origI off)
            (ls off)).getD k 1)
            (X.letterOf (if d then dualLetter (endLetter DT p e).1 else (endLetter DT p e).1))) := by
  intro off σ hσ k e d g hk _
  have hPF := portFacts_terminal hB.segs hB.opp hB.ports hB.once
  obtain ⟨v, r, k', items, hko, hvr, hl, hit⟩ := inputRead_item_key X NT T DT hpos transportLabel coreOf rail p hk
  have hv := lt_of_vertexAt_inr hvr
  have hndr := addresses_nodup_of_owner hPF hv hvr
  obtain ⟨c, hc, hlc, hct, hkk, hitems, hsegm, hpcm⟩ :=
    passInputReads_key NT DT transportLabel p rail v r r hndr 0 (mem_of_lookup_eq hl)
  subst hitems
  obtain ⟨hkn, hkk'⟩ := List.getElem?_eq_some_iff.mp hit
  simp only [wordItems, List.length_map, List.length_range] at hkn
  simp only [wordItems, List.getElem_map, List.getElem_range, ReadItem.letter.injEq] at hkk'
  obtain ⟨rfl, rfl, rfl⟩ := hkk'
  have hca := recipeTriples_addresses r c hc
  have hown : ownerOf p c.2.1 = some (v, r) := ownerOf_vertex hPF.addrs hv hvr hca.1
  -- the value of the positions with sharing at the input reads the source word
  have hndS : ((passInputSegs NT DT transportLabel rail p v r r 0).map Prod.fst).Nodup := by
    rw [← keys_passInputs NT DT transportLabel rail p (fun _ => []) (fun _ => []) v r r 0 0 []]
    exact passInputs_nodup NT ((DT).words p) ((DT).raOf p) ((DT).cutsAt p) ((DT).segsAt p) (fun _ => []) (fun _ => [])
      transportLabel r 0 0 []
  have hin : off ∈ (inputsOf X NT T DT hpos transportLabel coreOf rail p).map Prod.fst :=
    List.mem_map_of_mem (mem_of_lookup_eq hσ)
  obtain ⟨j, g', hjg, hpw⟩ := inputs_build_portWord X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p hB hC hE hF hRl hpr hseg TP hss hrd hin hko hvr hca.1 (lookup_of_mem_nodup hndS hsegm)
    (hsrc v r hvr c hc hct)
  -- the letters of the reference are the source word
  have hQ : (DT).raOf p c.2.1 < ((DT).prog p).length := raOf_lt_derivedDeco NT _ p c.2.1
  have hletters : (decoWordAt (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).build.extra j true).map Prod.fst = ((DT).words p).word ((DT).raOf p c.2.1) := by
    have e1 := pw_erase (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build.extra j
      false
    rw [Bool.not_false] at e1
    rw [← e1, hpw]
    show (eraseDecorated (compactProg _ ((DT).prog p))).word _ = _
    rw [← word_eraseDecorated, compactProg, DecoProgram.word_append _ _ hQ]
    exact word_eraseDecorated ((DT).prog p) ((DT).raOf p c.2.1)
  have hW : ((decoWordAt (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).build.extra j true).map Prod.fst).map X.letterOf =
        outLettersC X ((DT).words p) (.identity ((DT).raOf p c.2.1, false) : CExpr R.signature) := by
    rw [hletters]
    simp [outLettersC, portWordAt]
  have hlen : (decoWordAt (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).build.extra j true).length = ((DT).segsAt p ((DT).raOf p c.2.1)).length := by
    have h1 := congrArg List.length hletters
    rw [List.length_map] at h1
    have hw' : ((DT).words p).word ((DT).raOf p c.2.1) =
        (decoWordAt ((DT).prog p) ((DT).raOf p c.2.1) true).map Prod.fst :=
      (word_eraseDecorated ((DT).prog p) ((DT).raOf p c.2.1)).symm
    rw [h1, hw', List.length_map]
    exact length_decoWordAt_owner X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hv
      hvr hca.1
  -- the input lifts at the key are those of the table node of the transport
  have hls := inLiftsC_finalKt_word X NT T DT hpos transportLabel coreOf rail p TL hT hP empty hout off v k'
    (mem_of_lookup_eq hko)
  rw [hkk, Nat.zero_add] at hls
  -- the input pieces carry no rail
  have hfree := inputPieces_railFree X NT T hpos transportLabel coreOf listOne tsrc rail p
    (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build hko hvr hca.1
    (lookup_of_mem_nodup (passInputPieces_nodup NT DT transportLabel rail p hndS) hpcm) (hsrc v r hvr c hc hct)
  rw [← horigI] at hfree
  rw [usedLifts_input_transport X NT T DT hpos transportLabel coreOf rail p TL _ ((DT).prog p) pv rail origI off
    hfree hjg lt hvr hown hndr hc rfl hlc hW _ ((hlsW off).trans hls) (by rw [hlen]; exact hkn)]
  simp only [AccTerm.eval, inv_one, mul_one, Bool.false_eq_true, ↓reduceIte]

end RouteLifts

section RouteExpr

variable {n : ℕ} {S : CouponSignature n}

end RouteExpr

section RouteExprLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (dd : MacroState → RecipeDatum) (p : MacroState) {RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  (TL : LiftedLetters RT R.letters H)

end RouteExprLifts

end CutGraph

end SymPlGH.Record.Direct
