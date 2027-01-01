module

public import SymPlGH.Even.Direct.Cut.CutGraphRouteStrips
public import SymPlGH.Even.Direct.Cut.CutOriginsSpec
public import SymPlGH.Even.Direct.Cut.CutRunLetters
public import SymPlGH.Even.Direct.Route.RoutePiecesPure
public import SymPlGH.Even.Direct.TD.TDOracleTransfer
public import SymPlGH.Even.Direct.TD.TDOracleMergeW
public import SymPlGH.Even.Direct.CompactPhiW
public import SymPlGH.Even.Direct.Route.RouteTDKappaP
public import SymPlGH.Even.Direct.Leaf.LeafUnivProgram

/-!
# The merged values of the strips of the route

See Lemmas 14.36 and 14.37 (the strip
reads the far word and the reversed dual word; the rails are put back only at a key whose pieces carry a rail).

At an island strip of an owner recipe the segments are the run of the far word and the same run reversed and
dualized (`stripAt_passReadSegs`); the pieces are the first letters of the target and the last letters of its dual
reading (`stripAt_passPieces`). The target of an island strip is `Y · [Aᵛ, Aᵛ, A] · Yᵛ` with `Y` off the rails, so both
pieces are off the rails (`railIn_stripHalves`), and the merged value of the key is its compact value. The two runs
have one slice, so the compact value is one node of the positions with sharing read forward and then as its dual.

At the route, every island strip of the compiled expression sits at a key whose merged value is therefore one node
read forward and then backward (`routeStripKey_mergeTurnsW`), and so does every strip table met by the walk of the
expression with its addresses moved into the compressed program (`routeStripKey_fitW`; a strip of the walk is a strip
of the expression, `wordNodesFit_stripAt`, `stripAt_mapAddr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState}

/-- **The keys of the pieces of an owner recipe lie in the range of its word nodes**: they are the keys of its
segments (`passPieces_counts`). -/
theorem passPieces_keys (r' : Recipe) (offW : ℕ) :
    ∀ e ∈ passPieces X NT Dd hpos transportLabel coreOf rail p r' offW,
      offW ≤ e.1 ∧ e.1 < offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r') := by
  intro e he
  have hk : (passPieces X NT Dd hpos transportLabel coreOf rail p r' offW).map Prod.fst =
      (passReadSegs X NT Dd hpos transportLabel coreOf rail p 0 r' r' offW).map Prod.fst := by
    have h := congrArg (List.map Prod.fst) (passPieces_counts X NT Dd hpos transportLabel coreOf rail p 0 r' r' offW)
    simpa only [List.map_map, Function.comp_def] using h
  have hm : e.1 ∈ (passReadSegs X NT Dd hpos transportLabel coreOf rail p 0 r' r' offW).map Prod.fst :=
    hk ▸ List.mem_map_of_mem he
  obtain ⟨e', he', hee⟩ := List.mem_map.mp hm
  rw [← hee]
  exact passReadSegs_keys r' offW e' he'

/-- **The pieces of an island strip**: the first half of its target, forward, then the last half of the dual reading
of its target, both carrying a part. -/
def stripPieces (Dd : ReplayDeco) (p : MacroState) (s t : ℕ) : List (RawPiece R) :=
  [.inr (Dd.raOf p t, true, 0, ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2, true),
    .inr (Dd.raOf p t, false, (Dd.segsAt p (Dd.raOf p t)).length -
      ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2,
      (Dd.segsAt p (Dd.raOf p t)).length, true)]

/-- **At an island strip of a compiled owner recipe the pieces are the two halves of its target**, the first half
forward and the last half of the dual reading, when the strip is a strip shape of list `1` other than the transport
(as `stripAt_passReadSegs`). -/
theorem stripAt_passPieces (isStrip : ℕ → Bool) {l : ℕ} (hL : NT.listOne l = true) (ht : l ≠ transportLabel)
    {b : Bool} (hc : coreOf l = some (.sl b)) :
    ∀ (r' : Recipe) (offW off : ℕ) (s t : ℕ × Bool),
      StripAt isStrip (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r') off l s t →
        ∃ s₀ t₀, Expr.coupon l s₀ t₀ ∈ leavesOf r' ∧
          (passPieces X NT Dd hpos transportLabel coreOf rail p r' offW).lookup (offW + off) =
            some (stripPieces (R := R) Dd p s₀ t₀)
  | .coupon l0 s0 t0, offW, off, s, t, hs => by
      cases hL0 : NT.listOne l0
      · exact absurd hs (not_stripAt_of_tableFree isStrip _ (tableFree_couponExpr_of_not NT (Dd.words p) hL0)
          off l s t)
      · have htab : ∀ o, StripAt (R := R) isStrip (tableExpr NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0)) o l s t →
            StripAt (R := R) isStrip (.table l0 (Dd.raOf p s0, false) (Dd.raOf p t0, false)) o l s t := by
          intro o ho
          unfold tableExpr at ho
          split at ho
          · rcases ho with ho | ⟨-, ho⟩
            · exact ho
            · exact absurd ho (not_stripAt_of_tableFree isStrip _ (tableFree_freshReadOf ‹_›) _ l s t)
          · exact ho
        have hst : StripAt (R := R) isStrip (.table l0 (Dd.raOf p s0, false) (Dd.raOf p t0, false))
            (off - inWords NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0)) l s t ∧
            inWords NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0) ≤ off := by
          change StripAt isStrip (couponExpr NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0)) off l s t at hs
          unfold couponExpr at hs
          rw [ite_eq_left hL0] at hs
          cases hri : inReadOf NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0) with
          | none =>
              rw [hri] at hs
              rw [inWords_of_none hri, Nat.sub_zero]
              exact ⟨htab off hs, Nat.zero_le _⟩
          | some ri =>
              rw [hri] at hs
              rcases hs with hs | ⟨hle, hs⟩
              · exact absurd hs (not_stripAt_of_tableFree isStrip _ (tableFree_inReadOf hri) _ l s t)
              · have hw : inWords NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0) = wordCount ri := by
                  simp [inWords, hri]
                rw [hw]
                exact ⟨htab _ hs, hle⟩
        obtain ⟨⟨hoff, hll, -, -, -⟩, hle⟩ := hst
        have hoff' : off = inWords NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0) := by omega
        subst hoff' hll
        refine ⟨s0, t0, by simp [leavesOf], ?_⟩
        simp only [passPieces, hL0, ↓reduceIte, ht, hc, List.lookup, beq_self_eq_true]
        rfl
  | .identity _, _, _, _, _, hs => hs.elim
  | .cup _, _, _, _, _, hs => hs.elim
  | .cap _, _, off, s, t, hs =>
      absurd hs (not_stripAt_of_tableFree isStrip _ (tableFree_cutCap _ _ _) off l s t)
  | .comp f g, offW, off, s, t, hs => by
      rcases hs with hs | ⟨hle, hs⟩
      · obtain ⟨s₀, t₀, hm, h⟩ := stripAt_passPieces isStrip hL ht hc f offW off s t hs
        exact ⟨s₀, t₀, by simp [leavesOf, hm], by simp only [passPieces, List.lookup_append, h, Option.some_or]⟩
      · have hle' : wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) ≤ off := hle
        obtain ⟨s₀, t₀, hm, h⟩ := stripAt_passPieces isStrip hL ht hc g
          (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))
          (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) s t hs
        rw [show offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) +
            (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) = offW + off by omega] at h
        have hnone : (passPieces X NT Dd hpos transportLabel coreOf rail p f offW).lookup (offW + off) = none :=
          lookup_none_of_keys (fun e he => (passPieces_keys f offW e he).2) (by omega)
        exact ⟨s₀, t₀, by simp [leavesOf, hm],
          by simp only [passPieces, List.lookup_append, hnone, h, Option.none_or]⟩
  | .tensor f g, offW, off, s, t, hs => by
      rcases hs with hs | ⟨hle, hs⟩
      · obtain ⟨s₀, t₀, hm, h⟩ := stripAt_passPieces isStrip hL ht hc f offW off s t hs
        exact ⟨s₀, t₀, by simp [leavesOf, hm], by simp only [passPieces, List.lookup_append, h, Option.some_or]⟩
      · have hle' : wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) ≤ off := hle
        obtain ⟨s₀, t₀, hm, h⟩ := stripAt_passPieces isStrip hL ht hc g
          (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))
          (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) s t hs
        rw [show offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) +
            (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) = offW + off by omega] at h
        have hnone : (passPieces X NT Dd hpos transportLabel coreOf rail p f offW).lookup (offW + off) = none :=
          lookup_none_of_keys (fun e he => (passPieces_keys f offW e he).2) (by omega)
        exact ⟨s₀, t₀, by simp [leavesOf, hm],
          by simp only [passPieces, List.lookup_append, hnone, h, Option.none_or]⟩

end Owner

end CutGraph

/-! ## The halves of a strip off the rails -/

section Halves

variable {rail : Letter → Bool}

/-- **Both halves of an island strip carry no rail** (Lemma 14.37): a target `Y · [Aᵛ, Aᵛ, A] · Yᵛ` over a source
`[Aᵛ, Aᵛ, A]`, `Y` off the rails, read on its first `|Y|` letters and on the last `|Y|` letters of its dual reading. -/
theorem railIn_stripHalves (hdual : ∀ a, rail (dualLetter a) = rail a) {P : DecoProgram} {i : ℕ} {A : ℕ}
    {Y : Word} (hY : ∀ y ∈ Y, rail y = false)
    (hW : (decoWordAt P i true).map Prod.fst = Y ++ (enlargedLegWord A ++ WordNode.dualWord Y)) {n m : ℕ}
    (hn : n = (Y ++ (enlargedLegWord A ++ WordNode.dualWord Y)).length) (hm : m = (enlargedLegWord A).length) :
    railIn P rail i true 0 ((n - m) / 2) = false ∧ railIn P rail i false (n - (n - m) / 2) n = false := by
  have hk : (n - m) / 2 = Y.length := by
    subst hn hm
    simp only [List.length_append, length_dualWord]
    omega
  have hlenP : (decoWordAt P i true).length = n := by
    rw [hn, ← hW, List.length_map]
  rw [hk]
  refine ⟨List.any_eq_false.mpr fun t ht => ?_, List.any_eq_false.mpr fun t ht => ?_⟩
  · simp only [List.drop_zero, Nat.sub_zero] at ht
    have h1 : t.1 ∈ ((decoWordAt P i true).take Y.length).map Prod.fst := List.mem_map_of_mem ht
    rw [List.map_take, hW, List.take_left' rfl] at h1
    rw [hY _ h1]
    exact Bool.false_ne_true
  · have hfalse : decoWordAt P i false = ((decoWordAt P i true).reverse).map DecoLetter.dual := by
      simp [decoWordAt]
    rw [hfalse] at ht
    have ht' := List.mem_of_mem_take ht
    rw [← List.map_drop, List.mem_map] at ht'
    obtain ⟨u, hu, rfl⟩ := ht'
    rw [List.drop_reverse, hlenP, show n - (n - Y.length) = Y.length by omega, List.mem_reverse] at hu
    have h1 : u.1 ∈ ((decoWordAt P i true).take Y.length).map Prod.fst := List.mem_map_of_mem hu
    rw [List.map_take, hW, List.take_left' rfl] at h1
    show ¬ rail (dualLetter u.1) = true
    rw [hdual, hY _ h1]
    exact Bool.false_ne_true

end Halves

/-! ## A key of the merged table -/

section Merged

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (P : DecoProgram) (ws₀ : List GroupWordNode)

/-- **The merged table at a listed key** is the merged value of the key at the group words reached before it. -/
theorem lookup_mergeTurnsW_mem (rail : Letter → Bool) (turns : List (ℕ × DecoSel R₀ ℕ))
    (origs : List (ℕ × List (KeyPiece R₀))) :
    ∀ (offs : List ℕ) (ws : List GroupWordNode) (off : ℕ), off ∈ offs →
      ∃ ws', (mergeTurnsW P ws₀ rail turns origs offs ws).1.lookup off =
        some (mergeKeyW P ws₀ rail ((turns.lookup off).getD (.lit [])) ((origs.lookup off).getD []) ws').1
  | [], _, _, h => absurd h List.not_mem_nil
  | o :: offs, ws, off, h => by
      by_cases ho : off = o
      · subst ho
        exact ⟨ws, by simp [mergeTurnsW]⟩
      · have hb : (off == o) = false := beq_false_of_ne ho
        obtain ⟨ws', h'⟩ := lookup_mergeTurnsW_mem rail turns origs offs _ off
          ((List.mem_cons.mp h).resolve_left ho)
        exact ⟨ws', by simp only [mergeTurnsW, List.lookup, hb]; exact h'⟩

/-- **A key without rails keeps its compact value** with its members guarded. -/
theorem mergeKeyW_of_railFree (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (pieces : List (KeyPiece R₀))
    (ws : List GroupWordNode) (h : ∀ q ∈ pieces, pieceHasRail P rail q = false) :
    (mergeKeyW P ws₀ rail τ pieces ws).1 = τ.map (guardAddr ws₀) := by
  have hany : pieces.any (pieceHasRail P rail) = false := by
    rw [List.any_eq_false]
    intro q hq
    rw [h q hq]
    exact Bool.false_ne_true
  simp only [mergeKeyW, hany, Bool.false_eq_true, ↓reduceIte]

end Merged

/-! ## The strips of an expression along its walk -/

section Walk

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (isStrip : ℕ → Bool)

/-- Moving the addresses keeps the number of word nodes. -/
theorem wordCount_mapAddr (f : ℕ × Bool → ℕ × Bool) :
    ∀ c : CExpr R₀.signature, wordCount (c.mapAddr f) = wordCount c
  | .comp a b => by simp only [CExpr.mapAddr, wordCount, wordCount_mapAddr f a, wordCount_mapAddr f b]
  | .tensor a b => by simp only [CExpr.mapAddr, wordCount, wordCount_mapAddr f a, wordCount_mapAddr f b]
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl

/-- **A strip of an expression with its addresses moved is a strip of the expression** at the same key, with the
addresses before the move. -/
theorem stripAt_mapAddr (f : ℕ × Bool → ℕ × Bool) :
    ∀ (c : CExpr R₀.signature) (off l : ℕ) (s' t' : ℕ × Bool), StripAt isStrip (c.mapAddr f) off l s' t' →
      ∃ s t, StripAt isStrip c off l s t ∧ f s = s' ∧ f t = t'
  | .table l₀ s t, off, l, s', t', h => by
      obtain ⟨h0, hl, hs, ht, hi⟩ := h
      exact ⟨s, t, ⟨h0, hl, rfl, rfl, hi⟩, hs, ht⟩
  | .comp a b, off, l, s', t', h => by
      rcases h with h | ⟨hle, h⟩
      · obtain ⟨s, t, hst, hs, ht⟩ := stripAt_mapAddr f a off l s' t' h
        exact ⟨s, t, Or.inl hst, hs, ht⟩
      · rw [wordCount_mapAddr] at hle h
        obtain ⟨s, t, hst, hs, ht⟩ := stripAt_mapAddr f b _ l s' t' h
        exact ⟨s, t, Or.inr ⟨hle, hst⟩, hs, ht⟩
  | .tensor a b, off, l, s', t', h => by
      rcases h with h | ⟨hle, h⟩
      · obtain ⟨s, t, hst, hs, ht⟩ := stripAt_mapAddr f a off l s' t' h
        exact ⟨s, t, Or.inl hst, hs, ht⟩
      · rw [wordCount_mapAddr] at hle h
        obtain ⟨s, t, hst, hs, ht⟩ := stripAt_mapAddr f b _ l s' t' h
        exact ⟨s, t, Or.inr ⟨hle, hst⟩, hs, ht⟩
  | .identity _, _, _, _, _, h => h.elim
  | .cup _, _, _, _, _, h => h.elim
  | .cap _, _, _, _, _, h => h.elim
  | .occ _, _, _, _, _, h => h.elim
  | .read _, _, _, _, _, h => h.elim
  | .select _, _, _, _, _, h => h.elim

variable {RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A strip table met by the walk of an expression from an offset is a strip of the expression** at the walk offset
less the start, whenever the strips of the expression are the keys of a condition `G`. -/
theorem wordNodesFit_stripAt_of (G : ℕ → ℕ → ℕ × Bool → ℕ × Bool → Prop) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (o₀ : ℕ),
      (∀ o l s t, o₀ ≤ o → StripAt isStrip c (o - o₀) l s t → G o l s t) →
      WordNodesFit T X ws (fun _ J o => ∀ l s t, J = .table l s t → isStrip l = true → G o l s t) ρ c o₀
  | _, .comp f g, o₀, h => ⟨wordNodesFit_stripAt_of G _ f o₀ fun o l s t hle hs => h o l s t hle (Or.inl hs),
      wordNodesFit_stripAt_of G _ g (o₀ + nWord f) fun o l s t hle hs => h o l s t (by omega)
        (Or.inr ⟨by rw [← nWord_eq_wordCount]; omega, by
          rw [← nWord_eq_wordCount, show o - o₀ - nWord f = o - (o₀ + nWord f) by omega]; exact hs⟩)⟩
  | _, .tensor f g, o₀, h => ⟨wordNodesFit_stripAt_of G _ f o₀ fun o l s t hle hs => h o l s t hle (Or.inl hs),
      wordNodesFit_stripAt_of G _ g (o₀ + nWord f) fun o l s t hle hs => h o l s t (by omega)
        (Or.inr ⟨by rw [← nWord_eq_wordCount]; omega, by
          rw [← nWord_eq_wordCount, show o - o₀ - nWord f = o - (o₀ + nWord f) by omega]; exact hs⟩)⟩
  | _, .table l₀ s₀ t₀, o₀, h => fun l s t hJ hi => by
      simp only [CExpr.table.injEq] at hJ
      obtain ⟨rfl, rfl, rfl⟩ := hJ
      exact h o₀ _ _ _ le_rfl ⟨by omega, rfl, rfl, rfl, hi⟩
  | _, .identity _, _, _ => fun _ _ _ hJ => by cases hJ
  | _, .cup _, _, _ => fun _ _ _ hJ => by cases hJ
  | _, .cap _, _, _ => fun _ _ _ hJ => by cases hJ
  | _, .occ _, _, _ => trivial
  | _, .read _, _, _ => trivial
  | _, .select _, _, _ => trivial

/-- **Every strip table met by the walk of an expression is a strip of the expression at its walk offset.** -/
theorem wordNodesFit_stripAt (ρ : H) (c : CExpr R₀.signature) :
    WordNodesFit T X ws (fun _ J o => ∀ l s t, J = .table l s t → isStrip l = true → StripAt isStrip c o l s t) ρ c 0 :=
  wordNodesFit_stripAt_of isStrip T X ws _ ρ c 0 fun o l s t _ hs => by rwa [Nat.sub_zero] at hs

end Walk

/-! ## At the route -/

namespace CutGraph

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

open SymPlGH.Record.Direct.KeyRuns

set_option quotPrecheck false

local notation "RD" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "XE" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "TT" => routeTable X (routeTyping X)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

end Route

end CutGraph

end SymPlGH.Record.Direct
