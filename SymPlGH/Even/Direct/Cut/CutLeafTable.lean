module

public import SymPlGH.Even.Direct.Cut.CutReadsP3
public import SymPlGH.Even.Direct.TrackNodesExprProg
public import SymPlGH.Even.Direct.TrackElimMoves
public import SymPlGH.Even.Direct.InWordsPieces

/-!
# The table of the leaves and of their word nodes as a program

See Lemma 14.34. At every coupon and every cap of an
owner recipe, keyed by the target of the coupon and the word of the cap, the number of variables, the top label and the
number of word nodes of its expression are read off the tokens of the expression of the leaf at the tables of the
expressions (`leafToksW`, `leafTabW`, `wcTabW`), and at every coupon the number of word nodes of the readers of its read
inputs off the numbers of the pieces of the spines of its source and its target (`inWordsTokW`, `iwTabW`). When the
tables agree with the decorated replay these are the numbers of the expressions of the leaves of the recipes
(`leafToksW_eq`), and the tables of the leaves are those the band system and the segments read (`leafTabW_leafL`,
`wcTabW_facts`, `iwTabW_facts`): the addresses of the recipes have no repetition, so every key has one entry. One pass
over the vertices computes the first two (`leafTabP`, `leafTabProgram_run`), another the third (`iwTabProgram`, `iwTabProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB WPB TB ifProgram ifProgram_run optCase optCase_run kindProgram tableAddr
  transTokC tokens_translateRecipeCut NodeTablePrograms tableB andP andP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram
  flatMapWithProgram_run filterWithProgram filterWithProgram_run exprTokensP exprTokensP_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run ltP ltP_run)
open SymPlGH.Record.Direct.TrackW (ExprTables exprTablesBits RecipeTablesOK NodeWindowPrograms couponExprW capW winAt
  nodeAt spineAt cutsAtT recipeAgree_of_ok translateRecipeCut_congr transTokCWP transTokCWP_run raProgram raProgram_run winsProgram
  winsProgram_run nodesP nodesP_run spinesProgram spinesProgram_run cutsP cutsP_run spineAtProgram spineAtProgram_run tableAddrP tableAddrP_run)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The leaf tokens with entries -/

/-- **The key of a leaf token**: the target of a coupon, the word of a cap. -/
def leafKey (t : Token) : ℕ := if t.1 = 0 then t.2.2.2 else t.2.1

/-- **A leaf token with an entry**: a coupon or a cap. -/
def hasEntry (t : Token) : Bool := decide (t.1 = 0 ∨ t.1 = 3)

/-- The leaf tokens of a recipe with entries. -/
def entryToks (r : Recipe) : List Token := (leafToks r).filter hasEntry

/-- **A leaf token is the token of its leaf.** -/
theorem serialize_leafExpr : ∀ (r : Recipe), ∀ t ∈ leafToks r, (leafExpr t).serialize = [t]
  | .coupon _ _ _, t, ht => by
      simp only [leafToks, Expr.serialize, List.filter_cons, List.filter_nil, List.mem_ite_nil_right,
        List.mem_singleton] at ht
      obtain ⟨-, rfl⟩ := ht
      rfl
  | .identity _, t, ht => by
      simp only [leafToks, Expr.serialize, List.filter_cons, List.filter_nil, List.mem_ite_nil_right,
        List.mem_singleton] at ht
      obtain ⟨-, rfl⟩ := ht
      rfl
  | .cup _, t, ht => by
      simp only [leafToks, Expr.serialize, List.filter_cons, List.filter_nil, List.mem_ite_nil_right,
        List.mem_singleton] at ht
      obtain ⟨-, rfl⟩ := ht
      rfl
  | .cap _, t, ht => by
      simp only [leafToks, Expr.serialize, List.filter_cons, List.filter_nil, List.mem_ite_nil_right,
        List.mem_singleton] at ht
      obtain ⟨-, rfl⟩ := ht
      rfl
  | .comp f g, t, ht => by
      simp only [leafToks, Expr.serialize, List.filter_append, List.mem_append, List.filter_cons, List.filter_nil]
        at ht
      rcases ht with (ht | ht) | ht
      · exact serialize_leafExpr f t ht
      · exact serialize_leafExpr g t ht
      · simp at ht
  | .tensor f g, t, ht => by
      simp only [leafToks, Expr.serialize, List.filter_append, List.mem_append, List.filter_cons, List.filter_nil]
        at ht
      rcases ht with (ht | ht) | ht
      · exact serialize_leafExpr f t ht
      · exact serialize_leafExpr g t ht
      · simp at ht

/-- **The keys of the leaves with entries are addresses of the recipe, in order.** -/
theorem entryKeys_sublist : ∀ r : Recipe, ((entryToks r).map leafKey).Sublist r.addresses
  | .coupon _ _ _ => by simp [entryToks, leafToks, Expr.serialize, hasEntry, leafKey, Expr.addresses]
  | .identity _ => by simp [entryToks, leafToks, Expr.serialize, hasEntry, Expr.addresses]
  | .cup _ => by simp [entryToks, leafToks, Expr.serialize, hasEntry, Expr.addresses]
  | .cap _ => by simp [entryToks, leafToks, Expr.serialize, hasEntry, leafKey, Expr.addresses]
  | .comp f g => by
      have h : entryToks (.comp f g) = entryToks f ++ entryToks g := by
        simp [entryToks, leafToks, Expr.serialize, List.filter_append, hasEntry]
      rw [h, List.map_append]
      exact (entryKeys_sublist f).append (entryKeys_sublist g)
  | .tensor f g => by
      have h : entryToks (.tensor f g) = entryToks f ++ entryToks g := by
        simp [entryToks, leafToks, Expr.serialize, List.filter_append, hasEntry]
      rw [h, List.map_append]
      exact (entryKeys_sublist f).append (entryKeys_sublist g)

/-! ## The tables of the leaves -/

section Tables

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (b : ℕ) (et : ExprTables)

/-- **The tokens of the expression of a leaf token at the tables.** -/
def leafToksW (t : Token) : List CToken :=
  transTokC (fun l s t => (couponExprW NT (winAt b et.wins) (TrackW.nodeAt et.nodes) (spineAt et.spines) l s t).tokens)
    (tableAddr et.ra) (fun w => (capW NT (winAt b et.wins) (tableAddr et.ra w) (cutsAtT et.cuts w)).tokens) t

/-- **The table of the leaves at the tables**: at every coupon and cap of every owner its number of variables and its
top label. -/
def leafTabW (p : MacroState) : LTT :=
  p.1.2.2.flatMap fun v =>
    match v.1 with
    | .inr r => (entryToks r).map fun t =>
        (leafKey t, (varCountT (leafToksW NT b et t), rootTermT (leafToksW NT b et t)))
    | .inl _ => []

/-- **The table of word nodes at the tables**: at every coupon and cap of every owner its number of word nodes. -/
def wcTabW (p : MacroState) : List (ℕ × ℕ) :=
  p.1.2.2.flatMap fun v =>
    match v.1 with
    | .inr r => (entryToks r).map fun t => (leafKey t, wordCountT (leafToksW NT b et t))
    | .inl _ => []

/-- **The input words of a leaf token at the tables**: at a coupon the word nodes of the readers of its read inputs,
from the numbers of the pieces of the spines of its source and its target; none at a cap. -/
def inWordsTokW (t : Token) : ℕ :=
  if t.1 = 0 then
    inWordsN NT t.2.1 (spineAt et.spines (tableAddr et.ra t.2.2.1)).length
      (spineAt et.spines (tableAddr et.ra t.2.2.2)).length
  else 0

/-- **The table of input words at the tables**: at every coupon and cap of every owner its number of input words. -/
def iwTabW (p : MacroState) : List (ℕ × ℕ) :=
  p.1.2.2.flatMap fun v =>
    match v.1 with
    | .inr r => (entryToks r).map fun t => (leafKey t, inWordsTokW NT et t)
    | .inl _ => []

/-- The keys of the leaf table are among the recipe addresses. -/
theorem leafTabW_keys (p : MacroState) :
    ((leafTabW NT b et p).map Prod.fst).Sublist (recipeAddrsOf p.1.2.2) := by
  unfold leafTabW recipeAddrsOf
  induction p.1.2.2 with
  | nil => exact List.Sublist.slnil
  | cons v vs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append]
      refine List.Sublist.append ?_ ih
      unfold ownerAddrs
      cases v.1 with
      | inl _ => exact List.Sublist.slnil
      | inr r =>
          rw [List.map_map]
          exact entryKeys_sublist r

/-- The keys of the word count table are among the recipe addresses. -/
theorem wcTabW_keys (p : MacroState) :
    ((wcTabW NT b et p).map Prod.fst).Sublist (recipeAddrsOf p.1.2.2) := by
  unfold wcTabW recipeAddrsOf
  induction p.1.2.2 with
  | nil => exact List.Sublist.slnil
  | cons v vs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append]
      refine List.Sublist.append ?_ ih
      unfold ownerAddrs
      cases v.1 with
      | inl _ => exact List.Sublist.slnil
      | inr r =>
          rw [List.map_map]
          exact entryKeys_sublist r

/-- The keys of the input word table are among the recipe addresses. -/
theorem iwTabW_keys (p : MacroState) :
    ((iwTabW NT et p).map Prod.fst).Sublist (recipeAddrsOf p.1.2.2) := by
  unfold iwTabW recipeAddrsOf
  induction p.1.2.2 with
  | nil => exact List.Sublist.slnil
  | cons v vs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append]
      refine List.Sublist.append ?_ ih
      unfold ownerAddrs
      cases v.1 with
      | inl _ => exact List.Sublist.slnil
      | inr r =>
          rw [List.map_map]
          exact entryKeys_sublist r

end Tables

section Agree

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {b : ℕ}
  (P : NodeTablePrograms NT b) (hb : 1 ≤ b) {Dd : ReplayDeco} {p : MacroState} {et : ExprTables}

/-- The table facts of a recipe hold at its leaves. -/
theorem recipeTablesOK_leaves : ∀ {r : Recipe}, RecipeTablesOK b Dd p et r → ∀ e ∈ leavesOf r,
    RecipeTablesOK b Dd p et e
  | .coupon _ _ _, h, e, he => by
      rw [show leavesOf (.coupon _ _ _) = [_] from rfl, List.mem_singleton] at he
      subst he
      exact h
  | .identity _, h, e, he => by
      rw [show leavesOf (.identity _) = [_] from rfl, List.mem_singleton] at he
      subst he
      exact h
  | .cup _, h, e, he => by
      rw [show leavesOf (.cup _) = [_] from rfl, List.mem_singleton] at he
      subst he
      exact h
  | .cap _, h, e, he => by
      rw [show leavesOf (.cap _) = [_] from rfl, List.mem_singleton] at he
      subst he
      exact h
  | .comp f g, h, e, he => by
      rw [show leavesOf (.comp f g) = leavesOf f ++ leavesOf g from rfl, List.mem_append] at he
      rcases he with he | he
      · exact recipeTablesOK_leaves h.1 e he
      · exact recipeTablesOK_leaves h.2 e he
  | .tensor f g, h, e, he => by
      rw [show leavesOf (.tensor f g) = leavesOf f ++ leavesOf g from rfl, List.mem_append] at he
      rcases he with he | he
      · exact recipeTablesOK_leaves h.1 e he
      · exact recipeTablesOK_leaves h.2 e he

include P hb in
/-- **The tokens of a leaf at the tables are the tokens of the expression of the leaf** when the tables agree with
the decorated replay at the leaf. -/
theorem leafToksW_eq (hg : et.Of b Dd p) {t : Token} (ht : (leafExpr t).serialize = [t])
    (hok : RecipeTablesOK b Dd p et (leafExpr t)) :
    leafToksW NT b et t = (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (leafExpr t)).tokens := by
  have h := tokens_translateRecipeCut (tableAddr et.ra)
    (couponExprW NT (winAt b et.wins) (TrackW.nodeAt et.nodes) (spineAt et.spines))
    (fun w => capW NT (winAt b et.wins) (tableAddr et.ra w) (cutsAtT et.cuts w)) (leafExpr t)
  rw [ht, List.flatMap_singleton] at h
  unfold leafToksW
  rw [← h, hg.ra]
  exact congrArg CExpr.tokens (translateRecipeCut_congr _ _ (recipeAgree_of_ok P hb Dd p et _ hok))

/-- The entry of a leaf token of a recipe vertex is in the leaf table. -/
theorem mem_leafTabW {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p v).1 = .inr r) {t : Token}
    (ht : t ∈ entryToks r) :
    (leafKey t, (varCountT (leafToksW NT b et t), rootTermT (leafToksW NT b et t))) ∈ leafTabW NT b et p := by
  unfold leafTabW
  have hvv : vertexAt p v = p.1.2.2[v] := by
    unfold vertexAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
  refine List.mem_flatMap.mpr ⟨p.1.2.2[v], List.getElem_mem hv, ?_⟩
  rw [← hvv, hr]
  exact List.mem_map.mpr ⟨t, ht, rfl⟩

/-- The word count of a leaf token of a recipe vertex is in the word count table. -/
theorem mem_wcTabW {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p v).1 = .inr r) {t : Token}
    (ht : t ∈ entryToks r) : (leafKey t, wordCountT (leafToksW NT b et t)) ∈ wcTabW NT b et p := by
  unfold wcTabW
  have hvv : vertexAt p v = p.1.2.2[v] := by
    unfold vertexAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
  refine List.mem_flatMap.mpr ⟨p.1.2.2[v], List.getElem_mem hv, ?_⟩
  rw [← hvv, hr]
  exact List.mem_map.mpr ⟨t, ht, rfl⟩

/-- The input words of a leaf token of a recipe vertex are in the input word table. -/
theorem mem_iwTabW {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p v).1 = .inr r) {t : Token}
    (ht : t ∈ entryToks r) : (leafKey t, inWordsTokW NT et t) ∈ iwTabW NT et p := by
  unfold iwTabW
  have hvv : vertexAt p v = p.1.2.2[v] := by
    unfold vertexAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
  refine List.mem_flatMap.mpr ⟨p.1.2.2[v], List.getElem_mem hv, ?_⟩
  rw [← hvv, hr]
  exact List.mem_map.mpr ⟨t, ht, rfl⟩

/-- The token of a coupon or a cap of a recipe. -/
theorem entryTok_of_leaf {r : Recipe} {e : Recipe} (he : e ∈ leavesOf r) :
    ∃ t ∈ leafToks r, e = leafExpr t ∧ (leafExpr t).serialize = [t] := by
  rw [leavesOf_eq_toks] at he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  exact ⟨t, ht, rfl, serialize_leafExpr r t ht⟩

include P hb in
/-- **The table of the leaves at the tables is the table the band system reads**, when the tables agree with the
decorated replay at every owner and the addresses of the recipes have no repetition. -/
theorem leafTabW_leafL (hg : et.Of b Dd p) (hnd : (recipeAddrsOf p.1.2.2).Nodup)
    (hok : ∀ v r, (vertexAt p v).1 = .inr r → RecipeTablesOK b Dd p et r) :
    ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ e ∈ leavesOf r, leafL (leafTabW NT b et p) e =
      (nVC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) e, rtC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) e) := by
  intro v hv r hr e he
  obtain ⟨t, ht, rfl, hser⟩ := entryTok_of_leaf he
  have hkeys := (leafTabW_keys NT b et p).nodup hnd
  have htoks := leafToksW_eq P hb hg hser (recipeTablesOK_leaves (hok v r hr) _ he)
  have hdata : (varCountT (leafToksW NT b et t), rootTermT (leafToksW NT b et t)) =
      (nVC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (leafExpr t),
        rtC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (leafExpr t)) := by
    rw [htoks, varCountT_tokens, rootTermT_tokens]
  obtain ⟨tg, a, s, u⟩ := t
  have hentry : hasEntry (tg, a, s, u) = true → (tg, a, s, u) ∈ entryToks r := fun h =>
    List.mem_filter.mpr ⟨ht, h⟩
  match tg, hentry, hdata with
  | 0, hentry, hdata =>
      have hm := mem_leafTabW (NT := NT) (b := b) (et := et) hv hr (hentry rfl)
      have hk : leafKey (0, a, s, u) = u := rfl
      rw [hk] at hm
      show ((leafTabW NT b et p).lookup u).getD (0, .one) = _
      rw [lookup_of_mem_nodup hkeys hm, Option.getD_some]
      exact hdata
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | n + 3, hentry, hdata =>
      have hs := hser
      simp only [leafExpr, Expr.serialize, List.cons.injEq, and_true] at hs
      have hm := mem_leafTabW (NT := NT) (b := b) (et := et) hv hr (hentry (by
        simp only [hasEntry, decide_eq_true_eq]
        right
        have := congrArg Prod.fst hs
        simp at this
        omega))
      have hk : leafKey (n + 3, a, s, u) = a := by simp [leafKey]
      rw [hk] at hm
      show ((leafTabW NT b et p).lookup a).getD (0, .one) = _
      rw [lookup_of_mem_nodup hkeys hm, Option.getD_some]
      exact hdata

include P hb in
/-- **The table of word nodes at the tables counts the word nodes of the leaves**: four per cut of a cap and its cap,
and those of the expression of a coupon. -/
theorem wcTabW_facts (hg : et.Of b Dd p) (hnd : (recipeAddrsOf p.1.2.2).Nodup)
    (hok : ∀ v r, (vertexAt p v).1 = .inr r → RecipeTablesOK b Dd p et r) {v : ℕ} {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) :
    (∀ w, Expr.cap w ∈ leavesOf r → ((wcTabW NT b et p).lookup w).getD 0 = 4 * (Dd.cutsAt p w).length + 1) ∧
      ∀ l s t, Expr.coupon l s t ∈ leavesOf r →
        ((wcTabW NT b et p).lookup t).getD 0 = wcR NT Dd p (.coupon l s t) := by
  have hv := lt_of_vertexAt_inr hr
  have hkeys := (wcTabW_keys NT b et p).nodup hnd
  have hdata : ∀ e ∈ leavesOf r, ∀ t ∈ leafToks r, e = leafExpr t → (leafExpr t).serialize = [t] →
      wordCountT (leafToksW NT b et t) = wcR NT Dd p e := by
    intro e he t _ het hser
    subst het
    rw [leafToksW_eq P hb hg hser (recipeTablesOK_leaves (hok v r hr) _ he), wordCountT_tokens]
  refine ⟨fun w hw => ?_, fun l s t hc => ?_⟩
  · obtain ⟨tk, htk, he, hser⟩ := entryTok_of_leaf hw
    have hcap : tk = (3, w, 0, 0) := by
      have h1 : (leafExpr tk).serialize = [(3, w, 0, 0)] := by rw [← he]; rfl
      rw [hser] at h1
      exact List.cons.inj h1 |>.1
    subst hcap
    have hm := mem_wcTabW (NT := NT) (b := b) (et := et) hv hr (List.mem_filter.mpr ⟨htk, by simp [hasEntry]⟩)
    have hk : leafKey (3, w, 0, 0) = w := rfl
    rw [hk] at hm
    rw [lookup_of_mem_nodup hkeys hm, Option.getD_some, hdata _ hw _ htk he hser]
    show wordCount (cutCap (readLetterAt NT (Dd.words p)) (Dd.raOf p w) ((Dd.cutsAt p w).map Prod.snd)) = _
    rw [wordCount_cutCap, List.length_map]
  · obtain ⟨tk, htk, he, hser⟩ := entryTok_of_leaf hc
    have hcp : tk = (0, l, s, t) := by
      have h1 : (leafExpr tk).serialize = [(0, l, s, t)] := by rw [← he]; rfl
      rw [hser] at h1
      exact List.cons.inj h1 |>.1
    subst hcp
    have hm := mem_wcTabW (NT := NT) (b := b) (et := et) hv hr (List.mem_filter.mpr ⟨htk, by simp [hasEntry]⟩)
    have hk : leafKey (0, l, s, t) = t := rfl
    rw [hk] at hm
    rw [lookup_of_mem_nodup hkeys hm, Option.getD_some, hdata _ hc _ htk he hser]

/-- **The table of input words at the tables counts the word nodes of the readers of the read inputs of every
coupon** of an owner, when the tables agree with the decorated replay at every owner and the addresses of the recipes
have no repetition. -/
theorem iwTabW_facts (hg : et.Of b Dd p) (hnd : (recipeAddrsOf p.1.2.2).Nodup)
    (hok : ∀ v r, (vertexAt p v).1 = .inr r → RecipeTablesOK b Dd p et r) {v : ℕ} {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) :
    ∀ l s t, Expr.coupon l s t ∈ leavesOf r →
      ((iwTabW NT et p).lookup t).getD 0 = inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) := by
  have hv := lt_of_vertexAt_inr hr
  have hkeys := (iwTabW_keys NT et p).nodup hnd
  intro l s t hc
  obtain ⟨tk, htk, he, hser⟩ := entryTok_of_leaf hc
  have hcp : tk = (0, l, s, t) := by
    have h1 : (leafExpr tk).serialize = [(0, l, s, t)] := by rw [← he]; rfl
    rw [hser] at h1
    exact List.cons.inj h1 |>.1
  subst hcp
  have hm := mem_iwTabW (NT := NT) (et := et) hv hr (List.mem_filter.mpr ⟨htk, by simp [hasEntry]⟩)
  have hk : leafKey (0, l, s, t) = t := rfl
  rw [hk] at hm
  have hag : TrackW.CouponAgrees b (Dd.words p) (winAt b et.wins) (TrackW.nodeAt et.nodes) (spineAt et.spines)
      (Dd.raOf p s) (Dd.raOf p t) := recipeTablesOK_leaves (hok v r hr) _ hc
  rw [lookup_of_mem_nodup hkeys hm, Option.getD_some, inWords_eq_counts]
  simp only [inWordsTokW, ↓reduceIte, hg.ra, hag.spine_s, hag.spine_t]

end Agree

/-! ## The tables as a program -/

section Prog

variable {I : Type} {eI : BitEncoding I}

/-- The key of a leaf token as a program (`leafKey`). -/
def leafKeyP (t : Program I Token eI tokenBits) : Program I ℕ eI NB :=
  ifProgram (isNatProgram (fstK t) 0) (sndK (sndK (sndK t))) (fstK (sndK t))

/-- Running the program `leafKeyP t` on `i` returns `leafKey (t.run i)`. -/
@[simp] theorem leafKeyProgram_run (t : Program I Token eI tokenBits) (i : I) : (leafKeyP t).run i = leafKey (t.run i) := by
  simp only [leafKeyP, ifProgram_run, isNatProgram_run, fstK_run, sndK_run, leafKey]
  by_cases h : (t.run i).1 = 0 <;> simp [h]

/-- Whether a leaf token has an entry, as a program (`hasEntry`). -/
def hasEntryProgram (t : Program I Token eI tokenBits) : Program I Bool eI BB :=
  ifProgram (isNatProgram (fstK t) 0) (constant _ BB true) (isNatProgram (fstK t) 3)

/-- Running the program `hasEntryProgram t` on `i` returns `hasEntry (t.run i)`. -/
@[simp] theorem hasEntryProgram_run (t : Program I Token eI tokenBits) (i : I) :
    (hasEntryProgram t).run i = hasEntry (t.run i) := by
  simp only [hasEntryProgram, ifProgram_run, isNatProgram_run, fstK_run, constant_run, hasEntry]
  by_cases h : (t.run i).1 = 0
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, false_or]
    exact decide_eq_decide.mpr Iff.rfl

/-- The leaf tokens with entries of a recipe as a program (`entryToks`). -/
def entryToksProgram (r : Program I Recipe eI exprBits) : Program I (List Token) eI (listBitEncoding tokenBits) :=
  filterWithProgram (filterWithProgram (exprTokensP.comp r) (ltP (fstK (entProgram tokenBits)) (natProgram 4))) (hasEntryProgram (entProgram tokenBits))

/-- Running the program `entryToksProgram r` on `i` returns `entryToks (r.run i)`. -/
@[simp] theorem entryToksProgram_run (r : Program I Recipe eI exprBits) (i : I) :
    (entryToksProgram r).run i = entryToks (r.run i) := by
  simp [entryToksProgram, entryToks, leafToks]

end Prog

section TabProg

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {b : ℕ}
  (P : NodeTablePrograms NT b) (Q : NodeWindowPrograms NT b)

/-- The input of the tables of the leaves: the state and the tables of the expressions. -/
abbrev LTIn := MacroState × ExprTables
/-- The encoding of the input of the tables of the leaves. -/
abbrev lTInB : BitEncoding LTIn := prodBitEncoding macroStateBits exprTablesBits

/-- The input of an entry: a leaf token, its vertex and the input. -/
abbrev LEIn := Token × (MacroVertex × LTIn)
/-- The encoding of the input of an entry. -/
abbrev lEInB : BitEncoding LEIn := prodBitEncoding tokenBits (prodBitEncoding macroVertexBits lTInB)

/-- **The tokens of the expression of a leaf token at the tables as a program** (`leafToksW`). -/
def leafToksWP : Program LEIn (List CToken) lEInB TB :=
  let et : Program LEIn ExprTables lEInB exprTablesBits := sndK (sndK (sndK (Program.identity lEInB)))
  transTokCWP P Q (fstK (Program.identity lEInB)) (raProgram et) (winsProgram et) (nodesP et) (spinesProgram et) (cutsP et)

/-- Running the program `leafToksWP P Q` on `x` returns `leafToksW NT b x.2.2.2 x.1`. -/
theorem leafToksWP_run (x : LEIn) : (leafToksWP P Q).run x = leafToksW NT b x.2.2.2 x.1 := by
  simp only [leafToksWP, transTokCWP_run, fstK_run, sndK_run, Program.identity_run, raProgram_run, winsProgram_run, nodesP_run,
    spinesProgram_run, cutsP_run, leafToksW]

/-- The vertices of the state of the input. -/
def ltVertsProgram : Program LTIn (List MacroVertex) lTInB (listBitEncoding macroVertexBits) :=
  (projectSecond tableB _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp
    (fstK (Program.identity lTInB))))

/-- Running the program `ltVertsProgram` on `x` returns `x.1.1.2.2`. -/
@[simp] theorem ltVertsProgram_run (x : LTIn) : ltVertsProgram.run x = x.1.1.2.2 := rfl

/-- The leaf tokens with entries of a vertex, input `(vertex, input)`. -/
def vertEntriesProgram : Program (MacroVertex × LTIn) (List Token) (prodBitEncoding macroVertexBits lTInB)
    (listBitEncoding tokenBits) :=
  ifProgram (isOwnerProgram (entProgram macroVertexBits)) (entryToksProgram (recipeOfProgram (entProgram macroVertexBits))) (constant _ _ [])

/-- Running the program `vertEntriesProgram` on `(v, x)` returns `match v.1 with`. -/
theorem vertEntriesProgram_run (v : MacroVertex) (x : LTIn) :
    vertEntriesProgram.run (v, x) = match v.1 with
      | .inr r => entryToks r
      | .inl _ => [] := by
  simp only [vertEntriesProgram, ifProgram_run, isOwnerProgram_run, entProgram_run, entryToksProgram_run, recipeOfProgram_run, constant_run]
  unfold isOwner recipeOf
  cases v.1 <;> rfl

/-- **The tables of the leaves and of their word nodes as a program**, input `(state, tables)` (`leafTabW`,
`wcTabW`). -/
def leafTabP : Program LTIn (LTT × List (ℕ × ℕ)) lTInB (prodBitEncoding lTB PLB) :=
  let ts : Program LEIn (List CToken) lEInB TB := leafToksWP P Q
  let key : Program LEIn ℕ lEInB NB := leafKeyP (fstK (Program.identity lEInB))
  let lt : Program LTIn LTT lTInB lTB :=
    flatMapWithProgram ltVertsProgram (mapWithProgram vertEntriesProgram (key.fanout ((varCountProgram ts).fanout (rootTermProgram.comp ts))))
  let wc : Program LTIn (List (ℕ × ℕ)) lTInB PLB :=
    flatMapWithProgram ltVertsProgram (mapWithProgram vertEntriesProgram (key.fanout (wordCountProgram ts)))
  lt.fanout wc

/-- Running the program `leafTabP P Q` on `(p, et)` returns `(leafTabW NT b et p, wcTabW NT b et
p)`. -/
theorem leafTabProgram_run (p : MacroState) (et : ExprTables) :
    (leafTabP P Q).run (p, et) = (leafTabW NT b et p, wcTabW NT b et p) := by
  simp only [leafTabP, Program.fanout_run, flatMapWithProgram_run, ltVertsProgram_run, mapWithProgram_run, Program.comp_run,
    leafKeyProgram_run, fstK_run, Program.identity_run, varCountProgram_run, rootTermProgram_run, wordCountProgram_run, leafToksWP_run]
  refine Prod.ext ?_ ?_
  · unfold leafTabW
    refine List.flatMap_congr fun v _ => ?_
    rw [vertEntriesProgram_run]
    cases v.1 <;> rfl
  · unfold wcTabW
    refine List.flatMap_congr fun v _ => ?_
    rw [vertEntriesProgram_run]
    cases v.1 <;> rfl

/-- **Whether a list of flags has a set flag**, as a program. -/
def anyFlagProgram {I : Type} {eI : BitEncoding I} (l : Program I (List Bool) eI (listBitEncoding BB)) :
    Program I Bool eI BB :=
  ltP (natProgram 0) (lengthProgram (filterWithProgram l (entProgram BB)))

/-- Some entry is set exactly when the number of set entries is positive. -/
theorem decide_pos_length_filter_id : ∀ bs : List Bool, decide (0 < (bs.filter id).length) = bs.any id
  | [] => rfl
  | true :: bs => by simp
  | false :: bs => by
      rw [List.filter_cons_of_neg (by simp), List.any_cons]
      simp only [id, Bool.false_or]
      exact decide_pos_length_filter_id bs

/-- Running the program `anyFlagProgram l` on `i` returns `(l.run i).any id`. -/
@[simp] theorem anyFlagProgram_run {I : Type} {eI : BitEncoding I} (l : Program I (List Bool) eI (listBitEncoding BB))
    (i : I) : (anyFlagProgram l).run i = (l.run i).any id := by
  simp only [anyFlagProgram, ltP_run, natProgram_run, lengthProgram_run, filterWithProgram_run, entProgram_run]
  exact decide_pos_length_filter_id _

/-- **The input words of a leaf token at the tables as a program** (`inWordsTokW`), input `(token, (vertex, input))`:
the flags of the pieces of the source and the target at the numbers of the pieces of their spines. -/
def inWordsTokWP : Program LEIn ℕ lEInB NB :=
  let tok : Program LEIn Token lEInB tokenBits := fstK (Program.identity lEInB)
  let et : Program LEIn ExprTables lEInB exprTablesBits := sndK (sndK (sndK (Program.identity lEInB)))
  let l : Program LEIn ℕ lEInB NB := fstK (sndK tok)
  let ss := spineAtProgram (tableAddrP (fstK (sndK (sndK tok))) (raProgram et)) (spinesProgram et)
  let ts := spineAtProgram (tableAddrP (sndK (sndK (sndK tok))) (raProgram et)) (spinesProgram et)
  let reads := andP (andP (anyFlagProgram (Q.flags.comp (l.fanout (ss.fanout ts)))) (ltP (natProgram 0) (lengthProgram ts)))
    (anyFlagProgram (Q.inFlags.comp (l.fanout (ts.fanout ss))))
  ifProgram (isNatProgram (fstK tok) 0) (ifProgram reads (lengthProgram ss) (natProgram 0)) (natProgram 0)

/-- Running the program `inWordsTokWP Q` on `x` returns `inWordsTokW NT x.2.2.2 x.1`. -/
theorem inWordsTokWP_run (x : LEIn) : (inWordsTokWP Q).run x = inWordsTokW NT x.2.2.2 x.1 := by
  simp only [inWordsTokWP, ifProgram_run, isNatProgram_run, fstK_run, sndK_run, Program.identity_run, andP_run, anyFlagProgram_run,
    Program.comp_run, Program.fanout_run, Q.flags_run, Q.inFlags_run, ltP_run, natProgram_run, lengthProgram_run, spineAtProgram_run,
    tableAddrP_run, raProgram_run, spinesProgram_run]
  unfold inWordsTokW inWordsN inReadsN
  by_cases h : x.1.1 = 0 <;> simp [h]

/-- **The table of input words at the tables as a program**, input `(state, tables)` (`iwTabW`). -/
def iwTabProgram : Program LTIn (List (ℕ × ℕ)) lTInB PLB :=
  flatMapWithProgram ltVertsProgram (mapWithProgram vertEntriesProgram ((leafKeyP (fstK (Program.identity lEInB))).fanout (inWordsTokWP Q)))

/-- Running the program `iwTabProgram Q` on `(p, et)` returns `iwTabW NT et p`. -/
theorem iwTabProgram_run (p : MacroState) (et : ExprTables) : (iwTabProgram Q).run (p, et) = iwTabW NT et p := by
  simp only [iwTabProgram, flatMapWithProgram_run, ltVertsProgram_run, mapWithProgram_run, Program.fanout_run, leafKeyProgram_run, fstK_run,
    Program.identity_run, inWordsTokWP_run]
  unfold iwTabW
  refine List.flatMap_congr fun v _ => ?_
  rw [vertEntriesProgram_run]
  cases v.1 <;> rfl

end TabProg

end SymPlGH.Record.Direct.CutGraph
