module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoSiteTags
public import SymPlGH.Paper.Section14RecordPlusRunsChainSearch
public import SymPlGH.Paper.Section14RecordPlusEntryDecoTurns

/-!
# The site map of the evaluation expression of a record (Section 14.10; Lemma 14.37)

The tokens of the evaluation expression of a record and of its expansion `D⁺` are assembled from the templates of the
nodes of the record, which agree off the detached trees and the fixed tensors (the special nodes, `Record.specNode`).
Tagging the literal tokens of every template by their node and place (`Record.privTags`, `Record.pubTags`), every word
node of the evaluation expression carries the tag of its token, and a word node whose tag names an ordinary node
(`Record.PrivOrdinary`) is sent to the word node of `D⁺` with the same tag (`Record.privSiteMap`). The two word nodes
have the same node (`privSiteMap_spec`), and every ordinary word node is sent somewhere (`privSiteMap_ordinary`), in
particular every ordinary transport table (`privSiteMap_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The word nodes with their tags -/

/-- **The word tokens of a list of tokens with their tags**, from the offset `off` and the leaf `o`. -/
def wordTagsFrom : List (CToken × CToken) → ℕ → ℕ → List (ℕ × ℕ × CToken × CToken)
  | [], _, _ => []
  | (t, a) :: ts, off, o => (if isWordTok t then [(off, o, t, a)] else []) ++
      wordTagsFrom ts (off + if isWordTok t then 1 else 0) (o + if isLeafTok t then 1 else 0)

theorem map_wordTagsFrom : ∀ (T A : List CToken) (off o : ℕ), T.length ≤ A.length →
    (wordTagsFrom (T.zip A) off o).map (fun x => (x.1, x.2.1, x.2.2.1)) = wordToksFrom T off o
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, h => by simp at h
  | t :: T, a :: A, off, o, h => by
      simp only [List.zip_cons_cons, wordTagsFrom, wordToksFrom, List.map_append]
      rw [map_wordTagsFrom T A _ _ (by simp at h; omega)]
      congr 1
      split_ifs <;> rfl

theorem mem_wordTagsFrom : ∀ (T A : List CToken) (off o : ℕ) (x : ℕ × ℕ × CToken × CToken),
    x ∈ wordTagsFrom (T.zip A) off o → ∃ p : ℕ, T[p]? = some x.2.2.1 ∧ A[p]? = some x.2.2.2
  | [], _, _, _, _, hx => by simp [wordTagsFrom] at hx
  | _ :: _, [], _, _, _, hx => by simp [wordTagsFrom] at hx
  | t :: T, a :: A, off, o, x, hx => by
      simp only [List.zip_cons_cons, wordTagsFrom, List.mem_append] at hx
      rcases hx with hx | hx
      · split_ifs at hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact ⟨0, rfl, rfl⟩
        · simp at hx
      · obtain ⟨p, h1, h2⟩ := mem_wordTagsFrom T A _ _ x hx
        exact ⟨p + 1, h1, h2⟩

theorem exists_wordTagsFrom : ∀ (T A : List CToken) (off o p : ℕ) (t a : CToken),
    T[p]? = some t → isWordTok t = true → A[p]? = some a →
      ∃ x ∈ wordTagsFrom (T.zip A) off o, x.2.2.1 = t ∧ x.2.2.2 = a
  | [], _, _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, h => by simp at h
  | t' :: T, a' :: A, off, o, 0, t, a, h1, hw, h2 => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1 h2
      exact ⟨(off, o, t', a'), by simp [wordTagsFrom, hw], rfl, rfl⟩
  | t' :: T, a' :: A, off, o, p + 1, t, a, h1, hw, h2 => by
      simp only [List.getElem?_cons_succ] at h1 h2
      obtain ⟨x, hx, e1, e2⟩ := exists_wordTagsFrom T A _ _ p t a h1 hw h2
      exact ⟨x, by simp only [List.zip_cons_cons, wordTagsFrom, List.mem_append]; exact Or.inr hx, e1, e2⟩

/-- **A word node is determined by its token.** -/
theorem eq_of_nodeTok {n : ℕ} {S : CouponSignature n} {J J' : CExpr S}
    (hJ : (∃ l s t, J = .table l s t) ∨ (∃ q, J = .identity q) ∨ (∃ q, J = .cup q) ∨ (∃ q, J = .cap q))
    (hJ' : (∃ l s t, J' = .table l s t) ∨ (∃ q, J' = .identity q) ∨ (∃ q, J' = .cup q) ∨ (∃ q, J' = .cap q))
    (h : nodeTok J = nodeTok J') : J = J' := by
  rcases hJ with ⟨l, s, t, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
  rcases hJ' with ⟨l', s', t', rfl⟩ | ⟨q', rfl⟩ | ⟨q', rfl⟩ | ⟨q', rfl⟩ <;>
  simp [nodeTok, CExpr.tokens] at h ⊢ <;> tauto

/-- **The word node of a word token of an expression**: a token of a word node at an offset is the token of the word
node at that offset. -/
theorem wordNode_of_wordToks {n : ℕ} {S : CouponSignature n} (c : CExpr S) {x : ℕ × ℕ × CToken}
    (hx : x ∈ wordToksFrom c.tokens 0 0) : ∃ e ∈ wordNodesFrom c 0 0, e.1 = x.1 ∧ nodeTok e.2.2 = x.2.2 := by
  rw [wordToksFrom_tokens] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact ⟨e, he, rfl, rfl⟩

/-- **A word node is determined by its offset.** -/
theorem eq_of_offset_wordNodes {n : ℕ} {S : CouponSignature n} (c : CExpr S) {e₁ e₂ : ℕ × ℕ × CExpr S}
    (h₁ : e₁ ∈ wordNodesFrom c 0 0) (h₂ : e₂ ∈ wordNodesFrom c 0 0) (h : e₁.1 = e₂.1) : e₁ = e₂ := by
  obtain ⟨l₁, g₁⟩ := getElem_wordNodesFrom c h₁
  obtain ⟨l₂, g₂⟩ := getElem_wordNodesFrom c h₂
  rw [← g₁, ← g₂]
  simp only [h]

/-! ## At a record -/

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)

/-- **The special nodes of a record**: the detached trees and the fixed tensors. -/
def Record.specNode (r : Record) (k : ℕ) : Bool :=
  match r.exprs.getD k (.cup 0) with
  | .detached _ _ => true
  | .fixed _ _ _ => true
  | .fixedMap _ _ _ => true
  | _ => false

/-- The templates of the nodes of the evaluation expression. -/
abbrev Record.privTm (r : Record) : ℕ → ENode → Option (List Seg) :=
  evalTemplate Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K)

/-- The templates of the nodes of `D⁺`. -/
abbrev Record.pubTm (r : Record) : ℕ → ENode → Option (List Seg) :=
  Cat.nodeTemplate r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
    (r.exprLegs K)

/-- **The tags of the tokens of the evaluation expression.** -/
def Record.privTags (r : Record) : List CToken :=
  ((plusFromT (fun k e => tagTm k (Record.privTm Cat Ev K starts r k e)) 0 [] r.exprs).getD r.rootNode none).getD []

/-- **The tags of the tokens of `D⁺`.** -/
def Record.pubTags (r : Record) : List CToken :=
  ((plusFromT (fun k e => tagTm k (Record.pubTm Cat K r k e)) 0 [] r.exprs).getD r.rootNode none).getD []

/-- The word nodes of the evaluation expression with their tags. -/
def Record.privWordTags (r : Record) : List (ℕ × ℕ × CToken × CToken) :=
  wordTagsFrom ((Record.evalWith Cat Ev K starts r).2.tokens.zip (Record.privTags Cat Ev K starts r)) 0 0

/-- The word nodes of `D⁺` with their tags. -/
def Record.pubWordTags (r : Record) : List (ℕ × ℕ × CToken × CToken) :=
  wordTagsFrom ((Record.plusD Cat K r).tokens.zip (Record.pubTags Cat K r)) 0 0

/-- **The tag of a word node of the evaluation expression.** -/
def Record.privTagOf (r : Record) (e : ℕ × ℕ × CExpr P.R.signature) : Option CToken :=
  ((Record.privWordTags Cat Ev K starts r).find? fun x => decide (x.1 = e.1)).map fun x => x.2.2.2

/-- **An ordinary word node of the evaluation expression**: its tag names a node that is neither a detached tree nor a
fixed tensor. -/
def Record.PrivOrdinary (r : Record) (e : ℕ × ℕ × CExpr P.R.signature) : Prop :=
  ∃ τ, Record.privTagOf Cat Ev K starts r e = some τ ∧ Record.specNode r τ.1 = false

/-- **The site map** of the evaluation expression of a record: an ordinary word node is sent to the word node of `D⁺`
with the same tag. -/
def Record.privSiteMap (r : Record) (e : ℕ × ℕ × CExpr P.R.signature) : Option (ℕ × ℕ × CExpr P.R.signature) :=
  (Record.privTagOf Cat Ev K starts r e).bind fun τ =>
    if Record.specNode r τ.1 then none else
      ((Record.pubWordTags Cat K r).find? fun y => y.2.2.2 == τ).bind fun y =>
        (wordNodesFrom (Record.plusD Cat K r) 0 0)[y.1]?

/-! ### The tags name the tokens -/

theorem privTags_tagOK (r : Record)
    (hs : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome) :
    TagOK (fun k => Record.privTm Cat Ev K starts r k (r.exprs.getD k (.cup 0)))
      (Record.evalWith Cat Ev K starts r).2.tokens (Record.privTags Cat Ev K starts r) ∧
      ((plusFromT (fun k e => tagTm k (Record.privTm Cat Ev K starts r k e)) 0 [] r.exprs).getD r.rootNode
        none).isSome := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
  have hT := tokens_evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 [] []
    r.exprs rfl (by simp) r.rootNode y hy
  obtain ⟨A, hA, hok⟩ := tagOK_plusFromT (Record.privTm Cat Ev K starts r)
    (fun k => Record.privTm Cat Ev K starts r k (r.exprs.getD k (.cup 0))) 0 [] [] r.exprs
    (fun k hk => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]) (by simp) rfl r.rootNode _ hT
  have htok : (Record.evalWith Cat Ev K starts r).2.tokens = y.tokens := by
    unfold Record.evalWith Record.evalWithG
    rw [hy]; rfl
  refine ⟨?_, by rw [hA]; rfl⟩
  unfold Record.privTags
  rw [htok, hA]
  exact hok

theorem pubTags_tagOK (r : Record)
    (hs : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome) :
    TagOK (fun k => Record.pubTm Cat K r k (r.exprs.getD k (.cup 0)))
      (Record.plusD Cat K r).tokens (Record.pubTags Cat K r) ∧
      ((plusFromT (fun k e => tagTm k (Record.pubTm Cat K r k e)) 0 [] r.exprs).getD r.rootNode none).isSome := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
  have hT := tokens_plusFrom Cat r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
    K (r.exprLegs K) 0 [] [] r.exprs rfl (by simp) r.rootNode y hy
  obtain ⟨A, hA, hok⟩ := tagOK_plusFromT (Record.pubTm Cat K r)
    (fun k => Record.pubTm Cat K r k (r.exprs.getD k (.cup 0))) 0 [] [] r.exprs
    (fun k hk => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]) (by simp) rfl r.rootNode _ hT
  have htok : (Record.plusD Cat K r).tokens = y.tokens := by
    unfold Record.plusD Record.plusWith Record.plusWithG
    rw [hy]; rfl
  refine ⟨?_, by rw [hA]; rfl⟩
  unfold Record.pubTags
  rw [htok, hA]
  exact hok

/-- **The templates of the evaluation and of `D⁺` agree at an ordinary node**, at the starts of the runs. -/
theorem privTm_eq_pubTm (r : Record) (hst : starts = Record.runStarts Cat K r) (k : ℕ) (e : ENode)
    (hk : (match e with | .detached _ _ => true | .fixed _ _ _ => true | .fixedMap _ _ _ => true | _ => false) =
      false) :
    Record.privTm Cat Ev K starts r k e = Record.pubTm Cat K r k e := by
  subst hst
  cases e <;> simp_all [evalTemplate]

/-! ### The site map -/

/-- **The site map sends a word node of the evaluation expression to a word node of `D⁺` with the same node**, when
both expressions are assembled at the content of the plane, at the starts of the runs. -/
theorem privSiteMap_spec (r : Record) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e e' : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (h : Record.privSiteMap Cat Ev K starts r e = some e') :
    e' ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 ∧ e'.2.2 = e.2.2 := by
  obtain ⟨hokP, -⟩ := privTags_tagOK Cat Ev K starts r hsP
  obtain ⟨hokQ, -⟩ := pubTags_tagOK Cat K r hsQ
  unfold Record.privSiteMap at h
  obtain ⟨τ, hτ, h1⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h1 with hsp
  obtain ⟨y, hy, h2⟩ := Option.bind_eq_some_iff.mp h1
  unfold Record.privTagOf at hτ
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hτ
  have hxm : x ∈ wordTagsFrom ((Record.evalWith Cat Ev K starts r).2.tokens.zip (Record.privTags Cat Ev K starts r))
      0 0 := List.mem_of_find?_eq_some hx
  have hxo : x.1 = e.1 := by simpa using List.find?_some hx
  have hym : y ∈ wordTagsFrom ((Record.plusD Cat K r).tokens.zip (Record.pubTags Cat K r)) 0 0 :=
    List.mem_of_find?_eq_some hy
  have hyt : y.2.2.2 = x.2.2.2 := by simpa using List.find?_some hy
  obtain ⟨p, hp1, hp2⟩ := mem_wordTagsFrom _ _ 0 0 x hxm
  obtain ⟨k, s, j, hkτ, hlitP⟩ := hokP.2 p _ hp2
  obtain ⟨p', hq1, hq2⟩ := mem_wordTagsFrom _ _ 0 0 y hym
  rw [hyt] at hq2
  obtain ⟨k', s', j', hkτ', hlitQ⟩ := hokQ.2 p' _ hq2
  rw [hkτ] at hkτ'
  simp only [Prod.mk.injEq] at hkτ'
  obtain ⟨rfl, rfl, ⟨rfl, -⟩, -⟩ := hkτ'
  beta_reduce at hlitP hlitQ
  have hspk : Record.specNode r k = false := by
    rw [hkτ] at hsp; simpa using hsp
  have hlit : Record.privTm Cat Ev K starts r k (r.exprs.getD k (.cup 0)) =
      Record.pubTm Cat K r k (r.exprs.getD k (.cup 0)) :=
    privTm_eq_pubTm Cat Ev K starts r hst k _ (by rw [Record.specNode] at hspk; exact hspk)
  have htok : x.2.2.1 = y.2.2.1 := by
    have h3 : (Record.evalWith Cat Ev K starts r).2.tokens[p]? = (Record.plusD Cat K r).tokens[p']? := by
      rw [hlitP, hlitQ, hlit]
    rw [hp1, hq1] at h3
    exact Option.some.inj h3
  have hxw : (x.1, x.2.1, x.2.2.1) ∈ wordToksFrom (Record.evalWith Cat Ev K starts r).2.tokens 0 0 := by
    rw [← map_wordTagsFrom _ (Record.privTags Cat Ev K starts r) 0 0 (by rw [hokP.1])]
    exact List.mem_map_of_mem hxm
  have hyw : (y.1, y.2.1, y.2.2.1) ∈ wordToksFrom (Record.plusD Cat K r).tokens 0 0 := by
    rw [← map_wordTagsFrom _ (Record.pubTags Cat K r) 0 0 (by rw [hokQ.1])]
    exact List.mem_map_of_mem hym
  obtain ⟨e₀, he₀, he₀1, he₀2⟩ := wordNode_of_wordToks _ hxw
  obtain ⟨e₁, he₁, he₁1, he₁2⟩ := wordNode_of_wordToks _ hyw
  have hee : e₀ = e := eq_of_offset_wordNodes _ he₀ he (by rw [he₀1, hxo])
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom _ he₁
  have he' : e' = e₁ := by
    have h4 : (wordNodesFrom (Record.plusD Cat K r) 0 0)[y.1]? = some e₁ := by
      rw [← he₁1, List.getElem?_eq_getElem hl, hg]
    rw [h4] at h2
    exact (Option.some.inj h2).symm
  subst he' hee
  refine ⟨he₁, eq_of_nodeTok (isWord_of_mem_wordNodes _ 0 0 _ he₁) (isWord_of_mem_wordNodes _ 0 0 _ he₀) ?_⟩
  rw [he₁2, he₀2, htok]

/-- **The site map sends every ordinary word node of the evaluation expression somewhere**, when both expressions
are assembled at the content of the plane, at the starts of the runs. -/
theorem privSiteMap_ordinary (r : Record) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e : ℕ × ℕ × CExpr P.R.signature} (hord : Record.PrivOrdinary Cat Ev K starts r e) :
    ∃ e', Record.privSiteMap Cat Ev K starts r e = some e' := by
  obtain ⟨hokP, hisP⟩ := privTags_tagOK Cat Ev K starts r hsP
  obtain ⟨hokQ, hisQ⟩ := pubTags_tagOK Cat K r hsQ
  obtain ⟨τ, hτ, hsp⟩ := hord
  unfold Record.privTagOf at hτ
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hτ
  have hxm : x ∈ wordTagsFrom ((Record.evalWith Cat Ev K starts r).2.tokens.zip (Record.privTags Cat Ev K starts r))
      0 0 := List.mem_of_find?_eq_some hx
  obtain ⟨p, hp1, hp2⟩ := mem_wordTagsFrom _ _ 0 0 x hxm
  obtain ⟨k, s, j, hkτ, hlitP⟩ := hokP.2 p _ hp2
  beta_reduce at hlitP
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp hisP
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp hisQ
  have hoff := offTags_plusFromT (Record.specNode r) (Record.privTm Cat Ev K starts r) (Record.pubTm Cat K r) 0 [] []
    r.exprs (fun k' hk' => by
      have hget : r.exprs.getD k' (.cup 0) = r.exprs[k'] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; rfl
      simp only [Nat.zero_add]
      cases hsk : Record.specNode r k'
      · left
        refine ⟨rfl, privTm_eq_pubTm Cat Ev K starts r hst k' _ ?_⟩
        rw [Record.specNode, hget] at hsk
        exact hsk
      · right
        refine ⟨rfl, ?_, ?_⟩
        all_goals
          unfold Record.specNode at hsk
          rw [hget] at hsk
          generalize r.exprs[k'] = e at hsk
          cases e <;> simp at hsk <;> simp [evalTemplate, PlusCatalogue.nodeTemplate, segRefs_map_lit])
    (by simp) rfl r.rootNode A B hA hB
  have hAP : Record.privTags Cat Ev K starts r = A := by unfold Record.privTags; rw [hA]; rfl
  have hBQ : Record.pubTags Cat K r = B := by unfold Record.pubTags; rw [hB]; rfl
  have hmemA : x.2.2.2 ∈ offTags (Record.specNode r) A := by
    rw [offTags, List.mem_filter]
    refine ⟨?_, by simp [hsp]⟩
    rw [← hAP]
    exact List.mem_of_getElem? hp2
  rw [hoff] at hmemA
  obtain ⟨hmemB, -⟩ := List.mem_filter.mp hmemA
  rw [← hBQ] at hmemB
  obtain ⟨p', hp'⟩ := List.getElem?_of_mem hmemB
  obtain ⟨k', s', j', hkτ', hlitQ⟩ := hokQ.2 p' _ hp'
  beta_reduce at hlitQ
  rw [hkτ] at hkτ'
  simp only [Prod.mk.injEq] at hkτ'
  obtain ⟨rfl, rfl, ⟨rfl, -⟩, -⟩ := hkτ'
  have hspk : Record.specNode r k = false := by rw [hkτ] at hsp; simpa using hsp
  have hlit : Record.privTm Cat Ev K starts r k (r.exprs.getD k (.cup 0)) =
      Record.pubTm Cat K r k (r.exprs.getD k (.cup 0)) :=
    privTm_eq_pubTm Cat Ev K starts r hst k _ (by rw [Record.specNode] at hspk; exact hspk)
  have hq1 : (Record.plusD Cat K r).tokens[p']? = some x.2.2.1 := by
    rw [hlitQ, ← hlit, ← hlitP, hp1]
  have hword : isWordTok x.2.2.1 = true := by
    have hxw : (x.1, x.2.1, x.2.2.1) ∈ wordToksFrom (Record.evalWith Cat Ev K starts r).2.tokens 0 0 := by
      rw [← map_wordTagsFrom _ (Record.privTags Cat Ev K starts r) 0 0 (by rw [hokP.1])]
      exact List.mem_map_of_mem hxm
    obtain ⟨e₀, he₀, -, he₀2⟩ := wordNode_of_wordToks _ hxw
    have he₀3 : x.2.2.1 = nodeTok e₀.2.2 := he₀2.symm
    rw [he₀3]
    rcases isWord_of_mem_wordNodes _ 0 0 _ he₀ with ⟨l, s, t, h⟩ | ⟨q, h⟩ | ⟨q, h⟩ | ⟨q, h⟩ <;>
      rw [h] <;> simp [nodeTok, CExpr.tokens, isWordTok]
  obtain ⟨y, hym, -, hyt⟩ := exists_wordTagsFrom _ _ 0 0 p' _ _ hq1 hword hp'
  unfold Record.privSiteMap Record.privTagOf
  rw [hx]
  simp only [Option.map_some, Option.bind_some, hsp, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨y', hy'⟩ : ∃ y', (Record.pubWordTags Cat K r).find? (fun y => y.2.2.2 == x.2.2.2) = some y' := by
    apply Option.isSome_iff_exists.mp
    rw [List.find?_isSome]
    exact ⟨y, hym, by simp [hyt]⟩
  rw [hy']
  simp only [Option.bind_some]
  have hy'm : y' ∈ wordTagsFrom ((Record.plusD Cat K r).tokens.zip (Record.pubTags Cat K r)) 0 0 :=
    List.mem_of_find?_eq_some hy'
  have hyw : (y'.1, y'.2.1, y'.2.2.1) ∈ wordToksFrom (Record.plusD Cat K r).tokens 0 0 := by
    rw [← map_wordTagsFrom _ (Record.pubTags Cat K r) 0 0 (by rw [hokQ.1])]
    exact List.mem_map_of_mem hy'm
  obtain ⟨e₁, he₁, he₁1, -⟩ := wordNode_of_wordToks _ hyw
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom _ he₁
  rw [← he₁1, List.getElem?_eq_getElem hl]
  exact ⟨_, rfl⟩

/-- **Every ordinary transport table of the evaluation expression is sent to a word node of `D⁺` with the same
label, source and target**, when both expressions are assembled at the content of the plane, at the starts of the
runs. -/
theorem privSiteMap_transport (r : Record) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    {l : ℕ} {s t : ℕ × Bool} (hJ : e.2.2 = .table l s t) (hord : Record.PrivOrdinary Cat Ev K starts r e) :
    ∃ e', Record.privSiteMap Cat Ev K starts r e = some e' ∧ e' ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 ∧
      e'.2.2 = .table l s t := by
  obtain ⟨e', he'⟩ := privSiteMap_ordinary Cat Ev K starts r hst hsP hsQ hord
  obtain ⟨h1, h2⟩ := privSiteMap_spec Cat Ev K starts r hst hsP hsQ he he'
  exact ⟨e', he', h1, h2.trans hJ⟩

end Record

end SymPlGH.Paper.Section14Record
