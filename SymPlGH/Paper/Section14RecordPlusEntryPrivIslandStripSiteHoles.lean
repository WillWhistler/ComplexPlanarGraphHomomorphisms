module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSiteBlock
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagKeptRoot
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagKeptCtx

/-!
# The sites of the strips at the holes of `D⁺` and the evaluation expression (Section 14.10, Lemma 14.47;
Lemma 14.37)

`D⁺` and the evaluation expression are the two fillings of a context whose every hole is a special node `i` of the
record: its expansion and its evaluation, at their first word nodes and leaves, with the tags of the node `i` exactly
on these two blocks (`Record.StripSiteCtx`, `exists_stripSiteCtx`). The tags of the node `i` lie only on its block,
the tags of each expression being distinct (`tags_block_iff`). So at every hole of the context the site of the strip `n`
of the evaluation of the node in `D⁺` is the cup `2n + 1` of its expansion (`privStripSite_ctxHole`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## The tags of a node lie on its block -/

section Block

variable {n : ℕ} {S : CouponSignature n}

theorem isWordTok_of_mem_wordTagsFrom : ∀ (Z : List (CToken × CToken)) (off o : ℕ) (x : ℕ × ℕ × CToken × CToken),
    x ∈ wordTagsFrom Z off o → isWordTok x.2.2.1 = true
  | [], _, _, _, hx => by simp [wordTagsFrom] at hx
  | (t, a) :: Z, off, o, x, hx => by
      simp only [wordTagsFrom, List.mem_append] at hx
      rcases hx with hx | hx
      · split_ifs at hx with ht
        · simp only [List.mem_singleton] at hx; subst hx; exact ht
        · simp at hx
      · exact isWordTok_of_mem_wordTagsFrom Z _ _ x hx

/-- **The tags of a node with a one-segment template lie exactly on its block**: when the tags of an expression name
its literal tokens, are distinct, and the tags of the word nodes of the expression contain, from the place `l.length`
on, those of the word nodes of `e` tagged `(i, 0, j)`, the template of `i` being the tokens of `e`, a word node carries
a tag of `i` exactly when it lies in that block. -/
theorem tags_block_iff (c : CExpr S) (G : List CToken) (lit : ℕ → Option (List Seg)) (hok : TagOK lit c.tokens G)
    (hnd : G.Nodup) (i : ℕ) (e : CExpr S) (hlit : lit i = some [.inl e.tokens]) (l r : List CToken)
    (hw : wtags c G = l ++ wtags e (e.tokens.mapIdx fun j _ => tagTok i 0 j) ++ r) :
    ∀ y ∈ wordTagsFrom (c.tokens.zip G) 0 0, y.2.2.2.1 = i ↔ (l.length ≤ y.1 ∧ y.1 < l.length + nWord e) := by
  set B := e.tokens.mapIdx fun j _ => tagTok i 0 j with hB
  set E := wtags e B with hE
  have hBl : B.length = e.tokens.length := by simp [hB]
  have hEl : E.length = nWord e := length_wtags e B hBl
  have hEi : ∀ τ ∈ E, τ.1 = i := by
    intro τ hτ
    have hτB := (wtags_sublist e B hBl).subset hτ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτB
    simp [hB]
  have hlen : c.tokens.length ≤ G.length := by rw [hok.1]
  have hfst : (wordTagsFrom (c.tokens.zip G) 0 0).map Prod.fst = List.range (nWord c) := by
    have h1 := congrArg (List.map Prod.fst) (map_wordTags c G hlen)
    simp only [List.map_map] at h1
    have h2 : (Prod.fst ∘ fun x : ℕ × ℕ × CToken × CToken => (x.1, x.2.1, x.2.2.1)) = Prod.fst := rfl
    have h3 : (Prod.fst ∘ fun e : ℕ × ℕ × CExpr S => (e.1, e.2.1, nodeTok e.2.2)) = Prod.fst := rfl
    rw [h2, h3, offsets_wordNodesFrom] at h1
    rw [h1, List.range_eq_range']
  have htag : (wordTagsFrom (c.tokens.zip G) 0 0).map (fun x => x.2.2.2) = wtags c G :=
    tag_wordTagsFrom (c.tokens.zip G) 0 0
  have hWl : (wordTagsFrom (c.tokens.zip G) 0 0).length = nWord c := by
    simpa using congrArg List.length hfst
  have hGl : G.length = c.tokens.length := hok.1.symm
  have hwl : (wtags c G).length = nWord c := length_wtags c G hGl
  -- the tag of a word node is the tag at its offset
  have hat : ∀ y ∈ wordTagsFrom (c.tokens.zip G) 0 0, (wtags c G)[y.1]? = some y.2.2.2 := by
    intro y hy
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hy
    have h1 : ((wordTagsFrom (c.tokens.zip G) 0 0)[m]).1 = m := by
      have := congrArg (fun L => L[m]?) hfst
      simp only [List.getElem?_map, List.getElem?_eq_getElem hm, Option.map_some] at this
      rw [List.getElem?_range (by omega)] at this
      simpa using this
    rw [h1, ← htag, List.getElem?_map, List.getElem?_eq_getElem hm]
    rfl
  intro y hy
  have hy1 := hat y hy
  constructor
  · intro hyi
    -- the tag names a literal token of the template of `i`
    obtain ⟨p, hp1, hp2⟩ := mem_wordTagsFrom c.tokens G 0 0 y hy
    obtain ⟨k, s, j, hτ, hlitp⟩ := hok.2 p _ hp2
    have hk : k = i := by rw [← hyi, hτ]
    subst hk
    rw [hlit] at hlitp
    simp only [litAt, Option.bind_some] at hlitp
    cases s with
    | succ s => simp at hlitp; simp [List.getElem?_eq_none hlitp] at hp1
    | zero =>
        simp only [List.getElem?_cons_zero] at hlitp
        rw [hlitp] at hp1
        have hjw : isWordTok y.2.2.1 = true := isWordTok_of_mem_wordTagsFrom _ 0 0 y hy
        have hjl : j < e.tokens.length := (List.getElem?_eq_some_iff.mp hp1).1
        have hmemE : y.2.2.2 ∈ E := by
          rw [hE, wtags, hτ]
          refine List.mem_map.mpr ⟨(e.tokens[j], B[j]'(by omega)), List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · exact List.mem_iff_getElem.mpr ⟨j, by simp only [List.length_zip]; omega, by simp⟩
          · have := (List.getElem?_eq_some_iff.mp hp1).2
            simp only at this ⊢
            rw [this]; exact hjw
          · simp [hB]
        obtain ⟨m, hm, hmE⟩ := List.mem_iff_getElem.mp hmemE
        have h2 : (wtags c G)[l.length + m]? = some y.2.2.2 := by
          rw [hw, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
            List.getElem?_append_left hm, List.getElem?_eq_getElem hm, hmE]
        have hndw : (wtags c G).Nodup := (wtags_sublist c G hGl).nodup hnd
        have hlt : y.1 < (wtags c G).length := (List.getElem?_eq_some_iff.mp hy1).1
        have := (hndw.getElem?_inj hlt).mp (hy1.trans h2.symm)
        omega
  · rintro ⟨h1, h2⟩
    have h3 : (wtags c G)[y.1]? = E[y.1 - l.length]? := by
      rw [hw, List.append_assoc, List.getElem?_append_right h1, List.getElem?_append_left (by omega)]
    rw [hy1] at h3
    exact hEi _ (List.mem_of_getElem? h3.symm)

end Block

/-! ## The holes of `D⁺` and the evaluation expression -/

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (slL : ℕ → Bool)

theorem SiteCtx.HolesOK.mono {n : ℕ} {S : CouponSignature n} {Site Site₂ : CExpr S → CExpr S → Prop}
    (hS : ∀ d d', Site d d' → Site₂ d d') : ∀ {C : SiteCtx S}, C.HolesOK Site → C.HolesOK Site₂
  | .leaf _, _ => trivial
  | .hole _ _, h => hS _ _ h
  | .comp _ _, h => ⟨SiteCtx.HolesOK.mono hS h.1, SiteCtx.HolesOK.mono hS h.2⟩
  | .tensor _ _, h => ⟨SiteCtx.HolesOK.mono hS h.1, SiteCtx.HolesOK.mono hS h.2⟩

/-- **The holes of a context of `D⁺` and the evaluation expression are the blocks of special nodes**: every hole with
its first leaves and word nodes is the expansion and the evaluation of a special node `i`, whose word nodes sit at
those leaves and word nodes in `D⁺` and in the evaluation expression, with the tags of the node `i` exactly there. -/
def Record.StripSiteCtx (r : Record) (C : SiteCtx P.R.signature) : Prop :=
  ∀ {e e' : CExpr P.R.signature} {oE oE' wE wE' : ℕ}, CtxHoleW C 0 0 0 0 e e' oE oE' wE wE' →
    ∃ i, Record.specNode r i = true ∧
      Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) (fun _ => none) i
        (r.exprs.getD i (.cup 0)) = some e ∧
      evalNode Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) (fun _ => none) i
        (r.exprs.getD i (.cup 0)) = some e' ∧
      (∀ k oo N, (k, oo, N) ∈ wordNodesFrom e' 0 0 →
        (wE' + k, oE' + oo, N) ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0) ∧
      (∀ k oo N, (k, oo, N) ∈ wordNodesFrom e 0 0 → (wE + k, oE + oo, N) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) ∧
      (∀ y ∈ Record.privWordTags Cat Ev K starts r, y.2.2.2.1 = i ↔ (wE' ≤ y.1 ∧ y.1 < wE' + nWord e')) ∧
      (∀ y ∈ Record.pubWordTags Cat K r, y.2.2.2.1 = i ↔ (wE ≤ y.1 ∧ y.1 < wE + nWord e))

theorem privTm_spec (r : Record) {i : ℕ} (hs : Record.specNode r i = true) :
    Record.privTm Cat Ev K starts r i (r.exprs.getD i (.cup 0)) =
      (evalNode Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) (fun _ => none) i
        (r.exprs.getD i (.cup 0))).map fun x => [.inl x.tokens] := by
  unfold Record.specNode at hs
  unfold Record.privTm
  generalize r.exprs.getD i (.cup 0) = E at hs ⊢
  cases E <;> simp at hs <;> rfl

theorem pubTm_spec (r : Record) {i : ℕ} (hs : Record.specNode r i = true) :
    Record.pubTm Cat K r i (r.exprs.getD i (.cup 0)) =
      (Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
        (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0))).map fun x => [.inl x.tokens] := by
  unfold Record.specNode at hs
  unfold Record.pubTm
  generalize r.exprs.getD i (.cup 0) = E at hs ⊢
  cases E <;> simp at hs <;> rfl

/-- **A context of `D⁺` and the evaluation expression with the tags of the sites has the blocks of special nodes as
holes** (`Record.StripSiteCtx`), the tags of each expression being distinct and naming its literal tokens. -/
theorem stripSiteCtx_of_ctxTags (r : Record) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup) {C : SiteCtx P.R.signature}
    (h1 : C.fillL = Record.plusD Cat K r) (h2 : C.fillR = (Record.evalWith Cat Ev K starts r).2)
    (h3 : CtxTags (Record.specNode r) (Record.SpecSiteK Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r)
      C (Record.pubTags Cat K r) (Record.privTags Cat Ev K starts r)) :
    Record.StripSiteCtx Cat Ev K starts r C := by
  intro e e' oE oE' wE wE' hH
  obtain ⟨B, B', hs, -, -, ⟨l, rr, hw, hl⟩, ⟨l', rr', hw', hl'⟩, hm, hm'⟩ := CtxTags.hole_tags hH h3
  obtain ⟨i, hsi, hp, hq, rfl, rfl⟩ := hs
  rw [h1] at hw hm
  rw [h2] at hw' hm'
  simp only [Nat.zero_add] at hl hl'
  subst hl hl'
  have hokP := (privTags_tagOK Cat Ev K starts r hsP).1
  have hokQ := (pubTags_tagOK Cat K r hsQ).1
  refine ⟨i, hsi, hp, hq, fun k oo N hk => hm' k oo N hk, fun k oo N hk => hm k oo N hk, ?_, ?_⟩
  · refine tags_block_iff _ _ _ hokP (nodup_privTags Cat Ev K starts r hbelow) i e' ?_ l' rr' hw'
    rw [privTm_spec Cat Ev K starts r hsi, hq]; rfl
  · refine tags_block_iff _ _ _ hokQ (nodup_pubTags Cat K r hbelow) i e ?_ l rr hw
    subst hst
    rw [pubTm_spec Cat K r hsi, hp]; rfl

/-- **`D⁺` and the evaluation expression are the fillings of a context whose holes are the blocks of special
nodes** (`Record.StripSiteCtx`), the holes carrying the sites of the record, under the hypotheses of `tsited_root`, at
a record whose nodes below the root are listed without repetition. -/
theorem exists_stripSiteCtx (r : Record) (hst : starts = Record.runStarts Cat K r)
    (hsome : ∀ i, Record.specNode r i = true →
      ((Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) (fun _ => none)
          i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome))
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup) :
    ∃ C : SiteCtx P.R.signature, C.fillL = Record.plusD Cat K r ∧ C.fillR = (Record.evalWith Cat Ev K starts r).2 ∧
      C.HolesOK (Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r) ∧
      Record.StripSiteCtx Cat Ev K starts r C := by
  have h₀ := tsitedK_root Cat Ev K starts r hst hsome hsP hsQ
  obtain ⟨C, h1, h2, h3⟩ := exists_ctxTags h₀
  exact ⟨C, h1, h2, SiteCtx.HolesOK.mono (fun d d' ⟨B, B', h⟩ => h.specSite) h3.holesOK,
    stripSiteCtx_of_ctxTags Cat Ev K starts r hst hsP hsQ hbelow h1 h2 h3⟩

/-- **The site of a strip at a hole of `D⁺` and the evaluation expression** (Lemma 14.47): at a hole `(e, e')`
of a context of `D⁺` and the evaluation expression whose holes are the blocks of special nodes, read along the public
flow from the first leaves `oE` and `oE'`, the hole is the expansion and the evaluation of a special node `i`, and the
strip `n` of `e'` (its word node `k`, at the leaf `os` of `e'`) is a word node of the evaluation expression at the leaf
`oE' + os` whose site in `D⁺` is the cup `2n + 1` of `e`: the cup word node of `D⁺` at the leaf `oE + oc`, `oc` the
leaf of that cup in `e`. -/
theorem privStripSite_ctxHole (r : Record)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {C : SiteCtx P.R.signature} (hC : Record.StripSiteCtx Cat Ev K starts r C)
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {X : CompressedExpansion P.R.signature} {ws : WordProgram} {ρ : H} {e e' : CExpr P.R.signature} {vbE vbE' : ℕ}
    {ρE : H} {oE oE' : ℕ} (hH : CtxHole T X ws C 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE') :
    ∃ i, Record.specNode r i = true ∧
      Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) (fun _ => none) i
        (r.exprs.getD i (.cup 0)) = some e ∧
      evalNode Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) (fun _ => none) i
        (r.exprs.getD i (.cup 0)) = some e' ∧
      ∀ {k os l : ℕ} {s t : ℕ × Bool}, (k, os, CExpr.table l s t) ∈ wordNodesFrom e' 0 0 →
        (l != Cat.transLabel && slL l) = true → ∀ {n : ℕ},
        (stripOffs (fun l => l != Cat.transLabel && slL l) e' 0)[n]? = some os → ∀ {oc : ℕ},
        (cupOffs e 0)[2 * n + 1]? = some oc →
        ∃ (off hh : ℕ) (q : ℕ × Bool),
          (off, oE' + os, CExpr.table l s t) ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 ∧
          Record.privStripSite Cat Ev K starts slL r off = some (hh, oE + oc, .cup q) ∧
          (hh, oE + oc, .cup q) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 ∧ (oc, .cup q) ∈ leavesFrom e 0 := by
  obtain ⟨wE, wE', hW⟩ := ctxHoleW_of_ctxHole hH 0 0
  obtain ⟨i, hsi, hp, hq, hPb, hQb, hPi, hQi⟩ := hC hW
  have hP := le_of_eq (privTags_tagOK Cat Ev K starts r hsP).1.1
  have hQ := le_of_eq (pubTags_tagOK Cat K r hsQ).1.1
  refine ⟨i, hsi, hp, hq, ?_⟩
  intro k os l s t hk hl n hn oc hc
  obtain ⟨hh, q, h1, h2, h3⟩ := privStripSite_block Cat Ev K starts slL r i hP hQ hPb hQb hPi hQi hk hl hn hc
  exact ⟨wE' + k, hh, q, hPb _ _ _ hk, h1, h2, h3⟩

end Record

end SymPlGH.Paper.Section14Record
