module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoSiteMap

/-!
# The word nodes of `D⁺` under the site map are literal tokens of ordinary nodes (Section 14.10; Lemma 14.37)

A word node of `D⁺` that is the image of a word node of the evaluation expression under the site map carries the tag
of an ordinary node (neither a detached tree nor a fixed tensor), so its token is a literal token of the template of
that node (`privSiteMap_lit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)

/-- **The token of the image of a word node under the site map is a literal token of an ordinary node of `D⁺`.** -/
theorem privSiteMap_lit (r : Record)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e e' : ℕ × ℕ × CExpr P.R.signature} (h : Record.privSiteMap Cat Ev K starts r e = some e') :
    ∃ k s j, Record.specNode r k = false ∧
      litAt (Record.pubTm Cat K r k (r.exprs.getD k (.cup 0))) s j = some (nodeTok e'.2.2) := by
  obtain ⟨hokQ, -⟩ := pubTags_tagOK Cat K r hsQ
  unfold Record.privSiteMap at h
  obtain ⟨τ, -, h1⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h1 with hsp
  obtain ⟨y, hy, h2⟩ := Option.bind_eq_some_iff.mp h1
  have hym : y ∈ wordTagsFrom ((Record.plusD Cat K r).tokens.zip (Record.pubTags Cat K r)) 0 0 :=
    List.mem_of_find?_eq_some hy
  have hyt : y.2.2.2 = τ := by simpa using List.find?_some hy
  obtain ⟨p', hq1, hq2⟩ := mem_wordTagsFrom _ _ 0 0 y hym
  rw [hyt] at hq2
  obtain ⟨k, s, j, hkτ, hlitQ⟩ := hokQ.2 p' _ hq2
  beta_reduce at hlitQ
  have hspk : Record.specNode r k = false := by
    rw [hkτ] at hsp; simpa using hsp
  have hyw : (y.1, y.2.1, y.2.2.1) ∈ wordToksFrom (Record.plusD Cat K r).tokens 0 0 := by
    rw [← map_wordTagsFrom _ (Record.pubTags Cat K r) 0 0 (by rw [hokQ.1])]
    exact List.mem_map_of_mem hym
  obtain ⟨e₁, he₁, he₁1, he₁2⟩ := wordNode_of_wordToks _ hyw
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom _ he₁
  have he' : e' = e₁ := by
    have h4 : (wordNodesFrom (Record.plusD Cat K r) 0 0)[y.1]? = some e₁ := by
      rw [← he₁1, List.getElem?_eq_getElem hl, hg]
    rw [h4] at h2
    exact (Option.some.inj h2).symm
  subst he'
  refine ⟨k, s, j, hspk, ?_⟩
  rw [← hlitQ, hq1, he₁2]

/-- **The token of a word node of `D⁺` with the tag of an ordinary node is a literal token of that node.** -/
theorem pubWordTag_lit (r : Record)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {y : ℕ × ℕ × CToken × CToken} (hym : y ∈ Record.pubWordTags Cat K r) (hsp : Record.specNode r y.2.2.2.1 = false)
    {e : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) (hey : e.1 = y.1) :
    ∃ k s j, Record.specNode r k = false ∧
      litAt (Record.pubTm Cat K r k (r.exprs.getD k (.cup 0))) s j = some (nodeTok e.2.2) := by
  obtain ⟨hokQ, -⟩ := pubTags_tagOK Cat K r hsQ
  obtain ⟨p', hq1, hq2⟩ := mem_wordTagsFrom _ _ 0 0 y hym
  obtain ⟨k, s, j, hkτ, hlitQ⟩ := hokQ.2 p' _ hq2
  beta_reduce at hlitQ
  have hspk : Record.specNode r k = false := by rw [hkτ] at hsp; simpa using hsp
  have hyw : (y.1, y.2.1, y.2.2.1) ∈ wordToksFrom (Record.plusD Cat K r).tokens 0 0 := by
    rw [← map_wordTagsFrom _ (Record.pubTags Cat K r) 0 0 (by rw [hokQ.1])]
    exact List.mem_map_of_mem hym
  obtain ⟨e₁, he₁, he₁1, he₁2⟩ := wordNode_of_wordToks _ hyw
  have hee : e₁ = e := eq_of_offset_wordNodes _ he₁ he (by rw [he₁1, hey])
  subst hee
  refine ⟨k, s, j, hspk, ?_⟩
  rw [← hlitQ, hq1, he₁2]

end SymPlGH.Paper.Section14Record
