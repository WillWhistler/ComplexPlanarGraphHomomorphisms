module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagKeptNodes

/-!
# `D⁺` and the evaluation expression related keeping the tags of their sites (Section 14.10; proof of Lemma 14.23)

A site of a record with its tags (`Record.SpecSiteK`) is the expansion of a special node `i` and its evaluation, each
with the tags `(i, 0, j)` of its tokens, the tags of the one literal segment of the template of the node. The
expansions of the nodes and their evaluations with the tags of their tokens are related keeping the tags of their sites
node by node (`optTSitedK_plusFrom_evalFrom`), and so are `D⁺` and the evaluation expression with their tags
(`tsitedK_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **A site of a record with its tags**: the expansion of a detached tree or a fixed tensor `i` of the record and its
evaluation, each with the tags `(i, 0, j)` of its tokens. -/
def Record.SpecSiteK (r : Record) (d : CExpr P.R.signature) (A : List CToken) (d' : CExpr P.R.signature)
    (A' : List CToken) : Prop :=
  ∃ i, Record.specNode r i = true ∧
    Cat.nodePlus r.program leg K (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0)) = some d ∧
    evalNode Cat Ev K leg r (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0)) = some d' ∧
    A = d.tokens.mapIdx (fun j _ => tagTok i 0 j) ∧ A' = d'.tokens.mapIdx (fun j _ => tagTok i 0 j)

theorem Record.SpecSiteK.specSite {r : Record} {d d' : CExpr P.R.signature} {A A' : List CToken}
    (h : Record.SpecSiteK Cat Ev K leg r d A d' A') : Record.SpecSite Cat leg K Ev r d d' := by
  obtain ⟨i, h1, h2, h3, -, -⟩ := h
  exact ⟨i, h1, h2, h3⟩

theorem optTSitedK_getD {spec : ℕ → Bool} {Site : CExpr P.R.signature → List CToken → CExpr P.R.signature → List CToken → Prop}
    {acc acc' : List (Option (CExpr P.R.signature))} {accT accT' : List (Option (List CToken))}
    (h : ∀ j, OptTSitedK spec Site (acc.getD j none) (accT.getD j none) (acc'.getD j none) (accT'.getD j none))
    (x : Option (CExpr P.R.signature)) (X : Option (List CToken)) (x' : Option (CExpr P.R.signature))
    (X' : Option (List CToken)) (hx : OptTSitedK spec Site x X x' X') (hl : acc.length = accT.length)
    (hl' : acc'.length = accT'.length) (hl₀ : acc.length = acc'.length) :
    ∀ j, OptTSitedK spec Site ((acc ++ [x]).getD j none) ((accT ++ [X]).getD j none) ((acc' ++ [x']).getD j none)
      ((accT' ++ [X']).getD j none) := by
  intro j
  by_cases hj : j < acc.length
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hj, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega)]
    have := h j
    simpa only [List.getD_eq_getElem?_getD] using this
  · by_cases he : j = acc.length
    · subst he
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (le_refl _), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      simpa [← hl, ← hl', ← hl₀] using hx
    · left
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      exact ⟨rfl, rfl⟩

/-- **The expansions and the evaluations of the nodes are related with their tags**, node by node, when every special
node with an expansion has an evaluation and conversely, at the starts of the runs. -/
theorem optTSitedK_plusFrom_evalFrom (r : Record)
    (hsome : ∀ i, Record.specNode r i = true →
      ((Cat.nodePlus r.program leg K (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode Cat Ev K leg r (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome)) :
    ∀ (i : ℕ) (acc acc' : List (Option (CExpr P.R.signature))) (accT accT' : List (Option (List CToken)))
      (es : List ENode),
      (∀ k (hk : k < es.length), r.exprs.getD (i + k) (.cup 0) = es[k]) →
      acc.length = accT.length → acc'.length = accT'.length → acc.length = acc'.length →
      (∀ j, OptTSitedK (Record.specNode r) (Record.SpecSiteK Cat Ev K leg r) (acc.getD j none) (accT.getD j none)
        (acc'.getD j none) (accT'.getD j none)) →
      ∀ j, OptTSitedK (Record.specNode r) (Record.SpecSiteK Cat Ev K leg r)
        ((Cat.plusFrom r.program leg K (r.exprLegs K) i acc es).getD j none)
        ((plusFromT (fun k e => tagTm k (Cat.nodeTemplate r.program leg K (r.exprLegs K) k e)) i accT es).getD j none)
        ((evalFrom Cat Ev K leg r (r.exprLegs K) i acc' es).getD j none)
        ((plusFromT (fun k e => tagTm k (evalTemplate Cat Ev K leg r (r.exprLegs K) k e)) i accT' es).getD j none)
  | _, acc, acc', accT, accT', [], _, _, _, _, h => h
  | i, acc, acc', accT, accT', e :: rest, hes, hl, hl', hl₀, h => by
      simp only [PlusCatalogue.plusFrom, evalFrom, plusFromT]
      have he : r.exprs.getD i (.cup 0) = e := by
        have := hes 0 (by simp)
        simpa using this
      refine optTSitedK_plusFrom_evalFrom r hsome (i + 1) _ _ _ _ rest
        (fun k hk => by
          have := hes (k + 1) (by simp; omega)
          rw [show i + (k + 1) = i + 1 + k by omega] at this
          simpa using this) (by simp [hl]) (by simp [hl']) (by simp [hl₀]) ?_
      refine optTSitedK_getD h _ _ _ _ ?_ hl hl' hl₀
      by_cases hs : Record.specNode r i = true
      · have hsp : (∃ t w, e = .detached t w) ∨ (∃ t s g, e = .fixed t s g) ∨ (∃ t s g, e = .fixedMap t s g) := by
          unfold Record.specNode at hs
          rw [he] at hs
          cases e <;> simp at hs <;> simp
        rw [nodePlus_spec_env Cat leg K r _ _ (fun _ => none) i e hsp,
          evalNode_spec_env Cat leg K Ev r _ _ (fun _ => none) i e hsp]
        have hiff := hsome i hs
        rw [he] at hiff
        have hT : Cat.nodeTemplate r.program leg K (r.exprLegs K) i e =
            (Cat.nodePlus r.program leg K (r.exprLegs K) (fun _ => none) i e).map fun x => [.inl x.tokens] := by
          rcases hsp with ⟨t, w, rfl⟩ | ⟨t, s, g, rfl⟩ | ⟨t, s, g, rfl⟩ <;> rfl
        have hT' : evalTemplate Cat Ev K leg r (r.exprLegs K) i e =
            (evalNode Cat Ev K leg r (r.exprLegs K) (fun _ => none) i e).map fun x => [.inl x.tokens] := by
          rcases hsp with ⟨t, w, rfl⟩ | ⟨t, s, g, rfl⟩ | ⟨t, s, g, rfl⟩ <;> rfl
        rw [hT, hT']
        cases hp : Cat.nodePlus r.program leg K (r.exprLegs K) (fun _ => none) i e with
        | none =>
            cases hq : evalNode Cat Ev K leg r (r.exprLegs K) (fun _ => none) i e with
            | none => exact Or.inl ⟨rfl, rfl⟩
            | some d' => rw [hp, hq] at hiff; simp at hiff
        | some d =>
            cases hq : evalNode Cat Ev K leg r (r.exprLegs K) (fun _ => none) i e with
            | none => rw [hp, hq] at hiff; simp at hiff
            | some d' =>
                refine Or.inr ⟨d, d.tokens.mapIdx (fun j _ => tagTok i 0 j), d', d'.tokens.mapIdx
                  (fun j _ => tagTok i 0 j), rfl, by simp [tagTm, tagSegsFrom, assemble], rfl,
                  by simp [tagTm, tagSegsFrom, assemble], .site ⟨i, hs, by rw [he]; exact hp, by rw [he]; exact hq, rfl, rfl⟩
                    (by simp) (by simp)⟩
      · have hs' : Record.specNode r i = false := by simpa using hs
        have hd : ∀ t w, e ≠ .detached t w := by
          intro t w h; apply hs; unfold Record.specNode; rw [he, h]
        have hf : ∀ t s g, e ≠ .fixed t s g := by
          intro t s g h; apply hs; unfold Record.specNode; rw [he, h]
        have hm : ∀ t s g, e ≠ .fixedMap t s g := by
          intro t s g h; apply hs; unfold Record.specNode; rw [he, h]
        have hev : evalNode Cat Ev K leg r (r.exprLegs K) (fun j => acc'.getD j none) i e =
            Cat.nodePlus r.program leg K (r.exprLegs K) (fun j => acc'.getD j none) i e := by
          cases e <;> first | rfl | exact absurd rfl (hd _ _) | exact absurd rfl (hf _ _ _) |
            exact absurd rfl (hm _ _ _)
        have hT' : evalTemplate Cat Ev K leg r (r.exprLegs K) i e = Cat.nodeTemplate r.program leg K (r.exprLegs K) i e := by
          cases e <;> first | rfl | exact absurd rfl (hd _ _) | exact absurd rfl (hf _ _ _) |
            exact absurd rfl (hm _ _ _)
        rw [hev, hT']
        exact optTSitedK_nodePlus Cat r.program leg K (r.exprLegs K) hs' _ _ _ _ h e hd hf hm

/-- **`D⁺` and the evaluation expression are related with the tags of their tokens**, the special nodes marked, when
every special node with an expansion has an evaluation and conversely, the runs starting at `starts`, and both
expressions are assembled at the root. -/
theorem tsitedK_root (starts : ℕ → ℕ → ℕ → Bool) (r : Record) (hst : starts = Record.runStarts Cat K r)
    (hsome : ∀ i, Record.specNode r i = true →
      ((Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) (fun _ => none)
          i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome))
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome) :
    TSitedK (Record.specNode r) (Record.SpecSiteK Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r)
      (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
      (Record.privTags Cat Ev K starts r) := by
  subst hst
  have h := optTSitedK_plusFrom_evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r)
    (Record.runStarts Cat K r)) r hsome 0 [] [] [] [] r.exprs (fun k hk => by
      simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some])
    rfl rfl rfl (fun j => Or.inl ⟨by simp, by simp⟩) r.rootNode
  rcases h with ⟨h1, -⟩ | ⟨x, X, x', X', h1, h2, h3, h4, hx⟩
  · rw [h1] at hsQ; cases hsQ
  · have e1 : Record.plusD Cat K r = x := by
      show ((Cat.plusFrom r.program _ K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).getD _ = x
      rw [h1]; rfl
    have e2 : (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2 = x' := by
      show ((evalFrom Cat Ev K _ r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).getD _ = x'
      rw [h3]; rfl
    have e3 : Record.pubTags Cat K r = X := by
      unfold Record.pubTags Record.pubTm
      rw [h2]; rfl
    have e4 : Record.privTags Cat Ev K (Record.runStarts Cat K r) r = X' := by
      unfold Record.privTags Record.privTm
      rw [h4]; rfl
    rw [e1, e2, e3, e4]
    exact hx

end SymPlGH.Paper.Section14Record
