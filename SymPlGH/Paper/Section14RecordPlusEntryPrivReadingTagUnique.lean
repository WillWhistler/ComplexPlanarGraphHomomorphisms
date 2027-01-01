module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagRoot

/-!
# The tags of `D⁺` are distinct (Section 14.10; proof of Lemma 14.23)

A tagged template assembles to distinct tags when its literal tokens are tagged by the node and its place, and the
tags of the earlier nodes it reads are distinct and name pairwise different nodes, none of them the node itself
(`assemble_tag_nodup`). At a record whose nodes below the root are listed without repetition (`Record.below`), the
tags of every node below the root are distinct and name nodes below it (`plusFromT_tag_nodup`), so the tags of `D⁺`
are distinct (`nodup_pubTags`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **A tagged template assembles to distinct tags** over distinct tags of the earlier nodes naming pairwise different
nodes, none of them the node `k`. -/
theorem assemble_tag_nodup (k : ℕ) (S : ℕ → ℕ → Prop) (envT : ℕ → Option (List CToken)) :
    ∀ (s₀ : ℕ) (segs : List Seg) (A : List CToken),
      (segRefs (some segs)).Nodup →
      (∀ a ∈ segRefs (some segs), ∀ B, envT a = some B → B.Nodup ∧ ∀ τ ∈ B, S a τ.1) →
      (∀ a ∈ segRefs (some segs), ¬ S a k) →
      (∀ a ∈ segRefs (some segs), ∀ a' ∈ segRefs (some segs), a ≠ a' → ∀ m, S a m → ¬ S a' m) →
      ((tagSegsFrom k s₀ segs).mapM (fun g => match g with | Sum.inl t => some t | Sum.inr a => envT a)).map
        List.flatten = some A →
      A.Nodup ∧ ∀ τ ∈ A, (∃ s j, s₀ ≤ s ∧ τ = tagTok k s j) ∨ ∃ a ∈ segRefs (some segs), S a τ.1
  | s₀, [], A, _, _, _, _, h => by
      simp only [tagSegsFrom, List.mapM_nil, Option.pure_def, Option.map_some, List.flatten_nil,
        Option.some.injEq] at h
      subst h; simp
  | s₀, g :: gs, A, hnd, henv, hk, hdis, h => by
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨As, hAs, rfl⟩ := h
      obtain ⟨B, Bs, hB, hBs, rfl⟩ := (mapM_cons_eq_some _ _ _ _).mp hAs
      have hrs : segRefs (some gs) ⊆ segRefs (some (g :: gs)) := by
        intro a ha; cases g <;> simp [segRefs] at ha ⊢ <;> tauto
      have hnd' : (segRefs (some gs)).Nodup := by
        cases g with
        | inl L => simpa [segRefs] using hnd
        | inr a => simp only [segRefs, List.filterMap_cons] at hnd; exact (List.nodup_cons.mp hnd).2
      obtain ⟨ih1, ih2⟩ := assemble_tag_nodup k S envT (s₀ + 1) gs _ hnd'
        (fun a ha => henv a (hrs ha)) (fun a ha => hk a (hrs ha))
        (fun a ha a' ha' => hdis a (hrs ha) a' (hrs ha')) (by rw [hBs]; rfl)
      simp only [List.flatten_cons]
      cases g with
      | inl L =>
          simp only [Option.some.injEq] at hB
          subst hB
          refine ⟨List.nodup_append.mpr ⟨?_, ih1, ?_⟩, ?_⟩
          · rw [List.nodup_iff_injective_get]
            intro x y hxy
            simp only [List.get_eq_getElem, List.getElem_mapIdx, Prod.mk.injEq] at hxy
            exact Fin.ext (by simpa using hxy.2.2.1)
          · intro x hx y hy hxy
            subst hxy
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
            rw [List.getElem_mapIdx] at hy
            rcases ih2 _ hy with ⟨s, j', hs, he⟩ | ⟨a, ha, hS⟩
            · simp only [Prod.mk.injEq] at he; omega
            · exact hk a (hrs ha) hS
          · intro τ hτ
            rcases List.mem_append.mp hτ with hτ | hτ
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
              rw [List.getElem_mapIdx]
              exact Or.inl ⟨s₀, j, le_refl _, rfl⟩
            · rcases ih2 τ hτ with ⟨s, j, hs, he⟩ | ⟨a, ha, hS⟩
              · exact Or.inl ⟨s, j, by omega, he⟩
              · exact Or.inr ⟨a, hrs ha, hS⟩
      | inr a =>
          have ha : a ∈ segRefs (some (Sum.inr a :: gs)) := by simp [segRefs]
          have hna : a ∉ segRefs (some gs) := by
            simp only [segRefs, List.filterMap_cons] at hnd; exact (List.nodup_cons.mp hnd).1
          obtain ⟨hBn, hBS⟩ := henv a ha B hB
          refine ⟨List.nodup_append.mpr ⟨hBn, ih1, ?_⟩, ?_⟩
          · intro x hx y hy hxy
            subst hxy
            rcases ih2 _ hy with ⟨s, j', -, he⟩ | ⟨a', ha', hS⟩
            · have := hBS x hx
              rw [he] at this
              exact hk a ha this
            · exact hdis a ha a' (hrs ha') (fun h => hna (h ▸ ha')) _ (hBS x hx) hS
          · intro τ hτ
            rcases List.mem_append.mp hτ with hτ | hτ
            · exact Or.inr ⟨a, ha, hBS τ hτ⟩
            · rcases ih2 τ hτ with ⟨s, j, hs, he⟩ | ⟨a', ha', hS⟩
              · exact Or.inl ⟨s, j, by omega, he⟩
              · exact Or.inr ⟨a', hrs ha', hS⟩


section Record

/-- The invariant of the tags of the nodes below the root: distinct, naming nodes below the node. -/
def TagInv (r : Record) (acc : List (Option (List CToken))) : Prop :=
  ∀ (k : ℕ) (A : List CToken) (f : ℕ), acc.getD k none = some A → k + 2 ≤ f → (r.below f k).Nodup →
    A.Nodup ∧ ∀ τ ∈ A, τ.1 ∈ r.below f k

theorem pairwise_forall_ne {α : Type} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b
  | [], _, a, ha, _, _, _ => by simp at ha
  | x :: l, h, a, ha, b, hb, hne => by
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact h1 b hb'
      · exact hR _ _ (h1 a ha')
      · exact pairwise_forall_ne hR h2 a ha' b hb' hne

theorem mem_below_self (r : Record) {f a : ℕ} (hf : 1 ≤ f) : a ∈ r.below f a := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  simp [Record.below]

/-- **The tags of the nodes below the root are distinct** along the assembly of the tagged templates, when the
templates read only the nodes their nodes refer to. -/
theorem plusFromT_tagInv (r : Record) (tm : ℕ → ENode → Option (List Seg))
    (htm : ∀ k e, (segRefs (tm k e)).Subperm e.refs) :
    ∀ (i : ℕ) (acc : List (Option (List CToken))) (es : List ENode), acc.length = i →
      (∀ k (hk : k < es.length), r.exprs.getD (i + k) (.cup 0) = es[k]) →
      TagInv r acc → TagInv r (plusFromT (fun k e => tagTm k (tm k e)) i acc es)
  | _, _, [], _, _, h => h
  | i, acc, e :: rest, hlen, hes, h => by
      subst hlen
      rw [plusFromT]
      have he : r.exprs.getD acc.length (.cup 0) = e := by
        have := hes 0 (by simp)
        simpa using this
      refine plusFromT_tagInv r tm htm (acc.length + 1) _ rest (by simp)
        (fun k hk => by
          have := hes (k + 1) (by simp; omega)
          rw [show acc.length + (k + 1) = acc.length + 1 + k by omega] at this
          simpa using this) ?_
      intro k A f hk hf hnd
      by_cases hki : k < acc.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hki, ← List.getD_eq_getElem?_getD] at hk
        exact h k A f hk hf hnd
      by_cases hke : k = acc.length
      swap
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at hk; cases hk
      subst hke
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)] at hk
      simp only [Nat.sub_self, List.getElem?_singleton, Option.getD_some] at hk
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hbel : r.below (f' + 1) acc.length = acc.length :: e.refs.flatMap (r.below f') := by
        rw [Record.below, he]
      rw [hbel] at hnd ⊢
      obtain ⟨hni, hndF⟩ := List.nodup_cons.mp hnd
      obtain ⟨hndB, hpw⟩ := List.nodup_flatMap.mp hndF
      have hpw' : ∀ a ∈ e.refs, ∀ a' ∈ e.refs, a ≠ a' → List.Disjoint (r.below f' a) (r.below f' a') :=
        pairwise_forall_ne (fun _ _ h => List.disjoint_comm.mp h) hpw
      have hrefsN : e.refs.Nodup := by
        refine hpw.imp fun {a b} hab => ?_
        intro hab'
        subst hab'
        exact hab (mem_below_self r (by omega)) (mem_below_self r (by omega))
      cases htmi : tm acc.length e with
      | none => simp [tagTm, assemble, htmi] at hk
      | some segs =>
          have hsub : (segRefs (some segs)).Subperm e.refs := by rw [← htmi]; exact htm _ _
          have hsegN : (segRefs (some segs)).Nodup := (by obtain ⟨l, hp, hs⟩ := hsub; exact hp.nodup_iff.mp (hs.nodup hrefsN))
          have hmem : ∀ a ∈ segRefs (some segs), a ∈ e.refs := fun a ha => by obtain ⟨l, hp, hs⟩ := hsub; exact hs.subset (hp.mem_iff.mpr ha)
          simp only [tagTm, htmi, Option.map_some, assemble, Option.bind_some] at hk
          obtain ⟨hA1, hA2⟩ := assemble_tag_nodup acc.length (fun a m => m ∈ r.below f' a)
            (fun j => acc.getD j none) 0 segs A hsegN
            (fun a ha B hB => by
              have hal : a < acc.length := by
                by_contra hc
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hB; cases hB
              exact h a B f' hB (by omega) (hndB a (hmem a ha)))
            (fun a ha hin => hni (List.mem_flatMap.mpr ⟨a, hmem a ha, hin⟩))
            (fun a ha a' ha' hne m h1 h2 => hpw' a (hmem a ha) a' (hmem a' ha') hne h1 h2) hk
          refine ⟨hA1, fun τ hτ => ?_⟩
          rcases hA2 τ hτ with ⟨s, j, -, rfl⟩ | ⟨a, ha, hS⟩
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, hmem a ha, hS⟩)

theorem length_plusFromT (tmOf : ℕ → ENode → Option (List Seg)) :
    ∀ (i : ℕ) (acc : List (Option (List CToken))) (es : List ENode),
      (plusFromT tmOf i acc es).length = acc.length + es.length
  | _, _, [] => by simp [plusFromT]
  | i, acc, e :: rest => by
      rw [plusFromT, length_plusFromT tmOf (i + 1) _ rest]
      simp; omega

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The tags of `D⁺` are distinct** at a record whose nodes below the root are listed without repetition. -/
theorem nodup_pubTags (r : Record) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup) :
    (Record.pubTags Cat K r).Nodup := by
  have hI := plusFromT_tagInv r (Record.pubTm Cat K r)
    (fun k e => segRefs_nodeTemplate Cat r.program _ K (r.exprLegs K) k e) 0 [] r.exprs rfl
    (fun k hk => by simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some])
    (fun k A f h => by simp at h)
  unfold Record.pubTags
  cases hA : (plusFromT (fun k e => tagTm k (Record.pubTm Cat K r k e)) 0 [] r.exprs).getD r.rootNode none with
  | none => simp
  | some A =>
      have hlt : r.rootNode < r.exprs.length := by
        by_contra hc
        have hl := length_plusFromT (fun k e => tagTm k (Record.pubTm Cat K r k e)) 0 [] r.exprs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp at hl; omega)] at hA
        cases hA
      exact (hI r.rootNode A _ hA (by omega) hbelow).1

end Record

end SymPlGH.Paper.Section14Record
