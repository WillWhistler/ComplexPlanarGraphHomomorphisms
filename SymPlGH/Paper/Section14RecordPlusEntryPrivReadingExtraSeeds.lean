module

public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoords

/-!
# The starts of the leaves of their own off the colour runs are found (Section 14.10, Lemma 14.47;
Lemmas 14.23 and 14.47)

At a closed record of the run, a word node of `D⁺` that is a bend on a literal letter or a table with a nonempty
target, and no leaf of its own on a colour run, has the start of its leaf of its own found
(`Record.extraSeed_isSome`): the run of its letter has an auxiliary end, off the colour runs, so the search succeeds
(`Record.extraSteps_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {wl : ℕ → Word} {K : RecordKit} {r : Record}

/-- **The start of the leaf of its own of a word node off the colour runs is found**, for a bend on a literal letter
or a table with a nonempty target. -/
theorem Record.extraSeed_isSome (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
    (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r) {root : ℕ}
    (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
    (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)
    {off o : ℕ} {ℓ : CExpr P.R.signature} (he : (off, o, ℓ) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (hJ : (∃ q, (ℓ = .cup q ∨ ℓ = .cap q) ∧ isLitNode (Cat.plusProgram r.program) q.1 = true) ∨
      ∃ l s t, ℓ = .table l s t ∧ portWordAt (Record.tws Cat K r) t ≠ [])
    (hnce : ¬ Record.ColourHead Cat K r (off, o, ℓ)) :
    (Record.extraSeed Cat K r (off, o, ℓ)).isSome := by
  have hmem := mem_leaves_of_wordNodes _ 0 0 _ he
  simp only at hmem
  have hone : ∀ q, ℓ = .cup q ∨ ℓ = .cap q → isLitNode (Cat.plusProgram r.program) q.1 = true := by
    intro q hq
    rcases hJ with ⟨q', hq', hlit⟩ | ⟨l, s, t, ht, -⟩
    · rcases hq with rfl | rfl <;> rcases hq' with h | h <;> cases h <;> exact hlit
    · rcases hq with rfl | rfl <;> cases ht
  have hcolT : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0)
      (Record.extraTarget Cat K r (off, o, ℓ)) = false := by
    cases h : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0)
        (Record.extraTarget Cat K r (off, o, ℓ))
    · rfl
    · exact absurd ⟨hone, h⟩ hnce
  have hrl : RunLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
      (Record.extraTarget Cat K r (off, o, ℓ)) := by
    rcases hJ with ⟨q, h1 | h1, -⟩ | ⟨l, s, t, h1, ht⟩
    · subst h1
      obtain ⟨c0, o0, hg⟩ : ∃ c0 o0, (Record.tws Cat K r).getD q.1 .empty = .letter c0 o0 := by
        have := hone q (Or.inl rfl)
        unfold isLitNode at this
        split at this
        · rename_i c0 o0 h; exact ⟨c0, o0, h⟩
        · cases this
      have hp1 : (portWordAt (Record.tws Cat K r) q).length = 1 := by
        rw [length_portWordAt]; exact word_letter_len _ hg
      refine ⟨(o, .cup q), Record.bend_tagged htr hcov (Or.inl rfl) hmem, rfl, Or.inr ?_⟩
      simp only [Record.extraTarget]
      have hp1' : (portWordAt (Record.plusTagged Cat K r).1 q).length = 1 := hp1
      simp [runTgt, lettersAt, hp1']
    · subst h1
      obtain ⟨c0, o0, hg⟩ : ∃ c0 o0, (Record.tws Cat K r).getD q.1 .empty = .letter c0 o0 := by
        have := hone q (Or.inr rfl)
        unfold isLitNode at this
        split at this
        · rename_i c0 o0 h; exact ⟨c0, o0, h⟩
        · cases this
      have hp1 : (portWordAt (Record.tws Cat K r) q).length = 1 := by
        rw [length_portWordAt]; exact word_letter_len _ hg
      refine ⟨(o, .cap q), Record.bend_tagged htr hcov (Or.inr rfl) hmem, rfl, Or.inl ?_⟩
      simp only [Record.extraTarget]
      have hp1' : (portWordAt (Record.plusTagged Cat K r).1 q).length = 1 := hp1
      simp [runSrc, lettersAt, hp1']
    · subst h1
      have hT := (table_plusD_tagged htr hcov hmem).1
      refine ⟨(o, .table l s t), hT, rfl, Or.inr ?_⟩
      simp only [Record.extraTarget]
      have ht' : portWordAt (Record.plusTagged Cat K r).1 t ≠ [] := ht
      have hpos : 0 < (portWordAt (Record.plusTagged Cat K r).1 t).length := List.length_pos_of_ne_nil ht'
      refine List.mem_map.mpr ⟨((o, (portWordAt (Record.plusTagged Cat K r).1 s).length + 0), false), ?_, rfl⟩
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr hpos, rfl⟩
  obtain ⟨a₁, -, -, haE, -, hxa, -, -⟩ := (plusRunInvW_closed hc hinv).1.2.1 _ hrl
  have haux : ∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
      (Record.extraTarget Cat K r (off, o, ℓ)) a := by
    refine ⟨a₁, auxEnd_of_colAt htr hcov hinj haE ?_, hxa⟩
    rw [← Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords hxa]
    exact hcolT
  have hJ' : (∃ q, ((off, o, ℓ).2.2 = .cup q ∨ (off, o, ℓ).2.2 = .cap q) ∧
      isLitNode (Cat.plusProgram r.program) q.1 = true ∧ Cat.n0 r.program ≤ q.1) ∨
      ∃ l s t, (off, o, ℓ).2.2 = .table l s t := by
    rcases hJ with ⟨q, hq, hlit⟩ | ⟨l, s, t, h1, -⟩
    · refine Or.inl ⟨q, hq, hlit, ?_⟩
      rcases hq with h1 | h1
      · exact Record.bendPort_n0_le htr hcov (hf r.program) (fun i => by rw [ha])
          (Or.inl (by rw [h1] at hmem; exact hmem)) hlit
      · exact Record.bendPort_n0_le htr hcov (hf r.program) (fun i => by rw [ha])
          (Or.inr (by rw [h1] at hmem; exact hmem)) hlit
    · exact Or.inr ⟨l, s, t, h1⟩
  obtain ⟨x₁, hseed, -, -⟩ := Record.extraSteps_spec hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv
    hflatT hf ha he hJ' haux
  rw [hseed]; rfl

end SymPlGH.Paper.Section14Record
