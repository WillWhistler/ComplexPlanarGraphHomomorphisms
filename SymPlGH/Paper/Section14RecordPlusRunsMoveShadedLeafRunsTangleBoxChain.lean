module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleStubChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpSteps

/-!
# The cups of the removed crossings on the expansion of the box (Lemma 14.40, Lemma 14.22)

The cups given back on the box (`slCupChain`), each by the node of the near side of its crossing (`slNearNode`),
place, on the expansion of the box with its target items, the cups of `CupChainE`, at the same letters, by nodes whose
strings are the near sides of the crossings (`slCupChain_chainE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The string of the node of the near side of a crossing is the dual of the string of the crossing. -/
theorem word_slNearNode {R : Record} (ws : WordProgram) {p : ℕ} (hp : p < ws.length) (inv : Bool)
    (hR : ∃ more, R.program = (slNearNode ws p inv).2 ++ more) :
    (slNearNode ws p inv).1 < R.program.length ∧
      R.program.word (slNearNode ws p inv).1 = WordNode.dualWord (crossWord R.program p inv) := by
  obtain ⟨more, hm⟩ := hR
  have hlt := slNearNode_lt ws hp inv
  refine ⟨by rw [hm, List.length_append]; omega, ?_⟩
  cases inv
  · simp only [slNearNode, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    have hw : R.program.word ws.length = (ws ++ [WordNode.dual p]).word ws.length := by
      rw [hm]; exact WordProgram.word_append _ _ (by simp)
    have hwp : R.program.word p = ws.word p := by
      rw [hm, List.append_assoc]; exact WordProgram.word_append _ _ hp
    rw [hw, word_eq_readBefore]
    have hg : (ws ++ [WordNode.dual p]).getD ws.length .empty = .dual p := by simp
    rw [hg]
    simp only [WordNode.read, hp, ↓reduceIte, crossWord, Bool.false_eq_true]
    rw [hwp, WordProgram.word_append _ _ hp]
  · simp only [slNearNode, ↓reduceIte, crossWord]
    rw [dualWord_dualWord]

/-- **The cups given back on the box, on its expansion**: from the expansion of the box with its target items, the
cups of the chain, by the nodes of the near sides, at the letters of the cups. -/
theorem slCupChain_chainE (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) {rf : Record × BVForm},
    rf.2.node < rf.1.exprs.length → (∀ c ∈ cs, c.2.2.1 < rf.1.program.length) →
      rf.1.Extends (slCupChain ws cs rf).1 ∧ (slCupChain ws cs rf).2.node < (slCupChain ws cs rf).1.exprs.length ∧
      ∀ R : Record, (slCupChain ws cs rf).1.Extends R → R.WellTyped K → ∀ x t,
        Record.ExpAt Cat K R rf.2.node x t →
        ∃ l x' t', CupChainE Cat R.program l (x, t) (x', t') ∧
          List.Forall₂ (fun (a : ℕ × ℕ) (b : ℕ × ℕ × Bool) =>
            a.1 = b.1 ∧ a.2 < R.program.length ∧ R.program.word a.2 = WordNode.dualWord (crossWord R.program b.2.1 b.2.2))
            l (cs.map Prod.snd) ∧
          Record.ExpAt Cat K R (slCupChain ws cs rf).2.node x' t'
  | [], rf, hc, _ => ⟨⟨⟨[], by simp [slCupChain]⟩, ⟨[], by simp [slCupChain]⟩⟩, hc, fun _ _ _ x t hx =>
      ⟨[], x, t, .nil _, .nil, hx⟩⟩
  | (a, k, p, inv) :: rest, rf, hc, hl => by
    simp only [slCupChain]
    have hp : p < rf.1.program.length := hl _ List.mem_cons_self
    set q := slNearNode rf.1.program p inv with hq
    set rf₁ : Record × BVForm := ({ rf.1 with program := q.2 }, rf.2) with hrf₁
    set rf₂ := cupAtStep k q.1 rf₁ with hrf₂
    have he : rf₂.1.exprs[rf₁.1.exprs.length + 1]? = some (.placeCup q.1 rf₁.2.node k) :=
      pushExprs_getElem? rf₁.1 (cupNodes rf₁.2 k q.1) 1 _ rfl
    have hlt₂ : rf₂.2.node < rf₂.1.exprs.length := (List.getElem?_eq_some_iff.mp he).1
    have hle := slNearNode_length_le rf.1.program p inv
    have hprog₂ : rf₂.1.program = q.2 := by
      show (Record.pushExprs _ _).program = _; rw [Record.pushExprs_program]
    have hl₂ : ∀ c ∈ rest, c.2.2.1 < rf₂.1.program.length := fun c hc' => by
      rw [hprog₂]; exact lt_of_lt_of_le (hl c (List.mem_cons_of_mem _ hc')) hle
    obtain ⟨ih₁, ih₂, ih₃⟩ := slCupChain_chainE ws rest hlt₂ hl₂
    have hext₁ : rf.1.Extends rf₂.1 := by
      obtain ⟨more, hm⟩ := slNearNode_grow rf.1.program p inv
      exact slExt_trans (r' := rf₁.1) ⟨⟨more, hm⟩, ⟨[], by simp [hrf₁]⟩⟩ (pushExprs_extends_sl rf₁.1 _)
    refine ⟨slExt_trans hext₁ ih₁, ih₂, fun R hR hT x t hx => ?_⟩
    have hR₂ : rf₂.1.Extends R := slExt_trans ih₁ hR
    obtain ⟨c₁, c₂, hs, hlg, hpl⟩ := plusAt_placeCup (Cat := Cat) (K := K) hT (hR₂.getElem?_mg he)
      (by show rf.2.node < rf.1.exprs.length + 1; omega) hx.1 hx.2
    obtain ⟨l, x', t', hch, hf, hx'⟩ := ih₃ R hR hT _ _ ⟨hpl, hlg⟩
    obtain ⟨hqR, hwq⟩ := word_slNearNode (R := R) rf.1.program hp inv (by
      obtain ⟨more, hm⟩ := hR₂.program
      exact ⟨more, by rw [hm, hprog₂]⟩)
    exact ⟨(k, q.1) :: l, x', t', .cons hs hch, .cons ⟨rfl, hqR, hwq⟩ hf, hx'⟩

end SymPlGH.Paper.Section14Record
