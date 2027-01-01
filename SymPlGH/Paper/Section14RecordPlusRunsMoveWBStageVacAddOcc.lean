module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitOccShapes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitChainsEmit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveAddCrossChains

/-!
# The occurrences in the emitted vector of the addition (Theorem 14.10, Lemma 14.40)

The new content of the disk is the emitted vector `β ; ((h ⊗ C) ; (J ⊗ I))`, resp. `1 ; (C ; (J ⊗ I))`: an
occurrence of a node lies in the boxes, at the cup on `M`, at the identity on `M^∨`, or inside `J`
(`EmitOccCases`). With the runs of the stored form of the disk (`FormRunsX`):

* a letter node other than the letter `pM` of `M` occurs only inside `J`, and its occurrences go back to the old
  content (`vacAdd_occOld`);
* a node that occurs neither in the boxes nor in the ports of the cup and the identity occurs only inside `J`
  (`vacAdd_occJ`);
* the new content of the face beyond is the old one beside a box without occurrences: its occurrences are those of
  the old content (`vacAdd_occB`, `vacAdd_occAtB`);
* without the right wire the cup is joined to the identity by the band of the composite (`vacNone_band`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Old

variable {s : Record} {E B₀ H₀ J C : CExpr P.R.signature} {pM pD cl il oJ : ℕ}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}

/-- **A letter node other than `pM` occurs in the emitted vector only inside `J`, and its occurrences go back to the
old content.** -/
theorem vacAdd_occOld
    (hC : EmitOccCases (Cat.plusProgram s.program) E B₀ H₀ J cl il oJ (Cat.flatAddr s.program pM, false)
      (Cat.flatAddr s.program pD, false))
    (X : FormRunsX Cat K s J C back fwd bBack bFwd NewM NewC) (hFR : Cat.FlatReach)
    (hB : Backward s.program) (hpM : ∃ c o, s.program.getD pM .empty = .letter c o)
    (hpD : s.program.getD pD .empty = .dual pM) (hDl : pD < s.program.length)
    (hB₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) B₀ (Cat.flatAddr s.program q) B)
    (hH₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) H₀ (Cat.flatAddr s.program q) B) :
    ∀ q p x, (∃ c o, s.program.getD q .empty = .letter c o) → ¬ q = pM →
      OccLetter (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) p x →
      ¬ embNew oJ (leafCount J) NewM x ∧
        ∃ y, OccLetter (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) p y ∧
          LinkedAt (Cat.plusProgram s.program) C 0 y (back (unshiftL oJ x)) := by
  intro q p x hq hqM hx
  have hql := letter_lt_sw hq
  obtain ⟨hp, B, hB', rfl⟩ := (occLetter_iff _ _ _ _ _).mp hx
  have nMD := emit_noReach_occ (Cat := Cat) hFR hB hpM hpD hDl hq hqM false
  rcases hC _ B hB' with ⟨B', h⟩ | ⟨B', h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨hle, h⟩
  · exact absurd h (hB₀ q hql B')
  · exact absurd h (hH₀ q hql B')
  · rw [nMD.1] at h; exact absurd h List.not_mem_nil
  · rw [nMD.2] at h; exact absurd h List.not_mem_nil
  · have hJ : OccLetter (Cat.plusProgram s.program) J (Cat.flatAddr s.program q) p
        (blockLetter (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (unshiftB oJ B) p) :=
      (occLetter_iff _ _ _ _ _).mpr ⟨hp, _, h, rfl⟩
    by_cases hsh : Record.SharedLeaf K s q
    · exact absurd hJ (X.sharedNoOcc q p _ hsh)
    obtain ⟨hnm, y, hy, hl⟩ := X.occ q p _ ⟨hql, hq⟩ hsh hJ
    have hlt : B.leaf < oJ + leafCount J := by
      obtain ⟨e, he, h1, -⟩ := h
      have := leavesFrom_range J 0 e he
      simp only [unshiftB] at h1
      omega
    refine ⟨?_, y, hy, hl⟩
    rintro (h1 | h1)
    · exact h1 ⟨hle, hlt⟩
    · exact hnm h1

/-- **A node without occurrences in the boxes and in the ports of the cup and the identity occurs in the emitted
vector only inside `J`.** -/
theorem vacAdd_occJ {W : WordProgram} {Q : ℕ} {pc pd : ℕ × Bool}
    (hC : EmitOccCases W E B₀ H₀ J cl il oJ pc pd) (hB₀ : ∀ B, ¬ OccAt W B₀ Q B) (hH₀ : ∀ B, ¬ OccAt W H₀ Q B)
    (hc : portOccs W Q pc = []) (hd : portOccs W Q pd = []) :
    ∀ B, OccAt W E Q B → ∃ B₁, OccAt W J Q B₁ ∧ B = shiftB oJ B₁ := by
  intro B hB
  rcases hC Q B hB with ⟨B', h⟩ | ⟨B', h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨hle, h⟩
  · exact absurd h (hB₀ B')
  · exact absurd h (hH₀ B')
  · rw [hc] at h; exact absurd h List.not_mem_nil
  · rw [hd] at h; exact absurd h List.not_mem_nil
  · exact ⟨_, h, (shiftB_unshiftB hle).symm⟩

end Old

section Beyond

variable {W : WordProgram} {Y Bx : CExpr P.R.signature} {Q : ℕ}

/-- **An occurrence beside a box without occurrences lies in the old content.** -/
theorem vacAdd_occAtB (hBx : ∀ B, ¬ OccAt W Bx Q B) {B : OccBlock} (h : OccAt W (.tensor Y Bx) Q B) :
    OccAt W Y Q B := by
  rcases occAt_tensor0' h with ⟨-, h⟩ | ⟨-, h⟩
  · exact h
  · exact absurd h (hBx _)

/-- **An occurrence letter beside a box without occurrences is one of the old content**, before its letters. -/
theorem vacAdd_occB (hBx : ∀ B, ¬ OccAt W Bx Q B) {p : ℕ} {x : ℕ × ℕ} (h : OccLetter W (.tensor Y Bx) Q p x) :
    ¬ (leafCount Y ≤ x.1) ∧ ∃ y, OccLetter W Y Q p y ∧ LinkedAt W Y 0 y (id x) := by
  rcases occLetter_tensor0 h with ⟨hl, h⟩ | ⟨-, h⟩
  · exact ⟨by omega, x, h, Relation.EqvGen.refl _⟩
  · obtain ⟨-, B, hB, -⟩ := (occLetter_iff _ _ _ _ _).mp h
    exact absurd hB (hBx _)

end Beyond

section None

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- **The band from the cup to the identity without the right wire**, through the dual half of the cup. -/
theorem vacNone_band {U J : CExpr S} {fM fD Q : ℕ}
    (hQ : (W.word Q).length = (portWordAt W (fM, false)).length)
    (hMD : (portWordAt W (fM, false)).length ≤ (portWordAt W (fD, false)).length)
    (hlen : (runSrc W J 0).length = (portWordAt W (fM, false)).length) :
    ChainStep W (.comp U (.comp (.cup (fM, false)) (.tensor J (.identity (fD, false))))) Q
      ⟨leafCount U, 0, 0, false⟩ ⟨leafCount U + 1 + leafCount J, 0, 0, true⟩ := by
  set m := (portWordAt W (fM, false)).length with hm
  have hin : ChainStep W (.comp (.cup (fM, false)) (.tensor J (.identity (fD, false)))) Q
      ⟨0, 0, 0, false⟩ ⟨1 + leafCount J, 0, 0, true⟩ := by
    refine Or.inr ⟨_, _, (compPairs_comp0 (W := W) _ _ ▸ List.mem_cons_self), fun p hp => ?_⟩
    rw [hQ] at hp
    refine ⟨m + (m - 1 - p), ?_, ?_⟩
    · simp only [runTgt, List.map_append]
      rw [List.getElem?_append_right (by simp [lettersAt, hm]), show (List.map Prod.fst (lettersAt 0
          (portWordAt W (fM, false)).length false)).length = m by simp [lettersAt, hm],
        show m + (m - 1 - p) - m = m - 1 - p by omega, List.getElem?_map, lettersAt_reverse_getElem? (by omega)]
      simp only [Option.map_some, blockLetter, Bool.false_eq_true, ite_false, Nat.zero_add, Option.some.injEq,
        Prod.mk.injEq, true_and]
      omega
    · simp only [runSrc, List.map_append]
      have h1 : (List.map Prod.fst (runSrc W J (leafCount (CExpr.cup (S := S) (fM, false))))).length = m := by
        rw [runSrc_offset W J]; simp [hlen, hm]
      rw [List.getElem?_append_right (by omega), h1, show m + (m - 1 - p) - m = m - 1 - p by omega,
        List.getElem?_map, emitLetters_getElem? (by omega)]
      simp only [Option.map_some, blockLetter, ite_true, Nat.zero_add, Option.some.injEq, Prod.mk.injEq]
      exact ⟨rfl, by rw [hQ]⟩
  have := chainStep_comp_right0 U _ hin
  convert this using 2 <;> simp [shiftB, leafCount] <;> omega

end None

end SymPlGH.Paper.Section14Record
