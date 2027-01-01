module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitOccL
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitSomeROuter
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitNoneLOuter
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitNoneROuter

/-!
# The occurrences in the four shapes of the emitted vector (Lemma 14.11, Lemma 14.40)

The emitted vector of an unshaded doubled leaf has four shapes (`emitLE`, `emitRE`, `emitNLE`, `emitNRE`): a base
vector, with or without the gathering map of the other wire, the cup on `M` or on `M^∨`, and the aligned map `J`
beside the identity on `M^∨`. In each, an occurrence of a node of the program lies in the base vector, in the
gathering map, at the cup, at the identity, or inside `J` (`EmitOccCases`). Then:

* an old letter node occurs only inside `J`, and its occurrences go back to the old content (`emitOcc_old`);
* the occurrences of the letter `pM` of `M` are outer letters labelled by the places of `M` in the source of `J`
  (`Record.SwapContent.emitOcc_pM_label`), so that two of them on one run stand at one letter
  (`Record.SwapContent.emitR_newLeafWires`, `Record.SwapContent.emitNL_newLeafWires`,
  `Record.SwapContent.emitNR_newLeafWires`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The places of the occurrences -/

section Cases

variable {P : PlusData} {W : WordProgram}

/-- **The occurrences of a node in an emitted vector**: in the base vector `B₀`, in the gathering map `H₀`, at the
cup (leaf `cl`, port `pc`), at the identity (leaf `il`, port `pd`), or inside `J` (from the leaf `oJ` on). -/
def EmitOccCases (W : WordProgram) (E B₀ H₀ J : CExpr P.R.signature) (cl il oJ : ℕ) (pc pd : ℕ × Bool) : Prop :=
  ∀ Q B, OccAt W E Q B → (∃ B', OccAt W B₀ Q B') ∨ (∃ B', OccAt W H₀ Q B') ∨
    (B.leaf = cl ∧ B.port = 0 ∧ (B.off, B.rev) ∈ portOccs W Q pc) ∨
    (B.leaf = il ∧ B.port = 0 ∧ (B.off, B.rev) ∈ portOccs W Q pd) ∨
    (oJ ≤ B.leaf ∧ OccAt W J Q (unshiftB oJ B))

theorem emitLE_occCases (G H J : CExpr P.R.signature) (fM fD : ℕ) :
    EmitOccCases W (emitLE G H J (fM, false) (fD, false)) G H J (leafCount G + leafCount H)
      (leafCount G + leafCount H + 1 + leafCount J) (leafCount G + leafCount H + 1) (fM, false) (fD, false) := by
  intro Q B h
  have h' : OccAt W (emitE false G H J fM fD) Q B := h
  have eo : emitOJ false G H = leafCount G + leafCount H + 1 := by
    unfold emitOJ; simp only [Bool.false_eq_true, ite_false]; omega
  rcases emitE_occ_cases h' with h1 | h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · simp only [emitCL, emitCup, Bool.false_eq_true, ite_false] at h1 h3
    exact .inr (.inr (.inl ⟨h1, h2, h3⟩))
  · simp only [emitIL, Bool.false_eq_true, ite_false] at h1
    exact .inr (.inr (.inr (.inl ⟨by omega, h2, h3⟩)))
  · rw [eo] at h1 h2
    exact .inr (.inr (.inr (.inr ⟨h1, h2⟩)))

theorem emitRE_occCases (G H J : CExpr P.R.signature) (fD : ℕ) :
    EmitOccCases W (emitRE G H J (fD, false) (fD, false)) G H J (leafCount G)
      (leafCount G + leafCount H + 1) (leafCount G + leafCount H + 2) (fD, false) (fD, false) := by
  intro Q B h
  have h' : OccAt W (emitE true G H J fD fD) Q B := h
  have eo : emitOJ true G H = leafCount G + leafCount H + 2 := by
    unfold emitOJ; simp only [ite_true]; omega
  rcases emitE_occ_cases h' with h1 | h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · simp only [emitCL, emitCup, ite_true] at h1 h3
    exact .inr (.inr (.inl ⟨h1, h2, h3⟩))
  · simp only [emitIL, ite_true] at h1
    exact .inr (.inr (.inr (.inl ⟨by omega, h2, h3⟩)))
  · rw [eo] at h1 h2
    exact .inr (.inr (.inr (.inr ⟨h1, h2⟩)))

theorem emitNLE_occCases (U J : CExpr P.R.signature) (pc pd : ℕ × Bool) :
    EmitOccCases W (emitNLE U J pc pd) U U J (leafCount U) (leafCount U + 1 + leafCount J) (leafCount U + 1)
      pc pd := by
  intro Q B h
  rcases occAt_comp0' h with ⟨-, h⟩ | ⟨hl, h⟩
  · exact .inl ⟨_, h⟩
  rcases occAt_comp0' h with ⟨hl1, h⟩ | ⟨hl1, h⟩
  · obtain ⟨h1, h2, h3⟩ := occAt_cup_iff.mp h
    simp only [unshiftB] at h1 h2 h3
    exact .inr (.inr (.inl ⟨by omega, h2, h3⟩))
  · rw [leafCount_cup] at hl1 h
    rcases occAt_tensor0' h with ⟨hl2, h⟩ | ⟨hl2, h⟩
    · have e : unshiftB 1 (unshiftB (leafCount U) B) = unshiftB (leafCount U + 1) B := by
        cases B; simp only [unshiftB, OccBlock.mk.injEq, and_true]; omega
      rw [e] at h
      refine .inr (.inr (.inr (.inr ⟨?_, h⟩)))
      simp only [unshiftB] at hl1; omega
    · obtain ⟨h1, h2, h3⟩ := occAt_ident_iff.mp h
      simp only [unshiftB] at h1 h2 h3 hl1 hl2
      exact .inr (.inr (.inr (.inl ⟨by omega, h2, h3⟩)))

theorem emitNRE_occCases (U J : CExpr P.R.signature) (pc pd : ℕ × Bool) :
    EmitOccCases W (emitNRE U J pc pd) U U J (leafCount U) (leafCount U + 1) (leafCount U + 2) pc pd := by
  intro Q B h
  rcases occAt_comp0' h with ⟨-, h⟩ | ⟨hl, h⟩
  · exact .inl ⟨_, h⟩
  rcases occAt_comp0' h with ⟨hl1, h⟩ | ⟨hl1, h⟩
  · obtain ⟨h1, h2, h3⟩ := occAt_cup_iff.mp h
    simp only [unshiftB] at h1 h2 h3
    exact .inr (.inr (.inl ⟨by omega, h2, h3⟩))
  · rw [leafCount_cup] at hl1 h
    rcases occAt_tensor0' h with ⟨hl2, h⟩ | ⟨hl2, h⟩
    · obtain ⟨h1, h2, h3⟩ := occAt_ident_iff.mp h
      simp only [unshiftB] at h1 h2 h3 hl1 hl2
      exact .inr (.inr (.inr (.inl ⟨by omega, h2, h3⟩)))
    · rw [leafCount_identity] at hl2 h
      have e : unshiftB 1 (unshiftB 1 (unshiftB (leafCount U) B)) = unshiftB (leafCount U + 2) B := by
        cases B; simp only [unshiftB, OccBlock.mk.injEq, and_true]; omega
      rw [e] at h
      refine .inr (.inr (.inr (.inr ⟨?_, h⟩)))
      simp only [unshiftB] at hl1 hl2; omega

end Cases

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The old letter nodes -/

section Old

variable {s : Record} {E B₀ H₀ J C : CExpr P.R.signature} {pM pD cl il oJ : ℕ} {pc : ℕ × Bool}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}

/-- **An old letter node occurs in an emitted vector only inside `J`, and its occurrences go back to the old
content** (the clause `occOld` of the transfer). -/
theorem emitOcc_old
    (hC : EmitOccCases (Cat.plusProgram s.program) E B₀ H₀ J cl il oJ pc (Cat.flatAddr s.program pD, false))
    (hpc : pc = (Cat.flatAddr s.program pM, false) ∨ pc = (Cat.flatAddr s.program pD, false))
    (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC) (hFR : Cat.FlatReach)
    (hB : Backward s.program) (hpM : ∃ c o, s.program.getD pM .empty = .letter c o)
    (hpD : s.program.getD pD .empty = .dual pM) (hDl : pD < s.program.length)
    (hB₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) B₀ (Cat.flatAddr s.program q) B)
    (hH₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) H₀ (Cat.flatAddr s.program q) B) :
    ∀ q p x, (∃ c o, s.program.getD q .empty = .letter c o) → ¬ q = pM →
      OccLetter (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) p x →
      ¬ embNew oJ (leafCount J) NewM x ∧
        ∃ y, OccLetter (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) p y ∧
          ExprLinked (Cat.plusProgram s.program) C y (back (unshiftL oJ x)) := by
  intro q p x hq hqM hx
  have hql := letter_lt_sw hq
  obtain ⟨hp, B, hB', rfl⟩ := (occLetter_iff _ _ _ _ _).mp hx
  have nMD := emit_noReach_occ (Cat := Cat) hFR hB hpM hpD hDl hq hqM false
  have npc : portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) pc = [] := by
    rcases hpc with rfl | rfl
    · exact nMD.1
    · exact nMD.2
  rcases hC _ B hB' with ⟨B', h⟩ | ⟨B', h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨hle, h⟩
  · exact absurd h (hB₀ q hql B')
  · exact absurd h (hH₀ q hql B')
  · rw [npc] at h; exact absurd h List.not_mem_nil
  · rw [nMD.2] at h; exact absurd h List.not_mem_nil
  · have hJ : OccLetter (Cat.plusProgram s.program) J (Cat.flatAddr s.program q) p
        (blockLetter (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (unshiftB oJ B) p) :=
      (occLetter_iff _ _ _ _ _).mpr ⟨hp, _, h, rfl⟩
    obtain ⟨hnm, y, hy, hl⟩ := X.occ q p _ ⟨hql, hq⟩ hJ
    have hlt : B.leaf < oJ + leafCount J := by
      obtain ⟨e, he, h1, -⟩ := h
      have := leavesFrom_range J 0 e he
      simp only [unshiftB] at h1
      omega
    refine ⟨?_, y, hy, hl⟩
    rintro (h1 | h1)
    · exact h1 ⟨hle, hlt⟩
    · exact hnm h1

end Old

/-! ## The labels of the occurrences of the new leaf -/

section Labels

variable {s s' : Record} {fi κ₀ pM pD m cl il oJ : ℕ} {side bc : Bool} {E B₀ H₀ J C : CExpr P.R.signature}
  {pc : ℕ × Bool} {NewE GoneC : ℕ × ℕ → Prop} {bE fE : ℕ × ℕ → ℕ × ℕ} {TE OE : List ((ℕ × ℕ) × Bool)}
  {olab : WPos → ℕ ⊕ ℕ} {kM : ℕ → ℕ}

/-- **The occurrences of `pM` are outer letters labelled by the places of `M` in the source of `J`**: at the cup,
at the identity on `pD` and at the new readout leaf, when the labels there are those of the places `kM p`. -/
theorem Record.SwapContent.emitOcc_pM_label
    (HS : Record.SwapContent Cat K s s' fi κ₀ pD side E C NewE GoneC bE fE TE OE)
    (hC : EmitOccCases (Cat.plusProgram s.program) E B₀ H₀ J cl il oJ pc (Cat.flatAddr s.program pD, false))
    (hpc : portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program pM) pc = [(0, bc)])
    (hFC : Cat.FlatCat) (hB : Backward s.program)
    (hpD : s.program.getD pD .empty = .dual pM) (hDl : pD < s.program.length)
    (hB₀ : ∀ B, ¬ OccAt (Cat.plusProgram s.program) B₀ (Cat.flatAddr s.program pM) B)
    (hH₀ : ∀ B, ¬ OccAt (Cat.plusProgram s.program) H₀ (Cat.flatAddr s.program pM) B)
    (hJ : ∀ p y, ¬ OccLetter (Cat.plusProgram s.program) J (Cat.flatAddr s.program pM) p y)
    (noM : ∀ p x, ¬ Record.WOcc Cat K s pM p x)
    (hm : ((Cat.plusProgram s.program).word (Cat.flatAddr s.program pM)).length = m)
    (hCl : ∀ p < m, emitOut fi κ₀ oJ (leafCount J) (.content fi (cl, if bc then m - 1 - p else p)) ∧
      olab (.content fi (cl, if bc then m - 1 - p else p)) = .inl (kM p))
    (hIl : ∀ p < m, emitOut fi κ₀ oJ (leafCount J) (.content fi (il, m - 1 - p)) ∧
      olab (.content fi (il, m - 1 - p)) = .inl (kM p))
    (hSl : ∀ p < m, ∀ c, olab (.side κ₀ c (m - 1 - p)) = .inl (kM p)) :
    ∀ p x, Record.WOcc Cat K s' pM p x → emitOut fi κ₀ oJ (leafCount J) x ∧ olab x = .inl (kM p) ∧ p < m := by
  intro p x hx
  have hMD := lt_of_dual_occ hB hpD hDl
  have hMl : pM < s.program.length := hMD.trans hDl
  have occMD : portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program pM)
      (Cat.flatAddr s.program pD, false) = [(0, true)] := by
    rw [(hFC s.program hB pD hDl pM hMl).2.1 pM hpD]
    simp only [show ¬ pD = pM from Nat.ne_of_gt hMD, ite_false, List.nil_append]
    rw [portOccs_true_eq, portOccs_self_node]
    simp
  have hIm : Record.itemLen Cat s pM = m := by rw [itemLen_eq_qLen hMl, hm]
  cases x with
  | content f y =>
    by_cases hf : f = fi
    · subst hf
      obtain ⟨-, ho⟩ := hx
      rw [HS.plusProgram, HS.content_fi, HS.program] at ho
      obtain ⟨hp, B, hB', rfl⟩ := (occLetter_iff _ _ _ _ _).mp ho
      have hpm : p < m := by rw [← hm]; exact hp
      rcases hC _ B hB' with ⟨B', h⟩ | ⟨B', h⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨-, h⟩
      · exact absurd h (hB₀ B')
      · exact absurd h (hH₀ B')
      · rw [hpc, List.mem_singleton, Prod.mk.injEq] at h3
        obtain ⟨h4, h5⟩ := h3
        have hy : blockLetter (Cat.plusProgram s.program) (Cat.flatAddr s.program pM) B p =
            (cl, if bc then m - 1 - p else p) := by
          cases bc <;> simp only [blockLetter, h1, h2, h4, h5, hm, Bool.false_eq_true, ite_false, ite_true] <;>
            simp
        rw [hy]
        exact ⟨(hCl p hpm).1, (hCl p hpm).2, hpm⟩
      · rw [occMD, List.mem_singleton, Prod.mk.injEq] at h3
        obtain ⟨h4, h5⟩ := h3
        have hy : blockLetter (Cat.plusProgram s.program) (Cat.flatAddr s.program pM) B p = (il, m - 1 - p) := by
          simp only [blockLetter, h1, h2, h4, h5, ite_true, hm]; simp
        rw [hy]
        exact ⟨(hIl p hpm).1, (hIl p hpm).2, hpm⟩
      · exact absurd ((occLetter_iff _ _ _ _ _).mpr ⟨hp, _, h, rfl⟩) (hJ p _)
    · exact absurd (HS.wocc_old hx (fun f' y' he => by cases he; exact hf) (fun _ _ _ he => by cases he))
        (noM p _)
  | side κ c k =>
    by_cases hκ : κ = κ₀
    · subst hκ
      obtain ⟨hpl, h1, p', h2, kd, hkd, hk⟩ := hx
      have hc : c = 2 := by
        rcases h1 with ⟨p'', hp'', -⟩ | ⟨p'', d, -, hc'⟩
        · exact absurd ((HS.cross κ p'').mp hp'') (HS.freshCross p'')
        · exact hc'
      have hp' : p' = pD := by
        rcases h2 with h2 | ⟨d, h2⟩
        · exact absurd ((HS.cross κ p').mp h2) (HS.freshCross p')
        · rcases (HS.readouts κ p' d).mp h2 with h3 | h3
          · exact absurd h3 (HS.freshRead p' d)
          · exact h3.2.1
      subst hc hp'
      have hd : Record.sideDual s' κ 2 = false := by
        unfold Record.sideDual; cases (Record.crossingInvs s').lookup κ <;> rfl
      rw [hd, HS.program, occMD, List.mem_singleton] at hkd
      subst hkd
      rw [HS.itemLen, hIm] at hpl hk
      simp only [ite_true] at hk
      have hk' : k = m - 1 - p := by omega
      subst hk'
      exact ⟨rfl, hSl p hpl 2, hpl⟩
    · exact absurd (HS.wocc_old hx (fun _ _ he => by cases he) (fun κ' _ _ he => by cases he; exact hκ))
        (noM p _)

end Labels

/-! ## Two occurrences of the new leaf on one run, shape by shape -/

section Wires

variable {s s' : Record} {fi κ₀ pM pD ma m : ℕ} {G H U J C : CExpr P.R.signature}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {NewM NewC : ℕ × ℕ → Prop}
  {TE : List ((ℕ × ℕ) × Bool)} {srcL : ℕ → Letter} {oEnd : ℕ → WPos} {iEnd₁ iEnd₂ : ℕ → WPos}

theorem portOccs_dual_self_occ (hFC : Cat.FlatCat) {ws : WordProgram} (hB : Backward ws)
    (hpD : ws.getD pD .empty = .dual pM) (hDl : pD < ws.length) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws pM) (Cat.flatAddr ws pD, false) = [(0, true)] := by
  have hMD := lt_of_dual_occ hB hpD hDl
  rw [(hFC ws hB pD hDl pM (hMD.trans hDl)).2.1 pM hpD]
  simp only [show ¬ pD = pM from Nat.ne_of_gt hMD, ite_false, List.nil_append]
  rw [portOccs_true_eq, portOccs_self_node]
  simp

/-- **Two occurrences of `pM` on one run stand at one letter, on the right side with another wire.** -/
theorem Record.SwapContent.emitR_newLeafWires
    (HS : Record.SwapContent Cat K s s' fi κ₀ pD true
      (emitRE G H J (Cat.flatAddr s.program pD, false) (Cat.flatAddr s.program pD, false)) C
      (embNew (leafCount G + leafCount H + 2) (leafCount J) NewM) NewC
      (fun x => back (unshiftL (leafCount G + leafCount H + 2) x))
      (fun y => shiftL (leafCount G + leafCount H + 2) (fwd y)) TE
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB (leafCount G + leafCount H + 2))))
    (M : ExprEmbed (Cat.plusProgram s.program)
      (emitRE G H J (Cat.flatAddr s.program pD, false) (Cat.flatAddr s.program pD, false)) J
      (leafCount G + leafCount H + 2))
    (O : Record.EmitOuter Cat K s' fi κ₀ (leafCount G + leafCount H + 2) (Cat.plusProgram s.program) J srcL oEnd
      (emitRlab (Cat.plusProgram s.program) G H ma m) iEnd₁ iEnd₂)
    (S : Record.EmitSrcEnds Cat K s (Cat.plusProgram s.program) J srcL)
    (hTE : ∀ vb ∈ TE, ¬ EmbIn (leafCount G + leafCount H + 2) (leafCount J) vb.1)
    (hFC : Cat.FlatCat) (hB : Backward s.program)
    (hpD : s.program.getD pD .empty = .dual pM) (hDl : pD < s.program.length)
    (hG : ∀ B, ¬ OccAt (Cat.plusProgram s.program) G (Cat.flatAddr s.program pM) B)
    (hH : ∀ B, ¬ OccAt (Cat.plusProgram s.program) H (Cat.flatAddr s.program pM) B)
    (hJ : ∀ p y, ¬ OccLetter (Cat.plusProgram s.program) J (Cat.flatAddr s.program pM) p y)
    (noM : ∀ p x, ¬ Record.WOcc Cat K s pM p x)
    (hm : ((Cat.plusProgram s.program).word (Cat.flatAddr s.program pM)).length = m)
    (hJs : (runSrc (Cat.plusProgram s.program) J 0).length = m + ma) :
    ∀ q q', q = pM → q' = pM → ∀ p p' x y, Record.WOcc Cat K s' q p x →
      Record.WOcc Cat K s' q' p' y → Record.WLinked Cat K s' x y → q = q' ∧ p = p' := by
  have hl := HS.emitOcc_pM_label (olab := emitRlab (Cat.plusProgram s.program) G H ma m) (kM := fun p => p)
    (emitRE_occCases G H J _) (portOccs_dual_self_occ hFC hB hpD hDl) hFC hB hpD hDl hG hH hJ noM hm
    (fun p hp => ⟨⟨rfl, fun h => by have := h.1; simp only at this; omega⟩, by
      simp only [emitRlab]; split_ifs <;> first | (exfalso; omega) | (congr 1; omega)⟩)
    (fun p hp => ⟨⟨rfl, fun h => by have := h.1; simp only at this; omega⟩, by
      simp only [emitRlab]; split_ifs <;> first | (exfalso; omega) | (congr 1; omega)⟩)
    (fun p hp c => by simp only [emitRlab]; congr 1; omega)
  exact HS.emit_newLeafWires M O S hTE (kM := fun p => p) (fun p p' h => h) (fun p x hx => by
    obtain ⟨a1, a2, a3⟩ := hl p x hx
    exact ⟨a1, a2, by omega⟩)

/-- **Two occurrences of `pM` on one run stand at one letter, on the left side without another wire.** -/
theorem Record.SwapContent.emitNL_newLeafWires
    (HS : Record.SwapContent Cat K s s' fi κ₀ pD false
      (emitNLE U J (Cat.flatAddr s.program pM, false) (Cat.flatAddr s.program pD, false)) C
      (embNew (leafCount U + 1) (leafCount J) NewM) NewC
      (fun x => back (unshiftL (leafCount U + 1) x))
      (fun y => shiftL (leafCount U + 1) (fwd y)) TE
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB (leafCount U + 1))))
    (M : ExprEmbed (Cat.plusProgram s.program)
      (emitNLE U J (Cat.flatAddr s.program pM, false) (Cat.flatAddr s.program pD, false)) J (leafCount U + 1))
    (O : Record.EmitOuter Cat K s' fi κ₀ (leafCount U + 1) (Cat.plusProgram s.program) J srcL oEnd
      (emitNLlab (leafCount U) m) iEnd₁ iEnd₂)
    (S : Record.EmitSrcEnds Cat K s (Cat.plusProgram s.program) J srcL)
    (hTE : ∀ vb ∈ TE, ¬ EmbIn (leafCount U + 1) (leafCount J) vb.1)
    (hFC : Cat.FlatCat) (hB : Backward s.program)
    (hpD : s.program.getD pD .empty = .dual pM) (hDl : pD < s.program.length)
    (hU : ∀ B, ¬ OccAt (Cat.plusProgram s.program) U (Cat.flatAddr s.program pM) B)
    (hJ : ∀ p y, ¬ OccLetter (Cat.plusProgram s.program) J (Cat.flatAddr s.program pM) p y)
    (noM : ∀ p x, ¬ Record.WOcc Cat K s pM p x)
    (hm : ((Cat.plusProgram s.program).word (Cat.flatAddr s.program pM)).length = m)
    (hJs : (runSrc (Cat.plusProgram s.program) J 0).length = m) :
    ∀ q q', q = pM → q' = pM → ∀ p p' x y, Record.WOcc Cat K s' q p x →
      Record.WOcc Cat K s' q' p' y → Record.WLinked Cat K s' x y → q = q' ∧ p = p' := by
  have hl := HS.emitOcc_pM_label (olab := emitNLlab (leafCount U) m) (kM := fun p => p) (bc := false)
    (emitNLE_occCases U J _ _) (portOccs_self_node _ _) hFC hB hpD hDl hU hU hJ noM hm
    (fun p hp => ⟨⟨rfl, fun h => by have := h.1; simp only at this; omega⟩, by
      simp only [emitNLlab]; split_ifs <;> first | (exfalso; omega) | rfl⟩)
    (fun p hp => ⟨⟨rfl, fun h => by have := h.2; simp only at this; omega⟩, by
      simp only [emitNLlab]; split_ifs <;> first | (exfalso; omega) | (congr 1; omega)⟩)
    (fun p hp c => by simp only [emitNLlab]; congr 1; omega)
  exact HS.emit_newLeafWires M O S hTE (kM := fun p => p) (fun p p' h => h) (fun p x hx => by
    obtain ⟨a1, a2, a3⟩ := hl p x hx
    exact ⟨a1, a2, by omega⟩)

/-- **Two occurrences of `pM` on one run stand at one letter, on the right side without another wire.** -/
theorem Record.SwapContent.emitNR_newLeafWires
    (HS : Record.SwapContent Cat K s s' fi κ₀ pD true
      (emitNRE U J (Cat.flatAddr s.program pD, false) (Cat.flatAddr s.program pD, false)) C
      (embNew (leafCount U + 2) (leafCount J) NewM) NewC
      (fun x => back (unshiftL (leafCount U + 2) x))
      (fun y => shiftL (leafCount U + 2) (fwd y)) TE
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB (leafCount U + 2))))
    (M : ExprEmbed (Cat.plusProgram s.program)
      (emitNRE U J (Cat.flatAddr s.program pD, false) (Cat.flatAddr s.program pD, false)) J (leafCount U + 2))
    (O : Record.EmitOuter Cat K s' fi κ₀ (leafCount U + 2) (Cat.plusProgram s.program) J srcL oEnd
      (emitNRlab (leafCount U) m) iEnd₁ iEnd₂)
    (S : Record.EmitSrcEnds Cat K s (Cat.plusProgram s.program) J srcL)
    (hTE : ∀ vb ∈ TE, ¬ EmbIn (leafCount U + 2) (leafCount J) vb.1)
    (hFC : Cat.FlatCat) (hB : Backward s.program)
    (hpD : s.program.getD pD .empty = .dual pM) (hDl : pD < s.program.length)
    (hU : ∀ B, ¬ OccAt (Cat.plusProgram s.program) U (Cat.flatAddr s.program pM) B)
    (hJ : ∀ p y, ¬ OccLetter (Cat.plusProgram s.program) J (Cat.flatAddr s.program pM) p y)
    (noM : ∀ p x, ¬ Record.WOcc Cat K s pM p x)
    (hm : ((Cat.plusProgram s.program).word (Cat.flatAddr s.program pM)).length = m)
    (hJs : (runSrc (Cat.plusProgram s.program) J 0).length = m) :
    ∀ q q', q = pM → q' = pM → ∀ p p' x y, Record.WOcc Cat K s' q p x →
      Record.WOcc Cat K s' q' p' y → Record.WLinked Cat K s' x y → q = q' ∧ p = p' := by
  have hl := HS.emitOcc_pM_label (olab := emitNRlab (leafCount U) m) (kM := fun p => p) (bc := true)
    (emitNRE_occCases U J _ _) (portOccs_dual_self_occ hFC hB hpD hDl) hFC hB hpD hDl hU hU hJ noM hm
    (fun p hp => ⟨⟨rfl, fun h => by have := h.1; simp only at this; omega⟩, by
      simp only [emitNRlab]; split_ifs <;> first | (exfalso; omega) | (congr 1; omega)⟩)
    (fun p hp => ⟨⟨rfl, fun h => by have := h.1; simp only at this; omega⟩, by
      simp only [emitNRlab]; split_ifs <;> first | (exfalso; omega) | (congr 1; omega)⟩)
    (fun p hp c => by simp only [emitNRlab]; congr 1; omega)
  exact HS.emit_newLeafWires M O S hTE (kM := fun p => p) (fun p p' h => h) (fun p x hx => by
    obtain ⟨a1, a2, a3⟩ := hl p x hx
    exact ⟨a1, a2, by omega⟩)

end Wires

end SymPlGH.Paper.Section14Record
