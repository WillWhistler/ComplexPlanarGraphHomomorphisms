module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddLeaves

/-!
# The chains after a crossing added with an emitted vector (Theorem 14.10, Lemma 14.40, (R3))

For a crossing `kM` by `pM` added with an emitted vector (`Record.AddShape`, `VacDiskShape`), where `pM` and its dual
`pD` occur nowhere in the old diagram, the chains of the old diagram give those of the new one
(`Record.AddShape.vacChains`, from `Record.AddShape.chains`): an old node occurs in the emitted vector only inside
`J`, and not at the sides of `kM`; a node without old occurrences that occurs in the new diagram is `pM` or `pD`. The
node `pD` occurs once, at the identity; every occurrence of `pM` is chained to the one at the identity: the cup by
the band of the composite, the near side of `kM` through the last target of the new content, read by the near side,
and the far side through the near side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- An occurrence letter of a node lies on an occurrence of it. -/
theorem wBlock_of_wOcc {r : Record} {q p : ℕ} {x : WPos} (h : Record.WOcc Cat K r q p x) :
    ∃ B, Record.WBlockAt Cat K r q B := by
  cases x with
  | content f y =>
    obtain ⟨hf, ho⟩ := h
    obtain ⟨-, B, hB, -⟩ := (occLetter_iff _ _ _ _ _).mp ho
    exact ⟨.content f B, hf, hB⟩
  | side κ c k =>
    obtain ⟨-, hkc, p', hp', kd, hkd, -⟩ := h
    exact ⟨.side κ c kd.1 kd.2, hkc, p', hp', hkd⟩

section Chains

variable {r R : Record} {fD fB kM pM pD : ℕ} {βD φD : ℕ × ℕ → ℕ × ℕ} {ND GD NB : ℕ × ℕ → Prop}
  {uD uB : ℕ × ℕ} {CED CEB : ℕ → ℕ → Prop}
  {E A B₀ H₀ J C Y Bx : CExpr P.R.signature} {cl : ℕ}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}

/-- **The chains of the diagram after a crossing added with an emitted vector** (see the head of the file). -/
theorem Record.AddShape.vacChains
    (h : Record.AddShape Cat K r R fD fB kM pM βD φD id id ND GD NB (fun _ => False) uD uB CED CEB)
    (D : VacDiskShape Cat K r R fD pM pD E A B₀ H₀ J cl)
    (X : FormRunsX Cat K r J C back fwd bBack bFwd NewM NewC)
    (hC : Record.nodeTagged Cat K r (Record.faceContent r fD) = C)
    (hYe : Record.nodeTagged Cat K R (Record.faceContent R fB) = .tensor Y Bx)
    (hYo : Record.nodeTagged Cat K r (Record.faceContent r fB) = Y)
    (hBx : ∀ q < r.program.length, ∀ B, ¬ OccAt (Cat.plusProgram r.program) Bx (Cat.flatAddr r.program q) B)
    (hJlen : (runTgt (Cat.plusProgram r.program) J 0).length = (Record.readingSlots Cat r fD).length)
    (hr : Record.WRibbonsChain Cat K r) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) (hBw : Backward r.program)
    (hpM : ∃ c o, r.program.getD pM .empty = .letter c o) (hpD : r.program.getD pD .empty = .dual pM)
    (hDl : pD < r.program.length)
    (noM : ∀ B, ¬ Record.WBlockAt Cat K r pM B) (noD : ∀ B, ¬ Record.WBlockAt Cat K r pD B)
    (hitems : ∀ x, x ∈ Record.itemNodes R ↔ x ∈ Record.itemNodes r ∨ x = pM) :
    Record.WRibbonsChain Cat K R := by
  set W := Cat.plusProgram r.program with hW
  have hMD : pM < pD := lt_of_dual_occ hBw hpD hDl
  have hMl : pM < r.program.length := hMD.trans hDl
  have hfD : fD < R.faces.length := by rw [h.len]; exact h.fD_lt
  have hfMD : Cat.flatAddr r.program pM < Cat.flatAddr r.program pD := (hFC r.program hBw pM hMl pD hDl).2.2 hMD
  have noReach : ∀ q < r.program.length, q ≠ pM → q ≠ pD → ∀ b,
      portOccs W (Cat.flatAddr r.program q) (Cat.flatAddr r.program pM, b) = [] ∧
        portOccs W (Cat.flatAddr r.program q) (Cat.flatAddr r.program pD, b) = [] := by
    intro q hq h1 h2 b
    refine ⟨hFR r.program hBw pM q hMl hq (fun h' => h1 (progReach_letter hpM h')) b,
      hFR r.program hBw pD q hDl hq (fun h' => ?_) b⟩
    rcases progReach_dual_letter hpM hpD h' with h' | h'
    · exact h2 h'
    · exact h1 h'
  have occDD : portOccs W (Cat.flatAddr r.program pD) (Cat.flatAddr r.program pD, false) = [(0, false)] := by
    rw [hW, (hFC r.program hBw pD hDl pD hDl).2.1 pM hpD, if_pos rfl, portOccs_of_lt _ (by exact hfMD),
      List.append_nil]
  have occMD : portOccs W (Cat.flatAddr r.program pM) (Cat.flatAddr r.program pD, false) = [(0, true)] := by
    rw [hW, (hFC r.program hBw pD hDl pM hMl).2.1 pM hpD, if_neg (Nat.ne_of_gt hMD), List.nil_append,
      portOccs_true_eq, portOccs_self_node]
    simp
  have occDM : ∀ b, portOccs W (Cat.flatAddr r.program pD) (Cat.flatAddr r.program pM, b) = [] :=
    fun b => portOccs_of_lt _ (by exact hfMD)
  have occMM : ∀ b, portOccs W (Cat.flatAddr r.program pM) (Cat.flatAddr r.program pM, b) = [(0, b)] := by
    intro b; cases b
    · exact portOccs_self_node _ _
    · rw [portOccs_true_eq, portOccs_self_node]; simp
  have oldNe : ∀ q, (∃ p x, Record.WOcc Cat K r q p x) → q ≠ pM ∧ q ≠ pD := by
    rintro q ⟨p, x, hx⟩
    obtain ⟨B, hB⟩ := wBlock_of_wOcc hx
    exact ⟨fun e => noM B (e ▸ hB), fun e => noD B (e ▸ hB)⟩
  refine h.chains D.content hC X D.emb D.tgt hJlen hYe hYo hr ?_ ?_ ?_ ?_ ?_
  · -- an old occurrence of the emitted vector lies in `J`
    intro q hq hold B hB
    obtain ⟨h1, h2⟩ := oldNe q hold
    exact vacAdd_occJ D.cases (D.box₀ q hq) (D.box₁ q hq) (noReach q hq h1 h2 false).1
      (noReach q hq h1 h2 false).2 B hB
  · intro q hq _ B hB
    exact vacAdd_occAtB (hBx q hq) hB
  · intro q c off rev hq hold hB
    obtain ⟨h1, h2⟩ := oldNe q hold
    obtain ⟨-, p', hp', ho⟩ := hB
    have hp'M : p' = pM := by
      rcases hp' with hc | ⟨d, hd⟩
      · exact (h.crossM p').mp hc
      · exact absurd hd (h.freshR p' d)
    subst hp'M
    rw [h.prog, (noReach q hq h1 h2 _).1] at ho
    exact List.not_mem_nil ho
  · -- the nodes without old occurrences
    intro q hq hold hshR hocc B₁ B₂ hB₁ hB₂
    have hqr : q < r.program.length := by rw [← h.prog]; exact hq
    have hpos : 0 < Record.itemLen Cat r q := by
      obtain ⟨p, x, hx⟩ := hocc
      have := wOcc_lt_itemLen hq hx
      rw [h.itemLenEq] at this; omega
    have no_old : ∀ B, ¬ Record.WBlockAt Cat K r q B := fun B hB => hold ⟨0, _, wOcc_of_wBlockAt Cat K hqr hB hpos⟩
    have shJ : ∀ B', OccAt W J (Cat.flatAddr r.program q) B' → False := by
      intro B' hJ
      by_cases hsh : Record.SharedLeaf K r q
      · exact X.sharedNoOcc q 0 _ hsh ((occLetter_iff _ _ _ _ _).mpr ⟨by rw [← itemLen_eq_qLen hqr]; exact hpos, B',
          hJ, rfl⟩)
      · exact no_old (.content fD (bBack q B')) ⟨h.fD_lt, by rw [hC]; exact X.block q hqr hsh _ hJ⟩
    -- the occurrences in the new diagram away from the emitted vector and the sides of `kM` are old
    have away : ∀ f Z, Record.WBlockAt Cat K R q (.content f Z) → f ≠ fD → False := by
      intro f Z hB hD
      obtain ⟨hf, hO⟩ := hB
      have hf' : f < r.faces.length := by rw [← h.len]; exact hf
      rw [h.plusW, h.prog] at hO
      by_cases hBf : f = fB
      · subst hBf
        rw [hYe] at hO
        exact no_old (.content _ Z) ⟨hf', by rw [hYo]; exact vacAdd_occAtB (hBx q hqr) hO⟩
      · rw [h.tag f hD hBf] at hO
        exact no_old (.content f Z) ⟨hf', hO⟩
    have awayS : ∀ κ c off rev, Record.WBlockAt Cat K R q (.side κ c off rev) → κ ≠ kM → False :=
      fun κ c off rev hB hκ => no_old _ ((h.sideBlock_iff hκ).mp hB)
    have sideM : ∀ c off rev, Record.WBlockAt Cat K R q (.side kM c off rev) →
        c < 2 ∧ (off, rev) ∈ portOccs W (Cat.flatAddr r.program q) (Cat.flatAddr r.program pM, Record.sideDual R kM c) := by
      intro c off rev hB
      obtain ⟨hkc, p', hp', ho⟩ := hB
      have hp'M : p' = pM := by
        rcases hp' with hc | ⟨d, hd⟩
        · exact (h.crossM p').mp hc
        · exact absurd hd (h.freshR p' d)
      subst hp'M
      refine ⟨?_, by rw [h.prog] at ho; exact ho⟩
      rcases hkc with ⟨-, -, hc⟩ | ⟨p'', d, hd, -⟩
      · exact hc
      · exact absurd hd (h.freshR p'' d)
    have diskE : ∀ Z, Record.WBlockAt Cat K R q (.content fD Z) → OccAt W E (Cat.flatAddr r.program q) Z := by
      intro Z hB
      have := hB.2
      rw [h.plusW, h.prog, D.content] at this
      exact this
    have cls : q = pM ∨ q = pD := by
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hc
      have nR := noReach q hqr h1 h2
      cases B₁ with
      | content f Z =>
        by_cases hD : f = fD
        · subst hD
          obtain ⟨B', hJ, -⟩ := vacAdd_occJ D.cases (D.box₀ q hqr) (D.box₁ q hqr) (nR false).1 (nR false).2 Z
            (diskE Z hB₁)
          exact shJ B' hJ
        · exact away f Z hB₁ hD
      | side κ c off rev =>
        by_cases hκ : κ = kM
        · subst hκ
          have ho := (sideM c off rev hB₁).2
          rw [(nR _).1] at ho
          exact List.not_mem_nil ho
        · exact awayS κ c off rev hB₁ hκ
    set il := leafCount A + leafCount J with hil
    rcases cls with hqM | hqD
    · -- the leaf `pM`: every occurrence is chained to the one at the identity
      have hlen1 : Record.itemLen Cat R q = 1 := by rw [hqM]; exact h.lenM
      have hw1 : (W.word (Cat.flatAddr r.program q)).length = 1 := by
        rw [← itemLen_eq_qLen hqr, ← h.itemLenEq]; exact hlen1
      have hI : Record.WBlockAt Cat K R q (.content fD ⟨il, 0, 0, true⟩) := by
        refine ⟨hfD, ?_⟩
        rw [h.plusW, h.prog, D.content]
        exact D.ident _ (0, true) (by rw [hqM, occMD]; exact List.mem_singleton_self _)
      have hnear : ∀ d, d = Record.sideDual R kM 0 → Record.WBlockAt Cat K R q (.side kM 0 0 d) := by
        intro d hd
        refine ⟨.inl ⟨pM, (h.crossM pM).mpr rfl, by omega⟩, pM, .inl ((h.crossM pM).mpr rfl), ?_⟩
        rw [h.prog, hqM, occMM, hd]; exact List.mem_singleton_self _
      have wS : ∀ c off rev p, off = 0 → p < 1 → Record.wLetter Cat R q (.side kM c off rev) p = .side kM c 0 := by
        intro c off rev p ho hp
        simp only [Record.wLetter, hlen1, ho]
        split_ifs <;> congr 1 <;> omega
      have wI : ∀ p, p < 1 → Record.wLetter Cat R q (.content fD ⟨il, 0, 0, true⟩) p = .content fD (il, 0) := by
        intro p hp
        have hw1' := hw1
        simp only [hW] at hw1'
        simp only [Record.wLetter, blockLetter, h.prog, hw1', ite_true]
        congr 2; omega
      have nearI : Record.WChainLinked Cat K R q (.content fD ⟨il, 0, 0, true⟩) (.side kM 0 0 (Record.sideDual R kM 0)) := by
        refine Relation.EqvGen.rel _ _ ⟨hI, hnear _ rfl, ?_⟩
        intro p hp
        rw [hlen1] at hp
        rw [wI p hp, wS 0 0 _ p rfl hp]
        refine ⟨hfD, (Record.readingSlots Cat r fD).length, false, ?_, ?_⟩
        · rw [h.plusW, D.content, D.tgt, List.getElem?_append_right (by simp only [List.length_map]; exact le_of_eq hJlen), List.length_map, hJlen,
            Nat.sub_self]
          rfl
        · rw [h.slotsD, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      have toI : ∀ B, Record.WBlockAt Cat K R q B →
          Record.WChainLinked Cat K R q B (.content fD ⟨il, 0, 0, true⟩) := by
        intro B hB
        cases B with
        | content f Z =>
          by_cases hD : f = fD
          · subst hD
            have hZ := diskE Z hB
            rcases D.cases _ Z hZ with ⟨B', h'⟩ | ⟨B', h'⟩ | ⟨hl, hp0, h'⟩ | ⟨hl, hp0, h'⟩ | ⟨-, h'⟩
            · exact absurd h' (D.box₀ q hqr B')
            · exact absurd h' (D.box₁ q hqr B')
            · obtain ⟨leaf, port, off, rev⟩ := Z
              simp only at hl hp0 h'
              rw [hqM, occMM, List.mem_singleton, Prod.mk.injEq] at h'
              obtain ⟨rfl, rfl⟩ := h'
              subst hl hp0
              refine Relation.EqvGen.rel _ _ ⟨hB, hI, rfl, ?_⟩
              rw [h.plusW, h.prog, D.content, hqM]
              exact D.band
            · obtain ⟨leaf, port, off, rev⟩ := Z
              simp only at hl hp0 h'
              rw [hqM, occMD, List.mem_singleton, Prod.mk.injEq] at h'
              obtain ⟨rfl, rfl⟩ := h'
              subst hl hp0
              exact Relation.EqvGen.refl _
            · exact (shJ _ h').elim
          · exact (away f Z hB hD).elim
        | side κ c off rev =>
          by_cases hκ : κ = kM
          · subst hκ
            obtain ⟨hc, ho⟩ := sideM c off rev hB
            rw [hqM, occMM, List.mem_singleton, Prod.mk.injEq] at ho
            obtain ⟨rfl, rfl⟩ := ho
            rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
            · exact Relation.EqvGen.symm _ _ nearI
            · refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
                ⟨hnear _ rfl, hB, ?_⟩)) (Relation.EqvGen.symm _ _ nearI)
              intro p hp
              rw [hlen1] at hp
              rw [wS 0 0 _ p rfl hp, wS 1 0 _ p rfl hp]
              refine ⟨rfl, .inl ⟨pM, (h.crossM pM).mpr rfl, rfl, rfl, ?_, ?_⟩⟩
              · rw [← hqM, hlen1]; omega
              · rw [← hqM, hlen1]
          · exact (awayS κ c off rev hB hκ).elim
      exact Relation.EqvGen.trans _ _ _ (toI B₁ hB₁) (Relation.EqvGen.symm _ _ (toI B₂ hB₂))
    · -- the dual `pD`: one occurrence, at the identity
      have hqM : q ≠ pM := by rw [hqD]; exact Nat.ne_of_gt hMD
      have uniq : ∀ B, Record.WBlockAt Cat K R q B → B = .content fD ⟨il, 0, 0, false⟩ := by
        intro B hB
        cases B with
        | content f Z =>
          by_cases hD : f = fD
          · subst hD
            have hZ := diskE Z hB
            rcases D.cases _ Z hZ with ⟨B', h'⟩ | ⟨B', h'⟩ | ⟨-, -, h'⟩ | ⟨hl, hp0, h'⟩ | ⟨-, h'⟩
            · exact absurd h' (D.box₀ q hqr B')
            · exact absurd h' (D.box₁ q hqr B')
            · rw [hqD, occDM] at h'; exact absurd h' List.not_mem_nil
            · obtain ⟨leaf, port, off, rev⟩ := Z
              simp only at hl hp0 h'
              rw [hqD, occDD, List.mem_singleton, Prod.mk.injEq] at h'
              obtain ⟨rfl, rfl⟩ := h'
              subst hl hp0
              rfl
            · exact (shJ _ h').elim
          · exact (away f Z hB hD).elim
        | side κ c off rev =>
          by_cases hκ : κ = kM
          · subst hκ
            have ho := (sideM c off rev hB).2
            rw [hqD, occDM] at ho
            exact absurd ho List.not_mem_nil
          · exact (awayS κ c off rev hB hκ).elim
      rw [uniq B₁ hB₁, uniq B₂ hB₂]
      exact Relation.EqvGen.refl _
  · intro q hold
    exact h.vacSharedEq hpM hitems q (oldNe q hold).1

end Chains

end SymPlGH.Paper.Section14Record
