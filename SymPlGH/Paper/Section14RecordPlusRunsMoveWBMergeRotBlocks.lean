module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsChainOcc

/-!
# Every occurrence at the bends and identities of a rotation lies on a run of a port

An occurrence of a node of nonempty string at a leaf of the identities on ports is the occurrence at one of their
runs (`idPorts_blocks`); at a leaf of the cup of ports it is chained to the occurrence at one of the runs of the target
of the cup (`cupPorts_blocks`); at a leaf of the cap of ports, to the occurrence at one of the runs of its source
(`capPorts_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

section Split

variable {Cat ws}

theorem OccAtO.of_comp {f g : CExpr P.R.signature} {o Q : ℕ} {B : OccBlock} (h : OccAtO Cat ws (.comp f g) o Q B) :
    OccAtO Cat ws f o Q B ∨ OccAtO Cat ws g (o + leafCount f) Q B := by
  obtain ⟨e, he, h1⟩ := h
  simp only [leavesFrom, List.mem_append] at he
  rcases he with he | he
  · exact .inl ⟨e, he, h1⟩
  · exact .inr ⟨e, he, h1⟩

theorem OccAtO.of_tensor {f g : CExpr P.R.signature} {o Q : ℕ} {B : OccBlock}
    (h : OccAtO Cat ws (.tensor f g) o Q B) :
    OccAtO Cat ws f o Q B ∨ OccAtO Cat ws g (o + leafCount f) Q B := by
  obtain ⟨e, he, h1⟩ := h
  simp only [leavesFrom, List.mem_append] at he
  rcases he with he | he
  · exact .inl ⟨e, he, h1⟩
  · exact .inr ⟨e, he, h1⟩

/-- **An occurrence at a leaf with one port** is the occurrence at the run of the leaf. -/
theorem OccAtO.of_leaf {d : CExpr P.R.signature} {o Q : ℕ} {B : OccBlock} {w : ℕ × Bool}
    (hl : leavesFrom d o = [(o, d)]) (hp : leafPorts (Cat.plusProgram ws) d = [(0, w)])
    (h : OccAtO Cat ws d o Q B) :
    (B.off, B.rev) ∈ portOccs (Cat.plusProgram ws) Q w ∧ B = Cat.runBlock ws Q (o, w, false) (B.off, B.rev) := by
  obtain ⟨e, he, h1, bp, hbp, h2, hk⟩ := h
  rw [hl, List.mem_singleton] at he
  subst he
  rw [hp, List.mem_singleton] at hbp
  subst hbp
  refine ⟨hk, ?_⟩
  obtain ⟨l, pt, off, rev⟩ := B
  simp only at h1 h2
  subst h1 h2
  simp [PlusCatalogue.runBlock]

end Split

variable {Cat ws}

/-- No node of nonempty string occurs in the empty port. -/
theorem portOccs_empty_nil {Q : ℕ} (hQ : 0 < ((Cat.plusProgram ws).word Q).length) (kd : ℕ × Bool) :
    kd ∉ portOccs (Cat.plusProgram ws) Q (Cat.emptyAddr ws, false) := by
  intro h
  have := portOccs_inside _ _ _ h
  rw [Cat.word_emptyAddr ws, List.length_nil] at this
  omega

/-- **An occurrence at the identities on ports** is the occurrence at one of their runs. -/
theorem idPorts_blocks {Q : ℕ} (hQ : 0 < ((Cat.plusProgram ws).word Q).length) :
    ∀ (ps : List (ℕ × Bool)) (o : ℕ) (B : OccBlock), OccAtO Cat ws (Cat.idPorts ws ps) o Q B →
      ∃ (i : ℕ) (R : PRun), (idRuns ps o)[i]? = some R ∧ (B.off, B.rev) ∈ portOccs (Cat.plusProgram ws) Q R.2.1 ∧
        B = Cat.runBlock ws Q R (B.off, B.rev)
  | [], o, B, h => by
      obtain ⟨hk, -⟩ := OccAtO.of_leaf (d := CExpr.identity (Cat.emptyAddr ws, false)) rfl rfl h
      exact absurd hk (portOccs_empty_nil hQ _)
  | [p], o, B, h => by
      obtain ⟨hk, hB⟩ := OccAtO.of_leaf (d := CExpr.identity p) rfl rfl h
      exact ⟨0, (o, p, false), rfl, hk, hB⟩
  | p :: q :: ps, o, B, h => by
      change OccAtO Cat ws (.tensor (.identity p) (Cat.idPorts ws (q :: ps))) o Q B at h
      rcases h.of_tensor with h | h
      · obtain ⟨hk, hB⟩ := OccAtO.of_leaf (d := CExpr.identity p) rfl rfl h
        exact ⟨0, (o, p, false), rfl, hk, hB⟩
      · obtain ⟨i, R, hR, hk, hB⟩ := idPorts_blocks hQ (q :: ps) _ B h
        exact ⟨i + 1, R, by simpa [idRuns, leafCount] using hR, hk, hB⟩

/-- **An occurrence at the cup of ports** is chained to the occurrence at one of the runs of its target. -/
theorem cupPorts_blocks {Q : ℕ} (hQ : 0 < ((Cat.plusProgram ws).word Q).length) :
    ∀ (ps : List (ℕ × Bool)) (o : ℕ) (B : OccBlock), OccAtO Cat ws (Cat.cupPorts ws ps) o Q B →
      ∃ (j : ℕ) (R : PRun) (kd : ℕ × Bool), (Cat.cupRuns ws ps o)[j]? = some R ∧ kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1 ∧
        ChainO Cat ws (Cat.cupPorts ws ps) o Q B (Cat.runBlock ws Q R kd)
  | [], o, B, h => by
      obtain ⟨hk, -⟩ := OccAtO.of_leaf (d := CExpr.identity (Cat.emptyAddr ws, false)) rfl rfl h
      exact absurd hk (portOccs_empty_nil hQ _)
  | [p], o, B, h => by
      obtain ⟨hk, hB⟩ := OccAtO.of_leaf (d := CExpr.cup p) rfl rfl h
      exact ⟨0, (o, p, false), (B.off, B.rev), rfl, hk, by rw [← hB]; exact Relation.EqvGen.refl _⟩
  | p :: q :: ps, o, B, h => by
      set lc := leafCount (Cat.cupPorts ws (q :: ps))
      have hl := length_cupRuns Cat ws (q :: ps) (o + 2)
      change OccAtO Cat ws (.comp (.cup p) (.tensor (.identity p) (.tensor (Cat.cupPorts ws (q :: ps))
        (.identity (p.1, !p.2))))) o Q B at h
      have h0 : (Cat.cupRuns ws (p :: q :: ps) o)[0]? = some (o + 1, p, false) := rfl
      rcases h.of_comp with h | h
      · -- the cup: one band to the identities on `p`
        obtain ⟨hk, hB⟩ := OccAtO.of_leaf (d := CExpr.cup p) rfl rfl h
        refine ⟨0, (o + 1, p, false), (B.off, B.rev), h0, hk, ?_⟩
        have hc : (Cat.runsLetters ws [(o, p, false), (o, dualP p, true)],
            Cat.runsLetters ws [(o + 1, p, false), (o + 2 + lc, dualP p, false)]) ∈
            compPairs (Cat.plusProgram ws) (Cat.cupPorts ws (p :: q :: ps)) o := by
          have e1 : Cat.runsLetters ws [(o, p, false), (o, dualP p, true)] =
              tgtL (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) p) o := by
            simp only [PlusCatalogue.runsLetters, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              PlusCatalogue.runLetters, Bool.false_eq_true, ↓reduceIte, plen_dualP, tgtL, runTgt, List.map_append,
              List.map_reverse, lettersAt_fst_lts]; rfl
          have e2 : Cat.runsLetters ws [(o + 1, p, false), (o + 2 + lc, dualP p, false)] =
              srcLs (Cat.plusProgram ws) (.tensor (.identity p) (.tensor (Cat.cupPorts ws (q :: ps))
                (.identity (p.1, !p.2)))) (o + leafCount (CExpr.cup (S := P.R.signature) p)) := by
            simp only [PlusCatalogue.runsLetters, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              PlusCatalogue.runLetters, Bool.false_eq_true, ↓reduceIte, plen_dualP, srcLs, runSrc, List.map_append,
              lettersAt_fst_lts, runSrc_cupPorts, List.nil_append, leafCount]
            rw [show (portWordAt (Cat.plusProgram ws) (p.1, !p.2)).length = Cat.plen ws p from plen_dual Cat ws p]
            rfl
          rw [e1, e2]
          simp only [PlusCatalogue.cupPorts, compPairs, List.mem_cons]
          exact Or.inl rfl
        have hports : [(o, p, false), (o, dualP p, true)].map (fun R : PRun => R.2.1) =
            [(o + 1, p, false), (o + 2 + lc, dualP p, false)].map (fun R : PRun => R.2.1) := rfl
        have s0 := stepO_of_runs Cat ws hc hports (i := 0) (by simp) hk
        simp only [List.getElem_cons_zero] at s0
        have occCup : OccAtO Cat ws (Cat.cupPorts ws (p :: q :: ps)) o Q
            (Cat.runBlock ws Q (o, p, false) (B.off, B.rev)) :=
          occAtO_run Cat ws (R := (o, p, false)) (d := CExpr.cup p)
            (by simp [PlusCatalogue.cupPorts, leavesFrom]) (by simp [leafPorts_cup]) hk
        have occA : OccAtO Cat ws (Cat.cupPorts ws (p :: q :: ps)) o Q
            (Cat.runBlock ws Q (o + 1, p, false) (B.off, B.rev)) :=
          occAtO_run Cat ws (R := (o + 1, p, false)) (d := CExpr.identity p)
            (by simp [PlusCatalogue.cupPorts, leavesFrom, leafCount]) (by simp [leafPorts_identity]) hk
        rw [hB]
        exact Relation.EqvGen.rel _ _ ⟨occCup, occA, s0⟩
      · rcases h.of_tensor with h | h
        · obtain ⟨hk, hB⟩ := OccAtO.of_leaf (d := CExpr.identity p) rfl rfl h
          rw [show leafCount (CExpr.cup (S := P.R.signature) p) = 1 from rfl] at hB
          exact ⟨0, (o + 1, p, false), (B.off, B.rev), h0, hk, by rw [← hB]; exact Relation.EqvGen.refl _⟩
        rcases h.of_tensor with h | h
        · obtain ⟨j, R, kd, hR, hk, hch⟩ := cupPorts_blocks hQ (q :: ps) (o + 2) B h
          refine ⟨j + 1, R, kd, ?_, hk, ChainO.comp_right (ChainO.tensor_right (ChainO.tensor_left hch))⟩
          have hj : j < (Cat.cupRuns ws (q :: ps) (o + 2)).length := (List.getElem?_eq_some_iff.mp hR).1
          simp only [PlusCatalogue.cupRuns, List.getElem?_cons_succ]
          rw [List.getElem?_append_left hj]; exact hR
        · obtain ⟨hk, hB⟩ := OccAtO.of_leaf (d := CExpr.identity (p.1, !p.2)) rfl rfl h
          refine ⟨(Cat.cupRuns ws (q :: ps) (o + 2)).length + 1, (o + 2 + lc, dualP p, false), (B.off, B.rev),
            ?_, hk, ?_⟩
          · simp only [PlusCatalogue.cupRuns, List.getElem?_cons_succ]
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          · rw [hB]; exact Relation.EqvGen.refl _

/-- **An occurrence at the cap of ports** is chained to the occurrence at one of the runs of its source. -/
theorem capPorts_blocks {Q : ℕ} (hQ : 0 < ((Cat.plusProgram ws).word Q).length) :
    ∀ (ps : List (ℕ × Bool)) (o : ℕ) (B : OccBlock), OccAtO Cat ws (Cat.capPorts ws ps) o Q B →
      ∃ (j : ℕ) (R : PRun) (kd : ℕ × Bool), (Cat.capRuns ws ps o)[j]? = some R ∧ kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1 ∧
        ChainO Cat ws (Cat.capPorts ws ps) o Q B (Cat.runBlock ws Q R kd)
  | [], o, B, h => by
      obtain ⟨hk, -⟩ := OccAtO.of_leaf (d := CExpr.identity (Cat.emptyAddr ws, false)) rfl rfl h
      exact absurd hk (portOccs_empty_nil hQ _)
  | [p], o, B, h => by
      obtain ⟨hk, hB⟩ := OccAtO.of_leaf (d := CExpr.cap p) rfl rfl h
      exact ⟨1, (o, p, false), (B.off, B.rev), rfl, hk, by rw [← hB]; exact Relation.EqvGen.refl _⟩
  | p :: q :: ps, o, B, h => by
      set la := leafCount (Cat.idPorts ws (dualPorts (q :: ps)))
      set lb := leafCount (Cat.idPorts ws (q :: ps))
      set A := idRuns (dualPorts (q :: ps)) o
      set Bs := idRuns (q :: ps) (o + la + 1)
      set I := Cat.capRuns ws (q :: ps) (o + (la + (1 + lb)))
      set n := (q :: ps).length with hn
      have hA : A.length = n := by simp only [A, length_idRuns, dualPorts, List.length_map, List.length_reverse, n]
      have hB' : Bs.length = n := length_idRuns _ _
      have hI : I.length = 2 * n := length_capRuns Cat ws _ _
      have hS : Cat.capRuns ws (p :: q :: ps) o = A ++ ([(o + la, dualP p, true), (o + la, p, false)] ++ Bs) := rfl
      -- the place of a run of `A ++ Bs` among the runs of the source
      have placeAB : ∀ (i : ℕ) (R : PRun), (A ++ Bs)[i]? = some R →
          ∃ j : ℕ, (Cat.capRuns ws (p :: q :: ps) o)[j]? = some R := by
        intro i R hR
        rw [hS]
        by_cases hi : i < A.length
        · exact ⟨i, by rw [List.getElem?_append_left hi] at hR ⊢; exact hR⟩
        · refine ⟨i + 2, ?_⟩
          rw [List.getElem?_append_right (by omega) ] at hR ⊢
          rw [List.getElem?_append_right (by simp; omega)]
          simp only [List.length_cons, List.length_nil]
          rw [show i + 2 - A.length - (0 + 1 + 1) = i - A.length by omega]; exact hR
      change OccAtO Cat ws (.comp (.tensor (Cat.idPorts ws (dualPorts (q :: ps))) (.tensor (.cap p)
        (Cat.idPorts ws (q :: ps)))) (Cat.capPorts ws (q :: ps))) o Q B at h
      rcases h.of_comp with h | h
      · rcases h.of_tensor with h | h
        · obtain ⟨i, R, hR, hk, hBe⟩ := idPorts_blocks hQ _ o B h
          obtain ⟨j, hj⟩ := placeAB i R (by rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hR).1)]; exact hR)
          exact ⟨j, R, (B.off, B.rev), hj, hk, by rw [← hBe]; exact Relation.EqvGen.refl _⟩
        rcases h.of_tensor with h | h
        · obtain ⟨hk, hBe⟩ := OccAtO.of_leaf (d := CExpr.cap p) rfl rfl h
          refine ⟨A.length + 1, (o + la, p, false), (B.off, B.rev), ?_, hk, by rw [← hBe]; exact Relation.EqvGen.refl _⟩
          rw [hS, List.getElem?_append_right (by omega)]; simp
        · obtain ⟨i, R, hR, hk, hBe⟩ := idPorts_blocks hQ _ _ B h
          have hiB : i < Bs.length := (List.getElem?_eq_some_iff.mp hR).1
          refine ⟨A.length + 2 + i, R, (B.off, B.rev), ?_, hk, by rw [← hBe]; exact Relation.EqvGen.refl _⟩
          rw [hS, List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
          simp only [List.length_cons, List.length_nil]
          rw [show A.length + 2 + i - A.length - (0 + 1 + 1) = i by omega]; exact hR
      · -- the inner cap: chained to a run of its source, one band to a run of `A ++ Bs`
        obtain ⟨j, R, kd, hR, hk, hch⟩ := capPorts_blocks hQ (q :: ps) _ B h
        have hc : (Cat.runsLetters ws (A ++ Bs), Cat.runsLetters ws I) ∈
            compPairs (Cat.plusProgram ws) (Cat.capPorts ws (p :: q :: ps)) o := by
          have e1 : Cat.runsLetters ws (A ++ Bs) = tgtL (Cat.plusProgram ws)
              (.tensor (Cat.idPorts ws (dualPorts (q :: ps))) (.tensor (CExpr.cap p) (Cat.idPorts ws (q :: ps)))) o := by
            rw [tgtL_capFirst, tgtL_idPorts_runs, tgtL_idPorts_runs]
            simp only [PlusCatalogue.runsLetters, List.flatMap_append, A, Bs]; rfl
          have e2 : Cat.runsLetters ws I = srcLs (Cat.plusProgram ws) (Cat.capPorts ws (q :: ps))
              (o + leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts (q :: ps)))
                (.tensor (CExpr.cap (S := P.R.signature) p) (Cat.idPorts ws (q :: ps))))) := by
            rw [srcLs_capPorts_runs]; rfl
          rw [e1, e2]
          simp only [PlusCatalogue.capPorts, compPairs, List.mem_cons]
          exact Or.inl rfl
        have hpAB : (A ++ Bs).map (fun R : PRun => R.2.1) = dualPorts (q :: ps) ++ (q :: ps) := by
          rw [List.map_append, idRuns_ports, idRuns_ports]
        have hports : (A ++ Bs).map (fun R : PRun => R.2.1) = I.map (fun R : PRun => R.2.1) := by
          rw [hpAB, capRuns_ports]
        have hjI : j < I.length := (List.getElem?_eq_some_iff.mp hR).1
        have hjAB : j < (A ++ Bs).length := by simp only [List.length_append]; omega
        have hRj : I[j] = R := (List.getElem?_eq_some_iff.mp hR).2
        have pa : (A ++ Bs)[j].2.1 = R.2.1 := by
          have e1 := runs_port (capRuns_ports Cat ws (q :: ps) _) hR
          have e2 := runs_port hpAB (List.getElem?_eq_getElem hjAB)
          rw [e1] at e2; exact (Option.some.inj e2).symm
        have st := stepO_of_runs Cat ws hc hports hjAB (by rw [pa]; exact hk)
        have rlAB : RunLeaf Cat ws (Cat.capPorts ws (p :: q :: ps)) o (A ++ Bs)[j] := by
          rcases List.mem_append.mp (List.getElem_mem hjAB) with hm | hm
          · exact RunLeaf.comp_left (RunLeaf.tensor_left (runLeaf_idRuns Cat ws _ _ hm))
          · exact RunLeaf.comp_left (RunLeaf.tensor_right (RunLeaf.tensor_right (runLeaf_idRuns Cat ws _ _ hm)))
        have rlI : RunLeaf Cat ws (Cat.capPorts ws (p :: q :: ps)) o R :=
          RunLeaf.comp_right (runLeaf_capRuns Cat ws _ _ (by rw [← hRj]; exact List.getElem_mem hjI))
        have o1 := rlAB.occ Cat ws (by rw [pa]; exact hk)
        have o2 := rlI.occ Cat ws hk
        obtain ⟨j', hj'⟩ := placeAB j _ (List.getElem?_eq_getElem hjAB)
        refine ⟨j', (A ++ Bs)[j], kd, hj', by rw [pa]; exact hk, ?_⟩
        have hstep : ChainO Cat ws (Cat.capPorts ws (p :: q :: ps)) o Q (Cat.runBlock ws Q (A ++ Bs)[j] kd)
            (Cat.runBlock ws Q R kd) := by
          rw [← hRj] at o2 ⊢
          exact Relation.EqvGen.rel _ _ ⟨o1, o2, st⟩
        exact (ChainO.comp_right hch).trans _ _ _ (Relation.EqvGen.symm _ _ hstep)

end SymPlGH.Paper.Section14Record
