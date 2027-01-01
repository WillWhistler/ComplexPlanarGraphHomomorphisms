module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChainLengths
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSub
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords

/-!
# A chain of placed cups on a renamed expression, traced (Lemma 14.39(d))

For a chain of placed cups on cut items over an expression `X` renamed into a larger program, whose target has the
letters of the ports of the cut items, the letters of the chain trace back to letters of `X` or to the first letters
of the cups (`chainR_letter`), its joins trace to equal letters or are joins of `X` (`chainR_joins`), every letter
lies on the run of its trace (`chainR_linked`), the joins of `X` stay joins (`chainR_oldJoin`), and its target,
traced, is the target of `X` with the first letters of the cups and the same letters reversed inserted at the cut
(`chainR_tgt`); the first letters of the cups are distinct (`cupFwdR_nodup`) and as many as the letters of the ports of
the pieces (`chainR_cfLen`), and the markers of `X` trace to themselves (`chainR_marker`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem cupFwdR_lt (x : CExpr P.R.signature) : ∀ ts : List CupData,
    ∀ q ∈ Cat.cupFwdR ws (Cat.plusProgram ws) x ts, q.1 < leafCount (Cat.cupChainR ws x ts)
  | [], q, hq => by simp [cupFwdR] at hq
  | s :: ts, q, hq => by
    simp only [cupFwdR, List.mem_append, List.mem_map, List.mem_range] at hq
    have hle : leafCount (Cat.cupChainR ws x ts) + leafCount (Cat.idPorts ws s.1) + 1 ≤
        leafCount (Cat.cupChainR ws x (s :: ts)) := by
      simp only [cupChainR, cupStepM, leafCount]; omega
    rcases hq with hq | ⟨i, -, rfl⟩
    · have := cupFwdR_lt x ts q hq
      have h2 : leafCount (Cat.cupChainR ws x ts) ≤ leafCount (Cat.cupChainR ws x (s :: ts)) := by
        simp only [cupChainR, leafCount]; omega
      omega
    · simp only; omega

/-- **The first letters of the cups of a chain are distinct.** -/
theorem cupFwdR_nodup (x : CExpr P.R.signature) : ∀ ts : List CupData,
    (Cat.cupFwdR ws (Cat.plusProgram ws) x ts).Nodup
  | [] => by simp [cupFwdR]
  | s :: ts => by
    simp only [cupFwdR]
    refine List.nodup_append.mpr ⟨cupFwdR_nodup x ts, ?_, ?_⟩
    · refine List.Nodup.map (fun i j h => by simpa using h) List.nodup_range
    · intro a ha b hb e
      subst e
      have h1 := cupFwdR_lt x ts a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
      simp only at h1
      omega

variable {A : WordProgram} {σ : ℕ → ℕ} (hR : ProgRename A (Cat.plusProgram ws) σ) (X : CExpr P.R.signature)
  (s : List Item × List Item) (pn : List ℕ)
  (hx : (runTgt A X 0).length = Cat.pLen ws (Cat.ports ws (s.1 ++ s.2)))
include hR

theorem chainR_hx (hx : (runTgt A X 0).length = Cat.pLen ws (Cat.ports ws (s.1 ++ s.2))) :
    (runTgt (Cat.plusProgram ws) (renameP σ X) 0).length = Cat.pLen ws (Cat.ports ws (s.1 ++ s.2)) := by
  rw [runTgt_progRename hR]; exact hx

include hx

/-- **The letters of the chain trace back to letters of `X` or to the first letters of the cups.** -/
theorem chainR_letter (y : ℕ × ℕ)
    (hy : RunLetter (Cat.plusProgram ws) (Cat.chainE ws (renameP σ X) (Cat.cupDatas ws s pn pn.length)) y) :
    (∃ z, Cat.traceR ws (Cat.plusProgram ws) (renameP σ X) (Cat.cupDatas ws s pn pn.length).reverse y = .inl z ∧
        RunLetter A X z) ∨
      (∃ q, Cat.traceR ws (Cat.plusProgram ws) (renameP σ X) (Cat.cupDatas ws s pn pn.length).reverse y = .inr q ∧
        q ∈ Cat.cupFwdR ws (Cat.plusProgram ws) (renameP σ X) (Cat.cupDatas ws s pn pn.length).reverse) := by
  rw [chainE_eq_cupChainR] at hy
  rcases traceR_letter (renameP σ X) _ (fun s' ts' h => (cupDatas_lengths _ s pn (chainR_hx hR X s hx) s' ts' h).2)
    y hy with ⟨z, hz, hl⟩ | h
  · exact Or.inl ⟨z, hz, (runLetter_progRename hR X z).mp hl⟩
  · exact Or.inr h

omit hx in
/-- **The joins of the chain trace to equal letters, or are joins of `X`.** -/
theorem chainR_joins (a b : ℕ × ℕ) (φ : Bool)
    (h : RunJoins (Cat.plusProgram ws) (Cat.chainE ws (renameP σ X) (Cat.cupDatas ws s pn pn.length)) 0 a b φ) :
    Cat.traceR ws (Cat.plusProgram ws) (renameP σ X) (Cat.cupDatas ws s pn pn.length).reverse a =
        Cat.traceR ws (Cat.plusProgram ws) (renameP σ X) (Cat.cupDatas ws s pn pn.length).reverse b ∨
      (RunJoins A X 0 a b φ ∧
        Cat.traceR ws (Cat.plusProgram ws) (renameP σ X) (Cat.cupDatas ws s pn pn.length).reverse a = .inl a ∧
        Cat.traceR ws (Cat.plusProgram ws) (renameP σ X) (Cat.cupDatas ws s pn pn.length).reverse b = .inl b) := by
  rcases runJoins_chainE_traced (renameP σ X) _ h with h1 | ⟨h1, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨(runJoins_progRename hR X 0 a b φ).mp h1, h2, h3⟩

omit hR hx in
/-- **Every letter of the chain lies on the run of its trace.** -/
theorem chainR_linked (x : CExpr P.R.signature) (ss : List CupData) (y : ℕ × ℕ) :
    RunLinked (Cat.plusProgram ws) (Cat.chainE ws x ss) y
      (Sum.elim id id (Cat.traceR ws (Cat.plusProgram ws) x ss.reverse y)) := by
  unfold RunLinked
  rw [chainE_eq_cupChainR]
  exact traceR_linked _ x ss.reverse y

omit hx in
/-- **The joins of `X` stay joins of the chain.** -/
theorem chainR_oldJoin (a b : ℕ × ℕ) (φ : Bool) (h : RunJoins A X 0 a b φ) :
    RunJoins (Cat.plusProgram ws) (Cat.chainE ws (renameP σ X) (Cat.cupDatas ws s pn pn.length)) 0 a b φ :=
  (runJoins_chainE _ (renameP σ X) _ a b φ).mpr (Or.inl ((runJoins_progRename hR X 0 a b φ).mpr h))

/-- **The target of the chain, traced.** -/
theorem chainR_tgt :
    (runTgt (Cat.plusProgram ws) (Cat.chainE ws (renameP σ X) (Cat.cupDatas ws s pn pn.length)) 0).map
        (fun vb => Cat.traceR ws (Cat.plusProgram ws) (renameP σ X) (Cat.cupDatas ws s pn pn.length).reverse vb.1) =
      insL (Cat.pLen ws (Cat.ports ws s.1))
        ((Cat.cupFwdR ws (Cat.plusProgram ws) (renameP σ X) (Cat.cupDatas ws s pn pn.length).reverse).map .inr ++
          (Cat.cupFwdR ws (Cat.plusProgram ws) (renameP σ X) (Cat.cupDatas ws s pn pn.length).reverse).reverse.map
            .inr)
        ((runTgt A X 0).map fun vb => .inl vb.1) := by
  have hx' := chainR_hx hR X s hx
  have hA : Cat.pLen ws (Cat.ports ws s.1) ≤ (runTgt (Cat.plusProgram ws) (renameP σ X) 0).length := by
    rw [hx', ports_append_, pLen_append_]; omega
  rw [chainE_eq_cupChainR, traceR_runTgt_chain (renameP σ X) _ hA _
    (fun s' ts' h => cupDatas_lengths _ s pn hx' s' ts' h), runTgt_progRename hR]
  unfold insL
  rw [List.map_take, List.map_drop]
  simp only [List.append_assoc]

omit hR hx in
/-- **The first letters of the cups are as many as the letters of the ports of the pieces.** -/
theorem chainR_cfLen (x : CExpr P.R.signature) :
    (Cat.cupFwdR ws (Cat.plusProgram ws) x (Cat.cupDatas ws s pn pn.length).reverse).length =
      Cat.pLen ws (Cat.ports ws (fwdItems pn)) := by
  rw [length_cupFwdR_cupDatas x s pn pn.length le_rfl, List.take_length]

omit hx in
/-- **The markers of `X` trace to themselves.** -/
theorem chainR_marker (ts : List CupData) (e : ℕ × ℕ × (ℕ × Bool)) (he : e ∈ markers X) :
    Cat.traceR ws (Cat.plusProgram ws) (renameP σ X) ts (e.1, 0) = .inl (e.1, 0) :=
  traceR_old _ (renameP σ X) ts (e.1, 0) (by rw [leafCount_renameP]; exact markers_lt he)

end PlusCatalogue

end SymPlGH.Paper.Section14Record
