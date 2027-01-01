module

public import SymPlGH.Hardness.Sorted.ThreadRun

/-!
# Thread: rows, ties and column classes along the run

Theorem 29.2. Besides `ThreadRun.WInv` the run
keeps:

* one row vertex per row index (`rowInj`);
* the column ties join two column parts of one class (`tieCol`), and the
  parts of one class are connected by column ties (`tieConn`);
* every class has a part (`colUsed`);
* the block ties: the tie of `ρ_k` (`tieD k`, at `ρ_k`, row `base + k`) ends
  at the hub of stage `k + 1` (row `(ts (k+1)).1`), and these are all block
  ties (`tieAll`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.ThreadExtra

open SymPlGH.Join SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
  SymPlGH.Hardness.Sorted.ThreadMap SymPlGH.Hardness.Sorted.ThreadWalk
  SymPlGH.Hardness.Sorted.ThreadParts SymPlGH.Hardness.Sorted.ThreadRun

variable {D : Type} [Fintype D] [DecidableEq D] {β : Type} [DecidableEq β] {ι κ : Type}

/-- Two vertex labels joined by a column tie. -/
def TieAdj (T : PermutationSystem D) (isK row : D → Bool) (vc : D → ℕ) (n n' : ℕ) : Prop :=
  ∃ z, isK z = false ∧ row z = false ∧ vc z = n ∧ vc (T.right z) = n'

/-- **Rows, ties and classes** along the run. -/
structure XInv (base : ℕ) (T : PermutationSystem D) (row : D → Bool) (vc : D → ℕ)
    (isK : D → Bool) (rowIdx : D → ℕ) (VL : List (D × Thread.Part ι κ)) (m : ℕ)
    (ts : ℕ → Thread.Edge) (tieD : ℕ → D) : Prop where
  rowInj : ∀ z z', row z = true → row z' = true → rowIdx z = rowIdx z' → vc z = vc z'
  tieCol : ∀ z, isK z = false → row z = false → ∃ q ∈ VL, ∃ q' ∈ VL, vc q.1 = vc z ∧
    vc q'.1 = vc (T.right z) ∧ partCol q.2 = partCol q'.2
  tieConn : ∀ q ∈ VL, ∀ q' ∈ VL, partCol q.2 = partCol q'.2 →
    Relation.EqvGen (TieAdj T isK row vc) (vc q.1) (vc q'.1)
  colUsed : ∀ c : κ, ∃ q ∈ VL, partCol q.2 = c
  tie_spec : ∀ k < m, isK (tieD k) = false ∧ row (tieD k) = true ∧ rowIdx (tieD k) = base + k ∧
    rowIdx (T.right (tieD k)) = (ts (k + 1)).1
  tieAll : ∀ z, isK z = false → row z = true → ∃ k < m, z = tieD k ∨ z = T.right (tieD k)

variable {base r0 rEnd : ℕ} {T : PermutationSystem D} {row : D → Bool} {o : D → β} {vc : D → ℕ}
  {nx : ℕ} {isK sg : D → Bool} {rowIdx : D → ℕ} {VL : List (D × Thread.Part ι κ)} {bm : Option D}
  {d w : D} {R : List D} {m : ℕ} {Hist : ℕ → List (Thread.Part ι κ)} {fs ts : ℕ → Thread.Edge}
  {tieD : ℕ → D}

/-- **A stage** keeps rows, ties and classes. -/
theorem XInv.stage (W : WInv base r0 rEnd T row o vc nx isK sg rowIdx VL bm d (w :: R) m Hist fs ts)
    (X : XInv base T row vc isK rowIdx VL m ts tieD) (hft : fOf T d ≠ tOf T d)
    {VL' : List ((D ⊕ (Fin 6 × Bool)) × Thread.Part ι κ)} {l₁ l₂ : List (D × Thread.Part ι κ)}
    {q : D × Thread.Part ι κ} {p' pL : Thread.Part ι κ} (hVL : VL = l₁ ++ q :: l₂)
    (hvq : vc q.1 = vc (tOf T d)) (hc' : partCol p' = partCol q.2) (hc_l : partCol pL = partCol q.2)
    (hVL' : VL' = (nd 5 false, p') :: (.inl (tOf T d), pL) :: (l₁ ++ l₂).map fun q => (.inl q.1, q.2)) :
    XInv base (stage T d bm) (newRow row) (newVc T d bm vc nx) (newK isK)
      (newRowIdx d rowIdx (base + m) (base + m + 1)) VL' (m + 1)
      (fun k => if k ≤ m then ts k else edgeOf T rowIdx sg (tOf T d))
      (fun k => if k < m then .inl (tieD k) else nd 3 true) := by
  have I := W.inv
  have P := W.parts
  have h := I.stage_hyp hft
  have hrd : row d = true := I.rowL d (by simp)
  have hvt : vc (fOf T d) = vc (tOf T d) := (P.hvc _ _).mp (sameCycle_fOf T d)
  have hσd : rowIdx (T.left d) = rowIdx d := W.rconst d hrd
  have htd : (edgeOf T rowIdx sg (tOf T d)).1 = rowIdx d := by
    simp only [edgeOf, tOf]; rw [I.inv]; exact hσd
  -- old darts off `f, t` keep their labels
  have nvOff : ∀ z, vc z ≠ vc (tOf T d) → newVc T d bm vc nx (.inl z) = vc z :=
    fun z hz => newVc_inl_of_ne P.hvc hz
  have nvNK : ∀ z, isK z = false → newVc T d bm vc nx (.inl z) = vc z := by
    intro z hz
    have h1 : z ≠ fOf T d := fun e => by rw [e, P.f_K I] at hz; exact Bool.noConfusion hz
    have h2 : z ≠ tOf T d := fun e => by rw [e, P.t_K] at hz; exact Bool.noConfusion hz
    simp [newVc, h1, h2]
  have hdist : ∀ x ∈ l₁ ++ l₂, vc x.1 ≠ vc q.1 := by
    have hp := P.repDist
    rw [hVL, List.pairwise_append, List.pairwise_cons] at hp
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hp.2.2 x hx q (by simp)
    · exact fun e => hp.2.1.1 x hx e.symm
  have hmemVL : ∀ x ∈ VL, x = q ∨ x ∈ l₁ ++ l₂ := by
    intro x hx; rw [hVL] at hx
    simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
  -- each old entry has a new entry with its label and class
  have up : ∀ x ∈ VL, ∃ x' ∈ VL', newVc T d bm vc nx x'.1 = vc x.1 ∧ partCol x'.2 = partCol x.2 := by
    intro x hx
    rcases hmemVL x hx with rfl | hx'
    · exact ⟨(nd 5 false, p'), by rw [hVL']; simp, by simp [newVc, hvq], hc'⟩
    · have hmem : ((.inl x.1, x.2) : (D ⊕ (Fin 6 × Bool)) × Thread.Part ι κ) ∈ VL' := by
        rw [hVL']
        simp only [List.mem_cons, List.mem_map]
        exact .inr (.inr ⟨x, hx', rfl⟩)
      exact ⟨(.inl x.1, x.2), hmem, nvOff _ (fun e => hdist x hx' (e.trans hvq.symm)), rfl⟩
  -- column ties lift
  have liftAdj : ∀ n n', TieAdj T isK row vc n n' →
      TieAdj (ThreadMap.stage T d bm) (newK isK) (newRow row) (newVc T d bm vc nx) n n' := by
    rintro n n' ⟨z, hk, hr, rfl, rfl⟩
    refine ⟨.inl z, hk, hr, nvNK z hk, ?_⟩
    rw [st_right_stage, withNew_right_inl, nvNK _ (by rw [P.kR]; exact hk)]
  have liftEqv : ∀ n n', Relation.EqvGen (TieAdj T isK row vc) n n' →
      Relation.EqvGen (TieAdj (ThreadMap.stage T d bm) (newK isK) (newRow row) (newVc T d bm vc nx)) n n' :=
    fun n n' e => Relation.EqvGen.mono liftAdj n n' e
  have jAdj : TieAdj (ThreadMap.stage T d bm) (newK isK) (newRow row) (newVc T d bm vc nx) nx (vc (tOf T d)) :=
    ⟨nd 0 true, by simp [newK], by simp [newRow], by simp [newVc],
      by rw [st_right_stage, withNew_right_inr]; simp [newVc]⟩
  have down : ∀ x' ∈ VL', ∃ x ∈ VL, partCol x.2 = partCol x'.2 ∧
      Relation.EqvGen (TieAdj (ThreadMap.stage T d bm) (newK isK) (newRow row) (newVc T d bm vc nx))
        (newVc T d bm vc nx x'.1) (vc x.1) := by
    intro x' hx'
    rw [hVL'] at hx'
    simp only [List.mem_cons, List.mem_map] at hx'
    have hq : q ∈ VL := by rw [hVL]; simp
    rcases hx' with rfl | rfl | ⟨y, hy, rfl⟩
    · refine ⟨q, hq, hc'.symm, ?_⟩
      simp only [newVc, hvq]; simp; exact Relation.EqvGen.refl _
    · refine ⟨q, hq, hc_l.symm, ?_⟩
      simp only [newVc]; simp; rw [hvq]; exact Relation.EqvGen.rel _ _ jAdj
    · refine ⟨y, by rw [hVL]; simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto, rfl, ?_⟩
      rw [nvOff _ (fun e => hdist y hy (e.trans hvq.symm))]; exact Relation.EqvGen.refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- one row vertex per index
    have hrowv : ∀ a b, vc a = vc b → row a = row b := fun a b e =>
      ThreadWalk.row_of_sameCycle I.hrow ((P.hvc a b).mpr e)
    have nvRow : ∀ z, row z = true → newVc T d bm vc nx (.inl z) = vc z := by
      intro z hz
      refine nvOff z fun e => ?_
      have := hrowv _ _ e
      rw [hz, I.row_t] at this
      exact Bool.noConfusion this
    have cls : ∀ z', newRow row z' = true →
        (newRowIdx d rowIdx (base + m) (base + m + 1) z' = base + m + 1 ∧
          newVc T d bm vc nx z' = nx + 2) ∨
        (newRowIdx d rowIdx (base + m) (base + m + 1) z' = base + m ∧
          newVc T d bm vc nx z' = newVc T d bm vc nx (nd 1 true)) ∨
        (∃ z, row z = true ∧ rowIdx z ≠ base + m ∧ rowIdx z ≤ base + m ∧
          newRowIdx d rowIdx (base + m) (base + m + 1) z' = rowIdx z ∧
          newVc T d bm vc nx z' = vc z) := by
      rintro (z | ⟨i, s⟩) hr
      · simp only [newRow, Sum.elim_inl] at hr
        have hb := W.rbound z hr
        by_cases hzm : rowIdx z = base + m
        · right; left
          refine ⟨by simp [newRowIdx, hzm], ?_⟩
          rw [nvRow z hr]
          cases hbm : bm with
          | none => have := (W.first hbm).1; omega
          | some b0 =>
            have ⟨e1, _⟩ := W.thread b0 hbm
            have e2 : newVc T d (some b0) vc nx (nd 1 true) = vc b0 := by simp [newVc]
            rw [e2]
            exact X.rowInj z b0 hr (I.last b0 hbm).2.1 (hzm.trans e1.symm)
        · right; right
          exact ⟨z, hr, hzm, by omega, by simp [newRowIdx], nvRow z hr⟩
      · fin_cases i <;> cases s <;> simp [newRow] at hr
        · right; left; exact ⟨by simp [newRowIdx], by simp [newVc]⟩
        · right; left; exact ⟨by simp [newRowIdx], by simp [newVc]⟩
        · right; right
          have hd := W.rbound d hrd
          have hne : rowIdx d ≠ base + m := by
            intro e
            rcases Nat.eq_zero_or_pos m with h0 | h0
            · subst h0
              cases hbm : bm with
              | none => have := (W.first hbm).2; have := W.r0b; omega
              | some b0 => have := (W.thread b0 hbm).2; omega
            · have := W.hubd h0; omega
          refine ⟨d, hrd, hne, by omega, by simp [newRowIdx], by simp [newVc]⟩
        · right; left; exact ⟨by simp [newRowIdx], by simp [newVc]⟩
        · left; exact ⟨by simp [newRowIdx], by simp [newVc]⟩
        · left; exact ⟨by simp [newRowIdx], by simp [newVc]⟩
    intro z z' hr hr' hi
    rcases cls z hr with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨y, hy, ym, yb, a1, a2⟩ <;>
    rcases cls z' hr' with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨y', hy', ym', yb', b1, b2⟩
    · rw [a2, b2]
    · omega
    · omega
    · omega
    · rw [a2, b2]
    · omega
    · omega
    · omega
    · rw [a2, b2]; exact X.rowInj y y' hy hy' (by omega)
  · -- column ties
    rintro (z | ⟨i, s⟩) hk hr
    · simp only [newK, newRow, Sum.elim_inl] at hk hr
      obtain ⟨x, hx, y, hy, e1, e2, e3⟩ := X.tieCol z hk hr
      obtain ⟨x', hx', f1, f2⟩ := up x hx
      obtain ⟨y', hy', g1, g2⟩ := up y hy
      refine ⟨x', hx', y', hy', ?_, ?_, by rw [f2, g2, e3]⟩
      · rw [f1, nvNK z hk, e1]
      · rw [g1, st_right_stage, withNew_right_inl, nvNK _ (by rw [P.kR]; exact hk), e2]
    · fin_cases i <;> cases s <;> simp [newK, newRow] at hk hr
      · refine ⟨(nd 5 false, p'), by rw [hVL']; simp, (.inl (tOf T d), pL), by rw [hVL']; simp,
          by simp [newVc], ?_, by rw [hc', hc_l]⟩
        rw [st_right_stage, withNew_right_inr]; simp [newVc]
      · refine ⟨(.inl (tOf T d), pL), by rw [hVL']; simp, (nd 5 false, p'), by rw [hVL']; simp,
          by simp [newVc], ?_, by rw [hc', hc_l]⟩
        rw [st_right_stage, withNew_right_inr]; simp [newVc]
  · -- classes connected
    intro x' hx' y' hy' hc
    obtain ⟨x, hx, ex, px⟩ := down x' hx'
    obtain ⟨y, hy, ey, py⟩ := down y' hy'
    exact (px.trans _ _ _ (liftEqv _ _ (X.tieConn x hx y hy (by rw [ex, ey, hc])))).trans _ _ _ py.symm
  · intro c
    obtain ⟨x, hx, e⟩ := X.colUsed c
    obtain ⟨x', hx', _, e'⟩ := up x hx
    exact ⟨x', hx', e'.trans e⟩
  · intro k hk
    by_cases hkm : k < m
    · obtain ⟨a1, a2, a3, a4⟩ := X.tie_spec k hkm
      simp only [hkm, ite_true, show k + 1 ≤ m by omega]
      refine ⟨a1, a2, by simp [newRowIdx, a3], ?_⟩
      rw [st_right_stage, withNew_right_inl]; simp [newRowIdx, a4]
    · have : k = m := by omega
      subst this
      simp only [lt_irrefl, ite_false, show ¬ (k + 1 ≤ k) by omega]
      refine ⟨by simp [newK], by simp [newRow], by simp [newRowIdx], ?_⟩
      rw [st_right_stage, withNew_right_inr, htd]; simp [newRowIdx]
  · rintro (z | ⟨i, s⟩) hk hr
    · simp only [newK, newRow, Sum.elim_inl] at hk hr
      obtain ⟨k, hk', e⟩ := X.tieAll z hk hr
      refine ⟨k, by omega, ?_⟩
      simp only [hk', ite_true, st_right_stage, withNew_right_inl]
      rcases e with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · fin_cases i <;> cases s <;> simp [newK, newRow] at hk hr
      · refine ⟨m, by omega, .inr ?_⟩
        simp only [lt_irrefl, ite_false, st_right_stage, withNew_right_inr]; rfl
      · exact ⟨m, by omega, .inl (by simp)⟩

end SymPlGH.Hardness.Sorted.ThreadExtra
