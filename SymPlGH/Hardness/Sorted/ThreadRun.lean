module

public import SymPlGH.Hardness.Sorted.ThreadParts

/-!
# Thread: the run of the walk with its history

Theorem 29.2. The walk carries, besides the map and its
future (`ThreadWalk.Inv`) and the column parts (`ThreadParts.PInv`), the row
indices (old rows below `base`, the thread row `ρ_m` at `base + m`) and the
networks of the stages done so far: `Hist k` after `k` stages, the stage
`k + 1` a `Thread.Step` at the corner `(fs (k+1), ts (k+1))` with the rows
`base + k`, `base + k + 1`. A stage lands on the row of its `f`; a pass keeps
the row (`fsd`), so the hub of each stage is the row of the previous `f`.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.ThreadRun

open SymPlGH.Join SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
  SymPlGH.Hardness.Sorted.ThreadMap SymPlGH.Hardness.Sorted.ThreadWalk
  SymPlGH.Hardness.Sorted.ThreadParts

variable {D : Type} [Fintype D] [DecidableEq D] {β : Type} [DecidableEq β] {ι κ : Type}

/-- **The invariant of the run** after `m` stages. -/
structure WInv (base r0 rEnd : ℕ) (T : PermutationSystem D) (row : D → Bool) (o : D → β)
    (vc : D → ℕ) (nx : ℕ) (isK sg : D → Bool) (rowIdx : D → ℕ) (VL : List (D × Thread.Part ι κ))
    (bm : Option D) (d : D) (R : List D) (m : ℕ) (Hist : ℕ → List (Thread.Part ι κ))
    (fs ts : ℕ → Thread.Edge) : Prop where
  inv : Inv T row o bm d R
  parts : PInv T row o vc nx isK sg rowIdx VL d R
  rconst : ∀ z, row z = true → rowIdx (T.left z) = rowIdx z
  rbound : ∀ z, row z = true → rowIdx z < base ∨ (1 ≤ m ∧ rowIdx z ≤ base + m)
  thread : ∀ b0, bm = some b0 → rowIdx b0 = base + m ∧ 1 ≤ m
  first : bm = none → m = 0 ∧ rowIdx d = r0
  hubd : 1 ≤ m → rowIdx d < base + m
  fsd : 1 ≤ m → (fs m).1 = rowIdx d
  lastRow : rowIdx ((d :: R).getLast (List.cons_ne_nil _ _)) = rEnd
  steps : ∀ k < m, Thread.Step (Hist k) (Hist (k + 1)) (fs (k + 1)) (ts (k + 1)) (base + k)
    (base + k + 1)
  cur : Hist m = VL.map Prod.snd
  hubs : ∀ k, 1 ≤ k → k < m → (ts (k + 1)).1 = (fs k).1
  tsb : ∀ k < m, (ts (k + 1)).1 < base + k ∧ (k = 0 → (ts 1).1 = r0)
  r0b : r0 < base

variable {base r0 rEnd : ℕ} {T : PermutationSystem D} {row : D → Bool} {o : D → β} {vc : D → ℕ}
  {nx : ℕ} {isK sg : D → Bool} {rowIdx : D → ℕ} {VL : List (D × Thread.Part ι κ)} {bm : Option D}
  {d w : D} {R : List D} {m : ℕ} {Hist : ℕ → List (Thread.Part ι κ)} {fs ts : ℕ → Thread.Edge}

/-- **A pass** keeps the run invariant. -/
theorem WInv.pass (W : WInv base r0 rEnd T row o vc nx isK sg rowIdx VL bm d (w :: R) m Hist fs ts)
    (hp : T.left (tOf T d) = tOf T d) :
    WInv base r0 rEnd T row o vc nx isK sg rowIdx VL bm w R m Hist fs ts ∧
      ThreadWalk.weight T o (w :: R) < ThreadWalk.weight T o (d :: w :: R) := by
  obtain ⟨I', hlt⟩ := pass_step W.inv hp
  have hw : w = T.left d := by
    have h1 : w = T.right (fOf T d) := trans_eq W.inv.inv (W.inv.chain (d, w) (by simp))
    have h2 : fOf T d = tOf T d := by
      simp only [fOf]; rw [Equiv.symm_apply_eq]; exact hp.symm
    rw [h1, h2]; exact W.inv.inv _
  have hrw : rowIdx w = rowIdx d := by rw [hw]; exact W.rconst d (W.inv.rowL d (by simp))
  refine ⟨⟨I', W.parts.pass, W.rconst, W.rbound, W.thread, fun h => ?_, fun h => ?_, fun h => ?_,
    ?_, W.steps, W.cur, W.hubs, W.tsb, W.r0b⟩, hlt⟩
  · obtain ⟨h1, h2⟩ := W.first h; exact ⟨h1, hrw.trans h2⟩
  · rw [hrw]; exact W.hubd h
  · rw [hrw]; exact W.fsd h
  · rw [← List.getLast_cons (a := d) (List.cons_ne_nil w R)]; exact W.lastRow

/-- The last entry of an expanded list is the image of the last entry of the original list. -/
theorem getLast?_expandAll {γ δ : Type} (emb : γ → δ) (ins : γ → List δ) (w : γ) (R : List γ) :
    (expandAll emb ins (w :: R)).getLast? = some (emb ((w :: R).getLast (List.cons_ne_nil _ _))) := by
  induction R generalizing w with
  | nil => simp [expandAll]
  | cons w' R ih =>
    rw [expandAll_cons_cons]
    obtain ⟨r', hr'⟩ := expandAll_cons emb ins w' R
    have := ih w'
    rw [hr'] at this ⊢
    simp only [List.getLast?_cons, List.getLast?_append] at this ⊢
    simp [this]

/-- **A stage** keeps the run invariant, with one more step of the network. -/
theorem WInv.stage (W : WInv base r0 rEnd T row o vc nx isK sg rowIdx VL bm d (w :: R) m Hist fs ts)
    (hft : fOf T d ≠ tOf T d) :
    ∃ (R' : List (D ⊕ (Fin 6 × Bool))) (VL' : List ((D ⊕ (Fin 6 × Bool)) × Thread.Part ι κ)),
      WInv base r0 rEnd (stage T d bm) (newRow row) (newO T d o) (newVc T d bm vc nx) (nx + 3)
        (newK isK) (newSg T d sg) (newRowIdx d rowIdx (base + m) (base + m + 1)) VL'
        (some (nd 5 true)) (.inl w) R' (m + 1)
        (fun k => if k ≤ m then Hist k else VL'.map Prod.snd)
        (fun k => if k ≤ m then fs k else edgeOf T rowIdx sg (fOf T d))
        (fun k => if k ≤ m then ts k else edgeOf T rowIdx sg (tOf T d)) ∧
      ThreadWalk.weight (stage T d bm) (newO T d o) (.inl w :: R') <
        ThreadWalk.weight T o (d :: w :: R) ∧
      expandAll Sum.inl (ins T d) (w :: R) = .inl w :: R' ∧
      ∃ (l₁ l₂ : List (D × Thread.Part ι κ)) (q : D × Thread.Part ι κ) (p' pL : Thread.Part ι κ),
        VL = l₁ ++ q :: l₂ ∧ vc q.1 = vc (tOf T d) ∧ partCol p' = partCol q.2 ∧
        partCol pL = partCol q.2 ∧
        VL' = (nd 5 false, p') :: (.inl (tOf T d), pL) :: (l₁ ++ l₂).map fun q => (.inl q.1, q.2) := by
  have I := W.inv
  have h := I.stage_hyp hft
  obtain ⟨R', hE, I', hlt⟩ := I.stage_step hft
  obtain ⟨VL', hstep, P', hstr⟩ := W.parts.stage (r := base + m) (r' := base + m + 1) I hft hE
  have hrd : row d = true := I.rowL d (by simp)
  have hw : T.right (fOf T d) = w := by rw [← I.right_w, I.inv]
  have hσd : rowIdx (T.left d) = rowIdx d := W.rconst d hrd
  have htd : (edgeOf T rowIdx sg (tOf T d)).1 = rowIdx d := by
    simp only [edgeOf, tOf]; rw [I.inv]; exact hσd
  have hfd : (edgeOf T rowIdx sg (fOf T d)).1 = rowIdx w := by simp only [edgeOf, hw]
  have hrw : row w = true := I.rowL w (by simp)
  refine ⟨R', VL', ⟨I', P', ?_, ?_, ?_, fun h => absurd h (by simp), fun _ => ?_, fun _ => ?_, ?_, ?_, ?_,
    ?_, ?_, W.r0b⟩, hlt, hE, hstr⟩
  · -- rows are constant along the rotation
    rintro (z | ⟨i, s⟩) hr
    · simp only [newRow, Sum.elim_inl] at hr
      by_cases hzd : z = d
      · subst hzd; rw [stage_left_d h]; simp [newRowIdx]
      by_cases hzb : ∃ b0, bm = some b0 ∧ z = b0
      · obtain ⟨b0, hb, rfl⟩ := hzb
        rw [stage_left_b0 h hb]; simp [newRowIdx, (W.thread z hb).1]
      simp only [not_exists, not_and] at hzb
      have hzt : z ≠ tOf T d := fun e => by rw [e, I.row_t] at hr; exact Bool.noConfusion hr
      have hzx : z ≠ xOf T d := fun e => by rw [e, I.row_x] at hr; exact Bool.noConfusion hr
      rw [stage_left_old hzt hzx hzd hzb]
      simp [newRowIdx, W.rconst z hr]
    · fin_cases i <;> cases s <;> simp [newRow] at hr
      · simp only [Fin.mk_one]; rw [stage_left_b]; simp [newRowIdx]
      · rw [show ((⟨2, by omega⟩ : Fin 6), true) = ((2 : Fin 6), true) from rfl, stage_left_a]
        simp [newRowIdx]
      · rw [show ((⟨3, by omega⟩ : Fin 6), false) = ((3 : Fin 6), false) from rfl, stage_left_W h]
        simp [newRowIdx, hσd]
      · rw [show ((⟨3, by omega⟩ : Fin 6), true) = ((3 : Fin 6), true) from rfl]
        by_cases hb0 : bm = none
        · subst hb0; rw [stage_left_w_none]; simp [newRowIdx]
        · obtain ⟨b0, hb⟩ := Option.ne_none_iff_exists'.mp hb0
          rw [stage_left_w_some h hb]
          have hrb := (I.last b0 hb).2.1
          simp [newRowIdx, W.rconst b0 hrb, (W.thread b0 hb).1]
      · rw [show ((⟨4, by omega⟩ : Fin 6), true) = ((4 : Fin 6), true) from rfl, stage_left_a']
        simp [newRowIdx]
      · rw [show ((⟨5, by omega⟩ : Fin 6), true) = ((5 : Fin 6), true) from rfl, stage_left_b']
        simp [newRowIdx]
  · -- bounds
    rintro (z | ⟨i, s⟩) hr
    · simp only [newRow, Sum.elim_inl] at hr
      rcases W.rbound z hr with h1 | ⟨_, h1⟩
      · exact .inl h1
      · exact .inr ⟨by omega, by simp [newRowIdx]; omega⟩
    · right
      refine ⟨by omega, ?_⟩
      have := W.rbound d hrd
      fin_cases i <;> cases s <;> simp [newRowIdx]
      omega
  · intro b0 hb
    cases hb
    exact ⟨by simp [newRowIdx]; omega, by omega⟩
  · simp only [newRowIdx, Sum.elim_inl]
    rcases W.rbound w hrw with h1 | ⟨_, h1⟩ <;> omega
  · simp only [ite_false, show ¬ (m + 1 ≤ m) by omega]
    rw [hfd]; rfl
  · have e := getLast?_expandAll Sum.inl (ins T d) w R
    rw [hE, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at e
    rw [Option.some_injective _ e]
    simp only [newRowIdx, Sum.elim_inl]
    rw [← List.getLast_cons (a := d) (List.cons_ne_nil w R)]
    exact W.lastRow
  · intro k hk
    by_cases hkm : k < m
    · simp only [show k ≤ m by omega, show k + 1 ≤ m by omega, ite_true]
      exact W.steps k hkm
    · have : k = m := by omega
      subst this
      simp only [le_refl, ite_true, show ¬ (k + 1 ≤ k) by omega, ite_false]
      rw [W.cur]
      exact hstep
  · simp [show ¬ (m + 1 ≤ m) by omega]
  · intro k hk1 hk
    by_cases hkm : k < m
    · simp only [show k ≤ m by omega, show k + 1 ≤ m by omega, ite_true]
      exact W.hubs k hk1 hkm
    · have : k = m := by omega
      subst this
      simp only [le_refl, ite_true, show ¬ (k + 1 ≤ k) by omega, ite_false]
      rw [htd, W.fsd hk1]
  · intro k hk
    by_cases hkm : k < m
    · simp only [show k + 1 ≤ m by omega, ite_true, show 1 ≤ m by omega]
      exact W.tsb k hkm
    · have : k = m := by omega
      subst this
      simp only [show ¬ (k + 1 ≤ k) by omega, ite_false]
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        have hb : bm = none := by
          cases hbm : bm with
          | none => rfl
          | some b0 => exact absurd (W.thread b0 hbm).2 (by omega)
        simp only [show ¬ (1 ≤ 0) by omega, ite_false]
        rw [htd, (W.first hb).2]
        exact ⟨by have := W.r0b; omega, fun _ => rfl⟩
      · exact ⟨by rw [htd]; exact W.hubd hk0, fun h => by omega⟩

section History

variable {k e a : ℕ} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Channel.Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ}

/-- **The history of the run** (for Theorem 29.2): the networks of the
stages, the hubs, and the side conditions `Threaded`: the hub of `ρ₀` is the
row `r0` of the start, the hub of `ρ_h` the row `rEnd` of the end. -/
theorem WInv.history (Rc : Channel.RatioCube lab ρ K) {b0 : D}
    (W : WInv base r0 rEnd T row o vc nx isK sg rowIdx VL (some b0) d [] m Hist fs ts)
    (hold : ∀ p ∈ Hist 0, ∀ r ∈ Thread.rowsOf p, r < base) (hEnd : rEnd < base) :
    ∃ H : Thread.History κ Rc m base, H.N = Hist ∧ H.f = fs ∧ H.t = ts ∧ Thread.Threaded H ∧
      H.hub' 0 = r0 ∧ H.hub' m = rEnd ∧ H.N m = VL.map Prod.snd := by
  have hm : 1 ≤ m := (W.thread b0 rfl).2
  have hfm : (fs m).1 = rEnd := by
    rw [W.fsd hm]; have := W.lastRow; simpa using this
  have ht1 : (ts 1).1 = r0 := (W.tsb 0 (by omega)).2 rfl
  refine ⟨⟨Hist, fs, ts, W.steps, W.hubs⟩, rfl, rfl, rfl, ⟨hold, ?_, ?_, ?_⟩, ?_, ?_, W.cur⟩
  · intro k hk
    simp only [Thread.History.hub']
    split_ifs with hk0
    · subst hk0; rw [ht1]; have := W.r0b; omega
    · rcases Nat.lt_or_ge k m with hkm | hkm
      · rw [← W.hubs k (by omega) hkm]; exact (W.tsb k hkm).1
      · have : k = m := by omega
        subst this; rw [hfm]; omega
  · simp only [Thread.History.hub', ite_true]; rw [ht1]; exact W.r0b
  · simp only [Thread.History.hub', show m ≠ 0 by omega, ite_false]; rw [hfm]; exact hEnd
  · simp only [Thread.History.hub', ite_true]; exact ht1
  · simp only [Thread.History.hub', show m ≠ 0 by omega, ite_false]; exact hfm

end History

end SymPlGH.Hardness.Sorted.ThreadRun
