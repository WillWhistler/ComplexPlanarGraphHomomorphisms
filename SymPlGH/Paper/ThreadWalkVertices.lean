module

public import SymPlGH.Paper.ThreadWalkHistory

/-!
# The new column vertices and the classes of the threaded gadget (Lemma 29.4(iii))

* `ColInv`: along the walk, the inserted equalities `E_col` join column vertices whose parts have
  one column, and the parts of one column are joined by inserted equalities `E_col`.
* `countP_step`, `countP_hist`: each step adds exactly one empty part to the network.
* `walk_invV`: the invariant of the walk with the new column vertices (`State.cst`), the rows, the
  inserted equalities and the first network.
* `walk_couplings`: **Lemma 29.4(iii) on the threaded gadget of the walk.** The empty parts of
  the last network are exactly the parts at the new column vertices; a function on the column
  vertices is a class function at which no `E_col` vanishes exactly when it is read off a class of
  the column of each part; and, for the labels of all rows and such a class function, if no
  inserted equality vanishes and the sum over its class of the product of the edges of every new
  column vertex is not zero, each `r_n` has the summand of `a_n` and `κ^{δ_n} = κ^{δ_0}`.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ThreadWalkHistory

open SymPlGH.Source SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel
open SymPlGH.Hardness.Sorted.Thread SymPlGH.Paper.ThreadStep
open scoped ComplexConjugate BigOperators

/-! ### The inserted equalities of the columns along the walk -/

section ColTies

open SymPlGH.Hardness.Sorted.ThreadMap SymPlGH.Hardness.Sorted.ThreadWalk
  SymPlGH.Hardness.Sorted.ThreadParts SymPlGH.Hardness.Sorted.ThreadRun
  SymPlGH.Hardness.Sorted.ThreadExtra

variable {D : Type} [Fintype D] [DecidableEq D] {β : Type} [DecidableEq β] {ι κ : Type}

/-- **The inserted equalities of the columns** along the walk: each joins two column vertices whose
parts have one column, and the parts of one column are joined by such equalities. -/
structure ColInv (T : PermutationSystem D) (row : D → Bool) (vc : D → ℕ) (isK : D → Bool)
    (VL : List (D × Part ι κ)) : Prop where
  tieCol : ∀ z, isK z = false → row z = false → ∃ q ∈ VL, ∃ q' ∈ VL, vc q.1 = vc z ∧
    vc q'.1 = vc (T.right z) ∧ partCol q.2 = partCol q'.2
  tieConn : ∀ q ∈ VL, ∀ q' ∈ VL, partCol q.2 = partCol q'.2 →
    Relation.EqvGen (TieAdj T isK row vc) (vc q.1) (vc q'.1)

variable {base r0 rEnd : ℕ} {T : PermutationSystem D} {row : D → Bool} {o : D → β} {vc : D → ℕ}
  {nx : ℕ} {isK sg : D → Bool} {rowIdx : D → ℕ} {VL : List (D × Part ι κ)} {bm : Option D}
  {d w : D} {R : List D} {m : ℕ} {Hist : ℕ → List (Part ι κ)} {fs ts : ℕ → Edge}

/-- **A stage** keeps the inserted equalities of the columns. -/
theorem ColInv.stage (W : WInv base r0 rEnd T row o vc nx isK sg rowIdx VL bm d (w :: R) m Hist fs ts)
    (X : ColInv T row vc isK VL)
    {VL' : List ((D ⊕ (Fin 6 × Bool)) × Part ι κ)} {l₁ l₂ : List (D × Part ι κ)}
    {q : D × Part ι κ} {p' pL : Part ι κ} (hVL : VL = l₁ ++ q :: l₂)
    (hvq : vc q.1 = vc (tOf T d)) (hc' : partCol p' = partCol q.2) (hc_l : partCol pL = partCol q.2)
    (hVL' : VL' = (nd 5 false, p') :: (.inl (tOf T d), pL) :: (l₁ ++ l₂).map fun q => (.inl q.1, q.2)) :
    ColInv (stage T d bm) (newRow row) (newVc T d bm vc nx) (newK isK) VL' := by
  have I := W.inv
  have P := W.parts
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
  have up : ∀ x ∈ VL, ∃ x' ∈ VL', newVc T d bm vc nx x'.1 = vc x.1 ∧ partCol x'.2 = partCol x.2 := by
    intro x hx
    rcases hmemVL x hx with rfl | hx'
    · exact ⟨(nd 5 false, p'), by rw [hVL']; simp, by simp [newVc, hvq], hc'⟩
    · have hmem : ((.inl x.1, x.2) : (D ⊕ (Fin 6 × Bool)) × Part ι κ) ∈ VL' := by
        rw [hVL']
        simp only [List.mem_cons, List.mem_map]
        exact .inr (.inr ⟨x, hx', rfl⟩)
      exact ⟨(.inl x.1, x.2), hmem, nvOff _ (fun e => hdist x hx' (e.trans hvq.symm)), rfl⟩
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
  refine ⟨?_, ?_⟩
  · rintro (z | ⟨i, s⟩) hk hr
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
  · intro x' hx' y' hy' hc
    obtain ⟨x, hx, ex, px⟩ := down x' hx'
    obtain ⟨y, hy, ey, py⟩ := down y' hy'
    exact (px.trans _ _ _ (liftEqv _ _ (X.tieConn x hx y hy (by rw [ex, ey, hc])))).trans _ _ _ py.symm

end ColTies

/-! ### Each step adds one new column vertex -/

section Count

variable {ι κ : Type}

/-- An empty part: a new column vertex. -/
def isEmptyP : Part ι κ → Bool
  | .trunk .. => false
  | .empty .. => true

theorem isEmptyP_iff (p : Part ι κ) :
    isEmptyP p = true ↔ ∃ col fz e₁ e₂ e₃ e₄, p = Part.empty col fz e₁ e₂ e₃ e₄ := by
  cases p <;> simp [isEmptyP]

/-- **A step adds exactly one new column vertex.** -/
theorem countP_step {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ} (h : Step N N' f t r r') :
    N'.countP isEmptyP = N.countP isEmptyP + 1 := by
  cases h with
  | trunk hN hf ht =>
    rw [hN.countP_eq]; simp [List.countP_cons, isEmptyP]
  | empty hN hp hcol =>
    obtain ⟨fz, e₁, e₂, e₃, e₄, rfl⟩ := hcol
    rw [hN.countP_eq]; simp [List.countP_cons, isEmptyP]

theorem countP_hist {Hist : ℕ → List (Part ι κ)} {fs ts : ℕ → Edge} {base m : ℕ}
    (hs : ∀ k < m, Step (Hist k) (Hist (k + 1)) (fs (k + 1)) (ts (k + 1)) (base + k) (base + k + 1))
    (h0 : (Hist 0).countP isEmptyP = 0) : ∀ k ≤ m, (Hist k).countP isEmptyP = k := by
  intro k hk
  induction k with
  | zero => exact h0
  | succ k ih => rw [countP_step (hs k hk), ih (by omega)]

end Count

/-! ### The invariant along the walk -/

section Walk

open SymPlGH.Paper.Walk
open SymPlGH.Hardness.Sorted.ThreadMap (stage tOf fOf nd)
open SymPlGH.Hardness.Sorted.ThreadParts (newK newSg newVc newRowIdx edgeOf partEdges partCol)
open SymPlGH.Hardness.Sorted.ThreadExtra (TieAdj)

variable (G : Gadget)

/-- The invariant of the walk with the new column vertices, the rows, the inserted equalities and
the first network. -/
def InvV (s : State G.D) : Prop :=
  ∃ (base r0i rEnd nx : ℕ) (vc rowIdx : s.D → ℕ) (VL : List (s.D × Part Unit ℕ)) (R : List s.D)
    (Hist : ℕ → List (Part Unit ℕ)) (fs ts : ℕ → Edge) (aD : List s.D) (tieD : ℕ → s.D),
    RunInv s base r0i rEnd nx vc rowIdx VL R Hist fs ts aD ∧ EInv s vc R ∧
    TieInv base s.T s.row vc s.isK rowIdx s.steps ts tieD ∧ ColInv s.T s.row vc s.isK VL ∧
    Hist 0 = (trunks G).map Prod.snd ∧ rowIdx s.d0 = r0i ∧ base = nV G ∧
    s.cst.length = s.steps

theorem mem_trunks {q : G.D × Part Unit ℕ} (hq : q ∈ trunks G) : partCol q.2 = vlab G q.1 := by
  unfold trunks at hq
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hq
  rfl

theorem start_invV : InvV G (start G) := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, fun _ => G.d0, start_runInv G, start_eInv G _ _,
    ⟨fun _ _ _ _ h => h, fun k hk => absurd hk (by simp [start]),
      fun z hz => absurd hz (by simp [start])⟩,
    ⟨fun z hz => absurd hz (by simp [start]), fun q hq q' hq' hc => ?_⟩, rfl, rfl, rfl, rfl⟩
  have e : vlab G q.1 = vlab G q'.1 := by rw [← mem_trunks G hq, ← mem_trunks G hq']; exact hc
  show Relation.EqvGen _ (vlab G q.1) (vlab G q'.1)
  rw [e]; exact Relation.EqvGen.refl _

theorem InvV.move {s : State G.D} (I : InvV G s) : InvV G s.move := by
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, tieD, I, E, X, C, h0, hd0, hb,
    hc⟩ := I
  by_cases hE : s.Ended
  · rw [move_ended hE]
    exact ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, tieD, I, E, X, C, h0, hd0, hb, hc⟩
  · obtain ⟨w, R, rfl⟩ : ∃ w R0, R = w :: R0 := by
      cases hR : R with
      | nil => exact absurd (I.ended_iff.mpr hR) hE
      | cons w R0 => exact ⟨w, R0, rfl⟩
    by_cases hp : s.IsPass
    · have hm : s.move = s.pass := by simp [State.move, hE, hp]
      obtain ⟨I', -⟩ := I.pass_spec hp
      rw [hm]
      exact ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, tieD, I', E.pass I hp, X, C,
        h0, hd0, hb, hc⟩
    · have hm : s.move = s.step := by simp [State.move, hE, hp]
      have hft : fOf s.T s.d ≠ tOf s.T s.d := fun e => hp (I.isPass_iff.mpr e)
      obtain ⟨R', VL', I', -, hE'⟩ := I.step_spec hp
      obtain ⟨R'', VL'', W'', -, hE'', l₁, l₂, q, p', pL, hVL, hvq, hc', hc_l, hVL'⟩ := I.W.stage hft
      have hRR : R'' = R' := (List.cons.inj (hE''.symm.trans hE')).2
      subst hRR
      have W3 : ThreadRun.WInv base r0i rEnd s.step.T s.step.row s.step.o
          (newVc s.T s.d s.bm vc nx) (nx + 3) s.step.isK s.step.sg
          (newRowIdx s.d rowIdx (base + s.steps) (base + s.steps + 1)) VL'' s.step.bm s.step.d R''
          s.step.steps (fun k => if k ≤ s.steps then Hist k else VL''.map Prod.snd)
          (fun k => if k ≤ s.steps then fs k else edgeOf s.T rowIdx s.sg (fOf s.T s.d))
          (fun k => if k ≤ s.steps then ts k else edgeOf s.T rowIdx s.sg (tOf s.T s.d)) := by
        rw [step_d I]; exact W''
      have I3 : RunInv s.step base r0i rEnd (nx + 3) (newVc s.T s.d s.bm vc nx)
          (newRowIdx s.d rowIdx (base + s.steps) (base + s.steps + 1)) VL'' R''
          (fun k => if k ≤ s.steps then Hist k else VL''.map Prod.snd)
          (fun k => if k ≤ s.steps then fs k else edgeOf s.T rowIdx s.sg (fOf s.T s.d))
          (fun k => if k ≤ s.steps then ts k else edgeOf s.T rowIdx s.sg (tOf s.T s.d))
          (nd 2 true :: aD.map Sum.inl) := { I' with W := W3 }
      have X' := X.stage I.W (sg := s.sg)
      have C' := C.stage I.W hVL hvq hc' hc_l hVL'
      rw [hm]
      refine ⟨_, _, _, _, _, _, VL'', R'', _, _, _, _, _, I3, E.step I hp hE', X', C', ?_, hd0, hb, ?_⟩
      · simp [h0]
      · simp [State.step, hc]

theorem walk_invV (n : ℕ) : InvV G (walk G n) := by
  induction n with
  | zero => exact start_invV G
  | succ n ih => rw [walk_succ]; exact ih.move

/-- **Lemma 29.4(iii) on the threaded gadget of the walk.** At the end of the walk of a gadget `G`
there are the row numbers `rowIdx` of the darts at rows, the column parts `VL` of the threaded
gadget, the networks `Hist` of the steps with their edges `fs`, `ts`, the inserted equalities
`tieD` at the rows and the last row `b0` of the thread, with the facts of `walk_history`, and:
* the empty parts of the last network are exactly the parts at the new column vertices `c*`
  (the vertices of the dotted darts `c.j`, `c ∈ State.cst`), and each new column vertex has its part;
* a function `cv` on the darts is a class function on the column vertices at which no inserted
  equality `E_col` vanishes exactly when it is read off a class `cl` of the column of each part;
* for every ratio cube `R` (the hypothesis on the quotients) and every choice `F` of the fields of
  the trunks, the networks form a thread history `H` with `a_0 = x₁` and `a_k` the row at which the
  walk ends; and for the labels `L` of all rows (by their numbers) and a class function `cv` on the
  column vertices, if no inserted equality vanishes (`E_col` between column vertices, `E_bl` at the
  rows, and the last `E_bl` from `r_k` to `a_k`) and, for every new column vertex, the sum over its
  indices in its class of the product of its edges is not zero, then each `r_n` has the summand of
  `a_n` and `κ^{δ_n} = κ^{δ_0}`, `δ_n = s(r_n) + s(a_n)`. -/
theorem walk_couplings (n : ℕ) (hE : (walk G n).Ended) :
    ∃ (base : ℕ) (rowIdx : (walk G n).D → ℕ) (VL : List ((walk G n).D × Part Unit ℕ))
      (Hist : ℕ → List (Part Unit ℕ)) (fs ts : ℕ → Edge) (tieD : ℕ → (walk G n).D)
      (b0 : (walk G n).D),
      1 ≤ (walk G n).steps ∧
      (∀ m < (walk G n).steps, Step (Hist m) (Hist (m + 1)) (fs (m + 1)) (ts (m + 1)) (base + m)
        (base + m + 1)) ∧
      (∀ m, 1 ≤ m → m < (walk G n).steps → (ts (m + 1)).1 = (fs m).1) ∧
      Hist 0 = (trunks G).map Prod.snd ∧ Hist (walk G n).steps = VL.map Prod.snd ∧
      (∀ q ∈ VL, (walk G n).row q.1 = false) ∧
      VL.Pairwise (fun q q' => ¬ (walk G n).T.left.SameCycle q.1 q'.1) ∧
      (∀ z, (walk G n).isK z = true → (walk G n).row z = false →
        ∃ q ∈ VL, (walk G n).T.left.SameCycle z q.1) ∧
      (∀ q ∈ VL, ∃ Lz : List (walk G n).D, Lz.Nodup ∧
        (∀ z, z ∈ Lz ↔ (walk G n).isK z = true ∧ (walk G n).T.left.SameCycle z q.1) ∧
        (Lz.map (edgeOf (walk G n).T rowIdx (walk G n).sg)).Perm (partEdges q.2)) ∧
      base = nV G ∧
      (∀ z, (walk G n).row z = true →
        rowIdx z < base ∨ (base ≤ rowIdx z ∧ rowIdx z ≤ base + (walk G n).steps)) ∧
      (∀ z z', (walk G n).row z = true → (walk G n).row z' = true →
        (rowIdx z = rowIdx z' ↔ (walk G n).T.left.SameCycle z z')) ∧
      ((walk G n).d = (walk G n).d0 ∨ (walk G n).d = (walk G n).d2) ∧
      (walk G n).bm = some b0 ∧ (walk G n).row b0 = true ∧
      rowIdx b0 = base + (walk G n).steps ∧
      (∀ m < (walk G n).steps, (walk G n).isK (tieD m) = false ∧
        (walk G n).row (tieD m) = true ∧ rowIdx (tieD m) = base + m ∧
        rowIdx ((walk G n).T.right (tieD m)) = (ts (m + 1)).1) ∧
      (∀ z, (walk G n).isK z = false → (walk G n).row z = true →
        ∃ m < (walk G n).steps, z = tieD m ∨ z = (walk G n).T.right (tieD m)) ∧
      (∀ q ∈ VL, (∃ col fz e₁ e₂ e₃ e₄, q.2 = Part.empty col fz e₁ e₂ e₃ e₄) ↔
        ∃ c ∈ (walk G n).cst, (walk G n).T.left.SameCycle q.1 c.j) ∧
      (∀ c ∈ (walk G n).cst, ∃ q ∈ VL, (walk G n).T.left.SameCycle q.1 c.j) ∧
      (∀ {J : Type} (cv : (walk G n).D → J),
        ((∀ z z', (walk G n).row z = false → (walk G n).T.left.SameCycle z z' → cv z = cv z') ∧
          ∀ z, (walk G n).isK z = false → (walk G n).row z = false →
            cv z = cv ((walk G n).T.right z)) ↔
        ∃ cl : ℕ → J, ∀ q ∈ VL, ∀ z, (walk G n).T.left.SameCycle z q.1 → cv z = cl (partCol q.2)) ∧
      ∀ {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
        {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} (R : RatioCube lab ρ K) (F : ℕ → ι → ℂ),
        ∃ H : History ℕ R (walk G n).steps base,
          H.N = (fun m => (Hist m).map (Part.withFld F)) ∧ H.f = fs ∧ H.t = ts ∧
          H.hub' 0 = rowIdx (walk G n).d0 ∧ H.hub' (walk G n).steps = rowIdx (walk G n).d ∧
          ∀ (L : ℕ → ι) (cv : (walk G n).D → R.J),
            (∀ z z', (walk G n).row z = false → (walk G n).T.left.SameCycle z z' → cv z = cv z') →
            (∀ z, (walk G n).isK z = false → (walk G n).row z = false →
              cv z = cv ((walk G n).T.right z)) →
            (∀ z, (walk G n).isK z = false → (walk G n).row z = true →
              Pump.blockTie lab (L (rowIdx z)) (L (rowIdx ((walk G n).T.right z))) ≠ 0) →
            Pump.blockTie lab (L (rowIdx b0)) (L (rowIdx (walk G n).d)) ≠ 0 →
            (∀ c ∈ (walk G n).cst, ∑ x ∈ cols R (cv c.j),
              ∏ z ∈ Finset.univ.filter (fun z => (walk G n).isK z = true ∧
                (walk G n).T.left.SameCycle z c.j),
                kev K L x (edgeOf (walk G n).T rowIdx (walk G n).sg z) ≠ 0) →
            ∀ m ≤ (walk G n).steps,
              summand (lab := lab) L (base + m) = summand (lab := lab) L (H.hub' m) ∧
              kappaPow ρ (bitAdd (bits (lab := lab) L (base + m)) (bits (lab := lab) L (H.hub' m))) =
                kappaPow ρ (bitAdd (bits (lab := lab) L base) (bits (lab := lab) L (H.hub' 0))) := by
  classical
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, tieD, I, E, X, C, h0, hd0, hb,
    hcst⟩ := walk_invV G n
  generalize walk G n = s at *
  have hR : R = [] := I.ended_iff.mp hE
  subst hR
  have W := I.W
  have hm : 1 ≤ s.steps := hE.1
  obtain ⟨b0, hb0⟩ : ∃ b0, s.bm = some b0 := by
    cases hbm : s.bm with
    | none => have := (W.first hbm).1; omega
    | some b0 => exact ⟨b0, rfl⟩
  have P := W.parts
  have hvc := P.hvc
  have hsc : ∀ z z', s.row z = true → s.T.left.SameCycle z z' → rowIdx z = rowIdx z' :=
    fun z z' hz h => SymPlGH.Hardness.Sorted.ThreadRecord.rowIdx_of_sameCycle W.inv.hrow W.rconst hz h
  have hrowsc : ∀ a b, vc a = vc b → s.row a = s.row b := fun a b e =>
    ThreadWalk.row_of_sameCycle W.inv.hrow ((hvc a b).mpr e)
  -- a part at a new column vertex is empty
  have hA : ∀ q ∈ VL, ∀ c ∈ s.cst, vc q.1 = vc c.j → isEmptyP q.2 = true := by
    intro q hq c hc h
    obtain ⟨p, q0, u12, u34, Cc⟩ := E.cur c hc
    have k1 := (Cc.K p.1).mpr (Or.inl rfl)
    have k2 := (Cc.K p.2).mpr (Or.inr (Or.inl rfl))
    cases hq2 : q.2 with
    | trunk col fld es =>
      exfalso
      have e := P.trunkO q hq ⟨col, fld, es, hq2⟩ p.1 p.2 k1.1 k2.1 (k1.2.trans h.symm)
        (k2.2.trans h.symm) Cc.op.1
      have hnd := Cc.nd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      exact hnd.1.1 e
    | empty => rfl
  -- each new column vertex has its part
  have hEx : ∀ c ∈ s.cst, ∃ q ∈ VL, vc q.1 = vc c.j := by
    intro c hc
    obtain ⟨p, q0, u12, u34, Cc⟩ := E.cur c hc
    have k1 := (Cc.K p.1).mpr (Or.inl rfl)
    have hr : s.row p.1 = false := (hrowsc _ _ k1.2).trans (E.fix c hc).rowj
    obtain ⟨q, hq, e⟩ := P.cover p.1 k1.1 hr
    exact ⟨q, hq, e.trans k1.2⟩
  -- the number of new column vertices
  have htr : ((trunks G).map Prod.snd).countP isEmptyP = 0 := by
    refine List.countP_eq_zero.mpr fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    unfold trunks at hq
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hq
    simp [isEmptyP]
  have hcnt : (VL.map Prod.snd).countP isEmptyP = s.steps := by
    rw [← W.cur]; exact countP_hist W.steps (h0 ▸ htr) s.steps le_rfl
  have hB : ∀ q ∈ VL, isEmptyP q.2 = true → ∃ c ∈ s.cst, vc q.1 = vc c.j := by
    intro q hq hqe
    set S1 := (VL.filter fun q => isEmptyP q.2).map fun q => vc q.1 with hS1
    set S2 := s.cst.map fun c => vc c.j with hS2
    have nd1 : S1.Nodup := List.pairwise_map.mpr (P.repDist.sublist List.filter_sublist)
    have nd2 : S2.Nodup := List.pairwise_map.mpr E.dist
    have len1 : S1.length = s.steps := by
      rw [hS1, List.length_map, ← List.countP_eq_length_filter, ← hcnt, List.countP_map]; rfl
    have len2 : S2.length = s.steps := by rw [hS2, List.length_map, hcst]
    have hsub : S2.toFinset ⊆ S1.toFinset := by
      intro x hx
      rw [List.mem_toFinset, hS2, List.mem_map] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨q', hq', e⟩ := hEx c hc
      rw [List.mem_toFinset, hS1, List.mem_map]
      exact ⟨q', List.mem_filter.mpr ⟨hq', hA q' hq' c hc e⟩, e⟩
    have heq : S2.toFinset = S1.toFinset := Finset.eq_of_subset_of_card_le hsub (by
      rw [List.toFinset_card_of_nodup nd1, List.toFinset_card_of_nodup nd2, len1, len2])
    have hx : vc q.1 ∈ S1.toFinset := by
      rw [List.mem_toFinset, hS1, List.mem_map]
      exact ⟨q, List.mem_filter.mpr ⟨hq, hqe⟩, rfl⟩
    rw [← heq, List.mem_toFinset, hS2, List.mem_map] at hx
    obtain ⟨c, hc, e⟩ := hx
    exact ⟨c, hc, e.symm⟩
  have hE1 : ∀ q ∈ VL, (∃ col fz e₁ e₂ e₃ e₄, q.2 = Part.empty col fz e₁ e₂ e₃ e₄) ↔
      ∃ c ∈ s.cst, s.T.left.SameCycle q.1 c.j := by
    intro q hq
    rw [← isEmptyP_iff]
    constructor
    · intro h
      obtain ⟨c, hc, e⟩ := hB q hq h
      exact ⟨c, hc, (hvc _ _).mpr e⟩
    · rintro ⟨c, hc, e⟩
      exact hA q hq c hc ((hvc _ _).mp e)
  -- the classes
  have atPart : ∀ z, s.row z = false → ∃ q ∈ VL, vc q.1 = vc z := by
    intro z hz
    cases hk : s.isK z
    · obtain ⟨q, hq, -, -, e, -, -⟩ := C.tieCol z hk hz
      exact ⟨q, hq, e⟩
    · obtain ⟨q, hq, e⟩ := P.cover z hk hz
      exact ⟨q, hq, e⟩
  have hCeq : ∀ {J : Type} (cv : s.D → J),
      ((∀ z z', s.row z = false → s.T.left.SameCycle z z' → cv z = cv z') ∧
        ∀ z, s.isK z = false → s.row z = false → cv z = cv (s.T.right z)) ↔
      ∃ cl : ℕ → J, ∀ q ∈ VL, ∀ z, s.T.left.SameCycle z q.1 → cv z = cl (partCol q.2) := by
    intro J cv
    constructor
    · rintro ⟨hcf, hEc⟩
      let f : ℕ → Option J := fun n =>
        if h : ∃ a, s.row a = false ∧ vc a = n then some (cv h.choose) else none
      have fa : ∀ a, s.row a = false → f (vc a) = some (cv a) := by
        intro a ha
        have h : ∃ a', s.row a' = false ∧ vc a' = vc a := ⟨a, ha, rfl⟩
        simp only [f, dite_eq_left h]
        exact congrArg some (hcf _ _ h.choose_spec.1 ((hvc _ _).mpr h.choose_spec.2))
      have tie : ∀ n n', TieAdj s.T s.isK s.row vc n n' → f n = f n' := by
        rintro n n' ⟨z, hk, hr, rfl, rfl⟩
        obtain ⟨q, -, q', hq', -, e2, -⟩ := C.tieCol z hk hr
        have hr' := P.repCol q' hq'
        rw [fa z hr, ← e2, fa q'.1 hr', hEc z hk hr,
          hcf q'.1 (s.T.right z) hr' ((hvc _ _).mpr e2)]
      have eqv : ∀ n n', Relation.EqvGen (TieAdj s.T s.isK s.row vc) n n' → f n = f n' := by
        intro n n' h
        induction h with
        | rel _ _ h => exact tie _ _ h
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      refine ⟨fun n => if h : ∃ q ∈ VL, partCol q.2 = n then cv h.choose.1 else cv s.d0, ?_⟩
      intro q hq z hz
      have h : ∃ q' ∈ VL, partCol q'.2 = partCol q.2 := ⟨q, hq, rfl⟩
      simp only [dite_eq_left h]
      obtain ⟨hq', hc⟩ := h.choose_spec
      have e := eqv _ _ (C.tieConn q hq _ hq' hc.symm)
      rw [fa q.1 (P.repCol q hq), fa _ (P.repCol _ hq')] at e
      rw [← Option.some_injective _ e]
      exact (hcf q.1 z (P.repCol q hq) hz.symm).symm
    · rintro ⟨cl, hcl⟩
      refine ⟨fun z z' hz h => ?_, fun z hk hr => ?_⟩
      · obtain ⟨q, hq, e⟩ := atPart z hz
        have h1 : s.T.left.SameCycle z q.1 := (hvc _ _).mpr e.symm
        rw [hcl q hq z h1, hcl q hq z' (h.symm.trans h1)]
      · obtain ⟨q, hq, q', hq', e1, e2, e3⟩ := C.tieCol z hk hr
        rw [hcl q hq z ((hvc _ _).mpr e1.symm), e3, hcl q' hq' _ ((hvc _ _).mpr e2.symm)]
  refine ⟨base, rowIdx, VL, Hist, fs, ts, tieD, b0, hm, W.steps, W.hubs, h0, W.cur, P.repCol,
    P.repDist.imp fun h e => h ((hvc _ _).mp e), fun z hk hr => ?_, fun q hq => ?_, hb,
    fun z hz => ?_, fun z z' hz hz' => ⟨fun e => (hvc _ _).mpr (X.rowInj z z' hz hz' e),
      hsc z z' hz⟩, hE.2, hb0, (W.inv.last b0 hb0).2.1, (W.thread b0 hb0).1,
    X.tie_spec, X.tieAll, hE1, fun c hc => ?_, hCeq, @fun k e a ι _ _ lab ρ K R F => ?_⟩
  · obtain ⟨q, hq, e⟩ := P.cover z hk hr
    exact ⟨q, hq, (hvc _ _).mpr e.symm⟩
  · obtain ⟨Lz, h1, h2, h3⟩ := P.edges q hq
    exact ⟨Lz, h1, fun z => by rw [h2, hvc], h3⟩
  · rcases W.rbound z hz with h | ⟨-, h⟩
    · exact .inl h
    · by_cases hlt : rowIdx z < base
      · exact .inl hlt
      · exact .inr ⟨by omega, h⟩
  · obtain ⟨q, hq, e⟩ := hEx c hc
    exact ⟨q, hq, (hvc _ _).mpr e⟩
  have h1 : (ts 1).1 = rowIdx s.d0 := by rw [(W.tsb 0 (by omega)).2 rfl, hd0]
  have hlast : (fs s.steps).1 = rowIdx s.d := by
    rw [W.fsd hm]
  let H : History ℕ R s.steps base := History.ofSteps R F Hist fs ts W.steps W.hubs
  have hH0 : H.hub' 0 = rowIdx s.d0 := by
    simp only [History.hub', ite_true]; exact h1
  have hHk : H.hub' s.steps = rowIdx s.d := by
    simp only [History.hub', show s.steps ≠ 0 by omega, ite_false]; exact hlast
  refine ⟨H, rfl, rfl, rfl, hH0, hHk, fun L cv hcf hEc hT hLast hnz => ?_⟩
  obtain ⟨cl, hcl⟩ := (hCeq cv).mp ⟨hcf, hEc⟩
  refine History.summand_coupling H L cl (fun m hmk => ?_) (fun p hp hpe => ?_)
  · rcases Nat.lt_or_ge m s.steps with hlt | hge
    · obtain ⟨a1, a2, a3, a4⟩ := X.tie_spec m hlt
      have := hT (tieD m) a1 a2
      rw [a3, a4, show (ts (m + 1)).1 = H.hub' m from H.hub_t m hlt] at this
      exact this
    · have hmk' : m = s.steps := le_antisymm hmk hge
      subst hmk'
      rw [← (W.thread b0 hb0).1, hHk]
      exact hLast
  · have hp' : p ∈ (VL.map Prod.snd).map (Part.withFld F) := by
      rw [← W.cur]; exact hp
    rw [List.map_map, List.mem_map] at hp'
    obtain ⟨q, hq, rfl⟩ := hp'
    obtain ⟨col, fz, e₁, e₂, e₃, e₄, hq2⟩ := (withFld_empty_iff F q.2).mp hpe
    obtain ⟨c, hc, hqc⟩ := (hE1 q hq).mp ⟨col, fz, e₁, e₂, e₃, e₄, hq2⟩
    have hpq : (Function.comp (Part.withFld F) Prod.snd) q = Part.empty col fz e₁ e₂ e₃ e₄ := by
      simp only [Function.comp, hq2]; rfl
    rw [hpq]
    have hcv : cv c.j = cl col := by
      have := hcl q hq c.j hqc.symm
      rwa [hq2] at this
    obtain ⟨Lz, hnd, hmem, hperm⟩ := P.edges q hq
    rw [hq2] at hperm
    have hfin : Finset.univ.filter (fun z => s.isK z = true ∧ s.T.left.SameCycle z c.j) =
        Lz.toFinset := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, hmem]
      rw [← hvc]
      exact ⟨fun h => ⟨h.1, h.2.trans hqc.symm⟩, fun h => ⟨h.1, h.2.trans hqc⟩⟩
    have key : ∀ x, ∏ z ∈ Finset.univ.filter (fun z => s.isK z = true ∧ s.T.left.SameCycle z c.j),
        kev K L x (edgeOf s.T rowIdx s.sg z) =
          kev K L x e₁ * kev K L x e₂ * kev K L x e₃ * kev K L x e₄ := by
      intro x
      rw [hfin, List.prod_toFinset _ hnd]
      have := (hperm.map (kev K L x)).prod_eq
      rw [List.map_map] at this
      rw [show (fun z => kev K L x (edgeOf s.T rowIdx s.sg z)) =
        (kev K L x ∘ edgeOf s.T rowIdx s.sg) from rfl, this]
      simp only [partEdges, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      ring
    intro h0
    apply hnz c hc
    rw [Finset.sum_congr rfl fun x _ => key x, hcv]
    simpa only [partK] using h0

end Walk

end SymPlGH.Paper.ThreadWalkHistory
