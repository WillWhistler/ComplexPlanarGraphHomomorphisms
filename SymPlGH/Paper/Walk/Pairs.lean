module

public import SymPlGH.Paper.Walk.Face

/-!
# The walk on the plane map: the new column vertices, their pairs and chains

The walk lemma: the new column vertices. The step number `n` makes the new
column vertex `c*_n`, recorded by its dotted dart `j` (`State.cst`), with the
two pairs `{t, A}` (the edges to `a_{n-1}` and `r_{n-1}`) and `{A', f}` (the
edges to `r_n` and `a_n`), each of an edge and a conjugate edge.

`EInv` is kept along the walk: every new column vertex has exactly four solid
darts, in two pairs of one origin and opposite kinds; a pair is either the
original one, whose darts are consecutive in the rotation, or it has been
replaced by the darts `B'`, `B` of a step made at that pair (a step whose
column vertex was new, `fz`), which are never consecutive; a new column
vertex made at a new column vertex keeps its original pairs; and every
corner of the future at a new column vertex is the corner of an original
pair of a vertex made at an old column vertex. Hence a step at a new column
vertex is made at one of its pairs; the new column vertex of that step is
never split; and each pair is split at most once.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Walk

open SymPlGH.Source SymPlGH.Hardness.Sorted
open SymPlGH.Hardness.Sorted.ThreadMap (stage tOf fOf xOf nd StageHyp)
open SymPlGH.Hardness.Sorted.ThreadWalk (pairs zOf weight expandAll ins newRow newO tauP tauPath)
open SymPlGH.Hardness.Sorted.ThreadParts (newK newSg newVc newRowIdx edgeOf)

variable {D₀ : Type} [DecidableEq D₀]

/-- The current state of the new column vertex of one step: its two pairs
`p` and `q` with the flags `u₁₂`, `u₃₄` of a pair that has been split. -/
structure ECur (s : State D₀) (vc : s.D → ℕ) (R : List s.D) (c : Cst s.D) (p q : s.D × s.D)
    (u12 u34 : Bool) : Prop where
  K : ∀ z, (s.isK z = true ∧ vc z = vc c.j) ↔ (z = p.1 ∨ z = p.2 ∨ z = q.1 ∨ z = q.2)
  nd : [p.1, p.2, q.1, q.2].Nodup
  op : s.o p.1 = s.o p.2 ∧ s.o q.1 = s.o q.2
  sp : s.sg p.1 ≠ s.sg p.2 ∧ s.sg q.1 ≠ s.sg q.2
  P0 : u12 = false → s.T.left p.1 = p.2 ∧ p = (c.t, c.A)
  P1 : u12 = true → s.T.left p.1 ≠ p.2 ∧ s.T.left p.2 ≠ p.1 ∧
    ∃ c' ∈ s.cst, c'.fz = true ∧ c'.f = c.t ∧ c'.t = c.A ∧ p = (c'.B', c'.B)
  Q0 : u34 = false → s.T.left q.1 = q.2 ∧ q = (c.A', c.f)
  Q1 : u34 = true → s.T.left q.1 ≠ q.2 ∧ s.T.left q.2 ≠ q.1 ∧
    ∃ c' ∈ s.cst, c'.fz = true ∧ c'.f = c.A' ∧ c'.t = c.f ∧ q = (c'.B', c'.B)
  F : c.fz = true → u12 = false ∧ u34 = false
  fut : ∀ pr ∈ pairs (s.d :: R), vc (zOf s.T pr.1) = vc c.j → c.fz = false ∧
    ((s.T.right pr.2 = p.1 ∧ zOf s.T pr.1 = p.2 ∧ u12 = false) ∨
      (s.T.right pr.2 = q.1 ∧ zOf s.T pr.1 = q.2 ∧ u34 = false))

/-- The fixed facts of the darts of one step. -/
structure EFix (s : State D₀) (vc : s.D → ℕ) (c : Cst s.D) : Prop where
  sgA : s.sg c.A = !s.sg c.t
  sgA' : s.sg c.A' = !s.sg c.f
  sgB : s.sg c.B = s.sg c.t
  sgB' : s.sg c.B' = s.sg c.f
  sgtf : c.fz = true → s.sg c.t ≠ s.sg c.f
  rowA : vc (s.T.right c.A) = vc (s.T.right c.B)
  row_a' : vc (s.T.right c.A') = vc (s.T.right c.B')
  rowj : s.row c.j = false
  Kj : s.isK c.j = false
  rowAB : s.row (s.T.right c.A) = true ∧ s.row (s.T.right c.A') = true ∧
    s.row (s.T.right c.B) = true ∧ s.row (s.T.right c.B') = true

/-- **The invariant of the new column vertices.** -/
structure EInv (s : State D₀) (vc : s.D → ℕ) (R : List s.D) : Prop where
  dist : s.cst.Pairwise fun c c' => vc c.j ≠ vc c'.j
  fix : ∀ c ∈ s.cst, EFix s vc c
  cur : ∀ c ∈ s.cst, ∃ p q u12 u34, ECur s vc R c p q u12 u34

theorem start_eInv (G : Gadget) (vc : G.D → ℕ) (R : List G.D) : EInv (start G) vc R :=
  ⟨List.Pairwise.nil, fun _ hc => absurd hc List.not_mem_nil, fun _ hc => absurd hc List.not_mem_nil⟩

section Corner

variable {D : Type} [Fintype D] [DecidableEq D] {β : Type} [DecidableEq β]

/-- **The corners of the future after a step**: each comes from a corner of
the future before it, kept, or replaced by a corner at `c*` or at `c`. -/
theorem new_corner {T : PermutationSystem D} {row : D → Bool} {o : D → β} {bm : Option D} {d w : D}
    {R : List D} (I : ThreadWalk.Inv T row o bm d (w :: R)) {R' : List (D ⊕ (Fin 6 × Bool))}
    (hE : expandAll Sum.inl (ins T d) (w :: R) = .inl w :: R')
    {pr : (D ⊕ (Fin 6 × Bool)) × (D ⊕ (Fin 6 × Bool))} (hpr : pr ∈ pairs (.inl w :: R')) :
    ∃ P ∈ pairs (w :: R),
      (zOf (stage T d bm) pr.1 = .inl (zOf T P.1) ∧ (stage T d bm).right pr.2 = .inl (T.right P.2) ∧
        zOf T P.1 ≠ fOf T d ∧ zOf T P.1 ≠ T.left (tOf T d)) ∨
      (zOf (stage T d bm) pr.1 = .inl (fOf T d) ∧ (stage T d bm).right pr.2 = nd 4 false ∧
        zOf T P.1 = fOf T d) ∨
      (zOf (stage T d bm) pr.1 = nd 5 false ∧ zOf T P.1 = fOf T d) ∨
      (zOf (stage T d bm) pr.1 = .inl (T.left (tOf T d)) ∧ zOf T P.1 = T.left (tOf T d) ∧
        zOf T P.1 ≠ fOf T d) ∨
      (zOf (stage T d bm) pr.1 = nd 2 false ∧ (stage T d bm).right pr.2 = .inl (tOf T d) ∧
        zOf T P.1 = T.left (tOf T d)) := by
  rw [← hE] at hpr
  obtain ⟨P, hP, hf⟩ := ThreadParts.pair_forms hpr
  have zu := ThreadWalk.zOf_stage_inl (bm := bm) (I.kept_fst hP)
  refine ⟨P, hP, ?_⟩
  rcases hf with ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩
  · left
    refine ⟨zu, ?_, h1, h2⟩
    rw [ThreadMap.st_right_stage]; rfl
  · right; left
    refine ⟨by rw [zu, h1], ?_, h1⟩
    rw [ThreadMap.st_right_stage, ThreadMap.withNew_right_inr]; rfl
  · right; right; left; exact ⟨ThreadWalk.zOf_stage_a', h1⟩
  · right; right; left; exact ⟨ThreadWalk.zOf_stage_a', h1⟩
  · right; right; right; left; exact ⟨by rw [zu, h1], h1, h2⟩
  · right; right; right; right
    refine ⟨ThreadWalk.zOf_stage_b, ?_, h1⟩
    have htr : T.left (T.right P.2) = zOf T P.1 := I.chain P (ThreadWalk.mem_pairs_cons hP)
    have hg : T.right P.2 = tOf T d := ThreadWalk.t_eq_of_left (htr.trans h1)
    show (stage T d bm).right (.inl P.2) = _
    rw [ThreadMap.st_right_stage, ThreadMap.withNew_right_inl, hg]

end Corner

section Step

variable {s : State D₀} {base r0i rEnd nx : ℕ} {vc rowIdx : s.D → ℕ}
  {VL : List (s.D × Thread.Part Unit ℕ)} {R : List s.D} {Hist : ℕ → List (Thread.Part Unit ℕ)}
  {fs ts : ℕ → Thread.Edge} {aD : List s.D} {w : s.D}
  {R' : List (s.D ⊕ (Fin 6 × Bool))} {base' r0i' rEnd' : ℕ}
  {rowIdx' : s.step.D → ℕ} {VL' : List (s.step.D × Thread.Part Unit ℕ)}
  {Hist' : ℕ → List (Thread.Part Unit ℕ)} {fs' ts' : ℕ → Thread.Edge} {aD' : List s.step.D}

theorem step_d (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD) :
    s.step.d = .inl w := by
  show Sum.inl (s.T.right s.f) = _; rw [I.f_eq, I.w_eq]

theorem mem_step_cst {c : Cst s.D} (hc : c ∈ s.cst) : c.map Sum.inl ∈ s.step.cst :=
  List.mem_append_left _ (List.mem_map_of_mem hc)

/-- A new column vertex away from the step keeps its pairs. -/
theorem step_other (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    (hp : ¬ s.IsPass) (hE : expandAll Sum.inl (ins s.T s.d) (w :: R) = .inl w :: R')
    {c0 : Cst s.D} (hc : vc c0.j ≠ vc (tOf s.T s.d)) (F0 : EFix s vc c0)
    {p q : s.D × s.D} {u12 u34 : Bool} (C : ECur s vc (w :: R) c0 p q u12 u34) :
    ECur s.step (newVc s.T s.d s.bm vc nx) R' (c0.map Sum.inl) (.inl p.1, .inl p.2)
      (.inl q.1, .inl q.2) u12 u34 := by
  have hft : fOf s.T s.d ≠ tOf s.T s.d := fun e => hp (I.isPass_iff.mpr e)
  have hvc := I.W.parts.hvc
  have hnx := I.W.parts.hnx
  have hcol : ∀ z, vc z = vc c0.j → s.row z = false := fun z hz => by
    rw [ThreadWalk.row_of_sameCycle I.W.inv.hrow ((hvc _ _).mpr hz)]; exact F0.rowj
  have hxt : vc (xOf s.T s.d) = vc (tOf s.T s.d) := (hvc _ _).mp (ThreadMap.sameCycle_xOf _ _)
  have keep : ∀ z, vc z = vc c0.j → (stage s.T s.d s.bm).left (.inl z) = .inl (s.T.left z) := by
    intro z hz
    have hr := hcol z hz
    refine ThreadMap.stage_left_old (fun e => hc (hz ▸ e ▸ rfl)) (fun e => hc (by rw [← hz, e, hxt]))
      (fun e => by rw [e, I.W.inv.rowL s.d (by simp)] at hr; exact Bool.noConfusion hr)
      (fun b0 hb e => by rw [e, (I.W.inv.last b0 hb).2.1] at hr; exact Bool.noConfusion hr)
  have hvj : newVc s.T s.d s.bm vc nx (.inl c0.j) = vc c0.j := ThreadParts.newVc_inl_of_ne hvc hc
  have vp1 : vc p.1 = vc c0.j := ((C.K p.1).mpr (.inl rfl)).2
  have vp2 : vc p.2 = vc c0.j := ((C.K p.2).mpr (.inr (.inl rfl))).2
  have vq1 : vc q.1 = vc c0.j := ((C.K q.1).mpr (.inr (.inr (.inl rfl)))).2
  have vq2 : vc q.2 = vc c0.j := ((C.K q.2).mpr (.inr (.inr (.inr rfl)))).2
  refine ⟨fun z' => ?_, ?_, C.op, C.sp, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, C.F, ?_⟩
  · show (newK s.isK z' = true ∧ newVc s.T s.d s.bm vc nx z' = newVc s.T s.d s.bm vc nx (.inl c0.j)) ↔ _
    rw [hvj, ThreadParts.char_old I.W.inv hvc hnx hc F0.rowj z']
    constructor
    · rintro ⟨z, rfl, hk, hv⟩
      rcases (C.K z).mp ⟨hk, hv⟩ with e | e | e | e <;> subst e <;>
        first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) |
          exact .inr (.inr (.inr rfl))
    · intro h
      rcases h with e | e | e | e <;> subst e
      · exact ⟨_, rfl, ((C.K p.1).mpr (.inl rfl)).1, vp1⟩
      · exact ⟨_, rfl, ((C.K p.2).mpr (.inr (.inl rfl))).1, vp2⟩
      · exact ⟨_, rfl, ((C.K q.1).mpr (.inr (.inr (.inl rfl)))).1, vq1⟩
      · exact ⟨_, rfl, ((C.K q.2).mpr (.inr (.inr (.inr rfl)))).1, vq2⟩
  · have := C.nd.map (Sum.inl_injective (β := Fin 6 × Bool))
    exact this
  · obtain ⟨a, b⟩ := C.P0 h
    refine ⟨?_, by rw [b]; rfl⟩
    show (stage s.T s.d s.bm).left (.inl p.1) = .inl p.2
    rw [keep p.1 vp1, a]
  · obtain ⟨a, b, c', hc', h1, h2, h3, h4⟩ := C.P1 h
    refine ⟨?_, ?_, c'.map Sum.inl, mem_step_cst hc', h1, ?_, ?_, by rw [h4]; rfl⟩
    rotate_left 2
    · show Sum.inl c'.f = Sum.inl c0.t; rw [h2]
    · show Sum.inl c'.t = Sum.inl c0.A; rw [h3]
    · show (stage s.T s.d s.bm).left (.inl p.1) ≠ .inl p.2
      rw [keep p.1 vp1]; exact fun e => a (Sum.inl_injective e)
    · show (stage s.T s.d s.bm).left (.inl p.2) ≠ .inl p.1
      rw [keep p.2 vp2]; exact fun e => b (Sum.inl_injective e)
  · obtain ⟨a, b⟩ := C.Q0 h
    refine ⟨?_, by rw [b]; rfl⟩
    show (stage s.T s.d s.bm).left (.inl q.1) = .inl q.2
    rw [keep q.1 vq1, a]
  · obtain ⟨a, b, c', hc', h1, h2, h3, h4⟩ := C.Q1 h
    refine ⟨?_, ?_, c'.map Sum.inl, mem_step_cst hc', h1, ?_, ?_, by rw [h4]; rfl⟩
    rotate_left 2
    · show Sum.inl c'.f = Sum.inl c0.A'; rw [h2]
    · show Sum.inl c'.t = Sum.inl c0.f; rw [h3]
    · show (stage s.T s.d s.bm).left (.inl q.1) ≠ .inl q.2
      rw [keep q.1 vq1]; exact fun e => a (Sum.inl_injective e)
    · show (stage s.T s.d s.bm).left (.inl q.2) ≠ .inl q.1
      rw [keep q.2 vq2]; exact fun e => b (Sum.inl_injective e)
  · intro pr hpr hv
    rw [step_d I] at hpr
    change newVc s.T s.d s.bm vc nx (zOf (stage s.T s.d s.bm) pr.1) =
      newVc s.T s.d s.bm vc nx (.inl c0.j) at hv
    rw [hvj] at hv
    have hjn := hnx c0.j
    obtain ⟨P, hP, h⟩ := new_corner I.W.inv hE hpr
    rcases h with ⟨e1, e2, h1, h2⟩ | ⟨e1, -, -⟩ | ⟨e1, -⟩ | ⟨e1, h1, h2⟩ | ⟨e1, -, -⟩
    · rw [e1] at hv
      by_cases hz : zOf s.T P.1 = fOf s.T s.d ∨ zOf s.T P.1 = tOf s.T s.d
      · simp [newVc, hz] at hv; omega
      · have hv' : vc (zOf s.T P.1) = vc c0.j := by simpa [newVc, hz] using hv
        obtain ⟨hfz, hcase⟩ := C.fut P (ThreadWalk.mem_pairs_cons hP) hv'
        refine ⟨hfz, ?_⟩
        show (stage s.T s.d s.bm).right pr.2 = _ ∧ zOf (stage s.T s.d s.bm) pr.1 = _ ∧ _ ∨
          (stage s.T s.d s.bm).right pr.2 = _ ∧ zOf (stage s.T s.d s.bm) pr.1 = _ ∧ _
        rw [e1, e2]
        rcases hcase with ⟨a, b, c⟩ | ⟨a, b, c⟩
        · left; exact ⟨by rw [a], by rw [b], c⟩
        · right; exact ⟨by rw [a], by rw [b], c⟩
    · rw [e1] at hv; simp [newVc] at hv; omega
    · rw [e1] at hv; simp [newVc] at hv; exact absurd hv.symm hc
    · rw [e1] at hv
      have hst : s.T.left (tOf s.T s.d) ≠ tOf s.T s.d := fun e => hft (by
        simp only [fOf]; rw [Equiv.symm_apply_eq]; exact e.symm)
      have hsf : s.T.left (tOf s.T s.d) ≠ fOf s.T s.d := fun e => h2 (h1.trans e)
      simp [newVc, hst, hsf] at hv
      have : vc (s.T.left (tOf s.T s.d)) = vc (tOf s.T s.d) :=
        ((hvc _ _).mp (ThreadMap.sameCycle_of_apply rfl)).symm
      exact absurd (hv.symm.trans this) hc
    · rw [e1] at hv; simp [newVc] at hv; omega

/-- **The new column vertex of a step**: its darts and its two pairs. -/
theorem step_new (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    (hp : ¬ s.IsPass) (hE : expandAll Sum.inl (ins s.T s.d) (w :: R) = .inl w :: R')
    (hmatch : s.newCst.fz = true → s.o (fOf s.T s.d) = s.o (tOf s.T s.d))
    (hsgtf : s.newCst.fz = true → s.sg (tOf s.T s.d) ≠ s.sg (fOf s.T s.d)) :
    EFix s.step (newVc s.T s.d s.bm vc nx) s.newCst ∧
      ECur s.step (newVc s.T s.d s.bm vc nx) R' s.newCst (.inl s.t, nd 2 false) (nd 4 false, .inl s.f)
        false false := by
  have hft : fOf s.T s.d ≠ tOf s.T s.d := fun e => hp (I.isPass_iff.mpr e)
  have h : StageHyp s.T s.d s.bm := I.W.inv.stage_hyp hft
  have hvc := I.W.parts.hvc
  have hnx := I.W.parts.hnx
  have ht := I.t_eq
  have hf := I.f_eq
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [State.step, State.newCst, newRow],
    by simp [State.step, State.newCst, newK], ?_⟩, ⟨fun z => ?_, ?_, ?_, ?_, fun h' => ?_, fun h' => ?_,
    fun h' => ?_, fun h' => ?_, fun _ => ⟨rfl, rfl⟩, ?_⟩⟩
  · show newSg s.T s.d s.sg (nd 2 false) = !newSg s.T s.d s.sg (.inl s.t)
    rw [ht]; simp [newSg]
  · show newSg s.T s.d s.sg (nd 4 false) = !newSg s.T s.d s.sg (.inl s.f)
    rw [hf]; simp [newSg]
  · show newSg s.T s.d s.sg (nd 1 false) = newSg s.T s.d s.sg (.inl s.t)
    rw [ht]; simp [newSg]
  · show newSg s.T s.d s.sg (nd 5 false) = newSg s.T s.d s.sg (.inl s.f)
    rw [hf]; simp [newSg]
  · intro hz
    show newSg s.T s.d s.sg (.inl s.t) ≠ newSg s.T s.d s.sg (.inl s.f)
    rw [ht, hf]; exact hsgtf hz
  · show newVc s.T s.d s.bm vc nx ((stage s.T s.d s.bm).right (nd 2 false)) =
      newVc s.T s.d s.bm vc nx ((stage s.T s.d s.bm).right (nd 1 false))
    rw [ThreadMap.st_right_stage, ThreadMap.withNew_right_inr, ThreadMap.withNew_right_inr]
    simp [newVc]
  · show newVc s.T s.d s.bm vc nx ((stage s.T s.d s.bm).right (nd 4 false)) =
      newVc s.T s.d s.bm vc nx ((stage s.T s.d s.bm).right (nd 5 false))
    rw [ThreadMap.st_right_stage, ThreadMap.withNew_right_inr, ThreadMap.withNew_right_inr]
    simp [newVc]
  · show newRow s.row ((stage s.T s.d s.bm).right (nd 2 false)) = true ∧
      newRow s.row ((stage s.T s.d s.bm).right (nd 4 false)) = true ∧
      newRow s.row ((stage s.T s.d s.bm).right (nd 1 false)) = true ∧
      newRow s.row ((stage s.T s.d s.bm).right (nd 5 false)) = true
    simp only [ThreadMap.st_right_stage, ThreadMap.withNew_right_inr]
    simp [newRow]
  · show (newK s.isK z = true ∧ newVc s.T s.d s.bm vc nx z = newVc s.T s.d s.bm vc nx (nd 0 true)) ↔ _
    have e0 : newVc s.T s.d s.bm vc nx (nd 0 true) = nx := by simp [newVc]
    rw [e0, ThreadParts.char_cl I.W.inv I.W.parts z, ht, hf]
    exact Iff.rfl
  · show [(Sum.inl s.t : s.D ⊕ (Fin 6 × Bool)), nd 2 false, nd 4 false, .inl s.f].Nodup
    rw [ht, hf]
    simp [Ne.symm hft]
  · show newO s.T s.d s.o (.inl s.t) = newO s.T s.d s.o (nd 2 false) ∧
      newO s.T s.d s.o (nd 4 false) = newO s.T s.d s.o (.inl s.f)
    rw [ht, hf]; simp [newO]
  · show newSg s.T s.d s.sg (.inl s.t) ≠ newSg s.T s.d s.sg (nd 2 false) ∧
      newSg s.T s.d s.sg (nd 4 false) ≠ newSg s.T s.d s.sg (.inl s.f)
    rw [ht, hf]; simp [newSg]
  · refine ⟨?_, rfl⟩
    show (stage s.T s.d s.bm).left (.inl s.t) = nd 2 false
    rw [ht]; exact ThreadMap.stage_left_t h
  · exact absurd h' (by simp)
  · refine ⟨?_, rfl⟩
    show (stage s.T s.d s.bm).left (nd 4 false) = .inl s.f
    rw [hf]; exact ThreadMap.stage_left_A'
  · exact absurd h' (by simp)
  · intro pr hpr hv
    rw [step_d I] at hpr
    change newVc s.T s.d s.bm vc nx (zOf (stage s.T s.d s.bm) pr.1) =
      newVc s.T s.d s.bm vc nx (nd 0 true) at hv
    have e0 : newVc s.T s.d s.bm vc nx (nd 0 true) = nx := by simp [newVc]
    rw [e0] at hv
    have hnb : s.newCst.fz = true → ∀ P ∈ pairs (w :: R),
        zOf s.T P.1 ≠ fOf s.T s.d ∧ zOf s.T P.1 ≠ s.T.left (tOf s.T s.d) := by
      intro hz P hP
      have hm := hmatch hz
      have := I.W.inv.nb (s.d, w) (by simp) (by rw [I.W.inv.right_w]; exact hm)
        (by rw [I.W.inv.right_w]; exact hft) P (ThreadWalk.mem_pairs_cons hP)
      rw [I.W.inv.right_w] at this
      exact this
    obtain ⟨P, hP, hc⟩ := new_corner I.W.inv hE hpr
    rcases hc with ⟨e1, -, h1, h2⟩ | ⟨e1, e2, h1⟩ | ⟨e1, -⟩ | ⟨e1, h1, h2⟩ | ⟨e1, e2, h1⟩
    · exfalso
      rw [e1] at hv
      have hz : ¬ (zOf s.T P.1 = fOf s.T s.d ∨ zOf s.T P.1 = tOf s.T s.d) := by
        rintro (e | e)
        · exact h1 e
        · exact I.W.inv.zOf_ne_t hP e
      have := hnx (zOf s.T P.1)
      simp [newVc, hz] at hv; omega
    · refine ⟨?_, .inr ⟨e2, by show zOf (stage s.T s.d s.bm) pr.1 = Sum.inl s.f; rw [e1, hf], rfl⟩⟩
      cases hz : s.newCst.fz
      · rfl
      · exact absurd h1 (hnb hz P hP).1
    · exfalso; rw [e1] at hv; simp [newVc] at hv; have := hnx (tOf s.T s.d); omega
    · exfalso
      rw [e1] at hv
      have hst : s.T.left (tOf s.T s.d) ≠ tOf s.T s.d := fun e => hft (by
        simp only [fOf]; rw [Equiv.symm_apply_eq]; exact e.symm)
      have hsf : s.T.left (tOf s.T s.d) ≠ fOf s.T s.d := fun e => h2 (h1.trans e)
      have := hnx (s.T.left (tOf s.T s.d))
      simp [newVc, hst, hsf] at hv; omega
    · refine ⟨?_, .inl ⟨by show (stage s.T s.d s.bm).right pr.2 = Sum.inl s.t; rw [e2, ht], e1, rfl⟩⟩
      cases hz : s.newCst.fz
      · rfl
      · exact absurd h1 (hnb hz P hP).2

theorem newCst_fz_true (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    {c0 : Cst s.D} (hc0 : c0 ∈ s.cst) (hc : vc c0.j = vc (tOf s.T s.d)) : s.newCst.fz = true := by
  show decide _ = true
  rw [decide_eq_true_eq]
  exact ⟨c0, hc0, (I.W.parts.hvc _ _).mpr (by rw [I.t_eq]; exact hc.symm)⟩

/-- In a column vertex with four solid darts, the dart before `f` is not `t`. -/
theorem x_ne_t_of_four (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    {y : s.D} (hy : vc y = vc (tOf s.T s.d)) (hyf : y ≠ fOf s.T s.d) (hyt : y ≠ tOf s.T s.d) :
    xOf s.T s.d ≠ tOf s.T s.d := by
  intro hx
  have hσt : s.T.left (tOf s.T s.d) = fOf s.T s.d := by rw [← hx, ThreadMap.left_xOf]
  have hσf := ThreadMap.left_fOf s.T s.d
  have hc : s.T.left.SameCycle (tOf s.T s.d) y := (I.W.parts.hvc _ _).mpr hy.symm
  obtain ⟨k, hk⟩ := hc.exists_nat_pow_eq
  have key : ∀ k : ℕ, (s.T.left ^ k) (tOf s.T s.d) = tOf s.T s.d ∨
      (s.T.left ^ k) (tOf s.T s.d) = fOf s.T s.d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with e | e <;> rw [e]
      · exact .inr hσt
      · exact .inl hσf
  rcases key k with e | e
  · exact hyt (hk.symm.trans e)
  · exact hyf (hk.symm.trans e)

/-- **The column vertex of a step at a new column vertex**: the pair of the
step is replaced by `B'`, `B`, and the other pair is kept. -/
theorem step_split (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    (hp : ¬ s.IsPass) (hE : expandAll Sum.inl (ins s.T s.d) (w :: R) = .inl w :: R')
    {c0 : Cst s.D} (hc0 : c0 ∈ s.cst) (hc : vc c0.j = vc (tOf s.T s.d)) (F0 : EFix s vc c0)
    {p q : s.D × s.D} {u12 u34 : Bool} (C : ECur s vc (w :: R) c0 p q u12 u34) :
    c0.fz = false ∧ s.o (fOf s.T s.d) = s.o (tOf s.T s.d) ∧ s.sg (tOf s.T s.d) ≠ s.sg (fOf s.T s.d) ∧
    ∃ p' q' u12' u34', ECur s.step (newVc s.T s.d s.bm vc nx) R' (c0.map Sum.inl) p' q' u12' u34' := by
  have hft : fOf s.T s.d ≠ tOf s.T s.d := fun e => hp (I.isPass_iff.mpr e)
  have h : StageHyp s.T s.d s.bm := I.W.inv.stage_hyp hft
  have hvc := I.W.parts.hvc
  have hnx := I.W.parts.hnx
  have hfz := newCst_fz_true I hc0 hc
  obtain ⟨hz0, hcase⟩ := C.fut (s.d, w) (by simp) hc.symm
  simp only [I.W.inv.right_w] at hcase
  have hz : zOf s.T s.d = tOf s.T s.d := rfl
  have hjf : c0.j ≠ fOf s.T s.d := fun e => by
    have := ThreadParts.PInv.f_K I.W.inv I.W.parts; rw [← e, F0.Kj] at this; exact Bool.noConfusion this
  have hjt : c0.j ≠ tOf s.T s.d := fun e => by
    have := ThreadParts.PInv.t_K I.W.parts; rw [← e, F0.Kj] at this; exact Bool.noConfusion this
  have hvj : newVc s.T s.d s.bm vc nx (.inl c0.j) = vc c0.j := by simp [newVc, hjf, hjt]
  have vK : ∀ z, z = p.1 ∨ z = p.2 ∨ z = q.1 ∨ z = q.2 → vc z = vc c0.j := fun z hz' => ((C.K z).mpr hz').2
  have hxt : vc (xOf s.T s.d) = vc (tOf s.T s.d) := (hvc _ _).mp (ThreadMap.sameCycle_xOf _ _)
  have hcolK : ∀ z, vc z = vc c0.j → s.row z = false := fun z hz' => by
    rw [ThreadWalk.row_of_sameCycle I.W.inv.hrow ((hvc _ _).mpr hz')]; exact F0.rowj
  -- old darts of the column away from `f`, `t`, `x`
  have keep : ∀ z, vc z = vc c0.j → z ≠ tOf s.T s.d → z ≠ xOf s.T s.d →
      (stage s.T s.d s.bm).left (.inl z) = .inl (s.T.left z) := by
    intro z hz' h1 h2
    have hr := hcolK z hz'
    exact ThreadMap.stage_left_old h1 h2
      (fun e => by rw [e, I.W.inv.rowL s.d (by simp)] at hr; exact Bool.noConfusion hr)
      (fun b0 hb e => by rw [e, (I.W.inv.last b0 hb).2.1] at hr; exact Bool.noConfusion hr)
  have hst : s.T.left (tOf s.T s.d) ≠ tOf s.T s.d := fun e => hft (by
    simp only [fOf]; rw [Equiv.symm_apply_eq]; exact e.symm)
  rcases hcase with ⟨ep1, ep2, hu12⟩ | ⟨eq1, eq2, hu34⟩
  · -- the step at the pair `p`
    obtain ⟨hσp, hpc⟩ := C.P0 hu12
    obtain ⟨n12, n13, n14, n23, n24, n34⟩ : p.1 ≠ p.2 ∧ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧
        p.2 ≠ q.2 ∧ q.1 ≠ q.2 := by
      have := C.nd; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at this; tauto
    rw [hz] at ep2
    have hx : xOf s.T s.d ≠ tOf s.T s.d :=
      x_ne_t_of_four I (y := q.1) (by rw [vK q.1 (by tauto), hc]) (by rw [ep1]; exact Ne.symm n13)
        (by rw [ep2]; exact Ne.symm n23)
    refine ⟨hz0, by rw [ep1, ep2]; exact C.op.1, by rw [ep1, ep2]; exact Ne.symm C.sp.1,
      (nd 5 false, nd 1 false), (.inl q.1, .inl q.2), true, u34, ⟨fun z' => ?_, ?_, ?_, ?_,
      fun h' => absurd h' (by simp), fun _ => ?_, fun h' => ?_, fun h' => ?_, fun h' => by simp [Cst.map, hz0] at h', ?_⟩⟩
    · show (newK s.isK z' = true ∧ newVc s.T s.d s.bm vc nx z' = newVc s.T s.d s.bm vc nx (.inl c0.j)) ↔ _
      rw [hvj, hc, ThreadParts.char_c I.W.inv hft I.W.parts z']
      constructor
      · rintro (⟨z0, rfl, hk, hv, h1, h2⟩ | e | e)
        · rcases (C.K z0).mp ⟨hk, hv.trans hc.symm⟩ with e | e | e | e
          · exact absurd (e.trans ep1.symm) h1
          · exact absurd (e.trans ep2.symm) h2
          · exact .inr (.inr (.inl (by rw [e])))
          · exact .inr (.inr (.inr (by rw [e])))
        · exact .inl e
        · exact .inr (.inl e)
      · rintro (e | e | e | e)
        · exact .inr (.inl e)
        · exact .inr (.inr e)
        · subst e
          obtain ⟨hk, hv⟩ := (C.K q.1).mpr (.inr (.inr (.inl rfl)))
          exact .inl ⟨q.1, rfl, hk, hv.trans hc, by rw [ep1]; exact Ne.symm n13,
            by rw [ep2]; exact Ne.symm n23⟩
        · subst e
          obtain ⟨hk, hv⟩ := (C.K q.2).mpr (.inr (.inr (.inr rfl)))
          exact .inl ⟨q.2, rfl, hk, hv.trans hc, by rw [ep1]; exact Ne.symm n14,
            by rw [ep2]; exact Ne.symm n24⟩
    · show [(nd 5 false : s.D ⊕ (Fin 6 × Bool)), nd 1 false, .inl q.1, .inl q.2].Nodup
      simp [n34]
    · show newO s.T s.d s.o (nd 5 false) = newO s.T s.d s.o (nd 1 false) ∧ s.o q.1 = s.o q.2
      refine ⟨?_, C.op.2⟩
      simp only [newO, Sum.elim_inr]
      rw [ep1, ep2]; simp [C.op.1]
    · show newSg s.T s.d s.sg (nd 5 false) ≠ newSg s.T s.d s.sg (nd 1 false) ∧ s.sg q.1 ≠ s.sg q.2
      refine ⟨?_, C.sp.2⟩
      simp only [newSg, Sum.elim_inr]
      rw [ep1, ep2]; simpa using C.sp.1
    · refine ⟨?_, ?_, s.newCst, List.mem_append_right _ (List.mem_singleton_self _), hfz, ?_, ?_, rfl⟩
      · show (stage s.T s.d s.bm).left (nd 5 false) ≠ nd 1 false
        rw [ThreadMap.stage_left_B' h]; simp
      · show (stage s.T s.d s.bm).left (nd 1 false) ≠ nd 5 false
        rw [ThreadMap.stage_left_B hx]; simp
      · show Sum.inl s.f = Sum.inl c0.t
        rw [I.f_eq, ep1, hpc]
      · show Sum.inl s.t = Sum.inl c0.A
        rw [I.t_eq, ep2, hpc]
    · obtain ⟨a, b⟩ := C.Q0 h'
      have hq1x : q.1 ≠ xOf s.T s.d := fun e => by
        apply n14; rw [← a, e, ThreadMap.left_xOf, ep1]
      refine ⟨?_, by rw [b]; rfl⟩
      show (stage s.T s.d s.bm).left (.inl q.1) = .inl q.2
      rw [keep q.1 (vK q.1 (by tauto)) (by rw [ep2]; exact Ne.symm n23) hq1x, a]
    · obtain ⟨a, b, c', hc', h1, h2, h3, h4⟩ := C.Q1 h'
      have kq : ∀ z, z = q.1 ∨ z = q.2 → ∀ y, s.T.left z ≠ y →
          (stage s.T s.d s.bm).left (.inl z) ≠ .inl y := by
        intro z hzq y hy
        by_cases hzx : z = xOf s.T s.d
        · rw [hzx, ThreadMap.stage_left_x hx]; simp
        · have hzt : z ≠ tOf s.T s.d := by
            rw [ep2]; rcases hzq with rfl | rfl
            · exact Ne.symm n23
            · exact Ne.symm n24
          rw [keep z (vK z (by tauto)) hzt hzx]; exact fun e => hy (Sum.inl_injective e)
      refine ⟨kq q.1 (.inl rfl) q.2 a, kq q.2 (.inr rfl) q.1 b, c'.map Sum.inl, mem_step_cst hc', h1,
        ?_, ?_, by rw [h4]; rfl⟩
      · show Sum.inl c'.f = Sum.inl c0.A'; rw [h2]
      · show Sum.inl c'.t = Sum.inl c0.f; rw [h3]
    · intro pr hpr hv
      rw [step_d I] at hpr
      change newVc s.T s.d s.bm vc nx (zOf (stage s.T s.d s.bm) pr.1) =
        newVc s.T s.d s.bm vc nx (.inl c0.j) at hv
      rw [hvj] at hv
      have hjn := hnx c0.j
      obtain ⟨P, hP, hcs⟩ := new_corner I.W.inv hE hpr
      have hP' := ThreadWalk.mem_pairs_cons (w := s.d) hP
      have htr : s.T.left (s.T.right P.2) = zOf s.T P.1 := I.W.inv.chain P hP'
      rcases hcs with ⟨e1, e2, h1, h2⟩ | ⟨e1, -, -⟩ | ⟨e1, h1⟩ | ⟨e1, h1, h2⟩ | ⟨e1, -, -⟩
      · rw [e1] at hv
        by_cases hzf : zOf s.T P.1 = fOf s.T s.d ∨ zOf s.T P.1 = tOf s.T s.d
        · simp [newVc, hzf] at hv; omega
        · have hv' : vc (zOf s.T P.1) = vc c0.j := by simpa [newVc, hzf] using hv
          obtain ⟨_, hcase'⟩ := C.fut P hP' hv'
          refine ⟨hz0, ?_⟩
          rcases hcase' with ⟨a, b, _⟩ | ⟨a, b, c⟩
          · exact absurd (b.trans ep2.symm) (I.W.inv.zOf_ne_t hP)
          · right
            refine ⟨?_, ?_, c⟩
            · show (stage s.T s.d s.bm).right pr.2 = _; rw [e2, a]
            · show zOf (stage s.T s.d s.bm) pr.1 = _; rw [e1, b]
      · rw [e1] at hv; simp [newVc] at hv; omega
      · exfalso
        have hv' : vc (zOf s.T P.1) = vc c0.j := by
          rw [h1, hc]; exact (hvc _ _).mp (ThreadMap.sameCycle_of_apply (ThreadMap.left_fOf _ _))
        obtain ⟨_, hcase'⟩ := C.fut P hP' hv'
        rcases hcase' with ⟨a, b, _⟩ | ⟨a, b, _⟩
        · exact hft (h1.symm.trans (b.trans ep2.symm))
        · exact n14 (ep1 ▸ (h1.symm.trans b))
      · exfalso
        have hv' : vc (zOf s.T P.1) = vc c0.j := by
          rw [h1, hc]; exact ((hvc _ _).mp (ThreadMap.sameCycle_of_apply rfl)).symm
        obtain ⟨_, hcase'⟩ := C.fut P hP' hv'
        rcases hcase' with ⟨a, b, _⟩ | ⟨a, b, _⟩
        · exact hst (h1.symm.trans (b.trans ep2.symm))
        · have : s.T.left q.1 = s.T.left (tOf s.T s.d) := by rw [← a, htr, h1]
          exact n23 (ep2 ▸ (s.T.left.injective this).symm)
      · rw [e1] at hv; simp [newVc] at hv; omega
  · -- the step at the pair `q`
    obtain ⟨hσq, hqc⟩ := C.Q0 hu34
    obtain ⟨n12, n13, n14, n23, n24, n34⟩ : p.1 ≠ p.2 ∧ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧
        p.2 ≠ q.2 ∧ q.1 ≠ q.2 := by
      have := C.nd; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at this; tauto
    rw [hz] at eq2
    have hx : xOf s.T s.d ≠ tOf s.T s.d :=
      x_ne_t_of_four I (y := p.1) (by rw [vK p.1 (by tauto), hc]) (by rw [eq1]; exact n13)
        (by rw [eq2]; exact n14)
    refine ⟨hz0, by rw [eq1, eq2]; exact C.op.2, by rw [eq1, eq2]; exact Ne.symm C.sp.2,
      (.inl p.1, .inl p.2), (nd 5 false, nd 1 false), u12, true, ⟨fun z' => ?_, ?_, ?_, ?_,
      fun h' => ?_, fun h' => ?_, fun h' => absurd h' (by simp), fun _ => ?_,
      fun h' => by simp [Cst.map, hz0] at h', ?_⟩⟩
    · show (newK s.isK z' = true ∧ newVc s.T s.d s.bm vc nx z' = newVc s.T s.d s.bm vc nx (.inl c0.j)) ↔ _
      rw [hvj, hc, ThreadParts.char_c I.W.inv hft I.W.parts z']
      constructor
      · rintro (⟨z0, rfl, hk, hv, h1, h2⟩ | e | e)
        · rcases (C.K z0).mp ⟨hk, hv.trans hc.symm⟩ with e | e | e | e
          · exact .inl (by rw [e])
          · exact .inr (.inl (by rw [e]))
          · exact absurd (e.trans eq1.symm) h1
          · exact absurd (e.trans eq2.symm) h2
        · exact .inr (.inr (.inl e))
        · exact .inr (.inr (.inr e))
      · rintro (e | e | e | e)
        · subst e
          obtain ⟨hk, hv⟩ := (C.K p.1).mpr (.inl rfl)
          exact .inl ⟨p.1, rfl, hk, hv.trans hc, by rw [eq1]; exact n13, by rw [eq2]; exact n14⟩
        · subst e
          obtain ⟨hk, hv⟩ := (C.K p.2).mpr (.inr (.inl rfl))
          exact .inl ⟨p.2, rfl, hk, hv.trans hc, by rw [eq1]; exact n23, by rw [eq2]; exact n24⟩
        · exact .inr (.inl e)
        · exact .inr (.inr e)
    · show [(Sum.inl p.1 : s.D ⊕ (Fin 6 × Bool)), .inl p.2, nd 5 false, nd 1 false].Nodup
      simp [n12]
    · show s.o p.1 = s.o p.2 ∧ newO s.T s.d s.o (nd 5 false) = newO s.T s.d s.o (nd 1 false)
      refine ⟨C.op.1, ?_⟩
      simp only [newO, Sum.elim_inr]
      rw [eq1, eq2]; simp [C.op.2]
    · show s.sg p.1 ≠ s.sg p.2 ∧ newSg s.T s.d s.sg (nd 5 false) ≠ newSg s.T s.d s.sg (nd 1 false)
      refine ⟨C.sp.1, ?_⟩
      simp only [newSg, Sum.elim_inr]
      rw [eq1, eq2]; simpa using C.sp.2
    · obtain ⟨a, b⟩ := C.P0 h'
      have hp1x : p.1 ≠ xOf s.T s.d := fun e => by
        apply n23; rw [← a, e, ThreadMap.left_xOf, eq1]
      refine ⟨?_, by rw [b]; rfl⟩
      show (stage s.T s.d s.bm).left (.inl p.1) = .inl p.2
      rw [keep p.1 (vK p.1 (by tauto)) (by rw [eq2]; exact n14) hp1x, a]
    · obtain ⟨a, b, c', hc', h1, h2, h3, h4⟩ := C.P1 h'
      have kp : ∀ z, z = p.1 ∨ z = p.2 → ∀ y, s.T.left z ≠ y →
          (stage s.T s.d s.bm).left (.inl z) ≠ .inl y := by
        intro z hzp y hy
        by_cases hzx : z = xOf s.T s.d
        · rw [hzx, ThreadMap.stage_left_x hx]; simp
        · have hzt : z ≠ tOf s.T s.d := by
            rw [eq2]; rcases hzp with rfl | rfl
            · exact n14
            · exact n24
          rw [keep z (vK z (by tauto)) hzt hzx]; exact fun e => hy (Sum.inl_injective e)
      refine ⟨kp p.1 (.inl rfl) p.2 a, kp p.2 (.inr rfl) p.1 b, c'.map Sum.inl, mem_step_cst hc', h1,
        ?_, ?_, by rw [h4]; rfl⟩
      · show Sum.inl c'.f = Sum.inl c0.t; rw [h2]
      · show Sum.inl c'.t = Sum.inl c0.A; rw [h3]
    · refine ⟨?_, ?_, s.newCst, List.mem_append_right _ (List.mem_singleton_self _), hfz, ?_, ?_, rfl⟩
      · show (stage s.T s.d s.bm).left (nd 5 false) ≠ nd 1 false
        rw [ThreadMap.stage_left_B' h]; simp
      · show (stage s.T s.d s.bm).left (nd 1 false) ≠ nd 5 false
        rw [ThreadMap.stage_left_B hx]; simp
      · show Sum.inl s.f = Sum.inl c0.A'
        rw [I.f_eq, eq1, hqc]
      · show Sum.inl s.t = Sum.inl c0.f
        rw [I.t_eq, eq2, hqc]
    · intro pr hpr hv
      rw [step_d I] at hpr
      change newVc s.T s.d s.bm vc nx (zOf (stage s.T s.d s.bm) pr.1) =
        newVc s.T s.d s.bm vc nx (.inl c0.j) at hv
      rw [hvj] at hv
      have hjn := hnx c0.j
      obtain ⟨P, hP, hcs⟩ := new_corner I.W.inv hE hpr
      have hP' := ThreadWalk.mem_pairs_cons (w := s.d) hP
      have htr : s.T.left (s.T.right P.2) = zOf s.T P.1 := I.W.inv.chain P hP'
      rcases hcs with ⟨e1, e2, h1, h2⟩ | ⟨e1, -, -⟩ | ⟨e1, h1⟩ | ⟨e1, h1, h2⟩ | ⟨e1, -, -⟩
      · rw [e1] at hv
        by_cases hzf : zOf s.T P.1 = fOf s.T s.d ∨ zOf s.T P.1 = tOf s.T s.d
        · simp [newVc, hzf] at hv; omega
        · have hv' : vc (zOf s.T P.1) = vc c0.j := by simpa [newVc, hzf] using hv
          obtain ⟨_, hcase'⟩ := C.fut P hP' hv'
          refine ⟨hz0, ?_⟩
          rcases hcase' with ⟨a, b, c⟩ | ⟨a, b, _⟩
          · left
            refine ⟨?_, ?_, c⟩
            · show (stage s.T s.d s.bm).right pr.2 = _; rw [e2, a]
            · show zOf (stage s.T s.d s.bm) pr.1 = _; rw [e1, b]
          · exact absurd (b.trans eq2.symm) (I.W.inv.zOf_ne_t hP)
      · rw [e1] at hv; simp [newVc] at hv; omega
      · exfalso
        have hv' : vc (zOf s.T P.1) = vc c0.j := by
          rw [h1, hc]; exact (hvc _ _).mp (ThreadMap.sameCycle_of_apply (ThreadMap.left_fOf _ _))
        obtain ⟨_, hcase'⟩ := C.fut P hP' hv'
        rcases hcase' with ⟨a, b, _⟩ | ⟨a, b, _⟩
        · exact n23 (eq1 ▸ (h1.symm.trans b)).symm
        · exact hft (h1.symm.trans (b.trans eq2.symm))
      · exfalso
        have hv' : vc (zOf s.T P.1) = vc c0.j := by
          rw [h1, hc]; exact ((hvc _ _).mp (ThreadMap.sameCycle_of_apply rfl)).symm
        obtain ⟨_, hcase'⟩ := C.fut P hP' hv'
        rcases hcase' with ⟨a, b, _⟩ | ⟨a, b, _⟩
        · have : s.T.left p.1 = s.T.left (tOf s.T s.d) := by rw [← a, htr, h1]
          exact n14 (eq2 ▸ (s.T.left.injective this))
        · exact hst (h1.symm.trans (b.trans eq2.symm))
      · rw [e1] at hv; simp [newVc] at hv; omega

end Step

namespace EInv

variable {s : State D₀} {base r0i rEnd nx : ℕ} {vc rowIdx : s.D → ℕ}
  {VL : List (s.D × Thread.Part Unit ℕ)} {R : List s.D} {Hist : ℕ → List (Thread.Part Unit ℕ)}
  {fs ts : ℕ → Thread.Edge} {aD : List s.D} {w : s.D}

/-- **A pass keeps the invariant of the new column vertices.** -/
theorem pass (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD) (hp : s.IsPass)
    (E : EInv s vc (w :: R)) : EInv s.pass vc R := by
  have hft := I.isPass_iff.mp hp
  have hw : w = s.T.left s.d := by
    rw [← I.w_eq, hft]; exact I.W.inv.inv _
  have hd' : s.pass.d = w := by show s.e = w; rw [I.e_eq, hw]
  refine ⟨E.dist, fun c hc => ?_, fun c hc => ?_⟩
  · have F := E.fix c hc
    exact ⟨F.sgA, F.sgA', F.sgB, F.sgB', F.sgtf, F.rowA, F.row_a', F.rowj, F.Kj, F.rowAB⟩
  obtain ⟨p, q, u12, u34, C⟩ := E.cur c hc
  refine ⟨p, q, u12, u34, C.K, C.nd, C.op, C.sp, C.P0, C.P1, C.Q0, C.Q1, C.F, fun pr hpr => ?_⟩
  rw [hd'] at hpr
  exact C.fut pr (ThreadWalk.mem_pairs_cons hpr)

end EInv

namespace EInv

variable {s : State D₀} {base r0i rEnd nx : ℕ} {vc rowIdx : s.D → ℕ}
  {VL : List (s.D × Thread.Part Unit ℕ)} {R : List s.D} {Hist : ℕ → List (Thread.Part Unit ℕ)}
  {fs ts : ℕ → Thread.Edge} {aD : List s.D} {w : s.D}
  {R' : List (s.D ⊕ (Fin 6 × Bool))}

/-- **A step keeps the invariant of the new column vertices.** -/
theorem step (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    (hp : ¬ s.IsPass) (E : EInv s vc (w :: R))
    (hE : expandAll Sum.inl (ins s.T s.d) (w :: R) = .inl w :: R') :
    EInv s.step (newVc s.T s.d s.bm vc nx) R' := by
  have hft : fOf s.T s.d ≠ tOf s.T s.d := fun e => hp (I.isPass_iff.mpr e)
  have hnx := I.W.parts.hnx
  have hrf := I.W.inv.row_f
  have hrt := I.W.inv.row_t
  have vcK : ∀ z, s.isK z = false → newVc s.T s.d s.bm vc nx (.inl z) = vc z := by
    intro z hz
    have h1 : z ≠ fOf s.T s.d := fun e => by
      have := ThreadParts.PInv.f_K I.W.inv I.W.parts; rw [← e, hz] at this; exact Bool.noConfusion this
    have h2 : z ≠ tOf s.T s.d := fun e => by
      have := ThreadParts.PInv.t_K I.W.parts; rw [← e, hz] at this; exact Bool.noConfusion this
    simp [newVc, h1, h2]
  have vcR : ∀ z, s.row z = true → newVc s.T s.d s.bm vc nx (.inl z) = vc z := by
    intro z hz
    have h1 : z ≠ fOf s.T s.d := fun e => by rw [e, hrf] at hz; exact Bool.noConfusion hz
    have h2 : z ≠ tOf s.T s.d := fun e => by rw [e, hrt] at hz; exact Bool.noConfusion hz
    simp [newVc, h1, h2]
  have hmem : ∀ c ∈ s.step.cst, (∃ c0 ∈ s.cst, c = c0.map Sum.inl) ∨ c = s.newCst := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc; exact .inl ⟨c0, hc0, rfl⟩
    · exact .inr (List.mem_singleton.mp hc)
  -- the split column vertex, if the step is at a new column vertex
  have hnew : s.newCst.fz = true → ∃ c0 ∈ s.cst, vc c0.j = vc (tOf s.T s.d) := by
    intro hz
    have : ∃ c ∈ s.cst, s.T.left.SameCycle s.t c.j := by
      simpa [State.newCst] using hz
    obtain ⟨c0, hc0, hsc⟩ := this
    rw [I.t_eq] at hsc
    exact ⟨c0, hc0, ((I.W.parts.hvc _ _).mp hsc).symm⟩
  have hmatch : s.newCst.fz = true → s.o (fOf s.T s.d) = s.o (tOf s.T s.d) ∧
      s.sg (tOf s.T s.d) ≠ s.sg (fOf s.T s.d) := by
    intro hz
    obtain ⟨c0, hc0, hc⟩ := hnew hz
    obtain ⟨p, q, u12, u34, C⟩ := E.cur c0 hc0
    obtain ⟨-, a, b, -⟩ := step_split (R' := R') I hp hE hc0 hc (E.fix c0 hc0) C
    exact ⟨a, b⟩
  obtain ⟨Fn, Cn⟩ := step_new I hp hE (fun hz => (hmatch hz).1) (fun hz => (hmatch hz).2)
  refine ⟨?_, fun c hc => ?_, fun c hc => ?_⟩
  · show (s.cst.map (Cst.map Sum.inl) ++ [s.newCst]).Pairwise fun (c c' : Cst (s.D ⊕ (Fin 6 × Bool))) =>
      newVc s.T s.d s.bm vc nx c.j ≠ newVc s.T s.d s.bm vc nx c'.j
    rw [List.pairwise_append, List.pairwise_map]
    refine ⟨E.dist.imp_of_mem fun {a b} ha hb hab => ?_, List.pairwise_singleton _ _, ?_⟩
    · show newVc s.T s.d s.bm vc nx (.inl a.j) ≠ newVc s.T s.d s.bm vc nx (.inl b.j)
      rw [vcK _ (E.fix a ha).Kj, vcK _ (E.fix b hb).Kj]; exact hab
    · intro a ha b hb
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_singleton.mp hb]
      show newVc s.T s.d s.bm vc nx (.inl c0.j) ≠ newVc s.T s.d s.bm vc nx (nd 0 true)
      rw [vcK _ (E.fix c0 hc0).Kj]
      have := hnx c0.j
      simp [newVc]; omega
  · rcases hmem c hc with ⟨c0, hc0, rfl⟩ | rfl
    · have F := E.fix c0 hc0
      obtain ⟨r1, r2, r3, r4⟩ := F.rowAB
      refine ⟨F.sgA, F.sgA', F.sgB, F.sgB', F.sgtf, ?_, ?_, F.rowj, F.Kj, ?_⟩
      rotate_left 2
      · show newRow s.row ((stage s.T s.d s.bm).right (.inl c0.A)) = true ∧
          newRow s.row ((stage s.T s.d s.bm).right (.inl c0.A')) = true ∧
          newRow s.row ((stage s.T s.d s.bm).right (.inl c0.B)) = true ∧
          newRow s.row ((stage s.T s.d s.bm).right (.inl c0.B')) = true
        simp only [ThreadMap.st_right_stage, ThreadMap.withNew_right_inl]
        exact F.rowAB
      · show newVc s.T s.d s.bm vc nx ((stage s.T s.d s.bm).right (.inl c0.A)) =
          newVc s.T s.d s.bm vc nx ((stage s.T s.d s.bm).right (.inl c0.B))
        rw [ThreadMap.st_right_stage, ThreadMap.withNew_right_inl, ThreadMap.withNew_right_inl,
          vcR _ r1, vcR _ r3]; exact F.rowA
      · show newVc s.T s.d s.bm vc nx ((stage s.T s.d s.bm).right (.inl c0.A')) =
          newVc s.T s.d s.bm vc nx ((stage s.T s.d s.bm).right (.inl c0.B'))
        rw [ThreadMap.st_right_stage, ThreadMap.withNew_right_inl, ThreadMap.withNew_right_inl,
          vcR _ r2, vcR _ r4]; exact F.row_a'
    · exact Fn
  · rcases hmem c hc with ⟨c0, hc0, rfl⟩ | rfl
    · obtain ⟨p, q, u12, u34, C⟩ := E.cur c0 hc0
      by_cases hc : vc c0.j = vc (tOf s.T s.d)
      · obtain ⟨-, -, -, h⟩ := step_split (R' := R') I hp hE hc0 hc (E.fix c0 hc0) C
        exact h
      · exact ⟨_, _, _, _, step_other I hp hE hc (E.fix c0 hc0) C⟩
    · exact ⟨_, _, _, _, Cn⟩

end EInv

/-! ### Along the walk -/

/-- The invariant of the walk together with the invariant of the new column
vertices. -/
def InvE (s : State D₀) : Prop :=
  ∃ (base r0i rEnd nx : ℕ) (vc rowIdx : s.D → ℕ) (VL : List (s.D × Thread.Part Unit ℕ)) (R : List s.D)
    (Hist : ℕ → List (Thread.Part Unit ℕ)) (fs ts : ℕ → Thread.Edge) (aD : List s.D),
    RunInv s base r0i rEnd nx vc rowIdx VL R Hist fs ts aD ∧ EInv s vc R

theorem InvE.move {s : State D₀} (I : InvE s) : InvE s.move := by
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, E⟩ := I
  by_cases hE : s.Ended
  · rw [move_ended hE]; exact ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, E⟩
  · obtain ⟨w, R, rfl⟩ : ∃ w R0, R = w :: R0 := by
      cases hR : R with
      | nil => exact absurd (I.ended_iff.mpr hR) hE
      | cons w R0 => exact ⟨w, R0, rfl⟩
    by_cases hp : s.IsPass
    · have hm : s.move = s.pass := by simp [State.move, hE, hp]
      rw [hm]
      exact ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, (I.pass_spec hp).1,
        E.pass I hp⟩
    · have hm : s.move = s.step := by simp [State.move, hE, hp]
      obtain ⟨R', VL', I', -, hE'⟩ := I.step_spec hp
      rw [hm]
      exact ⟨_, _, _, _, _, _, VL', R', _, _, _, _, I', E.step I hp hE'⟩

variable (G : Gadget)

theorem walk_invE (n : ℕ) : InvE (walk G n) := by
  induction n with
  | zero => exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, start_runInv G, start_eInv G _ _⟩
  | succ n ih => rw [walk_succ]; exact ih.move

/-- **A step at a new column vertex** `c*` is made at the corner of one
of the two pairs of `c*` (consecutive darts of the rotation, not split
before), and `c*` was made at a column vertex of the gadget, that is, a new
column vertex made at a new column vertex is never split. -/
theorem walk_step_at_pair {n : ℕ} {s : State G.D} (hs : walk G n = s) (hE : ¬ s.Ended)
    (hp : ¬ s.IsPass) {c : Cst s.D} (hc : c ∈ s.cst) (hct : s.T.left.SameCycle s.t c.j) :
    c.fz = false ∧ ((s.f = c.t ∧ s.t = c.A) ∨ (s.f = c.A' ∧ s.t = c.f)) := by
  subst hs
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, E⟩ := walk_invE G n
  generalize walk G n = s at *
  obtain ⟨w, R, rfl⟩ : ∃ w R0, R = w :: R0 := by
    cases hR : R with
    | nil => exact absurd (I.ended_iff.mpr hR) hE
    | cons w R0 => exact ⟨w, R0, rfl⟩
  obtain ⟨p, q, u12, u34, C⟩ := E.cur c hc
  have hv : vc (zOf s.T (s.d, w).1) = vc c.j := by
    show vc (tOf s.T s.d) = vc c.j
    rw [← I.t_eq]; exact (I.W.parts.hvc _ _).mp hct
  obtain ⟨hz, hcase⟩ := C.fut (s.d, w) (by simp) hv
  simp only [I.W.inv.right_w] at hcase
  refine ⟨hz, ?_⟩
  rw [I.f_eq, I.t_eq]
  rcases hcase with ⟨a, b, u⟩ | ⟨a, b, u⟩
  · obtain ⟨-, e⟩ := C.P0 u
    rw [e] at a b; exact .inl ⟨a, b⟩
  · obtain ⟨-, e⟩ := C.Q0 u
    rw [e] at a b; exact .inr ⟨a, b⟩

/-- A new column vertex `V` with exactly the four solid darts of the pairs
`x` and `y`, each of an edge and a conjugate edge. -/
def Link (s : State D₀) (V : s.D) (x y : s.D × s.D) : Prop :=
  (∀ z, (s.isK z = true ∧ s.T.left.SameCycle z V) ↔ (z = x.1 ∨ z = x.2 ∨ z = y.1 ∨ z = y.2)) ∧
    [x.1, x.2, y.1, y.2].Nodup ∧ s.sg x.1 ≠ s.sg x.2 ∧ s.sg y.1 ≠ s.sg y.2

/-- Two pairs of edges go to the same two rows. -/
def SameRows (s : State D₀) (a b : s.D × s.D) : Prop :=
  (s.T.left.SameCycle (s.T.right a.1) (s.T.right b.1) ∧
      s.T.left.SameCycle (s.T.right a.2) (s.T.right b.2)) ∨
    (s.T.left.SameCycle (s.T.right a.1) (s.T.right b.2) ∧
      s.T.left.SameCycle (s.T.right a.2) (s.T.right b.1))

end SymPlGH.Paper.Walk
