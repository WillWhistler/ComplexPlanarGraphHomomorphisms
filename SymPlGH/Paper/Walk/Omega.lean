module

public import SymPlGH.Paper.Walk.FaceEnd

/-!
# The walk on the plane map: the face `Ω` along the walk

`OPart` carries the invariant `ThreadFace.OmegaInv` of the face `Ω` of the
corner `b₁` of `r₀` along the walk, from the first step on. When the walk
will end at `d₀` after passes before the first step, the invariant is kept
for the future extended by the entering darts of these passes (`tail`):
the walk with the extended future is the walk that starts at the corner of
the first step, and the passes of the tail are never changed by a step.
Before the first step `OPart` records the passes made so far.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Walk

open SymPlGH.Source SymPlGH.Hardness.Sorted
open SymPlGH.Hardness.Sorted.ThreadMap (stage tOf fOf xOf nd StageHyp)
open SymPlGH.Hardness.Sorted.ThreadWalk (pairs zOf weight expandAll ins newRow newO tauP tauPath)
open SymPlGH.Hardness.Sorted.ThreadFace (phi)
open SymPlGH.Hardness.Sorted.ThreadParts (newK newSg newVc newRowIdx edgeOf)

/-! ### Futures with passes at the end -/

section Lists

variable {γ δ : Type}

theorem expandAll_of_nil (emb : γ → δ) (ins : γ → List δ) :
    ∀ l : List γ, (∀ u ∈ l.dropLast, ins u = []) → expandAll emb ins l = l.map emb
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    rw [ThreadWalk.expandAll_cons_cons, h a (by simp), List.nil_append,
      expandAll_of_nil emb ins (b :: l) fun u hu => h u (RunInv.dropLast_sub hu)]
    rfl

theorem expandAll_append_of_nil (emb : γ → δ) (ins : γ → List δ) :
    ∀ (l : List γ) (hl : l ≠ []) (m : List γ), (∀ u ∈ (l.getLast hl :: m).dropLast, ins u = []) →
      expandAll emb ins (l ++ m) = expandAll emb ins l ++ m.map emb
  | [], hl, _, _ => absurd rfl hl
  | [a], _, m, h => by
    cases m with
    | nil => rfl
    | cons b m =>
      show expandAll emb ins (a :: b :: m) = _
      rw [ThreadWalk.expandAll_cons_cons, h a (by simp), List.nil_append,
        expandAll_of_nil emb ins (b :: m) fun u hu => h u (by simpa using RunInv.dropLast_sub hu)]
      rfl
  | a :: b :: l, _, m, h => by
    show expandAll emb ins (a :: ((b :: l) ++ m)) = _
    rw [show a :: ((b :: l) ++ m) = a :: b :: (l ++ m) from rfl, ThreadWalk.expandAll_cons_cons,
      ThreadWalk.expandAll_cons_cons]
    have ih := expandAll_append_of_nil emb ins (b :: l) (List.cons_ne_nil _ _) m (by
      intro u hu; apply h u; rwa [List.getLast_cons (List.cons_ne_nil _ _)])
    rw [show b :: (l ++ m) = (b :: l) ++ m from rfl, ih]
    simp

end Lists

variable {D : Type} [Fintype D] [DecidableEq D] {β : Type} [DecidableEq β]

/-- A step inserts nothing into the transition of a column vertex with one
dart. -/
theorem ins_nil_of_single {T : PermutationSystem D} {d u : D} (hft : fOf T d ≠ tOf T d)
    (hu : T.left (tOf T u) = tOf T u) : ins T d u = [] := by
  have hz : zOf T u = tOf T u := rfl
  have h1 : zOf T u ≠ fOf T d := by
    intro e
    rw [hz] at e
    have := hu
    rw [e, ThreadMap.left_fOf] at this
    exact hft this.symm
  have h2 : zOf T u ≠ T.left (tOf T d) := by
    intro e
    rw [hz] at e
    have := hu
    rw [e] at this
    have h3 : T.left (tOf T d) = tOf T d := T.left.injective this
    apply hft
    simp only [fOf]; rw [Equiv.symm_apply_eq]; exact h3.symm
  unfold ins
  simp [h1, h2]

/-- **The corners of the passes**: along a future of passes, the face steps
twice from the corner of each entering dart to the corner of the next. -/
theorem pass_arc {T : PermutationSystem D} (hinv : Function.Involutive T.right) :
    ∀ (L : List D) (d : D), (∀ p ∈ pairs (d :: L), ThreadWalk.Trans T p.1 p.2) →
      (∀ u ∈ (d :: L).dropLast, T.left (tOf T u) = tOf T u) →
      (phi T ^ (2 * L.length)) (T.left d) = T.left ((d :: L).getLast (List.cons_ne_nil _ _)) ∧
      ∀ j < 2 * L.length, ∃ u ∈ (d :: L).dropLast,
        (phi T ^ j) (T.left d) = T.left u ∨ (phi T ^ j) (T.left d) = tOf T u
  | [], d, _, _ => ⟨by simp, fun j hj => by simp at hj⟩
  | w :: L, d, hch, hp => by
    have hpd := hp d (by simp)
    have hw : w = T.left d := by
      have ht := ThreadWalk.trans_eq hinv (hch (d, w) (by simp))
      simp only at ht
      rw [ht]
      have : fOf T d = tOf T d := by
        simp only [fOf]; rw [Equiv.symm_apply_eq]; exact hpd.symm
      rw [this]; exact hinv _
    have e1 : phi T (T.left d) = tOf T d := by
      simp only [phi, Equiv.Perm.mul_apply]; exact hpd
    have e2 : phi T (tOf T d) = T.left w := by
      simp only [phi, Equiv.Perm.mul_apply, tOf]; rw [hinv, hw]
    obtain ⟨ih1, ih2⟩ := pass_arc hinv L w (fun p hp' => hch p (ThreadWalk.mem_pairs_cons hp'))
      (fun u hu => hp u (RunInv.dropLast_sub hu))
    have e12 : (phi T ^ 2) (T.left d) = T.left w := by
      rw [pow_two, Equiv.Perm.mul_apply, e1, e2]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [List.length_cons, show 2 * (L.length + 1) = 2 * L.length + 2 by ring, pow_add,
        Equiv.Perm.mul_apply, e12, ih1, List.getLast_cons (List.cons_ne_nil _ _)]
    · rcases Nat.lt_or_ge j 2 with h | h
      · refine ⟨d, by simp, ?_⟩
        interval_cases j
        · left; simp
        · right; simpa using e1
      · obtain ⟨u, hu, hu'⟩ := ih2 (j - 2) (by simp at hj; omega)
        refine ⟨u, RunInv.dropLast_sub hu, ?_⟩
        rw [show j = (j - 2) + 2 by omega, pow_add, Equiv.Perm.mul_apply, e12]
        exact hu'

/-- After a step, the transition of a column vertex with one dart is kept. -/
theorem stage_single {T : PermutationSystem D} {row : D → Bool} {o : D → β} {bm : Option D}
    {d w : D} {R : List D} (I : ThreadWalk.Inv T row o bm d (w :: R)) (hft : fOf T d ≠ tOf T d)
    {u : D} (hru : row u = true) (hud : u ≠ d) (hub : ∀ b0, bm = some b0 → u ≠ b0)
    (hcol : row (tOf T u) = false) (hu : T.left (tOf T u) = tOf T u) :
    tOf (stage T d bm) (.inl u) = .inl (tOf T u) ∧
      (stage T d bm).left (.inl (tOf T u)) = .inl (tOf T u) := by
  have hrt := I.row_t
  have hrx := I.row_x
  have hut : u ≠ tOf T d := fun e => by rw [e, hrt] at hru; exact Bool.noConfusion hru
  have hux : u ≠ xOf T d := fun e => by rw [e, hrx] at hru; exact Bool.noConfusion hru
  constructor
  · show (stage T d bm).right ((stage T d bm).left (.inl u)) = _
    rw [ThreadMap.stage_left_old hut hux hud hub, ThreadMap.st_right_stage,
      ThreadMap.withNew_right_inl]; rfl
  · have h1 : tOf T u ≠ tOf T d := by
      intro e; apply hft
      rw [e] at hu
      simp only [fOf]; rw [Equiv.symm_apply_eq]; exact hu.symm
    have h2 : tOf T u ≠ xOf T d := by
      intro e
      apply ThreadWalk.f_ne_x hft
      rw [← ThreadMap.left_xOf, ← e, hu, e]
    have h3 : tOf T u ≠ d := fun e => by
      rw [e, I.rowL d (by simp)] at hcol; exact Bool.noConfusion hcol
    have h4 : ∀ b0, bm = some b0 → tOf T u ≠ b0 := fun b0 hb e => by
      rw [e, (I.last b0 hb).2.1] at hcol; exact Bool.noConfusion hcol
    rw [ThreadMap.stage_left_old h1 h2 h3 h4, hu]

theorem pairs_concat {γ : Type} : ∀ (l : List γ) (hl : l ≠ []) (b : γ),
    pairs (l ++ [b]) = pairs l ++ [(l.getLast hl, b)]
  | [], hl, _ => absurd rfl hl
  | [a], _, b => rfl
  | a :: a' :: l, _, b => by
    show pairs (a :: a' :: (l ++ [b])) = _
    rw [ThreadWalk.pairs_cons_cons, ThreadWalk.pairs_cons_cons,
      show a' :: (l ++ [b]) = (a' :: l) ++ [b] from rfl, pairs_concat (a' :: l) (List.cons_ne_nil _ _) b,
      List.getLast_cons (List.cons_ne_nil _ _)]
    rfl

/-! ### The invariant of `Ω` along the walk -/

variable {D₀ : Type} [DecidableEq D₀]

/-- The invariant of `Ω` after the first step (see `OPart`). -/
abbrev PostBody (s : State D₀) (R : List s.D) : Prop :=
  ∃ (tail : List s.D) (b0 b1 w21 cEnd : s.D) (Sh : List s.D),
    s.bm = some b0 ∧ s.r0 = some b1 ∧ s.w21 = some w21 ∧ s.T.left.SameCycle w21 s.d0 ∧
    ThreadWalk.Inv s.T s.row s.o s.bm s.d (R ++ tail) ∧
    ThreadFace.OmegaInv s.T s.row s.d b0 b1 w21 (s.T.left s.d2) cEnd (R ++ tail) Sh ∧
    (∀ u ∈ tail, u ∈ s.past ∧ s.row u = true) ∧
    (tail ≠ [] → (s.d :: R).getLast (List.cons_ne_nil _ _) = s.d0) ∧
    (∀ u ∈ ((s.d :: R).getLast (List.cons_ne_nil _ _) :: tail).dropLast,
      s.T.left (tOf s.T u) = tOf s.T u ∧ s.row (tOf s.T u) = false) ∧
    ((s.d :: R).getLast (List.cons_ne_nil _ _) = s.d2 → cEnd = s.T.left s.d2 ∧ tail = []) ∧
    ((s.d :: R).getLast (List.cons_ne_nil _ _) = s.d0 → cEnd = w21)

/-- **The face `Ω` along the walk.** Before the first step: the corner of
the entering dart and the corner of `d₂` lie on one face, the origins are
the darts themselves, and the moves made so far are passes at column
vertices with one dart, from `d₀` on. After it: the invariant of `Ω`
(`ThreadFace.OmegaInv`, with `b₁` the dart of `r₀`, `ϖ₂₁` the dotted dart of
the first inserted equality, at `x₁`, and `s₂` the corner of `d₂`) for the
future extended by `tail`, the entering darts of the passes before the first
step when the walk ends at `d₀` after such passes, and empty otherwise. -/
structure OPart (s : State D₀) (R : List s.D) : Prop where
  pre : s.steps = 0 → (phi s.T).SameCycle (s.T.left s.d) (s.T.left s.d2) ∧ Function.Injective s.o ∧
    (s.d :: s.past).getLast (List.cons_ne_nil _ _) = s.d0 ∧
    (∀ u ∈ s.d :: s.past, s.row u = true) ∧
    ∀ p ∈ pairs (s.d :: s.past).reverse, p.2 = s.T.left p.1 ∧
      s.T.left (tOf s.T p.1) = tOf s.T p.1 ∧ s.row (tOf s.T p.1) = false
  post : 1 ≤ s.steps → PostBody s R

theorem start_oPart (G : Gadget) : OPart (start G) (tauPath G.T G.d0 (nRet G)) := by
  refine ⟨fun _ => ⟨G.hface, Function.injective_id, rfl, ?_, ?_⟩, fun h => absurd h (by simp [start])⟩
  · intro u hu
    change u ∈ [G.d0] at hu
    rw [List.mem_singleton.mp hu]; exact G.hd0
  · intro p hp
    change p ∈ pairs [G.d0] at hp
    exact absurd hp List.not_mem_nil

namespace OPart

variable {s : State D₀} {base r0i rEnd nx : ℕ} {vc rowIdx : s.D → ℕ}
  {VL : List (s.D × Thread.Part Unit ℕ)} {R : List s.D} {Hist : ℕ → List (Thread.Part Unit ℕ)}
  {fs ts : ℕ → Thread.Edge} {aD : List s.D} {w : s.D}

/-- **A pass keeps the invariant of `Ω`.** -/
theorem pass (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    (O : OPart s (w :: R)) (hp : s.IsPass) : OPart s.pass R := by
  have hft := I.isPass_iff.mp hp
  have hpl : s.T.left (tOf s.T s.d) = tOf s.T s.d := by
    have := ThreadMap.left_fOf s.T s.d; rwa [hft] at this
  have hw : w = s.T.left s.d := by
    rw [← I.w_eq, hft]; exact I.W.inv.inv _
  have hd' : s.pass.d = w := by show s.e = w; rw [I.e_eq, hw]
  constructor
  · intro h0
    have h0' : s.steps = 0 := h0
    obtain ⟨hf, hinj, hl, hr, hpr⟩ := O.pre h0'
    refine ⟨?_, hinj, ?_, ?_, ?_⟩
    · show (phi s.T).SameCycle (s.T.left s.e) (s.T.left s.d2)
      rw [I.e_eq]; exact ThreadMap.pass_face s.T I.W.inv.inv hpl hf
    · show (s.e :: s.d :: s.past).getLast _ = s.d0
      rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact hl
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · show s.row s.e = true
        rw [I.e_eq, I.W.inv.hrow]; exact hr s.d (by simp)
      · exact hr u hu
    · show ∀ p ∈ pairs (s.e :: s.d :: s.past).reverse, p.2 = s.T.left p.1 ∧
        s.T.left (tOf s.T p.1) = tOf s.T p.1 ∧ s.row (tOf s.T p.1) = false
      rw [List.reverse_cons, pairs_concat _ (by simp)]
      intro p hp'
      rcases List.mem_append.mp hp' with hp' | hp'
      · exact hpr p hp'
      · simp only [List.mem_singleton] at hp'
        subst hp'
        simp only [List.getLast_reverse, List.head_cons]
        exact ⟨I.e_eq, hpl, I.W.inv.row_t⟩
  · intro h1
    have h1' : 1 ≤ s.steps := h1
    obtain ⟨tail, b0, b1, w21, cEnd, Sh, hb, hr0, hw21, hwx, Ie, Om, ht1, ht2, ht3, ht4, ht5⟩ :=
      O.post h1'
    have hlast : (s.pass.d :: R).getLast (List.cons_ne_nil _ _) =
        (s.d :: w :: R).getLast (List.cons_ne_nil _ _) := by
      simp only [hd']; rw [List.getLast_cons (List.cons_ne_nil _ _)]; rfl
    obtain ⟨Ie', -⟩ := ThreadWalk.pass_step Ie hpl
    have Om' := ThreadFace.OmegaInv.pass Ie Om hpl
    refine ⟨tail, b0, b1, w21, cEnd, Sh ++ [tOf s.T s.d, s.T.left w], hb, hr0, hw21, hwx, ?_, ?_,
      fun u hu => ⟨List.mem_cons_of_mem _ (ht1 u hu).1, (ht1 u hu).2⟩, ?_, ?_, ?_, ?_⟩
    · rw [hd']; exact Ie'
    · rw [hd']; exact Om'
    · intro h; rw [hlast]; exact ht2 h
    · rw [hlast]; exact ht3
    · rw [hlast]; exact ht4
    · rw [hlast]; exact ht5

end OPart

namespace OPart

variable {s : State D₀} {base r0i rEnd nx : ℕ} {vc rowIdx : s.D → ℕ}
  {VL : List (s.D × Thread.Part Unit ℕ)} {R : List s.D} {Hist : ℕ → List (Thread.Part Unit ℕ)}
  {fs ts : ℕ → Thread.Edge} {aD : List s.D} {w : s.D}

theorem getLast_not_mem_dropLast {γ : Type} {l : List γ} (hl : l ≠ []) (hn : l.Nodup) :
    l.getLast hl ∉ l.dropLast := by
  intro hm
  have := List.dropLast_append_getLast hl
  rw [← this, List.nodup_append] at hn
  exact hn.2.2 _ hm _ (by simp) rfl

theorem mem_dropLast_fst {γ : Type} {l : List γ} {u : γ} (hu : u ∈ l.dropLast) :
    ∃ p ∈ pairs l, p.1 = u := by
  rw [← ThreadWalk.map_fst_pairs] at hu
  obtain ⟨p, hp, e⟩ := List.mem_map.mp hu
  exact ⟨p, hp, e⟩

/-- The future extended by passes: the expansion by a step. -/
theorem ext_expand (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    (hp : ¬ s.IsPass) {R' : List (s.D ⊕ (Fin 6 × Bool))}
    (hE : expandAll Sum.inl (ins s.T s.d) (w :: R) = .inl w :: R') (tail : List s.D)
    (hpass : ∀ u ∈ ((s.d :: w :: R).getLast (List.cons_ne_nil _ _) :: tail).dropLast,
      s.T.left (tOf s.T u) = tOf s.T u) :
    expandAll Sum.inl (ins s.T s.d) (w :: (R ++ tail)) = .inl w :: (R' ++ tail.map Sum.inl) := by
  have hft : fOf s.T s.d ≠ tOf s.T s.d := fun e => hp (I.isPass_iff.mpr e)
  rw [show w :: (R ++ tail) = (w :: R) ++ tail from rfl,
    expandAll_append_of_nil Sum.inl (ins s.T s.d) (w :: R) (List.cons_ne_nil _ _) tail, hE]
  · rfl
  · intro u hu
    rw [← List.getLast_cons (a := s.d) (List.cons_ne_nil w R)] at hu
    exact ins_nil_of_single hft (hpass u hu)

/-- The last future entering dart after a step. -/
theorem step_last (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    {R' : List (s.D ⊕ (Fin 6 × Bool))}
    (hE : expandAll Sum.inl (ins s.T s.d) (w :: R) = .inl w :: R') :
    (s.step.d :: R').getLast (List.cons_ne_nil _ _) =
      Sum.inl ((s.d :: w :: R).getLast (List.cons_ne_nil _ _)) := by
  have e := ThreadRun.getLast?_expandAll Sum.inl (ins s.T s.d) w R
  rw [hE, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at e
  have e' := Option.some_injective _ e
  show ((Sum.inl (s.T.right s.f) : s.D ⊕ (Fin 6 × Bool)) :: R').getLast (List.cons_ne_nil _ _) = _
  simp only [I.f_eq, I.w_eq]
  rw [e', List.getLast_cons (List.cons_ne_nil w R)]

/-- Rows keep their vertices through a step. -/
theorem vc_row (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD) {base' r0i' rEnd' : ℕ}
    {rowIdx' : s.step.D → ℕ} {VL' : List (s.step.D × Thread.Part Unit ℕ)} {R' : List s.step.D}
    {Hist' : ℕ → List (Thread.Part Unit ℕ)} {fs' ts' : ℕ → Thread.Edge} {aD' : List s.step.D}
    (I' : RunInv s.step base' r0i' rEnd' (nx + 3) (newVc s.T s.d s.bm vc nx) rowIdx' VL' R' Hist' fs' ts'
      aD') {a b : s.D} (ha : s.row a = true) (hb : s.row b = true) (hab : s.T.left.SameCycle a b) :
    (stage s.T s.d s.bm).left.SameCycle (.inl a) (.inl b) := by
  have hv := I'.W.parts.hvc
  change ∀ x y, (stage s.T s.d s.bm).left.SameCycle x y ↔ _ at hv
  rw [hv]
  have hrt := I.W.inv.row_t
  have hrf := I.W.inv.row_f
  have h1 : a ≠ fOf s.T s.d := fun e => by rw [e, hrf] at ha; exact Bool.noConfusion ha
  have h2 : a ≠ tOf s.T s.d := fun e => by rw [e, hrt] at ha; exact Bool.noConfusion ha
  have h3 : b ≠ fOf s.T s.d := fun e => by rw [e, hrf] at hb; exact Bool.noConfusion hb
  have h4 : b ≠ tOf s.T s.d := fun e => by rw [e, hrt] at hb; exact Bool.noConfusion hb
  simp only [newVc, h1, h2, h3, h4, or_self, ite_false]
  exact (I.W.parts.hvc a b).mp hab

end OPart

namespace OPart

variable {s : State D₀} {base r0i rEnd nx : ℕ} {vc rowIdx : s.D → ℕ}
  {VL : List (s.D × Thread.Part Unit ℕ)} {R : List s.D} {Hist : ℕ → List (Thread.Part Unit ℕ)}
  {fs ts : ℕ → Thread.Edge} {aD : List s.D} {w : s.D}

/-- The invariant of `Ω` after a step, from the extended future and the new
invariant of `Ω`. -/
theorem post_assemble (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    (hp : ¬ s.IsPass) {R' : List (s.D ⊕ (Fin 6 × Bool))}
    (hE : expandAll Sum.inl (ins s.T s.d) (w :: R) = .inl w :: R') (tail : List s.D)
    (Iext : ThreadWalk.Inv s.T s.row s.o s.bm s.d (w :: (R ++ tail)))
    (hpass : ∀ u ∈ ((s.d :: w :: R).getLast (List.cons_ne_nil _ _) :: tail).dropLast,
      s.T.left (tOf s.T u) = tOf s.T u ∧ s.row (tOf s.T u) = false)
    (htail : ∀ u ∈ tail, u ∈ s.d :: s.past)
    (ht2 : tail ≠ [] → (s.d :: w :: R).getLast (List.cons_ne_nil _ _) = s.d0)
    {b1' w21' cEnd' : s.D ⊕ (Fin 6 × Bool)} {Sh' : List (s.D ⊕ (Fin 6 × Bool))}
    (Om' : ThreadFace.OmegaInv (stage s.T s.d s.bm) (newRow s.row) (.inl w) (nd 5 true) b1' w21'
      (.inl (s.T.left s.d2)) cEnd' (R' ++ tail.map Sum.inl) Sh')
    (hr0' : s.step.r0 = some b1') (hw21' : s.step.w21 = some w21')
    (hwx' : (stage s.T s.d s.bm).left.SameCycle w21' (.inl s.d0))
    (hc4 : (s.d :: w :: R).getLast (List.cons_ne_nil _ _) = s.d2 →
      cEnd' = .inl (s.T.left s.d2) ∧ tail = [])
    (hc5 : (s.d :: w :: R).getLast (List.cons_ne_nil _ _) = s.d0 → cEnd' = w21') :
    PostBody s.step R' := by
  have hft : fOf s.T s.d ≠ tOf s.T s.d := fun e => hp (I.isPass_iff.mpr e)
  have hd' : s.step.d = .inl w := by
    show Sum.inl (s.T.right s.f) = _; rw [I.f_eq, I.w_eq]
  have hlast := step_last I hE
  have hb0 : ∀ b0, s.bm = some b0 → s.d2 ≠ b0 := fun b0 hb => (I.thr b0 hb).2.2.2.2.2.2.symm
  have hs2' : s.step.T.left s.step.d2 = .inl (s.T.left s.d2) := by
    show (stage s.T s.d s.bm).left (.inl s.d2) = _
    have hr2 := I.rows.2
    have h1 : s.d2 ≠ tOf s.T s.d := fun e => by rw [e, I.W.inv.row_t] at hr2; exact Bool.noConfusion hr2
    have h2 : s.d2 ≠ xOf s.T s.d := fun e => by rw [e, I.W.inv.row_x] at hr2; exact Bool.noConfusion hr2
    rw [ThreadMap.stage_left_old h1 h2 (Ne.symm (I.d_ne_d2 (List.cons_ne_nil _ _))) hb0]
  have hEext := ext_expand I hp hE tail fun u hu => (hpass u hu).1
  obtain ⟨R'', hR'', Ie', -⟩ := Iext.stage_step hft
  have hRR : R'' = R' ++ tail.map Sum.inl := (List.cons.inj (hR''.symm.trans hEext)).2
  have hLmem : (s.d :: w :: R).getLast (List.cons_ne_nil _ _) ∈ w :: R := by
    rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact List.getLast_mem _
  have hsub : ∀ u ∈ ((s.d :: w :: R).getLast (List.cons_ne_nil _ _) :: tail).dropLast,
      u ∈ (w :: (R ++ tail)).dropLast := by
    intro u hu
    cases tail with
    | nil => simp at hu
    | cons a t =>
      rw [show w :: (R ++ a :: t) = (w :: R) ++ a :: t from rfl,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)] at hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact List.mem_append_left _ hLmem
      · exact List.mem_append_right _ hu
  refine ⟨tail.map Sum.inl, nd 5 true, b1', w21', cEnd', Sh', rfl, hr0', hw21', hwx', ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · show ThreadWalk.Inv (stage s.T s.d s.bm) (newRow s.row) (newO s.T s.d s.o) (some (nd 5 true))
      (Sum.inl (s.T.right s.f)) (R' ++ tail.map Sum.inl)
    simp only [I.f_eq, I.w_eq]; rw [hRR] at Ie'; exact Ie'
  · rw [hs2']
    show ThreadFace.OmegaInv (stage s.T s.d s.bm) (newRow s.row) (Sum.inl (s.T.right s.f)) (nd 5 true)
      b1' w21' (.inl (s.T.left s.d2)) cEnd' (R' ++ tail.map Sum.inl) Sh'
    simp only [I.f_eq, I.w_eq]; exact Om'
  · intro u hu
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
    refine ⟨List.mem_map_of_mem (htail u0 hu0), ?_⟩
    show s.row u0 = true
    exact Iext.rowL u0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hu0)))
  · intro hne
    rw [hlast]
    have : tail ≠ [] := fun h => hne (by rw [h]; rfl)
    show _ = Sum.inl s.d0
    rw [ht2 this]
  · rw [hlast]
    intro u hu
    have hu' : u ∈ (((s.d :: w :: R).getLast (List.cons_ne_nil _ _) :: tail).map Sum.inl).dropLast := hu
    rw [← List.map_dropLast] at hu'
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu'
    obtain ⟨hfix, hcol⟩ := hpass u0 hu0
    have hm := hsub u0 hu0
    have hru : s.row u0 = true := Iext.rowL u0 (List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hm))
    have hud : u0 ≠ s.d := fun e => Iext.head (e ▸ hm)
    have hub : ∀ b0, s.bm = some b0 → u0 ≠ b0 := fun b0 hb e =>
      (Iext.last b0 hb).1 (e ▸ List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hm))
    obtain ⟨e1, e2⟩ := stage_single Iext hft hru hud hub hcol hfix
    show (stage s.T s.d s.bm).left (tOf (stage s.T s.d s.bm) (.inl u0)) =
      tOf (stage s.T s.d s.bm) (.inl u0) ∧ newRow s.row (tOf (stage s.T s.d s.bm) (.inl u0)) = false
    rw [e1, e2]; exact ⟨rfl, hcol⟩
  · rw [hlast]
    intro h2
    obtain ⟨a, b⟩ := hc4 (Sum.inl_injective h2)
    rw [hs2', b]; exact ⟨a, rfl⟩
  · rw [hlast]
    intro h0
    exact hc5 (Sum.inl_injective h0)

end OPart

namespace OPart

variable {s : State D₀} {base r0i rEnd nx : ℕ} {vc rowIdx : s.D → ℕ}
  {VL : List (s.D × Thread.Part Unit ℕ)} {R : List s.D} {Hist : ℕ → List (Thread.Part Unit ℕ)}
  {fs ts : ℕ → Thread.Edge} {aD : List s.D} {w : s.D}

theorem mem_pairs_append {γ : Type} {A B : List γ} (hA : A ≠ []) {p : γ × γ} (hp : p ∈ pairs (A ++ B)) :
    p ∈ pairs A ∨ p ∈ pairs (A.getLast hA :: B) := by
  cases B with
  | nil => rw [List.append_nil] at hp; exact .inl hp
  | cons b B =>
    rw [ThreadWalk.pairs_append, pairs_concat A hA] at hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact .inl hp
      · simp only [List.mem_singleton] at hp; subst hp; right; simp
    · right; exact ThreadWalk.mem_pairs_cons hp

/-- **The future extended by the passes before the first step.** -/
theorem inv_ext_first (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    (O : OPart s (w :: R)) (h0 : s.steps = 0) (hbm : s.bm = none)
    (hL : (s.d :: w :: R).getLast (List.cons_ne_nil _ _) = s.d0) (hdd : s.d ≠ s.d0) :
    (s.d :: s.past).reverse = s.d0 :: (s.d :: s.past).reverse.tail ∧
    (s.d :: s.past).reverse.tail ≠ [] ∧
    ThreadWalk.Inv s.T s.row s.o s.bm s.d (w :: (R ++ (s.d :: s.past).reverse.tail)) ∧
    (w :: (R ++ (s.d :: s.past).reverse.tail)).getLast (List.cons_ne_nil _ _) = s.d := by
  obtain ⟨hf, hinj, hl, hr, hpr⟩ := O.pre h0
  set tail := (s.d :: s.past).reverse.tail with htail
  have hne : (s.d :: s.past).reverse ≠ [] := by simp
  have hrev : (s.d :: s.past).reverse = s.d0 :: tail := by
    have hh : (s.d :: s.past).reverse.head hne = s.d0 := by rw [List.head_reverse]; exact hl
    rw [htail, ← hh]; exact (List.cons_head_tail hne).symm
  have hnd : (s.d0 :: tail).Nodup := by
    rw [← hrev]; exact List.nodup_reverse.mpr (List.nodup_cons.mpr ⟨I.dPast (List.cons_ne_nil _ _),
      I.pastNodup⟩)
  have htne : tail ≠ [] := by
    intro h
    rw [h] at hrev
    have := congrArg List.reverse hrev
    simp at this
    exact hdd this.1
  have htlast : tail.getLast htne = s.d := by
    have e1 : (s.d :: s.past).reverse.getLast hne = s.d := by rw [List.getLast_reverse]; rfl
    have e2 : (s.d0 :: tail).getLast (List.cons_ne_nil _ _) = tail.getLast htne :=
      List.getLast_cons htne
    rw [← e2]
    have : (s.d :: s.past).reverse.getLast hne = (s.d0 :: tail).getLast (List.cons_ne_nil _ _) := by
      simp only [hrev]
    rw [← this, e1]
  have hsub : ∀ u ∈ tail, u ∈ s.d :: s.past := by
    intro u hu
    have : u ∈ (s.d :: s.past).reverse := by rw [hrev]; exact List.mem_cons_of_mem _ hu
    exact List.mem_reverse.mp this
  have hd0t : s.d0 ∉ tail := (List.nodup_cons.mp hnd).1
  have hpairs : ∀ p ∈ pairs (s.d :: w :: (R ++ tail)), p ∈ pairs (s.d :: w :: R) ∨
      p ∈ pairs (s.d :: s.past).reverse := by
    intro p hp
    rcases mem_pairs_append (A := s.d :: w :: R) (B := tail) (List.cons_ne_nil _ _) hp with h | h
    · exact .inl h
    · right; rw [hL] at h; rw [hrev]; exact h
  refine ⟨hrev, htne, ⟨I.W.inv.plane, I.W.inv.inv, I.W.inv.fix, I.W.inv.hrow, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases hpairs p hp with h | h
    · exact I.W.inv.chain p h
    · obtain ⟨e1, e2, -⟩ := hpr p h
      show s.T.left (s.T.right p.2) = s.T.right (s.T.left p.1)
      rw [e1]; exact e2
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact I.W.inv.rowL _ (by simp)
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact I.W.inv.rowL _ (by simp)
      · rcases List.mem_append.mp hu with hu | hu
        · exact I.W.inv.rowL u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
        · exact hr u (hsub u hu)
  · intro p hp
    rcases hpairs p hp with h | h
    · exact I.W.inv.colL p h
    · exact (hpr p h).2.2
  · show ((w :: R) ++ tail).Nodup
    refine List.nodup_append.mpr ⟨I.W.inv.nodup, (List.nodup_cons.mp hnd).2, ?_⟩
    intro a ha b hb e
    subst e
    rcases List.mem_cons.mp (hsub a hb) with e | hp
    · exact hdd (e ▸ I.d_eq_of_mem (e ▸ ha))
    · exact hd0t (I.pastFut a hp ha ▸ hb)
  · show s.d ∉ ((w :: R) ++ tail).dropLast
    rw [List.dropLast_append_of_ne_nil htne]
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hdd (I.d_eq_of_mem hm)
    · exact getLast_not_mem_dropLast htne (List.nodup_cons.mp hnd).2 (htlast ▸ hm)
  · intro b0 hb; rw [hbm] at hb; cases hb
  · intro p _ heq hne'; exact absurd (hinj heq) hne'
  · show ((w :: R) ++ tail).getLast _ = s.d
    rw [List.getLast_append_of_ne_nil _ htne]; exact htlast

end OPart

namespace OPart

variable {s : State D₀} {base r0i rEnd nx : ℕ} {vc rowIdx : s.D → ℕ}
  {VL : List (s.D × Thread.Part Unit ℕ)} {R : List s.D} {Hist : ℕ → List (Thread.Part Unit ℕ)}
  {fs ts : ℕ → Thread.Edge} {aD : List s.D} {w : s.D}

/-- **A step keeps the invariant of `Ω`.** -/
theorem step (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    (O : OPart s (w :: R)) (hp : ¬ s.IsPass) {R' : List (s.D ⊕ (Fin 6 × Bool))}
    (hE : expandAll Sum.inl (ins s.T s.d) (w :: R) = .inl w :: R') {base' r0i' rEnd' : ℕ}
    {rowIdx' : s.step.D → ℕ} {VL' : List (s.step.D × Thread.Part Unit ℕ)}
    {Hist' : ℕ → List (Thread.Part Unit ℕ)} {fs' ts' : ℕ → Thread.Edge} {aD' : List s.step.D}
    (I' : RunInv s.step base' r0i' rEnd' (nx + 3) (newVc s.T s.d s.bm vc nx) rowIdx' VL' R' Hist' fs' ts'
      aD') : OPart s.step R' := by
  have hft : fOf s.T s.d ≠ tOf s.T s.d := fun e => hp (I.isPass_iff.mpr e)
  have h : StageHyp s.T s.d s.bm := I.W.inv.stage_hyp hft
  have hdd2 := I.d_ne_d2 (List.cons_ne_nil w R)
  have hs2d : s.T.left s.d2 ≠ s.T.left s.d := fun e => hdd2 (s.T.left.injective e).symm
  have hrs2 : s.row (s.T.left s.d2) = true := by rw [I.W.inv.hrow]; exact I.rows.2
  refine ⟨fun h0 => absurd h0 (Nat.succ_ne_zero _), fun _ => ?_⟩
  by_cases h0 : s.steps = 0
  · have hbm : s.bm = none := by
      cases hb : s.bm with
      | none => rfl
      | some b0 => exact absurd (I.W.thread b0 hb).2 (by omega)
    obtain ⟨hf, hinj, hl, hr, hpr⟩ := O.pre h0
    obtain ⟨hc, hdp, hpp, hst, hw21n, hr0n, hx⟩ := I.pre0 h0
    have hr0' : s.step.r0 = some (nd 1 true) := by
      show some (s.r0.elim (nd 1 true) Sum.inl) = _; rw [hr0n]; rfl
    have hw21' : s.step.w21 = some (nd 3 false) := by
      show some (s.w21.elim (nd 3 false) Sum.inl) = _; rw [hw21n]; rfl
    have hwx' : (stage s.T s.d s.bm).left.SameCycle (nd 3 false) (.inl s.d0) :=
      (ThreadMap.sameCycle_of_apply (ThreadMap.stage_left_d h)).symm.trans
        (vc_row I I' (I.W.inv.rowL s.d (by simp)) I.rows.1 hc)
    have Ibm : ThreadWalk.Inv s.T s.row s.o none s.d (w :: R) := hbm ▸ I.W.inv
    have h02 : s.d0 ≠ s.d2 := fun e => hx (e ▸ Equiv.Perm.SameCycle.refl _ _)
    have hncR : ∀ u ∈ (s.d :: w :: R).dropLast, s.T.left u ≠ s.T.left s.d2 := by
      intro u hu e
      have e' := s.T.left.injective e
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)] at hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hdd2 e'
      · exact (I.notEnd u hu).2 e'
    rcases I.lastIn with hL | hL
    · by_cases hdd : s.d = s.d0
      · have Om' := ThreadFace.OmegaInv.first Ibm hft hf hs2d hrs2 hncR (cEnd' := nd 3 false)
          (.inl ⟨by rw [hL, hdd], rfl⟩) hE
        refine post_assemble I hp hE [] (by rw [List.append_nil]; exact I.W.inv) (by simp) (by simp)
          (by simp) (by rw [hbm, List.map_nil, List.append_nil]; exact Om') hr0' hw21' hwx' ?_
          (fun _ => rfl)
        intro e; exact absurd (hL.symm.trans e) h02
      · obtain ⟨hrev, htne, Iext, hlast⟩ := inv_ext_first I O h0 hbm hL hdd
        set tail := (s.d :: s.past).reverse.tail with htail
        have hpass : ∀ u ∈ ((s.d :: w :: R).getLast (List.cons_ne_nil _ _) :: tail).dropLast,
            s.T.left (tOf s.T u) = tOf s.T u ∧ s.row (tOf s.T u) = false := by
          intro u hu
          rw [hL, ← hrev] at hu
          obtain ⟨p, hp', rfl⟩ := mem_dropLast_fst hu
          exact (hpr p hp').2
        have hEext := ext_expand I hp hE tail fun u hu => (hpass u hu).1
        have hsub : ∀ u ∈ tail, u ∈ s.d :: s.past := by
          intro u hu
          have : u ∈ (s.d :: s.past).reverse := by rw [hrev]; exact List.mem_cons_of_mem _ hu
          exact List.mem_reverse.mp this
        have hnc : ∀ u ∈ (s.d :: w :: (R ++ tail)).dropLast, s.T.left u ≠ s.T.left s.d2 := by
          intro u hu e
          have e' := s.T.left.injective e
          have hu' := List.mem_of_mem_dropLast hu
          rcases List.mem_cons.mp hu' with rfl | hu'
          · exact hdd2 e'
          · have hu'' : u ∈ (w :: R) ++ tail := hu'
            rcases List.mem_append.mp hu'' with hu'' | hu''
            · rw [← List.dropLast_append_getLast (List.cons_ne_nil w R)] at hu''
              rcases List.mem_append.mp hu'' with hu'' | hu''
              · exact (I.notEnd u hu'').2 e'
              · simp only [List.mem_singleton] at hu''
                rw [← List.getLast_cons (a := s.d) (List.cons_ne_nil w R), hL] at hu''
                exact h02 (hu''.symm.trans e')
            · rcases List.mem_cons.mp (hsub u hu'') with e2 | e2
              · exact hdd2 (e2 ▸ e')
              · exact I.d2Past (e' ▸ e2)
        have Iext' : ThreadWalk.Inv s.T s.row s.o none s.d (w :: (R ++ tail)) := hbm ▸ Iext
        have Om' := ThreadFace.OmegaInv.first Iext' hft hf hs2d hrs2 hnc (cEnd' := nd 3 false)
          (.inl ⟨by rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact hlast, rfl⟩) hEext
        refine post_assemble I hp hE tail Iext hpass hsub (fun _ => hL) (by rw [hbm]; exact Om') hr0' hw21'
          hwx' ?_ (fun _ => rfl)
        intro e; exact absurd (hL.symm.trans e) h02
    · have Om' := ThreadFace.OmegaInv.first Ibm hft hf hs2d hrs2 hncR (cEnd' := .inl (s.T.left s.d2))
        (.inr ⟨by rw [hL]; exact Ne.symm hdd2, by rw [hL], rfl⟩) hE
      refine post_assemble I hp hE [] (by rw [List.append_nil]; exact I.W.inv) (by simp) (by simp)
        (by simp) (by rw [hbm, List.map_nil, List.append_nil]; exact Om') hr0' hw21' hwx'
        (fun _ => ⟨rfl, rfl⟩) ?_
      intro e; exact absurd (e.symm.trans hL) h02
  · obtain ⟨tail, b0, b1, w21, cEnd, Sh, hb, hr0, hw21, hwx, Ie, Om, ht1, ht2, ht3, ht4, ht5⟩ :=
      O.post (by omega)
    have Ie2 : ThreadWalk.Inv s.T s.row s.o s.bm s.d (w :: (R ++ tail)) := Ie
    have Om2 : ThreadFace.OmegaInv s.T s.row s.d b0 b1 w21 (s.T.left s.d2) cEnd (w :: (R ++ tail)) Sh := Om
    have hEext := ext_expand I hp hE tail fun u hu => (ht3 u hu).1
    have Om' := ThreadFace.OmegaInv.stage Ie2 hb hft Om2 hEext
    obtain ⟨w0, r, hw0, -, -, a2, -⟩ := I.w21 (by omega)
    have hww : w0 = w21 := Option.some_injective _ (hw0.symm.trans hw21)
    subst hww
    refine post_assemble I hp hE tail Ie2 ht3 (fun u hu => List.mem_cons_of_mem _ (ht1 u hu).1) ht2 Om'
      ?_ ?_ (vc_row I I' a2 I.rows.1 hwx) ?_ ?_
    · show some (s.r0.elim (nd 1 true) Sum.inl) = _; rw [hr0]; rfl
    · show some (s.w21.elim (nd 3 false) Sum.inl) = _; rw [hw21]; rfl
    · intro e; obtain ⟨a, b⟩ := ht4 e; rw [a, b]; exact ⟨rfl, rfl⟩
    · intro e; rw [ht5 e]

end OPart

end SymPlGH.Paper.Walk
