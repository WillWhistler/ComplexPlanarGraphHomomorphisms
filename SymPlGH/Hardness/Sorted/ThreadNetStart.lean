module

public import SymPlGH.Hardness.Sorted.ThreadRecord
public import SymPlGH.Hardness.Sorted.ThreadSortedGadget
public import SymPlGH.Geometry.PlaneRowsPorts

/-!
# Thread: the threaded map of a plane bipartite map

Theorem 29.2. A plane bipartite map with one trunk per
column, an outer corner `a` of `r₁` and an outer corner `b` of `r₂` on one
face, in which some edge at `r₁` goes to a column of degree at least two,
has a threaded map (`exists_threadedMap_of_plane`).

The walk starts at the first corner of `r₁` after `a` (in the rotation)
whose column has degree at least two: the corners before it are passes
(columns of degree one), which keep the corner on the face of `b`
(`face_pass`). It ends at the first return to `r₁` or arrival at `r₂`.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.ThreadNetStart

open SymPlGH.Join SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
  SymPlGH.Hardness.Sorted.ThreadMap SymPlGH.Hardness.Sorted.ThreadWalk
  SymPlGH.Hardness.Sorted.ThreadParts SymPlGH.Hardness.Sorted.ThreadRun
  SymPlGH.Hardness.Sorted.ThreadExtra SymPlGH.Hardness.Sorted.ThreadFace
  SymPlGH.Hardness.Sorted.ThreadStart SymPlGH.Hardness.Sorted.ThreadRecord

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **A pass keeps the face**: at a column of degree one the next corner
`σ σ d` of the row lies on the face of `σ d`. -/
theorem face_pass {T : PermutationSystem D} (hinv : Function.Involutive T.right) {d : D}
    (hp : T.left (tOf T d) = tOf T d) : (phi T).SameCycle (T.left d) (T.left (T.left d)) := by
  have h1 : phi T (T.left d) = tOf T d := hp
  have h2 : phi T (tOf T d) = T.left (T.left d) := by
    show T.left (T.right (T.right (T.left d))) = _
    rw [hinv]
  exact (sameCycle_of_apply h1).trans (sameCycle_of_apply h2)

variable {ι κ : Type} {k e a : ℕ} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Channel.Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} [Fintype κ] [DecidableEq κ]

/-- **The threaded map of a plane bipartite map** (Theorem 29.2 and Lemma 29.4): the start
data of the walk exist, and the run ends in a threaded map whose first
network is `VL.map Prod.snd`. -/
theorem exists_threadedMap_of_plane (O : Thread.OldRows ι) (Rc : Channel.RatioCube lab ρ K)
    {T : PermutationSystem D} {row : D → Bool} {vc : D → ℕ} {nx : ℕ} {rowIdx : D → ℕ}
    {VL : List (D × Thread.Part ι κ)} {a0 b0 : D}
    (plane : T.planarEulerMeasure = 0) (inv : Function.Involutive T.right)
    (fix : ∀ z, T.right z ≠ z) (hrow : ∀ z, row (T.left z) = row z)
    (hbip : ∀ z, row (T.right z) = !row z) (hvc : ∀ a b, T.left.SameCycle a b ↔ vc a = vc b)
    (hnx : ∀ z, vc z < nx) (rconst : ∀ z, row z = true → rowIdx (T.left z) = rowIdx z)
    (rinj : ∀ z z', row z = true → row z' = true → rowIdx z = rowIdx z' → vc z = vc z')
    (rlt : ∀ z, row z = true → rowIdx z < O.base)
    (trunk : ∀ q ∈ VL, ∃ col fld es, q.2 = .trunk col fld es)
    (repCol : ∀ q ∈ VL, row q.1 = false)
    (repDist : VL.Pairwise fun q q' => vc q.1 ≠ vc q'.1)
    (cover : ∀ z, row z = false → ∃ q ∈ VL, vc q.1 = vc z)
    (edges : ∀ q ∈ VL, ∃ Lz : List D, Lz.Nodup ∧ (∀ z, z ∈ Lz ↔ vc z = vc q.1) ∧
      (Lz.map (edgeOf T rowIdx fun _ => true)).Perm (partEdges q.2))
    (colInj : ∀ q ∈ VL, ∀ q' ∈ VL, partCol q.2 = partCol q'.2 → vc q.1 = vc q'.1)
    (colUsed : ∀ c : κ, ∃ q ∈ VL, partCol q.2 = c)
    (ha : row a0 = true) (hb : row b0 = true) (hra : rowIdx a0 = O.r₁) (hrb : rowIdx b0 = O.r₂)
    (hab : (phi T).SameCycle a0 b0)
    (hstage : ∃ j : ℕ, fOf T ((T.left ^ j) (T.left.symm a0)) ≠ tOf T ((T.left ^ j) (T.left.symm a0)))
    (hR : RowsHit O.base row rowIdx) (hK : ThreadConn.Conn T) :
    ∃ (m : ℕ) (H : Thread.History κ Rc m O.base), H.N 0 = VL.map Prod.snd ∧ H.hub' 0 = O.r₁ ∧
      ∃ π : Fin 4 ≃ Fin 4, ((π = Equiv.refl _ ∧ H.hub' m = O.r₁) ∨
        (π = Equiv.swap 2 3 ∧ H.hub' m = O.r₂)) ∧ ∃ M : Thread.ThreadedMap O H π, (∀ v : M.W, ∃ z, M.vtx z = some (.inr v) ∧ M.kind z ≠ 4) ∧
        ∀ v : M.W, ∃ p, Relation.EqvGen
          (fun p p' => ∃ ε, M.graph'.src ε = p ∧ M.graph'.dst ε = p') (.inr v) (.inl p) := by
  classical
  -- the first stage corner
  let dj : ℕ → D := fun j => (T.left ^ j) (T.left.symm a0)
  have hdj : ∀ j, T.left (dj j) = dj (j + 1) := by
    intro j; simp only [dj]; rw [pow_succ', Equiv.Perm.mul_apply]
  let kk := Nat.find hstage
  have hkk : fOf T (dj kk) ≠ tOf T (dj kk) := Nat.find_spec hstage
  have hpass : ∀ j < kk, T.left (tOf T (dj j)) = tOf T (dj j) := by
    intro j hj
    have := Nat.find_min hstage hj
    push Not at this
    have h := left_fOf (S := T) (d := dj j); rwa [this] at h
  let d2 := T.left.symm b0
  have hrowj : ∀ j, row (dj j) = true ∧ rowIdx (dj j) = O.r₁ := by
    intro j
    induction j with
    | zero =>
      have e : T.left (dj 0) = a0 := by simp [dj]
      have h1 : row (dj 0) = true := by rw [← hrow, e]; exact ha
      exact ⟨h1, by rw [← rconst _ h1, e, hra]⟩
    | succ j ih => rw [← hdj]; exact ⟨by rw [hrow]; exact ih.1, by rw [rconst _ ih.1]; exact ih.2⟩
  have hface : ∀ j ≤ kk, (phi T).SameCycle (T.left (dj j)) (T.left d2) := by
    intro j
    induction j with
    | zero => intro _; simpa [dj, d2] using hab
    | succ j ih =>
      intro hj
      have := face_pass inv (hpass j (by omega))
      have ih' := ih (by omega)
      rw [hdj] at this ih'
      exact this.symm.trans ih'
  set d0 := dj kk with hd0
  have hrd2 : row d2 = true := by rw [← hrow]; simpa [d2] using hb
  have hrid2 : rowIdx d2 = O.r₂ := by rw [← rconst _ hrd2]; simpa [d2] using hrb
  -- the end of the walk
  have hex : ∃ i, 1 ≤ i ∧ ((tauP T ^ i) d0 = d0 ∨ (tauP T ^ i) d0 = d2) :=
    ⟨orderOf (tauP T), orderOf_pos _, .inl (by rw [pow_orderOf_eq_one]; rfl)⟩
  let n := Nat.find hex
  have hn := Nat.find_spec hex
  have hmin : ∀ i, 1 ≤ i → i < n → (tauP T ^ i) d0 ≠ d0 ∧ (tauP T ^ i) d0 ≠ d2 := by
    intro i hi hin
    have := Nat.find_min hex hin
    push Not at this
    exact this hi
  have hvd : vc d0 ≠ vc d2 := by
    intro e
    have := rowIdx_of_sameCycle hrow rconst (hrowj kk).1 ((hvc _ _).mpr e)
    rw [(hrowj kk).2, hrid2] at this
    exact O.r₁_ne this
  have hEnd : rowIdx ((tauP T ^ n) d0) < O.base := by
    rcases hn.2 with h | h <;> rw [h]
    · exact rlt _ (hrowj kk).1
    · exact rlt _ hrd2
  have SD : StartData O.base O.r₁ (rowIdx ((tauP T ^ n) d0)) T row vc nx rowIdx VL d0 d2 n :=
    { plane, inv, fix, hrow, hbip, hvc, hnx, rconst, rinj, rlt,
      r0b := O.r₁_lt, trunk, repCol, repDist, cover, edges, colInj, colUsed,
      hd0 := (hrowj kk).1, hd2 := hrd2, hr0 := (hrowj kk).2, hface := hface kk le_rfl, hvd,
      hft := hkk, hn := hn.1, hmin, hend := hn.2, hrEnd := rfl }
  obtain ⟨D', i1, i2, T', row', o', vc', nx', isK', sg', rowIdx', VL', b0', d', m', Hist', fs', ts',
    tieD', b1', w21', s2', cEnd', Sh', W', X', Om', hA, hB, hC, -, -, h0, hR', hK'⟩ := SD.run hR hK
  have hold : ∀ p ∈ Hist' 0, ∀ r ∈ Thread.rowsOf p, r < O.base := by
    rw [h0]
    intro p hp r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨Lz, -, hLz, hperm⟩ := edges q hq
    have hr' : r ∈ (partEdges q.2).map Prod.fst := by
      obtain ⟨col, fld, es, he⟩ := trunk q hq
      rw [he] at hr ⊢; exact hr
    rw [← (hperm.map Prod.fst).mem_iff, List.map_map] at hr'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr'
    have hcz : row z = false := by
      rw [row_of_sameCycle hrow ((hvc _ _).mpr ((hLz z).mp hz))]; exact repCol q hq
    exact rlt _ (by rw [hbip, hcz]; rfl)
  obtain ⟨H, hH0, h0', π, hπ, M⟩ := exists_threadedMap O Rc W' X' Om' hA hB (hC.trans hrid2) hold hEnd hR' hK'
  exact ⟨m', H, hH0.trans h0, h0', π, hπ, M⟩

/-! ### The map of a gadget network -/

section Net

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
  SymPlGH.Bridge.RotationContour

variable {O : Thread.OldRows ι} (Γ : Thread.GadgetNet O)

/-- The vertex of a dart. -/
def vert (x : Dart Γ.E) : Fin 2 ⊕ Γ.V := (Γ.graph.dartPair x).1

/-- The row vertices: the terminals and the private vertices of shore `0`. -/
def rowv : Fin 2 ⊕ Γ.V → Bool := Sum.elim (fun _ => true) fun w => decide (Γ.sort w = 0)

/-- The row end of an edge, as a vertex. -/
def rvx (ε : Γ.E) : Fin 2 ⊕ Γ.V := Sum.map id Subtype.val (Γ.rowEnd ε)

/-- The column end of an edge, as a vertex. -/
def cvx (ε : Γ.E) : Fin 2 ⊕ Γ.V := .inr (Γ.colEnd ε).1

/-- The dart of an edge at its column end. -/
def colDart (ε : Γ.E) : Dart Γ.E :=
  if Γ.graph.src ε = cvx Γ ε then (ε, true) else (ε, false)

/-- The number of the row end of the edge of a dart. -/
def rowNum (x : Dart Γ.E) : ℕ := (Γ.rowEq (Γ.rowEnd x.1)).val

/-- The row vertex of an edge is a row. -/
theorem rowv_rvx (ε : Γ.E) : rowv Γ (rvx Γ ε) = true := by
  unfold rowv rvx
  rcases Γ.rowEnd ε with i | ⟨w, hw⟩
  · rfl
  · simpa using hw

/-- The column vertex of an edge is not a row. -/
theorem rowv_cvx (ε : Γ.E) : rowv Γ (cvx Γ ε) = false := by
  simpa [rowv, cvx] using (Γ.colEnd ε).2

/-- The two vertices of an edge are distinct. -/
theorem rvx_ne_cvx (ε : Γ.E) : rvx Γ ε ≠ cvx Γ ε := by
  intro e; have := rowv_rvx Γ ε; rw [e, rowv_cvx] at this; cases this

/-- A dart and its reverse sit at the row and column vertices of their edge, in some order. -/
theorem vert_cases (x : Dart Γ.E) :
    (vert Γ x = rvx Γ x.1 ∧ vert Γ (reversePerm Γ.E x) = cvx Γ x.1) ∨
      (vert Γ x = cvx Γ x.1 ∧ vert Γ (reversePerm Γ.E x) = rvx Γ x.1) := by
  rcases x with ⟨ε, b⟩
  rcases Γ.ends ε with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases b <;>
    simp [vert, MultiGraph.dartPair, rvx, cvx, h1, h2, reversePerm]

/-- A dart at a row sits at the row vertex of its edge. -/
theorem vert_of_row {x : Dart Γ.E} (h : rowv Γ (vert Γ x) = true) : vert Γ x = rvx Γ x.1 := by
  rcases vert_cases Γ x with ⟨e, -⟩ | ⟨e, -⟩
  · exact e
  · rw [e, rowv_cvx] at h; cases h

/-- A dart off the rows sits at the column vertex of its edge. -/
theorem vert_of_col {x : Dart Γ.E} (h : rowv Γ (vert Γ x) = false) : vert Γ x = cvx Γ x.1 := by
  rcases vert_cases Γ x with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e, rowv_rvx] at h; cases h
  · exact e

/-- Reversing a dart flips whether it sits at a row. -/
theorem rowv_rev (x : Dart Γ.E) : rowv Γ (vert Γ (reversePerm Γ.E x)) = !rowv Γ (vert Γ x) := by
  rcases vert_cases Γ x with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2, rowv_rvx, rowv_cvx]

/-- Reversing a dart twice gives the dart. -/
theorem rev_rev (x : Dart Γ.E) : reversePerm Γ.E (reversePerm Γ.E x) = x := by
  rcases x with ⟨_, _ | _⟩ <;> rfl

/-- The dart of an edge at its row end. -/
def rowDart (ε : Γ.E) : Dart Γ.E :=
  if Γ.graph.src ε = rvx Γ ε then (ε, true) else (ε, false)

/-- The row dart of an edge sits at its row vertex. -/
theorem vert_rowDart (ε : Γ.E) : vert Γ (rowDart Γ ε) = rvx Γ ε := by
  unfold rowDart
  split_ifs with h
  · exact h
  · rcases Γ.ends ε with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1 h
    · exact h2

/-- The row dart of an edge lies on that edge. -/
theorem rowDart_fst (ε : Γ.E) : (rowDart Γ ε).1 = ε := by
  unfold rowDart; split_ifs <;> rfl

/-- The column dart of an edge lies on that edge. -/
theorem colDart_fst (ε : Γ.E) : (colDart Γ ε).1 = ε := by
  unfold colDart; split_ifs <;> rfl

/-- The column dart of an edge sits at its column vertex. -/
theorem vert_colDart (ε : Γ.E) : vert Γ (colDart Γ ε) = cvx Γ ε := by
  unfold colDart
  split_ifs with h
  · exact h
  · rcases Γ.ends ε with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact absurd h1 h

/-- A dart at the column vertex of its edge is the column dart. -/
theorem eq_colDart {x : Dart Γ.E} (h : vert Γ x = cvx Γ x.1) : x = colDart Γ x.1 := by
  rcases x with ⟨ε, b⟩
  have hc := vert_colDart Γ ε
  rcases hcd : colDart Γ ε with ⟨ε', b'⟩
  have hε : ε' = ε := by have := colDart_fst Γ ε; rw [hcd] at this; exact this
  subst hε
  rw [hcd] at hc
  by_contra hne
  have hb : b' = !b := by cases b <;> cases b' <;> simp_all
  subst hb
  have hrev : vert Γ (reversePerm Γ.E (ε', b)) = cvx Γ ε' := hc
  rcases vert_cases Γ (ε', b) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1] at h; exact rvx_ne_cvx Γ _ h
  · rw [e2] at hrev; exact rvx_ne_cvx Γ _ hrev

/-- If `Sum.map id f x` is a left value, so is `x`. -/
theorem sum_map_eq_inl {α β γ : Type} {f : β → γ} {x : α ⊕ β} {i : α}
    (h : Sum.map id f x = .inl i) : x = .inl i := by
  rcases x with y | y <;> simp_all

/-- **A stage corner exists** (the star case is empty): in a connected
gadget with the terminals distinct and of positive degree, some edge at
`r₁` goes to a column of degree at least two. -/
theorem exists_stage_corner (R : RotationRows Γ.graph)
    (hconn : ∀ u v, Γ.graph.componentSetoid Finset.univ u v) {a0 : Dart Γ.E}
    (ha : vert Γ a0 = .inl 0) :
    ∃ j : ℕ, fOf (rotationSystem R) (((rotationSystem R).left ^ j) ((rotationSystem R).left.symm a0)) ≠
      tOf (rotationSystem R) (((rotationSystem R).left ^ j) ((rotationSystem R).left.symm a0)) := by
  by_contra hno
  push Not at hno
  set T := rotationSystem R
  have host : ∀ x y, T.left.SameCycle x y ↔ vert Γ x = vert Γ y := R.sameCycle_iff_host
  -- every dart at `r₁` leads to a column with one dart
  have hfix : ∀ x, vert Γ x = .inl 0 → T.left (T.right x) = T.right x := by
    intro x hx
    obtain ⟨j, hj⟩ := ((host a0 x).mpr (ha.trans hx.symm)).exists_nat_pow_eq
    have e := hno j
    have ht : tOf T ((T.left ^ j) (T.left.symm a0)) = T.right x := by
      simp only [tOf]; congr 1
      rw [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply,
        Equiv.apply_symm_apply, hj]
    have := left_fOf (S := T) (d := (T.left ^ j) (T.left.symm a0))
    rw [e, ht] at this
    exact this
  have hone : ∀ x y, vert Γ x = .inl 0 → vert Γ y = vert Γ (T.right x) → y = T.right x := by
    intro x y hx hy
    obtain ⟨j, hj⟩ := ((host (T.right x) y).mpr hy.symm).exists_nat_pow_eq
    have : ∀ n : ℕ, (T.left ^ n) (T.right x) = T.right x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix x hx]
    rw [← hj, this]
  -- the vertices of the star of `r₁`
  let St : Fin 2 ⊕ Γ.V → Prop := fun u => u = .inl 0 ∨ ∃ x, vert Γ x = .inl 0 ∧ u = vert Γ (T.right x)
  have step : ∀ ε : Γ.E, St (Γ.graph.src ε) → St (Γ.graph.dst ε) := by
    intro ε hs
    rcases hs with hs | ⟨x, hx, hs⟩
    · exact .inr ⟨(ε, true), hs, rfl⟩
    · have e := hone x (ε, true) hx hs
      left
      have : (ε, false) = x := by
        change (ε, true) = reversePerm Γ.E x at e
        have := congrArg (reversePerm Γ.E) e
        rwa [rev_rev] at this
      rw [← hx, ← this]; rfl
  have step' : ∀ ε : Γ.E, St (Γ.graph.dst ε) → St (Γ.graph.src ε) := by
    intro ε hs
    rcases hs with hs | ⟨x, hx, hs⟩
    · exact .inr ⟨(ε, false), hs, rfl⟩
    · have e := hone x (ε, false) hx hs
      left
      have : (ε, true) = x := by
        change (ε, false) = reversePerm Γ.E x at e
        have := congrArg (reversePerm Γ.E) e
        rwa [rev_rev] at this
      rw [← hx, ← this]; rfl
  have closed : ∀ u v, Relation.EqvGen (Γ.graph.selectedPair Finset.univ) u v → (St u ↔ St v) := by
    intro u v h
    induction h with
    | rel u v huv =>
      obtain ⟨ε, -, hs, hd⟩ := huv
      subst hs hd
      exact ⟨step ε, step' ε⟩
    | refl u => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h1 : St (.inl 1) := (closed _ _ (hconn (.inl 0) (.inl 1))).mp (.inl rfl)
  rcases h1 with h1 | ⟨x, hx, h1⟩
  · exact absurd h1 (by simp)
  · have hr : rowv Γ (vert Γ (T.right x)) = false := by
      show rowv Γ (vert Γ (reversePerm Γ.E x)) = false
      rw [rowv_rev, hx]; rfl
    rw [← h1] at hr
    cases hr

/-- A vertex without edges is alone in its component. -/
theorem eq_of_isolated {u v : Fin 2 ⊕ Γ.V} (hu : ∀ ε, Γ.graph.src ε ≠ u ∧ Γ.graph.dst ε ≠ u)
    (h : Γ.graph.componentSetoid Finset.univ u v) : u = v := by
  have key : ∀ x y, Relation.EqvGen (Γ.graph.selectedPair Finset.univ) x y → (x = u ↔ y = u) := by
    intro x y h
    induction h with
    | rel x y hxy =>
      obtain ⟨ε, -, hs, hd⟩ := hxy
      subst hs hd
      exact ⟨fun e => absurd e (hu ε).1, fun e => absurd e (hu ε).2⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact ((key u v h).mp rfl).symm

/-- **The threaded map of a gadget network** (Theorem 29.2 and Lemma 29.4): a connected
gadget network with an ordered-boundary drawing has a threaded map whose
first network is the network of the gadget (one trunk per column). -/
theorem exists_threadedMap_net (Rc : Channel.RatioCube lab ρ K) (cw : Thread.GCols Γ.sort → ι → ℂ)
    (Dr : SymPlGH.OrderedBoundaryDrawing Γ.graph)
    (hconn : ∀ u v, Γ.graph.componentSetoid Finset.univ u v) :
    ∃ (m : ℕ) (H : Thread.History (Thread.GCols Γ.sort) Rc m O.base), H.N 0 = Γ.initParts cw ∧
      H.hub' 0 = O.r₁ ∧ ∃ π : Fin 4 ≃ Fin 4, ((π = Equiv.refl _ ∧ H.hub' m = O.r₁) ∨
        (π = Equiv.swap 2 3 ∧ H.hub' m = O.r₂)) ∧ ∃ M : Thread.ThreadedMap O H π, (∀ v : M.W, ∃ z, M.vtx z = some (.inr v) ∧ M.kind z ≠ 4) ∧
        ∀ v : M.W, ∃ p, Relation.EqvGen
          (fun p p' => ∃ ε, M.graph'.src ε = p ∧ M.graph'.dst ε = p') (.inr v) (.inl p) := by
  classical
  -- both terminals have an edge
  have hterm : ∀ i : Fin 2, ∃ x : Dart Γ.E, (Γ.graph.dartPair x).1 = .inl i := by
    intro i
    by_contra hno
    push Not at hno
    have hiso : ∀ ε, Γ.graph.src ε ≠ .inl i ∧ Γ.graph.dst ε ≠ .inl i := fun ε =>
      ⟨by simpa [MultiGraph.dartPair] using hno (ε, true),
        by simpa [MultiGraph.dartPair] using hno (ε, false)⟩
    have := eq_of_isolated Γ hiso (hconn (.inl i) (.inl (i + 1)))
    fin_cases i <;> simp at this
  have h0 := hterm 0
  have h1 := hterm 1
  obtain ⟨R, hplane, a0, b0, ha, hb, hab⟩ :=
    SymPlGH.exists_planeRows_adjacentPorts Γ.graph Dr (0 : Fin (2 - 1)) hconn
      (by obtain ⟨x, hx⟩ := h0; exact ⟨x, hx⟩) (by obtain ⟨x, hx⟩ := h1; exact ⟨x, hx⟩)
  have ha' : vert Γ a0 = .inl 0 := ha
  have hb' : vert Γ b0 = .inl 1 := hb
  set T := rotationSystem R with hT
  have host : ∀ x y, T.left.SameCycle x y ↔ vert Γ x = vert Γ y := R.sameCycle_iff_host
  -- every column has an edge
  have hcolE : ∀ c : Thread.GCols Γ.sort, ∃ ε, Γ.colEnd ε = c := by
    intro c
    by_contra hno
    push Not at hno
    have hiso : ∀ ε, Γ.graph.src ε ≠ .inr c.1 ∧ Γ.graph.dst ε ≠ .inr c.1 := by
      intro ε
      have hc : cvx Γ ε ≠ .inr c.1 := by
        intro e; apply hno ε; apply Subtype.ext; simpa [cvx] using e
      have hr : rvx Γ ε ≠ .inr c.1 := by
        intro e; have := rowv_rvx Γ ε; rw [e] at this; simp [rowv] at this; exact c.2 this
      rcases Γ.ends ε with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨e1 ▸ hr, e2 ▸ hc⟩
      · exact ⟨e1 ▸ hc, e2 ▸ hr⟩
    have := eq_of_isolated Γ hiso (hconn _ (.inl 0))
    cases this
  -- every row has an edge
  have hrowE : ∀ t : Fin 2 ⊕ Thread.GRows Γ.sort, ∃ ε, Γ.rowEnd ε = t := by
    intro t
    by_contra hno
    push Not at hno
    have hiso : ∀ ε, Γ.graph.src ε ≠ Sum.map id Subtype.val t ∧
        Γ.graph.dst ε ≠ Sum.map id Subtype.val t := by
      intro ε
      have hr : rvx Γ ε ≠ Sum.map id Subtype.val t := fun e =>
        hno ε (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩ e)
      have hc : cvx Γ ε ≠ Sum.map id Subtype.val t := by
        intro e
        rcases t with i | ⟨v, hv⟩
        · cases e
        · simp only [cvx, Sum.map_inr, Sum.inr.injEq] at e
          exact (Γ.colEnd ε).2 (e ▸ hv)
      rcases Γ.ends ε with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨e1 ▸ hr, e2 ▸ hc⟩
      · exact ⟨e1 ▸ hc, e2 ▸ hr⟩
    have e0 := eq_of_isolated Γ hiso (hconn _ (.inl 0))
    have e1 := eq_of_isolated Γ hiso (hconn _ (.inl 1))
    rw [e0] at e1; cases e1
  let repE : Thread.GCols Γ.sort → Γ.E := fun c => (hcolE c).choose
  have hvrep : ∀ c, vert Γ (colDart Γ (repE c)) = .inr c.1 := by
    intro c; rw [vert_colDart]; simp only [cvx, repE, (hcolE c).choose_spec]
  let VL : List (Dart Γ.E × Thread.Part ι (Thread.GCols Γ.sort)) :=
    (Finset.univ : Finset (Thread.GCols Γ.sort)).toList.map fun c =>
      (colDart Γ (repE c), .trunk c (cw c) (Γ.colEdges c))
  have hVL : VL.map Prod.snd = Γ.initParts cw := by
    simp only [VL, List.map_map]; rfl
  have hmemVL : ∀ q ∈ VL, ∃ c, q = (colDart Γ (repE c), .trunk c (cw c) (Γ.colEdges c)) := by
    intro q hq
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hq
    exact ⟨c, rfl⟩
  have hinVL : ∀ c, (colDart Γ (repE c), Thread.Part.trunk c (cw c) (Γ.colEdges c)) ∈ VL :=
    fun c => List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  let vc : Dart Γ.E → ℕ := fun x => (Fintype.equivFin _ (vert Γ x)).val
  have hvcv : ∀ x y, vc x = vc y ↔ vert Γ x = vert Γ y :=
    fun x y => ⟨fun e => (Fintype.equivFin _).injective (Fin.ext e), fun e => by simp only [vc, e]⟩
  have hrowEnd : ∀ x y, rowv Γ (vert Γ x) = true → rowv Γ (vert Γ y) = true →
      rowNum Γ x = rowNum Γ y → vert Γ x = vert Γ y := by
    intro x y hx hy e
    have e' := Γ.rowEq.injective (Fin.ext e)
    rw [vert_of_row Γ hx, vert_of_row Γ hy, rvx, rvx, e']
  -- every vertex carries a dart, and the map is connected
  have hdart : ∀ u, ∃ x : Dart Γ.E, vert Γ x = u := by
    rintro (i | v)
    · exact hterm i
    · by_cases hv : Γ.sort v = 0
      · obtain ⟨ε, hε⟩ := hrowE (.inr ⟨v, hv⟩)
        exact ⟨rowDart Γ ε, by rw [vert_rowDart, rvx, hε]; rfl⟩
      · exact ⟨_, hvrep ⟨v, hv⟩⟩
  have hK : ThreadConn.Conn T := by
    have key : ∀ u v, Relation.EqvGen (Γ.graph.selectedPair Finset.univ) u v →
        ∀ x y, vert Γ x = u → vert Γ y = v → T.Connected x y := by
      intro u v h
      induction h with
      | rel u v huv =>
        obtain ⟨ε, -, hs, hd⟩ := huv
        intro x y hx hy
        have h1 : T.Connected x (ε, true) :=
          ThreadConn.connected_of_sameCycle ((host _ _).mpr (hx.trans hs.symm))
        have h2 : T.Connected (ε, true) (ε, false) := ThreadConn.conn_of_right rfl
        have h3 : T.Connected (ε, false) y :=
          ThreadConn.connected_of_sameCycle ((host _ _).mpr (hd.trans hy.symm))
        exact h1.trans _ _ _ (h2.trans _ _ _ h3)
      | refl u =>
        intro x y hx hy
        exact ThreadConn.connected_of_sameCycle ((host _ _).mpr (hx.trans hy.symm))
      | symm u v _ ih => intro x y hx hy; exact (ih y x hy hx).symm
      | trans u w v _ _ ih₁ ih₂ =>
        intro x y hx hy
        obtain ⟨c, hc⟩ := hdart w
        exact (ih₁ x c hx hc).trans _ _ _ (ih₂ c y hc hy)
    intro x y
    exact key _ _ (hconn (vert Γ x) (vert Γ y)) x y rfl rfl
  obtain ⟨m, H, hH, h0', π, hπ, M⟩ := exists_threadedMap_of_plane O Rc (T := T)
    (row := fun x => rowv Γ (vert Γ x)) (vc := vc) (nx := Fintype.card (Fin 2 ⊕ Γ.V))
    (rowIdx := rowNum Γ) (VL := VL) (a0 := a0) (b0 := b0) hplane (rev_rev Γ)
    (by rintro ⟨ε, _ | _⟩ <;> simp [T, rotationSystem, reversePerm])
    (fun z => by
      show rowv Γ (vert Γ (R.rotation z)) = _
      rw [(host z (R.rotation z)).mp ⟨1, by rw [zpow_one]; rfl⟩])
    (fun z => rowv_rev Γ z)
    (fun x y => (host x y).trans (hvcv x y).symm)
    (fun z => Fin.isLt _)
    (fun z hz => by
      have hv : vert Γ (R.rotation z) = vert Γ z := ((host z (R.rotation z)).mp ⟨1, by rw [zpow_one]; rfl⟩).symm
      have hz' : rowv Γ (vert Γ (R.rotation z)) = true := by rw [hv]; exact hz
      have e := (vert_of_row Γ hz').symm.trans (hv.trans (vert_of_row Γ hz))
      have e' : Γ.rowEnd (R.rotation z).1 = Γ.rowEnd z.1 :=
        Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩ e
      show (Γ.rowEq (Γ.rowEnd (R.rotation z).1)).val = _
      rw [e']; rfl)
    (fun z z' hz hz' e => (hvcv z z').mpr (hrowEnd z z' hz hz' e))
    (fun z _ => (Γ.rowEq _).isLt)
    (by
      intro q hq
      obtain ⟨c, rfl⟩ := hmemVL q hq
      exact ⟨c, cw c, Γ.colEdges c, rfl⟩)
    (by
      intro q hq
      obtain ⟨c, rfl⟩ := hmemVL q hq
      show rowv Γ (vert Γ (colDart Γ (repE c))) = false
      rw [hvrep]; simpa [rowv] using c.2)
    (by
      apply List.pairwise_map.mpr
      refine (Finset.nodup_toList _).imp fun {c c'} hne e => hne ?_
      have := (hvcv _ _).mp e
      rw [hvrep, hvrep] at this
      exact Subtype.ext (Sum.inr_injective this))
    (by
      intro z hz
      have hv := vert_of_col Γ hz
      refine ⟨_, hinVL (Γ.colEnd z.1), (hvcv _ _).mpr ?_⟩
      rw [hvrep, hv]; rfl)
    (by
      intro q hq
      obtain ⟨c, rfl⟩ := hmemVL q hq
      refine ⟨((Finset.univ.filter fun ε => Γ.colEnd ε = c).toList.map (colDart Γ)),
        (Finset.nodup_toList _).map fun ε ε' e => by
          rw [← colDart_fst Γ ε, ← colDart_fst Γ ε', e], fun z => ?_, ?_⟩
      · rw [hvcv, hvrep]
        constructor
        · intro hz
          obtain ⟨ε, hε, rfl⟩ := List.mem_map.mp hz
          rw [vert_colDart]
          simp only [Finset.mem_toList, Finset.mem_filter] at hε
          simp [cvx, hε.2]
        · intro hz
          have hcol : rowv Γ (vert Γ z) = false := by rw [hz]; simpa [rowv] using c.2
          have hv := vert_of_col Γ hcol
          have hc : Γ.colEnd z.1 = c := by
            apply Subtype.ext; rw [hz] at hv; simpa [cvx] using hv.symm
          refine List.mem_map.mpr ⟨z.1, ?_, (eq_colDart Γ hv).symm⟩
          simp [hc]
      · apply List.Perm.of_eq
        simp only [List.map_map, Thread.GadgetNet.colEdges, partEdges]
        apply List.map_congr_left
        intro ε _
        show ((Γ.rowEq (Γ.rowEnd (colDart Γ ε).1)).val, true) = _
        rw [colDart_fst])
    (by
      intro q hq q' hq' e
      obtain ⟨c, rfl⟩ := hmemVL q hq
      obtain ⟨c', rfl⟩ := hmemVL q' hq'
      have : c = c' := e
      subst this; rfl)
    (fun c => ⟨_, hinVL c, rfl⟩)
    (by show rowv Γ (vert Γ a0) = true; rw [ha']; rfl)
    (by show rowv Γ (vert Γ b0) = true; rw [hb']; rfl)
    (by
      have hr : rowv Γ (vert Γ a0) = true := by rw [ha']; rfl
      have e := (vert_of_row Γ hr).symm.trans ha'
      show (Γ.rowEq (Γ.rowEnd a0.1)).val = _
      rw [sum_map_eq_inl e, Γ.rowEq_r₁])
    (by
      have hr : rowv Γ (vert Γ b0) = true := by rw [hb']; rfl
      have e := (vert_of_row Γ hr).symm.trans hb'
      show (Γ.rowEq (Γ.rowEnd b0.1)).val = _
      rw [sum_map_eq_inl e, Γ.rowEq_r₂])
    hab (exists_stage_corner Γ R hconn ha')
    (by
      intro r hr
      obtain ⟨ε, hε⟩ := hrowE (Γ.rowEq.symm ⟨r, hr⟩)
      refine ⟨rowDart Γ ε, ?_, ?_⟩
      · show rowv Γ (vert Γ (rowDart Γ ε)) = true
        rw [vert_rowDart]; exact rowv_rvx Γ ε
      · show (Γ.rowEq (Γ.rowEnd (rowDart Γ ε).1)).val = r
        rw [rowDart_fst, hε, Equiv.apply_symm_apply]) hK
  exact ⟨m, H, hH.trans hVL, h0', π, hπ, M⟩

end Net

/-! ### The threaded map of a sorted gadget -/

section Sorted

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Hardness.Sorted.Channel

/-- **The threaded map of a sorted gadget** (Theorem 29.2 and Lemma 29.4): a live table
of `sortedExactTables B h` is the value of a sorted gadget whose network has
a threaded map starting at the network of the gadget. -/
theorem exists_threadedMap_sorted (Rc : Channel.RatioCube lab ρ K) {F : Type} [Field F] {l r : ℕ}
    {B : Fin l → Fin r → F} {h : ℕ} {t : Matrix (Fin l) (Fin l) F}
    (ht : t ∈ sortedExactTables (Matrix.of B) h) (live : ∃ a b, t a b ≠ 0)
    (pm : Fin 2 → ℤ → ι → ℂ) (W : ℂ) (sh : Fin 2) :
    ∃ S : Thread.SortedGadget, (∀ i, S.graph.degree (.inl i) = h) ∧
      t = Matrix.of (fun x y => typedBoundaryGraphValue S.graph (fun _ => doubleTable (Matrix.of B))
        shoreOf (Sum.elim (fun _ => 0) S.sort) ![Sum.inl x, Sum.inl y]) ∧
      ∃ (m : ℕ) (H : Thread.History (Thread.GCols S.sort) Rc m (S.oldRows pm W sh).base),
        H.N 0 = (S.net pm W sh).initParts (S.colWeight pm W sh) ∧
        H.hub' 0 = (S.oldRows pm W sh).r₁ ∧ ∃ π : Fin 4 ≃ Fin 4,
          ((π = Equiv.refl _ ∧ H.hub' m = (S.oldRows pm W sh).r₁) ∨
            (π = Equiv.swap 2 3 ∧ H.hub' m = (S.oldRows pm W sh).r₂)) ∧
          ∃ M : Thread.ThreadedMap (S.oldRows pm W sh) H π,
            (∀ v : M.W, ∃ z, M.vtx z = some (.inr v) ∧ M.kind z ≠ 4) ∧
            ∀ v : M.W, ∃ p, Relation.EqvGen
          (fun p p' => ∃ ε, M.graph'.src ε = p ∧ M.graph'.dst ε = p') (.inr v) (.inl p) := by
  obtain ⟨S, ⟨Dr⟩, hc, hdeg, hval⟩ := Thread.exists_sortedGadget ht live
  refine ⟨S, hdeg, hval, ?_⟩
  exact exists_threadedMap_net (S.net pm W sh) Rc (S.colWeight pm W sh) Dr
    (S.connected_of_graphConnected hc)

end Sorted

end SymPlGH.Hardness.Sorted.ThreadNetStart
