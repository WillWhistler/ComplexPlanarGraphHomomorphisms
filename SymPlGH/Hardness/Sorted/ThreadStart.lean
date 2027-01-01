module

public import SymPlGH.Hardness.Sorted.ThreadConn

/-!
# Thread: the start of the run and the first stage

Theorem 29.2. A plane bipartite map (every edge a `K`-edge
of sign `+` from a row to a column) with its column parts (one trunk per
column), the landing dart `d₀` at an outer corner of `r₁` where the first
stage happens, and an outer corner `σ d₂` of `r₂` on the same face: after the
first stage all three invariants of the run hold.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.ThreadStart

open SymPlGH.Join SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
  SymPlGH.Hardness.Sorted.ThreadMap SymPlGH.Hardness.Sorted.ThreadWalk
  SymPlGH.Hardness.Sorted.ThreadParts SymPlGH.Hardness.Sorted.ThreadRun
  SymPlGH.Hardness.Sorted.ThreadExtra SymPlGH.Hardness.Sorted.ThreadFace

variable {D : Type} [Fintype D] [DecidableEq D] {ι κ : Type}

/-- The last dart of the transfer path of length `n ≥ 1` is the `n`-th transfer of the start. -/
theorem getLast_tauPath (T : PermutationSystem D) (d0 : D) {n : ℕ} (hn : 1 ≤ n) :
    (d0 :: tauPath T d0 n).getLast (List.cons_ne_nil _ _) = (tauP T ^ n) d0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (d0 :: tauPath T d0 (m + 1)).getLast? = some ((tauP T ^ (m + 1)) d0) := by
    simp [tauPath, List.range_succ, List.getLast?_cons, List.getLast?_append]
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at e
  exact Option.some_injective _ e

/-- Every dart of the transfer path but the last is the start or an intermediate transfer. -/
theorem mem_dropLast_tauPath (T : PermutationSystem D) (d0 : D) {n : ℕ} {u : D}
    (hu : u ∈ (d0 :: tauPath T d0 n).dropLast) : u = d0 ∨ ∃ i, 1 ≤ i ∧ i < n ∧ u = (tauP T ^ i) d0 := by
  rcases n with _ | n
  · simp [tauPath] at hu
  · have : tauPath T d0 (n + 1) = tauPath T d0 n ++ [(tauP T ^ (n + 1)) d0] := by
      simp [tauPath, List.range_succ]
    rw [this, ← List.cons_append, List.dropLast_concat] at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact .inl rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
      simp only [List.mem_range] at hi
      exact .inr ⟨i + 1, by omega, by omega, rfl⟩

/-- **The start data**: a plane bipartite map whose edges are `K`-edges of
sign `+`, vertex labels, row numbers below `base` (one row vertex per
number), one trunk per column with the edges of its darts, and the landing
dart `d₀` (an outer corner of the row `r0` where the first stage happens)
with the outer corner `σ d₂` of the other terminal on its face; the walk
runs `n` steps of `τ` to the first return to `d₀` or arrival at `d₂`. -/
structure StartData (base r0 rEnd : ℕ) (T : PermutationSystem D) (row : D → Bool) (vc : D → ℕ)
    (nx : ℕ) (rowIdx : D → ℕ) (VL : List (D × Thread.Part ι κ)) (d0 d2 : D) (n : ℕ) : Prop where
  plane : T.planarEulerMeasure = 0
  inv : Function.Involutive T.right
  fix : ∀ z, T.right z ≠ z
  hrow : ∀ z, row (T.left z) = row z
  hbip : ∀ z, row (T.right z) = !row z
  hvc : ∀ a b, T.left.SameCycle a b ↔ vc a = vc b
  hnx : ∀ z, vc z < nx
  rconst : ∀ z, row z = true → rowIdx (T.left z) = rowIdx z
  rinj : ∀ z z', row z = true → row z' = true → rowIdx z = rowIdx z' → vc z = vc z'
  rlt : ∀ z, row z = true → rowIdx z < base
  r0b : r0 < base
  trunk : ∀ q ∈ VL, ∃ col fld es, q.2 = .trunk col fld es
  repCol : ∀ q ∈ VL, row q.1 = false
  repDist : VL.Pairwise fun q q' => vc q.1 ≠ vc q'.1
  cover : ∀ z, row z = false → ∃ q ∈ VL, vc q.1 = vc z
  edges : ∀ q ∈ VL, ∃ Lz : List D, Lz.Nodup ∧ (∀ z, z ∈ Lz ↔ vc z = vc q.1) ∧
    (Lz.map (edgeOf T rowIdx fun _ => true)).Perm (partEdges q.2)
  colInj : ∀ q ∈ VL, ∀ q' ∈ VL, partCol q.2 = partCol q'.2 → vc q.1 = vc q'.1
  colUsed : ∀ c : κ, ∃ q ∈ VL, partCol q.2 = c
  hd0 : row d0 = true
  hd2 : row d2 = true
  hr0 : rowIdx d0 = r0
  hface : (phi T).SameCycle (T.left d0) (T.left d2)
  hvd : vc d0 ≠ vc d2
  hft : fOf T d0 ≠ tOf T d0
  hn : 1 ≤ n
  hmin : ∀ i, 1 ≤ i → i < n → (tauP T ^ i) d0 ≠ d0 ∧ (tauP T ^ i) d0 ≠ d2
  hend : (tauP T ^ n) d0 = d0 ∨ (tauP T ^ n) d0 = d2
  hrEnd : rowIdx ((tauP T ^ n) d0) = rEnd

variable {β : Type} [DecidableEq β]

/-- **The first stage** gives all three invariants of the run. -/
theorem StartData.first {base r0 rEnd : ℕ} {T : PermutationSystem D} {row : D → Bool} {vc : D → ℕ}
    {nx : ℕ} {rowIdx : D → ℕ} {VL : List (D × Thread.Part ι κ)} {d0 d2 : D} {n : ℕ}
    (SD : StartData base r0 rEnd T row vc nx rowIdx VL d0 d2 n) :
    ∃ (R' : List (D ⊕ (Fin 6 × Bool))) (VL' : List ((D ⊕ (Fin 6 × Bool)) × Thread.Part ι κ))
      (w : D) (Sh : List (D ⊕ (Fin 6 × Bool))) (cEnd : D ⊕ (Fin 6 × Bool)),
      WInv base r0 rEnd (stage T d0 none) (newRow row) (newO T d0 (id : D → D)) (newVc T d0 none vc nx)
        (nx + 3) (newK fun _ => true) (newSg T d0 fun _ => true) (newRowIdx d0 rowIdx base (base + 1))
        VL' (some (nd 5 true)) (.inl w) R' 1
        (fun k => if k ≤ 0 then VL.map Prod.snd else VL'.map Prod.snd)
        (fun k => if k ≤ 0 then (0, true) else edgeOf T rowIdx (fun _ => true) (fOf T d0))
        (fun k => if k ≤ 0 then (0, true) else edgeOf T rowIdx (fun _ => true) (tOf T d0)) ∧
      XInv base (stage T d0 none) (newRow row) (newVc T d0 none vc nx) (newK fun _ => true)
        (newRowIdx d0 rowIdx base (base + 1)) VL' 1
        (fun k => if k ≤ 0 then (0, true) else edgeOf T rowIdx (fun _ => true) (tOf T d0))
        (fun k => if k < 0 then Sum.inl d0 else nd 3 true) ∧
      OmegaInv (stage T d0 none) (newRow row) (.inl w) (nd 5 true) (nd 1 true) (nd 3 false)
        (.inl (T.left d2)) cEnd R' Sh ∧
      ((tauP T ^ n) d0 = d0 → cEnd = nd 3 false) ∧
      ((tauP T ^ n) d0 = d2 → cEnd = .inl (T.left d2)) := by
  -- the future list
  obtain ⟨w, R, hL⟩ : ∃ w R, tauPath T d0 n = w :: R := by
    cases h : tauPath T d0 n with
    | nil =>
      have := congrArg List.length h
      simp [tauPath] at this; have := SD.hn; omega
    | cons w R => exact ⟨w, R, rfl⟩
  have I : Inv T row (id : D → D) none d0 (w :: R) := by
    rw [← hL]
    exact inv_start T SD.plane SD.inv SD.fix row SD.hrow SD.hbip id Function.injective_id SD.hd0
      fun i hi hin => (SD.hmin i hi hin).1
  have hlast : (d0 :: w :: R).getLast (List.cons_ne_nil _ _) = (tauP T ^ n) d0 := by
    rw [← getLast_tauPath T d0 SD.hn]; simp only [hL]
  -- the parts
  have P : PInv T row (id : D → D) vc nx (fun _ => true) (fun _ => true) rowIdx VL d0 (w :: R) := by
    refine ⟨SD.hvc, SD.hnx, fun _ => rfl, fun z _ => SD.hbip z, fun _ _ => ⟨rfl, rfl⟩, SD.repCol,
      SD.repDist, fun z _ hz => SD.cover z hz, ?_, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨Lz, h1, h2, h3⟩ := SD.edges q hq
      exact ⟨Lz, h1, fun z => by simp [h2], h3⟩
    · intro _ _ _ z z' _ _ _ _ e; exact e
    · intro q hq col fz e₁ e₂ e₃ e₄ he
      obtain ⟨_, _, _, he'⟩ := SD.trunk q hq
      rw [he'] at he; exact absurd he (by simp)
    · intro p _ q hq ⟨col, fz, e₁, e₂, e₃, e₄, he⟩
      obtain ⟨_, _, _, he'⟩ := SD.trunk q hq
      rw [he'] at he; exact absurd he (by simp)
  have W0 : WInv base r0 rEnd T row (id : D → D) vc nx (fun _ => true) (fun _ => true) rowIdx VL none
      d0 (w :: R) 0 (fun _ => VL.map Prod.snd) (fun _ => (0, true)) (fun _ => (0, true)) := by
    refine ⟨I, P, SD.rconst, fun z hz => .inl (SD.rlt z hz), fun _ h => absurd h (by simp),
      fun _ => ⟨rfl, SD.hr0⟩, fun h => by omega, fun h => by omega, ?_, fun k hk => by omega, rfl,
      fun k _ hk => by omega, fun k hk => by omega, SD.r0b⟩
    rw [hlast]; exact SD.hrEnd
  have X0 : XInv base T row vc (fun _ => true) rowIdx VL 0 (fun _ => (0, true)) (fun _ => d0) := by
    refine ⟨SD.rinj, fun z hz => absurd hz (by simp), ?_, SD.colUsed, fun k hk => by omega,
      fun z hz => absurd hz (by simp)⟩
    intro q hq q' hq' hc
    rw [SD.colInj q hq q' hq' hc]
    exact Relation.EqvGen.refl _
  obtain ⟨R', VL', W', _, hE, l₁, l₂, q, p', pL, hVL, hvq, hc', hc_l, hVL'⟩ := W0.stage SD.hft
  have X' := X0.stage W0 SD.hft (sg := fun _ => true) (nx := nx) hVL hvq hc' hc_l hVL'
  -- the face `Ω`
  have hs2F : (phi T).SameCycle (T.left d0) (T.left d2) := SD.hface
  have hs2d : T.left d2 ≠ T.left d0 := fun e => SD.hvd (by rw [T.left.injective e])
  have hnc0 : ∀ u ∈ (d0 :: w :: R).dropLast, T.left u ≠ T.left d2 := by
    intro u hu e
    rw [← hL] at hu
    rcases mem_dropLast_tauPath T d0 hu with rfl | ⟨i, hi1, hin, rfl⟩
    · exact SD.hvd (by rw [T.left.injective e])
    · exact (SD.hmin i hi1 hin).2 (T.left.injective e)
  by_cases hsep : (tauP T ^ n) d0 = d0
  · have Om := OmegaInv.first I SD.hft hs2F hs2d (by rw [SD.hrow]; exact SD.hd2) hnc0
      (cEnd' := nd 3 false) (.inl ⟨hlast.trans hsep, rfl⟩) hE
    exact ⟨R', VL', w, _, _, W', X', Om, fun _ => rfl, fun h => absurd (hsep.symm.trans h)
      (fun e => SD.hvd (by rw [e]))⟩
  · have h2 : (tauP T ^ n) d0 = d2 := SD.hend.resolve_left hsep
    have Om := OmegaInv.first I SD.hft hs2F hs2d (by rw [SD.hrow]; exact SD.hd2) hnc0
      (cEnd' := .inl (T.left d2)) (.inr ⟨by rw [hlast]; exact hsep, by rw [hlast, h2], rfl⟩) hE
    exact ⟨R', VL', w, _, _, W', X', Om, fun h => absurd h hsep, fun _ => rfl⟩

/-- Every row number below `base` has a row dart. -/
def RowsHit (base : ℕ) {α : Type} (row : α → Bool) (rowIdx : α → ℕ) : Prop :=
  ∀ r < base, ∃ y, row y = true ∧ rowIdx y = r

/-- **The run keeps a row dart of every old row number**: `exists_runAll`
with `RowsHit` (stages and passes keep the old darts and their rows). -/
theorem exists_runRows (base r0 rEnd A B C : ℕ) (n : ℕ) :
    ∀ {D : Type} [Fintype D] [DecidableEq D]
    (T : PermutationSystem D) (row : D → Bool) (o : D → β) (vc : D → ℕ) (nx : ℕ) (isK sg : D → Bool)
    (rowIdx : D → ℕ) (VL : List (D × Thread.Part ι κ)) (b0 d : D) (R : List D) (m : ℕ)
    (Hist : ℕ → List (Thread.Part ι κ)) (fs ts : ℕ → Thread.Edge) (tieD : ℕ → D)
    (b1 w21 s2 cEnd : D) (Sh : List D),
    WInv base r0 rEnd T row o vc nx isK sg rowIdx VL (some b0) d R m Hist fs ts →
    XInv base T row vc isK rowIdx VL m ts tieD →
    OmegaInv T row d b0 b1 w21 s2 cEnd R Sh →
    rowIdx b1 = A → rowIdx w21 = B → rowIdx s2 = C → RowsHit base row rowIdx →
    ThreadConn.Conn T → ThreadWalk.weight T o (d :: R) = n →
    ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (T' : PermutationSystem D')
      (row' : D' → Bool) (o' : D' → β) (vc' : D' → ℕ) (nx' : ℕ) (isK' sg' : D' → Bool)
      (rowIdx' : D' → ℕ) (VL' : List (D' × Thread.Part ι κ)) (b0' d' : D') (m' : ℕ)
      (Hist' : ℕ → List (Thread.Part ι κ)) (fs' ts' : ℕ → Thread.Edge) (tieD' : ℕ → D')
      (b1' w21' s2' cEnd' : D') (Sh' : List D'),
      WInv base r0 rEnd T' row' o' vc' nx' isK' sg' rowIdx' VL' (some b0') d' [] m' Hist' fs' ts' ∧
      XInv base T' row' vc' isK' rowIdx' VL' m' ts' tieD' ∧
      OmegaInv T' row' d' b0' b1' w21' s2' cEnd' [] Sh' ∧
      rowIdx' b1' = A ∧ rowIdx' w21' = B ∧ rowIdx' s2' = C ∧
      (cEnd = s2 → cEnd' = s2') ∧ (cEnd = w21 → cEnd' = w21') ∧ Hist' 0 = Hist 0 ∧
      RowsHit base row' rowIdx' ∧ ThreadConn.Conn T' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D _ _ T row o vc nx isK sg rowIdx VL b0 d R m Hist fs ts tieD b1 w21 s2 cEnd Sh W X Om
      hA hB hC hR hK hn
    cases R with
    | nil =>
      exact ⟨D, inferInstance, inferInstance, T, row, o, vc, nx, isK, sg, rowIdx, VL, b0, d, m, Hist,
        fs, ts, tieD, b1, w21, s2, cEnd, Sh, W, X, Om, hA, hB, hC, id, id, rfl, hR, hK⟩
    | cons w R =>
      by_cases hft : fOf T d = tOf T d
      · have hp : T.left (tOf T d) = tOf T d := by
          have := left_fOf T d; rwa [hft] at this
        obtain ⟨W', hlt⟩ := W.pass hp
        exact ih _ (hn ▸ hlt) T row o vc nx isK sg rowIdx VL b0 w R m Hist fs ts tieD b1 w21 s2 cEnd
          _ W' X (Om.pass W.inv hp) hA hB hC hR hK rfl
      · obtain ⟨R', VL', W', hlt, hE, l₁, l₂, q, p', pL, hVL, hvq, hc', hc_l, hVL'⟩ := W.stage hft
        have X' := X.stage W hft (sg := sg) (nx := nx) hVL hvq hc' hc_l hVL'
        have Om' := Om.stage W.inv rfl hft hE
        have hR' : RowsHit base (newRow row) (newRowIdx d rowIdx (base + m) (base + m + 1)) := by
          intro r hr
          obtain ⟨y, hy, hyr⟩ := hR r hr
          exact ⟨.inl y, hy, hyr⟩
        obtain ⟨D', i1, i2, T', row', o', vc', nx', isK', sg', rowIdx', VL'', b0', d', m', Hist', fs',
          ts', tieD', b1', w21', s2', cEnd', Sh', W'', X'', Om'', hA', hB', hC', hE1, hE2, h0, hR'', hK''⟩ :=
          ih _ (hn ▸ hlt) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W' X' Om'
            (by simp [newRowIdx, hA]) (by simp [newRowIdx, hB]) (by simp [newRowIdx, hC]) hR'
            (ThreadConn.stage_connected (W.inv.stage_hyp hft) hK) rfl
        exact ⟨D', i1, i2, T', row', o', vc', nx', isK', sg', rowIdx', VL'', b0', d', m', Hist', fs', ts',
          tieD', b1', w21', s2', cEnd', Sh', W'', X'', Om'', hA', hB', hC',
          fun h => hE1 (by rw [h]), fun h => hE2 (by rw [h]), by rw [h0]; simp, hR'', hK''⟩

/-- **The run from the start data to the end**: all invariants with an empty
future; the corner of `ρ₀` at row `base`, the corner of `r₁` at row `r0`, the
corner of `r₂` at the row of `d₂`; the end is `d₂` (linked) or `d₀`
(separated). -/
theorem StartData.run {base r0 rEnd : ℕ} {T : PermutationSystem D} {row : D → Bool} {vc : D → ℕ}
    {nx : ℕ} {rowIdx : D → ℕ} {VL : List (D × Thread.Part ι κ)} {d0 d2 : D} {n : ℕ}
    (SD : StartData base r0 rEnd T row vc nx rowIdx VL d0 d2 n) (hR : RowsHit base row rowIdx)
    (hK : ThreadConn.Conn T) :
    ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (T' : PermutationSystem D')
      (row' : D' → Bool) (o' : D' → D) (vc' : D' → ℕ) (nx' : ℕ) (isK' sg' : D' → Bool)
      (rowIdx' : D' → ℕ) (VL' : List (D' × Thread.Part ι κ)) (b0' d' : D') (m' : ℕ)
      (Hist' : ℕ → List (Thread.Part ι κ)) (fs' ts' : ℕ → Thread.Edge) (tieD' : ℕ → D')
      (b1' w21' s2' cEnd' : D') (Sh' : List D'),
      WInv base r0 rEnd T' row' o' vc' nx' isK' sg' rowIdx' VL' (some b0') d' [] m' Hist' fs' ts' ∧
      XInv base T' row' vc' isK' rowIdx' VL' m' ts' tieD' ∧
      OmegaInv T' row' d' b0' b1' w21' s2' cEnd' [] Sh' ∧
      rowIdx' b1' = base ∧ rowIdx' w21' = r0 ∧ rowIdx' s2' = rowIdx d2 ∧
      ((tauP T ^ n) d0 = d2 → cEnd' = s2') ∧ ((tauP T ^ n) d0 = d0 → cEnd' = w21') ∧
      Hist' 0 = VL.map Prod.snd ∧ RowsHit base row' rowIdx' ∧ ThreadConn.Conn T' := by
  obtain ⟨R', VL', w, Sh, cEnd, W, X, Om, hsep, hlink⟩ := SD.first
  have hrt : row (tOf T d0) = false := by
    simp only [tOf]; rw [SD.hbip, SD.hrow, SD.hd0]; rfl
  have hdt : ¬ T.left.SameCycle d0 (tOf T d0) := fun hs => by
    have := row_of_sameCycle SD.hrow hs
    rw [SD.hd0, hrt] at this
    cases this
  have hS : StageHyp T d0 none :=
    { plane := SD.plane, inv := SD.inv, fix := SD.fix, ft := SD.hft, dt := hdt,
      last := fun b0 h => nomatch h }
  obtain ⟨D', i1, i2, T', row', o', vc', nx', isK', sg', rowIdx', VL'', b0', d', m', Hist', fs', ts',
    tieD', b1', w21', s2', cEnd', Sh', W', X', Om', hA, hB, hC, hE1, hE2, h0, hR', hK'⟩ :=
    exists_runRows base r0 rEnd base r0 (rowIdx d2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      W X Om (by simp [newRowIdx]) (by simp [newRowIdx, SD.hr0]) (by simp [newRowIdx, SD.rconst d2 SD.hd2])
      (fun r hr => by obtain ⟨y, hy, hyr⟩ := hR r hr; exact ⟨.inl y, hy, hyr⟩)
      (ThreadConn.stage_connected hS hK) rfl
  exact ⟨D', i1, i2, T', row', o', vc', nx', isK', sg', rowIdx', VL'', b0', d', m', Hist', fs', ts',
    tieD', b1', w21', s2', cEnd', Sh', W', X', Om', hA, hB, hC, fun h => hE1 (hlink h),
    fun h => hE2 (hsep h), by rw [h0]; simp, hR', hK'⟩

end SymPlGH.Hardness.Sorted.ThreadStart
