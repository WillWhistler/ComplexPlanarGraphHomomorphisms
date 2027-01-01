module

public import SymPlGH.Paper.Section14RecordPlusRunsFormNC
public import SymPlGH.Paper.Section14RecordPlusRunsFormGatherBox
public import SymPlGH.Paper.Section14RecordPlusRunsFlowStarts
public import SymPlGH.Paper.Section14RecordPlusCloseFold

/-!
# The starts of the runs through the gathering map of a juxtaposition (proof of Lemma 14.23, `Boxes`)

The map of the form of a juxtaposition is the gathering map `G` of the kit (the fixed map at the node `g`) composed
before the juxtaposed maps `M = m₁ ⊗ m₂`. The output leg `j` of `G` starts its run exactly when the run of `M` from its
source place `j` has no starting marker (`Record.gather_runStarts_iff`), the clause that the runs of `G ; M` ask of the
gathering map (`RunsShape.gather`).

The run of the composite through the output leg `j` ends at that leg and at the other end of the run of `M` from its
place `j`, a marker `e₀` of `M`: the other end is no place of the source, since the places of the source of `M` carry
distinct letters, all read forwards (a letter read as its dual stands twice, `runSrc_true_dup`), and a run of `M` has
one start. By the balance of the expansion with markers (`flow_balance`) over this run, which meets neither the source
nor the target of the composite, the values of its two ends add up to `0`, for the orientation and for the orientation
of the colour letters: so one of the two legs is left and the other entered, and both are auxiliary when the output
leg is (its letter is no colour letter). Then the output leg is a start exactly when `e₀` is not.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

/-! ## The flags of the source -/

section Flags

variable {n : ℕ} {S : CouponSignature n}

theorem lettersAt_flag {o m k : ℕ} {b b' : Bool} {x : ℕ × ℕ} (h : (lettersAt o m b)[k]? = some (x, b')) : b' = b := by
  rw [lettersAt_getElem?] at h
  split_ifs at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact h.2.symm

/-- **A letter read as its dual at the source stands at a second place of the source** (the two letters of a cap). -/
theorem runSrc_true_dup (W : WordProgram) : ∀ (c : CExpr S) (o k : ℕ) (x : ℕ × ℕ),
    (runSrc W c o)[k]? = some (x, true) → ∃ k', k' ≠ k ∧ ∃ b, (runSrc W c o)[k']? = some (x, b)
  | .comp f _, o, k, x, h => runSrc_true_dup W f o k x h
  | .tensor f g, o, k, x, h => by
      simp only [runSrc] at h ⊢
      by_cases hk : k < (runSrc W f o).length
      · rw [List.getElem?_append_left hk] at h
        obtain ⟨k', hne, b, hb⟩ := runSrc_true_dup W f o k x h
        have hk' : k' < (runSrc W f o).length := by
          by_contra hc; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
        exact ⟨k', hne, b, by rw [List.getElem?_append_left hk', hb]⟩
      · rw [List.getElem?_append_right (by omega)] at h
        obtain ⟨k', hne, b, hb⟩ := runSrc_true_dup W g _ _ x h
        refine ⟨(runSrc W f o).length + k', by omega, b, ?_⟩
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hb]
  | .cap w, o, k, x, h => by
      simp only [runSrc] at h ⊢
      have hl1 : ((lettersAt o (portWordAt W w).length true).reverse).length = (portWordAt W w).length := by
        simp [length_lettersAt]
      by_cases hk : k < (portWordAt W w).length
      · rw [List.getElem?_append_left (by omega), List.getElem?_reverse (by rw [length_lettersAt]; omega),
          length_lettersAt, lettersAt_getElem?, if_pos (by omega)] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        refine ⟨(portWordAt W w).length + ((portWordAt W w).length - 1 - k), by omega, false, ?_⟩
        rw [List.getElem?_append_right (by omega), hl1, Nat.add_sub_cancel_left, lettersAt_getElem?, if_pos (by omega)]
      · rw [List.getElem?_append_right (by omega), hl1, lettersAt_getElem?] at h
        split_ifs at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        cases h.2
  | .cup _, o, k, x, h => by simp [runSrc] at h
  | .occ _, _, _, _, h => by simp only [runSrc] at h; exact absurd (lettersAt_flag h) (by decide)
  | .read _, _, _, _, h => by simp only [runSrc] at h; exact absurd (lettersAt_flag h) (by decide)
  | .select _, _, _, _, h => by simp only [runSrc] at h; exact absurd (lettersAt_flag h) (by decide)
  | .table _ _ _, _, _, _, h => by simp only [runSrc] at h; exact absurd (lettersAt_flag h) (by decide)
  | .identity _, _, _, _, h => by simp only [runSrc] at h; exact absurd (lettersAt_flag h) (by decide)

/-- With distinct letters at the places of the source, every place is read forwards. -/
theorem runSrc_flag_false {W : WordProgram} {c : CExpr S}
    (hnd : ∀ j < (runSrc W c 0).length, ∀ k < (runSrc W c 0).length,
      ((runSrc W c 0).getD j ((0, 0), false)).1 = ((runSrc W c 0).getD k ((0, 0), false)).1 → j = k)
    {k : ℕ} (hk : k < (runSrc W c 0).length) : ((runSrc W c 0).getD k ((0, 0), false)).2 = false := by
  cases hb : ((runSrc W c 0).getD k ((0, 0), false)).2 with
  | false => rfl
  | true =>
      exfalso
      have h0 : (runSrc W c 0)[k]? = some (((runSrc W c 0).getD k ((0, 0), false)).1, true) := by
        rw [List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk] at *
        rw [← hb]
      obtain ⟨k', hne, b, hb'⟩ := runSrc_true_dup W c 0 k _ h0
      have hk' : k' < (runSrc W c 0).length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hb'; cases hb'
      have e : ((runSrc W c 0).getD k' ((0, 0), false)).1 = ((runSrc W c 0).getD k ((0, 0), false)).1 := by
        rw [List.getD_eq_getElem _ _ hk']
        rw [List.getElem?_eq_getElem hk'] at hb'
        simp only [Option.some.injEq] at hb'
        rw [hb']
      exact hne (hnd k' hk' k hk e)

end Flags

/-! ## The markers and the ends of a piece -/

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}


theorem markF_fst {e : ℕ × CExpr P.R.signature} {m : ℕ × ℕ × (ℕ × Bool)} (h : markF e = some m) : m.1 = e.1 := by
  obtain ⟨o, d⟩ := e
  cases d with
  | table l s t =>
      simp only [markF] at h
      split_ifs at h
      simp only [Option.some.injEq] at h
      rw [← h]
  | _ => simp [markF] at h

/-- **Two markers at one leaf are equal.** -/
theorem markers_unique {c : CExpr P.R.signature} {e e' : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers c)
    (he' : e' ∈ markers c) (h : e.1 = e'.1) : e = e' := by
  rw [markers_eq_markF] at he he'
  obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.mp he
  obtain ⟨p', hp', hpe'⟩ := List.mem_filterMap.mp he'
  have h1 : p.1 = p'.1 := by rw [← markF_fst hpe, ← markF_fst hpe', h]
  obtain ⟨o, d⟩ := p
  obtain ⟨o', d'⟩ := p'
  simp only at h1
  subst h1
  obtain rfl := leaf_unique hp hp'
  rw [hpe] at hpe'
  exact Option.some.inj hpe'

/-- **A marker of a piece is the marker of a leg of a local tensor of the record.** -/
theorem blk_marker {c : CExpr P.R.signature} (hB : Blk Cat r.program (recQ Cat K r) c)
    {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers c) :
    ∃ i j off a u v, Record.legWords Cat K r i j = some (u, v) ∧ (∀ b ∈ u ++ v, b ∈ Cat.letters) ∧
      (u ++ v)[off]? = some a ∧ (e.1, Cat.legTag r.program i j off a) ∈ leavesFrom c 0 ∧
      e.2.1 = legCode i j off := by
  simp only [markers, List.mem_filterMap] at he
  obtain ⟨e', he', hm⟩ := he
  rcases blk_leaf hB 0 e' he' with h | ⟨k, h⟩ | ⟨i, j, off, a, u, v, hQ, hl, ha, h⟩
  · obtain ⟨o, d⟩ := e'
    simp only at h hm
    cases d <;> simp_all [PlusCatalogue.FlowLeaf, PlusCatalogue.GoodTable]
  · obtain ⟨o, d⟩ := e'
    simp only at h hm
    subst h
    simp at hm
  · obtain ⟨o, d⟩ := e'
    simp only at h hm
    subst h
    simp only [legTag_eq] at hm
    simp only [Bool.and_self, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hm
    subst hm
    exact ⟨i, j, off, a, u, v, hQ, hl, ha, he', rfl⟩

theorem blk_ends_mem {c : CExpr P.R.signature} (hB : Blk Cat r.program (recQ Cat K r) c) (wt : Fin P.R.letters → ℤ)
    {p : (ℕ × ℕ) × ℤ} (hp : p ∈ tagEnds Cat K r wt c 0) : ∃ e ∈ markers c, p.1 = (e.1, 0) := by
  simp only [tagEnds, List.mem_flatMap] at hp
  obtain ⟨e, he, hp⟩ := hp
  rcases endEntries_blk wt (blk_leaf hB 0 e he) with h | ⟨i, j, off, a, u, v, -, -, -, h2, h⟩
  · rw [h] at hp; simp at hp
  · rw [h, List.mem_singleton] at hp
    subst hp
    obtain ⟨o, d⟩ := e
    simp only at h2
    subst h2
    exact ⟨_, markers_of_leaf he, rfl⟩

theorem blk_ends_nodup {c : CExpr P.R.signature} (hB : Blk Cat r.program (recQ Cat K r) c) (wt : Fin P.R.letters → ℤ) :
    ((tagEnds Cat K r wt c 0).map Prod.fst).Nodup := by
  simp only [tagEnds, List.map_flatMap]
  rw [List.nodup_flatMap]
  have hkeys : ∀ e ∈ leavesFrom c 0, ∀ y ∈ (endEntries Cat K r wt e).map Prod.fst, y = (e.1, 0) := by
    intro e he y hy
    rcases endEntries_blk wt (blk_leaf hB 0 e he) with h | ⟨i, j, off, a, u, v, -, -, -, -, h⟩
    · rw [h] at hy; simp at hy
    · rw [h] at hy; simpa using hy
  refine ⟨fun e he => ?_, ?_⟩
  · rcases endEntries_blk wt (blk_leaf hB 0 e he) with h | ⟨i, j, off, a, u, v, -, -, -, -, h⟩
    · rw [h]; simp
    · rw [h]; simp
  · have hp := List.pairwise_map.mp (leavesFrom_nodup c 0)
    refine hp.imp_of_mem (fun {e e'} he he' hne => ?_)
    intro y hy hy'
    rw [hkeys e he y hy] at hy'
    have := hkeys e' he' _ hy'
    simp only [Prod.mk.injEq, and_true] at this
    exact hne this

theorem blk_ends_of_leaf (wt : Fin P.R.letters → ℤ) {c : CExpr P.R.signature} {y : ℕ × ℕ} {i j off : ℕ} {a : Letter}
    (hle : (y.1, Cat.legTag r.program i j off a) ∈ leavesFrom c 0) (h2 : y.2 = 0) :
    (y, markerVal Cat K r wt (legCode i j off)) ∈ tagEnds Cat K r wt c 0 := by
  simp only [tagEnds, List.mem_flatMap]
  refine ⟨_, hle, ?_⟩
  have : y = (y.1, 0) := by ext <;> simp [h2]
  rw [this]
  simp [endEntries, legTag_eq]

theorem slotSum_eq_zero {n : ℕ} {C : ℕ × ℕ → Prop} {wt : Fin n → ℤ} {L : List ((ℕ × ℕ) × Bool)} (W : List (Fin n))
    (h : ∀ p ∈ L, ¬ C p.1) : slotSum C wt L W = 0 := by
  unfold slotSum
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  rw [if_neg (h p.1 (List.of_mem_zip hp).1)]

/-! ## The start of an output leg -/

/-- **The start of an output leg of a gathering map** (see the head of the file), for a piece `G ; M` of the
expansion with markers whose expansion with identities at the legs is well typed, the runs of the new letters `N`
of `M` with two end points and one start, and an auxiliary output leg. -/
theorem gather_start_iff (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program)
    {G M c' : CExpr P.R.signature} {U V : List (Fin P.R.letters)} {nI nO : ℕ} {oO cO : ℕ → ℕ} {N : ℕ × ℕ → Prop}
    (hB : Blk Cat r.program (recQ Cat K r) (.comp G M))
    (hL : LegRel (LegPair (Cat.legTag r.program) (Cat.idLeg r.program)) (.comp G M) c')
    (hT : CExpr.Typed P.X (Cat.plusProgram r.program) c' U V)
    (hG : GatherShape (Cat.plusProgram r.program) G nI nO oO cO)
    (hM : RunsShape (Cat.plusProgram r.program) M N
      (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2))
    (hNcl : ∀ x y, LinkedAt (Cat.plusProgram r.program) M 0 x y → N x → N y)
    (hNs : ∀ j < nO, N (srcLetter (Cat.plusProgram r.program) M j))
    (hNt : ∀ vb ∈ runTgt (Cat.plusProgram r.program) M 0, ¬ N vb.1)
    (hlen : (runSrc (Cat.plusProgram r.program) M 0).length = nO)
    (hnd : ∀ j < nO, ∀ k < nO, srcLetter (Cat.plusProgram r.program) M j = srcLetter (Cat.plusProgram r.program) M k →
      j = k)
    (haux : ∀ j < nO, Record.legAux Cat K r (legOfCode (cO j)).1 (legOfCode (cO j)).2.1 (legOfCode (cO j)).2.2 = true) :
    ∀ j < nO, (Record.runStarts Cat K r (legOfCode (cO j)).1 (legOfCode (cO j)).2.1 (legOfCode (cO j)).2.2 = true ↔
      (((runSrc (Cat.plusProgram r.program) M 0).getD j ((0, 0), false)).2 = false ∧
      ∀ e ∈ markers M, LinkedAt (Cat.plusProgram r.program) M 0 (srcLetter (Cat.plusProgram r.program) M j) (e.1, 0) →
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = false)) := by
  intro j hj
  set W := Cat.plusProgram r.program with hW
  have hjl : j < (runSrc W M 0).length := by rw [hlen]; exact hj
  have hflag : ∀ k < nO, ((runSrc W M 0).getD k ((0, 0), false)).2 = false := fun k hk =>
    runSrc_flag_false (fun a ha b hb h => hnd a (by omega) b (by omega) h) (by omega)
  have hmemF : ∀ k < nO, (srcLetter W M k, false) ∈ runSrc W M 0 := by
    intro k hk
    have := getElem?_src (W := W) (E := M) (show k < (runSrc W M 0).length by omega)
    rw [hflag k hk] at this
    exact List.mem_of_getElem? this
  obtain ⟨oth, hne, hv, hlo, hu⟩ := hM.ends_src hjl (hNs j hj)
  rcases oth with o | j'
  swap
  · -- the other end is no place of the source: two places read forwards on one run
    exfalso
    have hj' : j' < nO := by have : j' < (runSrc W M 0).length := hv; omega
    have hjj : j' ≠ j := fun h => hne (by rw [h])
    obtain ⟨a, -, hua⟩ := hM.start _ (srcLetter_letter hjl) (hNs j hj)
    have nomk : ∀ k, (k = j ∨ k = j') → ∀ e ∈ markers M, ¬ RunLinked W M (srcLetter W M k) (e.1, 0) := by
      intro k hk e he hle
      have hlj : LinkedAt W M 0 (srcLetter W M j) (e.1, 0) := by
        rcases hk with rfl | rfl
        · exact hle
        · exact hlo.trans' hle
      rcases hu (.marker e.1) ⟨e, he, rfl⟩ hlj with h | h <;> cases h
    have e1 := hua _ ⟨.inr ⟨hmemF j hj, fun e he _ hle => nomk j (.inl rfl) e he hle⟩, Relation.EqvGen.refl _⟩
    have e2 := hua _ ⟨.inr ⟨hmemF j' hj', fun e he _ hle => nomk j' (.inr rfl) e he hle⟩, hlo⟩
    exact hjj (hnd j' hj' j hj (e2.trans e1.symm))
  obtain ⟨e₀, he₀, rfl⟩ := hv
  have hlo' : LinkedAt W M 0 (srcLetter W M j) (e₀.1, 0) := hlo
  set L := leafCount G with hLdef
  set C : ℕ × ℕ → Prop := fun y => LinkedAt W (.comp G M) 0 (tgtLetter W G j) y with hC
  have hCj : ∀ x' y' φ, RunJoins W (.comp G M) 0 x' y' φ → (C x' ↔ C y') := fun x' y' φ h =>
    ⟨fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ ⟨φ, h⟩),
      fun h2 => Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, h⟩))⟩
  have hLO := fun {w : ℕ × ℕ} => hG.linkedO (M := M) (w := w) hlen hj
  have hGmk : ∀ i < nO, C (oO i, 0) → LinkedAt W M 0 (srcLetter W M j) (srcLetter W M i) := by
    intro i hi hl'
    rcases hLO.mp hl' with ⟨-, k, hk, h1, h2⟩ | ⟨h, -⟩
    · rw [hG.sepO k hk i hi (h2.trans' (hG.linkO i hi).symm')] at h1; exact h1
    · have := hG.oO_lt hi; simp at h; omega
  have hnoI : ∀ i < nI, ¬ C (i, 0) := by
    intro i hi hl'
    rcases hLO.mp hl' with ⟨-, k, hk, -, h2⟩ | ⟨h, -⟩
    · exact hG.sepIO i hi k hk h2.symm'
    · have := hG.src_lt hi; simp at h; omega
  have hMmk : ∀ e ∈ markers M, C (e.1 + L, 0) → LinkedAt W M 0 (srcLetter W M j) (e.1, 0) := by
    intro e he hl'
    rcases hLO.mp hl' with ⟨h, -⟩ | ⟨-, h⟩
    · simp [hLdef] at h
    · simpa [unshiftL, hLdef] using h
  -- the run meets neither the source nor the target of the composite
  have hsrcC : ∀ p ∈ runSrc W (.comp G M) 0, ¬ C p.1 := by
    intro p hp
    obtain ⟨k, hk, hp1, -⟩ := mem_src_index (W := W) (E := G) (show (p.1, p.2) ∈ runSrc W G 0 from hp)
    have hk' : k < nI := by rw [← hG.srcLen]; exact hk
    rw [hp1, hG.srcLetter_eq hk']
    exact hnoI k hk'
  have htgtC : ∀ p ∈ runTgt W (.comp G M) 0, ¬ C p.1 := by
    intro p hp hCp
    have hp' : p ∈ (runTgt W M 0).map (shiftLB L) := by
      rw [← runTgt_zero_add]; exact hp
    obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp hp'
    rcases hLO.mp hCp with ⟨h, -⟩ | ⟨-, h⟩
    · simp [shiftLB, shiftL, hLdef] at h
    · rw [show (shiftLB L vb).1 = shiftL L vb.1 from rfl, unshiftL_shiftL] at h
      exact hNt vb hvb (hNcl _ _ h (hNs j hj))
  have hzero : ∀ wt, WeightOK Cat wt → endSum C (tagEnds Cat K r wt (.comp G M) 0) = 0 := by
    intro wt hw
    obtain ⟨-, -, h⟩ := flow_balance (C := C) hw hl hB hL hT hCj
    rw [slotSum_eq_zero _ htgtC, slotSum_eq_zero _ hsrcC, sub_self] at h
    exact h.symm
  -- the two ends of the run
  obtain ⟨eO, heO, hO1, hO2⟩ := hG.mkO j hj
  obtain ⟨iO, jO, fO, aO, uO, vO, hQO, hlO, haO, hleO, hcO⟩ := blk_marker hB (mem_markers_comp.mpr (.inl heO))
  obtain ⟨i₀, j₀, f₀, a₀, u₀, v₀, hQ₀, hl₀, ha₀, hle₀, hc₀⟩ :=
    blk_marker hB (mem_markers_comp.mpr (.inr ⟨e₀, he₀, rfl⟩))
  simp only at hle₀ hc₀
  have hCa : C (oO j, 0) := hLO.mpr (.inl ⟨hG.oO_lt hj, j, hj, Relation.EqvGen.refl _, hG.linkO j hj⟩)
  have hCb : C (e₀.1 + L, 0) := hLO.mpr (.inr ⟨by simp [hLdef], by simpa [unshiftL, hLdef] using hlo'⟩)
  have hab : ((oO j, 0) : ℕ × ℕ) ≠ (e₀.1 + L, 0) := by
    intro h; simp only [Prod.mk.injEq] at h; have := hG.oO_lt hj; omega
  have honly : ∀ p ∈ tagEnds Cat K r (orientW Cat) (.comp G M) 0 ∪ tagEnds Cat K r (colourOrientW Cat) (.comp G M) 0,
      C p.1 → p.1 = (oO j, 0) ∨ p.1 = (e₀.1 + L, 0) := by
    intro p hp hCp
    have hm : ∃ e ∈ markers (.comp G M), p.1 = (e.1, 0) := by
      rcases List.mem_union_iff.mp hp with hp | hp
      · exact blk_ends_mem hB _ hp
      · exact blk_ends_mem hB _ hp
    obtain ⟨e, he, hpe⟩ := hm
    rw [hpe] at hCp ⊢
    rcases mem_markers_comp.mp he with he | ⟨e', he', rfl⟩
    · rcases hG.marks e he with ⟨i, hi, h⟩ | ⟨i, hi, h, -⟩
      · rw [h] at hCp; exact absurd hCp (hnoI i hi)
      · rw [h] at hCp ⊢
        have hl' := hGmk i hi hCp
        rcases hu (.src i) (show i < (runSrc W M 0).length by omega) hl' with h' | h'
        · simp only [RunEndPt.src.injEq] at h'; exact .inl (by rw [h'])
        · cases h'
    · rcases hu (.marker e'.1) ⟨e', he', rfl⟩ (hMmk e' he' hCp) with h' | h'
      · cases h'
      · simp only [RunEndPt.marker.injEq] at h'; exact .inr (by rw [h'])
  have hpair : ∀ wt, WeightOK Cat wt → (∀ p ∈ tagEnds Cat K r wt (.comp G M) 0, C p.1 →
      p.1 = (oO j, 0) ∨ p.1 = (e₀.1 + L, 0)) →
      markerVal Cat K r wt (legCode iO jO fO) + markerVal Cat K r wt (legCode i₀ j₀ f₀) = 0 := by
    intro wt hw hon
    rw [← hzero wt hw]
    refine (endSum_pair (blk_ends_nodup hB wt) hab (blk_ends_of_leaf wt (y := (oO j, 0)) (by rw [← hO1]; exact hleO) rfl)
      (blk_ends_of_leaf wt (y := (e₀.1 + L, 0)) hle₀ rfl) hon hCa hCb).symm
  have e1 := hpair _ (weightOK_orient hinj) (fun p hp => honly p (List.mem_union_left hp _))
  have e2 := hpair _ (weightOK_colourOrient hinj) (fun p hp => honly p (List.mem_union_right _ hp))
  rw [markerVal_orient hinj hQO hlO haO, markerVal_orient hinj hQ₀ hl₀ ha₀] at e1
  rw [markerVal_colourOrient hinj hQO hlO haO, markerVal_colourOrient hinj hQ₀ hl₀ ha₀] at e2
  have hcodeO : legOfCode (cO j) = (iO, jO, fO) := by rw [← hO2, hcO, legOfCode_legCode]
  have hAO : Record.legAux Cat K r iO jO fO = true := by
    have := haux j hj; rw [hcodeO] at this; exact this
  rw [hAO] at e2
  -- the two legs: one left, one entered, both auxiliary
  have hkey : Record.legLeaving Cat K r iO jO fO = !Record.legLeaving Cat K r i₀ j₀ f₀ ∧
      Record.legAux Cat K r i₀ j₀ f₀ = true := by
    cases h1 : Record.legLeaving Cat K r iO jO fO <;> cases h2 : Record.legLeaving Cat K r i₀ j₀ f₀ <;>
      cases h3 : Record.legAux Cat K r i₀ j₀ f₀ <;> simp only [h1, h2, h3] at e1 e2
    all_goals first | (exfalso; revert e1 e2; norm_num; done) | simp
  have hst₀ : Record.runStarts Cat K r (legOfCode e₀.2.1).1 (legOfCode e₀.2.1).2.1 (legOfCode e₀.2.1).2.2 =
      Record.legLeaving Cat K r i₀ j₀ f₀ := by
    rw [hc₀, legOfCode_legCode]; unfold Record.runStarts; rw [hkey.2, Bool.and_true]
  have hstO : Record.runStarts Cat K r iO jO fO = !Record.legLeaving Cat K r i₀ j₀ f₀ := by
    unfold Record.runStarts; rw [hAO, Bool.and_true, hkey.1]
  rw [hcodeO]
  simp only
  rw [hstO]
  constructor
  · intro h
    refine ⟨hflag j hj, fun e he hle => ?_⟩
    have h1 : e.1 = e₀.1 := by
      rcases hu (.marker e.1) ⟨e, he, rfl⟩ hle with h' | h'
      · cases h'
      · simp only [RunEndPt.marker.injEq] at h'; exact h'
    rw [markers_unique he he₀ h1, hst₀]
    simpa using h
  · rintro ⟨-, h⟩
    have := h e₀ he₀ hlo'
    rw [hst₀] at this
    simp [this]

/-! ## At the gathering map of the kit -/

/-- **The output legs of the gathering map of a juxtaposition start their runs** (see the head of the file): at the
fixed map `g` of the kit before the juxtaposed maps `m₁ ⊗ m₂` (the nodes `a₁`, `a₂` of the expressions, with the runs
of their forms against the nodes `c₁`, `c₂`), on a well-typed covered record whose gathered letters are no colour
letters, the output leg `j` starts exactly when the run of `m₁ ⊗ m₂` from its source place `j` has no starting
marker. -/
theorem Record.gather_runStarts_iff (hinj : Cat.LettersApart) (htr : Cat.TransColour) {R : Record}
    (hl : Cat.WordsListed R.program) (hold : Cat.OldWords R.program) (hwt : R.WellTyped K) (hcov : R.Covered Cat K)
    {g t a₁ a₂ : ℕ} {A B : List ℕ} {k : Fin P.R.signature.coupons}
    (e0 : R.exprs[g]? = some (.fixedMap t A B)) (e1 : R.exprs[g + 1]? = some (.mtensor a₁ a₂))
    (e2 : R.exprs[g + 2]? = some (.mcomp g (g + 1))) (ha₁ : a₁ < g) (ha₂ : a₂ < g)
    (hsome : ∀ j < g, Record.plusAt Cat (Cat.legTag R.program) K R j = some (Record.nodeTagged Cat K R j))
    (hk : Cat.fixed t (legWord R.program A) (legWord R.program B) = some k)
    (hcol : ∀ a ∈ Cat.flatW (legWord R.program B), Cat.isColour a = false)
    {c₁ c₂ : CExpr P.R.signature} {back₁ fwd₁ back₂ fwd₂ : ℕ × ℕ → ℕ × ℕ}
    {bB₁ bF₁ bB₂ bF₂ : ℕ → OccBlock → OccBlock} {NM₁ NC₁ NM₂ NC₂ : ℕ × ℕ → Prop}
    (X₁ : FormRunsX Cat K R (Record.nodeTagged Cat K R a₁) c₁ back₁ fwd₁ bB₁ bF₁ NM₁ NC₁)
    (X₂ : FormRunsX Cat K R (Record.nodeTagged Cat K R a₂) c₂ back₂ fwd₂ bB₂ bF₂ NM₂ NC₂)
    (hlen : (runSrc (Cat.plusProgram R.program)
      (.tensor (Record.nodeTagged Cat K R a₁) (Record.nodeTagged Cat K R a₂)) 0).length =
        (Cat.flatW (legWord R.program B)).length)
    (hnd : ∀ j < (Cat.flatW (legWord R.program B)).length, ∀ k' < (Cat.flatW (legWord R.program B)).length,
      srcLetter (Cat.plusProgram R.program) (.tensor (Record.nodeTagged Cat K R a₁) (Record.nodeTagged Cat K R a₂)) j =
        srcLetter (Cat.plusProgram R.program) (.tensor (Record.nodeTagged Cat K R a₁) (Record.nodeTagged Cat K R a₂)) k' →
      j = k') :
    ∀ j < (Cat.flatW (legWord R.program B)).length,
      (Record.runStarts Cat K R (legOfCode (legCode g 0 ((Cat.flatW (legWord R.program A)).length + j))).1
          (legOfCode (legCode g 0 ((Cat.flatW (legWord R.program A)).length + j))).2.1
          (legOfCode (legCode g 0 ((Cat.flatW (legWord R.program A)).length + j))).2.2 = true ↔
        (((runSrc (Cat.plusProgram R.program)
          (.tensor (Record.nodeTagged Cat K R a₁) (Record.nodeTagged Cat K R a₂)) 0).getD j ((0, 0), false)).2 = false ∧
        ∀ e ∈ markers (CExpr.tensor (Record.nodeTagged Cat K R a₁) (Record.nodeTagged Cat K R a₂)),
          LinkedAt (Cat.plusProgram R.program) (.tensor (Record.nodeTagged Cat K R a₁) (Record.nodeTagged Cat K R a₂)) 0
            (srcLetter (Cat.plusProgram R.program)
              (.tensor (Record.nodeTagged Cat K R a₁) (Record.nodeTagged Cat K R a₂)) j) (e.1, 0) →
          Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = false)) := by
  set W := Cat.plusProgram R.program with hW
  set u := Cat.flatW (legWord R.program A) with hu
  set v := Cat.flatW (legWord R.program B) with hv
  set m₁ := Record.nodeTagged Cat K R a₁ with hm₁
  set m₂ := Record.nodeTagged Cat K R a₂ with hm₂
  set G := Cat.wrapOcc R.program (Cat.legTag R.program g 0) k u v with hGdef
  -- the expansions of the three nodes
  have pG := plusAt_fixedMap (Cat := Cat) (K := K) e0 hk
  have p1 : Record.plusAt Cat (Cat.legTag R.program) K R (g + 1) = some (.tensor m₁ m₂) := by
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e1
    rw [plusAt_eq Cat _ K R _ hj, hej]
    simp [PlusCatalogue.nodePlus, hsome _ ha₁, hsome _ ha₂, show a₁ < g + 1 by omega, show a₂ < g + 1 by omega, hm₁, hm₂]
  have p2 : Record.plusAt Cat (Cat.legTag R.program) K R (g + 2) = some (.comp G (.tensor m₁ m₂)) := by
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e2
    rw [plusAt_eq Cat _ K R _ hj, hej]
    simp [PlusCatalogue.nodePlus, pG, p1, hGdef, hu, hv]
  have hlt : g + 2 < R.exprs.length := (List.getElem?_eq_some_iff.mp e2).1
  -- a piece of the expansion with markers
  have hB : Blk Cat R.program (recQ Cat K R) (.comp G (.tensor m₁ m₂)) := by
    have hall := blk_plusFrom htr R hcov (R.exprLegs K) 0 [] R.exprs rfl rfl (fun c hc => absurd hc List.not_mem_nil)
    have p2' := p2
    unfold Record.plusAt at p2'
    have hj : g + 2 < (PlusCatalogue.plusFrom Cat R.program (Cat.legTag R.program) K (R.exprLegs K) 0 [] R.exprs).length := by
      rw [plusFrom_length]; simp; omega
    rw [List.getD_eq_getElem _ _ hj] at p2'
    exact hall _ (List.getElem_mem hj) _ p2'
  -- its expansion with identities at the legs is well typed
  have hleg : ∀ i j o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram R.program) (Cat.idLeg R.program i j o a)
      [P.X.letterOf a] [P.X.letterOf a] := fun i j o a ha =>
    typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_leafAddr R.program a ha])
      (by simp [portW, portWordAt, Cat.word_leafAddr R.program a ha])
  obtain ⟨src, tgt, hlg, -⟩ := hwt (g + 2) hlt
  obtain ⟨c', hc', hT⟩ := PlusCatalogue.typed_fold R K (Cat.idLeg R.program) hleg hl hold hwt R.exprs [] [] 0 rfl rfl rfl
    hcov (fun j la h => by simp at h) (g + 2) (src, tgt) hlg
  have hrel := forall₂_getD (plusFrom_legRel Cat R.program (leg₁ := Cat.legTag R.program) (leg₂ := Cat.idLeg R.program) K
    (R.exprLegs K) R.exprs 0 List.Forall₂.nil) (g + 2)
  have p2' := p2
  unfold Record.plusAt at p2'
  rw [p2', hc'] at hrel
  have hL : LegRel (LegPair (Cat.legTag R.program) (Cat.idLeg R.program)) (.comp G (.tensor m₁ m₂)) c' := by
    cases hrel with
    | some h => exact h
  -- the gathering map
  have hG : GatherShape W G u.length v.length (fun j => u.length + 2 + j) (fun j => legCode g 0 (u.length + j)) := by
    obtain ⟨hin, hout⟩ := Cat.fixed_words t _ _ k hk
    have hE : portWordAt (Cat.plusProgram R.program) (Cat.emptyAddr R.program, false) = [] := by
      simp [portWordAt, Cat.word_emptyAddr R.program]
    have hw : ∀ w : Word, ∀ a ∈ Cat.flatW w, (portWordAt (Cat.plusProgram R.program) (Cat.leafAddr R.program a, true)).length = 1 := by
      intro w a ha
      have hal : a ∈ Cat.letters := by
        simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
        obtain ⟨b, -, hb⟩ := ha
        exact Cat.wl_listed b a hb
      simp [portWordAt, Cat.word_leafAddr R.program a hal, WordNode.dualWord]
    have hin' : (P.R.signature.input k).length = u.length := by
      simp [hin, PlusCatalogue.flatW, hu]
    have hout' : (P.R.signature.output k).length = v.length := by
      simp [hout, PlusCatalogue.flatW, hv]
    exact gatherShape_wrapOcc g hE (hw _) (hw _) k hin' hout'
  -- the runs of the juxtaposed maps
  have R₁ : RunsShape W m₁ NM₁ (fun c => Record.runStarts Cat K R (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) :=
    ⟨X₁.newRuns, X₁.newStart⟩
  have R₂ : RunsShape W m₂ NM₂ (fun c => Record.runStarts Cat K R (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) :=
    ⟨X₂.newRuns, X₂.newStart⟩
  have hM := RunsShape.tensor R₁ R₂
  have hr : ∀ z : ℕ × ℕ, leafCount m₁ ≤ z.1 → (newC (leafCount m₁) NM₁ NM₂ z ↔ NM₂ (unshiftL (leafCount m₁) z)) := by
    intro z hz; unfold newC; rw [if_neg (by omega)]
  have hNcl : ∀ x y, LinkedAt W (.tensor m₁ m₂) 0 x y → newC (leafCount m₁) NM₁ NM₂ x → newC (leafCount m₁) NM₁ NM₂ y := by
    intro x y h hx
    have step : ∀ a b, JoinsAt W (.tensor m₁ m₂) 0 a b →
        (newC (leafCount m₁) NM₁ NM₂ a ↔ newC (leafCount m₁) NM₁ NM₂ b) := by
      intro a b hab
      rcases joinsAt_tensor0 m₁ m₂ hab with ⟨h1, h2, ⟨φ, hj⟩⟩ | ⟨h1, h2, ⟨φ, hj⟩⟩
      · rw [newC_lt h1, newC_lt h2]
        exact ⟨X₁.newClosedM a b (Relation.EqvGen.rel _ _ ⟨φ, hj⟩),
          X₁.newClosedM b a (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, hj⟩))⟩
      · rw [hr a h1, hr b h2]
        exact ⟨X₂.newClosedM _ _ (Relation.EqvGen.rel _ _ ⟨φ, hj⟩),
          X₂.newClosedM _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, hj⟩))⟩
    exact (eqvGen_closed _ (fun a b hab => (step a b hab).mp) (fun a b hab => (step a b hab).mpr) h).mp hx
  have hsA : ∀ vb ∈ runSrc W (.tensor m₁ m₂) 0, newC (leafCount m₁) NM₁ NM₂ vb.1 := by
    intro vb hvb
    rw [runSrc_tensor0, List.mem_append] at hvb
    rcases hvb with h | h
    · have := letterAt_range (runSrc_letter (ws := W) m₁ 0 vb h)
      rw [newC_lt (by simpa using this.2)]; exact X₁.newSrc vb.1 ⟨vb.2, h⟩
    · obtain ⟨vb₀, h0, rfl⟩ := List.mem_map.mp h
      show newC (leafCount m₁) NM₁ NM₂ (shiftL (leafCount m₁) vb₀.1)
      rw [newC_shift]; exact X₂.newSrc vb₀.1 ⟨vb₀.2, h0⟩
  have hNt : ∀ vb ∈ runTgt W (.tensor m₁ m₂) 0, ¬ newC (leafCount m₁) NM₁ NM₂ vb.1 := by
    intro vb hvb
    have e : runTgt W (.tensor m₁ m₂) 0 = runTgt W m₁ 0 ++ (runTgt W m₂ 0).map (shiftLB (leafCount m₁)) := by
      show runTgt W m₁ 0 ++ runTgt W m₂ (0 + leafCount m₁) = _
      rw [runTgt_zero_add]
    rw [e, List.mem_append] at hvb
    rcases hvb with h | h
    · have := letterAt_range (runTgt_letter (ws := W) m₁ 0 vb h)
      rw [newC_lt (by simpa using this.2)]; exact X₁.newTgtM vb h
    · obtain ⟨vb₀, h0, rfl⟩ := List.mem_map.mp h
      show ¬ newC (leafCount m₁) NM₁ NM₂ (shiftL (leafCount m₁) vb₀.1)
      rw [newC_shift]; exact X₂.newTgtM vb₀ h0
  -- the output legs are auxiliary
  have hQ : Record.legWords Cat K R g 0 = some (u, v) := by
    unfold Record.legWords
    rw [List.getD_eq_getElem?_getD, e0]
    simp [hk, hu, hv]
  have haux : ∀ j < v.length, Record.legAux Cat K R (legOfCode (legCode g 0 (u.length + j))).1
      (legOfCode (legCode g 0 (u.length + j))).2.1 (legOfCode (legCode g 0 (u.length + j))).2.2 = true := by
    intro j hj
    rw [legOfCode_legCode]
    unfold Record.legAux Record.legLetter
    rw [hQ]
    simp only [Option.bind_some, List.getElem?_append_right (show u.length ≤ u.length + j by omega),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj]
    simp [hcol _ (List.getElem_mem hj)]
  exact gather_start_iff hinj hl hB hL hT hG hM hNcl
    (fun j hj => hsA _ (List.mem_of_getElem? (getElem?_src (by omega)))) hNt hlen hnd haux

end SymPlGH.Paper.Section14Record
