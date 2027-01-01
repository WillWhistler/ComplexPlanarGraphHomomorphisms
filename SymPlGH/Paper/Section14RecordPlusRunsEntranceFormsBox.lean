module

public import SymPlGH.Paper.Section14RecordPlusRunsFormBoxes
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFormsAt
public import SymPlGH.Paper.Section14RecordPlusRunsFormGatherBox
public import SymPlGH.Paper.Section14RecordPlusRunsFormBaseVector
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCover

/-!
# The runs of a box of the entrance against its completed map (Lemma 14.21, proof of Lemma 14.23, `Boxes`)

A box of the entrance and its completed map are written as the fixed map from the base vectors of its bank wires to
the string of the box, and the box itself (`boxStep`). Their expansions are the coupons with a marker on each leg;
both are gathering maps with the same output runs (`gatherShape_wrapOcc`), the markers of the corresponding target legs
carry the same leaf letters, starts and auxiliary flags, and no node of the program occurs in either
(`wrapOcc_noOcc`). So the runs of the completed map follow those of the box (`formOK_boxStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Wrap

variable {ws : WordProgram} (i : ℕ)
  (hE : portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false) = []) {u v : Word}
  (hv : ∀ a ∈ v, (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1)
  (k : Fin P.R.signature.coupons)

include hE hv in
/-- **The target letters of a box with a marker on each leg** are the target letters of the markers of its target. -/
theorem tgtLetter_wrapOcc {j : ℕ} (hj : j < v.length) :
    tgtLetter (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) k u v) j = (u.length + 2 + j, 1) := by
  have l0 : leafCount (markersOn Cat ws i 0 u) = u.length + 1 := leafCount_markersOn i 0 u
  have hT : runTgt (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) k u v) 0 =
      (List.range v.length).map (fun j => ((0 + leafCount (markersOn Cat ws i 0 u) +
        leafCount (CExpr.occ (S := P.R.signature) k) + j, 1), false)) :=
    runTgt_markersOn i hE v hv u.length _
  unfold tgtLetter
  rw [hT, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp only [List.getElem_map, List.getElem_range, l0]
  ext <;> simp [leafCount] <;> omega

theorem markers_markersOn_port : ∀ (w : Word) (off : ℕ) {e : ℕ × ℕ × (ℕ × Bool)},
    e ∈ markers (markersOn Cat ws i off w) → ∃ a ∈ w, e.2.2 = (Cat.leafAddr ws a, true)
  | [], off, e, he => by simp [markersOn, PlusCatalogue.readsAt, markers, leavesFrom] at he
  | a :: w, off, e, he => by
      rw [markers_markersOn_cons, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact ⟨a, by simp, rfl⟩
      · obtain ⟨b, hb, h⟩ := markers_markersOn_port w (off + 1) he'
        exact ⟨b, by simp [hb], h⟩

/-- **The markers of a box with a marker on each leg** are on letters of its two words. -/
theorem markers_wrapOcc_port {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers (Cat.wrapOcc ws (Cat.legTag ws i 0) k u v)) :
    ∃ a, (a ∈ u ∨ a ∈ v) ∧ e.2.2 = (Cat.leafAddr ws a, true) := by
  have hG : Cat.wrapOcc ws (Cat.legTag ws i 0) k u v =
      .comp (markersOn Cat ws i 0 u) (.comp (.occ k) (markersOn Cat ws i u.length v)) := rfl
  rw [hG, mem_markers_comp] at he
  rcases he with he | ⟨e', he', rfl⟩
  · obtain ⟨a, ha, h⟩ := markers_markersOn_port i u 0 he
    exact ⟨a, .inl ha, h⟩
  · rw [mem_markers_comp] at he'
    rcases he' with he' | ⟨e'', he'', rfl⟩
    · simp [markers, leavesFrom] at he'
    · obtain ⟨a, ha, h⟩ := markers_markersOn_port i v u.length he''
      exact ⟨a, .inr ha, h⟩

end Wrap

variable {R : Record}

/-- **A box with its completed map has the runs of the map against the box.** -/
theorem formOK_boxStep (hE : Record.ExpOK Cat K R)
    (hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
    (banks : List ℕ) (base₀ : ℕ) (Rw Lw : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record)
    (hx : ExtE (boxStep banks base₀ Rw Lw tag t g r).1 R) :
    Record.FormOK Cat K R r.exprs.length (boxStep banks base₀ Rw Lw tag t g r) := by
  set n := r.exprs.length with hn
  set s := bankNodes banks base₀ Rw Lw with hs
  have hlen : (boxStep banks base₀ Rw Lw tag t g r).1.exprs.length = n + 2 := by
    simp [boxStep, Record.pushExprs_length, n]
  have e0 : R.exprs[n]? = some (.fixedMap tag s g) := hx.getElem?_push (i := 0) rfl
  have e1 : R.exprs[n + 1]? = some (.fixed t [] g) := hx.getElem?_push (i := 1) rfl
  refine ⟨by show n < _; omega, by show n + 1 < _; omega, fun _ => ?_⟩
  show Record.FormAtX Cat K R n (n + 1) ∧ Record.TgtNodesAt K R (n + 1) ∧
    MapCodesIn R (Record.nodeTagged Cat K R n) n (boxStep banks base₀ Rw Lw tag t g r).1.exprs.length
  obtain ⟨hj0, he0⟩ := List.getElem?_eq_some_iff.mp e0
  obtain ⟨hj1, he1⟩ := List.getElem?_eq_some_iff.mp e1
  have hc0 := hE.cov _ (List.getElem_mem hj0)
  have hc1 := hE.cov _ (List.getElem_mem hj1)
  rw [he0] at hc0
  rw [he1] at hc1
  obtain ⟨kA, hkA⟩ := Option.isSome_iff_exists.mp
    (show (Cat.fixed tag (legWord R.program s) (legWord R.program g)).isSome from hc0)
  obtain ⟨kB, hkB⟩ := Option.isSome_iff_exists.mp
    (show (Cat.fixed t (legWord R.program []) (legWord R.program g)).isSome from hc1)
  have hl0 : R.exprLegs K n = some (s.map (Item.node · false), g.map (Item.node · false)) := by
    rw [exprLegs_eq K R n hj0, he0]; rfl
  have hl1 : R.exprLegs K (n + 1) = some ([], g.map (Item.node · false)) := by
    rw [exprLegs_eq K R _ hj1, he1]; rfl
  -- the target items
  have hT : Record.TgtNodesAt K R (n + 1) := by
    intro sa ta h it hit
    rw [hl1] at h
    cases h
    obtain ⟨s', t', hl', -, -, hon⟩ := hE.typed _ hj1
    rw [hl1] at hl'
    cases hl'
    have hp := hon it (by simp only [List.nil_append]; exact hit)
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
    simp only [Item.InProgram] at hp
    simp [itemIsNode, hp]
  have p0' := plusAt_fixedMap (Cat := Cat) (K := K) e0 hkA
  refine ⟨⟨⟨_, _, hl0, hl1⟩, ?_⟩, hT, by
    rw [nodeTagged_eq_of_plusAt p0', hlen]; exact (mapCodesIn_wrapOcc (Cat := Cat) e0 kA).mono (by omega)⟩
  -- the expansions
  set W := Cat.plusProgram R.program with hW
  set u := Cat.flatW (legWord R.program s) with hu
  set v := Cat.flatW (legWord R.program g) with hv
  have p0 := plusAt_fixedMap (Cat := Cat) (K := K) e0 hkA
  have p1 := plusAt_fixed_at (Cat := Cat) (K := K) e1 hkB
  have hnil : Cat.flatW (legWord R.program []) = [] := rfl
  rw [hnil] at p1
  rw [nodeTagged_eq_of_plusAt p0, nodeTagged_eq_of_plusAt p1]
  have hEmp : portWordAt W (Cat.emptyAddr R.program, false) = [] := by
    rw [portWordAt, if_neg (by simp), Cat.word_emptyAddr]
  have hul : ∀ a ∈ u, a ∈ Cat.letters := PlusCatalogue.flatW_listed _
  have hvl : ∀ a ∈ v, a ∈ Cat.letters := PlusCatalogue.flatW_listed _
  have hu1 : ∀ a ∈ u, (portWordAt W (Cat.leafAddr R.program a, true)).length = 1 :=
    fun a ha => portWordAt_leafAddr_true_length R.program (hul a ha)
  have hv1 : ∀ a ∈ v, (portWordAt W (Cat.leafAddr R.program a, true)).length = 1 :=
    fun a ha => portWordAt_leafAddr_true_length R.program (hvl a ha)
  have hwA := Cat.fixed_words _ _ _ _ hkA
  have hwB := Cat.fixed_words _ _ _ _ hkB
  have hinA : (P.R.signature.input kA).length = u.length := by rw [hwA.1]; simp [u, PlusCatalogue.flatW]
  have houtA : (P.R.signature.output kA).length = v.length := by rw [hwA.2]; simp [v, PlusCatalogue.flatW]
  have hinB : (P.R.signature.input kB).length = ([] : Word).length := by rw [hwB.1]; simp [legWord]
  have houtB : (P.R.signature.output kB).length = v.length := by rw [hwB.2]; simp [v, PlusCatalogue.flatW]
  have GD := gatherShape_wrapOcc (ws := R.program) n hEmp hu1 hv1 kA hinA houtA
  have GB := gatherShape_wrapOcc (ws := R.program) (n + 1) hEmp (u := []) (by simp) hv1 kB hinB houtB
  have hport : ∀ {i : ℕ} {k : Fin P.R.signature.coupons} {u' : Word}, (∀ a ∈ u', a ∈ Cat.letters) →
      ∀ e ∈ markers (Cat.wrapOcc R.program (Cat.legTag R.program i 0) k u' v), 0 < (portWordAt W e.2.2).length := by
    intro i k u' hu' e he
    obtain ⟨a, ha, h⟩ := markers_wrapOcc_port i k he
    rw [h, portWordAt_leafAddr_true_length R.program (by rcases ha with ha | ha; exacts [hu' a ha, hvl a ha])]
    omega
  refine ⟨_, _, _, _, _, _, formRunsX_gatherShapes GD GB ?_ ?_ (hport hul) (hport (by simp)) ?_ ?_ ?_ hpos⟩
  · intro j hj j' _ h
    rw [tgtLetter_wrapOcc n hEmp hv1 kA hj] at h
    simp at h
  · intro j hj j' _ h
    rw [tgtLetter_wrapOcc (n + 1) hEmp hv1 kB hj] at h
    simp at h
  · -- the markers of corresponding target legs
    intro j hj e e₀ he he₀
    have hs0 : R.exprs.getD n (.cup 0) = .fixedMap tag s g := by
      rw [List.getD_eq_getElem _ _ hj0, he0]
    have hs1 : R.exprs.getD (n + 1) (.cup 0) = .fixed t [] g := by
      rw [List.getD_eq_getElem _ _ hj1, he1]
    have hw0 : Record.legWords Cat K R n 0 = some (u, v) := by
      unfold Record.legWords; rw [hs0]; simp only [hkA, Option.isSome_some, and_self, if_true]
      rfl
    have hw1 : Record.legWords Cat K R (n + 1) 0 = some ([], v) := by
      unfold Record.legWords; rw [hs1]; simp only [hkB, Option.isSome_some, and_self, if_true]
      simp [v, legWord, PlusCatalogue.flatW]
    have hc : legOfCode e.2.1 = (n, 0, u.length + j) := by rw [he, legOfCode_legCode]
    have hc₀ : legOfCode e₀.2.1 = (n + 1, 0, 0 + j) := by simp [he₀, legOfCode_legCode]
    refine ⟨?_, ?_, ?_⟩
    · unfold Record.markerLeaf Record.legLeaf
      rw [hc, hc₀]
      simp only
      rw [hs0, hs1]
      simp [u, legWord, PlusCatalogue.flatW]
    · unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter
      rw [hc, hc₀]
      simp only
      rw [hw0, hw1]
      simp only [Option.bind_some, List.nil_append, List.length_nil, Nat.zero_add, Nat.not_lt_zero, ite_false,
        show ¬ u.length + j < u.length by omega, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_right (Nat.le_add_right u.length j)]
    · unfold Record.markerAux Record.legAux Record.legLetter
      rw [hc, hc₀]
      simp only
      rw [hw0, hw1]
      simp only [Option.bind_some, List.nil_append, Nat.zero_add,
        List.getElem?_append_right (Nat.le_add_right u.length j), Nat.add_sub_cancel_left]
  · intro q hq hp β
    exact wrapOcc_noOcc hp (Cat.flatAddr_lt R.program q hq) n 0 kA u v hul hvl β
  · intro q hq hp β
    exact wrapOcc_noOcc hp (Cat.flatAddr_lt R.program q hq) (n + 1) 0 kB [] v (by simp) hvl β

end SymPlGH.Paper.Section14Record
