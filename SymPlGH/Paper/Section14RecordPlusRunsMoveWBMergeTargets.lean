module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRuns

/-!
# The targets and the markers of a content built by rotations, closings and juxtapositions

Carried back to the letters of the content, the target of a rotation by `Y` is the target of the content rotated by
the letters of `Y` (`tgtL_rotE_back`); the target of a closing is the target of `x` without the closed letters
(`tgtL_close_back`); the target of a juxtaposition is the two targets one after the other (`tgtL_tensor_back`).

A marker of a rotation or of a closing is a marker of the content at the same leaf, moved; those of a juxtaposition
are those of the two factors (`markers_tensor`). `MarkRep c β OM` records that the markers of `c` go by `β` to the
old markers `OM` with their codes, and that every old marker is reached; it passes through the three steps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## Targets -/

theorem tgtL_rotE_back (x : CExpr P.R.signature) (Y C : List (ℕ × Bool))
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws Y + Cat.pLen ws C) :
    (tgtL (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0).map (Cat.rotBack ws x Y C) =
      (tgtL (Cat.plusProgram ws) x 0).rotate (Cat.pLen ws Y) := by
  apply List.ext_getElem
  · rw [List.length_map, length_tgtL_rotE, List.length_rotate, hm]; omega
  · intro j h1 h2
    have hpos : 0 < (tgtL (Cat.plusProgram ws) x 0).length := by
      rw [List.length_rotate] at h2; omega
    rw [List.getElem_map, rotBack_tgt Cat ws j _ (List.getElem?_eq_getElem (by simpa using h1)),
      List.getElem_rotate, ← hm, List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]

theorem map_idxOf_nodup {β : Type} {l : List (ℕ × ℕ)} (hl : l.Nodup) (g : ℕ → β) :
    l.map (fun u => g (l.idxOf u)) = (List.range l.length).map g := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.Nodup.idxOf_getElem hl j (by simpa using h1)]

theorem tgtL_close_back (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool))
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws A + 2 * Cat.plen ws y + Cat.pLen ws B) :
    (tgtL (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0).map (Cat.closeBack ws x A y B) =
      (tgtL (Cat.plusProgram ws) x 0).take (Cat.pLen ws A) ++
        (tgtL (Cat.plusProgram ws) x 0).drop (Cat.pLen ws A + 2 * Cat.plen ws y) := by
  set T := tgtL (Cat.plusProgram ws) x 0 with hT
  set lA := leafCount (Cat.idPorts ws A)
  have hS : tgtL (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 =
      tgtL (Cat.plusProgram ws) (Cat.idPorts ws A) (leafCount x) ++
        tgtL (Cat.plusProgram ws) (Cat.idPorts ws B) (leafCount x + lA + 1) := by
    show tgtL (Cat.plusProgram ws) (Cat.capStepM ws A y B) (0 + leafCount x) = _
    rw [Nat.zero_add]
    simp only [tgtL, PlusCatalogue.runTgt_capStepM, List.map_append, lA]
  rw [hS, List.map_append]
  congr 1
  · set l := tgtL (Cat.plusProgram ws) (Cat.idPorts ws A) (leafCount x)
    have hl : l.Nodup := (passPiece_idPorts Cat ws A (leafCount x)).nodup
    have e : l.map (Cat.closeBack ws x A y B) = l.map (fun u => T.getD (l.idxOf u) (0, 0)) := by
      apply List.map_congr_left
      intro u hu
      have hr := tgtL_idPorts_range Cat ws A (leafCount x) hu
      unfold PlusCatalogue.closeBack PlusCatalogue.closePos
      rw [ite_f (by omega), ite_t (by omega)]
    rw [e, map_idxOf_nodup hl (fun j => T.getD j (0, 0)), length_tgtL_idPorts']
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_take]; omega
    · intro j h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_take]
      rw [List.getD_eq_getElem _ _ (by omega)]
  · set l := tgtL (Cat.plusProgram ws) (Cat.idPorts ws B) (leafCount x + lA + 1)
    have hl : l.Nodup := (passPiece_idPorts Cat ws B (leafCount x + lA + 1)).nodup
    have e : l.map (Cat.closeBack ws x A y B) =
        l.map (fun u => T.getD (Cat.pLen ws A + 2 * Cat.plen ws y + l.idxOf u) (0, 0)) := by
      apply List.map_congr_left
      intro u hu
      have hr := tgtL_idPorts_range Cat ws B _ hu
      unfold PlusCatalogue.closeBack PlusCatalogue.closePos
      rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
    rw [e, map_idxOf_nodup hl (fun j => T.getD (Cat.pLen ws A + 2 * Cat.plen ws y + j) (0, 0)),
      length_tgtL_idPorts']
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_drop]; omega
    · intro j h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
      rw [List.getD_eq_getElem _ _ (by omega)]

theorem tgtL_tensor_back (f g : CExpr P.R.signature) (β₁ β₂ : ℕ × ℕ → WPos) :
    (tgtL (Cat.plusProgram ws) (.tensor f g) 0).map
        (fun u => if u.1 < leafCount f then β₁ u else β₂ (unshiftL (leafCount f) u)) =
      (tgtL (Cat.plusProgram ws) f 0).map β₁ ++ (tgtL (Cat.plusProgram ws) g 0).map β₂ := by
  rw [tgtL_tensor, Nat.zero_add, tgtL_offset Cat ws g (leafCount f), List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro u hu
    have := tgtL_lt Cat ws f hu
    rw [ite_t (by omega)]
  · apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply, shiftL, unshiftL, Nat.not_lt.mpr (Nat.le_add_left _ _), ↓reduceIte,
      Nat.add_sub_cancel]

/-! ## Markers -/

theorem markers_leaf_lt {c : CExpr P.R.signature} {e : ℕ × ℕ × (ℕ × Bool)} (h : e ∈ markers c) :
    e.1 < leafCount c := by
  rw [markers_eq_markF] at h
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.mp h
  have := leavesFrom_range c 0 d hd
  rcases d with ⟨o, d⟩
  cases d with
  | table l s t =>
    simp only [markF] at he
    split at he
    · cases he; simpa using this.2
    · cases he
  | _ => simp [markF] at he

/-- **The markers of a juxtaposition** are those of the first factor and those of the second, moved. -/
theorem markers_tensor (f g : CExpr P.R.signature) :
    markers (.tensor f g) = markers f ++ (markers g).map fun e => (e.1 + leafCount f, e.2) := by
  rw [markers_eq_markF, markers_eq_markF, markers_eq_markF]
  simp only [leavesFrom, List.filterMap_append, Nat.zero_add]
  rw [leavesFrom_offset g (leafCount f), List.filterMap_map, List.map_filterMap]
  congr 1
  apply List.filterMap_congr rfl
  intro e _
  simp only [Function.comp_def, markF]
  split
  · split <;> simp
  · simp

/-- **The markers of `c` carried back to old markers**: each marker goes by `β` (at its first letter) to an old
marker with the same code, and every old marker is reached. -/
structure MarkRep (c : CExpr P.R.signature) (β : ℕ × ℕ → WPos) (OM : WPos → ℕ → Prop) : Prop where
  fwd : ∀ e ∈ markers c, OM (β (e.1, 0)) e.2.1
  bwd : ∀ p l, OM p l → ∃ e ∈ markers c, β (e.1, 0) = p

namespace MarkRep

variable {Cat ws}

/-- **The markers of a content**, at the face `f`. -/
theorem base (x : CExpr P.R.signature) (f : ℕ) :
    MarkRep x (WPos.content f) (fun p l => ∃ e ∈ markers x, p = .content f (e.1, 0) ∧ l = e.2.1) where
  fwd e he := ⟨e, he, rfl, rfl⟩
  bwd := by rintro p l ⟨e, he, rfl, -⟩; exact ⟨e, he, rfl⟩

variable {x : CExpr P.R.signature} {β : ℕ × ℕ → WPos} {OM : WPos → ℕ → Prop}

theorem rotE (h : MarkRep x β OM) (Y C : List (ℕ × Bool)) :
    MarkRep (Cat.rotE ws x Y C) (β ∘ Cat.rotBack ws x Y C) OM where
  fwd e he := by
    rw [markers_rotE] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hb := rotBack_shift Cat ws (x := x) (Y := Y) (C := C) (w := (e₀.1, 0)) (markers_leaf_lt he₀)
    simp only [shiftL] at hb
    simp only [Function.comp_apply, hb]
    exact h.fwd e₀ he₀
  bwd p l hp := by
    obtain ⟨e₀, he₀, rfl⟩ := h.bwd p l hp
    refine ⟨(e₀.1 + Cat.rotD ws Y, e₀.2), by rw [markers_rotE]; exact List.mem_map.mpr ⟨e₀, he₀, rfl⟩, ?_⟩
    have hb := rotBack_shift Cat ws (x := x) (Y := Y) (C := C) (w := (e₀.1, 0)) (markers_leaf_lt he₀)
    simp only [shiftL] at hb
    simp only [Function.comp_apply, hb]

theorem close (h : MarkRep x β OM) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) :
    MarkRep (.comp x (Cat.capStepM ws A y B)) (β ∘ Cat.closeBack ws x A y B) OM where
  fwd e he := by
    rw [PlusCatalogue.markers_capStep] at he
    have hb : Cat.closeBack ws x A y B (e.1, 0) = (e.1, 0) := by
      unfold PlusCatalogue.closeBack; rw [ite_t (markers_leaf_lt he)]
    simp only [Function.comp_apply, hb]
    exact h.fwd e he
  bwd p l hp := by
    obtain ⟨e, he, rfl⟩ := h.bwd p l hp
    refine ⟨e, by rw [PlusCatalogue.markers_capStep]; exact he, ?_⟩
    have hb : Cat.closeBack ws x A y B (e.1, 0) = (e.1, 0) := by
      unfold PlusCatalogue.closeBack; rw [ite_t (markers_leaf_lt he)]
    simp only [Function.comp_apply, hb]

theorem tensor {x₁ x₂ : CExpr P.R.signature} {β₁ β₂ : ℕ × ℕ → WPos} {OM₁ OM₂ : WPos → ℕ → Prop}
    (h₁ : MarkRep x₁ β₁ OM₁) (h₂ : MarkRep x₂ β₂ OM₂) :
    MarkRep (.tensor x₁ x₂) (fun u => if u.1 < leafCount x₁ then β₁ u else β₂ (unshiftL (leafCount x₁) u))
      (fun p l => OM₁ p l ∨ OM₂ p l) where
  fwd e he := by
    rw [markers_tensor, List.mem_append] at he
    rcases he with he | he
    · simp only [ite_t (markers_leaf_lt he)]
      exact .inl (h₁.fwd e he)
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      simp only [ite_f (show ¬ e₀.1 + leafCount x₁ < leafCount x₁ by omega), unshiftL, Nat.add_sub_cancel]
      exact .inr (h₂.fwd e₀ he₀)
  bwd p l hp := by
    rcases hp with hp | hp
    · obtain ⟨e, he, rfl⟩ := h₁.bwd p l hp
      refine ⟨e, by rw [markers_tensor]; exact List.mem_append_left _ he, ?_⟩
      simp only [ite_t (markers_leaf_lt he)]
    · obtain ⟨e, he, rfl⟩ := h₂.bwd p l hp
      refine ⟨(e.1 + leafCount x₁, e.2), by
        rw [markers_tensor]; exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩), ?_⟩
      simp only [ite_f (show ¬ e.1 + leafCount x₁ < leafCount x₁ by omega), unshiftL, Nat.add_sub_cancel]

end MarkRep

end SymPlGH.Paper.Section14Record
