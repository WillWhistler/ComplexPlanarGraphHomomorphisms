module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormStubRunIn
public import SymPlGH.Paper.Section14RecordMoveShadedInvKeys

/-!
# The normal forms of the shaded bigon are a run of steps (proof of Lemma 14.23, `Trees`)

Before its normal forms the shaded bigon has the trees `Record.sbTx` and `Record.sbTy` at `x` and `y`: the re-rooted
trees with the grafts in place of the corners of `P_x` and `Q_y`. With the other vertex trees and the surviving
hanging trees they are the trees `Record.sbTreesWith (sbTx) (sbTy)` (`Record.sbPreTrees`); their keys are those of
the other trees and of the two trees (`Record.sbTreesWith_keys_perm`), distinct and below the first fresh key
(`Record.sbPre_keys`). The normal form of `sbTx`, then that of `sbTy`, is a run of steps with the removals from the
state of these trees to the state of the trees after the move (`Record.sb_runD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

namespace Record

variable (r : Record) (d : ℕ)

/-- The program and the fresh key at the start of the normal forms. -/
def sbS₀ : WordProgram × ℕ := ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)

theorem sb_nx : (r.sbParts d).nx = (r.sbTx d).norm (r.sbS₀ d) := rfl

theorem sb_ny : (r.sbParts d).ny = (r.sbTy d).norm (r.sbParts d).nx.2.1 := rfl

/-- **The trees with `u` at `x` and `w` at `y`**: the vertex trees, then the surviving hanging trees. -/
def sbTreesWith (u w : RTree) : List RTree :=
  ((r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, u)).set (r.sbParts d).iy ((r.sbParts d).vy.1.1, w)).map
    Prod.snd ++ (r.stretches.filter fun s => ubKeep r.graph d s.1).flatMap fun s => s.2.map Prod.snd

/-- The trees before the normal forms. -/
def sbPreTrees : List RTree := r.sbTreesWith d (r.sbTx d) (r.sbTy d)

/-- The steps of the two normal forms, with their data. -/
def sbStepsT : List TStep := (r.sbTx d).normT (r.sbS₀ d) ++ (r.sbTy d).normT (r.sbParts d).nx.2.1

theorem sbStepsT_step : (r.sbStepsT d).map TStep.step = (r.sbParts d).steps := by
  simp only [sbStepsT, List.map_append, RTree.normT_step, SBParts.steps, sb_nx, sb_ny]

theorem sb_rtrees : (r.sb d).rtrees = r.sbTreesWith d (r.sbParts d).nx.1 (r.sbParts d).ny.1 := by
  unfold Record.rtrees sbTreesWith
  rw [Record.sb_vertexTrees, Record.sb_stretches]
  simp [List.flatMap_map]
  rfl

variable {r d}

section Shape

variable (h : SBShape r d)
include h

omit h in
theorem sbTreesWith_length_v (u w : RTree) :
    ((r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, u)).set (r.sbParts d).iy
      ((r.sbParts d).vy.1.1, w)).length = r.vertexTrees.length := by simp

theorem sbTreesWith_get_x (u w : RTree) : (r.sbTreesWith d u w)[(r.sbParts d).ix]? = some u := by
  unfold sbTreesWith
  rw [List.getElem?_append_left (by simpa using h.ix_lt), List.getElem?_map, List.getElem?_set_ne h.ix_ne.symm,
    List.getElem?_set_self h.ix_lt]
  rfl

theorem sbTreesWith_get_y (u w : RTree) : (r.sbTreesWith d u w)[(r.sbParts d).iy]? = some w := by
  unfold sbTreesWith
  rw [List.getElem?_append_left (by simpa using h.iy_lt), List.getElem?_map,
    List.getElem?_set_self (by simpa using h.iy_lt)]
  rfl

theorem sbTreesWith_getElem_x (u w : RTree) (hx : (r.sbParts d).ix < (r.sbTreesWith d u w).length) :
    (r.sbTreesWith d u w)[(r.sbParts d).ix] = u :=
  Option.some.inj ((List.getElem?_eq_getElem hx).symm.trans (sbTreesWith_get_x h u w))

theorem sbTreesWith_getElem_y (u w : RTree) (hy : (r.sbParts d).iy < (r.sbTreesWith d u w).length) :
    (r.sbTreesWith d u w)[(r.sbParts d).iy] = w :=
  Option.some.inj ((List.getElem?_eq_getElem hy).symm.trans (sbTreesWith_get_y h u w))

theorem sbTreesWith_ix_lt (u w : RTree) : (r.sbParts d).ix < (r.sbTreesWith d u w).length := by
  have := h.ix_lt
  unfold sbTreesWith; simp; omega

theorem sbTreesWith_iy_lt (u w : RTree) : (r.sbParts d).iy < (r.sbTreesWith d u w).length := by
  have := h.iy_lt
  unfold sbTreesWith; simp; omega

theorem sbTreesWith_set_x (u w u' : RTree) :
    (r.sbTreesWith d u w).set (r.sbParts d).ix u' = r.sbTreesWith d u' w := by
  unfold sbTreesWith
  rw [List.set_append_left _ _ (by simpa using h.ix_lt)]
  congr 1
  have e := List.map_set (f := Prod.snd)
    (l := (r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, u)).set (r.sbParts d).iy
      ((r.sbParts d).vy.1.1, w)) (i := (r.sbParts d).ix) (a := ((r.sbParts d).vx.1.1, u'))
  simp only at e
  rw [← e, List.set_comm _ _ h.ix_ne.symm, List.set_set]

theorem sbTreesWith_set_y (u w w' : RTree) :
    (r.sbTreesWith d u w).set (r.sbParts d).iy w' = r.sbTreesWith d u w' := by
  unfold sbTreesWith
  rw [List.set_append_left _ _ (by simpa using h.iy_lt)]
  congr 1
  have e := List.map_set (f := Prod.snd)
    (l := (r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, u)).set (r.sbParts d).iy
      ((r.sbParts d).vy.1.1, w)) (i := (r.sbParts d).iy) (a := ((r.sbParts d).vy.1.1, w'))
  simp only at e
  rw [← e, List.set_set]

/-- **The keys of the trees with `u` at `x` and `w` at `y`, by parts.** -/
theorem sbTreesWith_keys_perm (u w : RTree) :
    ((r.sbTreesWith d u w).flatMap RTree.keys).Perm (sbOtherVKeys r d ++ sbOtherSKeys r d ++ u.keys ++ w.keys) := by
  set V := r.vertexTrees
  set V' := (V.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, u)).set (r.sbParts d).iy ((r.sbParts d).vy.1.1, w)
    with hV'
  have hl : V'.length = V.length := by simp [hV']
  have hv := flatMap_perm_two V' (fun v => v.2.keys) (0, .equality .nil) (hl ▸ h.ix_lt) (hl ▸ h.iy_lt) h.ix_ne
  have hgx : V'.getD (r.sbParts d).ix (0, .equality .nil) = ((r.sbParts d).vx.1.1, u) := by
    rw [hV', list_getD_set_ne _ _ _ h.ix_ne.symm, List.getD_eq_getElem _ _ (by simpa using h.ix_lt),
      List.getElem_set_self]
  have hgy : V'.getD (r.sbParts d).iy (0, .equality .nil) = ((r.sbParts d).vy.1.1, w) := by
    rw [hV', List.getD_eq_getElem _ _ (by simpa using h.iy_lt), List.getElem_set_self]
  have hgo : ∀ k, k ≠ (r.sbParts d).ix → k ≠ (r.sbParts d).iy →
      V'.getD k (0, .equality .nil) = V.getD k (0, .equality .nil) := by
    intro k h₁ h₂
    rw [hV', list_getD_set_ne _ _ _ (Ne.symm h₂), list_getD_set_ne _ _ _ (Ne.symm h₁)]
  have ho : (((List.range V'.length).filter fun k => decide (k ≠ (r.sbParts d).ix ∧ k ≠ (r.sbParts d).iy)).map
      fun k => V'.getD k (0, .equality .nil)).flatMap (fun v => v.2.keys) = sbOtherVKeys r d := by
    rw [hl, sbOtherVKeys]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hk
    exact hgo k hk.2.1 hk.2.2
  rw [hgx, hgy, ho] at hv
  have e₁ : (V'.map Prod.snd).flatMap RTree.keys = V'.flatMap fun v => v.2.keys := by simp [List.flatMap_map]
  have e₂ : ((r.stretches.filter fun s => ubKeep r.graph d s.1).flatMap fun s => s.2.map Prod.snd).flatMap
      RTree.keys = sbOtherSKeys r d := by simp [sbOtherSKeys, List.flatMap_assoc, List.flatMap_map]
  unfold sbTreesWith
  rw [List.flatMap_append, e₁, e₂]
  refine (hv.append_right _).trans (List.perm_iff_count.mpr fun x => ?_)
  simp only [List.count_append]
  omega

variable {K : RecordKit} (hI : RunInv K r)
include hI

/-- **The keys of the trees before the normal forms are distinct and below the first fresh key.** -/
theorem sbPre_keys : ((r.sbPreTrees d).flatMap RTree.keys).Nodup ∧
    ∀ κ ∈ (r.sbPreTrees d).flatMap RTree.keys, κ < (r.sbS₀ d).2 := by
  obtain ⟨hnd, hlt⟩ := sb_old_parts hI h
  obtain ⟨hXn, hXm⟩ := sb_pre_x_keys hI h
  obtain ⟨hYn, hYm⟩ := sb_pre_y_keys hI h
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  have hlt' : ∀ κ, κ ∈ (r.sbX d).keys ∨ κ ∈ (r.sbY d).keys ∨ κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∨
      κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) → κ < b := by
    intro κ hκ
    refine hlt κ ?_
    simp only [List.mem_append]
    tauto
  have hp := sbTreesWith_keys_perm h (r.sbTx d) (r.sbTy d)
  refine ⟨hp.nodup_iff.mpr (keys_assemble (F₁ := F₀) hnd hlt (by omega) le_rfl hXn hYn
    (fun κ hκ => ?_) (fun κ hκ => ?_)), fun κ hκ => ?_⟩
  · rcases hXm κ hκ with h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · rcases hYm κ hκ with h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · have hm := hp.subset hκ
    simp only [List.mem_append] at hm
    show κ < F₀
    rcases hm with ((hm | hm) | hm) | hm
    · have := hlt κ (by simp [hm]); omega
    · have := hlt κ (by simp [hm]); omega
    · rcases hXm κ hm with h' | h' | h' | h'
      · have := hlt' κ (Or.inl h'); omega
      · have := hlt' _ (Or.inl h'.2); omega
      · omega
      · have := hlt' κ (Or.inr (Or.inr (Or.inl h'))); omega
    · rcases hYm κ hm with h' | h' | h' | h'
      · have := hlt' κ (Or.inr (Or.inl h')); omega
      · have := hlt' _ (Or.inr (Or.inl h'.2)); omega
      · omega
      · have := hlt' κ (Or.inr (Or.inr (Or.inr h'))); omega

/-- **The two normal forms of the shaded bigon are a run of steps with the removals**, from the state of the trees
before them to the state of the trees after the move. -/
theorem sb_runD : NRunD (r.sbStepsT d) (treesState (r.sbPreTrees d) (r.sbS₀ d))
    (treesState (r.sb d).rtrees (r.sbParts d).ny.2.1) := by
  obtain ⟨hnd, hlt⟩ := sbPre_keys h hI
  obtain ⟨hold, holt⟩ := sb_old_parts hI h
  obtain ⟨hXn, hXm⟩ := sb_pre_x_keys hI h
  obtain ⟨hYn, hYm⟩ := sb_pre_y_keys hI h
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  have hix := sbTreesWith_ix_lt h (r.sbTx d) (r.sbTy d)
  obtain ⟨hr₁, hko₁⟩ := norm_runD_at (r.sbPreTrees d) (r.sbParts d).ix hix (r.sbS₀ d) hnd hlt
  have hgx : (r.sbPreTrees d)[(r.sbParts d).ix] = r.sbTx d := sbTreesWith_getElem_x h _ _ hix
  simp only [hgx] at hr₁ hko₁
  rw [show (r.sbPreTrees d).set (r.sbParts d).ix ((r.sbTx d).norm (r.sbS₀ d)).1 =
    r.sbTreesWith d (r.sbParts d).nx.1 (r.sbTy d) from sbTreesWith_set_x h _ _ _] at hr₁
  rw [← sb_nx] at hr₁ hko₁
  -- the keys after the first normal form
  obtain ⟨nA, cA, hF₁⟩ := hko₁
  have hlt'' : ∀ κ, κ ∈ (r.sbX d).keys ∨ κ ∈ (r.sbY d).keys ∨ κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∨
      κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) → κ < b := by
    intro κ hκ
    refine holt κ ?_
    simp only [List.mem_append]
    tauto
  have hp₁ := sbTreesWith_keys_perm h (r.sbParts d).nx.1 (r.sbTy d)
  have hS₀ : (r.sbS₀ d).2 = F₀ := rfl
  rw [hS₀] at cA hF₁
  have hnd₁ : ((r.sbTreesWith d (r.sbParts d).nx.1 (r.sbTy d)).flatMap RTree.keys).Nodup :=
    hp₁.nodup_iff.mpr (keys_assemble (F₁ := (r.sbParts d).nx.2.1.2) hold holt (by omega) hF₁ nA hYn
      (fun κ hκ => by
        rcases cA κ hκ with h' | h'
        · rcases hXm κ h' with h'' | h'' | h'' | h''
          · exact Or.inl h''
          · exact Or.inr (Or.inl h'')
          · exact Or.inr (Or.inr (Or.inl h''))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h'')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h'))))
      (fun κ hκ => by
        rcases hYm κ hκ with h' | h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))))
  have hlt₁ : ∀ κ ∈ (r.sbTreesWith d (r.sbParts d).nx.1 (r.sbTy d)).flatMap RTree.keys,
      κ < (r.sbParts d).nx.2.1.2 := by
    intro κ hκ
    have hm := hp₁.subset hκ
    simp only [List.mem_append] at hm
    rcases hm with ((hm | hm) | hm) | hm
    · have := holt κ (by simp [hm]); omega
    · have := holt κ (by simp [hm]); omega
    · rcases cA κ hm with h' | h'
      · rcases hXm κ h' with h'' | h'' | h'' | h''
        · have := hlt'' κ (Or.inl h''); omega
        · have := hlt'' _ (Or.inl h''.2); omega
        · omega
        · have := hlt'' κ (Or.inr (Or.inr (Or.inl h''))); omega
      · exact h'.2
    · rcases hYm κ hm with h' | h' | h' | h'
      · have := hlt'' κ (Or.inr (Or.inl h')); omega
      · have := hlt'' _ (Or.inr (Or.inl h'.2)); omega
      · omega
      · have := hlt'' κ (Or.inr (Or.inr (Or.inr h'))); omega
  have hiy := sbTreesWith_iy_lt h (r.sbParts d).nx.1 (r.sbTy d)
  obtain ⟨hr₂, -⟩ := norm_runD_at _ (r.sbParts d).iy hiy (r.sbParts d).nx.2.1 hnd₁ hlt₁
  have hgy : (r.sbTreesWith d (r.sbParts d).nx.1 (r.sbTy d))[(r.sbParts d).iy] = r.sbTy d :=
    sbTreesWith_getElem_y h _ _ hiy
  simp only [hgy] at hr₂
  rw [sbTreesWith_set_y h, ← sb_ny, ← sb_rtrees] at hr₂
  exact NRunD.append hr₁ hr₂

end Shape

end Record

end SymPlGH.Paper.Section14Record
