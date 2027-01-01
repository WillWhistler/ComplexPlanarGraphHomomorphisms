module

public import SymPlGH.Even.Direct.Tag3.Tag3ClearSteps
public import SymPlGH.Even.Direct.CopyRotCut

/-!
# What the steps of the clearing leave alone

See Theorem 14.10. The steps of the clearing of a white bigon change the data at the darts
they act on only: a corner pass the stem of its dart, its interval and the interval of the dart before it
(`clearPassD_stem`, `clearPassD_fringe`); a reading of a COPY node from another leg nothing but that node; a clearing the
roots and stems of the darts of its vertex (`clearRootD_off`); a strip on the empty word and a bundling the stem of
their dart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The clearing pass at `i` keeps the fringe at every dart other than `i` and the pair of the dart
    rotated before `i`. -/
theorem clearPassD_fringe (M : LiveMap) (D : ClearData) (i b kk e₀ : ℕ) {k : ℕ} (ki : k ≠ i)
    (kj : k ≠ M.pair (M.rotBefore i)) : (T.clearPassD M D i b kk e₀).fringe k = D.fringe k := by
  unfold clearPassD; split_ifs <;> simp [passedFringe, ki, kj]

/-- The clearing pass keeps legs read off the roots. -/
theorem clearPassD_legs (M : LiveMap) (D : ClearData) (i b kk e₀ v : ℕ) (bs : List ℕ) (h : D.legs v = bs.map D.root) :
    (T.clearPassD M D i b kk e₀).legs v = bs.map (T.clearPassD M D i b kk e₀).root := by
  unfold clearPassD; split_ifs
  · exact h
  · simp only; rw [h, List.map_map]; rfl

/-- **A clearing leaves the darts of the other vertices alone.** -/
theorem clearRootD_off (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (ds : List ℕ) (hds : (i :: ds).Perm (M.blackDarts.filter fun k => M.vertex k = M.vertex i)) (b kk e₀ : ℕ)
    {k : ℕ} (hk : k ∈ M.blackDarts) (vk : M.vertex k ≠ M.vertex i) :
    (T.clearRootD M D i ds b kk e₀).root k = D.root k ∧ (T.clearRootD M D i ds b kk e₀).stem k = D.stem k ∧
      ∀ v, v ≠ M.vertex i → (T.clearRootD M D i ds b kk e₀).legs v = D.legs v := by
  unfold clearRootD
  split_ifs with hs
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  have ki : k ≠ i := fun e => vk (by rw [e])
  have notIn : D.root k ∉ (revChain (clearChain b kk (ds.map D.root) 0)).map (·.1) := by
    rw [revChain_fst, clearChain_fst, List.mem_reverse]
    intro h
    obtain ⟨j, hj, e⟩ := List.mem_map.mp h
    have jIn := List.mem_filter.mp (hds.subset (List.mem_cons_of_mem _ hj))
    have := hW.root_inj jIn.1 hk e
    subst this
    exact vk (of_decide_eq_true jIn.2)
  have look : (clearLinks (sweepName b kk 0) (revChain (clearChain b kk (ds.map D.root) 0))).lookup (D.root k) = none :=
    lookup_none_of_not_mem' _ _ (by rw [clearLinks_fst]; exact notIn)
  have leg : clearLeg (revChain (clearChain b kk (ds.map D.root) 0)) (D.root k) = D.root k := by
    unfold clearLeg
    have : (revChain (clearChain b kk (ds.map D.root) 0)).find? (fun t => t.1 = D.root k) = none := by
      refine List.find?_eq_none.mpr fun t ht e => notIn ?_
      exact List.mem_map.mpr ⟨t, ht, by simpa using e⟩
    rw [this]; rfl
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · simp only [clearedRoot, ki, ↓reduceIte]; exact leg
  · simp only [clearedStem, ki, ↓reduceIte, look, Option.toList_none, List.nil_append]
  · simp only [Function.update_of_ne hv]

end ReplayTable

end SymPlGH.Record.Direct
