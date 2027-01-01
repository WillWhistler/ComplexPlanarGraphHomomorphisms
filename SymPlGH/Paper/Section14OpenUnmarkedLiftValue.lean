module

public import SymPlGH.Paper.Section14OpenUnmarkedLiftOpen

/-!
# The value of the lift

The strip of the lift has the value of the state (`OState.value_strip_liftAt`), so the value of an unmarked state is
the sum of the values of its lift over the colours `0, …, q-1` of the two marks (`OState.value_liftAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

mutual
/-- Substituting at `j` after substituting at another leaf `k` of a tree without the leaf `j`. -/
theorem CTree.substAt_substAt (k j : ℕ) (S X : CTree) (hjk : j ≠ k) : ∀ t : CTree, j ∉ t.leaves →
    (t.substAt k S).substAt j X = t.substAt k (S.substAt j X)
  | .copy cs, h => by
      simp only [CTree.substAt]
      rw [CForest.substAt_substAt k j S X hjk cs (by simpa [CTree.leaves] using h)]
  | .strip W a b t, h => by
      simp only [CTree.substAt]
      rw [CTree.substAt_substAt k j S X hjk t (by simpa [CTree.leaves] using h)]
  | .decoder d a, _ => rfl
  | .leaf i, h => by
      by_cases e : i = k
      · subst e; simp [CTree.substAt]
      · have hij : i ≠ j := fun e' => h (by simp [CTree.leaves, e'])
        simp [CTree.substAt, e, hij]

theorem CForest.substAt_substAt (k j : ℕ) (S X : CTree) (hjk : j ≠ k) : ∀ cs : CForest, j ∉ cs.leaves →
    (cs.substAt k S).substAt j X = cs.substAt k (S.substAt j X)
  | .nil, _ => rfl
  | .cons t rest, h => by
      simp only [CForest.leaves, List.mem_append, not_or] at h
      simp only [CForest.substAt]
      rw [CTree.substAt_substAt k j S X hjk t h.1, CForest.substAt_substAt k j S X hjk rest h.2]
end

variable {K : StrandKit}

mutual
/-- A tree with a tree of the tensor of the leaf `k` in place of the leaf `k` has its tensor. -/
theorem CTree.val_substAt_leafLike (k : ℕ) (S : CTree) (hS : ∀ p κ ℓ, S.val K p κ ℓ = (CTree.leaf k).val K p κ ℓ) :
    ∀ (t : CTree) (p : ℕ) (κ ℓ : ℕ → ℕ), (t.substAt k S).val K p κ ℓ = t.val K p κ ℓ
  | .copy cs, p, κ, ℓ => by
      simp only [CTree.substAt, CTree.val]
      exact CForest.val_substAt_leafLike k S hS cs p κ ℓ
  | .strip W a b t, p, κ, ℓ => by
      simp only [CTree.substAt, CTree.val]
      exact Finset.sum_congr rfl fun i _ => by rw [CTree.val_substAt_leafLike k S hS t]
  | .decoder d a, p, κ, ℓ => rfl
  | .leaf i, p, κ, ℓ => by
      by_cases e : i = k
      · subst e; simp only [CTree.substAt, if_true]; exact hS p κ ℓ
      · simp [CTree.substAt, e]

theorem CForest.val_substAt_leafLike (k : ℕ) (S : CTree)
    (hS : ∀ p κ ℓ, S.val K p κ ℓ = (CTree.leaf k).val K p κ ℓ) :
    ∀ (cs : CForest) (p : ℕ) (κ ℓ : ℕ → ℕ), (cs.substAt k S).val K p κ ℓ = cs.val K p κ ℓ
  | .nil, p, κ, ℓ => rfl
  | .cons t rest, p, κ, ℓ => by
      simp only [CForest.substAt, CForest.val]
      rw [CTree.val_substAt_leafLike k S hS t, CForest.val_substAt_leafLike k S hS rest]
end

theorem CTree.stripMarks_of_not {t : CTree} (h₁ : markOne ∉ t.leaves) (h₂ : markTwo ∉ t.leaves) :
    t.stripMarks = t := by
  unfold CTree.stripMarks
  rw [CTree.substAt_of_not_mem _ _ t h₁, CTree.substAt_of_not_mem _ _ t h₂]

variable {D : Type} [Fintype D] [DecidableEq D]

section LiftValue

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

include hu spot in
/-- The lifted root tree with its marks made trivial has the tensor of the root tree. -/
theorem LiftSpot.val_stripMarks_liftTree {w : VRec D} (hw : w ∈ st.verts) (hcw : c ∈ w.ds) (p : ℕ)
    (κ ℓ : ℕ → ℕ) : (st.liftTree w c).stripMarks.val (Kt.strand (st.C.shore w.root)) p κ ℓ =
      w.tree.val (Kt.strand (st.C.shore w.root)) p κ ℓ := by
  have n₁ : markOne ∉ w.tree.leaves := fun h => uinv_leaf_ne_mark hu hw h (Or.inl rfl) rfl
  have n₂ : markTwo ∉ w.tree.leaves := fun h => uinv_leaf_ne_mark hu hw h (Or.inr rfl) rfl
  unfold OState.liftTree CTree.stripMarks
  split
  · have h10 : markTwo ≠ markOne := markOne_ne_markTwo.symm
    simp [CTree.substAt, CForest.substAt, h10, CTree.val, CForest.val,
      CTree.substAt_of_not_mem _ _ w.tree n₁, CTree.substAt_of_not_mem _ _ w.tree n₂]
  · rename_i hroot
    obtain ⟨-, hw'⟩ : st.black (st.S.left c) = true ∧ True := by
      refine ⟨?_, trivial⟩
      have h₁ := st.C.colour_at_next_vertex (st.S.left c)
      have h₂ := spot.white
      unfold OState.black at h₂ ⊢
      rw [h₁, h₂]; rfl
    have hk := hu.cname_mark (st.S.left c) (by
      have h₁ := st.C.colour_at_next_vertex (st.S.left c)
      have h₂ := spot.white
      unfold OState.black at h₂ ⊢
      rw [h₁, h₂]; rfl)
    rw [CTree.substAt_substAt _ _ _ _ hk.1.symm _ n₁]
    rw [CTree.substAt_substAt _ _ _ _ hk.2.symm _ n₂]
    refine CTree.val_substAt_leafLike _ _ (fun p κ ℓ => ?_) w.tree p κ ℓ
    have h10 : markTwo ≠ markOne := markOne_ne_markTwo.symm
    simp [CTree.substAt, CForest.substAt, h10, hk.1, hk.2, CTree.val, CForest.val]

theorem filter_notMark_of_legs {l : List Item} (h : ∀ x ∈ l, ∃ n, x = Sum.inl n) : l.filter notMark = l := by
  rw [List.filter_eq_self]
  intro x hx
  obtain ⟨n, rfl⟩ := h x hx
  simp [notMark]

include hu hp spot in
/-- **The strip of the lift has the value of the state.** -/
theorem OState.value_strip_liftAt (m₁ m₂ : ℕ) : (st.liftAt c).strip.value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  obtain ⟨pre, w, post, hv, hcw, hother⟩ := spot.vertex hu
  have hw : w ∈ st.verts := by rw [hv]; exact List.mem_append_right _ List.mem_cons_self
  have hLv := liftAt_verts_eq hv hcw hother
  have hpo : ∀ v ∈ pre ++ post, v ∈ st.verts := fun v h => by
    rw [hv]; rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  obtain ⟨A, B, hl, hrd, hrdL, -⟩ := spot.outerReading_lift hu hp
  have hfil : ((st.liftAt c).deco.reading ds).filter notMark = st.deco.reading ds := by
    rw [hrdL, hrd]
    have : A ++ (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) ++ B =
        A ++ [Sum.inr markOne, Sum.inr markTwo] ++ (st.seg c ++ B) := by simp
    rw [this, List.filter_append, List.filter_append]
    have hA : A.filter notMark = A := filter_notMark_of_legs fun x hx => hl x (by simp [hx])
    have hB : (st.seg c ++ B).filter notMark = st.seg c ++ B := filter_notMark_of_legs fun x hx => hl x (by
      rcases List.mem_append.mp hx with h | h <;> simp [h])
    rw [hA, hB]
    simp [notMark]
  have hleq : itemLegs ((st.liftAt c).deco.reading ds) = itemLegs (st.deco.reading ds) := by
    rw [← hfil, itemLegs_filter_notMark]
  have hint : ∀ κ ℓ, (st.liftAt c).strip.frame.integrand Kt κ ℓ = st.frame.integrand Kt κ ℓ := by
    intro κ ℓ
    unfold Frame.integrand
    have hvp : (st.liftAt c).strip.frame.vertexProd Kt κ ℓ = st.frame.vertexProd Kt κ ℓ := by
      unfold Frame.vertexProd
      congr 1
      show ((st.liftAt c).verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).map
          (fun v => (st.liftAt c).deco.stripSeg.vertexVal Kt v κ ℓ) = st.verts.map fun v => st.deco.vertexVal Kt v κ ℓ
      rw [hLv, hv, List.map_map]
      simp only [List.map_append, List.map_cons]
      have hsame : ∀ v ∈ pre ++ post, (fun v : VRec D => (st.liftAt c).deco.stripSeg.vertexVal Kt v κ ℓ) ⟨v.root,
          v.ds, CTree.stripMarks v.tree⟩ = st.deco.vertexVal Kt v κ ℓ := by
        intro v h
        have n₁ : markOne ∉ v.tree.leaves := fun h' => uinv_leaf_ne_mark hu (hpo v h) h' (Or.inl rfl) rfl
        have n₂ : markTwo ∉ v.tree.leaves := fun h' => uinv_leaf_ne_mark hu (hpo v h) h' (Or.inr rfl) rfl
        simp only [Deco.vertexVal, CTree.stripMarks_of_not n₁ n₂]
        rfl
      congr 1
      · exact List.map_congr_left fun v h => hsame v (List.mem_append_left _ h)
      · congr 1
        · exact spot.val_stripMarks_liftTree hu hw hcw _ κ ℓ
        · exact List.map_congr_left fun v h => hsame v (List.mem_append_right _ h)
    have hrp : (st.liftAt c).strip.frame.regionProd ℓ = st.frame.regionProd ℓ := by
      unfold Frame.regionProd
      congr 1
      refine List.map_congr_left fun w' hw' => ?_
      show w'.R ((itemLegs ((st.liftAt c).deco.stripSeg.reading w'.ds)).map ℓ) = _
      rw [Deco.stripSeg_reading, itemLegs_filter_notMark, spot.inner_reading hu hp hw']
      rfl
    have hov : (st.liftAt c).strip.frame.outerVal Kt κ ℓ = st.frame.outerVal Kt κ ℓ := by
      unfold Frame.outerVal
      have hpL : (st.liftAt c).strip.pieces = [.face ds] := hp
      have hpv : ∀ (fr : Frame D), fr.pieces = [.face ds] →
          (fr.pieces.map fun P => pieceVal Kt P κ ℓ).prod = 1 := by
        intro fr h; rw [h]; simp [pieceVal]
      rw [hpv _ hpL, hpv _ hp, one_mul, one_mul]
      have e₁ := OState.strip_outerReading_legs (st := st.liftAt c) hp
      have e₂ := OState.outerReading_legs (st := st) hp
      change (st.liftAt c).stripMap _ = st.outerMap _
      rw [e₁, e₂]
      have hsm : (st.liftAt c).stripMap = rotMap (st.liftAt c).outerMap
          (legShift (((st.liftAt c).deco.reading ds).filter notMark)
            ((((st.liftAt c).deco.reading ds).filter notMark).idxOf (Sum.inr markOne) + 1))
          (legShift ((st.liftAt c).deco.reading ds)
            (((st.liftAt c).deco.reading ds).idxOf (Sum.inr markOne) + 1)) := by
        unfold OState.stripMap
        rw [show (st.liftAt c).pieces = [.face ds] from hp]
      have hlm : (st.liftAt c).outerMap = rotMap st.outerMap
          (legShift ((st.liftAt c).deco.reading ds)
            (((st.liftAt c).deco.reading ds).idxOf (Sum.inr markOne) + 1))
          (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1)) := by
        show st.liftMap c = _
        unfold OState.liftMap
        rw [hp]
        rfl
      rw [hsm, hfil, hleq]
      have hb := legShift_le (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1)
      have ha := legShift_le ((st.liftAt c).deco.reading ds)
        (((st.liftAt c).deco.reading ds).idxOf (Sum.inr markOne) + 1)
      rw [hleq] at ha
      rw [rotMap_apply _ _ hb, hlm, rotMap_apply _ _ ha]
    rw [hvp, hrp, hov]
    rfl
  unfold OState.value Frame.value
  exact sumVars_congr _ _ _ _ _ fun κ => sumVars_congr _ _ _ _ _ fun ℓ => hint κ ℓ

include hu hp spot in
/-- **The value of an unmarked state is the sum of the values of its lift** over the colours `0, …, q-1` of the two
marks. -/
theorem OState.value_liftAt (m₁ m₂ : ℕ) :
    st.value Kt m₁ m₂ = ∑ a : Fin Kt.q, ∑ b : Fin Kt.q, (st.liftAt c).value Kt a.val b.val := by
  rw [← OState.value_strip_liftAt hu hp spot m₁ m₂]
  have inv := OState.openInv_liftAt hu hp spot
  exact OState.value_strip inv.inv inv.marks hp m₁ m₂

end LiftValue

end SymPlGH.Decision.Even.Open
