module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormStubRun
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormGroups

/-!
# The normal form of one tree among others is a run of steps (proof of Lemma 14.23, `Trees`)

The trees of a record laid out one after the other with a corner leaf after each (`sepTrees`) give a state of the
normal form (`treesState`): their crossings, their readout leaves and their contour. The normal form of the tree at
the place `i`, the others staying, is a run of steps with the removals from that state to the state of the trees with
the normal form at `i` (`norm_runD_at`), its keys distinct, old or fresh.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The state of a list of trees**, laid out with a corner leaf after each, at the program and fresh key `s`. -/
def treesState (ts : List RTree) (s : WordProgram × ℕ) : NState :=
  ⟨ts.flatMap RTree.crossT, ts.flatMap RTree.readoutsKND, (sepTrees ts).flatMap RTree.citems, s.1, s.2⟩

theorem sepTrees_append (A B : List RTree) : sepTrees (A ++ B) = sepTrees A ++ sepTrees B := by
  simp [sepTrees, List.flatMap_append]

/-- **The normal form of the tree at the place `i` among the trees `ts`** is a run of steps with the removals. -/
theorem norm_runD_at (ts : List RTree) (i : ℕ) (hi : i < ts.length) (s : WordProgram × ℕ)
    (hnd : (ts.flatMap RTree.keys).Nodup) (hlt : ∀ κ ∈ ts.flatMap RTree.keys, κ < s.2) :
    NRunD (ts[i].normT s) (treesState ts s) (treesState (ts.set i (ts[i].norm s).1) (ts[i].norm s).2.1) ∧
      KeysOut ts[i].keys (ts[i].norm s).1.keys s.2 (ts[i].norm s).2.1.2 := by
  set t := ts[i]
  set A := ts.take i
  set B := ts.drop (i + 1)
  have hts : ts = A ++ t :: B := (List.take_append_drop i ts).symm.trans
    (by rw [List.drop_eq_getElem_cons hi])
  have hset : ts.set i (t.norm s).1 = A ++ (t.norm s).1 :: B := by
    rw [hts, List.set_append_right _ _ (by simp [A])]
    simp [A, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hk : ts.flatMap RTree.keys = A.flatMap RTree.keys ++ t.keys ++ B.flatMap RTree.keys := by
    conv_lhs => rw [hts]
    simp [List.flatMap_append]
  rw [hk] at hnd hlt
  have htn : t.keys.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
  have hdisA : ∀ κ ∈ A.flatMap RTree.keys, κ ∉ t.keys := fun κ h₁ h₂ =>
    (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 κ h₁ κ h₂ rfl
  have hdisB : ∀ κ ∈ B.flatMap RTree.keys, κ ∉ t.keys := fun κ h₁ h₂ =>
    (List.nodup_append.mp hnd).2.2 κ (List.mem_append_right _ h₂) κ h₁ rfl
  have hltA : ∀ κ ∈ A.flatMap RTree.keys, κ < s.2 := fun κ h => hlt κ (by simp [h])
  have hltB : ∀ κ ∈ B.flatMap RTree.keys, κ < s.2 := fun κ h => hlt κ (by simp [h])
  have hltt : ∀ κ ∈ t.keys, κ < s.2 := fun κ h => hlt κ (by simp [h])
  -- the context
  set X := A.flatMap RTree.crossT ++ B.flatMap RTree.crossT
  set Y := A.flatMap RTree.readoutsKND ++ B.flatMap RTree.readoutsKND
  set CA := (sepTrees A).flatMap RTree.citems
  set CB := (RTree.corner 0 :: sepTrees B).flatMap RTree.citems
  have hkeyA : ∀ (u : RTree), u ∈ A → ∀ κ ∈ u.keys, κ ∉ t.keys ∧ κ < s.2 := fun u hu κ hκ =>
    ⟨hdisA κ (List.mem_flatMap.mpr ⟨u, hu, hκ⟩), hltA κ (List.mem_flatMap.mpr ⟨u, hu, hκ⟩)⟩
  have hkeyB : ∀ (u : RTree), u ∈ B → ∀ κ ∈ u.keys, κ ∉ t.keys ∧ κ < s.2 := fun u hu κ hκ =>
    ⟨hdisB κ (List.mem_flatMap.mpr ⟨u, hu, hκ⟩), hltB κ (List.mem_flatMap.mpr ⟨u, hu, hκ⟩)⟩
  have hsepA : ∀ u ∈ sepTrees A, u ∈ A ∨ u = .corner 0 := fun u hu => by
    simp only [sepTrees, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
    obtain ⟨v, hv, rfl | rfl⟩ := hu
    · exact .inl hv
    · exact .inr rfl
  have hsepB : ∀ u ∈ RTree.corner 0 :: sepTrees B, u ∈ B ∨ u = .corner 0 := fun u hu => by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact .inr rfl
    simp only [sepTrees, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
    obtain ⟨v, hv, rfl | rfl⟩ := hu
    · exact .inl hv
    · exact .inr rfl
  have hc : NCtx X Y CA CB t.keys s.2 := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun it hit => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
        exact hkeyA u hu _ (RTree.crossT_keys u x hx)
      · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
        exact hkeyB u hu _ (RTree.crossT_keys u x hx)
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
        exact hkeyA u hu _ (RTree.readouts_keys u x hx)
      · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
        exact hkeyB u hu _ (RTree.readouts_keys u x hx)
    · rcases List.mem_append.mp hit with hit | hit
      · obtain ⟨u, hu, hit⟩ := List.mem_flatMap.mp hit
        rcases hsepA u hu with hu | rfl
        · exact hkeyA u hu _ (RTree.citems_keys u it hit)
        · simp [RTree.citems] at hit
      · obtain ⟨u, hu, hit⟩ := List.mem_flatMap.mp hit
        rcases hsepB u hu with hu | rfl
        · exact hkeyB u hu _ (RTree.citems_keys u it hit)
        · simp [RTree.citems] at hit
  obtain ⟨hr, hko⟩ := RTree.norm_runD t s htn hltt X Y CA CB hc
  refine ⟨NRunD.eqv_right (NRunD.eqv_left ?_ hr) ?_, hko⟩
  · refine ⟨fun x => ?_, fun x => ?_, ?_, rfl, rfl⟩
    · simp only [treesState]; rw [hts]; simp only [List.flatMap_append, List.flatMap_cons, List.mem_append, X]
      tauto
    · simp only [treesState]; rw [hts]; simp only [List.flatMap_append, List.flatMap_cons, List.mem_append, Y]
      tauto
    · simp only [treesState]; rw [hts, sepTrees_append, sepTrees_cons]
      simp [CA, CB, List.flatMap_append, List.append_assoc]
  · refine ⟨fun x => ?_, fun x => ?_, ?_, rfl, rfl⟩
    · simp only [treesState]; rw [hset]; simp only [List.flatMap_append, List.flatMap_cons, List.mem_append, X]
      tauto
    · simp only [treesState]; rw [hset]; simp only [List.flatMap_append, List.flatMap_cons, List.mem_append, Y]
      tauto
    · simp only [treesState]; rw [hset, sepTrees_append, sepTrees_cons]
      simp [CA, CB, List.flatMap_append, List.append_assoc]

end SymPlGH.Paper.Section14Record
