module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormCases

/-!
# The keys of the view of the rotated record (Lemma 14.8, Lemma 14.23)

The view of the rotated record has the dart code, the trees, the stretches and the key bound of the record, and the
items of each dart of its faces are those of a face of the record (`m2RotView_faces`). So it reads the contraction
on the trees of the record (`m2RotView_parts`), and the fresh key `K₀ = 2B` is the key of no item of its entries, re-
labelled or moved (`m2RotView_fresh`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

theorem mem_modify_cases {α : Type} {l : List α} {i : ℕ} {g : α → α} {x : α} (h : x ∈ l.modify i g) :
    x ∈ l ∨ ∃ hi : i < l.length, x = g l[i] := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem h
  rw [List.getElem_modify]
  split
  · subst_vars
    exact Or.inr ⟨by simpa using hn, rfl⟩
  · exact Or.inl (List.getElem_mem _)

/-- **Records with the same dart code, trees, stretches and key bound read the same contraction data.** -/
theorem m2_parts_congr {A B : Record} (d : ℕ) (hg : B.graph = A.graph) (hv : B.vertexTrees = A.vertexTrees)
    (hs : B.stretches = A.stretches) (hk : B.keyBound = A.keyBound) :
    B.m2z d = A.m2z d ∧ B.m2Ra d = A.m2Ra d ∧ B.m2Fz d = A.m2Fz d ∧ B.m2Tx d = A.m2Tx d ∧
      B.m2Tx' d = A.m2Tx' d ∧ B.stretchItems = A.stretchItems := by
  have hz : B.m2z d = A.m2z d := by unfold Record.m2z; rw [hg]
  have hat : B.atVertex = A.atVertex := by funext i j; unfold Record.atVertex; rw [hg]
  have htr : B.treeAt = A.treeAt := by funext j; unfold Record.treeAt; rw [hv, hat]
  have hso : B.stretchOf = A.stretchOf := by funext i; unfold Record.stretchOf; rw [hs]
  have hre : B.rerootAt = A.rerootAt := by funext b j; unfold Record.rerootAt; rw [htr, hg]
  have hra : B.m2Ra d = A.m2Ra d := by unfold Record.m2Ra; rw [hg, hz]
  have hint : B.m2Interval = A.m2Interval := by funext z; unfold Record.m2Interval; rw [hso, htr, hg]
  refine ⟨hz, hra, ?_, ?_, ?_, ?_⟩
  · unfold Record.m2Fz; rw [hint, hz]
  · unfold Record.m2Tx; rw [hre, hk, hra]
  · unfold Record.m2Tx'; rw [hre, hk, hg, hz]
  · funext i; unfold Record.stretchItems; rw [hs]

section View

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {st : OState Dt} {r : Record} {nm : Naming} {d : ℕ}

/-- **The faces of the view are faces of the record** up to the order of their darts. -/
theorem m2RotView_faces (facts : M2Facts Kt K letters decs PM r nm d st) :
    ∀ f ∈ (r.m2RotView ops d).faces, ∃ f₀ ∈ r.faces, (∀ j, faceItems f j = faceItems f₀ j) ∧
      ∀ i, i ∈ f.1 ↔ i ∈ f₀.1 := by
  have hA := m2RotStage_agree ops r d
  have base : ∀ f ∈ (m2RotStage ops r d).faces, ∃ f₀ ∈ r.faces, (∀ j, faceItems f j = faceItems f₀ j) ∧
      ∀ i, i ∈ f.1 ↔ i ∈ f₀.1 := by
    intro f hf
    have hm : (f.1, f.2.1) ∈ r.faces.map (fun f => (f.1, f.2.1)) := by
      rw [← hA.faces]; exact List.mem_map_of_mem hf
    obtain ⟨f₀, hf₀, he⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he
    refine ⟨f₀, hf₀, fun j => by rw [faceItems_congr he.1.symm he.2.symm], fun i => ?_⟩
    rw [he.1]
  rcases m2RotView_cases ops facts with h | ⟨fi, k, h, hfi, hnd, hlen, -, -⟩
  · rw [h]; exact base
  · rw [h]
    intro f hf
    rcases mem_modify_cases hf with hf | ⟨-, rfl⟩
    · exact base f hf
    · obtain ⟨f₀, hf₀, hj, hi⟩ := base _ (List.getElem_mem hfi)
      refine ⟨f₀, hf₀, fun j => (faceItems_rotate _ hnd hlen k j).trans (hj j), fun i => ?_⟩
      simp only [List.mem_rotate]
      exact hi i

/-- **The view reads the contraction data of the record.** -/
theorem m2RotView_parts (facts : M2Facts Kt K letters decs PM r nm d st) :
    (r.m2RotView ops d).m2z d = r.m2z d ∧ (r.m2RotView ops d).m2Ra d = r.m2Ra d ∧
      (r.m2RotView ops d).m2Fz d = r.m2Fz d ∧ (r.m2RotView ops d).m2Tx d = r.m2Tx d ∧
      (r.m2RotView ops d).m2Tx' d = r.m2Tx' d ∧ (r.m2RotView ops d).stretchItems = r.stretchItems := by
  obtain ⟨hg, hv, hs, hk, -⟩ := m2RotView_data ops facts
  exact m2_parts_congr d hg hv hs hk

/-- **The key `K₀ = 2B` is fresh in the view**: no old item, re-labelled, and no moved item has it; the re-rooted
trees have keys below it. -/
theorem m2RotView_fresh (facts : M2Facts Kt K letters decs PM r nm d st) :
    (∀ f ∈ (r.m2RotView ops d).faces, ∀ j, ∀ it ∈ faceItems f j,
      (relabel (r.m2RotView ops d).keyBound (((r.m2RotView ops d).m2Tx d).keys ++
        ((r.m2RotView ops d).m2Tx' d).keys) it).key ≠ 2 * (r.m2RotView ops d).keyBound) ∧
    (∀ it ∈ intervalItems ((r.m2RotView ops d).m2Fz d), it.key ≠ 2 * (r.m2RotView ops d).keyBound) ∧
    (∀ κ ∈ ((r.m2RotView ops d).m2Tx d).keys, κ < 2 * (r.m2RotView ops d).keyBound) ∧
    (∀ κ ∈ ((r.m2RotView ops d).m2Tx' d).keys, κ < 2 * (r.m2RotView ops d).keyBound) := by
  have hI := facts.2.2.2.1.toCore
  obtain ⟨-, -, -, hk, -⟩ := m2RotView_data ops facts
  obtain ⟨-, -, hfz, htx, htx', -⟩ := m2RotView_parts ops facts
  have hfa := m2RotView_faces ops facts
  rw [hk, htx, htx', hfz]
  have hk₁ : ∀ κ ∈ (r.m2Tx d).keys, κ < 2 * r.keyBound := fun κ h => m2Tx_keys_lt hI h
  have hk₂ : ∀ κ ∈ (r.m2Tx' d).keys, κ < 2 * r.keyBound := by
    intro κ hκ
    rcases (rerootAt_keys_facts hI (r.graph.R (r.graph.L (r.m2z d)))).2 κ hκ with ⟨-, h⟩ | ⟨κ', hκ', rfl⟩
    · omega
    · have := treeAt_keys_lt hκ'; omega
  refine ⟨fun f hf j it hit => ?_, fun it hit => ?_, hk₁, hk₂⟩
  · obtain ⟨f₀, hf₀, hj, -⟩ := hfa f hf
    rw [hj] at hit
    have hlt : it.key < r.keyBound := by
      unfold faceItems at hit
      rw [List.getD_eq_getElem?_getD] at hit
      cases hg : f₀.2.1[f₀.1.idxOf j]? with
      | none => rw [hg] at hit; simp at hit
      | some its =>
        rw [hg, Option.getD_some] at hit
        exact itemKey_lt_keyBound hf₀ (List.mem_of_getElem? hg) hit
    unfold relabel
    split
    · rename_i hmem
      rcases List.mem_append.mp hmem with h | h
      · have := hk₁ _ h; exact Nat.ne_of_lt this
      · have := hk₂ _ h; exact Nat.ne_of_lt this
    · omega
  · have hκ := intervalItems_key hit
    obtain ⟨g, hg, hκg⟩ := List.mem_flatMap.mp hκ
    have := m2IK_lt (moved_keys hg _ hκg)
    omega

/-- **The entry of `L b` starts with the items of the stretch of `a`** when `ra = L b`. -/
theorem m2RotView_na (facts : M2Facts Kt K letters decs PM r nm d st) :
    ∀ f ∈ (r.m2RotView ops d).faces, (r.m2RotView ops d).m2Ra d =
      (r.m2RotView ops d).graph.L ((r.m2RotView ops d).graph.R ((r.m2RotView ops d).m2z d)) →
      (r.m2RotView ops d).graph.L ((r.m2RotView ops d).graph.R ((r.m2RotView ops d).m2z d)) ∈ f.1 →
      ((r.m2RotView ops d).stretchItems ((r.m2RotView ops d).graph.R ((r.m2RotView ops d).m2Ra d))).length ≤
        (faceItems f ((r.m2RotView ops d).graph.L ((r.m2RotView ops d).graph.R ((r.m2RotView ops d).m2z d)))).length := by
  have hI := facts.2.2.2.1
  obtain ⟨hg, -⟩ := m2RotView_data ops facts
  obtain ⟨hz, hra, -, -, -, hsi⟩ := m2RotView_parts ops facts
  have hfa := m2RotView_faces ops facts
  intro f hf he hLb
  rw [hg, hz, hra] at he
  rw [hg, hz, hra, hsi]
  rw [hg, hz] at hLb
  obtain ⟨f₀, hf₀, hj, hi⟩ := hfa f hf
  rw [hj, he]
  have hm : r.m2Ra d ∈ f₀.1 := by rw [he]; exact (hi _).mp hLb
  have hlen := hI.facesNodup.2.2 f₀ hf₀
  have hidx : f₀.1.idxOf (r.m2Ra d) < f₀.1.length := List.idxOf_lt_length_iff.mpr hm
  have hz : (r.m2Ra d, faceItems f₀ (r.m2Ra d)) ∈ f₀.1.zip f₀.2.1 := by
    unfold faceItems
    rw [List.getD_eq_getElem _ _ (by omega)]
    rw [List.mem_iff_getElem]
    refine ⟨f₀.1.idxOf (r.m2Ra d), by simp; omega, ?_⟩
    rw [List.getElem_zip]
    congr 1
    exact List.getElem_idxOf hidx
  have := (hI.entriesStart f₀ hf₀ _ hz).length_le
  rw [← he]
  exact this
end View

end SymPlGH.Paper.Section14Record
