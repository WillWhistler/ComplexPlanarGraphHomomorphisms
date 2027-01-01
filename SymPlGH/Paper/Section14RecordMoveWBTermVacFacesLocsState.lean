module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesCorner
public import SymPlGH.Paper.Section14RecordMoveM2FacesCycle

/-!
# The unshaded bigon on records: the sides of the crossing above the leaf of `Q`, from the state (Theorem 14.10)

A face of the record matched by a face of the state reads, at each of its darts `w`, the entry of the state at `w`
with the dart `φ⁻¹ w` before it (`vac_entry_at`). The entry of `L (L kb)` ends with the white corner `L kb`, which holds
the near legs of the crossing above the leaf of `Q`; the entry of `kb` is its fringe legs followed by the white corner
`L⁻¹ kb`, which starts with the far legs. So the sides of that crossing stand where `VacLocC` puts them, at every dart
of every face (`vac_locC_all`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- The white corner of a dart `x` seen from the dart before it in its face is `L⁻¹ x`. -/
theorem vac_right_facePerm_inv {Dt : Type} (S : SymPlGH.Source.PermutationSystem Dt) (x : Dt) :
    S.right ((facePerm S)⁻¹ x) = S.left⁻¹ x := by
  show S.right ((S.left * S.right)⁻¹ x) = _
  rw [mul_inv_rev, Equiv.Perm.mul_apply]
  simp

/-- **The entry of a dart of a matched face** is the list of legs of the record's entry of that dart. -/
theorem vac_entry_at {r : Record} {nm : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
    {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {φ : Equiv.Perm Dt}
    (hnd : (r.faces.flatMap Prod.fst).Nodup) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hlt : ∀ j ∈ f.1, j < m) (hcyc : IsCycleList φ (dartsOf e f.1))
    (hE : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    {w : Dt} (hw : w ∈ dartsOf e f.1) :
    entry w (φ⁻¹ w) = (readingLegs r.program nm (r.vacEntryOf (e w).val)).map Sum.inl := by
  obtain ⟨hlen, h⟩ := (forall₂_entries_iff hcyc _ _).mp hE
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  have hL := vac_dartsOf_length e f.1 hlt
  have hkf : k < f.1.length := by omega
  have := h k hk (by omega)
  rw [this, vacEntryOf_eq hnd hf (by rw [vac_dartsOf_getElem e f.1 hlt k hk]; exact List.getElem_mem hkf),
    vac_dartsOf_getElem e f.1 hlt k hk, ((List.nodup_flatMap.mp hnd).1 f hf).idxOf_getElem k hkf,
    List.getD_eq_getElem _ _ (by omega)]

mutual
theorem RTree.vac_ritems_node_lt {b : ℕ} : ∀ t : RTree, t.NodesBelow b → ∀ it ∈ t.ritems, it.node < b
  | .equality cs, h => RForest.vac_ritems_node_lt cs h
  | .crossing _ _ _ c, h => by
    intro it hit
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · exact h.1
    · exact RTree.vac_ritems_node_lt c h.2 it hit
    · exact h.1
  | .readout _ _ _ _, h => by
    intro it hit
    simp only [RTree.ritems, List.mem_singleton] at hit
    subst hit; exact h
  | .corner _, _ => by simp [RTree.ritems]
theorem RForest.vac_ritems_node_lt {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b → ∀ it ∈ cs.ritems, it.node < b
  | .nil, _ => by simp [RForest.ritems]
  | .cons t rest, h => by
    intro it hit
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · exact RTree.vac_ritems_node_lt t h.1 it hit
    · exact RForest.vac_ritems_node_lt rest h.2 it hit
end

mutual
theorem RTree.vac_ritems_key_mem : ∀ t : RTree, ∀ it ∈ t.ritems, it.key ∈ t.keys
  | .equality cs, it, h => RForest.vac_ritems_key_mem cs it h
  | .crossing _ _ _ c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · simp [RTree.keys]
    · simp [RTree.keys, RTree.vac_ritems_key_mem c it h]
    · simp [RTree.keys]
  | .readout _ _ _ _, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp [RTree.keys]
  | .corner _, it, h => by simp [RTree.ritems] at h
theorem RForest.vac_ritems_key_mem : ∀ cs : RForest, ∀ it ∈ cs.ritems, it.key ∈ cs.keys
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    rcases h with h | h
    · simp [RForest.keys, RTree.vac_ritems_key_mem t it h]
    · simp [RForest.keys, RForest.vac_ritems_key_mem rest it h]
end

/-- The tree of the vertex of `φ i`: a crossing just above the corner leaf, alone or first in an equality tensor. -/
def VacTop (R : RTree) (κ p k : ℕ) : Prop :=
  R = .crossing κ p false (.corner k) ∨ ∃ rest, R = .equality (.cons (.crossing κ p false (.corner k)) rest)

theorem VacTop.ritems {R : RTree} {κ p k : ℕ} (h : VacTop R κ p k) (hk : R.keys.Nodup) :
    ∃ L : List RItem, R.ritems = ⟨κ, some false, p⟩ :: ⟨κ, some true, p⟩ :: L ∧ ∀ it ∈ L, it.key ≠ κ := by
  rcases h with rfl | ⟨rest, rfl⟩
  · exact ⟨[], by simp [RTree.ritems], by simp⟩
  · refine ⟨rest.ritems, by simp [RTree.ritems, RForest.ritems], fun it hit e => ?_⟩
    have hm := RForest.vac_ritems_key_mem rest it hit
    rw [e] at hm
    simp only [RTree.keys, RForest.keys, List.nil_append, List.cons_append, List.nodup_cons] at hk
    exact hk.1 hm

/-- **The sides of the crossing above the leaf of `Q` stand where `VacLocC` puts them**, at every dart of every
face, when the entries of the state are those of the record, the white corner `L kb` holds the near legs and the
white corner `L⁻¹ kb` starts with the far legs. -/
theorem vac_locC_all {K : RecordKit} {letters : List ℕ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
    [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {t : OState Dt} {κ p k : ℕ} {kb : Dt}
    (hs : StageInv K letters r) (hTnd : (readingLegs r.program nm (r.rtrees.flatMap RTree.ritems)).Nodup)
    {R : RTree} (hR : R ∈ r.rtrees) (htop : VacTop R κ p k)
    (hW : ∃ f ∈ r.faces, (e (t.S.left (t.S.left kb))).val ∈ f.1) (hK : ∃ f ∈ r.faces, (e kb).val ∈ f.1)
    (hWk : t.S.left (t.S.left kb) ≠ kb)
    (hEnt : ∀ w, (∃ f ∈ r.faces, (e w).val ∈ f.1) → t.deco.entry w ((facePerm t.S)⁻¹ w) =
      (readingLegs r.program nm (r.vacEntryOf (e w).val)).map Sum.inl)
    (hsegN : t.seg (t.S.left kb) = (names nm κ nearSide 0 (r.program.word p).length).map Sum.inl)
    (hsegF : (names nm κ farSide 0 (r.program.word p).length).map (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item) <+:
      t.seg (t.S.left⁻¹ kb))
    (hsegW : ∀ x ∈ t.seg (t.S.left⁻¹ kb), ∃ n, x = Sum.inl n)
    (hfr : t.deco.fringeLegs (t.S.right kb) = readingLegs r.program nm (r.stretchItems (e (t.S.right kb)).val))
    (hright : r.graph.right.getD (e kb) 0 = (e (t.S.right kb)).val) :
    ∀ w : Dt, (∃ f ∈ r.faces, (e w).val ∈ f.1) →
      VacLocC r nm κ p (t.S.left (t.S.left kb)) kb (t.deco.fringeLegs (t.S.right kb)) w (r.vacEntryOf (e w).val) := by
  have hRk : R.keys.Nodup := (List.nodup_flatMap.mp hs.keysNodup).1 R hR
  obtain ⟨L, hLR, hLκ⟩ := htop.ritems hRk
  have hmemR : ∀ it ∈ R.ritems, it ∈ r.rtrees.flatMap RTree.ritems := fun it hit =>
    List.mem_flatMap.mpr ⟨R, hR, hit⟩
  have hbelow : ∀ u ∈ r.rtrees, ∀ it ∈ u.ritems, it.node < r.program.length := fun u hu =>
    RTree.vac_ritems_node_lt u (hs.treesBelow u hu)
  -- the entry of `L (L kb)`
  have hEW : readingLegs r.program nm (r.vacEntryOf (e (t.S.left (t.S.left kb))).val) =
      t.deco.fringeLegs (t.S.right (t.S.left (t.S.left kb))) ++ (⟨κ, some false, p⟩ : RItem).legs r.program nm := by
    have h := hEnt _ hW
    simp only [Deco.entry] at h
    change _ ++ t.seg (t.S.right _) = _ at h
    rw [vac_right_facePerm_inv, show t.S.left⁻¹ (t.S.left (t.S.left kb)) = t.S.left kb by simp, hsegN,
      ← List.map_append] at h
    exact (List.map_injective_iff.mpr Sum.inl_injective h).symm
  -- the entry of `kb`
  obtain ⟨Z, hZ⟩ := hsegF
  have hZw : Z = (itemLegs Z).map Sum.inl := vac_eq_map_inl fun x hx => hsegW x (by rw [← hZ]; simp [hx])
  have hEk : readingLegs r.program nm (r.vacEntryOf (e kb).val) =
      t.deco.fringeLegs (t.S.right kb) ++ (⟨κ, some true, p⟩ : RItem).legs r.program nm ++ itemLegs Z := by
    have h := hEnt _ hK
    simp only [Deco.entry] at h
    change _ ++ t.seg (t.S.right _) = _ at h
    rw [vac_right_facePerm_inv, ← hZ, hZw, ← List.map_append, ← List.map_append] at h
    simp only [show t.deco.right = t.S.right from rfl] at h
    exact ((List.map_injective_iff.mpr Sum.inl_injective h).symm).trans (by simp [RItem.legs, RItem.sideCode])
  -- the stretch starts the entry of `kb`
  have hS : r.stretchItems (e (t.S.right kb)).val <+: r.vacEntryOf (e kb).val := by
    obtain ⟨f, hf, hkf⟩ := hK
    obtain ⟨j, hj, hjk⟩ := List.getElem_of_mem hkf
    have hl := hs.facesNodup.2.2 f hf
    have hmem : (f.1[j], f.2.1[j]'(by omega)) ∈ f.1.zip f.2.1 := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp; omega, by simp⟩
    have := hs.entriesStart f hf _ hmem
    rw [vacEntryOf_eq hs.facesNodup.1 hf hkf, ← hjk, ((List.nodup_flatMap.mp hs.facesNodup.1).1 f hf).idxOf_getElem j hj,
      List.getD_eq_getElem _ _ (by omega)]
    simp only [hjk, hright] at this
    exact this
  refine vacLocC_of hs.facesNodup.1 hs.facesNodup.2.2 hs.keyed.1 (T := r.rtrees.flatMap RTree.ritems)
    hs.itemsOfTrees hTnd (fun it hit => ?_) (hmemR _ (by rw [hLR]; simp)) (hmemR _ (by rw [hLR]; simp))
    (fun it hit hkey => ?_) (fun it hit => ?_) hW hK hWk (X := t.deco.fringeLegs (t.S.right (t.S.left (t.S.left kb))))
    hEW hS hfr.symm hEk
  · obtain ⟨u, hu, hit⟩ := List.mem_flatMap.mp hit
    exact hs.wordsNonempty _ (hbelow u hu it hit)
  · obtain ⟨u, hu, hitu⟩ := List.mem_flatMap.mp hit
    have huR : u = R := eq_of_mem_flatMap_disjoint RTree.keys hs.keysNodup hu hR
      (RTree.vac_ritems_key_mem u it hitu) (by rw [hkey]; rcases htop with rfl | ⟨rest, rfl⟩ <;> simp [RTree.keys, RForest.keys])
    subst huR
    rw [hLR] at hitu
    rcases List.mem_cons.mp hitu with h | h
    · exact Or.inl h
    rcases List.mem_cons.mp h with h | h
    · exact Or.inr h
    · exact absurd hkey (hLκ it h)
  · have hT := hs.itemsOfTrees it hit
    obtain ⟨u, hu, hitu⟩ := List.mem_flatMap.mp hT
    exact ⟨fun hk => by
      have := Record.key_lt_vacFreshKey (r := r) (List.mem_flatMap.mpr ⟨u, hu, RTree.vac_ritems_key_mem u it hitu⟩)
      omega, hbelow u hu it hitu⟩

end SymPlGH.Paper.Section14Record
