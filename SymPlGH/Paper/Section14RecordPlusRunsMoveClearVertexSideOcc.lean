module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexNewChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexChainDefs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexFaceTokens
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvFields
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOldItems

/-!
# The items of the faces after the clearing carry the occurrences of their atoms (Theorem 14.10, Lemma 14.23)

An occurrence of a node in the old item of an old atom of a token of a face, read before the clearing, is an
occurrence in the item of the token after the letters of the atoms before it (`clearSideOlds`): for a token of the
cleared tree by `HubOccsSup`, the old item reading its node by the flag of its side and passage (`hub_sideDual`); for
an item outside the sectors of the vertex, an item of the other trees, it stays. The first half of the cup at a gap
carries the occurrences in the node of the cup (`clearSideHalves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

section Hub

variable {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
  (hS' : StageInv K letters (r.clearVertex x)) (hSup : HubOccsSup Cat r x ws)
include hs hS hd hS' hSup

/-- **The first half of the cup at a gap carries the occurrences in the node of the cup.** -/
theorem clearSideHalves {q : ℕ} (hq : q < (r.clearVertex x).program.length) :
    Record.ClearSideHalves Cat K r x ws q := by
  have hws' := Record.clearVertex_program hd
  intro pre post itA itB A B P S hhub kd hkd
  have htok : (CTok.item itA, A ++ [PAtom.cupA P S]) ∈ r.hubTok x := by rw [hhub]; simp
  have ha : (patomsFlen Cat ws A + kd.1, kd.2) ∈ atomOccs Cat ws q (A ++ [PAtom.cupA P S]) 0 := by
    have := mem_atomOccs_of ws q (a := PAtom.cupA P S) (pb := (P, false)) rfl hkd [] A 0
    simpa using this
  exact tok_block Cat K hs hS hd hS' htok (hSup itA _ htok q (by rw [← hws']; exact hq) _ ha)

/-- **An occurrence in the old item of an atom of a token of the cleared tree is an occurrence in the item.** -/
theorem sideOcc_hub_fwd {itN it : RItem} {inv : Bool} {Cp Cs : List PAtom}
    (htok : (CTok.item itN, Cp ++ PAtom.old it inv :: Cs) ∈ r.hubTok x) {q : ℕ} (hq : q < ws.length)
    {sd : ℕ × Bool}
    (hsd : Record.SideOcc Cat (r.clearGrown x) q (it.unren r.freshKey).key (it.unren r.freshKey).sideCode sd) :
    (patomsFlen Cat ws Cp + sd.1, sd.2) ∈ occN Cat ws q itN.node (itemFlag itN false) := by
  have hws₀ := Record.clearGrown_program_eq hd
  have hnd₀ : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
    rw [Record.clearGrown_rtrees]; exact hS.keysNodup
  obtain ⟨hkc, p', hp', ho⟩ := hsd
  obtain ⟨hc2, T, hT, hiT⟩ := occ_side_item hnd₀ hkc hp'
  have hm := hub_old_mem K hs hS hd htok (it := it) (inv := inv) (by simp)
  have hu := cvTree_unren_mem hs hS hm rfl (fun c h => by cases h)
  obtain ⟨inv₃, e₃⟩ : ∃ inv₃, CAtom.unren r.freshKey (.old it inv) = .old (it.unren r.freshKey) inv₃ := by
    by_cases hb : r.freshKey ≤ it.key
    · exact ⟨!inv, by simp [CAtom.unren, hb]⟩
    · exact ⟨inv, by simp [CAtom.unren, RItem.unren, hb]⟩
  rw [e₃] at hu
  have hsd₀ := hub_sideDual K hs hS hu
  have hfl := itemFlag_unren r.freshKey e₃
  have hnode := RItem.unren_node r.freshKey it
  -- the node of the occurrence is the node of the old item
  have hiu : it.unren r.freshKey ∈ (r.clearGrown x).rtrees.flatMap RTree.ritems :=
    (clearGrown_ritems hs hS).mpr (.inl (mem_oatoms_ritems hu))
  have hT' : (⟨(it.unren r.freshKey).key, codeSide (it.unren r.freshKey).sideCode, p'⟩ : RItem) ∈
      (r.clearGrown x).rtrees.flatMap RTree.ritems := List.mem_flatMap.mpr ⟨T, hT, hiT⟩
  have hside : codeSide (it.unren r.freshKey).sideCode = (it.unren r.freshKey).side := by
    generalize it.unren r.freshKey = u
    obtain ⟨κ, s, n⟩ := u
    rcases s with _ | _ | _ <;> rfl
  rw [hside] at hT'
  have hpn : p' = it.node := by
    rw [← hnode]
    generalize hg : it.unren r.freshKey = u at hiu hT'
    obtain ⟨κ, s, n⟩ := u
    simp only at hT' ⊢
    obtain ⟨u₁, u₂⟩ := items_key_unique hnd₀
    obtain ⟨T₁, hT₁, hi₁⟩ := List.mem_flatMap.mp hiu
    obtain ⟨T₂, hT₂, hi₂⟩ := List.mem_flatMap.mp hT'
    rcases s with _ | b
    · obtain ⟨d₁, h₁⟩ := (RTree.readout_mem_ritems T₁ κ n).mp hi₁
      obtain ⟨d₂, h₂⟩ := (RTree.readout_mem_ritems T₂ κ p').mp hi₂
      exact (readoutItems_unique hnd₀ (List.mem_flatMap.mpr ⟨T₂, hT₂, h₂⟩)
        (List.mem_flatMap.mpr ⟨T₁, hT₁, h₁⟩)).1
    · have c₁ : (κ, n) ∈ Record.crossingItems (r.clearGrown x) := by
        cases b
        · exact List.mem_flatMap.mpr ⟨T₁, hT₁, (RTree.near_mem_ritems_iff T₁ κ n).mp hi₁⟩
        · exact List.mem_flatMap.mpr ⟨T₁, hT₁, (RTree.far_mem_ritems_iff T₁ κ n).mp hi₁⟩
      have c₂ : (κ, p') ∈ Record.crossingItems (r.clearGrown x) := by
        cases b
        · exact List.mem_flatMap.mpr ⟨T₂, hT₂, (RTree.near_mem_ritems_iff T₂ κ p').mp hi₂⟩
        · exact List.mem_flatMap.mpr ⟨T₂, hT₂, (RTree.far_mem_ritems_iff T₂ κ p').mp hi₂⟩
      exact u₁ κ p' n c₂ c₁
  have ho' : sd ∈ occN Cat ws q it.node (itemFlag it inv) := by
    rw [hws₀, hsd₀, hfl, hpn] at ho; exact ho
  have := mem_atomOccs_of ws q (a := PAtom.old it inv) (pb := (it.node, itemFlag it inv)) rfl ho' Cs Cp 0
  simp only [Nat.zero_add] at this
  exact hSup itN _ htok q hq _ this

omit hSup in
/-- **An occurrence at an item outside the sectors of the vertex stays.** -/
theorem sideOcc_rest_fwd {it : RItem} (hit : it ∈ r.restItems x) {q : ℕ} {sd : ℕ × Bool}
    (hsd : Record.SideOcc Cat (r.clearGrown x) q it.key it.sideCode sd) :
    Record.SideOcc Cat (r.clearVertex x) q it.key it.sideCode sd := by
  have hws₀ := Record.clearGrown_program_eq hd
  have hws' := Record.clearVertex_program hd
  have hnd₀ : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
    rw [Record.clearGrown_rtrees]; exact hS.keysNodup
  obtain ⟨T₀, hT₀, hiT₀⟩ := rest_tree hs hS hit
  have hκ : it.key ∈ (r.otherTrees x).flatMap RTree.keys := List.mem_flatMap.mpr ⟨T₀, hT₀, RTree.ritems_keys T₀ _ hiT₀⟩
  obtain ⟨hkc, p', hp', ho⟩ := hsd
  obtain ⟨hc2, T, hT, hiT⟩ := occ_side_item hnd₀ hkc hp'
  rcases grown_tree_cases hs hT with rfl | hTo
  · exact absurd (RTree.ritems_keys _ _ hiT) (fun h => other_hub_keys K hs hS hκ h)
  have hiT₁ := hiT
  rw [RTree.ritems_oatoms] at hiT
  obtain ⟨a₀, ha₀, e₀⟩ := List.mem_filterMap.mp hiT
  cases a₀ with
  | old it₀ inv₀ =>
    simp only [oldItem, Option.some.injEq] at e₀
    subst e₀
    have hTg : T ∈ (r.clearGrown x).rtrees := otherTrees_sub K hs hS hd hTo
    have hTv : T ∈ (r.clearVertex x).rtrees := by
      rw [Record.clearVertex_rtrees hd]
      exact (clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hs.hub_lt).mem_iff.mpr
        (List.mem_append_left _ hTo)
    have s₀ := sideDual_of_atom hnd₀ hTg ha₀
    have s' := sideDual_of_atom hS'.keysNodup hTv ha₀
    simp only [sideCode_codeSide it.key p' hc2] at s₀ s'
    have hmem : ((it.key, p') ∈ Record.crossingItems (r.clearVertex x) ∧ it.sideCode < 2) ∨
        (∃ d, (it.key, p', d) ∈ Record.readoutItems (r.clearVertex x) ∧ it.sideCode = 2) := by
      generalize it.sideCode = c at hiT₁ hc2 ⊢
      rcases c with _ | _ | _ | c
      · exact .inl ⟨(clearVertex_crossing_iff hd hs.hub_lt _ p').mpr
          (.inl ⟨T, hTo, (RTree.near_mem_ritems_iff T _ p').mp hiT₁⟩), by omega⟩
      · exact .inl ⟨(clearVertex_crossing_iff hd hs.hub_lt _ p').mpr
          (.inl ⟨T, hTo, (RTree.far_mem_ritems_iff T _ p').mp hiT₁⟩), by omega⟩
      · obtain ⟨d, hd'⟩ := (RTree.readout_mem_ritems T _ p').mp hiT₁
        exact .inr ⟨d, other_readout_cv hs hd hTo hd', rfl⟩
      · omega
    refine ⟨?_, p', ?_, ?_⟩
    · rcases hmem with ⟨h1, h2⟩ | ⟨d, h1, h2⟩
      · exact .inl ⟨_, h1, h2⟩
      · exact .inr ⟨_, d, h1, h2⟩
    · rcases hmem with ⟨h1, -⟩ | ⟨d, h1, -⟩
      · exact .inl h1
      · exact .inr ⟨d, h1⟩
    · rw [hws', s', ← s₀, ← hws₀]; exact ho
  | _ => simp [oldItem] at e₀

/-- **The items of a face after the clearing carry the occurrences of their old atoms.** -/
theorem clearSideOlds {q : ℕ} (hq : q < (r.clearVertex x).program.length) (f : ℕ) :
    Record.ClearSideOlds Cat K r x ws q f := by
  have hws' := Record.clearVertex_program hd
  intro itN it inv Cp Cs htok sd hsd
  have hlen : (r.hubSecTok x).length = (splitCorners (chainToks ch gp)).length := by
    rw [← hubTok_split_toks hs hS hd, List.length_map]
  rw [hlen] at htok
  by_cases hf : f < r.faces.length
  · rw [List.getD_eq_getElem _ _ hf] at htok
    rcases faceTok_mem hs hS hd (List.getElem_mem hf) htok with h | ⟨it', hit', e⟩
    · exact tok_block Cat K hs hS hd hS' h (sideOcc_hub_fwd Cat K hs hS hd hS' hSup h (by rw [← hws']; exact hq) hsd)
    · simp only [Prod.mk.injEq, CTok.item.injEq] at e
      obtain ⟨h1, e₂⟩ := e
      have hCp : Cp = [] := by
        rcases Cp with _ | ⟨a, Cp⟩
        · rfl
        · simp at e₂
      subst hCp
      simp only [List.nil_append, List.cons.injEq, PAtom.old.injEq] at e₂
      obtain ⟨⟨h2, -⟩, -⟩ := e₂
      rw [h1]
      rw [h2] at hsd
      have hlt := restItem_key_lt hS hit'
      have hu : it'.unren r.freshKey = it' := by simp [RItem.unren, Nat.not_le.mpr hlt]
      rw [hu] at hsd
      have := sideOcc_rest_fwd Cat K hs hS hd hS' hit' hsd
      simp only [patomsFlen_nil, Nat.zero_add]
      exact this
  · rw [List.getD_eq_default _ _ (by omega)] at htok
    simp [Record.faceTok, faceSlots] at htok

end Hub

end SymPlGH.Paper.Section14Record
