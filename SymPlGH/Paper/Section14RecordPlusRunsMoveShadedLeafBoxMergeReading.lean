module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRecord
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsReroot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeFinal
public import SymPlGH.Paper.Section14RecordMoveShadedFacesReading

/-!
# The runs of the shaded doubled leaf: the merged reading in blocks (Lemma 14.40)

Away from the final digon the face `W` has at least three entries, the entries of `R d` and `L d` last. So its merged
reading before the normal forms (`Record.slReading₀`) is the rest `ρ` of `W`, then the graft of the hub, then the white
corner of the hub, re-keyed by the move (`Record.slReading₀_eq`). The graft of the hub reads `near(J) near(I) far_k …
far_1` for the leaf at `x` and `2b⁻ ℓ_1 … ℓ_k 2b⁺` for the leaf at `y` (`Record.slGh_ritems`), and the re-keying of the
move is the relabelling of the re-rooting on all these items. So the merged reading is the reading `M' C_r S_h` of the
two faces after the box without the fresh crossings (`Record.slBox_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- An item of the near sides of a stretch is an item of one of its trees or carries one of the keys. -/
theorem sbStretchNear_key_mem : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ns : List (Option ℕ)),
    ns.length ≤ keys.length → ∀ it ∈ sbStretchNear fs keys ns, (∃ f ∈ fs, it ∈ f.2.ritems) ∨ it.key ∈ keys
  | [], _, _, _, it, h => by simp [sbStretchNear] at h
  | f :: fs, keys, ns, hl, it, h => by
    rw [sbStretchNear.eq_2] at h
    split at h
    · rcases List.mem_append.mp h with h | h
      · exact .inl ⟨f, List.mem_cons_self, h⟩
      · rcases sbStretchNear_key_mem fs keys ns hl it h with ⟨g, hg, h'⟩ | h'
        · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h'⟩
        · exact .inr h'
    · have hl' : ns.tail.length ≤ keys.tail.length := by simp only [List.length_tail]; omega
      have tl : ∀ {κ : ℕ}, κ ∈ keys.tail → κ ∈ keys := fun h' => List.mem_of_mem_tail h'
      split at h
      · rename_i p hp
        rcases List.mem_cons.mp h with rfl | h
        · right
          cases ns with
          | nil => simp at hp
          | cons a t =>
            cases keys with
            | nil => simp at hl
            | cons k ks => exact List.mem_cons_self
        · rcases sbStretchNear_key_mem fs keys.tail ns.tail hl' it h with ⟨g, hg, h'⟩ | h'
          · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h'⟩
          · exact .inr (tl h')
      · rcases sbStretchNear_key_mem fs keys.tail ns.tail hl' it h with ⟨g, hg, h'⟩ | h'
        · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h'⟩
        · exact .inr (tl h')

/-- An item of the far sides of a stretch carries one of the keys. -/
theorem sbStretchFar_key_mem : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ns : List (Option ℕ)),
    ns.length ≤ keys.length → ∀ it ∈ sbStretchFar fs keys ns, it.key ∈ keys
  | [], _, _, _, it, h => by simp [sbStretchFar] at h
  | f :: fs, keys, ns, hl, it, h => by
    rw [sbStretchFar.eq_2] at h
    split at h
    · exact sbStretchFar_key_mem fs keys ns hl it h
    · have hl' : ns.tail.length ≤ keys.tail.length := by simp only [List.length_tail]; omega
      split at h
      · rename_i p hp
        rcases List.mem_append.mp h with h | h
        · exact List.mem_of_mem_tail (sbStretchFar_key_mem fs keys.tail ns.tail hl' it h)
        · simp only [List.mem_singleton] at h
          subst h
          cases ns with
          | nil => simp at hp
          | cons a t =>
            cases keys with
            | nil => simp at hl
            | cons k ks => exact List.mem_cons_self
      · exact List.mem_of_mem_tail (sbStretchFar_key_mem fs keys.tail ns.tail hl' it h)

namespace Record

variable {r : Record} {d : ℕ}

/-- **The graft of the hub in blocks**: `near(J) near(I) far_k … far_1` for the leaf at `x`, `2b⁻ ℓ_1 … ℓ_k 2b⁺` for
the leaf at `y`. -/
theorem slGh_ritems : (r.slGh d).ritems = if r.graph.slSide d then r.sbSide2b d false ++ r.sbLeftItems d ++
    r.sbSide2b d true else r.slNearJ d ++ r.slNearI d ++ r.slFarL d := by
  unfold slGh
  cases hs : r.graph.slSide d
  · simp only [Bool.false_eq_true, ite_false]
    have hyg : (r.slParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I) (r.sbLeftKeys d)
        (r.sbParts d).sL.1 := rfl
    rw [hyg, ygR_ritems, ← slNearJI]
    rfl
  · simp only [ite_true]
    have hxg : (r.slParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1
        ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
    rw [hxg]
    unfold xgR sbSide2b sbLeftItems
    cases (r.sbParts d).sI.1 with
    | none => simp [RTree.ritems, RForest.ritems_ofListS, List.flatMap_map]
    | some p => simp [RTree.ritems, RForest.ritems_ofListS, List.flatMap_map]

/-- The entries of `W`, listed to end at `L d`, are entries of a face of the record. -/
theorem slEn_items_mem (hFS : SLFaceShape r d) : ∀ e ∈ r.slEn d, ∀ it ∈ e, it ∈ r.allItems := by
  intro e he it hit
  have he' : e ∈ (r.slW d).2.1 := List.mem_rotate.mp he
  exact List.mem_flatMap.mpr ⟨r.slW d, hFS.W_mem, List.mem_flatten.mpr ⟨e, he', hit⟩⟩

theorem slRho_items (hFS : SLFaceShape r d) : ∀ it ∈ r.slRho d, it ∈ r.allItems := by
  intro it hit
  unfold slRho at hit
  obtain ⟨e, he, hit⟩ := List.mem_flatten.mp hit
  exact slEn_items_mem hFS e (List.mem_of_mem_take (List.mem_reverse.mp he)) it hit

theorem slSegR_items (hFS : SLFaceShape r d) : ∀ it ∈ r.slSegR d, it ∈ r.allItems := by
  intro it hit
  unfold slSegR at hit
  have hit' := List.mem_of_mem_drop hit
  by_cases hl : (r.slEn d).length - 2 < (r.slEn d).length
  · rw [List.getD_eq_getElem _ _ hl] at hit'
    exact slEn_items_mem hFS _ (List.getElem_mem hl) it hit'
  · rw [List.getD_eq_default _ _ (by omega)] at hit'
    simp at hit'

/-- **Away from the final digon `W` has at least three entries.** -/
theorem slEn_length {K : RecordKit} (hI : RunInv K r) (hFS : SLFaceShape r d) : 3 ≤ (r.slEn d).length := by
  obtain ⟨M, hM, hends⟩ := hFS.ends
  have hlen : (r.slW d).2.1.length = (r.slW d).1.length := hI.facesNodup.2.2 _ hFS.W_mem
  have e1 := congrArg List.length hends
  have hM1 : 1 ≤ M.length := List.length_pos_iff.mpr hM
  unfold slEn endAt
  simp only [List.length_rotate, List.length_append, List.length_cons, List.length_nil] at e1 ⊢
  unfold endAt at e1
  simp only [List.length_rotate] at e1
  omega

/-- **The merged reading before the normal forms**: the rest of `W`, the graft of the hub and its white corner,
re-keyed. -/
theorem slReading₀_eq {K : RecordKit} (hI : RunInv K r) (hFS : SLFaceShape r d) :
    r.slReading₀ d = (r.slRho d ++ (r.slGh d).ritems ++ r.slSegR d).map (r.slRR d) := by
  have h3 := slEn_length hI hFS
  obtain ⟨e₀, rest, hen⟩ : ∃ e₀ rest, r.slEn d = e₀ :: rest := by
    cases h : r.slEn d with
    | nil => rw [h] at h3; simp at h3
    | cons a l => exact ⟨a, l, rfl⟩
  have hrl : 2 ≤ rest.length := by rw [hen] at h3; simp at h3; omega
  have hmid : (rest.dropLast.dropLast) = rest.take (rest.length - 2) := by
    rw [List.dropLast_eq_take, List.dropLast_eq_take, List.take_take, List.length_take]
    congr 1; omega
  have hrho : r.slRho d = (rest.take (rest.length - 2)).reverse.flatten ++ e₀ := by
    unfold slRho; rw [hen]
    simp only [List.length_cons]
    rw [show rest.length + 1 - 2 = (rest.length - 2) + 1 by omega, List.take_succ_cons]
    simp
  unfold slReading₀ Record.faceReading slMents₀ slE₁
  rw [hen]
  simp only [List.drop_one, List.tail_cons, List.headD_cons, hmid, List.map_cons, List.reverse_cons,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, hrho, List.map_append,
    List.map_reverse, List.map_flatten, List.append_assoc]

variable {K : RecordKit} (hI : RunInv K r) (h : SLShape r d)
include hI h

omit hI h in
/-- The relabelling of the re-rooting and the re-keying of the move agree on an item off the two paths. -/
theorem slRl_eq_of_off {it : RItem} (hoff : it.key ∉ sbPath r d) : r.slRl d it = r.slRR d it := by
  unfold slRl relabel Record.slRR
  simp only [Record.sbRrKeys_iff, hoff, ite_false]
  have hy : it.key ∉ (r.slParts d).vy.2 := fun hm => hoff (List.mem_append_right _ hm)
  have hx : it.key ∉ (r.slParts d).vx.2 := fun hm => hoff (List.mem_append_left _ hm)
  simp [RItem.reroot, hy, hx]

/-- The items of the graft of the hub are off the two paths. -/
theorem slGh_off : ∀ it ∈ (r.slGh d).ritems, it.key ∉ sbPath r d := by
  have hlt := sl_path_lt hI h
  have tree : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ it ∈ f.2.ritems, it.key ∉ sbPath r d := by
    intro f hf it hit
    have hst : f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
      rcases List.mem_append.mp hf with hf | hf
      · exact mem_stretches_lookup_sb r _ f hf
      · exact mem_stretches_lookup_sb r _ f hf
    exact sl_stretch_off hI h hst _ (RTree.ritems_keys _ it hit)
  have big : ∀ κ, r.sbKeyBound ≤ κ → κ ∉ sbPath r d := fun κ hκ hm => by have := hlt κ hm; omega
  have hlk : ∀ κ ∈ r.sbLeftKeys d, r.sbKeyBound ≤ κ := by
    intro κ hκ
    unfold sbLeftKeys at hκ
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hκ
    omega
  have hlen : (r.sbParts d).sL.1.length ≤ (r.sbLeftKeys d).length := by simp [sbLeftKeys]
  have h2b : ∀ c, ∀ it ∈ r.sbSide2b d c, it.key ∉ sbPath r d := by
    intro c it hit
    unfold sbSide2b at hit
    cases hp : (r.sbParts d).sI.1 with
    | none => rw [hp] at hit; simp at hit
    | some p =>
      rw [hp] at hit
      simp only [List.mem_singleton] at hit
      subst hit
      exact big _ (by simp only; omega)
  intro it hit
  rw [slGh_ritems] at hit
  split at hit
  · simp only [List.mem_append] at hit
    rcases hit with (hit | hit) | hit
    · exact h2b false it hit
    · unfold sbLeftItems at hit
      obtain ⟨f, hf, h'⟩ := List.mem_flatMap.mp hit
      exact tree f (List.mem_filter.mp hf).1 it h'
    · exact h2b true it hit
  · simp only [List.mem_append] at hit
    rcases hit with (hit | hit) | hit
    · rcases sbStretchNear_key_mem _ _ _ hlen it hit
        with ⟨f, hf, h'⟩ | h'
      · exact tree f (List.mem_append_left _ hf) it h'
      · exact big _ (hlk _ h')
    · have hl' : ((r.sbParts d).sL.1.drop (r.slLeftJ d)).length ≤
          ((r.sbLeftKeys d).drop (r.slLeftJ d)).length := by simp only [List.length_drop]; omega
      rcases sbStretchNear_key_mem _ _ _ hl' it hit with ⟨f, hf, h'⟩ | h'
      · exact tree f (List.mem_append_right _ hf) it h'
      · exact big _ (hlk _ (List.mem_of_mem_drop h'))
    · exact big _ (hlk _ (sbStretchFar_key_mem _ _ _ hlen it hit))

/-- **The merged reading is the reading `M' C_r S_h` of the two faces after the box without the fresh crossings.** -/
theorem slBox_reading (hFS : SLFaceShape r d) :
    r.slBoxM d ++ r.slBoxCr d ++ r.slBoxSg d = r.slReading₀ d := by
  rw [slReading₀_eq hI hFS]
  have hall : ∀ it, it ∈ r.allItems → r.slRl d it = r.slRR d it := fun it hit => by
    show relabel _ _ it = _
    exact Record.slRr_relabel hI h hit
  have hblocks : r.slBoxM d ++ r.slBoxCr d ++ r.slBoxSg d =
      (r.slRho d ++ (r.slGh d).ritems ++ r.slSegR d).map (r.slRl d) := by
    unfold slBoxM slBoxCr slBoxSg
    rw [slGh_ritems]
    cases r.graph.slSide d <;> simp [List.append_assoc]
  rw [hblocks]
  refine List.map_congr_left fun it hit => ?_
  simp only [List.mem_append] at hit
  rcases hit with (hit | hit) | hit
  · exact hall it (slRho_items hFS it hit)
  · exact slRl_eq_of_off (slGh_off hI h it hit)
  · exact hall it (slSegR_items hFS it hit)

end Record

end SymPlGH.Paper.Section14Record
