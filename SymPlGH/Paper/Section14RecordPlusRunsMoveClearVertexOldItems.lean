module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexPlaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexCrossBack

/-!
# The old atoms of a face after the clearing are its old reading (Theorem 14.10, Lemma 14.23)

The re-rooting renames the keys on its path (`RItem.unren` undoes it). With the renaming undone, the sectors of the
re-rooted tree are the sectors of the tree of the vertex, turned by the corner of `x` (`cvTree_sectors_unren`). So the
old atoms of a face after the clearing, with the renaming undone, are the items of its old reading, one by one
(`faceTok_old_items`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem unren_isCorner (b : ℕ) (a : CAtom) : (a.unren b).isCorner = a.isCorner := by
  cases a with
  | old it inv => simp only [CAtom.unren]; split <;> rfl
  | _ => rfl

theorem splitAC_map_unren (b : ℕ) (A : List CAtom) :
    splitAC (A.map (CAtom.unren b)) = (splitAC A).map (List.map (CAtom.unren b)) := by
  have h₁ := splitBy_map CAtom.isCorner CAtom.isCorner (CAtom.unren b) (unren_isCorner b) A
  have e : ∀ L : List CAtom, splitAC L = splitBy CAtom.isCorner L := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      cases a with
      | corner c => rw [splitBy_cons_mark _ rfl, ← ih]; rfl
      | _ => rw [splitBy_cons_free _ rfl, ← ih]; simp only [splitAC]; cases splitAC L <;> rfl
  rw [e, e, ← h₁]

section Hub

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x : ℕ} (hs : ClearSpot r x) (hS : StageInv K letters r)
include hs hS

/-- **The sectors of the re-rooted tree, with the renaming undone**, are the sectors of the tree of the vertex, turned
by the corner of `x`. -/
theorem cvTree_sectors_unren {m : ℕ} (hm : m < (r.hubSecs x).length) (hx : x = r.graph.Linv^[2 * m] (r.hubRoot x)) :
    (splitAC (r.cvTree x).oatoms).map (List.map (CAtom.unren r.freshKey)) =
      (splitAC (r.hubTree x).oatoms).rotate m := by
  obtain ⟨hk, -, -, -⟩ := hub_keys_facts hs hS
  set t := r.hubTree x
  set ρ := r.hubRoot x
  set n := (r.hubSecs x).length
  rw [← splitAC_map_unren]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have hxρ : x = ρ := by simpa using hx
    have e : r.cvTree x = t := by
      unfold Record.cvTree rerootAt
      split_ifs with h
      · exact absurd hxρ.symm h.1
      · rfl
    rw [e, List.rotate_zero, RTree.oatoms_unren t hk]
  · have hne : ρ ≠ x := by
      intro e
      have := hs.orbit_inj 0 (by omega) (2 * m) (by omega) (by rw [Function.iterate_zero_apply]; exact e.trans hx)
      omega
    have hL := hs.corners
    have hidx : m - 1 < (List.range (n - 1)).length := by simp; omega
    have hkx : r.graph.cname x = t.cornerNames[m - 1]'(by rw [hL]; simpa using hidx) := by
      rw [List.getElem_of_eq hL]
      simp only [List.getElem_map, List.getElem_range]
      conv_lhs => rw [hx]
      congr 2; omega
    have hkmem : r.graph.cname x ∈ t.cornerNames := by rw [hkx]; exact List.getElem_mem _
    have e : r.cvTree x = t.rerootIn r.freshKey (r.graph.cname x) (.corner (r.graph.cname ρ)) := by
      unfold Record.cvTree rerootAt
      split_ifs with h
      · rfl
      · exact absurd ⟨hne, hkmem⟩ h
    rw [e]
    obtain ⟨A₀, B₀, h₁, h₃⟩ := RTree.rerootIn_oatoms_unren r.freshKey (r.graph.cname x) t
      (.corner (r.graph.cname ρ)) hkmem hk
    have hcn : t.cornerNames = cornersOf A₀ ++ r.graph.cname x :: cornersOf B₀ := by
      rw [← RTree.cornersOf_oatoms, h₁, cornersOf_append]; rfl
    have hlenA : (cornersOf A₀).length = m - 1 := index_first hs.cornersNodup hcn _ hkx.symm
    have hsA : (splitAC A₀).length = m := by
      rw [splitAC_length, filter_isCorner_length, hlenA]; omega
    have e₁ : splitAC t.oatoms = splitAC A₀ ++ splitAC B₀ := by rw [h₁, splitAC_append_corner]
    have e₂ : splitAC (B₀ ++ (RTree.corner (r.graph.cname ρ)).oatoms.map (CAtom.unren r.freshKey) ++ A₀) =
        splitAC B₀ ++ splitAC A₀ := by
      simp only [RTree.oatoms, List.map_cons, List.map_nil, CAtom.unren, List.append_assoc, List.singleton_append]
      exact splitAC_append_corner _ _ _
    rw [h₃, e₂, e₁, ← hsA, List.rotate_append_length_eq]

end Hub

/-- The relation of an old atom of a face after the clearing to an item of its old reading. -/
def OldAtomOf (b : ℕ) (a : CAtom) (it₀ : RItem) : Prop := ∃ it inv, a = .old it inv ∧ it.unren b = it₀

theorem forall₂_olds_unren (b : ℕ) (g : RItem → Bool) : ∀ L : List RItem, (∀ it ∈ L, it.key < b) →
    List.Forall₂ (OldAtomOf b) (L.map fun it => CAtom.old it (g it)) L
  | [], _ => .nil
  | it :: L, h => .cons ⟨it, g it, rfl, by simp [RItem.unren, Nat.not_le.mpr (h it List.mem_cons_self)]⟩
      (forall₂_olds_unren b g L fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem forall₂_sector_unren (b : ℕ) : ∀ L : List CAtom, (∀ a ∈ L, a.kept = true ∧ a.isCorner = false) →
    List.Forall₂ (OldAtomOf b) L ((L.map (CAtom.unren b)).filterMap oldItem)
  | [], _ => .nil
  | a :: L, h => by
    obtain ⟨hk, hc⟩ := h a List.mem_cons_self
    have ih := forall₂_sector_unren b L fun c hc => h c (List.mem_cons_of_mem _ hc)
    cases a with
    | old it inv =>
      by_cases hb : b ≤ it.key
      · have e : (CAtom.old it inv).unren b = .old (it.unren b) (!inv) := by simp [CAtom.unren, hb]
        simp only [List.map_cons, List.filterMap_cons, e, oldItem]
        exact .cons ⟨it, inv, rfl, rfl⟩ ih
      · have e : (CAtom.old it inv).unren b = .old it inv := by simp [CAtom.unren, hb]
        simp only [List.map_cons, List.filterMap_cons, e, oldItem]
        exact .cons ⟨it, inv, rfl, by simp [RItem.unren, hb]⟩ ih
    | corner c => simp [CAtom.isCorner] at hc
    | _ => simp [CAtom.kept] at hk

theorem rel_flatMap_of {α β γ : Type} {R : α → β → Prop} (g₁ : γ → List α) (g₂ : γ → List β) :
    ∀ L : List γ, (∀ q ∈ L, List.Forall₂ R (g₁ q) (g₂ q)) → List.Forall₂ R (L.flatMap g₁) (L.flatMap g₂)
  | [], _ => .nil
  | q :: L, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (h q List.mem_cons_self) (rel_flatMap_of g₁ g₂ L fun q' hq => h q' (List.mem_cons_of_mem _ hq))

section Face

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

omit hs hd in
theorem restItem_key_lt {it : RItem} (hit : it ∈ r.restItems x) : it.key < r.freshKey := by
  have hall := restItems_sub hS.facesNodup.2.2 hit
  obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hall)
  exact Record.key_lt_freshKey hT (RTree.ritems_keys T it hiT)

/-- **The old atoms of a face after the clearing, with the renaming undone, are the items of its old reading.** -/
theorem faceTok_old_items {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    List.Forall₂ (OldAtomOf r.freshKey)
      (cleanA (tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length f))) (Record.faceReading f) := by
  obtain ⟨m, hm, hx⟩ := hs.x_at
  obtain ⟨hl₁, hl₂⟩ := hub_secs_length hs hS hd hm hx
  have hrot := cvTree_sectors_unren hs hS hm hx
  have hatoms : tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length f) =
      r.faceAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) f := by
    have e : tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length f) =
        ((r.faceTok x (splitCorners (chainToks ch gp)).length f).flatMap Prod.snd).map PAtom.erase := by
      simp [tokAtoms, List.map_flatMap]
    rw [e, faceTok_atoms hs hS hd, faceAtomsP_erase, hub_splitAP_erase]
  have hold : Record.faceReading f = (faceSlots f).reverse.flatMap Prod.snd := by
    rw [Record.faceReading, ← faceSlots_snd (hS.facesNodup.2.2 f hf), List.flatMap_def, List.map_reverse]
  rw [hatoms, hold]
  unfold Record.faceAtoms cleanA
  rw [List.filter_flatMap]
  refine rel_flatMap_of _ _ _ fun q hq => ?_
  have hq' := List.mem_reverse.mp hq
  have hrest : ∀ it ∈ r.restPart x q, it ∈ r.restItems x := fun it hit =>
    List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨q, hq', hit⟩⟩
  unfold Record.slotAtoms
  cases hsx : r.graph.sectorOf x (splitCorners (chainToks ch gp)).length (r.graph.R q.1.2) with
  | none =>
    have hρ : r.graph.sectorOf (r.hubRoot x) (r.hubSecs x).length (r.graph.R q.1.2) = none := by
      cases h : r.graph.sectorOf (r.hubRoot x) (r.hubSecs x).length (r.graph.R q.1.2) with
      | none => rfl
      | some j₀ =>
        have := sectorOf_back hs.orbit hm hx h
        rw [← hl₁, hsx] at this; simp at this
    have hr : r.restPart x q = q.2 := by unfold Record.restPart; rw [hρ]
    simp only
    rw [← cleanA, cleanA_olds]
    exact forall₂_olds_unren _ _ _ fun it hit => restItem_key_lt hS (hrest it (hr ▸ hit))
  | some j =>
    have hρ := sectorOf_shift hs.orbit hs.orbit_inj hx (by rw [← hl₁]; exact hsx)
    have hr : r.restPart x q = q.2.take (r.slotK q) := by unfold Record.restPart; rw [hρ]
    have hdrop := hs.entries f hf q hq' _ hρ
    have hj : j < (r.hubSecs x).length := by have := (sectorOf_some hsx).1; omega
    simp only
    rw [← cleanA, cleanA_append, cleanA_olds]
    have e : q.2 = q.2.take (r.slotK q) ++ q.2.drop (r.slotK q) := (List.take_append_drop _ _).symm
    conv_rhs => rw [e]
    refine List.rel_append (forall₂_olds_unren _ _ _ fun it hit => restItem_key_lt hS (hrest it (hr ▸ hit))) ?_
    simp only [Record.slotK] at hdrop ⊢
    rw [hdrop]
    -- the old atoms of the sector `j` of the cleared tree
    have hn₀ : (r.hubSecs x).length = (splitAC (r.hubTree x).oatoms).length := by rw [hubSecs_eq]; simp
    have hlenC : (splitAC (r.cvTree x).oatoms).length = (splitAC (r.hubTree x).oatoms).length := by
      have := congrArg List.length hrot; simpa using this
    have hjA : j < (splitAC (r.cvTree x).oatoms).length := by omega
    have e₁ : cleanA ((splitAC ((r.cvTree x).midA none r.cvState)).getD j []) =
        (splitAC (r.cvTree x).oatoms).getD j [] := by
      rw [← RTree.clean_midA none (r.cvTree x) r.cvState, splitAC_cleanA, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (splitAC ((r.cvTree x).midA none r.cvState))[j]? <;> rfl
    rw [e₁]
    set j₀ := (j + m) % (r.hubSecs x).length
    have hj₀ : j₀ < (splitAC (r.hubTree x).oatoms).length := by rw [← hn₀]; exact Nat.mod_lt _ (by omega)
    have e₂ : (r.hubSecs x).getD j₀ [] = ((splitAC (r.hubTree x).oatoms)[j₀]).map atomTok := by
      rw [hubSecs_eq, List.getD_eq_getElem _ _ (by simpa using hj₀)]; simp
    rw [e₂, secItems_atomToks, List.getD_eq_getElem _ _ hjA]
    have e₃ : (splitAC (r.hubTree x).oatoms)[j₀] = ((splitAC (r.cvTree x).oatoms)[j]).map (CAtom.unren r.freshKey) := by
      have h₀ := congrArg (fun L => L[j]?) hrot
      simp only [List.getElem?_map, List.getElem?_eq_getElem hjA, Option.map_some] at h₀
      rw [List.getElem?_rotate (by omega)] at h₀
      have e₄ : (j + m) % (splitAC (r.hubTree x).oatoms).length = j₀ := by rw [← hn₀]
      rw [e₄, List.getElem?_eq_getElem hj₀] at h₀
      exact (Option.some.inj h₀).symm
    rw [e₃]
    refine forall₂_sector_unren _ _ fun a ha => ⟨?_, ?_⟩
    · exact RTree.oatoms_kept _ a (splitAC_sub _ _ (List.getElem_mem _) a ha)
    · exact splitAC_free _ _ (List.getElem_mem _) a ha

end Face

end SymPlGH.Paper.Section14Record
