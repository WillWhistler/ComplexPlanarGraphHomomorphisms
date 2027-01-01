module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexKeys
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvRot
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvBridge

/-!
# Re-rooting renames the crossings on the path (Theorem 14.10, Lemma 14.23, Lemma 14.39)

Re-rooting a tree whose keys lie below `b` at a corner leaf (`RTree.rerootIn`) gives the crossings on the path to the
corner the keys `b + key` with the inverse passage, and exchanges their sides. Undoing that renaming on the atoms of
the contour (`CAtom.unren`), the contour of the re-rooted tree is the old contour cut at the corner and rotated, the
tree at the old root inserted (`RTree.rerootIn_oatoms_unren`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **An item with the renaming of the re-rooting undone**: a key `b + key` is the key `key`, its side exchanged. -/
def RItem.unren (b : ℕ) (it : RItem) : RItem :=
  if b ≤ it.key then ⟨it.key - b, it.side.map (!·), it.node⟩ else it

/-- **An atom with the renaming of the re-rooting undone**: the item renamed back, the passage inverted back. -/
def CAtom.unren (b : ℕ) : CAtom → CAtom
  | .old it inv => if b ≤ it.key then .old (it.unren b) (!inv) else .old it inv
  | a => a

theorem CAtom.unren_lt {b : ℕ} {it : RItem} (h : it.key < b) (inv : Bool) :
    (CAtom.old it inv).unren b = .old it inv := by
  simp [CAtom.unren, Nat.not_le.mpr h]

theorem CAtom.unren_ren (b key p : ℕ) (s inv : Bool) :
    (CAtom.old ⟨b + key, some s, p⟩ inv).unren b = .old ⟨key, some (!s), p⟩ (!inv) := by
  simp [CAtom.unren, RItem.unren]

theorem atoms_unren_id {b : ℕ} {A : List CAtom} (h : ∀ it inv, CAtom.old it inv ∈ A → it.key < b) :
    A.map (CAtom.unren b) = A := by
  conv_rhs => rw [← List.map_id A]
  refine List.map_congr_left fun a ha => ?_
  cases a with
  | old it inv => exact CAtom.unren_lt (h it inv ha) inv
  | _ => rfl

theorem RTree.oatoms_unren {b : ℕ} (t : RTree) (h : ∀ κ ∈ t.keys, κ < b) :
    t.oatoms.map (CAtom.unren b) = t.oatoms :=
  atoms_unren_id fun _ _ ha => h _ (RTree.oatoms_key_mem t ha)

theorem RForest.oatoms_unren {b : ℕ} (cs : RForest) (h : ∀ κ ∈ cs.keys, κ < b) :
    cs.oatoms.map (CAtom.unren b) = cs.oatoms :=
  atoms_unren_id fun _ _ ha => h _ (RForest.oatoms_key_mem cs ha)

mutual
/-- **Re-rooting with the renaming undone rotates the contour** (keys below `b`): with the contour cut at the first
leaf `k` into `A` and `B`, the re-rooted tree reads `B`, the tree `H` at the old root, then `A`. -/
theorem RTree.rerootIn_oatoms_unren (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames → (∀ κ ∈ t.keys, κ < b) →
    ∃ A B, t.oatoms = A ++ .corner k :: B ∧
      (t.rerootIn b k H).oatoms.map (CAtom.unren b) = B ++ H.oatoms.map (CAtom.unren b) ++ A
  | .equality cs, H, hk, hb => by
    obtain ⟨A, B, h₁, h₃⟩ := RForest.rerootIn_oatoms_unren b k cs H [] hk hb (by simp)
    exact ⟨A, B, h₁, by simpa [RTree.rerootIn] using h₃⟩
  | .crossing key p inv c, H, hk, hb => by
    have hkey : key < b := hb key (by simp [RTree.keys])
    obtain ⟨A, B, h₁, h₃⟩ := RTree.rerootIn_oatoms_unren b k c (.crossing (b + key) p (!inv) H) hk
      (fun κ hκ => hb κ (by simp [RTree.keys, hκ]))
    refine ⟨.old ⟨key, some false, p⟩ inv :: A, B ++ [.old ⟨key, some true, p⟩ inv], ?_, ?_⟩
    · simp [RTree.oatoms, h₁]
    · simp only [RTree.rerootIn]
      rw [h₃]
      simp only [RTree.oatoms, List.map_cons, List.map_append, List.map_nil, CAtom.unren_ren, Bool.not_not,
        Bool.not_false, Bool.not_true]
      simp [List.append_assoc]
  | .readout _ _ _ _, _, hk, _ => by simp [RTree.cornerNames] at hk
  | .corner c, H, hk, _ => by
    simp only [RTree.cornerNames, List.mem_singleton] at hk
    subst hk
    exact ⟨[], [], rfl, by simp [RTree.rerootIn]⟩

theorem RForest.rerootIn_oatoms_unren (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    k ∈ cs.cornerNames → (∀ κ ∈ cs.keys, κ < b) → (∀ T ∈ pre, ∀ κ ∈ T.keys, κ < b) →
    ∃ A B, cs.oatoms = A ++ .corner k :: B ∧
      (cs.rerootIn b k H pre).oatoms.map (CAtom.unren b) =
        B ++ H.oatoms.map (CAtom.unren b) ++ pre.reverse.flatMap RTree.oatoms ++ A
  | .nil, _, _, hk, _, _ => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk, hb, hpre => by
    have hbt : ∀ κ ∈ t.keys, κ < b := fun κ hκ => hb κ (by simp [RForest.keys, hκ])
    have hbr : ∀ κ ∈ rest.keys, κ < b := fun κ hκ => hb κ (by simp [RForest.keys, hκ])
    by_cases ht : k ∈ t.cornerNames
    · obtain ⟨A, B, h₁, h₃⟩ := RTree.rerootIn_oatoms_unren b k t
        (.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))) ht hbt
      refine ⟨A, B ++ rest.oatoms, by simp [RForest.oatoms, h₁], ?_⟩
      simp only [RForest.rerootIn, ht, ite_true]
      have e : (RTree.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))).oatoms =
          rest.oatoms ++ H.oatoms ++ pre.reverse.flatMap RTree.oatoms := by
        simp [RTree.oatoms, RForest.oatoms_ofTrees, RForest.oatoms_trees]
      rw [e] at h₃
      have hpm : (pre.reverse.flatMap RTree.oatoms).map (CAtom.unren b) = pre.reverse.flatMap RTree.oatoms := by
        rw [List.map_flatMap]
        refine List.flatMap_congr fun T hT => RTree.oatoms_unren T (hpre T (List.mem_reverse.mp hT))
      rw [h₃]
      simp only [List.map_append, RForest.oatoms_unren rest hbr, hpm]
      simp [List.append_assoc]
    · have hr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk; tauto
      obtain ⟨A, B, h₁, h₃⟩ := RForest.rerootIn_oatoms_unren b k rest H (t :: pre) hr hbr
        (fun T hT => by
          simp only [List.mem_cons] at hT
          rcases hT with rfl | hT
          · exact hbt
          · exact hpre T hT)
      refine ⟨t.oatoms ++ A, B, by simp [RForest.oatoms, h₁], ?_⟩
      simp only [RForest.rerootIn, ht, ite_false]
      rw [h₃]
      simp [List.append_assoc]
end

end SymPlGH.Paper.Section14Record
