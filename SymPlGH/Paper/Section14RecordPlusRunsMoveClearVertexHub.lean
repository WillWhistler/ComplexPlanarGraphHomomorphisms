module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexReroot
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvSpot

/-!
# The tokens of the cleared tree of the vertex (Theorem 14.10, Lemma 14.23, Lemma 14.39)

At the place of a clearing (`ClearSpot`), the contour of the cleared tree of the vertex with the atoms of its tokens
(`Record.hubTok`) is the contour of the chains of the clearing (`hubTok_fst`); its new crossings and readout leaves
pair off (`hubTok_pairs`); every item spells its string in the program of the clearing (`hubTok_words`); and the atoms
it spells are those of the clearing (`hubTok_atoms`). An old atom of the re-rooted tree, the renaming of the
re-rooting undone, is an atom of the tree of the vertex (`cvTree_unren_mem`), and every old atom of the tree of the
vertex is such an atom (`cvTree_unren_surj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The contour of the cleared tree of the vertex of `x`, with the atoms of its tokens.** -/
def Record.hubTok (r : Record) (x : ℕ) : List (CTok × List PAtom) :=
  (r.cvTree x).ptoks [] [] [] none r.cvState

section Hub

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ}
  {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

theorem hubTok_fst : (r.hubTok x).map Prod.fst = chainToks ch gp := by
  obtain ⟨-, rfl, rfl, -⟩ := Record.clearData_parts hs.hub_lt hd
  exact RTree.ptoks_fst _ _ _ _ _ _

theorem hubTok_atoms : (r.hubTok x).flatMap Prod.snd = (r.cvTree x).midP [] none r.cvState := by
  have := RTree.ptoks_atoms [] [] [] none (r.cvTree x) r.cvState (fun _ => ⟨rfl, rfl⟩)
  simpa [Record.hubTok] using this

theorem hubTok_pairs : CrossPairs Cat ws (fun b => b ∈ (r.cvTree x).oatoms ∧ b.IsNear) (r.hubTok x) ∧
    ReadoutSpell Cat ws (fun b => b ∈ (r.cvTree x).oatoms ∧ b.IsNear) (r.hubTok x) := by
  obtain ⟨-, -, -, rfl⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  exact RTree.ptoks_pairs Cat (r.cvTree x) none r.cvState _ [] [] [] hS.backward hn (fun _ h => by cases h)
    ⟨[], by simp⟩ (fun _ => ⟨rfl, rfl⟩) (by simp [atomsWord, accWord, WordNode.dualWord]) (StackCtx.nil Cat _) _
    (by simp) (fun b hb hn => ⟨hb, hn⟩)

theorem hubTok_words : ∀ tk ∈ r.hubTok x, PSpells ws tk := by
  obtain ⟨-, -, -, rfl⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  exact RTree.ptoks_words (r.cvTree x) none r.cvState _ [] [] [] hS.backward hn (fun _ h => by cases h)
    ⟨[], by simp⟩ (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp)
    (by simp [atomsWord, accWord, WordNode.dualWord]) (by simp [atomsWord, accWord])

omit hd in
/-- **An old atom of the re-rooted tree, renamed back, is an atom of the tree of the vertex.** -/
theorem cvTree_unren_mem {a : CAtom} (ha : a ∈ (r.cvTree x).oatoms) (hold : a.kept = true)
    (hc : ∀ c, a ≠ .corner c) : a.unren r.freshKey ∈ (r.hubTree x).oatoms := by
  obtain ⟨hk, -, -, -⟩ := hub_keys_facts hs hS
  unfold Record.cvTree rerootAt at ha
  split_ifs at ha with hcr
  · obtain ⟨A, B, h₁, h₂⟩ := RTree.rerootIn_oatoms_unren r.freshKey (r.graph.cname x) (r.hubTree x)
      (.corner (r.graph.cname (r.hubRoot x))) hcr.2 hk
    have hm : a.unren r.freshKey ∈ B ++ [CAtom.corner (r.graph.cname (r.hubRoot x))] ++ A := by
      have := List.mem_map_of_mem (f := CAtom.unren r.freshKey) ha
      rw [h₂] at this
      simpa [RTree.oatoms, CAtom.unren] using this
    rw [h₁]
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (hm | hm) | hm
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
    · exfalso
      cases a with
      | old it inv => simp [CAtom.unren] at hm; split at hm <;> cases hm
      | corner c => exact hc c rfl
      | _ => simp [CAtom.kept] at hold
    · exact List.mem_append_left _ hm
  · cases a with
    | old it inv => rw [CAtom.unren_lt (hk _ (RTree.oatoms_key_mem _ ha)) inv]; exact ha
    | _ => exact ha

end Hub

end SymPlGH.Paper.Section14Record
