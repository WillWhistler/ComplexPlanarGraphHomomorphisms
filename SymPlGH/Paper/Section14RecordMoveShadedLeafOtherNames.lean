module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvCorner
public import SymPlGH.Paper.Section14RecordMoveShadedFacesReading
public import SymPlGH.Paper.Section14RecordMoveShadedFacesItems
public import SymPlGH.Paper.Section14RecordMoveShadedLeafTrees

/-!
# The legs of the old items after the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

The items of a vertex tree and of a surviving hanging tree read no leg of a hanging tree of the bigon: the legs of
the trees are distinct (`vertex_legs_not_JI`, `kept_legs_not_JI`). Re-keyed on the paths of the re-rooted trees, the
items of a reading read under the naming after the shaded doubled leaf the legs they read before it, when they read
no leg of a hanging tree of the bigon (`Record.sl_rr_legs`, `Record.sl_old_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

theorem sl_node_lt_of_allItems {K : RecordKit} {r : Record} (hI : RunInv K r) {it : RItem} (h : it ∈ r.allItems) :
    it.node < r.program.length := by
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it h)
  exact (RTree.mem_ritems t (hI.treesBelow t ht) it hit).2

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (nm : Naming) (zpx zpy zLx zLy : List ℕ)
include hI

/-- **The items of a reading, re-keyed, read their old legs** under the naming after the shaded doubled leaf, on any
extension of its program, when their legs are not renamed by the move. -/
theorem sl_rr_legs {ws' : WordProgram} (hws : ∃ m, ws' = r.slProgram d ++ m) (l : List RItem)
    (hkey : ∀ it ∈ l, it.key < r.sbKeyBound) (hnode : ∀ it ∈ l, it.node < r.program.length)
    (hσ : ∀ n ∈ readingLegs r.program nm l, sbσ r d nm zpy zLx n = n) :
    readingLegs ws' (slNaming r d nm zpx zpy zLx zLy) (l.map (r.slRR d)) = readingLegs r.program nm l := by
  obtain ⟨hpx, hpy⟩ := sb_pathKeys_lt hI d
  obtain ⟨m, hm⟩ := hws
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hI d
  simp only [readingLegs, List.flatMap_map]
  have key : ∀ it ∈ l, (r.slRR d it).legs ws' (slNaming r d nm zpx zpy zLx zLy) =
      (it.legs r.program nm).map (sbσ r d nm zpy zLx) := by
    intro it hit
    obtain ⟨e₁, e₂⟩ := RItem.legs_reroot₂ r.program (renameNaming (sbσ r d nm zpy zLx) nm) (r.sbParts d).vy.2
      (r.sbParts d).vx.2 (hkey it hit) hpy hpx
    have hrr : r.slRR d it = r.sbRR d it := rfl
    have hn : (r.sbRR d it).node = it.node := by
      unfold sbRR RItem.reroot; split <;> split <;> (try split) <;> (try split) <;> rfl
    have e₃ : RItem.legs r.program (renameNaming (sbσ r d nm zpy zLx) nm) it =
        (it.legs r.program nm).map (sbσ r d nm zpy zLx) := names_rename _ _ _ _ _ _
    rw [← e₃, hrr, ← e₁]
    refine RItem.legs_congr _ ?_ ?_
    · have e₂' : (r.sbRR d it).key < r.sbKeyBound + r.sbKeyBound := e₂
      rw [sl_naming_low_keep (hI := hI) (d := d) (nm := nm) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy)
        (by omega), sbNaming₀_lt r d nm zpx zpy zLx zLy (by omega)]
    · rw [hm, hmore, List.append_assoc, hn]
      exact WordProgram.word_append _ _ (hnode it hit)
  rw [List.flatMap_congr key]
  conv_rhs => rw [← List.map_id (List.flatMap (RItem.legs r.program nm) l)]
  rw [← List.map_flatMap]
  refine List.map_congr_left fun n hn => hσ n (by simpa [readingLegs] using hn)

/-- **Old items re-keyed after the shaded doubled leaf read their old legs**, when their legs are not legs of the
hanging trees of the bigon. -/
theorem sl_old_legs {ws' : WordProgram} (hws : ∃ m, ws' = r.slProgram d ++ m) (l : List RItem)
    (hl : ∀ it ∈ l, it ∈ r.allItems)
    (hσ : ∀ n ∈ readingLegs r.program nm l, n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) :
    readingLegs ws' (slNaming r d nm zpx zpy zLx zLy) (l.map (r.slRR d)) = readingLegs r.program nm l :=
  sl_rr_legs hI d nm zpx zpy zLx zLy hws l (fun it h => key_lt_of_allItems (hl it h))
    (fun it h => sl_node_lt_of_allItems hI (hl it h)) (fun n hn => sbσ_fix_of r d nm zpy zLx (hσ n hn))

end Record

section Legs

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

theorem stretchLegs_mem {d n : ℕ} (hI : RunInv K r) (hS : SLShape r d)
    (hn : n ∈ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) :
    ∃ s ∈ r.stretches, ubKeep r.graph d s.1 = false ∧ ∃ f ∈ s.2, n ∈ readingLegs r.program nm f.2.ritems := by
  obtain ⟨f, hf, hnf⟩ := List.mem_flatMap.mp hn
  obtain ⟨s, hs, hfs⟩ := List.mem_flatMap.mp (hS.removed.symm.subset hf)
  obtain ⟨hs', hk⟩ := List.mem_filter.mp hs
  have hft : f.2 ∈ r.rtrees := List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs', List.mem_map_of_mem hfs⟩)
  refine ⟨s, hs', by simpa using hk, f, hfs, ?_⟩
  rw [← RTree.legs_toCTree _ _ _ (hI.fit _ hft)]; exact hnf

/-- **The legs of a vertex tree are no legs of a hanging tree of the bigon.** -/
theorem vertex_legs_not_JI (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    {d : ℕ} (hS : SLShape r d) {v : ℕ × RTree} (hv : v ∈ r.vertexTrees) {n : ℕ}
    (hn : n ∈ readingLegs r.program nm v.2.ritems) :
    n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
  intro hm
  obtain ⟨s, hs, -, f, hf, hnf⟩ := stretchLegs_mem hI hS hm
  have nd := rtrees_legs_nodup hd hu hI
  unfold Record.rtrees at nd
  rw [List.flatMap_append] at nd
  refine (List.nodup_append.mp nd).2.2 n (List.mem_flatMap.mpr ⟨v.2, List.mem_map_of_mem hv, hn⟩) n
    (List.mem_flatMap.mpr ⟨f.2, List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hf⟩, hnf⟩) rfl

/-- **The legs of a surviving hanging tree are no legs of a hanging tree of the bigon.** -/
theorem kept_legs_not_JI (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    {d : ℕ} (hS : SLShape r d) {s : ℕ × List (Bool × RTree)} (hs : s ∈ r.stretches) (hk : ubKeep r.graph d s.1 = true)
    {f : Bool × RTree} (hf : f ∈ s.2) {n : ℕ} (hn : n ∈ readingLegs r.program nm f.2.ritems) :
    n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
  intro hm
  obtain ⟨s', hs', hk', f', hf', hnf'⟩ := stretchLegs_mem hI hS hm
  have nd := rtrees_legs_nodup hd hu hI
  unfold Record.rtrees at nd
  rw [List.flatMap_append] at nd
  have nd₂ := (List.nodup_append.mp nd).2.1
  rw [List.flatMap_assoc] at nd₂
  have heq := eq_of_mem_flatMap_nodup_sl (fun s : ℕ × List (Bool × RTree) =>
    (s.2.map Prod.snd).flatMap fun t => readingLegs r.program nm t.ritems) _ nd₂ hs hs'
    (List.mem_flatMap.mpr ⟨f.2, List.mem_map_of_mem hf, hn⟩)
    (List.mem_flatMap.mpr ⟨f'.2, List.mem_map_of_mem hf', hnf'⟩)
  rw [heq, hk'] at hk
  cases hk

end Legs

end SymPlGH.Paper.Section14Record
