module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairOverlap

/-!
# The overlap of pair products as a product over the alternating cycles

See Lemma 10.8.

The walks of the two matchings (`Walk.walk`) from the starts of the alternating cycles are cycle
lists (`walks_cycleLists`). Hence `overlap_pairs`: the overlap of two products of pair spinors is
the sign of the two reorderings times the product over the alternating cycles of the overlaps of
the canonical cycles.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Koszul Walk
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

section Walks

variable {m N : ℕ} {A B : List (Block m)} (ndA : (positions A).Nodup) (twoA : ∀ β ∈ A, β.2.length = 2)
  (covA : ∀ p, p ∈ positions A ↔ p < N) (ndB : (positions B).Nodup)
  (twoB : ∀ β ∈ B, β.2.length = 2) (covB : ∀ p, p ∈ positions B ↔ p < N)

/-- The walks of the two matchings from the starts of the alternating cycles, as lists of
positions. -/
def pairCycles : List (List ℕ) :=
  ((List.finRange N).filter fun x => decide (IsStart (partnerPerm A ndA twoA covA)
      (partnerPerm B ndB twoB covB) x)).map
    fun x => (walk (partnerPerm A ndA twoA covA) (partnerPerm B ndB twoB covB) x).map Fin.val

include ndA twoA covA ndB twoB covB in
/-- **The walks are cycle lists.** -/
theorem walks_cycleLists :
    CycleLists A B N (pairCycles ndA twoA covA ndB twoB covB) := by
  have hA := partnerPerm_sq A ndA twoA covA
  have hB := partnerPerm_sq B ndB twoB covB
  have fA := partnerPerm_ne A ndA twoA covA
  have fB := partnerPerm_ne B ndB twoB covB
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (allWalks_perm hA hB fA fB).map Fin.val
    unfold allWalks at h
    rw [List.map_flatMap, List.map_coe_finRange_eq_range] at h
    unfold pairCycles
    rw [show ∀ (L : List (Fin N)) (g : Fin N → List ℕ), (L.map g).flatten = L.flatMap g from
      fun _ _ => rfl]
    exact h
  · intro c hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    have := minimalPeriod_pos (σA := partnerPerm A ndA twoA covA)
      (σB := partnerPerm B ndB twoB covB) x
    simp only [List.length_map, length_walk]
    constructor <;> omega
  · intro c hc j hj
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    simp only [List.length_map] at hj
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, walk_getElem]
    rw [walkAt_odd, ← partnerPerm_apply A ndA twoA covA]
  · intro c hc j hj
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    simp only [List.length_map] at hj ⊢
    have hlen := length_walk (σA := partnerPerm A ndA twoA covA)
      (σB := partnerPerm B ndB twoB covB) x
    rw [List.getD_eq_getElem _ _ (by simp; omega),
      List.getD_eq_getElem _ _ (by simp; exact Nat.mod_lt _ (by omega))]
    simp only [List.getElem_map, walk_getElem]
    rw [← partnerPerm_apply B ndB twoB covB]
    congr 1
    by_cases h : 2 * j + 2 < (walk (partnerPerm A ndA twoA covA) (partnerPerm B ndB twoB covB) x).length
    · rw [Nat.mod_eq_of_lt h, walkAt_succ_odd]
    · have hev2 : (walk (partnerPerm A ndA twoA covA) (partnerPerm B ndB twoB covB) x).length % 2 = 0 := by
        rw [hlen]; omega
      have he : 2 * j + 2 = (walk (partnerPerm A ndA twoA covA) (partnerPerm B ndB twoB covB) x).length := by
        omega
      rw [he, Nat.mod_self]
      have hc := walkAt_close (σA := partnerPerm A ndA twoA covA) (σB := partnerPerm B ndB twoB covB) x
      rw [← hlen] at hc
      rw [show 2 * j + 1 = (walk (partnerPerm A ndA twoA covA) (partnerPerm B ndB twoB covB) x).length - 1 by
        omega, hc]
      simp [walkAt]

end Walks

/-- Covering by blocks is invariant under permuting the block list. -/
theorem cover_perm (sp : SpinorList L S) {u : List (Fin S.types)} {X Y : List (Block sp.size)}
    (cov : BlocksCover sp u X) (h : X.Perm Y) : BlocksCover sp u Y := by
  have hp : (positions X).Perm (positions Y) := h.flatMap_right _
  exact ⟨⟨hp.nodup_iff.mp cov.1.1, fun β hβ => cov.1.2 β (h.symm.subset hβ)⟩,
    fun p => by rw [← hp.mem_iff]; exact cov.2 p⟩

/-- The canonical cycles of a valid canonical instance are valid. -/
theorem cycleRaw_valid (spinors : SpinorList L S) {u : List (Fin S.types)}
    {A B : List (Block spinors.size)} (order : List ℕ) (d : Fin (spinors.size + spinors.size)) :
    ∀ cs : List (List ℕ), (∀ c ∈ cs, ∀ p ∈ c, p < u.length) → (∀ c ∈ cs, c.length % 2 = 0) →
      OverlapValid (reversedSpinors spinors)
        (cs.flatten.filterMap (fun p => u[p]?), canonA A order d 0 cs, canonB B order d 0 cs) →
      ∀ c ∈ cs, OverlapValid (reversedSpinors spinors) (cycleRaw A B order d u c)
  | [], _, _, _, c, hc => by simp at hc
  | c :: cs, hlt, hev, hv, c', hc' => by
    have hlen : (c.filterMap fun p => u[p]?).length = c.length :=
      length_filterMap_getElem? c fun p hp => hlt c (by simp) p hp
    have hc := hev c (by simp)
    have eA : canonA A order d 0 (c :: cs) = cycleA (k := c.length / 2)
        (fun j => cycleIdx A order 1 d (c.getD (2 * j) 0)) ++
          shiftBlocks (c.filterMap fun p => u[p]?).length (canonA A order d 0 cs) := by
      rw [canonA, shiftBlocks_zero, canonA_shift, hlen, Nat.zero_add]
    have eB : canonB B order d 0 (c :: cs) = cycleB (k := c.length / 2)
        (fun j => cycleIdx B order 0 d (c.getD (2 * j + 1) 0)) ++
          shiftBlocks (c.filterMap fun p => u[p]?).length (canonB B order d 0 cs) := by
      rw [canonB, shiftBlocks_zero, canonB_shift, hlen, Nat.zero_add]
    have ew : (c :: cs).flatten.filterMap (fun p => u[p]?) =
        (c.filterMap fun p => u[p]?) ++ cs.flatten.filterMap (fun p => u[p]?) := by
      simp [List.filterMap_append]
    rw [ew, eA, eB] at hv
    have hpA : ∀ p ∈ positions (cycleA (k := c.length / 2)
        fun j => cycleIdx A order 1 d (c.getD (2 * j) 0)), p < (c.filterMap fun p => u[p]?).length := by
      intro p hp; rw [positions_cycleA, List.mem_range] at hp; omega
    have hpB : ∀ p ∈ positions (cycleB (k := c.length / 2)
        fun j => cycleIdx B order 0 d (c.getD (2 * j + 1) 0)),
          p < (c.filterMap fun p => u[p]?).length := by
      intro p hp
      have hk : 0 < c.length / 2 ∨ c.length / 2 = 0 := by omega
      rcases hk with hk | hk
      · rw [positions_cycleB _ hk, List.mem_append, List.mem_range'] at hp
        simp at hp; omega
      · simp [positions, cycleB, hk] at hp
    obtain ⟨cA1, cA2⟩ := cover_split _ hv.1 hpA
    obtain ⟨cB1, cB2⟩ := cover_split _ hv.2 hpB
    rcases List.mem_cons.mp hc' with rfl | h
    · exact ⟨cA1, cB1⟩
    · exact cycleRaw_valid spinors order d cs (fun c'' h' => hlt c'' (List.mem_cons_of_mem _ h'))
        (fun c'' h' => hev c'' (List.mem_cons_of_mem _ h')) ⟨cA2, cB2⟩ c' h

/-- **The overlap of pair products as a product over the alternating cycles.** -/
theorem overlap_pairs (spinors : SpinorList L S) (conj : L.K →+* L.K)
    {par : Fin spinors.size → ZMod 2} (hpar : ParityTable spinors par)
    {u : List (Fin S.types)} {A B : List (Block spinors.size)} (hv : OverlapValid spinors (u, A, B))
    (twoA : ∀ β ∈ A, β.2.length = 2) (twoB : ∀ β ∈ B, β.2.length = 2)
    {cs : List (List ℕ)} (hcs : CycleLists A B u.length cs) (d : Fin (spinors.size + spinors.size)) :
    overlapValue spinors conj (u, A, B) =
      signOf L (kz (keyParity (Fin.addCases par par) (relabelFlip A cs.flatten 1))
          ((relabelFlip A cs.flatten 1).map blockKey) +
        kz (keyParity (Fin.addCases par par) (relabelFlip B cs.flatten 0))
          ((relabelFlip B cs.flatten 0).map blockKey)) *
      (cs.map fun c => overlapValue (reversedSpinors spinors) conj
        (cycleRaw A B cs.flatten d u c)).prod ∧
    ∀ c ∈ cs, OverlapValid (reversedSpinors spinors) (cycleRaw A B cs.flatten d u c) := by
  have hord : cs.flatten.Perm (List.range u.length) := hcs.perm
  have hlt : ∀ c ∈ cs, ∀ p ∈ c, p < u.length := fun c hc p hp =>
    List.mem_range.mp (hord.subset (List.mem_flatten.mpr ⟨c, hc, hp⟩))
  have hevs : ∀ c ∈ cs, c.length % 2 = 0 := fun c h => (hcs.even c h).2
  have hvf : OverlapValid (reversedSpinors spinors)
      (u, A.map (fun β => flipBlock (flipBy cs.flatten 1 β) β),
        B.map fun β => flipBlock (flipBy cs.flatten 0 β) β) :=
    ⟨cover_flip spinors hv.1 _, cover_flip spinors hv.2 _⟩
  have hvC : OverlapValid (reversedSpinors spinors)
      (cs.flatten.filterMap (fun p => u[p]?), canonA A cs.flatten d 0 cs, canonB B cs.flatten d 0 cs) :=
    ⟨cover_perm _ (cover_relabel _ hord hvf.1) (canonA_perm hv.1.1.1 twoA hv.1.2 hcs d).symm,
      cover_perm _ (cover_relabel _ hord hvf.2) (canonB_perm hv.2.1.1 twoB hv.2.2 hcs d).symm⟩
  refine ⟨?_, cycleRaw_valid spinors cs.flatten d cs hlt hevs hvC⟩
  rw [overlap_canonical spinors conj hpar hv twoA twoB hcs d]
  congr 1
  exact overlap_canon_prod spinors conj cs.flatten d cs hlt hevs hvC

end SymPlGH.Evaluation.Odd.Overlap
