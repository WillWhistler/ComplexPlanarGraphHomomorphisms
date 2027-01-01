module

public import SymPlGH.Paper.Section14RecordMoveM2InvItemsNodup

/-!
# The items after the contraction are distinct: the assembly (Lemma 14.8 on records, proof of Lemma 14.23)

See `Section14RecordMoveM2InvItemsNodup` for the outline. `m2Core_allItems` gives the items after the move as the
steps of the normal form on `Record.m2Pre`; `ksCount_m2Pre` counts them; `m2Core_items_nodup` concludes, from
`M2IntervalItemsAt` (`hloc`) and the steps of the normal form of the merged tree (`hsteps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

namespace Record

variable (r : Record) (d : ℕ)

/-- The re-labelling of the contraction. -/
def m2RelabItem : RItem → RItem := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)

/-- The entries of the surviving darts after the contraction, before the steps of the normal form. -/
def m2Pre : List RItem :=
  r.faces.flatMap fun f => (f.1.filter (r.graph.m2Keep (r.m2z d))).flatMap
    (m2Entry (fun j => (faceItems f j).map (r.m2RelabItem d))
      (r.graph.L (r.graph.R (r.m2z d))) (r.graph.R (r.graph.L (r.m2z d))) (r.m2Ra d)
      (r.stretchItems (r.graph.R (r.m2Ra d))).length (r.stretchItems (r.graph.L (r.m2z d))).length
      (intervalItems (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2)

/-- The old items of the surviving darts, with the rest of `R (L z)` at `L b`. -/
def m2OldKept : List RItem :=
  r.faces.flatMap fun f => (f.1.filter (r.graph.m2Keep (r.m2z d))).flatMap (faceItems f) ++
    if r.graph.L (r.graph.R (r.m2z d)) ∈ f.1.filter (r.graph.m2Keep (r.m2z d)) then
      (faceItems f (r.graph.R (r.graph.L (r.m2z d)))).drop (r.stretchItems (r.graph.L (r.m2z d))).length else []

end Record

theorem fuseSteps_flatMap {α : Type} (steps : List NormStep) (g : α → List RItem) :
    ∀ l : List α, fuseSteps steps (l.flatMap g) = l.flatMap fun x => fuseSteps steps (g x)
  | [] => by simpa using fuseSteps_of_untouched steps [] (by simp)
  | x :: l => by rw [List.flatMap_cons, fuseSteps_append, fuseSteps_flatMap steps g l, List.flatMap_cons]

theorem flatten_map_eq {α β : Type} (g : α → List β) : ∀ l : List α, (l.map g).flatten = l.flatMap g
  | [] => rfl
  | x :: l => by simp [List.flatMap_cons, flatten_map_eq g l]

/-- **The items after the contraction** are the entries before the steps, through the steps. -/
theorem m2Core_allItems (h : m2Core r d = some r') : r'.allItems = fuseSteps (r.m2St d) (r.m2Pre d) := by
  unfold Record.allItems Record.m2Pre
  rw [m2Core_faces_entries h, List.flatMap_map, fuseSteps_flatMap]
  refine List.flatMap_congr fun f _ => ?_
  rw [fuseSteps_flatMap]
  rw [flatten_map_eq]
  rfl

/-- The sum over the faces of a count at the faces of one property, at most one of them. -/
theorem flatMap_count_ite_le {F : Type} (c : ℕ) (P : F → Prop) [DecidablePred P] (Q : F → Bool)
    (hPQ : ∀ f, P f → Q f = true) : ∀ (faces : List F), (faces.filter Q).length ≤ 1 →
      ((faces.map fun f => if P f then c else 0).sum) ≤ c
  | [], _ => by simp
  | f :: fs, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [List.filter_cons] at h
    by_cases hq : Q f = true
    · simp only [hq, ↓reduceIte, List.length_cons] at h
      have h0 : (fs.map fun f => if P f then c else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
        intro hp
        have : g ∈ fs.filter Q := List.mem_filter.mpr ⟨hg, hPQ g hp⟩
        have : 0 < (fs.filter Q).length := List.length_pos_of_mem this
        omega
      rw [h0]; split <;> omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hp => hq (hPQ f hp)))]
      simpa using flatMap_count_ite_le c P Q hPQ fs h

theorem ksCount_flatMap_eq_sum {α : Type} (v : ℕ × Option Bool) (g : α → List RItem) :
    ∀ l : List α, ksCount v (l.flatMap g) = (l.map fun x => ksCount v (g x)).sum
  | [] => rfl
  | x :: l => by rw [ksCount_flatMap_cons, ksCount_flatMap_eq_sum v g l]; simp

/-- **The count of the entries before the steps.** -/
theorem ksCount_m2Pre (hI : RunInvCore K r) (v : ℕ × Option Bool) :
    ksCount v (r.m2Pre d) ≤ ksCount v ((r.m2OldKept d).map (r.m2RelabItem d)) +
      ksCount v [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] + ksCount v (intervalItems (r.m2Fz d)) +
      ksCount v [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] := by
  have hface : ∀ f ∈ r.faces, f.1.Nodup := fun f hf =>
    (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  have e1 : ∀ f ∈ r.faces, ksCount v ((f.1.filter (r.graph.m2Keep (r.m2z d))).flatMap
      (m2Entry (fun j => (faceItems f j).map (r.m2RelabItem d))
      (r.graph.L (r.graph.R (r.m2z d))) (r.graph.R (r.graph.L (r.m2z d))) (r.m2Ra d)
      (r.stretchItems (r.graph.R (r.m2Ra d))).length (r.stretchItems (r.graph.L (r.m2z d))).length
      (intervalItems (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2)) =
      ksCount v ((((f.1.filter (r.graph.m2Keep (r.m2z d))).flatMap (faceItems f) ++
        if r.graph.L (r.graph.R (r.m2z d)) ∈ f.1.filter (r.graph.m2Keep (r.m2z d)) then
          (faceItems f (r.graph.R (r.graph.L (r.m2z d)))).drop (r.stretchItems (r.graph.L (r.m2z d))).length
        else []).map (r.m2RelabItem d))) +
      (if r.graph.L (r.graph.R (r.m2z d)) ∈ f.1.filter (r.graph.m2Keep (r.m2z d)) then
        ksCount v [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] else 0) +
      (if r.m2Ra d ∈ f.1.filter (r.graph.m2Keep (r.m2z d)) then
        ksCount v (intervalItems (r.m2Fz d)) + ksCount v [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] else 0) := by
    intro f hf
    rw [ksCount_m2Entry_flatMap _ _ _ _ _ _ _ _ _ _ _ ((hface f hf).filter _)]
    rw [List.map_append, ksCount_append, List.map_flatMap]
    split
    · rw [List.map_drop]; omega
    · simp [ksCount_nil]
  unfold Record.m2Pre Record.m2OldKept
  rw [ksCount_flatMap_eq_sum, List.map_flatMap, ksCount_flatMap_eq_sum]
  rw [List.map_congr_left e1]
  simp only [List.sum_map_add]
  have hone := filter_mem_length_le r.faces Prod.fst (r.m2Ra d) hI.facesNodup.1
  have hone' := filter_mem_length_le r.faces Prod.fst (r.graph.L (r.graph.R (r.m2z d))) hI.facesNodup.1
  have b1 := flatMap_count_ite_le (ksCount v [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩])
    (fun f : List ℕ × List (List RItem) × ℕ => r.graph.L (r.graph.R (r.m2z d)) ∈ f.1.filter (r.graph.m2Keep (r.m2z d)))
    (fun f => decide (r.graph.L (r.graph.R (r.m2z d)) ∈ f.1))
    (fun f hf => by simpa using (List.mem_filter.mp hf).1) r.faces hone'
  have b2 := flatMap_count_ite_le (ksCount v (intervalItems (r.m2Fz d)) +
      ksCount v [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩])
    (fun f : List ℕ × List (List RItem) × ℕ => r.m2Ra d ∈ f.1.filter (r.graph.m2Keep (r.m2z d)))
    (fun f => decide (r.m2Ra d ∈ f.1))
    (fun f hf => by simpa using (List.mem_filter.mp hf).1) r.faces hone
  omega

end SymPlGH.Paper.Section14Record
