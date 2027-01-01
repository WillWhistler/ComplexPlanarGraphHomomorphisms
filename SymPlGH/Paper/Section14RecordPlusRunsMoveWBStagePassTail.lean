module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassRow

/-!
# The pass of a deleted corner by a new crossing: crossings and passages (Theorem 14.10, `Clearing`)

When no crossing lies directly above the corner leaf of `k`, the pass puts a new crossing `K₀` by the node `Y` of the
string of the moved stretch above it, by the inverse passage. The crossings of the record after the pass are those
before with `(K₀, Y)` (`passRec_cross_fresh`), its passages those before with `(K₀, true)` (`passRec_invs_perm`), and
its readout leaves those before (`passRec_reads_fresh`). Two lists with distinct keys and the same entries at a key look
it up alike (`lookup_eq_of_mem_iff_keys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## A crossing above a corner leaf: crossings, passages and readout leaves -/

section Subst

variable (cn κ p' : ℕ)

mutual
theorem RTree.substCorner_crossingsKN : ∀ t : RTree, (RTree.substCorner cn (passX cn κ p') t).crossingsKN.Perm
    (t.crossingsKN ++ List.replicate (t.cornerNames.count cn) (κ, p'))
  | .equality cs => by
    simp only [RTree.substCorner, RTree.crossingsKN, RTree.cornerNames]; exact RForest.substCorner_crossingsKN cs
  | .crossing key p inv c => by
    simp only [RTree.substCorner, RTree.crossingsKN, RTree.cornerNames, List.cons_append]
    exact (RTree.substCorner_crossingsKN c).cons _
  | .readout _ _ _ _ => by simp [RTree.substCorner, RTree.crossingsKN, RTree.cornerNames]
  | .corner c => by
    simp only [RTree.substCorner]
    split
    · subst c; simp [RTree.crossingsKN, RTree.cornerNames]
    · next h => simp [RTree.crossingsKN, RTree.cornerNames, List.count_singleton, h]
theorem RForest.substCorner_crossingsKN : ∀ cs : RForest, (RForest.substCorner cn (passX cn κ p') cs).crossingsKN.Perm
    (cs.crossingsKN ++ List.replicate (cs.cornerNames.count cn) (κ, p'))
  | .nil => by simp [RForest.substCorner, RForest.crossingsKN, RForest.cornerNames]
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.crossingsKN, RForest.cornerNames, List.count_append,
      List.replicate_add]
    refine ((RTree.substCorner_crossingsKN t).append (RForest.substCorner_crossingsKN rest)).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
end

mutual
theorem RTree.substCorner_crossingsKI : ∀ t : RTree, (RTree.substCorner cn (passX cn κ p') t).crossingsKI.Perm
    (t.crossingsKI ++ List.replicate (t.cornerNames.count cn) (κ, true))
  | .equality cs => by
    simp only [RTree.substCorner, RTree.crossingsKI, RTree.cornerNames]; exact RForest.substCorner_crossingsKI cs
  | .crossing key p inv c => by
    simp only [RTree.substCorner, RTree.crossingsKI, RTree.cornerNames, List.cons_append]
    exact (RTree.substCorner_crossingsKI c).cons _
  | .readout _ _ _ _ => by simp [RTree.substCorner, RTree.crossingsKI, RTree.cornerNames]
  | .corner c => by
    simp only [RTree.substCorner]
    split
    · subst c; simp [RTree.crossingsKI, RTree.cornerNames]
    · next h => simp [RTree.crossingsKI, RTree.cornerNames, List.count_singleton, h]
theorem RForest.substCorner_crossingsKI : ∀ cs : RForest, (RForest.substCorner cn (passX cn κ p') cs).crossingsKI.Perm
    (cs.crossingsKI ++ List.replicate (cs.cornerNames.count cn) (κ, true))
  | .nil => by simp [RForest.substCorner, RForest.crossingsKI, RForest.cornerNames]
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.crossingsKI, RForest.cornerNames, List.count_append,
      List.replicate_add]
    refine ((RTree.substCorner_crossingsKI t).append (RForest.substCorner_crossingsKI rest)).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
end

mutual
theorem RTree.substCorner_readoutsKND : ∀ t : RTree,
    (RTree.substCorner cn (passX cn κ p') t).readoutsKND = t.readoutsKND
  | .equality cs => by
    simp only [RTree.substCorner, RTree.readoutsKND]; exact RForest.substCorner_readoutsKND cs
  | .crossing key p inv c => by
    simp only [RTree.substCorner, RTree.readoutsKND]; exact RTree.substCorner_readoutsKND c
  | .readout _ _ _ _ => rfl
  | .corner c => by simp only [RTree.substCorner]; split <;> rfl
theorem RForest.substCorner_readoutsKND : ∀ cs : RForest,
    (RForest.substCorner cn (passX cn κ p') cs).readoutsKND = cs.readoutsKND
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.readoutsKND]
    rw [RTree.substCorner_readoutsKND t, RForest.substCorner_readoutsKND rest]
end

mutual
theorem RTree.crossingsKI_map_fst : ∀ t : RTree, t.crossingsKI.map Prod.fst = t.crossingsKN.map Prod.fst
  | .equality cs => by simp only [RTree.crossingsKI, RTree.crossingsKN]; exact RForest.crossingsKI_map_fst cs
  | .crossing key p inv c => by
    simp only [RTree.crossingsKI, RTree.crossingsKN, List.map_cons]; rw [RTree.crossingsKI_map_fst c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.crossingsKI_map_fst : ∀ cs : RForest, cs.crossingsKI.map Prod.fst = cs.crossingsKN.map Prod.fst
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.crossingsKI, RForest.crossingsKN, List.map_append]
    rw [RTree.crossingsKI_map_fst t, RForest.crossingsKI_map_fst rest]
end

end Subst

theorem substCorner_list_crossingsKN (cn κ p' : ℕ) : ∀ ts : List RTree,
    ((ts.map (RTree.substCorner cn (passX cn κ p'))).flatMap RTree.crossingsKN).Perm
      (ts.flatMap RTree.crossingsKN ++ List.replicate (cornerCount cn ts) (κ, p'))
  | [] => by simp [cornerCount]
  | t :: ts => by
    simp only [List.map_cons, List.flatMap_cons, cornerCount, List.count_append]
    refine ((RTree.substCorner_crossingsKN cn κ p' t).append (substCorner_list_crossingsKN cn κ p' ts)).trans ?_
    rw [List.replicate_add]
    simp only [List.append_assoc, cornerCount]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

theorem substCorner_list_crossingsKI (cn κ p' : ℕ) : ∀ ts : List RTree,
    ((ts.map (RTree.substCorner cn (passX cn κ p'))).flatMap RTree.crossingsKI).Perm
      (ts.flatMap RTree.crossingsKI ++ List.replicate (cornerCount cn ts) (κ, true))
  | [] => by simp [cornerCount]
  | t :: ts => by
    simp only [List.map_cons, List.flatMap_cons, cornerCount, List.count_append]
    refine ((RTree.substCorner_crossingsKI cn κ p' t).append (substCorner_list_crossingsKI cn κ p' ts)).trans ?_
    rw [List.replicate_add]
    simp only [List.append_assoc, cornerCount]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-! ## Looking up a key -/

theorem mem_of_lookup_eq_keys {β : Type} : ∀ {l : List (ℕ × β)} {κ : ℕ} {b : β}, l.lookup κ = some b → (κ, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (j, c) :: l, κ, b, h => by
    by_cases hj : κ = j
    · subst hj; simp [List.lookup] at h; subst h; exact List.mem_cons_self
    · have h1 : (κ == j) = false := by simpa using hj
      simp only [List.lookup, h1] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_keys h)

/-- **Two lists with distinct keys and the same entries at the key `κ` look `κ` up alike.** -/
theorem lookup_eq_of_mem_iff_keys {β : Type} {l l' : List (ℕ × β)} (hl : (l.map Prod.fst).Nodup)
    (hl' : (l'.map Prod.fst).Nodup) {κ : ℕ} (h : ∀ b, (κ, b) ∈ l ↔ (κ, b) ∈ l') : l.lookup κ = l'.lookup κ := by
  cases h1 : l.lookup κ with
  | some b => exact (lookup_of_mem_nodup hl' ((h b).mp (mem_of_lookup_eq_keys h1))).symm
  | none =>
    cases h2 : l'.lookup κ with
    | none => rfl
    | some b =>
      have := lookup_of_mem_nodup hl ((h b).mpr (mem_of_lookup_eq_keys h2))
      rw [h1] at this; cases this

section Pass

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-! ## The crossings after a pass by a new crossing -/

theorem passRec_cross_fresh (hS : StageInv K letters r) (hs : PassSpot r k) (hf : r.passFresh k = true) (x : ℕ × ℕ) :
    x ∈ Record.crossingItems (r.passRec k) ↔ x ∈ Record.crossingItems r ∨ x = (r.passKey k, r.passNode k) := by
  unfold Record.crossingItems
  have hp := ((passRec_trees_perm hS hs).flatMap_right RTree.crossingsKN).mem_iff (a := x)
  rw [hp, List.flatMap_append]
  have e : (r.vertexTrees.map Prod.snd).map (r.passTree k) =
      (r.vertexTrees.map Prod.snd).map (RTree.substCorner (r.passCn k) (passX (r.passCn k) (r.passKey k) (r.passNode k))) :=
    List.map_congr_left fun t _ => passTree_true hf t
  rw [e, List.mem_append, (substCorner_list_crossingsKN _ _ _ _).mem_iff, passCount_fresh hS hs hf,
    Record.trees_split, List.flatMap_append]
  simp only [List.replicate_one, List.mem_append, List.mem_singleton]
  tauto

theorem passRec_invs_perm (hS : StageInv K letters r) (hs : PassSpot r k) (hf : r.passFresh k = true) :
    (Record.crossingInvs (r.passRec k)).Perm
      ((r.vertexTrees.map Prod.snd).flatMap RTree.crossingsKI ++ (r.passKey k, true) ::
        r.stretchTrees.flatMap RTree.crossingsKI) := by
  unfold Record.crossingInvs
  refine ((passRec_trees_perm hS hs).flatMap_right RTree.crossingsKI).trans ?_
  rw [List.flatMap_append]
  have e : (r.vertexTrees.map Prod.snd).map (r.passTree k) =
      (r.vertexTrees.map Prod.snd).map (RTree.substCorner (r.passCn k) (passX (r.passCn k) (r.passKey k) (r.passNode k))) :=
    List.map_congr_left fun t _ => passTree_true hf t
  rw [e]
  refine ((substCorner_list_crossingsKI _ _ _ _).append_right _).trans ?_
  rw [passCount_fresh hS hs hf]
  simp

theorem passRec_reads_fresh (hS : StageInv K letters r) (hs : PassSpot r k) (hf : r.passFresh k = true) (x : ℕ × ℕ × ℕ) :
    x ∈ Record.readoutItems (r.passRec k) ↔ x ∈ Record.readoutItems r := by
  unfold Record.readoutItems
  rw [((passRec_trees_perm hS hs).flatMap_right RTree.readoutsKND).mem_iff, List.flatMap_append]
  have e : (r.vertexTrees.map Prod.snd).map (r.passTree k) =
      (r.vertexTrees.map Prod.snd).map (RTree.substCorner (r.passCn k) (passX (r.passCn k) (r.passKey k) (r.passNode k))) :=
    List.map_congr_left fun t _ => passTree_true hf t
  rw [e, List.flatMap_map]
  simp only [RTree.substCorner_readoutsKND]
  rw [Record.trees_split, List.flatMap_append]

end Pass

end SymPlGH.Paper.Section14Record
