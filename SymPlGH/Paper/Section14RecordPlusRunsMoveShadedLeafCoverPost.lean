module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverPreCover
public import SymPlGH.Paper.Section14RecordMoveShadedLeafFields

/-!
# The trees after the normal forms of the shaded doubled leaf (proof of Lemma 14.23)

After the two normal forms the trees are the trees of the record after the move together with the closed tree of
the leaf in normal form (`Record.sl_post_trees_perm`), and their keys are distinct (`Record.slPost_keys`). So a side of
a record with the crossings and readout leaves of a state equivalent to these trees, at a key of the trees of the
record after the move, is a side of the record after the move (`sideOcc_of_state_sub`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem perm_set_eraseIdx_sl {α : Type} : ∀ (L : List α) (i : ℕ) (a : α), i < L.length →
    (L.set i a).Perm (L.eraseIdx i ++ [a])
  | [], _, _, h => by simp at h
  | x :: L, 0, a, _ => by simpa using (List.perm_append_singleton a L).symm
  | x :: L, i + 1, a, h => by
    simp only [List.set_cons_succ, List.eraseIdx_cons_succ, List.cons_append]
    exact (perm_set_eraseIdx_sl L i a (by simpa using h)).cons x

/-- **A side at a key of the trees of a record, in a record with the crossings and readout leaves of a state**
equivalent to a list of trees with distinct keys that holds the trees of the record, is a side of the record. -/
theorem sideOcc_of_state_sub {R r' : Record} {σ : NState} {L : List (List ℕ × List (List RItem) × ℕ)}
    {ts T : List RTree} (hp : r'.program = R.program) (hcr : ∀ c, c ∈ σ.cross ↔ c ∈ ts.flatMap RTree.crossT)
    (hrd : ∀ c, c ∈ σ.reads ↔ c ∈ ts.flatMap RTree.readoutsKND) (hσ : (σ.cross.map Prod.fst).Nodup)
    (hsub : ts.Perm (r'.trees ++ T)) (hnd : (ts.flatMap RTree.keys).Nodup) {κ : ℕ}
    (hκ : κ ∈ r'.trees.flatMap RTree.keys) {q c : ℕ} {sd : ℕ × Bool}
    (hs : Record.SideOcc Cat (R.withState σ L) q κ c sd) : Record.SideOcc Cat r' q κ c sd := by
  have hnd' : (r'.trees.flatMap RTree.keys ++ T.flatMap RTree.keys).Nodup := by
    rw [← List.flatMap_append]; exact (hsub.flatMap_right _).nodup_iff.mp hnd
  have hT : κ ∉ T.flatMap RTree.keys := fun h' => List.disjoint_of_nodup_append hnd' hκ h'
  have hcross : ∀ x : ℕ × ℕ × Bool, x.1 = κ → (x ∈ σ.cross ↔ x ∈ r'.trees.flatMap RTree.crossT) := by
    intro x hx
    rw [hcr, (hsub.flatMap_right _).mem_iff, List.flatMap_append, List.mem_append]
    refine ⟨fun h' => h'.resolve_right fun h'' => hT ?_, fun h' => .inl h'⟩
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp h''
    exact List.mem_flatMap.mpr ⟨t, ht, hx ▸ RTree.crossT_keys t x hxt⟩
  have hreads : ∀ x : ℕ × ℕ × ℕ, x.1 = κ → (x ∈ σ.reads ↔ x ∈ r'.trees.flatMap RTree.readoutsKND) := by
    intro x hx
    rw [hrd, (hsub.flatMap_right _).mem_iff, List.flatMap_append, List.mem_append]
    refine ⟨fun h' => h'.resolve_right fun h'' => hT ?_, fun h' => .inl h'⟩
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp h''
    exact List.mem_flatMap.mpr ⟨t, ht, hx ▸ RTree.readouts_keys t x hxt⟩
  have hci : ∀ p, (κ, p) ∈ Record.crossingItems (R.withState σ L) → (κ, p) ∈ Record.crossingItems r' := by
    intro p hm
    rw [Record.withState_cross] at hm
    obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
    unfold Record.crossingItems
    rw [← crossT_kn_flat]
    have hx1 : x.1 = κ := congrArg Prod.fst e
    exact List.mem_map.mpr ⟨x, (hcross x hx1).mp hx, e⟩
  have hri : ∀ p dd, (κ, p, dd) ∈ Record.readoutItems (R.withState σ L) → (κ, p, dd) ∈ Record.readoutItems r' := by
    intro p dd hm
    rw [Record.withState_reads] at hm
    exact (hreads _ rfl).mp hm
  have hsd : Record.sideDual (R.withState σ L) κ c = Record.sideDual r' κ c := by
    have hl : (Record.crossingInvs (R.withState σ L)).lookup κ = (Record.crossingInvs r').lookup κ := by
      rw [Record.withState_invs]
      unfold Record.crossingInvs
      rw [← crossT_ki_flat]
      refine (lookup_ki_eq hσ κ (fun x hx => ?_) (fun x hx hx1 => (hcross x hx1).mp hx)).symm
      have hx1 : x.1 ∈ r'.trees.flatMap RTree.keys := by
        obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
        exact List.mem_flatMap.mpr ⟨t, ht, RTree.crossT_keys t x hxt⟩
      rw [hcr, (hsub.flatMap_right _).mem_iff, List.flatMap_append]
      exact List.mem_append_left _ hx
    unfold Record.sideDual; rw [hl]
  obtain ⟨h1, p', h2, h3⟩ := hs
  refine ⟨h1.imp (fun ⟨p, hm, hc⟩ => ⟨p, hci p hm, hc⟩) (fun ⟨p, dd, hm, hc⟩ => ⟨p, dd, hri p dd hm, hc⟩), p',
    h2.imp (hci p') (fun ⟨dd, hm⟩ => ⟨dd, hri p' dd hm⟩), ?_⟩
  have hp' : (R.withState σ L).program = r'.program := hp.symm
  rw [hp', hsd] at h3
  exact h3

namespace Record

variable {r : Record} {d : ℕ} {K : RecordKit} (hI : RunInv K r) (h : SLShape r d)
  (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
include hI h hcnt

/-- **The keys of the trees after the two normal forms are distinct.** -/
theorem slPost_keys : ((r.sbTreesWith d (r.slParts d).nx.1 (r.slParts d).ny.1).flatMap RTree.keys).Nodup := by
  obtain ⟨hold, holt⟩ := sl_old_parts hI h
  obtain ⟨hXn, hXm⟩ := sl_tx_keys hI h hcnt.1
  obtain ⟨hYn, hYm⟩ := sl_ty_keys hI h hcnt.2
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  have hlt' : ∀ κ, κ ∈ (r.sbX d).keys ∨ κ ∈ (r.sbY d).keys ∨ κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∨
      κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) → κ < b := by
    intro κ hκ
    refine holt κ ?_
    simp only [List.mem_append]
    tauto
  have hXlt : ∀ κ ∈ (r.slTx d).keys, κ < F₀ := by
    intro κ hκ
    rcases hXm κ hκ with h' | h' | h' | h'
    · have := hlt' κ (Or.inl h'); omega
    · have := hlt' _ (Or.inl h'.2); omega
    · omega
    · have := hlt' κ (Or.inr (Or.inr (Or.inl h'))); omega
  have hnx : (r.slParts d).nx = (r.slTx d).norm (r.sbS₀ d) := Record.slParts_nx r d
  have hny : (r.slParts d).ny = (r.slTy d).norm (r.slParts d).nx.2.1 := Record.slParts_ny r d
  obtain ⟨nA, cA, hF₁⟩ := RTree.norm_keys _ (r.sbS₀ d) hXn hXlt
  rw [← hnx] at nA cA hF₁
  have hS₀ : (r.sbS₀ d).2 = F₀ := rfl
  rw [hS₀] at cA hF₁
  have hYlt : ∀ κ ∈ (r.slTy d).keys, κ < (r.slParts d).nx.2.1.2 := by
    intro κ hκ
    rcases hYm κ hκ with h' | h' | h' | h'
    · have := hlt' κ (Or.inr (Or.inl h')); omega
    · have := hlt' _ (Or.inr (Or.inl h'.2)); omega
    · omega
    · have := hlt' κ (Or.inr (Or.inr (Or.inr h'))); omega
  obtain ⟨nB, cB, -⟩ := RTree.norm_keys _ (r.slParts d).nx.2.1 hYn hYlt
  rw [← hny] at nB cB
  refine (slTreesWith_keys_perm h _ _).nodup_iff.mpr (keys_assemble (F₁ := (r.slParts d).nx.2.1.2) hold holt
    (by omega) hF₁ nA nB (fun κ hκ => ?_) (fun κ hκ => ?_))
  · rcases cA κ hκ with h' | h'
    · rcases hXm κ h' with h'' | h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr (Or.inl h''))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h'')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  · rcases cB κ hκ with h' | h'
    · rcases hYm κ h' with h'' | h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr (Or.inl h''))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h'')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h'.1)))

end Record

section Post

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The trees after the two normal forms are the trees after the move and the closed tree of the leaf**, away from
the final digon. -/
theorem Record.sl_post_trees_perm {r r' : Record} {d : ℕ} (hS : SLShape r d)
    (h : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false) :
    (r.sbTreesWith d (r.slParts d).nx.1 (r.slParts d).ny.1).Perm (r'.trees ++ [r.slLeafTree d]) := by
  obtain ⟨-, -, -, -, hc⟩ := shadedLeafOp_some ops test scale h
  rcases hc with ⟨hf', -⟩ | ⟨-, hvt, hst⟩
  · rw [hf] at hf'; cases hf'
  have ht : r'.trees = r'.vertexTrees.map Prod.snd ++ r'.stretches.flatMap fun s => s.2.map Prod.snd := rfl
  have hS' : r'.stretches.flatMap (fun s => s.2.map Prod.snd) =
      (r.stretches.filter fun s => ubKeep r.graph d s.1).flatMap fun s => s.2.map Prod.snd := by
    rw [hst]; simp [List.flatMap_map]
  unfold sbTreesWith
  rw [ht, hS']
  suffices hv : (((r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, (r.slParts d).nx.1)).set
      (r.sbParts d).iy ((r.sbParts d).vy.1.1, (r.slParts d).ny.1)).map Prod.snd).Perm
      (r'.vertexTrees.map Prod.snd ++ [r.slLeafTree d]) by
    refine (hv.append_right _).trans ?_
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := [r.slLeafTree d]) (l₂ := (r.stretches.filter fun s => ubKeep r.graph d s.1).flatMap
        fun s => s.2.map Prod.snd)).append_left (r'.vertexTrees.map Prod.snd)
  rw [hvt, List.map_map]
  cases hs : r.graph.slSide d
  · -- the leaf is at `x`
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : (r.sbParts d).ix < ((r.vertexTrees.set (r.sbParts d).iy ((r.sbParts d).vy.1.1, r.slHubTree d))).length := by
      simpa using hS.ix_lt
    have hp := (perm_set_eraseIdx_sl _ _ ((r.sbParts d).vx.1.1, (r.slParts d).nx.1) hlt).map Prod.snd
    have e₁ : r.slHubTree d = (r.slParts d).ny.1 := by unfold Record.slHubTree; rw [hs]; rfl
    have e₂ : r.slLeafTree d = (r.slParts d).nx.1 := by unfold Record.slLeafTree; rw [hs]; rfl
    rw [e₁] at hp ⊢
    rw [e₂, List.set_comm _ _ hS.ix_ne]
    simpa [Function.comp_def] using hp
  · -- the leaf is at `y`
    simp only [↓reduceIte]
    have hlt : (r.sbParts d).iy < ((r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, r.slHubTree d))).length := by
      simpa using hS.iy_lt
    have hp := (perm_set_eraseIdx_sl _ _ ((r.sbParts d).vy.1.1, (r.slParts d).ny.1) hlt).map Prod.snd
    have e₁ : r.slHubTree d = (r.slParts d).nx.1 := by unfold Record.slHubTree; rw [hs]; rfl
    have e₂ : r.slLeafTree d = (r.slParts d).ny.1 := by unfold Record.slLeafTree; rw [hs]; rfl
    rw [e₁] at hp ⊢
    rw [e₂]
    simpa [Function.comp_def] using hp

end Post

end SymPlGH.Paper.Section14Record
