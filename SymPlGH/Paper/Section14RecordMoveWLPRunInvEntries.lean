module

public import SymPlGH.Paper.Section14RecordMoveWLPRunInvItems
public import SymPlGH.Paper.Section14RecordMoveWLPFringes

/-!
# The entries after the move at an unshaded doubled leaf start with their stretches (proof of Lemma 14.23)

After the move of Lemma 14.11 on records (`wlpStep`), the entry of a surviving dart starts with the items of the
stretch on its edge (`Record.EntriesStart`): the edge of a surviving dart of a face other than the bigon survives,
with its stretch (`leafStretches_lookup`); the far side of `U` dropped from the face beyond is no item of a stretch,
whose trees are not the tree of the hub; and the entry of `P_z` starts with the items of the stretch on the edge before
`P_z`, then those of the hanging trees of the leaf, which now end that stretch (`wlpStep_entriesStart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {lk : LeafEmission} {r r' : Record} {d : ℕ} {K : RecordKit} {letters : List ℕ}
  {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt letters bank Gen}

theorem lookup_none_of_not_key {β : Type} {k : ℕ} : ∀ {l : List (ℕ × β)}, (∀ s ∈ l, s.1 ≠ k) → l.lookup k = none
  | [], _ => rfl
  | (a, b) :: l, h => by
    rw [lookup_cons_ne _ (Ne.symm (h (a, b) List.mem_cons_self))]
    exact lookup_none_of_not_key fun s hs => h s (List.mem_cons_of_mem _ hs)

mutual
theorem RTree.key_mem_of_ritems : ∀ (t : RTree) (it : RItem), it ∈ t.ritems → it.key ∈ t.keys
  | .equality cs, it, h => RForest.key_mem_of_ritems cs it h
  | .crossing key p inv c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    simp only [RTree.keys, List.mem_cons]
    rcases h with rfl | h | rfl
    · exact Or.inl rfl
    · exact Or.inr (RTree.key_mem_of_ritems c it h)
    · exact Or.inl rfl
  | .readout key k p dd, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp [RTree.keys]
  | .corner _, it, h => by simp [RTree.ritems] at h

theorem RForest.key_mem_of_ritems : ∀ (cs : RForest) (it : RItem), it ∈ cs.ritems → it.key ∈ cs.keys
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    simp only [RForest.keys, List.mem_append]
    rcases h with h | h
    · exact Or.inl (RTree.key_mem_of_ritems t it h)
    · exact Or.inr (RForest.key_mem_of_ritems rest it h)
end

/-- **No item of a stretch is a side of `U`**: the trees of the stretches are not the tree of the hub. -/
theorem stretchItems_not_U (hI : StageInv K letters r) {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (i : ℕ) :
    ∀ it ∈ r.stretchItems i, ∀ k p inv, U = some (k, p, inv) → it.key ≠ k := by
  intro it hit k p inv hU hk
  unfold Record.stretchItems at hit
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
  have hkt := RTree.key_mem_of_ritems _ _ hit
  have hst : t ∈ r.stretchAt i := ht
  have hkhub : k ∈ (r.vertexTreeAt (r.graph.leafR₂ d)).keys := by
    rw [(leafHub_rest hs).1, hU]; simp [leafUKey]
  have hnd := hI.keysNodup
  rw [show r.rtrees = r.vertexTrees.map Prod.snd ++ r.stretches.flatMap (fun s => s.2.map Prod.snd) from rfl,
    List.flatMap_append, List.nodup_append] at hnd
  refine hnd.2.2 k (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (hub_mem_trees hs), hkhub⟩) k ?_ rfl
  refine List.mem_flatMap.mpr ⟨t.2, ?_, hk ▸ hkt⟩
  exact List.mem_flatMap.mpr ⟨_, r.mem_stretchAt hst, List.mem_map_of_mem hst⟩

theorem dropSide_append (U : Option (ℕ × ℕ × Bool)) (b : Bool) (l₁ l₂ : List RItem) :
    dropSide U b (l₁ ++ l₂) = dropSide U b l₁ ++ dropSide U b l₂ := by
  rcases U with _ | ⟨k, p, inv⟩
  · rfl
  · simp [dropSide, List.filter_append]

theorem dropSide_of_not_key (U : Option (ℕ × ℕ × Bool)) (b : Bool) (l : List RItem)
    (h : ∀ it ∈ l, ∀ k p inv, U = some (k, p, inv) → it.key ≠ k) : dropSide U b l = l := by
  rcases U with _ | ⟨k, p, inv⟩
  · rfl
  · simp only [dropSide]
    refine List.filter_eq_self.mpr fun it hit => ?_
    simp [isSide, h it hit k p inv rfl]

/-- An entry that starts with the items of a stretch keeps them first when the sides of `U` are dropped. -/
theorem prefix_dropSide (hI : StageInv K letters r) {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (i : ℕ) {e : List RItem}
    (he : r.stretchItems i <+: e) : r.stretchItems i <+: dropSide U true e := by
  obtain ⟨t, rfl⟩ := he
  rw [dropSide_append, dropSide_of_not_key U true _ (stretchItems_not_U hI hs i)]
  exact List.prefix_append _ _

/-- The pairing of the darts maps a surviving dart to a surviving dart. -/
theorem leafKeep_R_of_keep {c : DartCode} (hc : c.FromMap) {d j : ℕ} (hd : d < c.count) (hj : j < c.count)
    (hk : c.leafKeep d j = true) : c.leafKeep d (c.R j) = true := by
  simp only [DartCode.leafKeep, DartCode.leafGone, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff,
    decide_eq_false_iff_not] at hk ⊢
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hk
  have hLd := hc.L_lt d hd
  refine ⟨⟨⟨fun e => h₃ ?_, fun e => h₄ ?_⟩, fun e => h₁ ?_⟩, fun e => h₂ ?_⟩
  · rw [← hc.RR j hj, e]
  · rw [← hc.RR j hj, e]
  · rw [← hc.RR j hj, e, hc.RR d hd]
  · rw [← hc.RR j hj, e, hc.RR _ hLd]

/-- The edge of a surviving dart after the move. -/
theorem wlpStep_right (h : wlpStep ops lk r d = some r') {j : ℕ} (hj : j < r.graph.count)
    (hk : r.graph.leafKeep d j = true) :
    r'.graph.right.getD (r.graph.leafRank d j) 0 = r.graph.leafRank d (r.graph.R j) := by
  rw [(wlpStep_eq h).1]
  exact (DartCode.restrict_getD r.graph (r.graph.leafKeep d) (r.graph.leafLeft d) r.graph.R hj hk).2.1

/-- The stretch after the move on the edge of a surviving dart. -/
theorem wlpStep_stretchItems (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hc : r.graph.FromMap)
    (hd : d < r.graph.count) (hshk : r.graph.shadedAt (r.graph.R (r.graph.leafKi d)) = true)
    {j : ℕ} (hj : j < r.graph.count) (hk : r.graph.leafKeep d j = true) :
    r'.stretchItems (r'.graph.right.getD (r.graph.leafRank d j) 0) =
      if j = r.graph.leafKi d then r.stretchItems (r.graph.R j) ++ (r.leafInterval d).flatMap (fun t => t.2.ritems)
      else r.stretchItems (r.graph.R j) := by
  obtain ⟨U, cz, th, -, -, -, hst, -⟩ := wlpStep_parts h
  rw [wlpStep_right h hj hk]
  unfold Record.stretchItems
  cases hshj : r.graph.shadedAt (r.graph.R j) with
  | false =>
    rw [hst, leafStretches_lookup_unshaded r d (leafKeep_R_of_keep hc hd hj hk) hshj]
    simp only [List.flatMap_nil]
    have e : j ≠ r.graph.leafKi d := by rintro rfl; rw [hshk] at hshj; cases hshj
    rw [ite_eq_right_of_eq_false _ _ (eq_false e)]
    rw [lookup_none_of_not_key fun s hs e' => by
      have h1 : r.graph.shadedAt s.1 = true := hI.stretchesShaded s hs
      rw [e', hshj] at h1; cases h1]
    rfl
  | true =>
    rw [hst, leafStretches_lookup r d (hc.R_lt j hj) (leafKeep_R_of_keep hc hd hj hk) hshj]
    by_cases e : j = r.graph.leafKi d
    · subst e
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl), List.flatMap_append]
      rfl
    · have : r.graph.R j ≠ r.graph.R (r.graph.leafKi d) := fun e' =>
        e (hc.R_inj hj (DartCode.leafKi_lt hc hd) e')
      rw [ite_eq_right_of_eq_false _ _ (eq_false this), ite_eq_right_of_eq_false _ _ (eq_false e)]
      rfl

/-- **The entries after the move start with the items of their stretches.** -/
theorem wlpStep_entriesStart (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hT : LeafTrees r d)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U)
    (hkeep : ∀ f ∈ r.faces, d ∉ f.1 → ∀ i ∈ f.1, r.graph.leafKeep d i = true) : r'.EntriesStart := by
  obtain ⟨U', cz', th', c, hs', hf⟩ := wlpStep_faces_eq h
  rw [hs] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, -, -⟩ := hs'
  have hc := hT.fromMap
  have hd := hT.dart
  intro f hfm a ha
  rw [hf, List.mem_filterMap] at hfm
  obtain ⟨f₀, hf₀, e⟩ := hfm
  by_cases hdf : d ∈ f₀.1
  · simp [hdf] at e
  have hlen := hI.facesNodup.2.2 f₀ hf₀
  have hlt : ∀ j ∈ f₀.1, j < r.graph.count := hI.facesNodup.2.1 f₀ hf₀
  have hkp : ∀ j ∈ f₀.1, r.graph.leafKeep d j = true := hkeep f₀ hf₀ hdf
  by_cases hkf : r.graph.leafKi d ∈ f₀.1
  · simp only [hdf, hkf, ite_true, ite_false, Option.some.injEq] at e
    subst e
    -- the face beyond
    have hY : f₀ = r.faceWith (r.graph.leafKi d) := by
      have := filter_faces_eq Prod.fst r.faces _ _ hI.facesNodup.1 hF.beyond.1 hF.beyond.2.1
      have h2 := filter_faces_eq Prod.fst r.faces _ _ hI.facesNodup.1 hf₀ hkf
      rw [this] at h2; simp only [List.cons.injEq] at h2; exact h2.1.symm
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ha
    simp only [List.getElem_zip, List.getElem_map]
    have hn' : n < ((f₀.1.map (r.graph.leafRank d)).zip (r.leafEntries lk d U f₀)).length := hn
    rw [List.length_zip, List.length_map, Record.leafEntries, List.length_modify, List.length_map] at hn'
    have hn₁ : n < f₀.1.length := by omega
    have hjm : f₀.1[n] ∈ f₀.1 := List.getElem_mem hn₁
    have hold := hI.entriesStart f₀ hf₀ (f₀.1[n], f₀.2.1[n])
      (List.mem_iff_getElem.mpr ⟨n, by simp; omega, by simp⟩)
    replace hold : r.stretchItems (r.graph.R f₀.1[n]) <+: f₀.2.1[n] := hold
    rw [wlpStep_stretchItems hI h hc hd hT.keepBefore.2 (hlt _ hjm) (hkp _ hjm)]
    unfold Record.leafEntries
    rw [List.getElem_modify]
    have hnd₁ : f₀.1.Nodup := by
      obtain ⟨l₁, l₂, e₁⟩ := List.append_of_mem hf₀
      have := hI.facesNodup.1
      rw [e₁, List.flatMap_append, List.flatMap_cons] at this
      exact this.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
    by_cases hki : f₀.1[n] = r.graph.leafKi d
    · have hidx : r.leafIdx d = n := by
        show (r.faceWith (r.graph.leafKi d)).1.idxOf (r.graph.leafKi d) = n
        rw [← hY, ← hki]; exact hnd₁.idxOf_getElem n hn₁
      rw [ite_eq_left_of_eq_true _ _ (eq_true hki), ite_eq_left_of_eq_true _ _ (eq_true hidx)]
      simp only [List.getElem_map]
      have hp := prefix_dropSide hI hs _ hold
      obtain ⟨t, ht⟩ := hp
      have hmF : r.leafMF d = (r.stretchItems (r.graph.R f₀.1[n])).length := by rw [hki]
      rw [← ht, hmF, List.take_left, List.drop_left]
      unfold Record.leafNew
      exact ⟨readoutItems (r.leafReadout lk d) ++ t, by simp [List.append_assoc]⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hki)]
      have hidx : ¬ r.leafIdx d = n := by
        intro hi
        apply hki
        have hi' : f₀.1.idxOf (r.graph.leafKi d) = n := by rw [hY]; exact hi
        subst hi'
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hkf)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hidx), List.getElem_map]
      exact prefix_dropSide hI hs _ hold
  · simp only [hdf, hkf, ite_false, Option.some.injEq] at e
    subst e
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ha
    simp only [List.getElem_zip, List.getElem_map]
    have hn' : n < ((f₀.1.map (r.graph.leafRank d)).zip f₀.2.1).length := hn
    rw [List.length_zip, List.length_map] at hn'
    have hn₁ : n < f₀.1.length := by omega
    have hjm : f₀.1[n] ∈ f₀.1 := List.getElem_mem hn₁
    have hold := hI.entriesStart f₀ hf₀ (f₀.1[n], f₀.2.1[n])
      (List.mem_iff_getElem.mpr ⟨n, by simp; omega, by simp⟩)
    replace hold : r.stretchItems (r.graph.R f₀.1[n]) <+: f₀.2.1[n] := hold
    rw [wlpStep_stretchItems hI h hc hd hT.keepBefore.2 (hlt _ hjm) (hkp _ hjm),
      ite_eq_right_of_eq_false _ _ (eq_false fun (e : f₀.1[n] = r.graph.leafKi d) => hkf (e ▸ hjm))]
    exact hold

end SymPlGH.Paper.Section14Record
