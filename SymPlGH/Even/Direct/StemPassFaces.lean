module

public import SymPlGH.Even.Direct.StemPassWritten

/-!
# The faces after the corner of a black dart passes its interval

Lemmas 14.7 and 14.23 and Theorem 14.10 (the pass puts the interval before the deleted corner,
outside the white disk, and leaves a strip on its stem). The passed leaves leave the face after the corner of `i` (the
face of `pair i`) for the face before it (the face of `rotBefore i`, the face of `pair j` for the dart `j` before `i`):
their renamed old ribbons lie there, with the inner bundle `B` of the strip of the pass; the outer bundle `B'` and the
old ribbons of the leaves before the pass stay on the face after `i`, at the bundling junction (`passCorner_faces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The face assignment after the pass of the corner of `i`**: the outer bundle on the face after `i`, the inner bundle
and the renamed old ribbons of the passed leaves on the face before `i`. -/
def passedFace (M : LiveMap) (rf : ℕ → ℕ) (i B B' : ℕ) (σ : ℕ → ℕ) (fs : List FringeLeaf) (e : ℕ) : ℕ :=
  if e = B' then M.pair i else if e = B ∨ e ∈ (fs.flatMap leafOld).map σ then M.rotBefore i else rf e

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

set_option maxHeartbeats 1600000 in
/-- **The faces after the pass of the corner of a black dart** (Section 14). -/
theorem passCorner_faces (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (rf : ℕ → ℕ) (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (F : StemFaces T M m old stem fringe rf) {i : ℕ} (hi : i ∈ M.blackDarts)
    (hfs : fringe i ≠ []) (σ : ℕ → ℕ) (g B B' e₀ : ℕ)
    (freshNew : ∀ x ∈ ((fringe i).flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst)
    (ndFresh : (((fringe i).flatMap leafOld).map σ ++ [g,B,B']).Nodup)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    let ℓ := legName (M.name i)
    let h := hostName (M.name i)
    let b := hostIn (M.face i)
    let m₁ := T.passOpt m (M.shore i) σ (fringe i) ℓ (hostIn i) b h g B B' e₀
    let m' := m₁.rename (passSwap g ℓ h b)
    StemFaces T M m'
      (old ++ [bundleNode e₀ (m.crossAt (pathCrossings (fringe i))) B' (pathCrossings (fringe i)),
        unbundleNode e₀ (m.crossAt (pathCrossings (fringe i))) B σ (pathCrossings (fringe i))])
      (passedStem stem i g ℓ B B') (passedFringe M hostIn fringe σ i) (passedFace M rf i B B' σ (fringe i)) := by
  intro ℓ h b m₁ m'
  obtain ⟨-, -, cls, -, -, -⟩ := T.passCorner_written M m hostIn legs physical old root stem fringe W hi hfs σ g B B' e₀
    freshNew ndFresh empty helen
  have col := W.coloured
  obtain ⟨ilt, -⟩ := (M.mem_blackDarts i).mp hi
  set rf' := passedFace M rf i B B' σ (fringe i) with hrf'
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  have BNew : B ∉ m.2.1.map Prod.fst := freshNew B (by simp)
  have B'New : B' ∉ m.2.1.map Prod.fst := freshNew B' (by simp)
  have σFresh : ∀ x ∈ ((fringe i).flatMap leafOld).map σ, x ∉ m.2.1.map Prod.fst := fun x hx =>
    freshNew x (List.mem_append_left _ hx)
  have off : ∀ e ∈ m.2.1.map Prod.fst, rf' e = rf e := by
    intro e he
    have e1 : e ≠ B' := fun h' => B'New (h' ▸ he)
    have e2 : ¬(e = B ∨ e ∈ ((fringe i).flatMap leafOld).map σ) := by
      rintro (h' | h')
      · exact BNew (h' ▸ he)
      · exact σFresh e h' he
    simp only [hrf', passedFace, e1, e2, ↓reduceIte]
  have n3 := (List.nodup_append.mp ndFresh).2.1
  have BB' : B ≠ B' := by intro e; rw [e] at n3; simp at n3
  have gB : g ≠ B := by intro e; rw [e] at n3; simp at n3
  have gB' : g ≠ B' := by intro e; rw [e] at n3; simp at n3
  have rB' : rf' B' = M.pair i := by simp [hrf', passedFace]
  have rB : rf' B = M.rotBefore i := by simp [hrf', passedFace, BB']
  have rσ : ∀ x ∈ ((fringe i).flatMap leafOld).map σ, rf' x = M.rotBefore i := by
    intro x hx
    have x1 : x ≠ B' := fun e => (List.nodup_append.mp ndFresh).2.2 x hx B' (by simp) e
    simp [hrf', passedFace, x1, hx]
  have pl := (col.pair_white hi).1
  have bl := (col.rotBefore_white hi).1
  have whiteB := col.rotBefore_white hi
  have whiteP := col.pair_white hi
  obtain ⟨jB, fj⟩ := col.face_prev hi
  have pj : M.pair (M.pair (M.rotBefore i)) = M.rotBefore i := col.pairPair _ bl
  have fine : M.face i ≠ i := face_pred_ne col W.shored ilt
  have ji : M.pair (M.rotBefore i) ≠ i := by
    intro e; apply fine; have := fj; rw [e] at this; exact this
  -- the old ribbons of the passed leaves lie on the face after `i`
  have leafFace : ∀ e ∈ (fringe i).flatMap leafOld, M.SameFace (M.pair i) (rf e) := by
    intro e he
    obtain ⟨f, hf, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨a₁, a₂⟩ := F.leaves i hi f hf
    simp only [leafOld, List.mem_cons, List.mem_flatMap] at he'
    rcases he' with rfl | ⟨l, hl, he''⟩
    · exact a₁
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he''
      rcases he'' with rfl | rfl
      · exact (a₂ l hl).1
      · exact (a₂ l hl).2
  have leafOldM : ∀ e ∈ (fringe i).flatMap leafOld, e ∈ m.2.1.map Prod.fst := fun e he => by
    obtain ⟨f, hf, he'⟩ := List.mem_flatMap.mp he
    exact leafIn i hi f hf e (leafOld_mem_ribbons f e he')
  refine ⟨fun c0 e he hold => ?_, fun v hv p hp p' hp' => ?_, fun k hk f hf => ?_, fun k hk link hl => ?_⟩
  · -- every ribbon of old letters lies on a white face
    rcases cls e he with ⟨em, hw⟩ | ⟨e', he', rfl, -⟩ | ⟨-, hw⟩ | ⟨hB, -⟩
    · rw [off e em]
      refine F.darts c0 e em ?_
      obtain ⟨a, ha, ho⟩ := hold
      exact ⟨a, by rw [← hw]; exact ha, ho⟩
    · rw [rσ _ (List.mem_map_of_mem he')]; exact ⟨List.mem_range.mpr whiteB.1, whiteB.2⟩
    · obtain ⟨a, ha, ho⟩ := hold
      have wl : macroWord m ℓ = [(T.L.strand (M.shore i), false)] := by
        show macroWord m (legName (M.name i)) = _
        rw [← W.ends i hi]; exact (W.chains i hi).1 _ (linkEnd_mem _ _)
      rw [hw, wl, List.mem_singleton] at ha
      rw [ha] at ho
      exact absurd ho (T.strand_notOld _)
    · rcases hB with rfl | rfl
      · rw [rB]; exact ⟨List.mem_range.mpr whiteB.1, whiteB.2⟩
      · rw [rB']; exact ⟨List.mem_range.mpr whiteP.1, whiteP.2⟩
  · -- the ports of an old node lie on one face
    rcases List.mem_append.mp hv with hv | hv
    · have vIn : v ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ hv)
      rw [off _ (W.wf.ports v vIn p hp), off _ (W.wf.ports v vIn p' hp')]
      exact F.olds v hv p hp p' hp'
    · have crossOld : ∀ q ∈ pathCrossings (fringe i), q.1 ∈ (fringe i).flatMap leafOld := fun q hq =>
        (pathCrossings_perm (fringe i)).subset (List.mem_map_of_mem hq)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · have face : ∀ q ∈ (bundleNode e₀ (m.crossAt (pathCrossings (fringe i))) B' (pathCrossings (fringe i))).2,
            M.SameFace (M.pair i) (rf' q.1) := by
          intro q hq
          simp only [bundleNode, List.mem_cons, List.mem_map, List.mem_reverse] at hq
          rcases hq with rfl | ⟨q', hq', rfl⟩
          · rw [rB']; exact M.sameFace_refl _
          · rw [off _ (leafOldM _ (crossOld q' hq'))]; exact leafFace _ (crossOld q' hq')
        exact sameFace_of_anchor col pl (face p hp) (face p' hp')
      · have face : ∀ q ∈ (unbundleNode e₀ (m.crossAt (pathCrossings (fringe i))) B σ (pathCrossings (fringe i))).2,
            rf' q.1 = M.rotBefore i := by
          intro q hq
          simp only [unbundleNode, List.mem_append, List.mem_map, List.mem_singleton] at hq
          rcases hq with ⟨q', hq', rfl⟩ | rfl
          · exact rσ _ (List.mem_map_of_mem (crossOld q' hq'))
          · exact rB
        rw [face p hp, face p' hp']; exact M.sameFace_refl _
  · -- the fringe leaves
    by_cases ki : k = i
    · rw [ki] at hf; simp [passedFringe] at hf
    by_cases kj : k = M.pair (M.rotBefore i)
    · rw [kj] at hf ⊢
      simp only [passedFringe, ji, ↓reduceIte, List.mem_append] at hf
      rcases hf with hf | hf
      · obtain ⟨a₁, a₂⟩ := F.leaves _ jB f hf
        have inputIn : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
        refine ⟨by rw [off _ (leafIn _ jB f hf _ inputIn)]; exact a₁, fun l hl => ?_⟩
        have h₁ : l.1 ∈ leafRibbons f := by
          simp only [leafRibbons, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)))
        have h₂ : l.2.1 ∈ leafRibbons f := by
          simp only [leafRibbons, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)))
        rw [off _ (leafIn _ jB f hf _ h₁), off _ (leafIn _ jB f hf _ h₂)]
        exact a₂ l hl
      · obtain ⟨f₀, hf₀, x, y, rfl, -⟩ := mem_shiftPath _ _ _ f hf
        obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hf₀
        have inσ : ∀ e ∈ leafOld g₀, σ e ∈ ((fringe i).flatMap leafOld).map σ := fun e he =>
          List.mem_map_of_mem (List.mem_flatMap.mpr ⟨g₀, hg₀, he⟩)
        rw [pj]
        refine ⟨by simp only [renameLeaf]; rw [rσ _ (inσ _ List.mem_cons_self)]; exact M.sameFace_refl _,
          fun l hl => ?_⟩
        simp only [renameLeaf, List.mem_map] at hl
        obtain ⟨l₀, hl₀, rfl⟩ := hl
        have y₁ : l₀.1 ∈ leafOld g₀ := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l₀, hl₀, by simp⟩)
        have y₂ : l₀.2.1 ∈ leafOld g₀ := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l₀, hl₀, by simp⟩)
        simp only
        rw [rσ _ (inσ _ y₁), rσ _ (inσ _ y₂)]
        exact ⟨M.sameFace_refl _, M.sameFace_refl _⟩
    · simp only [passedFringe, ki, kj, ↓reduceIte] at hf
      obtain ⟨a₁, a₂⟩ := F.leaves k hk f hf
      have inputIn : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
      refine ⟨by rw [off _ (leafIn k hk f hf _ inputIn)]; exact a₁, fun l hl => ?_⟩
      have h₁ : l.1 ∈ leafRibbons f := by
        simp only [leafRibbons, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)))
      have h₂ : l.2.1 ∈ leafRibbons f := by
        simp only [leafRibbons, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)))
      rw [off _ (leafIn k hk f hf _ h₁), off _ (leafIn k hk f hf _ h₂)]
      exact a₂ l hl
  · -- the strips on the stems
    have viaOld : ∀ k ∈ M.blackDarts, ∀ l ∈ stem k, ∃ w ∈ M.darts, M.rot w = k ∧
        M.SameFace (M.pair k) (rf' (if l.2.2.2 then l.2.1 else l.1)) ∧
        M.SameFace w (rf' (if l.2.2.2 then l.1 else l.2.1)) := by
      intro k hk l hl'
      have o₁ := off _ (stem_in k hk _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨l, hl', (by simp : l.1 ∈ [l.1, l.2.1])⟩)))
      have o₂ := off _ (stem_in k hk _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨l, hl', (by simp : l.2.1 ∈ [l.1, l.2.1])⟩)))
      obtain ⟨w, wD, rw', a, b'⟩ := F.stems k hk l hl'
      refine ⟨w, wD, rw', ?_, ?_⟩
      · cases hfr : l.2.2.2
        · simp only [hfr, Bool.false_eq_true, ↓reduceIte] at a ⊢; rw [o₁]; exact a
        · simp only [hfr, ↓reduceIte] at a ⊢; rw [o₂]; exact a
      · cases hfr : l.2.2.2
        · simp only [hfr, Bool.false_eq_true, ↓reduceIte] at b' ⊢; rw [o₂]; exact b'
        · simp only [hfr, ↓reduceIte] at b' ⊢; rw [o₁]; exact b'
    by_cases ki : k = i
    · rw [ki] at hl ⊢
      simp only [passedStem, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with hl | rfl
      · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
        obtain ⟨w, wD, rw', a, b'⟩ := viaOld i hi l₀ hl₀
        have y₁m := stem_in i hi _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨l₀, hl₀, (by simp : l₀.1 ∈ [l₀.1, l₀.2.1])⟩))
        have y₂m := stem_in i hi _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨l₀, hl₀, (by simp : l₀.2.1 ∈ [l₀.1, l₀.2.1])⟩))
        -- the exchange fixes the `Y` ribbons
        have s₁ : Equiv.swap g ℓ l₀.1 = l₀.1 := by
          refine Equiv.swap_apply_of_ne_of_ne (fun e => freshNew g (by simp) (e ▸ y₁m)) (fun e => ?_)
          have := (W.innerLegs_apart hi).2.1
          refine this ℓ (by have := linkEnd_mem (root i) (stem i); rw [W.ends i hi] at this; exact this)
            (e ▸ List.mem_flatMap.mpr ⟨l₀, hl₀, (by simp : l₀.1 ∈ [l₀.1, l₀.2.1])⟩)
        have s₂ : Equiv.swap g ℓ l₀.2.1 = l₀.2.1 := by
          refine Equiv.swap_apply_of_ne_of_ne (fun e => freshNew g (by simp) (e ▸ y₂m)) (fun e => ?_)
          have := (W.innerLegs_apart hi).2.1
          refine this ℓ (by have := linkEnd_mem (root i) (stem i); rw [W.ends i hi] at this; exact this)
            (e ▸ List.mem_flatMap.mpr ⟨l₀, hl₀, (by simp : l₀.2.1 ∈ [l₀.1, l₀.2.1])⟩)
        refine ⟨w, wD, rw', ?_, ?_⟩ <;> simp only [renameLink, s₁, s₂] <;> assumption
      · obtain ⟨lt, r⟩ := col.rot_rotBefore i ilt
        refine ⟨M.rotBefore i, List.mem_range.mpr lt, r, ?_, ?_⟩
        · show M.SameFace (M.pair i) (rf' (Equiv.swap g ℓ B'))
          have : Equiv.swap g ℓ B' = B' := Equiv.swap_apply_of_ne_of_ne (Ne.symm gB')
            (fun e => B'New (e ▸ (W.names_of_black T hi).1))
          rw [this, rB']; exact M.sameFace_refl _
        · show M.SameFace (M.rotBefore i) (rf' (Equiv.swap g ℓ B))
          have : Equiv.swap g ℓ B = B := Equiv.swap_apply_of_ne_of_ne (Ne.symm gB)
            (fun e => BNew (e ▸ (W.names_of_black T hi).1))
          rw [this, rB]; exact M.sameFace_refl _
    · simp only [passedStem, ki, ↓reduceIte] at hl
      exact viaOld k hk link hl

end ReplayTable

end SymPlGH.Record.Direct
