module

public import SymPlGH.Even.Direct.White.WhitePetalCutFaces

/-!
# The face clauses after the move of a white petal

See Section 14. Through the face assignment after the
move (`tag4FaceAfter`): a fringe leaf after the move lies on the face of the mate of its dart, the shifted passed leaves
on the face before `pair d` and the decoder of a gathered vacuum read on the born wire there too (`tag4_faceLeaves`);
a strip on a stem after the move reads its outer ribbon on the face of the mate of its dart and writes its inner ribbon
on the face before it (`tag4_faceStems`). The ports of the interior of the petal lie on the petal before the cut: every
one is joined to the loop ribbon `u` through the interior, whose nodes have their ports on one face
(`tag4Interior_petal`). So after the move the old nodes have their ports on one face: the renamed old nodes and the
junctions off the interior keep their faces, and the interior read through the outer ribbon `vo` of the loop strip, or
the owner of the gathered interior reading the born wire, lie on the face before `pair d` (`tag4_faceOlds`,
`tag4_faceInterior`, `tag4_faceOwner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

section Clauses

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M M' : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf}

/-- A black dart after the cut is read from a black dart before it. -/
theorem whitePetal_src_black {d : ℕ} (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d))
    (fun o => M.vertexSplice d (M.rot o)) M.pair) {i : ℕ} (hi : i ∈ M'.blackDarts) :
    (dartCrosswalk M.count (M.vertexErased d)).getD i 0 ∈ M.blackDarts := by
  obtain ⟨ilt,ib⟩ := (M'.mem_blackDarts i).mp hi
  obtain ⟨olt,-⟩ := mem_dartCrosswalk.mp (step.getD_mem i ilt)
  exact (M.mem_blackDarts _).mpr ⟨olt,by rw [← step.black i ilt]; exact ib⟩

/-- The ribbons of the fringe leaves after the move, besides those of `ext`, are below the base or renamed at the step
`0` of the sweep. -/
theorem fringe4_ribbons (W : WrittenData T M m hostIn legs physical old root stem fringe) {d base : ℕ}
    (hb : ∀ e ∈ m.2.1.map Prod.fst, e < base) {k : ℕ} (oB : srcA M d k ∈ M.blackDarts) :
    ∀ f ∈ fringe4 M hostIn stem fringe d base [] k,
      f.input ≠ sweepName base 6 0 ∧ ∀ link ∈ f.links, link.1 ≠ sweepName base 6 0 ∧ link.2.1 ≠ sweepName base 6 0 := by
  have low : ∀ x, x < base → x ≠ sweepName base 6 0 := fun x hx h => by
    have := sweepName_ge base 6 0; omega
  have σ6 : ∀ x, tag4Rename M fringe d base x ≠ sweepName base 6 0 := fun x h => by
    unfold tag4Rename at h
    have := (sweepName_injective base h).1; omega
  intro f hf
  unfold fringe4 at hf
  rcases List.mem_append.mp hf with hf | hf
  · have inR : ∀ x ∈ leafRibbons f, x ≠ sweepName base 6 0 := fun x hx =>
      low x (hb x ((W.stem_in oB).2 f hf x hx))
    refine ⟨inR _ (List.mem_cons_of_mem _ List.mem_cons_self),fun l hl => ⟨inR _ ?_,inR _ ?_⟩⟩ <;>
      simp only [leafRibbons,List.mem_cons,List.mem_append,List.mem_flatMap] <;>
      exact Or.inr (Or.inr (Or.inr ⟨l,hl,by simp⟩))
  · split_ifs at hf with fo
    · rw [List.append_nil] at hf
      unfold shifted4 at hf
      split_ifs at hf with hfs
      · exact absurd hf List.not_mem_nil
      · obtain ⟨f₀,hf₀,x,y,rfl,-⟩ := mem_shiftPath _ _ _ f hf
        obtain ⟨g₀,-,rfl⟩ := List.mem_map.mp hf₀
        refine ⟨σ6 _,fun l hl => ?_⟩
        simp only [renameLeaf,List.mem_map] at hl
        obtain ⟨l₀,-,rfl⟩ := hl
        exact ⟨σ6 _,σ6 _⟩
    · exact absurd hf List.not_mem_nil

/-- The ribbons of the strips on the stems after the move are below the base or named at the step `2` of the sweep. -/
theorem stem4_ribbons (W : WrittenData T M m hostIn legs physical old root stem fringe) {d base : ℕ}
    (hb : ∀ e ∈ m.2.1.map Prod.fst, e < base) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (vb : M.vertex (M.face (M.rot d)) = M.vertex (M.pair d)) {k : ℕ} (oB : srcA M d k ∈ M.blackDarts) :
    ∀ link ∈ stem4 M legs root stem d base k, link.1 ≠ sweepName base 6 0 ∧ link.2.1 ≠ sweepName base 6 0 := by
  have low : ∀ x, x < base → x ≠ sweepName base 6 0 := fun x hx h => by
    have := sweepName_ge base 6 0; omega
  have two : ∀ x, (∃ j, x = sweepName base 2 j) → x ≠ sweepName base 6 0 := fun x ⟨j,e⟩ h => by
    rw [e] at h
    have := (sweepName_injective base h).1; omega
  have old : ∀ link ∈ stem (srcA M d k), link.1 ≠ sweepName base 6 0 ∧ link.2.1 ≠ sweepName base 6 0 :=
    fun l hl => ⟨low _ (hb _ ((W.stem_in oB).1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)))),
      low _ (hb _ ((W.stem_in oB).1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))))⟩
  intro link hl
  unfold stem4 at hl
  split_ifs at hl with h₀ hX
  · exact absurd hl List.not_mem_nil
  · rcases List.mem_append.mp hl with hl | hl
    · have kD : srcA M d k ∈ ds := (dsMem _).mpr ⟨oB,hX.1.trans vb.symm,h₀⟩
      have hr : root (srcA M d k) ∈ (revChain (tag4Chain M legs root d base)).map (·.1) := by
        rw [revChain_fst,cB.tsOthers,List.mem_reverse]; exact List.mem_map_of_mem kD
      obtain ⟨l,hlk,-,-,l₁,l₂,-,-⟩ := clearLinks_lookup (sweepName base 2 0)
        (revChain (tag4Chain M legs root d base)) (root (srcA M d k)) hr
      rw [hlk,Option.toList_some,List.mem_singleton] at hl
      subst hl
      rw [revChain_out] at l₁ l₂
      exact ⟨two _ (clearChain_wiresNamed base 2 _ _ l₁),
        two _ (clearChain_wiresNamed base 2 _ _ (List.mem_cons_of_mem _ l₂))⟩
    · exact old link hl
  · exact old link hl

/-- **The fringe leaves after the move lie on the faces of the mates of their darts** (for Lemma 14.13):
kept and shifted leaves as before the cut, a leaf of `ext` reading the born wire on the face before `pair d`, the mate
of its dart. -/
theorem tag4_faceLeaves (W : WrittenData T M m hostIn legs physical old root stem fringe) {d base : ℕ}
    (w : M.WhitePetalAt d) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < base)
    {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (ext : List FringeLeaf) (extOK : ∀ f ∈ ext, f.input = sweepName base 6 0 ∧ f.links = []) :
    ∀ i ∈ M'.blackDarts, ∀ f ∈ fringe4 M hostIn stem fringe d base ext i,
      M'.SameFace (M'.pair i) (tag4FaceAfter M hostIn legs root stem fringe d base rf ds f.input) ∧
      ∀ link ∈ f.links,
        M'.SameFace (M'.pair i) (tag4FaceAfter M hostIn legs root stem fringe d base rf ds link.1) ∧
          M'.SameFace (M'.pair i) (tag4FaceAfter M hostIn legs root stem fringe d base rf ds link.2.1) := by
  have col := W.coloured
  have sh := W.shored
  intro i hi f hf
  have oB : srcA M d i ∈ M.blackDarts := whitePetal_src_black step hi
  have kept : f ∈ fringe4 M hostIn stem fringe d base [] i →
      M'.SameFace (M'.pair i) (tag4FaceAfter M hostIn legs root stem fringe d base rf ds f.input) ∧
      ∀ link ∈ f.links,
        M'.SameFace (M'.pair i) (tag4FaceAfter M hostIn legs root stem fringe d base rf ds link.1) ∧
          M'.SameFace (M'.pair i) (tag4FaceAfter M hostIn legs root stem fringe d base rf ds link.2.1) := by
    intro hf'
    obtain ⟨a₁,a₂⟩ := tag4Face_leaves W hb F cB oB f hf'
    obtain ⟨n₁,n₂⟩ := fringe4_ribbons W hb oB f hf'
    exact ⟨tag4FaceAfter_pair col sh w hostIn legs root stem fringe base rf ds step hi n₁ a₁,fun l hl =>
      ⟨tag4FaceAfter_pair col sh w hostIn legs root stem fringe base rf ds step hi (n₂ l hl).1 (a₂ l hl).1,
        tag4FaceAfter_pair col sh w hostIn legs root stem fringe base rf ds step hi (n₂ l hl).2 (a₂ l hl).2⟩⟩
  unfold fringe4 at hf
  rcases List.mem_append.mp hf with hf | hf
  · exact kept (List.mem_append_left _ hf)
  · split_ifs at hf with fo
    · rcases List.mem_append.mp hf with hf | hf
      · refine kept ?_
        unfold fringe4
        rw [ite_eq_left fo,List.append_nil]
        exact List.mem_append_right _ hf
      · obtain ⟨hin,hl⟩ := extOK f hf
        rw [hin,hl]
        refine ⟨?_,fun l hl' => absurd hl' List.not_mem_nil⟩
        obtain ⟨ilt,-⟩ := (M'.mem_blackDarts i).mp hi
        obtain ⟨olt,-⟩ := (M.mem_blackDarts _).mp oB
        have po : M.rotBefore (M.pair d) = M.pair (srcA M d i) := col.rotBefore_eq _ _ (col.pairLt _ olt) fo
        unfold tag4FaceAfter
        rw [tag4Dart_born,step.pair i ilt,po]
        exact M'.sameFace_refl _
    · exact absurd hf List.not_mem_nil

/-- **The strips on the stems after the move** (for Lemma 14.13): each reads its outer ribbon on the face of the mate
of its dart and writes its inner ribbon on the face before it. -/
theorem tag4_faceStems (W : WrittenData T M m hostIn legs physical old root stem fringe) {d base : ℕ}
    (w : M.WhitePetalAt d) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < base)
    {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ i ∈ M'.blackDarts, ∀ link ∈ stem4 M legs root stem d base i, ∃ w' ∈ M'.darts, M'.rot w' = i ∧
      M'.SameFace (M'.pair i)
        (tag4FaceAfter M hostIn legs root stem fringe d base rf ds (if link.2.2.2 then link.2.1 else link.1)) ∧
      M'.SameFace w'
        (tag4FaceAfter M hostIn legs root stem fringe d base rf ds (if link.2.2.2 then link.1 else link.2.1)) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,vb,-,-,-⟩ := w.facts col sh
  intro i hi link hl
  have oB : srcA M d i ∈ M.blackDarts := whitePetal_src_black step hi
  have hbS : srcA M d i ≠ M.face (M.rot d) := by
    intro e
    unfold stem4 at hl
    rw [ite_eq_left e] at hl
    exact absurd hl List.not_mem_nil
  obtain ⟨a₁,a₂⟩ := tag4Face_stems (hostIn := hostIn) (fringe := fringe) W hb F cB dsMem vb oB link hl
  obtain ⟨n₁,n₂⟩ := stem4_ribbons W hb cB dsMem vb oB link hl
  obtain ⟨wD,wR,wF⟩ := tag4FaceAfter_rot col sh w hostIn legs root stem fringe base rf ds step hi hbS
  have m₁ : (if link.2.2.2 then link.2.1 else link.1) ≠ sweepName base 6 0 := by
    split_ifs
    · exact n₂
    · exact n₁
  have m₂ : (if link.2.2.2 then link.1 else link.2.1) ≠ sweepName base 6 0 := by
    split_ifs
    · exact n₁
    · exact n₂
  exact ⟨_,wD,wR,tag4FaceAfter_pair col sh w hostIn legs root stem fringe base rf ds step hi m₁ a₁,wF _ m₂ a₂⟩

end Clauses

end SymPlGH.Record.Direct
