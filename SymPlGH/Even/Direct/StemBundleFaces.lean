module

public import SymPlGH.Even.Direct.StemBundleWritten
public import SymPlGH.Even.Direct.StemFaces

/-!
# The face assignment after the bundling of the stem of a black dart

Theorem 14.10 and Lemma 14.23. The chain of strips of the stem of a
black dart `i` lies across the stem: its outer ribbons on the face after `i` (that of `pair i`), its inner ribbons on
the face before `i` (that of the dart `rotBefore i`). Bundled into one strip, the bundling junction reads the ribbons of
one side and the unbundling junction those of the other, so the junctions lie on one face each, and the new strip has
its outer ribbon on the face after `i` and its inner ribbon on the face before `i` (`bundleRoot_faces`,
`bundleCorner_faces`); every other ribbon keeps its face.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}

/-- The ports of the bundling junction of a chain: its bundle and the outer ribbons of the chain. -/
theorem bundleNode_names (e₀ w B : ℕ) (links : List StripLink) :
    ∀ p ∈ (bundleNode e₀ w B (chainCross links)).2, p.1 = B ∨ ∃ l ∈ links, p.1 = linkOuter l := by
  intro p hp
  simp only [bundleNode,chainCross,List.mem_cons,List.map_reverse,List.mem_reverse,List.map_map,
    Function.comp_def,List.mem_map] at hp
  rcases hp with rfl | ⟨l,hl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨l,hl,rfl⟩

/-- The ports of the unbundling junction of a chain: its bundle and the inner ribbons of the chain. -/
theorem unbundleNode_names (e₀ w B : ℕ) (links : List StripLink) (nd : (links.map linkOuter).Nodup) :
    ∀ p ∈ (unbundleNode e₀ w B (chainPartner links) (chainCross links)).2, p.1 = B ∨ ∃ l ∈ links, p.1 = linkInner l := by
  intro p hp
  simp only [unbundleNode,chainCross,List.mem_append,List.mem_map,List.map_map,Function.comp_def,
    List.mem_singleton] at hp
  rcases hp with ⟨l,hl,rfl⟩ | rfl
  · exact Or.inr ⟨l,hl,chainPartner_outer links nd l hl⟩
  · exact Or.inl rfl

/-- The faces of the two sides of the chain of `i`, read at their anchors. -/
theorem StemFaces.sides (F : StemFaces T M m old stem fringe rf) (h : M.Coloured) {i : ℕ} (hi : i ∈ M.blackDarts)
    {l : StripLink} (hl : l ∈ stem i) :
    M.SameFace (M.pair i) (rf (linkOuter l)) ∧ M.SameFace (M.rotBefore i) (rf (linkInner l)) :=
  F.anchor h hi hl

/-- **The face assignment after bundling the stem of `i`, read from the root** (Theorem 14.10 and
Lemma 14.23): the new strip
has `B'` on the face after `i` and `B` on the face before it. -/
theorem bundleRoot_faces (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (F : StemFaces T M m old stem fringe rf) {i : ℕ} (hi : i ∈ M.blackDarts) (ne : stem i ≠ []) (B B' e₀ : ℕ)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    StemFaces T M (T.bundleChainStep m (M.shore i) (root i) (stem i) B B' e₀)
      (old ++ bundleJunctions m (stem i) B B' e₀) (bundledStem stem i (B,B',legName (M.name i),true)) fringe
      (fun e => if e = B' then M.pair i else if e = B then M.rotBefore i else rf e) := by
  have col := W.coloured
  obtain ⟨-,-,-,names,kept,-,-⟩ := T.bundleRoot_written M m hostIn legs physical old root stem fringe W hi ne B B' e₀
    BNew B'New BB' empty helen
  set rf' := fun e => if e = B' then M.pair i else if e = B then M.rotBefore i else rf e with hrf'
  have off : ∀ e ∈ m.2.1.map Prod.fst, rf' e = rf e := by
    intro e he
    have h₁ : e ≠ B' := fun h => B'New (h ▸ he)
    have h₂ : e ≠ B := fun h => BNew (h ▸ he)
    simp [hrf',h₁,h₂]
  have rB' : rf' B' = M.pair i := by simp [hrf']
  have rB : rf' B = M.rotBefore i := by simp [hrf',BB']
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  have ysOf : ∀ l ∈ stem i, linkOuter l ∈ m.2.1.map Prod.fst ∧ linkInner l ∈ m.2.1.map Prod.fst := by
    intro l hl
    have y₁ : l.1 ∈ chainYs (stem i) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    have y₂ : l.2.1 ∈ chainYs (stem i) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    refine ⟨?_,?_⟩ <;> [rcases linkOuter_mem l with e | e; rcases linkInner_mem l with e | e] <;> rw [e] <;>
      [exact stem_in i hi _ (List.mem_append_right _ y₁); exact stem_in i hi _ (List.mem_append_right _ y₂);
       exact stem_in i hi _ (List.mem_append_right _ y₁); exact stem_in i hi _ (List.mem_append_right _ y₂)]
  have ndOut : ((stem i).map linkOuter).Nodup := outer_nodup _ (W.stemYs i hi)
  have pl := (col.pair_white hi).1
  have bl := (col.rotBefore_white hi).1
  refine ⟨fun c0 e he old' => ?_,fun v hv p hp p' hp' => ?_,fun k hk f hf => ?_,fun k hk link hl => ?_⟩
  · -- every ribbon of old letters lies on a white face
    rcases (names e).mp he with ⟨em,eI⟩ | rfl | rfl
    · rw [off e em]
      refine F.darts c0 e em ?_
      obtain ⟨a,ha,hold⟩ := old'
      exact ⟨a,by rw [← kept e em eI]; exact ha,hold⟩
    · rw [rB]; exact ⟨List.mem_range.mpr (col.rotBefore_white hi).1,(col.rotBefore_white hi).2⟩
    · rw [rB']; exact ⟨List.mem_range.mpr pl,(col.pair_white hi).2⟩
  · -- the ports of an old node lie on one face
    rcases List.mem_append.mp hv with hv | hv
    · have vIn : v ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ hv)
      rw [off _ (W.wf.ports v vIn p hp),off _ (W.wf.ports v vIn p' hp')]
      exact F.olds v hv p hp p' hp'
    · simp only [bundleJunctions,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · -- the bundling junction reads the outer ribbons
        have face : ∀ q ∈ (bundleNode e₀ (m.crossAt (chainCross (stem i))) B' (chainCross (stem i))).2,
            M.SameFace (M.pair i) (rf' q.1) := by
          intro q hq
          rcases bundleNode_names _ _ _ _ q hq with e | ⟨l,hl,e⟩
          · rw [e,rB']; exact M.sameFace_refl _
          · rw [e,off _ (ysOf l hl).1]; exact (F.sides col hi hl).1
        exact sameFace_of_anchor col pl (face p hp) (face p' hp')
      · have face : ∀ q ∈ (unbundleNode e₀ (m.crossAt (chainCross (stem i))) B (chainPartner (stem i))
            (chainCross (stem i))).2, M.SameFace (M.rotBefore i) (rf' q.1) := by
          intro q hq
          rcases unbundleNode_names _ _ _ _ ndOut q hq with e | ⟨l,hl,e⟩
          · rw [e,rB]; exact M.sameFace_refl _
          · rw [e,off _ (ysOf l hl).2]; exact (F.sides col hi hl).2
        exact sameFace_of_anchor col bl (face p hp) (face p' hp')
  · -- the fringe leaves keep their faces
    obtain ⟨a,b⟩ := F.leaves k hk f hf
    have inputIn : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
    refine ⟨by rw [off _ (leafIn k hk f hf _ inputIn)]; exact a,fun link hl => ?_⟩
    have y₁ : link.1 ∈ leafRibbons f := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨link,hl,by simp⟩)))
    have y₂ : link.2.1 ∈ leafRibbons f := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨link,hl,by simp⟩)))
    rw [off _ (leafIn k hk f hf _ y₁),off _ (leafIn k hk f hf _ y₂)]
    exact b link hl
  · -- the stems
    by_cases ki : k = i
    · subst ki
      simp only [bundledStem,↓reduceIte,List.mem_singleton] at hl
      subst hl
      obtain ⟨blt,brot⟩ := col.rot_rotBefore k ((M.mem_blackDarts k).mp hk).1
      refine ⟨M.rotBefore k,List.mem_range.mpr blt,brot,?_,?_⟩
      · simp only [↓reduceIte]; rw [rB']; exact M.sameFace_refl _
      · simp only [↓reduceIte]; rw [rB]; exact M.sameFace_refl _
    · simp only [bundledStem,ki,↓reduceIte] at hl
      obtain ⟨w,wD,rw',a,b⟩ := F.stems k hk link hl
      have y₁ : link.1 ∈ m.2.1.map Prod.fst :=
        stem_in k hk _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨link,hl,by simp⟩))
      have y₂ : link.2.1 ∈ m.2.1.map Prod.fst :=
        stem_in k hk _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨link,hl,by simp⟩))
      have offIf : ∀ (c : Bool) (x y : ℕ), x ∈ m.2.1.map Prod.fst → y ∈ m.2.1.map Prod.fst →
          rf' (if c then x else y) = rf (if c then x else y) := by
        intro c x y hx hy
        cases c
        · simp only [Bool.false_eq_true,↓reduceIte]; exact off y hy
        · simp only [↓reduceIte]; exact off x hx
      refine ⟨w,wD,rw',?_,?_⟩
      · rw [offIf _ _ _ y₂ y₁]; exact a
      · rw [offIf _ _ _ y₁ y₂]; exact b

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}

/-- **The face assignment after bundling the stem of `i`, read from the corner** (Theorem 14.10 and
Lemma 14.23): the new strip
reads its leg from the corner, so its outer ribbon `B` lies on the face after `i` and its inner ribbon `B'` on the face
before it. -/
theorem bundleCorner_faces (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (F : StemFaces T M m old stem fringe rf) {i : ℕ} (hi : i ∈ M.blackDarts) (ne : stem i ≠ []) (B B' e₀ : ℕ)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    StemFaces T M (T.bundleChainStep m (M.shore i) (legName (M.name i)) (revLinks (root i) (stem i)) B B' e₀)
      (old ++ bundleJunctions m (revLinks (root i) (stem i)) B B' e₀)
      (bundledStem stem i (B,B',legName (M.name i),false)) fringe
      (fun e => if e = B then M.pair i else if e = B' then M.rotBefore i else rf e) := by
  have col := W.coloured
  obtain ⟨-,-,-,names,kept,-,-⟩ := T.bundleCorner_written M m hostIn legs physical old root stem fringe W hi ne B B' e₀
    BNew B'New BB' empty helen
  set rf' := fun e => if e = B then M.pair i else if e = B' then M.rotBefore i else rf e with hrf'
  have off : ∀ e ∈ m.2.1.map Prod.fst, rf' e = rf e := by
    intro e he
    have h₁ : e ≠ B' := fun h => B'New (h ▸ he)
    have h₂ : e ≠ B := fun h => BNew (h ▸ he)
    simp [hrf',h₁,h₂]
  have rB : rf' B = M.pair i := by simp [hrf']
  have rB' : rf' B' = M.rotBefore i := by simp [hrf',Ne.symm BB']
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  have yIn : ∀ l ∈ stem i, l.1 ∈ m.2.1.map Prod.fst ∧ l.2.1 ∈ m.2.1.map Prod.fst := fun l hl =>
    ⟨stem_in i hi _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)),
      stem_in i hi _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))⟩
  have outerIn : ∀ l ∈ stem i, linkOuter l ∈ m.2.1.map Prod.fst := fun l hl => by
    rcases linkOuter_mem l with e | e <;> rw [e]
    · exact (yIn l hl).1
    · exact (yIn l hl).2
  have innerIn : ∀ l ∈ stem i, linkInner l ∈ m.2.1.map Prod.fst := fun l hl => by
    rcases linkInner_mem l with e | e <;> rw [e]
    · exact (yIn l hl).1
    · exact (yIn l hl).2
  obtain ⟨rOut,rIn⟩ := revLinks_outer (root i) (stem i)
  have ysRev := revLinks_ys (root i) (stem i)
  have ndRev : ((revLinks (root i) (stem i)).map linkOuter).Nodup :=
    outer_nodup _ (ysRev.nodup_iff.mpr (W.stemYs i hi))
  have pl := (col.pair_white hi).1
  have bl := (col.rotBefore_white hi).1
  refine ⟨fun c0 e he old' => ?_,fun v hv p hp p' hp' => ?_,fun k hk f hf => ?_,fun k hk link hl => ?_⟩
  · rcases (names e).mp he with ⟨em,eI⟩ | rfl | rfl
    · rw [off e em]
      refine F.darts c0 e em ?_
      obtain ⟨a,ha,hold⟩ := old'
      exact ⟨a,by rw [← kept e em eI]; exact ha,hold⟩
    · rw [rB]; exact ⟨List.mem_range.mpr pl,(col.pair_white hi).2⟩
    · rw [rB']; exact ⟨List.mem_range.mpr bl,(col.rotBefore_white hi).2⟩
  · rcases List.mem_append.mp hv with hv | hv
    · have vIn : v ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ hv)
      rw [off _ (W.wf.ports v vIn p hp),off _ (W.wf.ports v vIn p' hp')]
      exact F.olds v hv p hp p' hp'
    · simp only [bundleJunctions,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · -- the bundling junction reads the inner ribbons of the stem
        have face : ∀ q ∈ (bundleNode e₀ (m.crossAt (chainCross (revLinks (root i) (stem i)))) B'
            (chainCross (revLinks (root i) (stem i)))).2, M.SameFace (M.rotBefore i) (rf' q.1) := by
          intro q hq
          rcases bundleNode_names _ _ _ _ q hq with e | ⟨l',hl',e⟩
          · rw [e,rB']; exact M.sameFace_refl _
          · have : linkOuter l' ∈ ((stem i).map linkInner).reverse := by
              rw [← rOut]; exact List.mem_map_of_mem hl'
            obtain ⟨l,hl,el⟩ := List.mem_map.mp (List.mem_reverse.mp this)
            rw [e,← el,off _ (innerIn l hl)]
            exact (F.sides col hi hl).2
        exact sameFace_of_anchor col bl (face p hp) (face p' hp')
      · -- the unbundling junction sends the outer ribbons of the stem
        have face : ∀ q ∈ (unbundleNode e₀ (m.crossAt (chainCross (revLinks (root i) (stem i)))) B
            (chainPartner (revLinks (root i) (stem i))) (chainCross (revLinks (root i) (stem i)))).2,
            M.SameFace (M.pair i) (rf' q.1) := by
          intro q hq
          rcases unbundleNode_names _ _ _ _ ndRev q hq with e | ⟨l',hl',e⟩
          · rw [e,rB]; exact M.sameFace_refl _
          · have : linkInner l' ∈ ((stem i).map linkOuter).reverse := by
              rw [← rIn]; exact List.mem_map_of_mem hl'
            obtain ⟨l,hl,el⟩ := List.mem_map.mp (List.mem_reverse.mp this)
            rw [e,← el,off _ (outerIn l hl)]
            exact (F.sides col hi hl).1
        exact sameFace_of_anchor col pl (face p hp) (face p' hp')
  · obtain ⟨a,b⟩ := F.leaves k hk f hf
    have inputIn : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
    refine ⟨by rw [off _ (leafIn k hk f hf _ inputIn)]; exact a,fun link hl => ?_⟩
    have y₁ : link.1 ∈ leafRibbons f := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨link,hl,by simp⟩)))
    have y₂ : link.2.1 ∈ leafRibbons f := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨link,hl,by simp⟩)))
    rw [off _ (leafIn k hk f hf _ y₁),off _ (leafIn k hk f hf _ y₂)]
    exact b link hl
  · by_cases ki : k = i
    · subst ki
      simp only [bundledStem,↓reduceIte,List.mem_singleton] at hl
      subst hl
      obtain ⟨blt,brot⟩ := col.rot_rotBefore k ((M.mem_blackDarts k).mp hk).1
      refine ⟨M.rotBefore k,List.mem_range.mpr blt,brot,?_,?_⟩
      · simp only [Bool.false_eq_true,↓reduceIte]; rw [rB]; exact M.sameFace_refl _
      · simp only [Bool.false_eq_true,↓reduceIte]; rw [rB']; exact M.sameFace_refl _
    · simp only [bundledStem,ki,↓reduceIte] at hl
      obtain ⟨w,wD,rw',a,b⟩ := F.stems k hk link hl
      have y₁ : link.1 ∈ m.2.1.map Prod.fst :=
        stem_in k hk _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨link,hl,by simp⟩))
      have y₂ : link.2.1 ∈ m.2.1.map Prod.fst :=
        stem_in k hk _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨link,hl,by simp⟩))
      have offIf : ∀ (c : Bool) (x y : ℕ), x ∈ m.2.1.map Prod.fst → y ∈ m.2.1.map Prod.fst →
          rf' (if c then x else y) = rf (if c then x else y) := by
        intro c x y hx hy
        cases c
        · simp only [Bool.false_eq_true,↓reduceIte]; exact off y hy
        · simp only [↓reduceIte]; exact off x hx
      refine ⟨w,wD,rw',?_,?_⟩
      · rw [offIf _ _ _ y₂ y₁]; exact a
      · rw [offIf _ _ _ y₁ y₂]; exact b

end SymPlGH.Record.Direct
