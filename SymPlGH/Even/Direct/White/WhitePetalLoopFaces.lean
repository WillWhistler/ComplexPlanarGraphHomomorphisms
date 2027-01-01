module

public import SymPlGH.Even.Direct.White.WhitePetalLoopPlanar
public import SymPlGH.Even.Direct.White.WhitePetalNextLayout
public import SymPlGH.Even.Direct.Degree.DegreeTwoCutFaces
public import SymPlGH.Even.Direct.StemPassFaces
public import SymPlGH.Even.Direct.Bigon.BigonTag1FaceWires
public import SymPlGH.Even.Direct.Bigon.BigonPortFaces

/-!
# The face assignment of the bundled front of a white petal

See Section 14. On the bundled front of the move of a
white petal at `d` (hub of degree at least four, `a = pair d`, `b = face (rot d)`), the ribbons are read on the faces
of the live map before the cut (`tag4Face`): the outer bundle of the pass of `P_i` on the face after `a`, which is the
white face of the petal (the face of `d`, of length two, through `d` and `pair (rot d)`); its inner bundle and the
renamed old ribbons of the passed leaves on the face before `a`; the wires of the clearing of the stem of `P_j` on the
faces between consecutive black darts of the hub; the outer bundle `u` of the loop on the petal and its inner bundle
`vo` on the face before `a`; every other ribbon on its face before the move (`tag4Face_values`). The petal is the
orbit `{d, pair (rot d)}` of the face map (`LiveMap.WhitePetalAt.sameFace_petal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The face assignment of the bundled front of a petal** (for Lemma 14.13): the outer bundle
`u` of the loop on the face after `a = pair d` (the petal), its inner bundle `vo` on the face before `a`, then the
bundles and the renamed old ribbons of the pass of `P_i` as for a corner pass at `a`, the wires of the clearing of the
stem of `P_j` as for a clearing at `b = face (rot d)`, the darts `ds` of the other legs read in the rotation; every
other ribbon on its face before the move. -/
def tag4Face (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (rf : ℕ → ℕ) (ds : List ℕ) (e : ℕ) : ℕ :=
  if e = sweepName base 4 1 then M.pair (M.pair d) else if e = sweepName base 4 0 then M.rotBefore (M.pair d) else
    clearedFace M (passedFace M rf (M.pair d) (sweepName base 0 1) (sweepName base 0 2) (tag4Rename M fringe d base)
      (tag4Leaves M hostIn stem fringe d)) root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base)
      ds e

/-- **The petal is a face of length two** (Lemma 14.11): the darts on the face of `d` are `d` and `pair (rot d)`. -/
theorem LiveMap.WhitePetalAt.sameFace_petal {M : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d) {e : ℕ} (h : M.SameFace d e) : e = d ∨ e = M.pair (M.rot d) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,faceD,faceP,-,-,-,-,-,-⟩ := w.facts col sh
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · rw [h,faceD]; exact Or.inr rfl
      · rw [h,faceP]; exact Or.inl rfl

section Values

variable {M : LiveMap} (col : M.Coloured) (hostIn : ℕ → ℕ) {legs : ℕ → List ℕ} {root : ℕ → ℕ}
  (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) {d base : ℕ} (rf : ℕ → ℕ) {ds : List ℕ}

/-- The faces of the wires of the clearing of `P_j` are those of the clearing at `b`. -/
theorem tag4Face_agreeB :
    ∀ x ∈ sweepName base 2 0 :: (tag4Chain M legs root d base).map (·.2.2),
      tag4Face M hostIn legs root stem fringe d base rf ds x =
        clearedFace M (passedFace M rf (M.pair d) (sweepName base 0 1) (sweepName base 0 2)
          (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d)) root (M.face (M.rot d))
          (sweepName base 2 0) (tag4Chain M legs root d base) ds x := by
  intro x hx
  obtain ⟨j,rfl,-⟩ := clearChain_wires base 2 _ x hx
  have n₁ : sweepName base 2 j ≠ sweepName base 4 1 := fun h => by have := (sweepName_injective base h).1; omega
  have n₂ : sweepName base 2 j ≠ sweepName base 4 0 := fun h => by have := (sweepName_injective base h).1; omega
  simp only [tag4Face,n₁,n₂,↓reduceIte]

include col in
/-- **The faces of the bundled front before the cut** (for Lemma 14.13): every name below the base keeps its face;
the outer bundle of the pass and the outer bundle of the loop lie on the face after `a`, the inner bundles and the
renamed old ribbons of the passed leaves on the face before `a`. -/
theorem tag4Face_values
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds) :
    (∀ e < base, tag4Face M hostIn legs root stem fringe d base rf ds e = rf e) ∧
      tag4Face M hostIn legs root stem fringe d base rf ds (sweepName base 0 2) = M.pair (M.pair d) ∧
      tag4Face M hostIn legs root stem fringe d base rf ds (sweepName base 0 1) = M.rotBefore (M.pair d) ∧
      (∀ x ∈ (tag4Leaves M hostIn stem fringe d).flatMap leafOld,
        tag4Face M hostIn legs root stem fringe d base rf ds (tag4Rename M fringe d base x) =
          M.rotBefore (M.pair d)) ∧
      tag4Face M hostIn legs root stem fringe d base rf ds (sweepName base 4 1) = M.pair (M.pair d) ∧
      tag4Face M hostIn legs root stem fringe d base rf ds (sweepName base 4 0) = M.rotBefore (M.pair d) := by
  set rfP := passedFace M rf (M.pair d) (sweepName base 0 1) (sweepName base 0 2) (tag4Rename M fringe d base)
    (tag4Leaves M hostIn stem fringe d) with hrfP
  have off : ∀ x, (x < base ∨ ∃ j, x = sweepName base 0 j) →
      tag4Face M hostIn legs root stem fringe d base rf ds x = rfP x := by
    intro x hx
    have n₁ : x ≠ sweepName base 4 1 := by
      rintro rfl
      rcases hx with h | ⟨j,h⟩
      · have := sweepName_ge base 4 1; omega
      · have := (sweepName_injective base h).1; omega
    have n₂ : x ≠ sweepName base 4 0 := by
      rintro rfl
      rcases hx with h | ⟨j,h⟩
      · have := sweepName_ge base 4 0; omega
      · have := (sweepName_injective base h).1; omega
    simp only [tag4Face,n₁,n₂,↓reduceIte]
    refine cB.off col rfP x (not_mem_stepWires (clearChain_wires base 2 _) ?_)
    rcases hx with h | ⟨j,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨0,j,rfl,Or.inl (by decide)⟩
  have ne : ∀ {j j' : ℕ}, j ≠ j' → sweepName base 0 j ≠ sweepName base 0 j' := fun h e =>
    h (sweepName_injective base e).2
  have σS : ∀ x, ∃ j, tag4Rename M fringe d base x = sweepName base 0 (3 + j) := fun x => ⟨_,rfl⟩
  refine ⟨fun e he => ?_,?_,?_,fun x hx => ?_,by simp [tag4Face],?_⟩
  · rw [off e (Or.inl he)]
    have n₁ : e ≠ sweepName base 0 2 := fun h => by have := sweepName_ge base 0 2; omega
    have n₂ : ¬(e = sweepName base 0 1 ∨ e ∈ ((tag4Leaves M hostIn stem fringe d).flatMap leafOld).map
        (tag4Rename M fringe d base)) := by
      rintro (h | h)
      · have := sweepName_ge base 0 1; omega
      · obtain ⟨y,-,hy⟩ := List.mem_map.mp h
        obtain ⟨j,hj⟩ := σS y
        have := sweepName_ge base 0 (3 + j)
        rw [← hy,hj] at he
        omega
    simp only [hrfP,passedFace,n₁,n₂,↓reduceIte]
  · rw [off _ (Or.inr ⟨2,rfl⟩)]
    simp [hrfP,passedFace]
  · rw [off _ (Or.inr ⟨1,rfl⟩)]
    simp [hrfP,passedFace,ne (show (1 : ℕ) ≠ 2 by decide)]
  · obtain ⟨j,hj⟩ := σS x
    rw [off _ (Or.inr ⟨_,hj⟩)]
    have n₁ : tag4Rename M fringe d base x ≠ sweepName base 0 2 := by rw [hj]; exact ne (by omega)
    simp only [hrfP,passedFace,n₁,↓reduceIte]
    rw [ite_eq_left (Or.inr (List.mem_map_of_mem hx))]
  · have n : sweepName base 4 0 ≠ sweepName base 4 1 := fun h => by
      have := (sweepName_injective base h).2; omega
    simp [tag4Face,n]

end Values

section Clauses

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf}

/-- The old ribbons of the passed leaves are those of the fringe leaves of `P_i` and of the corner of the leaf: the
contraction of the stem of the leaf renames only its `Y` ribbons and its host ribbon. -/
theorem tag4Leaves_leafOld (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d) :
    (tag4Leaves M hostIn stem fringe d).flatMap leafOld = (fringe (M.pair d) ++ fringe (M.rot d)).flatMap leafOld := by
  obtain ⟨-,-,-,-,-,-,sFixed,-⟩ := petal_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured
    W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart W.leafOlds d w hub
  unfold tag4Leaves
  rw [List.flatMap_append,List.flatMap_append]
  congr 1
  have e : (fringe (M.rot d)).map (FringeLeaf.renameAll (mergeRename (stemPairs (hostIn (M.rot d))
      (hostName (M.name (M.rot d))) (stem (M.rot d))))) =
      (fringe (M.rot d)).map fun f => { f with hostIn := mergeRename (stemPairs (hostIn (M.rot d))
        (hostName (M.name (M.rot d))) (stem (M.rot d))) f.hostIn } := by
    refine List.map_congr_left fun f hf => FringeLeaf.renameAll_eq_hostIn _ f fun x hx => mergeRename_off_snd _ x ?_
    refine (sFixed x ?_).2
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ ?_))))
    exact List.mem_flatMap.mpr ⟨f,List.mem_append_right _ hf,hx⟩
  rw [e,leafOld_hostIn]

/-- The first strip of the clearing of the stem of `P_j` sits on the leg of `P_i` and writes the first wire of the
chain. -/
theorem tag4_clearedOut (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (d base : ℕ) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)]) :
    (clearLinks (sweepName base 2 0) (revChain (tag4Chain M legs root d base))).lookup (root (M.pair d)) =
      some (sweepName base 2 0,((tag4Chain M legs root d base).map (·.2.2)).headD (sweepName base 2 0),
        root (M.pair d),false) ∧
    clearedOut root (sweepName base 2 0) (tag4Chain M legs root d base) (M.pair d) =
      ((tag4Chain M legs root d base).map (·.2.2)).headD (sweepName base 2 0) := by
  have tbO : (tag4Chain M legs root d base).map (·.1) = Ob₁ ++ [root (M.pair d)] := by
    rw [tag4Chain,clearChain_fst,order]
  have e := revChain_eq_cons (tag4Chain M legs root d base) (root (M.pair d)) Ob₁ tbO 0 (sweepName base 2 0)
  have look : (clearLinks (sweepName base 2 0) (revChain (tag4Chain M legs root d base))).lookup (root (M.pair d)) =
      some (sweepName base 2 0,((tag4Chain M legs root d base).map (·.2.2)).headD (sweepName base 2 0),
        root (M.pair d),false) := by
    rw [e]; simp [clearLinks]
  refine ⟨look,?_⟩
  unfold clearedOut
  rw [look]; rfl

/-- **The old nodes and the junctions of the bundled front have their ports on one face before the
cut** (for Lemma 14.13): an
old node renamed by the contraction of the stem of the leaf keeps its face, the `Y` ribbons of that stem lying on the
petal; the junctions of the pass have their ports on the faces after and before `a`, those of the clearing of the stem
of `P_j` on the faces after and before `b`, and those of the bundle of the loop on the petal and on the face before
`a`. -/
theorem tag4Face_olds (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d) {base : ℕ} (hb : ∀ e ∈ m.2.1.map Prod.fst, e < base)
    {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    PortsOnFaces M (tag4Face M hostIn legs root stem fringe d base rf ds)
      (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
        (stem (M.rot d))))) ++ T.tag4Junctions M hostIn legs root stem fringe d base m) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨alt,dvlt,blt,ab,dvb,bb,-,bEq,rotA,faceD,-,-,-,vb,-,-,-⟩ := w.facts col sh
  have aB : M.pair d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨alt,ab⟩
  have dvB : M.rot d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dvlt,dvb⟩
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  have aDs : M.pair d ∈ ds := (dsMem _).mpr ⟨aB,vb.symm,Ne.symm hub⟩
  have dsne : ds ≠ [] := List.ne_nil_of_mem aDs
  obtain ⟨vals,vB',vB,vσ,vU,vV⟩ := tag4Face_values col hostIn stem fringe rf cB
  obtain ⟨xB,xK,-,xO⟩ := cB.faces col _ (tag4Face M hostIn legs root stem fringe d base rf ds)
    (tag4Face_agreeB hostIn stem fringe rf)
  set G := tag4Face M hostIn legs root stem fringe d base rf ds with hG
  set ρ := mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d))) with hρ
  have dlt : d < M.count := w.lt
  have ralt := col.rotLt _ alt
  have pdvlt := col.pairLt _ dvlt
  have rba := (col.rotBefore_white aB).1
  have rbb := (col.rotBefore_white bB).1
  have pbl := (col.pair_white bB).1
  have pa : M.pair (M.pair d) = d := col.pairPair d dlt
  have rbDv : M.rotBefore (M.rot d) = d := col.rotBefore_eq _ d dlt rfl
  have rbB : M.rotBefore (M.face (M.rot d)) = M.rot (M.pair d) := col.rotBefore_eq _ _ ralt bEq.symm
  -- a node whose ports lie on the face of one dart
  have node : ∀ (v : MacroVertex) (A : ℕ), A < M.count → (∀ p ∈ v.2, M.SameFace A (G p.1)) →
      PortsOnFaces M G [v] := fun v A Alt h => portsOnFaces_node fun p hp => ⟨h p hp,(h p hp).symm col Alt⟩
  have refl : ∀ A, M.SameFace A A := fun A => M.sameFace_refl A
  -- the petal through `d` and `pair (rot d) = rot (pair d)`
  have sP : M.SameFace d (M.pair (M.rot d)) := ⟨1,faceD⟩
  have sR : M.SameFace d (M.rot (M.pair d)) := by rw [rotA]; exact sP
  -- old ribbons keep their faces
  have oldF : ∀ e ∈ m.2.1.map Prod.fst, G e = rf e := fun e he => vals e (hb e he)
  have yMem : ∀ j ∈ M.blackDarts, ∀ l ∈ stem j, l.1 ∈ m.2.1.map Prod.fst ∧ l.2.1 ∈ m.2.1.map Prod.fst :=
    fun j hj l hl => ⟨(W.stem_in hj).1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)),
      (W.stem_in hj).1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))⟩
  have outerF : ∀ j ∈ M.blackDarts, ∀ l ∈ stem j, M.SameFace (M.pair j) (G (linkOuter l)) := by
    intro j hj l hl
    have e : G (linkOuter l) = rf (linkOuter l) := by
      rcases linkOuter_mem l with h | h <;> rw [h]
      · exact oldF _ (yMem j hj l hl).1
      · exact oldF _ (yMem j hj l hl).2
    rw [e]; exact (F.anchor col hj hl).1
  have innerF : ∀ j ∈ M.blackDarts, ∀ l ∈ stem j, M.SameFace (M.rotBefore j) (G (linkInner l)) := by
    intro j hj l hl
    have e : G (linkInner l) = rf (linkInner l) := by
      rcases linkInner_mem l with h | h <;> rw [h]
      · exact oldF _ (yMem j hj l hl).1
      · exact oldF _ (yMem j hj l hl).2
    rw [e]; exact (F.anchor col hj hl).2
  have leafF : ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ x ∈ leafOld f, M.SameFace (M.pair j) (G x) := by
    intro j hj f hf x hx
    rw [oldF _ ((W.stem_in hj).2 f hf x (leafOld_mem_ribbons f x hx))]
    obtain ⟨a₁,a₂⟩ := F.leaves j hj f hf
    simp only [leafOld,List.mem_cons,List.mem_flatMap] at hx
    rcases hx with rfl | ⟨l,hl,hx⟩
    · exact a₁
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact (a₂ l hl).1
      · exact (a₂ l hl).2
  -- a renamed ribbon of old letters is a `Y` ribbon of the stem of the leaf, on the petal
  have renamed : ∀ e ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) →
      ρ e ∈ m.2.1.map Prod.fst ∧ (ρ e = e ∨ (M.SameFace d (rf e) ∧ M.SameFace d (rf (ρ e)))) := by
    intro e em he
    rw [hρ]
    rcases mergeRename_mem (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d))) e with
      h₀ | ⟨p,hp,hp2,h₀⟩
    · rw [h₀]; exact ⟨em,Or.inl rfl⟩
    · rw [h₀]
      simp only [stemPairs,List.mem_cons,List.mem_map] at hp
      rcases hp with rfl | ⟨l,hl,rfl⟩
      · exfalso
        dsimp only at hp2
        subst hp2
        have := he (T.L.host,false) (by rw [W.hostWord _ dvB]; exact List.mem_singleton_self _)
        exact T.physicalLetters.2.2 this
      · dsimp only at hp2 ⊢
        subst hp2
        refine ⟨(yMem _ dvB l hl).1,Or.inr ?_⟩
        have a := F.anchor col dvB hl
        rw [rbDv] at a
        cases h : l.2.2.2
        · simp only [h,Bool.false_eq_true,↓reduceIte] at a
          exact ⟨a.2,sP.trans a.1⟩
        · simp only [h,↓reduceIte] at a
          exact ⟨sP.trans a.1,a.2⟩
  -- the old nodes renamed by the contraction of the stem of the leaf
  have oldsRen : PortsOnFaces M G (old.map (renameNode ρ)) := by
    intro v hv p hp p' hp'
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    simp only [renameNode,List.mem_map] at hp hp'
    obtain ⟨q,hq,rfl⟩ := hp
    obtain ⟨q',hq',rfl⟩ := hp'
    have uIn : u ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ hu)
    obtain ⟨r₁,c₁⟩ := renamed q.1 (W.wf.ports u uIn q hq) (oldPorts u hu q hq)
    obtain ⟨r₂,c₂⟩ := renamed q'.1 (W.wf.ports u uIn q' hq') (oldPorts u hu q' hq')
    show M.SameFace (G (ρ q.1)) (G (ρ q'.1))
    rw [oldF _ r₁,oldF _ r₂]
    have f₂ := F.olds u hu q hq q' hq'
    rcases c₁ with e₁ | ⟨a₁,b₁⟩ <;> rcases c₂ with e₂ | ⟨a₂,b₂⟩
    · rw [e₁,e₂]; exact f₂
    · rw [e₁]; exact f₂.trans ((a₂.symm col dlt).trans b₂)
    · rw [e₂]; exact ((b₁.symm col dlt).trans a₁).trans f₂
    · exact (b₁.symm col dlt).trans b₂
  -- the junctions of the pass
  have sAdv : M.SameFace (M.pair (M.pair d)) (M.pair (M.rot d)) := by rw [pa]; exact sP
  have junP : PortsOnFaces M G (if tag4Leaves M hostIn stem fringe d = [] then [] else
      [bundleNode m.1.length ((T.tag4Merged M hostIn legs root stem d m).crossAt
          (pathCrossings (tag4Leaves M hostIn stem fringe d))) (sweepName base 0 2)
          (pathCrossings (tag4Leaves M hostIn stem fringe d)),
        unbundleNode m.1.length ((T.tag4Merged M hostIn legs root stem d m).crossAt
          (pathCrossings (tag4Leaves M hostIn stem fringe d))) (sweepName base 0 1) (tag4Rename M fringe d base)
          (pathCrossings (tag4Leaves M hostIn stem fringe d))]) := by
    split_ifs with hfs
    · exact portsOnFaces_nil
    · refine (node _ (M.pair (M.pair d)) (col.pairLt _ alt) fun p hp => ?_).append
        (node _ (M.rotBefore (M.pair d)) rba fun p hp => ?_)
      · rcases bundleNode_ports _ _ _ _ p hp with e | e
        · rw [e,vB']; exact refl _
        · have xo := (pathCrossings_perm _).subset e
          rw [tag4Leaves_leafOld W w hub] at xo
          obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp xo
          rcases List.mem_append.mp hf with hf | hf
          · exact leafF _ aB f hf _ hx
          · exact sAdv.trans (leafF _ dvB f hf _ hx)
      · rcases unbundleNode_ports _ _ _ _ _ p hp with e | ⟨x,hx,e⟩
        · rw [e,vB]; exact refl _
        · rw [e,vσ x ((pathCrossings_perm _).subset hx)]; exact refl _
  -- the junctions of the clearing of the stem of `P_j`
  have junB : PortsOnFaces M G (if stem (M.face (M.rot d)) = [] then [] else
      [bundleNode m.1.length ((T.passOpt (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d))
          (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d) (linkEnd (root (M.pair d)) (stem (M.pair d)))
          (hostIn (M.pair d)) (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
            (hostIn (M.face (M.rot d)))) (hostName (M.name (M.pair d))) (sweepName base 0 0) (sweepName base 0 1)
          (sweepName base 0 2) m.1.length).crossAt (chainCross (stem (M.face (M.rot d)))))
          (chainOut (sweepName base 2 0) (tag4Chain M legs root d base)) (chainCross (stem (M.face (M.rot d)))),
        unbundleNode m.1.length ((T.passOpt (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d))
          (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d) (linkEnd (root (M.pair d)) (stem (M.pair d)))
          (hostIn (M.pair d)) (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
            (hostIn (M.face (M.rot d)))) (hostName (M.name (M.pair d))) (sweepName base 0 0) (sweepName base 0 1)
          (sweepName base 0 2) m.1.length).crossAt (chainCross (stem (M.face (M.rot d)))))
          (sweepName base 2 0) (chainPartner (stem (M.face (M.rot d)))) (chainCross (stem (M.face (M.rot d))))]) := by
    split_ifs with hL
    · exact portsOnFaces_nil
    · refine (node _ (M.pair (M.face (M.rot d))) pbl fun p hp => ?_).append
        (node _ (M.rotBefore (M.face (M.rot d))) rbb fun p hp => ?_)
      · rcases bundleNode_ports _ _ _ _ p hp with e | e
        · rw [e]; exact xO dsne
        · rw [chainCross_fst] at e
          obtain ⟨l,hl,e'⟩ := List.mem_map.mp e
          rw [← e']; exact outerF _ bB l hl
      · rcases unbundleNode_ports _ _ _ _ _ p hp with e | ⟨x,hx,e⟩
        · rw [e,xB]; exact refl _
        · rw [chainCross_fst] at hx
          obtain ⟨l₀,hl₀,rfl⟩ := List.mem_map.mp hx
          obtain ⟨l,hl,e'⟩ := chainPartner_mem _ hl₀
          rw [e,e']; exact innerF _ bB l hl
  -- the junctions of the bundle of the loop
  obtain ⟨-,cOut⟩ := tag4_clearedOut M legs root d base Ob₁ order
  obtain ⟨a',-,-,ga⟩ := xK _ aDs
  have loopOuter : ∀ l ∈ tag4LoopLinks M hostIn legs root stem fringe d base,
      M.SameFace (M.pair (M.pair d)) (G (linkOuter l)) := by
    intro l hl
    unfold tag4LoopLinks petalLoopLinks passLinks at hl
    rcases List.mem_append.mp hl with hl | hl
    · split_ifs at hl with hL
      · exact absurd hl List.not_mem_nil
      · rw [List.mem_singleton.mp hl]
        show M.SameFace (M.pair (M.pair d)) (G (sweepName base 2 0))
        rw [xB,rbB,pa]; exact sR
    · split_ifs at hl with hfs
      · exact outerF _ aB l hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact outerF _ aB l hl
        · rw [List.mem_singleton.mp hl]
          show M.SameFace (M.pair (M.pair d)) (G (sweepName base 0 2))
          rw [vB']; exact refl _
  have loopInner : ∀ l ∈ tag4LoopLinks M hostIn legs root stem fringe d base,
      M.SameFace (M.rotBefore (M.pair d)) (G (linkInner l)) := by
    intro l hl
    unfold tag4LoopLinks petalLoopLinks passLinks at hl
    rcases List.mem_append.mp hl with hl | hl
    · split_ifs at hl with hL
      · exact absurd hl List.not_mem_nil
      · rw [List.mem_singleton.mp hl]
        show M.SameFace (M.rotBefore (M.pair d))
          (G (((tag4Chain M legs root d base).map (·.2.2)).headD (sweepName base 2 0)))
        rw [← cOut,ga]; exact refl _
    · split_ifs at hl with hfs
      · exact innerF _ aB l hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact innerF _ aB l hl
        · rw [List.mem_singleton.mp hl]
          show M.SameFace (M.rotBefore (M.pair d)) (G (sweepName base 0 1))
          rw [vB]; exact refl _
  have junL : PortsOnFaces M G
      [bundleNode m.1.length ((T.tag4WriteSwept M hostIn legs root stem fringe d base m).crossAt
          (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))) (sweepName base 4 1)
          (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base)),
        unbundleNode m.1.length ((T.tag4WriteSwept M hostIn legs root stem fringe d base m).crossAt
          (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))) (sweepName base 4 0)
          (chainPartner (tag4LoopLinks M hostIn legs root stem fringe d base))
          (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))] := by
    refine (node _ (M.pair (M.pair d)) (col.pairLt _ alt) fun p hp => ?_).append
      (node _ (M.rotBefore (M.pair d)) rba fun p hp => ?_)
    · rcases bundleNode_ports _ _ _ _ p hp with e | e
      · rw [e,vU]; exact refl _
      · rw [chainCross_fst] at e
        obtain ⟨l,hl,e'⟩ := List.mem_map.mp e
        rw [← e']; exact loopOuter l hl
    · rcases unbundleNode_ports _ _ _ _ _ p hp with e | ⟨x,hx,e⟩
      · rw [e,vV]; exact refl _
      · rw [chainCross_fst] at hx
        obtain ⟨l₀,hl₀,rfl⟩ := List.mem_map.mp hx
        obtain ⟨l,hl,e'⟩ := chainPartner_mem _ hl₀
        rw [e,e']; exact loopInner l hl
  refine oldsRen.append ?_
  unfold tag4Junctions petalJunctions
  exact (junP.append junB).append junL

/-- **The fringe leaves after the move of a petal lie on the faces of the mates of their darts
before the cut** (Section 14): a kept leaf keeps its old ribbons; a shifted leaf, on the dart before
`a` in the black face, reads the
renamed old ribbons of the passed leaves, which lie on the face before `a`, the face of the mate of that dart. -/
theorem tag4Face_leaves (W : WrittenData T M m hostIn legs physical old root stem fringe) {d base : ℕ}
    (hb : ∀ e ∈ m.2.1.map Prod.fst, e < base) {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds) {k : ℕ}
    (oB : srcA M d k ∈ M.blackDarts) :
    ∀ f ∈ fringe4 M hostIn stem fringe d base [] k,
      M.SameFace (M.pair (srcA M d k)) (tag4Face M hostIn legs root stem fringe d base rf ds f.input) ∧
      ∀ link ∈ f.links,
        M.SameFace (M.pair (srcA M d k)) (tag4Face M hostIn legs root stem fringe d base rf ds link.1) ∧
          M.SameFace (M.pair (srcA M d k)) (tag4Face M hostIn legs root stem fringe d base rf ds link.2.1) := by
  have col := W.coloured
  obtain ⟨vals,-,-,vσ,-⟩ := tag4Face_values col hostIn stem fringe rf cB
  intro f hf
  unfold fringe4 at hf
  set G := tag4Face M hostIn legs root stem fringe d base rf ds with hG
  set o := srcA M d k with ho
  rcases List.mem_append.mp hf with hf | hf
  · have inR : ∀ x ∈ leafRibbons f, G x = rf x := fun x hx => vals x (hb x ((W.stem_in oB).2 f hf x hx))
    obtain ⟨a₁,a₂⟩ := F.leaves o oB f hf
    have i₁ : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
    have l₁ : ∀ l ∈ f.links, l.1 ∈ leafRibbons f ∧ l.2.1 ∈ leafRibbons f := fun l hl => by
      simp only [leafRibbons,List.mem_cons,List.mem_append,List.mem_flatMap]
      exact ⟨Or.inr (Or.inr (Or.inr ⟨l,hl,by simp⟩)),Or.inr (Or.inr (Or.inr ⟨l,hl,by simp⟩))⟩
    refine ⟨by rw [inR _ i₁]; exact a₁,fun l hl => ?_⟩
    rw [inR _ (l₁ l hl).1,inR _ (l₁ l hl).2]
    exact a₂ l hl
  · split_ifs at hf with fo
    · rw [List.append_nil] at hf
      unfold shifted4 at hf
      split_ifs at hf with hfs
      · exact absurd hf List.not_mem_nil
      · obtain ⟨f₀,hf₀,x,y,rfl,-⟩ := mem_shiftPath _ _ _ f hf
        obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hf₀
        have po : M.rotBefore (M.pair d) = M.pair o :=
          col.rotBefore_eq _ _ (col.pairLt o ((M.mem_blackDarts o).mp oB).1) fo
        have inσ : ∀ e ∈ leafOld g₀, G (tag4Rename M fringe d base e) = M.pair o := fun e he => by
          rw [vσ e (List.mem_flatMap.mpr ⟨g₀,hg₀,he⟩),po]
        refine ⟨by simp only [renameLeaf]; rw [inσ _ List.mem_cons_self]; exact M.sameFace_refl _,fun l hl => ?_⟩
        simp only [renameLeaf,List.mem_map] at hl
        obtain ⟨l₀,hl₀,rfl⟩ := hl
        have y₁ : l₀.1 ∈ leafOld g₀ := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l₀,hl₀,by simp⟩)
        have y₂ : l₀.2.1 ∈ leafOld g₀ := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l₀,hl₀,by simp⟩)
        simp only
        rw [inσ _ y₁,inσ _ y₂]
        exact ⟨M.sameFace_refl _,M.sameFace_refl _⟩
    · exact absurd hf List.not_mem_nil

/-- **The strips on the stems after the move of a petal before the cut** (Section 14): the strip moved onto a
dart of the hub by the clearing of the stem of `P_j` reads its outer ribbon on the face after the dart and writes its
inner ribbon on the face before it, and the old strips keep their faces. -/
theorem tag4Face_stems (W : WrittenData T M m hostIn legs physical old root stem fringe) {d base : ℕ}
    (hb : ∀ e ∈ m.2.1.map Prod.fst, e < base) {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (vb : M.vertex (M.face (M.rot d)) = M.vertex (M.pair d)) {k : ℕ} (oB : srcA M d k ∈ M.blackDarts) :
    ∀ link ∈ stem4 M legs root stem d base k,
      M.SameFace (M.pair (srcA M d k))
        (tag4Face M hostIn legs root stem fringe d base rf ds (if link.2.2.2 then link.2.1 else link.1)) ∧
      M.SameFace (M.rotBefore (srcA M d k))
        (tag4Face M hostIn legs root stem fringe d base rf ds (if link.2.2.2 then link.1 else link.2.1)) := by
  have col := W.coloured
  obtain ⟨vals,-⟩ := tag4Face_values col hostIn stem fringe rf cB
  obtain ⟨-,xK,-,-⟩ := cB.faces col _ (tag4Face M hostIn legs root stem fringe d base rf ds)
    (tag4Face_agreeB hostIn stem fringe rf)
  set G := tag4Face M hostIn legs root stem fringe d base rf ds with hG
  -- the old strips keep their faces
  have viaOld : ∀ o ∈ M.blackDarts, ∀ l ∈ stem o,
      M.SameFace (M.pair o) (G (if l.2.2.2 then l.2.1 else l.1)) ∧
      M.SameFace (M.rotBefore o) (G (if l.2.2.2 then l.1 else l.2.1)) := by
    intro o oB' l hl
    have y₁ := (W.stem_in oB').1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,(by simp : l.1 ∈ [l.1,l.2.1])⟩))
    have y₂ := (W.stem_in oB').1 _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,(by simp : l.2.1 ∈ [l.1,l.2.1])⟩))
    have a := F.anchor col oB' hl
    cases h : l.2.2.2
    · simp only [h,Bool.false_eq_true,↓reduceIte] at a ⊢
      rw [vals _ (hb _ y₁),vals _ (hb _ y₂)]; exact a
    · simp only [h,↓reduceIte] at a ⊢
      rw [vals _ (hb _ y₁),vals _ (hb _ y₂)]; exact a
  intro link hl
  unfold stem4 at hl
  split_ifs at hl with h₀ hX
  · exact absurd hl List.not_mem_nil
  · rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨a,ha,fa,fo⟩ := xK (srcA M d k) ((dsMem _).mpr ⟨oB,hX.1.trans vb.symm,h₀⟩)
      rw [ha,Option.toList_some,List.mem_singleton] at hl
      subst hl
      simp only [Bool.false_eq_true,↓reduceIte]
      exact ⟨fa,by rw [fo]; exact M.sameFace_refl _⟩
    · exact viaOld _ oB link hl
  · exact viaOld _ oB link hl

end Clauses

end SymPlGH.Record.Direct
