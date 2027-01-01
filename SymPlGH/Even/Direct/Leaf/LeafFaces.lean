module

public import SymPlGH.Even.Direct.Leaf.LeafFaceWriter

/-!
# The face assignment after the black leaf petal

See Section 14. After the black leaf petal at a hub of degree
at least three the ribbons are read on the faces of the live map after the cut through `ReplayTable.tag2Face`, and the
four face clauses of a written state hold, with the clause of the grafted decoders: the ribbons of old letters lie on
white faces; the ports of every non-physical node lie on one face (`tag2WriteHub_ports`); a kept fringe leaf keeps its
old ribbons on the face of the mate of its dart, and a leaf slid to the bare corner `ay` lies on the white face, which
is the face of the mate of `pair (rot e)` (`tag2_leafFaces`); a strip written by a clearing at the hub reads its outer
ribbon on the face after its dart and writes its inner ribbon on the face before it, and the old strips keep their
faces (`tag2_stemFaces`); the old ribbons of the grafted decoders lie on the white face (`tag2_graftFaces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The strip of a clearing chain at a leg reads a wire of the chain and writes one of its outputs. -/
theorem clearLinks_lookup_wires : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)) (r : ℕ) (l : StripLink),
    (clearLinks yIn ts).lookup r = some l → l.1 ∈ yIn :: ts.map (·.2.2) ∧ l.2.1 ∈ ts.map (·.2.2)
  | _, [], r, l, h => by simp [clearLinks] at h
  | yIn, (o,f,w) :: ts, r, l, h => by
      by_cases hr : r = o
      · subst hr
        simp [clearLinks] at h
        subst h
        simp
      · rw [clearLinks_lookup_ne yIn o f w ts r hr] at h
        obtain ⟨h₁,h₂⟩ := clearLinks_lookup_wires w ts r l h
        exact ⟨List.mem_cons_of_mem _ h₁,List.mem_cons_of_mem _ h₂⟩

/-- The links found by the clearing lookup have their `y`-names among the chain wires. -/
theorem clearLinks_toList_wires (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)) (r : ℕ) :
    ∀ l ∈ ((clearLinks yIn ts).lookup r).toList, l.1 ∈ yIn :: ts.map (·.2.2) ∧ l.2.1 ∈ ts.map (·.2.2) := by
  intro l hl
  cases h : (clearLinks yIn ts).lookup r with
  | none => simp [h] at hl
  | some l' =>
      rw [h,Option.toList_some,List.mem_singleton] at hl
      rw [hl]
      exact clearLinks_lookup_wires yIn ts r l' h

/-- **The old ribbons of the decoders grafted by the sweep of a black leaf petal**: old ribbons of the interval, the
wire `y₂` at the start, or names of the steps of the sweep. -/
theorem sweepGraftsV_olds (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (y₂ vIn : ℕ),
    ∀ g ∈ sweepGraftsV s base n k fs y₂ vIn, ∀ x ∈ g.oldRibbons,
      x ∈ fs.flatMap leafOld ∨ x = y₂ ∨ ∃ k' j, k ≤ k' ∧ k' < k + 2 * n ∧ x = sweepName base k' j := by
  intro n
  induction n with
  | zero => intro k fs y₂ vIn g hg; simp [sweepGraftsV] at hg
  | succ n ih =>
      intro k fs y₂ vIn g hg x hx
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepGraftsV] at hg
      by_cases hs : f.shore = s
      · simp only [sweepGraftsV,hs,↓reduceIte] at hg
        rcases ih (k+1) rest y₂ vIn g hg x hx with h | h | ⟨k',j,h₁,h₂,e⟩
        · obtain ⟨g',hg',hx'⟩ := List.mem_flatMap.mp h
          exact Or.inl (List.mem_flatMap.mpr ⟨g',List.mem_cons_of_mem _ hg',hx'⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨k',j,by omega,by omega,e⟩)
      · simp only [sweepGraftsV,hs,↓reduceIte,List.mem_cons] at hg
        rcases hg with rfl | hg
        · -- the graft of `f`, its chain extended by the strip of the pass and the strip cut from `y₂`
          simp only [GraftedDecoder.oldRibbons,graftOf,passedLeaf,List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inl (List.mem_flatMap.mpr ⟨f,List.mem_cons_self,List.mem_cons_self⟩)
          have hx' : x ∈ chainYs (revLinks f.leg (ReplayTable.passLinks rest f.links (sweepName base k 3)
              (sweepName base k 4) (sweepName base k 5) ++
                [(sweepName base (k+1) 0,y₂,sweepName base (k+1) 1,true)])) := hx
          rw [(revLinks_ys _ _).mem_iff] at hx'
          have old : x ∈ f.links.flatMap (fun l => [l.1,l.2.1]) →
              x ∈ (f :: rest).flatMap leafOld ∨ x = y₂ ∨
                ∃ k' j, k ≤ k' ∧ k' < k + 2 * (n + 1) ∧ x = sweepName base k' j := fun h =>
            Or.inl (List.mem_flatMap.mpr ⟨f,List.mem_cons_self,List.mem_cons_of_mem _ h⟩)
          unfold ReplayTable.passLinks at hx'
          split_ifs at hx'
          · simp only [chainYs,List.flatMap_append,List.mem_append,List.flatMap_cons,List.flatMap_nil,
              List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at hx'
            rcases hx' with hx' | rfl | rfl
            · exact old hx'
            · exact Or.inr (Or.inr ⟨k+1,0,by omega,by omega,rfl⟩)
            · exact Or.inr (Or.inl rfl)
          · simp only [chainYs,List.flatMap_append,List.mem_append,List.flatMap_cons,List.flatMap_nil,
              List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at hx'
            rcases hx' with (hx' | rfl | rfl) | rfl | rfl
            · exact old hx'
            · exact Or.inr (Or.inr ⟨k,4,le_rfl,by omega,rfl⟩)
            · exact Or.inr (Or.inr ⟨k,5,le_rfl,by omega,rfl⟩)
            · exact Or.inr (Or.inr ⟨k+1,0,by omega,by omega,rfl⟩)
            · exact Or.inr (Or.inl rfl)
        · rcases ih (k+2) _ (sweepName base (k+1) 0) _ g hg x hx with h | h | ⟨k',j,h₁,h₂,e⟩
          · -- an old ribbon of the rest of the interval, renamed by the pass at the step `k`
            obtain ⟨g',hg',hx'⟩ := List.mem_flatMap.mp h
            obtain ⟨g₀,-,eg⟩ := shift_mem (sweepPassName base k rest) f.hostOut rest f.hostIn g' hg'
            rw [eg] at hx'
            have hx'' : x ∈ leafOld (renameLeaf (sweepPassName base k rest) g₀) := hx'
            rw [leafOld_renameLeaf] at hx''
            obtain ⟨y,-,rfl⟩ := List.mem_map.mp hx''
            exact Or.inr (Or.inr ⟨k,6 + (rest.flatMap leafOld).idxOf y,le_rfl,by omega,rfl⟩)
          · exact Or.inr (Or.inr ⟨k+1,0,by omega,by omega,h⟩)
          · exact Or.inr (Or.inr ⟨k',j,by omega,by omega,e⟩)

section Faces

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M M' : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf} (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
  (bl : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d) {b : ℕ} (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
  {midY : List ℕ} (D : HubDarts M legs root d midY) (rf : ℕ → ℕ)
  (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)

include W bl hub hb D step in
/-- **The fringe leaves after the black leaf petal lie on the faces of the mates of their darts** (Section 14):
a kept leaf keeps its old ribbons, which lie on the face of the mate of its dart; a leaf slid to the bare corner `ay`
lies on the white face of the petal, which is the face of `rot e`, the mate of `pair (rot e)`. -/
theorem tag2_leafFaces (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (F : StemFaces T M m old stem fringe rf) :
    ∀ i ∈ M'.blackDarts, ∀ f ∈ fringePetal M hostIn legs root stem fringe d b i,
      M'.SameFace (M'.pair i) (T.tag2Face M m hostIn legs root stem fringe rf d b midY f.input) ∧
      ∀ link ∈ f.links, M'.SameFace (M'.pair i) (T.tag2Face M m hostIn legs root stem fringe rf d b midY link.1) ∧
        M'.SameFace (M'.pair i) (T.tag2Face M m hostIn legs root stem fringe rf d b midY link.2.1) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,elt,-,-,-,-,-,-,-⟩ := bl.facts col sh
  obtain ⟨-,-,sE,-,-,-⟩ := blackLeaf_whiteFace col sh bl
  obtain ⟨y₁U,leavesS,low,-,-,-,mergeF⟩ := tag2_sweepFaces W bl hub hb D rf step F
  set Fn := T.tag2Face M m hostIn legs root stem fringe rf d b midY with hFn
  set A₀ := (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d (M.pair d)) with hA₀
  have onA : ∀ x, Fn x = A₀ → OnFace M' Fn A₀ x := fun x h => by
    rw [OnFace,h]; exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
  have ge := tag2StepY_ge M hostIn fringe d b
  -- the old ribbons of the slid leaves lie on the white face
  obtain ⟨-,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates
    (W.tag2_hry bl hub)
  obtain ⟨-,slid⟩ := T.sweep2_slidOlds (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St
  have slidOn : ∀ g ∈ tag2SlidU M hostIn legs root stem fringe d b, ∀ y ∈ leafOld g, OnFace M' Fn A₀ y := by
    intro g hg y hy
    rcases slid y (List.mem_flatMap.mpr ⟨g,hg,hy⟩) with h | ⟨k',j,h₁,h₂,-,rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact y₁U
      · obtain ⟨f,hf,hy⟩ := List.mem_flatMap.mp h
        exact (leavesS f hf).2 y hy
    · exact onA _ (low k' j (by omega) (by omega) (by omega))
  intro i hi f hf
  obtain ⟨oB,-,-,pa,-⟩ := blackLeaf_cutAnchors col sh bl hub step hi
  set o := (dartCrosswalk M.count (M.vertexErased d)).getD i 0 with ho
  suffices key : ∀ x ∈ leafOld f, M'.SameFace (M'.pair i) (Fn x) by
    refine ⟨key _ List.mem_cons_self,fun link hl => ⟨key _ ?_,key _ ?_⟩⟩ <;>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨link,hl,by simp⟩)
  intro x hx
  have hf' : f ∈ tag2Fringe M hostIn legs root stem fringe d b o := hf
  unfold tag2Fringe at hf'
  rcases List.mem_append.mp hf' with hf' | hf'
  · -- a kept leaf
    exact pa _ (tag2_leafSides W bl hub hb D rf F oB hf' hx).1
  · -- a leaf slid to the bare corner `ay`
    split_ifs at hf' with h₁
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
      rw [leafOld_renameAll] at hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rw [mergeF]
      have atA : M'.SameFace (M'.pair i) A₀ := pa _ (by
        rw [h₁,col.pairPair _ (col.rotLt _ elt)]
        exact sE.symm col (col.pairLt d bl.lt))
      exact atA.trans (slidOn g hg y hy).1
    · exact absurd hf' List.not_mem_nil

include W bl hub hb D step in
/-- **The strips on the stems after the black leaf petal** (Theorem 14.10): a strip written by a
clearing at the hub reads
its outer ribbon on the face after its dart and writes its inner ribbon on the face before it, and the old strips keep
their faces; after the cut the face before the dart is the face of the dart before it in the rotation. -/
theorem tag2_stemFaces (F : StemFaces T M m old stem fringe rf) :
    ∀ i ∈ M'.blackDarts, ∀ link ∈ stemPetal M hostIn legs root stem fringe d b i, ∃ w ∈ M'.darts, M'.rot w = i ∧
      M'.SameFace (M'.pair i) (T.tag2Face M m hostIn legs root stem fringe rf d b midY
        (if link.2.2.2 then link.2.1 else link.1)) ∧
      M'.SameFace w (T.tag2Face M m hostIn legs root stem fringe rf d b midY
        (if link.2.2.2 then link.1 else link.2.1)) := by
  have col := W.coloured
  obtain ⟨cAY,cBY,cCY⟩ := D.chains W bl hub b hb (tag2StepY M hostIn fringe d b)
  set G := tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b) with hG
  obtain ⟨-,AYk,-,-⟩ := cAY.faces col _ G (tag2Face₁_agreeAY _)
  obtain ⟨-,BYk,-,-⟩ := cBY.faces col _ G (tag2Face₁_agreeBY W bl hub hb D _)
  obtain ⟨-,CYk,-,-⟩ := cCY.faces col _ G (tag2Face₁_agreeCY W bl hub hb D _)
  intro i hi link hl
  obtain ⟨oB,-,oe,pa,w,wD,wr,ra⟩ := blackLeaf_cutAnchors col W.shored bl hub step hi
  set o := (dartCrosswalk M.count (M.vertexErased d)).getD i 0 with ho
  have mlevel : ∀ l ∈ tag2Stem M hostIn legs root stem fringe d b o,
      M.SameFace (M.pair o) (G (linkOuter l)) ∧ M.SameFace (M.rotBefore o) (G (linkInner l)) := by
    intro l hl
    unfold tag2Stem at hl
    split_ifs at hl with h₁ h₂
    · -- the bare corner `ay`: the strip of the clearing that closes the face
      obtain ⟨a,ha,fa,fo⟩ := CYk o (by rw [h₁]; simp)
      have r : tag1RootCY M legs root stem d b o =
          linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) := by
        rw [h₁]; simp [tag1RootCY,tag1SideY]
      rw [r] at ha
      exact strip_faces ha fa fo hl
    · -- a dart at the hub: the strips of the three clearings there, then its old stem
      have oMid : o ∈ midY := by
        have := (D.memY o).mpr ⟨oB,h₂⟩
        simp only [List.mem_cons] at this
        rcases this with h | h | h
        · exact absurd h oe
        · exact absurd h h₁
        · exact h
      rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl
        · rcases List.mem_append.mp hl with hl | hl
          · obtain ⟨a,ha,fa,fo⟩ := CYk o (List.mem_cons_of_mem _ oMid)
            have r : tag1RootCY M legs root stem d b o = clearLeg (tag1ChainBY M legs root stem d b)
                (clearLeg (tag1ChainAY M legs root d b) (root o)) := by
              simp [tag1RootCY,h₁]
            rw [r] at ha
            exact strip_faces ha fa fo hl
          · obtain ⟨a,ha,fa,fo⟩ := BYk o (List.mem_append_left _ oMid)
            have r : tag1RootBY M legs root stem d b o = clearLeg (tag1ChainAY M legs root d b) (root o) := by
              simp [tag1RootBY,oe]
            rw [r] at ha
            exact strip_faces ha fa fo hl
        · obtain ⟨a,ha,fa,fo⟩ := AYk o (List.mem_cons_of_mem _ oMid)
          exact strip_faces ha fa fo hl
      · exact tag2_stemSides W bl hub hb D rf F oB hl
    · exact tag2_stemSides W bl hub hb D rf F oB hl
  have hl' : link ∈ tag2Stem M hostIn legs root stem fringe d b o := hl
  exact ⟨w,wD,wr,pa _ (mlevel link hl').1,ra _ (mlevel link hl').2⟩

include W bl hub hb D step in
/-- **The old ribbons of the grafted decoders lie on the white face** (Lemma 14.9): old ribbons of the interval, the
wire of the strip of the leaf at the start of the sweep, names of the steps of the sweep and wires of the clearing of
the stem of the leaf, all read at the reading `A₀` of `pair d`. -/
theorem tag2_graftFaces (F : StemFaces T M m old stem fringe rf)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d)) :
    ∀ g ∈ graftsPetal M hostIn legs root stem fringe d b, ∀ x ∈ g.oldRibbons,
      OnFace M' (T.tag2Face M m hostIn legs root stem fringe rf d b midY)
        ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d (M.pair d))) x := by
  obtain ⟨-,leavesS,low,-,-,-,-⟩ := tag2_sweepFaces W bl hub hb D rf step F
  set Fn := T.tag2Face M m hostIn legs root stem fringe rf d b midY with hFn
  set A₀ := (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d (M.pair d)) with hA₀
  have onA : ∀ x, Fn x = A₀ → OnFace M' Fn A₀ x := fun x h => by
    rw [OnFace,h]; exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
  have nb : ¬ ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d) := fun h => by
    obtain ⟨f,hf,hs⟩ := graft
    exact hs (h f hf)
  have eK : tag2StepY M hostIn fringe d b = 8 + 2 * (tag1Interval M hostIn fringe d b).length + 1 :=
    ite_eq_right nb
  intro g hg x hx
  unfold graftsPetal at hg
  obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
  have viaG₀ : ∀ y ∈ g₀.oldRibbons, OnFace M' Fn A₀ y := by
    intro y hy
    rcases sweepGraftsV_olds _ b _ 8 _ _ _ g₀ hg₀ y hy with h | rfl | ⟨k',j,h₁,h₂,rfl⟩
    · obtain ⟨f,hf,hy⟩ := List.mem_flatMap.mp h
      exact (leavesS f hf).2 y hy
    · exact onA _ (low 1 2 (by omega) (by omega) (by omega))
    · exact onA _ (low k' j (by omega) (by omega) (by omega))
  simp only [clearGraft,GraftedDecoder.oldRibbons,List.flatMap_append,List.mem_cons,List.mem_append] at hx
  rcases hx with rfl | hx | hx
  · exact viaG₀ _ List.mem_cons_self
  · -- the strip moved onto the leg of the graft by the clearing of the stem of the leaf
    obtain ⟨l,hl,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨w₁,w₂⟩ := clearLinks_toList_wires _ _ _ l hl
    rw [revChain_out] at w₁ w₂
    have wires := clearChain_wires b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
      (petalLegsV M hostIn legs root stem fringe d b)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · obtain ⟨j,e,-⟩ := wires _ w₁
      rw [e]; exact onA _ (low _ j (by omega) (by omega) (by omega))
    · obtain ⟨j,e,-⟩ := wires _ (List.mem_cons_of_mem _ w₂)
      rw [e]; exact onA _ (low _ j (by omega) (by omega) (by omega))
  · obtain ⟨l,hl,hx⟩ := List.mem_flatMap.mp hx
    exact viaG₀ x (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,hx⟩))

end Faces

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The face assignment after the black leaf petal at a hub of degree at least three**
(Section 14): from the face assignment of the state before the move, the assignment read after the cut (`tag2Face`) is a
face assignment of the drawing written by the move, with its non-physical nodes as old nodes and the stems and fringe
leaves after the move, and the old ribbons of the decoders grafted onto one detached COPY node lie on one face. -/
theorem tag2WriteHub_faces (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (rf : ℕ → ℕ) (F : StemFaces T M m old stem fringe rf)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∃ ribbonFace : ℕ → ℕ,
      StemFaces T M' (T.tag2WriteHub M hostIn legs root stem fringe d b m)
        (T.nonPhys (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.2)
        (stemPetal M hostIn legs root stem fringe d b) (fringePetal M hostIn legs root stem fringe d b) ribbonFace ∧
      ∀ legs' ∈ detachedPetal M hostIn legs root stem fringe d b, ∀ g ∈ graftsPetal M hostIn legs root stem fringe d b,
        ∀ g' ∈ graftsPetal M hostIn legs root stem fringe d b, g.root ∈ legs' → g'.root ∈ legs' →
        ∀ x ∈ g.oldRibbons, ∀ x' ∈ g'.oldRibbons, M'.SameFace (ribbonFace x) (ribbonFace x') := by
  obtain ⟨midY,D⟩ := W.hub_darts bl hub
  refine ⟨T.tag2Face M m hostIn legs root stem fringe rf d b midY,
    ⟨fun _ _ _ _ => leafRep_white W.coloured W.shored bl hub step _,
      tag2WriteHub_ports W bl hub hb D rf step F oldNP oldPorts,
      tag2_leafFaces W bl hub hb D rf step mates F,
      tag2_stemFaces W bl hub hb D rf step F⟩,?_⟩
  intro legs' hl g hg g' hg' _ _ x hx x' hx'
  by_cases bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d)
  · unfold detachedPetal at hl
    rw [ite_eq_left bare] at hl
    exact absurd hl List.not_mem_nil
  · have graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d) := by
      by_contra hc
      exact bare fun f hf => Classical.byContradiction fun hs => hc ⟨f,hf,hs⟩
    exact (OnFace.pair (tag2_graftFaces W bl hub hb D rf step F graft g hg x hx)
      (tag2_graftFaces W bl hub hb D rf step F graft g' hg' x' hx')).1

end ReplayTable

end SymPlGH.Record.Direct
