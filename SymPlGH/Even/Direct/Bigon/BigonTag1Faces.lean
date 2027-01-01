module

public import SymPlGH.Even.Direct.Bigon.BigonTag1FaceOlds

/-!
# The face assignment after the black bigon move

See Section 14. After the black bigon move the ribbons are
read on the faces of the live map after the cut through `ReplayTable.tag1Face`, and the four face clauses of a written
state hold (`ReplayTable.tag1_faces`): the ribbons of old letters lie on white faces; the ports of every non-physical
node lie on one face (`tag1Write_ports`); a kept fringe leaf keeps its old ribbons on the face of the mate of its dart,
and a leaf slid to the bare corner `bx` or to the end of the host path into `ay` lies on the merged face, which is the
face of `pair bx` and of `rot e` (`tag1_leafFaces`); a strip written by a clearing at a dart reads its outer ribbon on
the face after the dart and writes its inner ribbon on the face before it, and the old strips keep their faces
(`tag1_stemFaces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **A strip written by a clearing at the dart `o`** reads its outer ribbon on the face after `o` and writes its inner
ribbon on the face before `o`. -/
theorem strip_faces {M : LiveMap} {G : ℕ → ℕ} {o r a out : ℕ} {L : List (ℕ × StripLink)} {l : StripLink}
    (hlk : L.lookup r = some (a,out,r,false)) (fa : M.SameFace (M.pair o) (G a)) (fo : G out = M.rotBefore o)
    (hl : l ∈ (L.lookup r).toList) :
    M.SameFace (M.pair o) (G (linkOuter l)) ∧ M.SameFace (M.rotBefore o) (G (linkInner l)) := by
  rw [hlk,Option.toList_some,List.mem_singleton] at hl
  subst hl
  exact ⟨fa,by show M.SameFace _ (G out); rw [fo]; exact M.sameFace_refl _⟩

section Clauses

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M M' : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf} (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
  (bb : M.BlackBigonAt d) {b : ℕ} (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) {midX midY : List ℕ}
  (D : Tag1Darts M legs root d midX midY) (rf : ℕ → ℕ) (col' : M'.Coloured)
  (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)

include W bb step in
/-- **A black dart after the cut reads back to a black survivor `o`**, whose mate and whose dart before it in the
rotation survive as white darts. -/
theorem tag1_survivor {i : ℕ} (hi : i ∈ M'.blackDarts) :
    i < M'.count ∧ (dartCrosswalk M.count (M.bigonErased d)).getD i 0 ∈ M.blackDarts ∧
      (dartCrosswalk M.count (M.bigonErased d)).getD i 0 ≠ d ∧
      (dartCrosswalk M.count (M.bigonErased d)).getD i 0 ≠ M.face d ∧
      M'.pair i = (dartCrosswalk M.count (M.bigonErased d)).idxOf
        (M.pair ((dartCrosswalk M.count (M.bigonErased d)).getD i 0)) ∧
      WhiteSurvivor M d (M.pair ((dartCrosswalk M.count (M.bigonErased d)).getD i 0)) ∧
      WhiteSurvivor M d (M.rotBefore ((dartCrosswalk M.count (M.bigonErased d)).getD i 0)) ∧
      (dartCrosswalk M.count (M.bigonErased d)).idxOf
        (M.rotBefore ((dartCrosswalk M.count (M.bigonErased d)).getD i 0)) ∈ M'.darts ∧
      M'.rot ((dartCrosswalk M.count (M.bigonErased d)).idxOf
        (M.rotBefore ((dartCrosswalk M.count (M.bigonErased d)).getD i 0))) = i := by
  have col := W.coloured
  obtain ⟨ilt,oB,od,oe⟩ := blackBigon_survivor col bb step hi
  set o := (dartCrosswalk M.count (M.bigonErased d)).getD i 0 with ho
  obtain ⟨elt,-,-,-,-,-,-,rpe,rpd,-⟩ := bb.facts col
  obtain ⟨olt,ob⟩ := (M.mem_blackDarts o).mp oB
  have pw := col.pair_white oB
  have rbw := col.rotBefore_white oB
  have rr := (col.rot_rotBefore o olt).2
  have ne₁ : o ≠ M.pair d := fun h => by
    have := col.blackPair d bb.lt; rw [← h,ob,bb.black] at this; cases this
  have ne₂ : o ≠ M.pair (M.face d) := fun h => by
    have := col.blackPair _ elt
    rw [← h,ob,col.blackFace d bb.lt,bb.black] at this; cases this
  have po : WhiteSurvivor M d (M.pair o) := whiteSurvivor_of col bb pw.1 pw.2
    (fun h => od (by have := congrArg M.pair h; rwa [col.pairPair _ olt,col.pairPair _ bb.lt] at this))
    (fun h => oe (by have := congrArg M.pair h; rwa [col.pairPair _ olt,col.pairPair _ elt] at this))
  have rbo : WhiteSurvivor M d (M.rotBefore o) := whiteSurvivor_of col bb rbw.1 rbw.2
    (fun h => oe (by rw [← rr,h,rpd]))
    (fun h => od (by rw [← rr,h,rpe]))
  have memS : ∀ t, WhiteSurvivor M d t → t ∈ dartCrosswalk M.count (M.bigonErased d) := fun t ht =>
    mem_dartCrosswalk.mpr ⟨ht.1,ht.2.2⟩
  have wlt : (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.rotBefore o) < M'.count := by
    rw [step.count]; exact List.idxOf_lt_length_of_mem (memS _ rbo)
  refine ⟨ilt,oB,od,oe,step.pair i ilt,po,rbo,List.mem_range.mpr wlt,?_⟩
  rw [step.rot _ wlt,getD_idxOf (memS _ rbo)]
  show (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonSplice d (M.rot (M.rotBefore o))) = i
  rw [rr,M.bigonSplice_of_ne d o ne₁ ne₂]
  exact step.idxOf_getD (dartCrosswalk_nodup _ _) i ilt

include W bb hb D col' step in
/-- **The fringe leaves after the black bigon move lie on the faces of the mates of their darts** (Section 14):
a kept leaf keeps its old ribbons, which lie on the face of the mate of its dart; a leaf slid to `bx` or to the end of
the host path into `ay` lies on the merged face, which is the face of `pair bx` and of `rot e`. -/
theorem tag1_leafFaces (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (F : StemFaces T M m old stem fringe rf) :
    ∀ i ∈ M'.blackDarts, ∀ f ∈ fringeBigon M hostIn legs root stem fringe d b i,
      M'.SameFace (M'.pair i) (T.tag1Face M m hostIn legs root stem fringe rf d b midX midY f.input) ∧
      ∀ link ∈ f.links, M'.SameFace (M'.pair i) (T.tag1Face M m hostIn legs root stem fringe rf d b midX midY link.1) ∧
        M'.SameFace (M'.pair i) (T.tag1Face M m hostIn legs root stem fringe rf d b midX midY link.2.1) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,inB,-,-,-,-,-,-,-,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨elt,-,-,-,-,-,-,-,-,-⟩ := bb.facts col
  obtain ⟨bxlt,rbx,-⟩ := bb.others col sh
  obtain ⟨y₁U,leavesS,newS,-,-,-,-,mergeF⟩ := tag1_sweepFaces W bb hb D rf col' step F
  set Fn := T.tag1Face M m hostIn legs root stem fringe rf d b midX midY with hFn
  set A₀ := (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d)) with hA₀
  -- the old ribbons of the slid leaves lie on the merged face
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates
    (W.tag1_hrx bb) (W.tag1_hry bb)
  obtain ⟨-,slid⟩ := T.sweep_slidOlds (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St
  have slidOn : ∀ g ∈ tag1SlidU M hostIn legs root stem fringe d b ++ tag1SlidV M hostIn legs root stem fringe d b,
      ∀ y ∈ leafOld g, OnFace M' Fn A₀ y := by
    intro g hg y hy
    rcases slid y (List.mem_flatMap.mpr ⟨g,hg,hy⟩) with h | ⟨k',j,h₁,h₂,-,rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact y₁U
      · obtain ⟨f,hf,hy⟩ := List.mem_flatMap.mp h
        exact (leavesS f hf).2 y hy
    · exact newS k' j h₁ h₂
  -- the merged face at the mates of `bx` and of the black dart before `ay`
  have fbx : M.SameFace (M.pair (M.face d)) (M.pair (M.rotBefore (M.pair (M.face d)))) := by
    have h : M.SameFace (M.pair (M.rotBefore (M.pair (M.face d)))) (M.pair (M.face d)) :=
      ⟨1,by show M.rot (M.pair (M.pair _)) = _; rw [col.pairPair _ bxlt,rbx]⟩
    exact h.symm col (col.pairLt _ bxlt)
  have fpe : M.SameFace (M.pair (M.face d)) (M.pair (M.pair (M.rot (M.face d)))) := by
    rw [col.pairPair _ (col.rotLt _ elt)]
    exact ⟨1,by show M.rot (M.pair (M.pair (M.face d))) = _; rw [col.pairPair _ elt]⟩
  intro i hi f hf
  obtain ⟨-,oB,-,-,pairI,po,-,-,-⟩ := tag1_survivor W bb step hi
  set o := (dartCrosswalk M.count (M.bigonErased d)).getD i 0 with ho
  have atPair : ∀ x, M.SameFace (M.pair o)
      (tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) x) →
      M'.SameFace (M'.pair i) (Fn x) := fun x h => by
    have := (tag1Face_anchor W bb rf col' step (M.pair o) h).1
    rwa [bigonRep_self po,← pairI] at this
  have atMerged : M.SameFace (M.pair (M.face d)) (M.pair o) → ∀ x, OnFace M' Fn A₀ x →
      M'.SameFace (M'.pair i) (Fn x) := fun h x hx => by
    have := (blackRep_merged sh step col col' bb (w := M.face (M.pair d)) (Or.inr h)).2
    rw [bigonRep_self po,← pairI] at this
    exact this.trans hx.1
  suffices key : ∀ x ∈ leafOld f, M'.SameFace (M'.pair i) (Fn x) by
    refine ⟨key _ List.mem_cons_self,fun link hl => ⟨key _ ?_,key _ ?_⟩⟩ <;>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨link,hl,by simp⟩)
  intro x hx
  have hf' : f ∈ tag1Fringe M hostIn legs root stem fringe d b o := hf
  unfold tag1Fringe at hf'
  rcases List.mem_append.mp hf' with hf' | hf'
  · rcases List.mem_append.mp hf' with hf' | hf'
    · -- a leaf slid to `bx`
      split_ifs at hf' with h₁
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
        rw [leafOld_renameAll] at hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        rw [mergeF]
        exact atMerged (by rw [h₁]; exact fbx) y (slidOn g (List.mem_append_right _ hg) y hy)
      · exact absurd hf' List.not_mem_nil
    · -- a kept leaf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
      rw [leafOld_renameAll] at hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have yIn : y ∈ m.2.1.map Prod.fst := (W.stem_in oB).2 g hg y (leafOld_mem_ribbons g y hy)
      have y_old := W.leafOld_old oB y (List.mem_flatMap.mpr ⟨g,hg,hy⟩)
      have yHost : y ≠ hostName (M.name (M.rotBefore (M.pair (M.face d)))) := fun e =>
        T.physicalLetters.2.2 (y_old (T.L.host,false) (by rw [e,W.hostWord _ bxB]; exact List.mem_singleton_self _))
      show M'.SameFace _
        (Fn (tag1Merge M hostIn legs root stem fringe d b (tag1Track M hostIn legs root stem fringe d b y)))
      rw [tag1Rename_fix M hostIn legs root stem fringe d b y (hb y yIn) yHost]
      exact atPair y (tag1_leafSides W bb hb D rf F oB hg hy).1
  · -- a leaf slid to the end of the host path into `ay`
    split_ifs at hf' with h₂
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
      rw [leafOld_renameAll] at hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rw [mergeF]
      exact atMerged (by rw [h₂]; exact fpe) y (slidOn g (List.mem_append_left _ hg) y hy)
    · exact absurd hf' List.not_mem_nil

include W bb hb D col' step in
/-- **The strips on the stems after the black bigon move** (Theorem 14.10): a strip written by a
clearing at a dart reads
its outer ribbon on the face after the dart and writes its inner ribbon on the face before it, and the old strips keep
their faces; after the cut the face before the dart is the face of the dart before it in the rotation. -/
theorem tag1_stemFaces (F : StemFaces T M m old stem fringe rf) :
    ∀ i ∈ M'.blackDarts, ∀ link ∈ stemBigon M hostIn legs root stem fringe d b i, ∃ w ∈ M'.darts, M'.rot w = i ∧
      M'.SameFace (M'.pair i) (T.tag1Face M m hostIn legs root stem fringe rf d b midX midY
        (if link.2.2.2 then link.2.1 else link.1)) ∧
      M'.SameFace w (T.tag1Face M m hostIn legs root stem fringe rf d b midX midY
        (if link.2.2.2 then link.1 else link.2.1)) := by
  have col := W.coloured
  obtain ⟨cAX,cBX,cCX,cAY,cBY,cCY⟩ := D.chains W bb b hb
  set G := tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) with hG
  obtain ⟨-,AXk,-,-⟩ := cAX.faces col _ G (tag1Face₁_agreeAX _)
  obtain ⟨-,BXk,-,-⟩ := cBX.faces col _ G (tag1Face₁_agreeBX W bb hb D _)
  obtain ⟨-,CXk,-,-⟩ := cCX.faces col _ G (tag1Face₁_agreeCX W bb hb D _)
  obtain ⟨-,AYk,-,-⟩ := cAY.faces col _ G (tag1Face₁_agreeAY W bb hb D _)
  obtain ⟨-,BYk,-,-⟩ := cBY.faces col _ G (tag1Face₁_agreeBY W bb hb D _)
  obtain ⟨-,CYk,-,-⟩ := cCY.faces col _ G (tag1Face₁_agreeCY W bb hb D _)
  intro i hi link hl
  obtain ⟨-,oB,od,oe,pairI,po,rbo,wD,wrot⟩ := tag1_survivor W bb step hi
  set o := (dartCrosswalk M.count (M.bigonErased d)).getD i 0 with ho
  -- the faces before the cut
  have mlevel : ∀ l ∈ tag1Stem M hostIn legs root stem fringe d b o,
      M.SameFace (M.pair o) (G (linkOuter l)) ∧ M.SameFace (M.rotBefore o) (G (linkInner l)) := by
    intro l hl
    unfold tag1Stem at hl
    split_ifs at hl with h₁ h₂ h₃ h₄
    · -- the bare corner `bx`: the strip of the clearing that closes the face at `x`
      obtain ⟨a,ha,fa,fo⟩ := CXk o (by rw [h₁]; simp)
      have r : tag1RootCX M legs root stem fringe d b o =
          linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))) := by
        rw [h₁]; simp [tag1RootCX,tag1SideX]
      rw [r] at ha
      exact strip_faces ha fa fo hl
    · -- the bare corner `ay`: the strip of the clearing that closes the face at `y`
      obtain ⟨a,ha,fa,fo⟩ := CYk o (by rw [h₂]; simp)
      have r : tag1RootCY M legs root stem d b o =
          linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) := by
        rw [h₂]; simp [tag1RootCY,tag1SideY]
      rw [r] at ha
      exact strip_faces ha fa fo hl
    · -- a dart at `x`: the strips of the three clearings there, then its old stem
      have oMid : o ∈ midX := by
        have := (D.memX o).mpr ⟨oB,h₃⟩
        simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at this
        rcases this with h | h | h
        · exact absurd h od
        · exact h
        · exact absurd h h₁
      rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl
        · rcases List.mem_append.mp hl with hl | hl
          · obtain ⟨a,ha,fa,fo⟩ := CXk o (List.mem_append_left _ oMid)
            have r : tag1RootCX M legs root stem fringe d b o = clearLeg (tag1ChainBX M legs root stem fringe d b)
                (clearLeg (tag1ChainAX M legs root d b) (root o)) := by
              simp [tag1RootCX,h₁]
            rw [r] at ha
            exact strip_faces ha fa fo hl
          · obtain ⟨a,ha,fa,fo⟩ := BXk o (List.mem_cons_of_mem _ oMid)
            have r : tag1RootBX M legs root stem fringe d b o = clearLeg (tag1ChainAX M legs root d b) (root o) := by
              simp [tag1RootBX,od]
            rw [r] at ha
            exact strip_faces ha fa fo hl
        · obtain ⟨a,ha,fa,fo⟩ := AXk o (List.mem_append_left _ oMid)
          exact strip_faces ha fa fo hl
      · exact tag1_stemSides W bb hb D rf F oB hl
    · -- a dart at `y`: the strips of the three clearings there, then its old stem
      have oMid : o ∈ midY := by
        have := (D.memY o).mpr ⟨oB,h₄⟩
        simp only [List.mem_cons] at this
        rcases this with h | h | h
        · exact absurd h oe
        · exact absurd h h₂
        · exact h
      rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl
        · rcases List.mem_append.mp hl with hl | hl
          · obtain ⟨a,ha,fa,fo⟩ := CYk o (List.mem_cons_of_mem _ oMid)
            have r : tag1RootCY M legs root stem d b o = clearLeg (tag1ChainBY M legs root stem d b)
                (clearLeg (tag1ChainAY M legs root d b) (root o)) := by
              simp [tag1RootCY,h₂]
            rw [r] at ha
            exact strip_faces ha fa fo hl
          · obtain ⟨a,ha,fa,fo⟩ := BYk o (List.mem_append_left _ oMid)
            have r : tag1RootBY M legs root stem d b o = clearLeg (tag1ChainAY M legs root d b) (root o) := by
              simp [tag1RootBY,oe]
            rw [r] at ha
            exact strip_faces ha fa fo hl
        · obtain ⟨a,ha,fa,fo⟩ := AYk o (List.mem_cons_of_mem _ oMid)
          exact strip_faces ha fa fo hl
      · exact tag1_stemSides W bb hb D rf F oB hl
    · exact tag1_stemSides W bb hb D rf F oB hl
  refine ⟨_,wD,wrot,?_,?_⟩
  · have := (tag1Face_anchor W bb rf col' step (M.pair o) (mlevel link hl).1).1
    rwa [bigonRep_self po,← pairI] at this
  · have := (tag1Face_anchor W bb rf col' step (M.rotBefore o) (mlevel link hl).2).1
    rwa [bigonRep_self rbo] at this

end Clauses

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The face assignment after the black bigon move** (Section 14): from the face assignment of the
state before the move, the assignment read after the cut (`tag1Face`, for the black darts of the two endpoints read in
the rotation) is a face assignment of the drawing written by the move, with its non-physical nodes as old nodes and the
stems and fringe leaves after the move. -/
theorem tag1_faces (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (rf : ℕ → ℕ) (F : StemFaces T M m old stem fringe rf) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    ∃ ribbonFace : ℕ → ℕ, StemFaces T M' (T.tag1Write M hostIn legs root stem fringe d b m)
      (T.nonPhys (T.tag1Write M hostIn legs root stem fringe d b m).2.2)
      (stemBigon M hostIn legs root stem fringe d b) (fringeBigon M hostIn legs root stem fringe d b) ribbonFace := by
  obtain ⟨midX,midY,D⟩ := W.tag1_darts bb
  exact ⟨T.tag1Face M m hostIn legs root stem fringe rf d b midX midY,
    fun _ _ _ _ => blackRep_white step (blackCut_mates W.shored W.coloured bb).1 _,
    tag1Write_ports W bb hb D rf col' step F oldNP oldPorts,
    tag1_leafFaces W bb hb D rf col' step mates F,
    tag1_stemFaces W bb hb D rf col' step F⟩

end ReplayTable

end SymPlGH.Record.Direct
