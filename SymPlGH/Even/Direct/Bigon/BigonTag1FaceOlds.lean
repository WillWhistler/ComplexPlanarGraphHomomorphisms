module

public import SymPlGH.Even.Direct.Bigon.BigonTag1FaceWires
public import SymPlGH.Even.Direct.Bigon.BigonPortFaces
public import SymPlGH.Even.Direct.BlackBigonCutFaces
public import SymPlGH.Even.Direct.StemPassSep

/-!
# The grouping junctions of the black bigon move on one face

See Section 14. After the cut the ribbons are read at the first white
survivor of the face of their face before the cut (`ReplayTable.tag1Face`). The faces of the two mates `pair d` and
`pair e` of the black bigon merge (`tag1Face_merged`), and darts on one face stay on one face (`tag1Face_anchor`). Every
grouping junction written by the move has its ports on one face: the pass of the corner of `d` and the first clearing at
each endpoint read the faces of `pair d` and `pair e`, the clearing of the bare corner `bx` unbundles on the face before
`bx`, the clearing of `ay` bundles on the face after `ay`, and the sweep and the closing of the face stay in the merged
face (`tag1Prepare_ports`, `tag1Write_ports`). The old nodes keep their faces, as do the old ribbons of the stems and of
the fringe leaves, under every face assignment that reads the old ribbons at their faces (`StemFaces.oldPorts_of`,
`StemFaces.stemSides_of`, `StemFaces.leafSides_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The face assignment after the black bigon move** (Section 14): the assignment before the cut, read after
the cut at the first white survivor of each face. -/
def tag1Face (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (rf : ℕ → ℕ) (d b : ℕ) (midX midY : List ℕ) (x : ℕ) :
    ℕ :=
  (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d (M.face (M.pair d))
    (tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) x))

end ReplayTable

section OldSides

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M M' : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}

/-- **The old ribbons of a stem keep their faces** (Theorem 14.10) under every face assignment `G` that reads each old
ribbon of the drawing at its face: the outer one on the face after the dart, the inner one on the face before it. -/
theorem StemFaces.stemSides_of (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (F : StemFaces T M m old stem fringe rf) {G : ℕ → ℕ}
    (hG : ∀ {x}, x ∈ m.2.1.map Prod.fst → (∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters) → G x = rf x)
    {k : ℕ} (hk : k ∈ M.blackDarts) {l : StripLink} (hl : l ∈ stem k) :
    M.SameFace (M.pair k) (G (linkOuter l)) ∧ M.SameFace (M.rotBefore k) (G (linkInner l)) := by
  have cw := (W.chains k hk).2 l hl
  have in₁ : l.1 ∈ m.2.1.map Prod.fst :=
    (W.stem_in hk).1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
  have in₂ : l.2.1 ∈ m.2.1.map Prod.fst :=
    (W.stem_in hk).1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
  have o₁ := hG in₁ cw.2.1
  have o₂ := hG in₂ (by rw [cw.1]; exact cw.2.1)
  have go : G (linkOuter l) = rf (linkOuter l) := by
    rcases linkOuter_mem l with e | e <;> rw [e] <;> assumption
  have gi : G (linkInner l) = rf (linkInner l) := by
    rcases linkInner_mem l with e | e <;> rw [e] <;> assumption
  rw [go,gi]
  exact F.sides W.coloured hk hl

/-- **The old ribbons of a fringe leaf keep their faces** (Section 14) under every face assignment
`G` that reads each old
ribbon of the drawing at its face: on the face of the mate of its dart. -/
theorem StemFaces.leafSides_of (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (F : StemFaces T M m old stem fringe rf) {G : ℕ → ℕ}
    (hG : ∀ {x}, x ∈ m.2.1.map Prod.fst → (∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters) → G x = rf x)
    {k : ℕ} (hk : k ∈ M.blackDarts) {f : FringeLeaf} (hf : f ∈ fringe k) {x : ℕ} (hx : x ∈ leafOld f) :
    M.SameFace (M.pair k) (G x) ∧ G x = rf x := by
  have xin : x ∈ m.2.1.map Prod.fst := (W.stem_in hk).2 f hf x (leafOld_mem_ribbons f x hx)
  have e := hG xin (W.leafOld_old hk x (List.mem_flatMap.mpr ⟨f,hf,hx⟩))
  refine ⟨?_,e⟩
  rw [e]
  obtain ⟨a,c⟩ := F.leaves k hk f hf
  simp only [leafOld,List.mem_cons,List.mem_flatMap,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | ⟨l,hl,rfl | rfl⟩
  · exact a
  · exact (c l hl).1
  · exact (c l hl).2

/-- **The old nodes keep their ports on one face** (Section 14) under every face assignment `G` that
reads each old ribbon
of the drawing at its face, read after the cut through a map `R` keeping darts on one face on one face: their ports
carry old words. -/
theorem StemFaces.oldPorts_of (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (F : StemFaces T M m old stem fringe rf) {G R : ℕ → ℕ}
    (hG : ∀ {x}, x ∈ m.2.1.map Prod.fst → (∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters) → G x = rf x)
    (hR : ∀ {a a'}, M.SameFace a a' → M'.SameFace (R a) (R a')) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    PortsOnFaces M' (fun x => R (G x)) (T.nonPhys m.2.2) := by
  refine PortsOnFaces.of_perm ?_ (T.nonPhys_written W oldNP)
  intro v hv p hp p' hp'
  have vIn : v ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ hv)
  show M'.SameFace (R (G p.1)) (R (G p'.1))
  rw [hG (W.wf.ports v vIn p hp) (oldPorts v hv p hp),hG (W.wf.ports v vIn p' hp') (oldPorts v hv p' hp')]
  exact hR (F.olds v hv p hp p' hp')

end OldSides

section Faces

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M M' : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf} (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
  (bb : M.BlackBigonAt d) {b : ℕ} (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) {midX midY : List ℕ}
  (D : Tag1Darts M legs root d midX midY) (rf : ℕ → ℕ) (col' : M'.Coloured)
  (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)

include W bb col' step in
/-- A ribbon on the face of `pair d` or of `pair e` before the cut lies on the merged face after it. -/
theorem tag1Face_merged {x : ℕ}
    (h : M.SameFace (M.pair d) (tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) x) ∨
      M.SameFace (M.pair (M.face d))
        (tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) x)) :
    OnFace M' (T.tag1Face M m hostIn legs root stem fringe rf d b midX midY)
      ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d))) x :=
  blackRep_merged W.shored step W.coloured col' bb h

include W bb col' step in
/-- A ribbon on the face of a dart `c` before the cut lies on the face of the reading of `c` after it. -/
theorem tag1Face_anchor (c : ℕ) {x : ℕ}
    (h : M.SameFace c (tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) x)) :
    OnFace M' (T.tag1Face M m hostIn legs root stem fringe rf d b midX midY)
      ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d (M.face (M.pair d)) c)) x :=
  blackRep_anyFace W.shored step W.coloured col' bb h

include W bb in
/-- A ribbon read on `pair d` before the cut is read at the face successor of `pair d` after it. -/
theorem tag1Face_pairD {x : ℕ}
    (h : tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) x = M.pair d) :
    T.tag1Face M m hostIn legs root stem fringe rf d b midX midY x =
      (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d)) := by
  unfold tag1Face
  rw [h,bigonRep_mate W.shored W.coloured bb (Or.inl rfl)]

include W bb hb D in
/-- An old ribbon of the drawing of old letters keeps its face before the cut. -/
theorem tag1Face₁_old {x : ℕ} (hx : x ∈ m.2.1.map Prod.fst) (hw : ∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters) :
    tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) x = rf x := by
  rw [tag1Face₁_off W bb hb D _ x (Or.inl (hb x hx))]
  unfold tag1Face₀
  refine ite_eq_left ⟨hb x hx,fun e => ?_⟩
  exact T.physicalLetters.2.2 (hw (T.L.host,false) (by rw [e]; exact List.mem_singleton_self _))

include W bb hb D in
/-- A host ribbon of the drawing is read on `pair d` before the cut. -/
theorem tag1Face₁_host {x : ℕ} (hx : x ∈ m.2.1.map Prod.fst) (hw : macroWord m x = [(T.L.host,false)]) :
    tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) x = M.pair d := by
  rw [tag1Face₁_off W bb hb D _ x (Or.inl (hb x hx))]
  unfold tag1Face₀
  exact ite_eq_right fun h => h.2 hw

include W bb hb D in
/-- A name of a step without clearing, or with an odd slot, is read on `pair d` before the cut. -/
theorem tag1Face₁_step (K' j : ℕ)
    (h : (K' ≠ 2 ∧ K' ≠ 3 ∧ K' ≠ tag1CloseStep M hostIn fringe d b ∧ K' ≠ 5 ∧ K' ≠ 6 ∧
      K' ≠ tag1CloseStep M hostIn fringe d b + 1) ∨ j % 2 = 1) :
    tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) (sweepName b K' j) = M.pair d := by
  rw [tag1Face₁_off W bb hb D _ _ (Or.inr ⟨K',j,rfl,h⟩)]
  unfold tag1Face₀
  exact ite_eq_right fun h' => by have := sweepName_ge b K' j; omega

include W bb hb D col' step in
/-- **The old nodes keep their ports on one face** (Section 14): their ports carry old words below the base. -/
theorem tag1_oldPorts (F : StemFaces T M m old stem fringe rf) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    PortsOnFaces M' (T.tag1Face M m hostIn legs root stem fringe rf d b midX midY) (T.nonPhys m.2.2) :=
  F.oldPorts_of W (G := tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b))
    (R := fun a => (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d (M.face (M.pair d)) a))
    (fun hx hw => tag1Face₁_old W bb hb D rf hx hw)
    (fun h => (blackRep_anyFace W.shored step W.coloured col' bb h).1) oldNP oldPorts

include W bb hb D in
/-- **The old ribbons of a stem keep their faces before the cut** (Theorem 14.10): the outer one on
the face after the dart,
the inner one on the face before it. -/
theorem tag1_stemSides (F : StemFaces T M m old stem fringe rf) {k : ℕ} (hk : k ∈ M.blackDarts) {l : StripLink}
    (hl : l ∈ stem k) :
    M.SameFace (M.pair k)
        (tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) (linkOuter l)) ∧
      M.SameFace (M.rotBefore k)
        (tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) (linkInner l)) :=
  F.stemSides_of W (fun hx hw => tag1Face₁_old W bb hb D rf hx hw) hk hl

include W bb hb D in
/-- **The old ribbons of a fringe leaf keep their faces before the cut** (Section 14): on the face of the mate of its
dart. -/
theorem tag1_leafSides (F : StemFaces T M m old stem fringe rf) {k : ℕ} (hk : k ∈ M.blackDarts) {f : FringeLeaf}
    (hf : f ∈ fringe k) {x : ℕ} (hx : x ∈ leafOld f) :
    M.SameFace (M.pair k) (tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) x) ∧
      tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) x = rf x :=
  F.leafSides_of W (fun hx hw => tag1Face₁_old W bb hb D rf hx hw) hk hf hx

include W bb hb D col' step in
/-- **The junctions of the preparation have their ports on one face** (Section 14): the pass of the corner of
`d` and the first clearing at each endpoint read the faces of `pair d` and `pair e`, which merge; the clearing of `bx`
bundles on the face of `pair e` and unbundles on the face before `bx`; the clearing of `ay` bundles on the face after
`ay` and unbundles on the face of `pair e`. -/
theorem tag1Prepare_ports (F : StemFaces T M m old stem fringe rf) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    PortsOnFaces M' (T.tag1Face M m hostIn legs root stem fringe rf d b midX midY)
      (T.nonPhys (T.tag1Prepare M hostIn legs root stem fringe d b m).2.2) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,inB,-,-,-,-,-,-,-,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨elt,-,-,pd,pe,-,-,rpe,rpd,-⟩ := bb.facts col
  obtain ⟨bxlt,rbx,-⟩ := bb.others col sh
  obtain ⟨cAX,cBX,-,cAY,cBY,-⟩ := D.chains W bb b hb
  obtain ⟨-,-,-,ndAY,-,-⟩ := T.tag1_nds M m hostIn legs physical old root stem fringe W d bb b hb (W.tag1_hrx bb)
    (W.tag1_hry bb)
  set G := tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) with hG
  set Fn := T.tag1Face M m hostIn legs root stem fringe rf d b midX midY with hFn
  set A₀ := (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d)) with hA₀
  obtain ⟨AXB,AXk,-,AXout⟩ := cAX.faces col _ G (tag1Face₁_agreeAX _)
  obtain ⟨BXB,-,-,BXout⟩ := cBX.faces col _ G (tag1Face₁_agreeBX W bb hb D _)
  obtain ⟨AYB,AYk,-,AYout⟩ := cAY.faces col _ G (tag1Face₁_agreeAY W bb hb D _)
  obtain ⟨BYB,-,-,BYout⟩ := cBY.faces col _ G (tag1Face₁_agreeBY W bb hb D _)
  -- the faces around the bigon
  have pde : M.rotBefore d = M.pair (M.face d) := col.rotBefore_eq d _ pe rpe
  have ped : M.rotBefore (M.face d) = M.pair d := col.rotBefore_eq _ _ pd rpd
  have ray : M.rotBefore (M.rot (M.rot (M.face d))) = M.rot (M.face d) := col.rotBefore_eq _ _ (col.rotLt _ elt) rfl
  have fpe : M.SameFace (M.pair (M.face d)) (M.rot (M.face d)) :=
    ⟨1,by show M.rot (M.pair (M.pair (M.face d))) = _; rw [col.pairPair _ elt]⟩
  have fbx : M.SameFace (M.pair (M.face d)) (M.pair (M.rotBefore (M.pair (M.face d)))) := by
    have h : M.SameFace (M.pair (M.rotBefore (M.pair (M.face d)))) (M.pair (M.face d)) :=
      ⟨1,by show M.rot (M.pair (M.pair _)) = _; rw [col.pairPair _ bxlt,rbx]⟩
    exact h.symm col (col.pairLt _ bxlt)
  -- reading after the cut
  have mgD : ∀ x, M.SameFace (M.pair d) (G x) → OnFace M' Fn A₀ x := fun x h =>
    tag1Face_merged W bb rf col' step (Or.inl h)
  have mgE : ∀ x, M.SameFace (M.pair (M.face d)) (G x) → OnFace M' Fn A₀ x := fun x h =>
    tag1Face_merged W bb rf col' step (Or.inr h)
  have eqD : ∀ x, G x = M.pair d → OnFace M' Fn A₀ x := fun x h => mgD x (by rw [h]; exact M.sameFace_refl _)
  have eqE : ∀ x, G x = M.pair (M.face d) → OnFace M' Fn A₀ x := fun x h =>
    mgE x (by rw [h]; exact M.sameFace_refl _)
  have viaBx : ∀ x, M.SameFace (M.pair (M.rotBefore (M.pair (M.face d)))) (G x) → OnFace M' Fn A₀ x :=
    fun x h => mgE x (fbx.trans h)
  have viaRotE : ∀ x, M.SameFace (M.rot (M.face d)) (G x) → OnFace M' Fn A₀ x := fun x h => mgE x (fpe.trans h)
  have newLow : ∀ K' j, K' < 8 → K' ≠ 2 → K' ≠ 3 → K' ≠ 5 → K' ≠ 6 → OnFace M' Fn A₀ (sweepName b K' j) :=
    fun K' j h₀ h₂ h₃ h₅ h₆ => eqD _ (tag1Face₁_step W bb hb D rf K' j
      (Or.inl ⟨h₂,h₃,by simp only [tag1CloseStep]; omega,h₅,h₆,by simp only [tag1CloseStep]; omega⟩))
  -- the old ribbons of the stems and the leaves
  have sides : ∀ k ∈ M.blackDarts, ∀ l ∈ stem k,
      M.SameFace (M.pair k) (G (linkOuter l)) ∧ M.SameFace (M.rotBefore k) (G (linkInner l)) :=
    fun k hk l hl => tag1_stemSides W bb hb D rf F hk hl
  have leafG : ∀ k ∈ M.blackDarts, ∀ f ∈ fringe k, ∀ x ∈ leafOld f, M.SameFace (M.pair k) (G x) :=
    fun k hk f hf x hx => (tag1_leafSides W bb hb D rf F hk hf hx).1
  -- the strips of the first clearings on the bare corners
  have bxS : G (sweepName b 2 2) = M.rotBefore (M.rotBefore (M.pair (M.face d))) := by
    obtain ⟨a,ha,-,fo⟩ := AXk _ (List.mem_append_right _ (List.mem_singleton_self _))
    have lk : (clearLinks (sweepName b 2 0) (revChain (clearChainRev b 2
        (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))])))).lookup
        (root (M.rotBefore (M.pair (M.face d)))) =
        some (sweepName b 2 0,sweepName b 2 2,root (M.rotBefore (M.pair (M.face d))),false) :=
      tag1_lookAX M legs root d b
    rw [lk] at ha
    have e := Prod.mk.inj (Prod.mk.inj (Option.some.inj ha)).2
    rw [e.1]; exact fo
  have ayS : M.SameFace (M.pair (M.rot (M.rot (M.face d))))
        (G (sweepName b 5 (2 * (tag1OthersY M legs root d).length))) ∧
      G (sweepName b 5 (2 * (tag1OthersY M legs root d).length + 2)) = M.rotBefore (M.rot (M.rot (M.face d))) := by
    obtain ⟨a,ha,fa,fo⟩ := AYk _ List.mem_cons_self
    have lk : (clearLinks (sweepName b 5 0) (revChain (clearChainRev b 5
        (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)))).lookup (root (M.rot (M.rot (M.face d)))) =
        some (sweepName b 5 (2 * (tag1OthersY M legs root d).length),
          sweepName b 5 (2 * (tag1OthersY M legs root d).length + 2),root (M.rot (M.rot (M.face d))),false) :=
      tag1_lookAY M legs root d b ndAY
    rw [lk] at ha
    have e := Prod.mk.inj (Option.some.inj ha)
    have e' := (Prod.mk.inj e.2).1
    rw [e.1,e']; exact ⟨fa,fo⟩
  have base := tag1_oldPorts W bb hb D rf col' step F oldNP oldPorts
  dsimp only [tag1Prepare]
  -- the clearing of the bare corner `ay`
  refine PortsOnFaces.sideBY T ?yA _ _ _ _ _ _ _ _ (A := (dartCrosswalk M.count (M.bigonErased d)).idxOf
    (M.bigonRep d (M.face (M.pair d)) (M.pair (M.rot (M.rot (M.face d)))))) (A' := A₀) ?yB1 ?yB2 ?yB3 ?yB4
  case yB1 => exact tag1Face_anchor W bb rf col' step _ (BYout (by simp))
  case yB2 =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact tag1Face_anchor W bb rf col' step _ ayS.1
    · exact tag1Face_anchor W bb rf col' step _ (sides _ ayB l hl).1
  case yB3 => exact viaRotE _ (by rw [BYB,ray]; exact M.sameFace_refl _)
  case yB4 =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact viaRotE _ (by
        show M.SameFace _ (G (sweepName b 5 (2 * (tag1OthersY M legs root d).length + 2)))
        rw [ayS.2,ray]; exact M.sameFace_refl _)
    · exact viaRotE _ (by have h := (sides _ ayB l hl).2; rwa [ray] at h)
  -- the first clearing at `y`
  refine PortsOnFaces.sideA T ?xB _ _ _ _ _ _ _ (A := A₀) (A' := A₀) ?yA1 ?yA2 ?yA3 ?yA4
  case yA1 => exact mgE _ (AYout (by simp))
  case yA2 =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact newLow 4 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact mgE _ (sides _ eB l hl).1
  case yA3 => exact eqD _ (AYB.trans ped)
  case yA4 =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact newLow 4 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact mgD _ (by have h := (sides _ eB l hl).2; rwa [ped] at h)
  -- the clearing of the bare corner `bx`
  refine PortsOnFaces.sideBX T ?xA _ _ _ _ _ _ _ _ (A := A₀) (A' := (dartCrosswalk M.count (M.bigonErased d)).idxOf
    (M.bigonRep d (M.face (M.pair d)) (M.rotBefore (M.rotBefore (M.pair (M.face d)))))) ?xB1 ?xB2 ?xB3 ?xB4
  case xB1 => exact viaBx _ (BXout (by simp))
  case xB2 =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact eqE _ (AXB.trans pde)
    · exact viaBx _ (sides _ bxB l hl).1
  case xB3 => exact tag1Face_anchor W bb rf col' step _ (by
    show M.SameFace _ (G (sweepName b 3 0)); rw [BXB]; exact M.sameFace_refl _)
  case xB4 =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact tag1Face_anchor W bb rf col' step _ (by
        show M.SameFace _ (G (sweepName b 2 2)); rw [bxS]; exact M.sameFace_refl _)
    · exact tag1Face_anchor W bb rf col' step _ (sides _ bxB l hl).2
  -- the first clearing at `x`
  refine PortsOnFaces.sideA T ?pass _ _ _ _ _ _ _ (A := A₀) (A' := A₀) ?xA1 ?xA2 ?xA3 ?xA4
  case xA1 => exact mgD _ (AXout (by simp))
  case xA2 =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact newLow 1 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    · unfold passLinks at hl
      split_ifs at hl
      · exact mgD _ (sides _ dB l hl).1
      · rcases List.mem_append.mp hl with hl | hl
        · exact mgD _ (sides _ dB l hl).1
        · rw [List.mem_singleton.mp hl]
          exact newLow 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)
  case xA3 => exact eqE _ (AXB.trans pde)
  case xA4 =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact newLow 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · unfold passLinks at hl
      split_ifs at hl
      · exact mgE _ (by have h := (sides _ dB l hl).2; rwa [pde] at h)
      · rcases List.mem_append.mp hl with hl | hl
        · exact mgE _ (by have h := (sides _ dB l hl).2; rwa [pde] at h)
        · rw [List.mem_singleton.mp hl]
          exact newLow 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  -- the pass of the corner of `d`
  refine PortsOnFaces.passOpt T ?keep _ _ _ _ _ _ _ _ _ _ _ (A := A₀) (A' := A₀) ?p0 ?p1 ?p2 ?p3 ?p4
  case p0 => exact fun f hf => (W.leaves d dB f hf).1
  case p1 => exact newLow 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)
  case p2 =>
    intro x hx
    obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
    exact mgD _ (leafG d dB f hf x hx)
  case p3 => exact newLow 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  case p4 =>
    intro x _
    unfold passName
    exact newLow 0 _ (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [T.nonPhys_permCopy,T.nonPhys_permCopy,T.nonPhys_insertHostCopy,T.nonPhys_insertHostCopy]
  exact base

include W bb hb D col' step in
/-- **The sweep of the black bigon move on the merged face** (Lemma 14.9): the wire of the strip of `U`, the old ribbons
of the interval and every name of the steps of the sweep lie on the merged face; the slides swap, and the two merges
identify, only names read on `pair d` (host ribbons and names of the move), so the renaming of the sweep and the merges
keep the face assignment. -/
theorem tag1_sweepFaces (F : StemFaces T M m old stem fringe rf) :
    OnFace M' (T.tag1Face M m hostIn legs root stem fringe rf d b midX midY)
        ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d))) (tag1SideY M legs root stem d b).y₁ ∧
      (∀ f ∈ tag1Interval M hostIn fringe d b, f.decoder ∈ T.decoders f.shore ∧ ∀ x ∈ leafOld f,
        OnFace M' (T.tag1Face M m hostIn legs root stem fringe rf d b midX midY)
          ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d))) x) ∧
      (∀ k' j, 8 ≤ k' → k' < 8 + 2 * (tag1Interval M hostIn fringe d b).length →
        OnFace M' (T.tag1Face M m hostIn legs root stem fringe rf d b midX midY)
          ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d))) (sweepName b k' j)) ∧
      (∀ k, T.tag1Face M m hostIn legs root stem fringe rf d b midX midY (sweepName b k 1) =
        (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d))) ∧
      (∀ j, T.tag1Face M m hostIn legs root stem fringe rf d b midX midY (sweepName b 0 j) =
        (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d))) ∧
      (∀ i ∈ M.blackDarts, T.tag1Face M m hostIn legs root stem fringe rf d b midX midY (hostIn i) =
          (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d)) ∧
        T.tag1Face M m hostIn legs root stem fringe rf d b midX midY (hostName (M.name i)) =
          (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d))) ∧
      (∀ x, T.tag1Face M m hostIn legs root stem fringe rf d b midX midY
        (tag1Track M hostIn legs root stem fringe d b x) =
          T.tag1Face M m hostIn legs root stem fringe rf d b midX midY x) ∧
      (∀ x, T.tag1Face M m hostIn legs root stem fringe rf d b midX midY
        (tag1Merge M hostIn legs root stem fringe d b x) =
          T.tag1Face M m hostIn legs root stem fringe rf d b midX midY x) := by
  have col := W.coloured
  obtain ⟨-,inB,-,-,-,-,-,-,-,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨elt,-,-,-,-,-,-,-,-,-⟩ := bb.facts col
  obtain ⟨-,-,-,-,cBY,-⟩ := D.chains W bb b hb
  set G := tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) with hG
  set Fn := T.tag1Face M m hostIn legs root stem fringe rf d b midX midY with hFn
  set A₀ := (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d)) with hA₀
  obtain ⟨BYB,-,-,-⟩ := cBY.faces col _ G (tag1Face₁_agreeBY W bb hb D _)
  have ray : M.rotBefore (M.rot (M.rot (M.face d))) = M.rot (M.face d) := col.rotBefore_eq _ _ (col.rotLt _ elt) rfl
  have fpe : M.SameFace (M.pair (M.face d)) (M.rot (M.face d)) :=
    ⟨1,by show M.rot (M.pair (M.pair (M.face d))) = _; rw [col.pairPair _ elt]⟩
  have mgE : ∀ x, M.SameFace (M.pair (M.face d)) (G x) → OnFace M' Fn A₀ x := fun x h =>
    tag1Face_merged W bb rf col' step (Or.inr h)
  have pairA : ∀ x, G x = M.pair d → Fn x = A₀ := fun x h => tag1Face_pairD W bb rf h
  have onA : ∀ x, Fn x = A₀ → OnFace M' Fn A₀ x := fun x h => by
    rw [OnFace,h]; exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
  have low : ∀ K' j, K' < 8 → K' ≠ 2 → K' ≠ 3 → K' ≠ 5 → K' ≠ 6 → Fn (sweepName b K' j) = A₀ :=
    fun K' j h₀ h₂ h₃ h₅ h₆ => pairA _ (tag1Face₁_step W bb hb D rf K' j
      (Or.inl ⟨h₂,h₃,by simp only [tag1CloseStep]; omega,h₅,h₆,by simp only [tag1CloseStep]; omega⟩))
  have step0 : ∀ j, Fn (sweepName b 0 j) = A₀ := fun j => low 0 j (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have newS : ∀ k' j, 8 ≤ k' → k' < 8 + 2 * (tag1Interval M hostIn fringe d b).length →
      OnFace M' Fn A₀ (sweepName b k' j) := fun k' j h₁ h₂ => onA _ (pairA _ (tag1Face₁_step W bb hb D rf k' j
        (Or.inl ⟨by omega,by omega,by simp only [tag1CloseStep]; omega,by omega,by omega,
          by simp only [tag1CloseStep]; omega⟩)))
  have odd : ∀ k, Fn (sweepName b k 1) = A₀ := fun k => pairA _ (tag1Face₁_step W bb hb D rf k 1 (Or.inr rfl))
  have hostA : ∀ x, x ∈ m.2.1.map Prod.fst → macroWord m x = [(T.L.host,false)] → Fn x = A₀ :=
    fun x hx hw => pairA _ (tag1Face₁_host W bb hb D rf hx hw)
  have hosts : ∀ i ∈ M.blackDarts, Fn (hostIn i) = A₀ ∧ Fn (hostName (M.name i)) = A₀ := by
    intro i hi
    have mem : M.cornerOf T.L hostIn i ∈ m.2.2 := W.nodes.symm.subset (by
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi)))))
    exact ⟨hostA _ (W.wf.ports _ mem (hostIn i,false) (by simp [LiveMap.cornerOf,cornerNode]))
      (hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord i hi),
      hostA _ (W.names_of_black T hi).2 (W.hostWord _ hi)⟩
  have hbin : Fn (tag1SideY M legs root stem d b).bin = A₀ := step0 4
  have hbout : Fn (tag1SideX M legs root stem fringe d b).bout = A₀ := (hosts _ bxB).2
  have trackF : ∀ x, Fn (tag1Track M hostIn legs root stem fringe d b x) = Fn x :=
    sweepTrackName_face _ b odd _ 8 _ _ _ hbin hbout
  refine ⟨mgE _ (fpe.trans (by show M.SameFace _ (G (sweepName b 6 0)); rw [BYB,ray]; exact M.sameFace_refl _)),
    fun f hf => ?_,newS,odd,step0,hosts,trackF,fun x => ?_⟩
  · unfold tag1Interval at hf
    rcases List.mem_append.mp hf with hf | hf
    · exact ⟨(W.leaves _ eB f hf).1,fun x hx => mgE _ (tag1_leafSides W bb hb D rf F eB hf hx).1⟩
    · obtain ⟨g₀,hg₀,eg⟩ := shift_mem (passName b 0 5 ((fringe d).flatMap leafOld)) (hostName (M.name d)) (fringe d)
        (hostIn d) f hf
      rw [eg]
      refine ⟨by simpa [renameLeaf] using (W.leaves d dB g₀ hg₀).1,fun x hx => ?_⟩
      have hx' : x ∈ leafOld (renameLeaf (passName b 0 5 ((fringe d).flatMap leafOld)) g₀) := hx
      rw [leafOld_renameLeaf] at hx'
      obtain ⟨y,-,rfl⟩ := List.mem_map.mp hx'
      unfold passName
      exact onA _ (step0 _)
  · have h₁ : Fn (tag1Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d))))) =
        Fn (tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4)) := by
      rw [trackF,trackF,(hosts _ ayB).1,step0]
    have h₂ : Fn (tag1Track M hostIn legs root stem fringe d b (hostIn (M.rotBefore (M.pair (M.face d))))) =
        Fn (sweepName b 0 3) := by
      rw [trackF,(hosts _ bxB).1,step0]
    unfold tag1Merge
    simp only [Function.comp_apply]
    rw [face_mergeRename h₁,face_mergeRename h₂]

include W bb hb D col' step in
/-- **The grouping junctions of the black bigon move have their ports on one face** (Section 14): the
junctions of the preparation, those of the sweep and of the closing of the face in the merged face, and the old nodes
through the renamings of the slides and of the two merges, which only exchange names read on `pair d`. -/
theorem tag1Write_ports (F : StemFaces T M m old stem fringe rf) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    PortsOnFaces M' (T.tag1Face M m hostIn legs root stem fringe rf d b midX midY)
      (T.nonPhys (T.tag1Write M hostIn legs root stem fringe d b m).2.2) := by
  have col := W.coloured
  obtain ⟨-,inB,-,-,-,-,-,-,-,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨-,-,-,pd,pe,-,-,rpe,rpd,-⟩ := bb.facts col
  obtain ⟨-,cBX,cCX,-,cBY,cCY⟩ := D.chains W bb b hb
  obtain ⟨-,ndBX,-,-,-,-⟩ := T.tag1_nds M m hostIn legs physical old root stem fringe W d bb b hb (W.tag1_hrx bb)
    (W.tag1_hry bb)
  obtain ⟨y₁U,leavesS,newS,odd,step0,hosts,trackF,-⟩ := tag1_sweepFaces W bb hb D rf col' step F
  set G := tag1Face₁ M hostIn legs root stem fringe d b midX midY (T.tag1Face₀ M m rf d b) with hG
  set Fn := T.tag1Face M m hostIn legs root stem fringe rf d b midX midY with hFn
  set A₀ := (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d)) with hA₀
  obtain ⟨-,BXk,-,-⟩ := cBX.faces col _ G (tag1Face₁_agreeBX W bb hb D _)
  obtain ⟨CXB,-,-,CXout⟩ := cCX.faces col _ G (tag1Face₁_agreeCX W bb hb D _)
  obtain ⟨-,BYk,-,-⟩ := cBY.faces col _ G (tag1Face₁_agreeBY W bb hb D _)
  obtain ⟨CYB,-,-,CYout⟩ := cCY.faces col _ G (tag1Face₁_agreeCY W bb hb D _)
  have pde : M.rotBefore d = M.pair (M.face d) := col.rotBefore_eq d _ pe rpe
  have ped : M.rotBefore (M.face d) = M.pair d := col.rotBefore_eq _ _ pd rpd
  have mgD : ∀ x, M.SameFace (M.pair d) (G x) → OnFace M' Fn A₀ x := fun x h =>
    tag1Face_merged W bb rf col' step (Or.inl h)
  have mgE : ∀ x, M.SameFace (M.pair (M.face d)) (G x) → OnFace M' Fn A₀ x := fun x h =>
    tag1Face_merged W bb rf col' step (Or.inr h)
  have eqD : ∀ x, G x = M.pair d → OnFace M' Fn A₀ x := fun x h => mgD x (by rw [h]; exact M.sameFace_refl _)
  have eqE : ∀ x, G x = M.pair (M.face d) → OnFace M' Fn A₀ x := fun x h =>
    mgE x (by rw [h]; exact M.sameFace_refl _)
  -- the strips of `V` and `U`
  have vS : M.SameFace (M.pair d) (G (tag1SideX M legs root stem fringe d b).y₁) ∧
      G (tag1SideX M legs root stem fringe d b).y₂ = M.rotBefore d := by
    obtain ⟨a,ha,fa,fo⟩ := BXk d List.mem_cons_self
    have r : tag1RootBX M legs root stem fringe d b d =
        linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) := by
      simp [tag1RootBX]
    have lk : (clearLinks (sweepName b 3 0) (revChain (clearChainRev b 3 (linkEnd (root d) (passLinks (fringe d)
        (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) :: tag1RestX M legs root d b)))).lookup
        (tag1RootBX M legs root stem fringe d b d) =
        some ((tag1SideX M legs root stem fringe d b).y₁,(tag1SideX M legs root stem fringe d b).y₂,
          tag1RootBX M legs root stem fringe d b d,false) := by
      rw [r]; exact tag1_lookBX M legs root stem fringe d b ndBX
    rw [lk] at ha
    have e := Prod.mk.inj (Option.some.inj ha)
    have e' := (Prod.mk.inj e.2).1
    rw [e.1,e']; exact ⟨fa,fo⟩
  have uS : G (tag1SideY M legs root stem d b).y₂ = M.rotBefore (M.face d) := by
    obtain ⟨a,ha,-,fo⟩ := BYk (M.face d) (List.mem_append_right _ (List.mem_singleton_self _))
    have r : tag1RootBY M legs root stem d b (M.face d) = linkEnd (root (M.face d)) (stem (M.face d)) := by
      simp [tag1RootBY]
    have lk : (clearLinks (sweepName b 6 0) (revChain (clearChainRev b 6
        (tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))])))).lookup
        (tag1RootBY M legs root stem d b (M.face d)) =
        some ((tag1SideY M legs root stem d b).y₁,(tag1SideY M legs root stem d b).y₂,
          tag1RootBY M legs root stem d b (M.face d),false) := by
      rw [r]; exact tag1_lookBY M legs root stem d b
    rw [lk] at ha
    have e := Prod.mk.inj (Option.some.inj ha)
    rw [(Prod.mk.inj e.2).1]; exact fo
  have y₂V : OnFace M' Fn A₀ (tag1SideX M legs root stem fringe d b).y₂ := eqE _ (vS.2.trans pde)
  have sw := T.sweep_portsOnFaces (M.shore (M.face d)) b m.1.length odd _ 8 _ _ _ _ (hostIn (M.face d))
    (passIn (fringe d) (hostIn d) (hostName (M.name d))) (step0 4) (hosts _ bxB).2 newS leavesS y₁U y₂V
    (tag1Prepare_ports W bb hb D rf col' step F oldNP oldPorts)
  have ends := sweepEnd_onFace (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d))) newS y₁U y₂V
  obtain ⟨-,-,fUy₂,-,-,-,-,fVy₁,-,-⟩ := sweepEnd_fixed (M.shore (M.face d)) b
    (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  obtain ⟨sUr,sUo,sVr,sVo⟩ := sweepEnd_sides (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  -- the two-leg COPY nodes renamed by the sweep
  have copy₁ : ∀ a c : ℕ, ((sweepTrack (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
      (copyNode T.L [a,c])).2.headD (0,false)).1 = tag1Track M hostIn legs root stem fringe d b a := by
    intro a c; rw [sweepTrack_eq]; simp [renameNode,copyNode,tag1Track]
  have copy₂ : ∀ a c : ℕ, (((sweepTrack (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
      (copyNode T.L [a,c])).2.drop 1).headD (0,false)).1 = tag1Track M hostIn legs root stem fringe d b c := by
    intro a c; rw [sweepTrack_eq]; simp [renameNode,copyNode,tag1Track]
  dsimp only [tag1Write]
  refine PortsOnFaces.mergeRegion T (PortsOnFaces.mergeRegion T ?close _ _ ?R₁ ?ab₁) _ _ ?R₂ ?ab₂
  case R₁ => intro v hv; rw [List.mem_singleton.mp hv]; exact T.physNode_copy _
  case R₂ => intro v hv; rw [List.mem_singleton.mp hv]; exact T.physNode_copy _
  case ab₁ => rw [copy₁,trackF,(hosts _ bxB).1,step0]
  case ab₂ => rw [copy₁,copy₂,trackF,trackF,(hosts _ ayB).1,step0]
  refine PortsOnFaces.closeFace T sw _ _ _ _ _ _ _ _ (A := A₀) ?c₁ ?c₂ ?c₃ ?c₄ ?c₅ ?c₆ ?c₇ ?c₈
  case c₁ => rw [sVo,sVr]; exact mgD _ (CXout (by simp))
  case c₂ => exact eqE _ (CXB.trans pde)
  case c₃ => rw [fVy₁]; exact mgD _ vS.1
  case c₄ => exact ends.2
  case c₅ => rw [sUr,sUo]; exact mgE _ (CYout (by simp))
  case c₆ => exact eqD _ (CYB.trans ped)
  case c₇ => exact ends.1
  case c₈ => rw [fUy₂]; exact eqD _ (uS.trans ped)

end Faces

end SymPlGH.Record.Direct
