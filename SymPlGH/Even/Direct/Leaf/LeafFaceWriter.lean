module

public import SymPlGH.Even.Direct.Leaf.LeafFacePorts

/-!
# The grouping junctions of the writer of the black leaf petal on one face

See Section 14. Through `ReplayTable.tag2Face` every name of a step
without clearing at the hub, every name with an odd slot and every host ribbon is read at the reading `A₀` of `pair d`,
and so are the renamings of the sweep and of the last merge (`tag2_sweepFaces`). The junctions of the preparation have
their ports on one face (`tag2Prepare_ports`): the pass of the corner of `d` reads the white face, the contraction of
the chain of the leaf merges names of the white face, the first clearing at the hub bundles on the face of `pair e` and
unbundles on the face before `e`, both on the white face, and the clearing of the bare corner `ay` bundles on the face
after `ay` and unbundles on the face of `rot e`. The sweep, the closing and the last merge stay on the white face
(`tag2Write_ports`, `tag2WriteBare_ports`, `tag2WriteHub_ports`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

section Faces

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M M' : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf} (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
  (bl : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d) {b : ℕ} (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
  {midY : List ℕ} (D : HubDarts M legs root d midY) (rf : ℕ → ℕ)
  (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)

include W bl hub hb D step in
/-- **The sweep of the black leaf petal on the white face** (Lemma 14.9): the first wire of the
strip of the hub, the old
ribbons of the interval, every name of a step without clearing at the hub, every name with an odd slot and every host
ribbon lie on the white face, read at the reading `A₀` of `pair d`; the slides swap, and the last merge identifies, only
names read at `A₀`, so the renaming of the sweep and the last merge keep the face assignment. -/
theorem tag2_sweepFaces (F : StemFaces T M m old stem fringe rf) :
    OnFace M' (T.tag2Face M m hostIn legs root stem fringe rf d b midY)
        ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d (M.pair d)))
        (tag1SideY M legs root stem d b).y₁ ∧
      (∀ f ∈ tag1Interval M hostIn fringe d b, f.decoder ∈ T.decoders f.shore ∧ ∀ x ∈ leafOld f,
        OnFace M' (T.tag2Face M m hostIn legs root stem fringe rf d b midY)
          ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d (M.pair d))) x) ∧
      (∀ K' j, K' ≠ 5 → K' ≠ 6 → K' ≠ tag2StepY M hostIn fringe d b →
        T.tag2Face M m hostIn legs root stem fringe rf d b midY (sweepName b K' j) =
          (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d (M.pair d))) ∧
      (∀ k, T.tag2Face M m hostIn legs root stem fringe rf d b midY (sweepName b k 1) =
        (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d (M.pair d))) ∧
      (∀ i ∈ M.blackDarts, T.tag2Face M m hostIn legs root stem fringe rf d b midY (hostIn i) =
          (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d (M.pair d)) ∧
        T.tag2Face M m hostIn legs root stem fringe rf d b midY (hostName (M.name i)) =
          (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d (M.pair d))) ∧
      (∀ x, T.tag2Face M m hostIn legs root stem fringe rf d b midY (tag2Track M hostIn legs root stem fringe d b x) =
        T.tag2Face M m hostIn legs root stem fringe rf d b midY x) ∧
      (∀ x, T.tag2Face M m hostIn legs root stem fringe rf d b midY (tag2Merge M hostIn legs root stem fringe d b x) =
        T.tag2Face M m hostIn legs root stem fringe rf d b midY x) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨pe,sR,sE,-,-,ray⟩ := blackLeaf_whiteFace col sh bl
  obtain ⟨-,cBY,-⟩ := D.chains W bl hub b hb 0
  set G := tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b) with hG
  set Fn := T.tag2Face M m hostIn legs root stem fringe rf d b midY with hFn
  set A₀ := (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d (M.pair d)) with hA₀
  obtain ⟨BYB,-,-,-⟩ := cBY.faces col _ G (tag2Face₁_agreeBY W bl hub hb D _)
  have mgD : ∀ x, M.SameFace (M.pair d) (G x) → OnFace M' Fn A₀ x := fun x h =>
    tag2Face_anchor W bl hub rf step _ h
  have pairA : ∀ x, G x = M.pair d → Fn x = A₀ := fun x h => by
    show (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d (G x)) = A₀
    rw [h]
  have onA : ∀ x, Fn x = A₀ → OnFace M' Fn A₀ x := fun x h => by
    rw [OnFace,h]; exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
  have low : ∀ K' j, K' ≠ 5 → K' ≠ 6 → K' ≠ tag2StepY M hostIn fringe d b → Fn (sweepName b K' j) = A₀ :=
    fun K' j h₅ h₆ hK => pairA _ (tag2Face₁_step W bl hub hb D rf K' j (Or.inl ⟨h₅,h₆,hK⟩))
  have ge := tag2StepY_ge M hostIn fringe d b
  have step0 : ∀ j, Fn (sweepName b 0 j) = A₀ := fun j => low 0 j (by omega) (by omega) (by omega)
  have odd : ∀ k, Fn (sweepName b k 1) = A₀ := fun k => pairA _ (tag2Face₁_step W bl hub hb D rf k 1 (Or.inr rfl))
  have hostA : ∀ x, x ∈ m.2.1.map Prod.fst → macroWord m x = [(T.L.host,false)] → Fn x = A₀ :=
    fun x hx hw => pairA _ (tag2Face₁_host W bl hub hb D rf hx hw)
  have hosts : ∀ i ∈ M.blackDarts, Fn (hostIn i) = A₀ ∧ Fn (hostName (M.name i)) = A₀ := by
    intro i hi
    have mem : M.cornerOf T.L hostIn i ∈ m.2.2 := W.nodes.symm.subset (by
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi)))))
    exact ⟨hostA _ (W.wf.ports _ mem (hostIn i,false) (by simp [LiveMap.cornerOf,cornerNode]))
      (hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord i hi),
      hostA _ (W.names_of_black T hi).2 (W.hostWord _ hi)⟩
  have hbin : Fn (tag1SideY M legs root stem d b).bin = A₀ := step0 4
  have trackF : ∀ x, Fn (tag2Track M hostIn legs root stem fringe d b x) = Fn x :=
    sweepTrackName2_face _ b odd _ 8 _ _ _ hbin
  refine ⟨mgD _ (sE.trans (by show M.SameFace _ (G (sweepName b 6 0)); rw [BYB,ray]; exact M.sameFace_refl _)),
    fun f hf => ?_,low,odd,hosts,trackF,fun x => ?_⟩
  · unfold tag1Interval at hf
    rcases List.mem_append.mp hf with hf | hf
    · refine ⟨(W.leaves _ eB f hf).1,fun x hx => mgD _ ?_⟩
      have h := (tag2_leafSides W bl hub hb D rf F eB hf hx).1
      rw [pe] at h
      exact sR.trans h
    · obtain ⟨g₀,hg₀,eg⟩ := shift_mem (passName b 0 5 ((fringe d).flatMap leafOld)) (hostName (M.name d)) (fringe d)
        (hostIn d) f hf
      rw [eg]
      refine ⟨by simpa [renameLeaf] using (W.leaves d dB g₀ hg₀).1,fun x hx => ?_⟩
      have hx' : x ∈ leafOld (renameLeaf (passName b 0 5 ((fringe d).flatMap leafOld)) g₀) := hx
      rw [leafOld_renameLeaf] at hx'
      obtain ⟨y,-,rfl⟩ := List.mem_map.mp hx'
      unfold passName
      exact onA _ (step0 _)
  · have h₁ : Fn (tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d))))) =
        Fn (tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4)) := by
      rw [trackF,trackF,(hosts _ ayB).1,step0]
    unfold tag2Merge
    exact face_mergeRename h₁ x

include W bl hub hb D step in
/-- **The junctions of the preparation of the black leaf petal have their ports on one face** (Section 14): the
pass of the corner of `d` reads the white face; the contraction of the chain of the leaf merges the two `Y` ribbons of
each of its strips, both on the white face; the first clearing at the hub bundles on the face of `pair e` and unbundles
on the face before `e`, both the white face; the clearing of the bare corner `ay` bundles on the face after `ay` and
unbundles on the face of `rot e`, the white face. -/
theorem tag2Prepare_ports (F : StemFaces T M m old stem fringe rf) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    PortsOnFaces M' (T.tag2Face M m hostIn legs root stem fringe rf d b midY)
      (T.nonPhys (T.tag2Prepare M hostIn legs root stem fringe d b m).2.2) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨pe,sR,sE,ped,pdr,ray⟩ := blackLeaf_whiteFace col sh bl
  obtain ⟨cAY,cBY,-⟩ := D.chains W bl hub b hb 0
  obtain ⟨ndAY,-,-⟩ := T.tag2_nds M m hostIn legs physical old root stem fringe W d bl hub b hb
  set G := tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b) with hG
  set Fn := T.tag2Face M m hostIn legs root stem fringe rf d b midY with hFn
  set A₀ := (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d (M.pair d)) with hA₀
  obtain ⟨AYB,AYk,-,AYout⟩ := cAY.faces col _ G (tag2Face₁_agreeAY _)
  obtain ⟨BYB,-,-,BYout⟩ := cBY.faces col _ G (tag2Face₁_agreeBY W bl hub hb D _)
  -- reading after the cut
  have mgD : ∀ x, M.SameFace (M.pair d) (G x) → OnFace M' Fn A₀ x := fun x h =>
    tag2Face_anchor W bl hub rf step _ h
  have mgE : ∀ x, M.SameFace (M.pair (M.face d)) (G x) → OnFace M' Fn A₀ x := fun x h =>
    mgD x (sR.trans (by rwa [pe] at h))
  have eqD : ∀ x, G x = M.pair d → OnFace M' Fn A₀ x := fun x h => mgD x (by rw [h]; exact M.sameFace_refl _)
  have viaRotE : ∀ x, M.SameFace (M.rot (M.face d)) (G x) → OnFace M' Fn A₀ x := fun x h => mgD x (sE.trans h)
  have ge := tag2StepY_ge M hostIn fringe d b
  have newLow : ∀ K' j, K' < 8 → K' ≠ 5 → K' ≠ 6 → OnFace M' Fn A₀ (sweepName b K' j) :=
    fun K' j h₈ h₅ h₆ => eqD _ (tag2Face₁_step W bl hub hb D rf K' j (Or.inl ⟨h₅,h₆,by omega⟩))
  -- the old ribbons of the stems and the leaves
  have sides : ∀ k ∈ M.blackDarts, ∀ l ∈ stem k,
      M.SameFace (M.pair k) (G (linkOuter l)) ∧ M.SameFace (M.rotBefore k) (G (linkInner l)) :=
    fun k hk l hl => tag2_stemSides W bl hub hb D rf F hk hl
  have leafG : ∀ k ∈ M.blackDarts, ∀ f ∈ fringe k, ∀ x ∈ leafOld f, M.SameFace (M.pair k) (G x) :=
    fun k hk f hf x hx => (tag2_leafSides W bl hub hb D rf F hk hf hx).1
  -- the strip of the first clearing at the hub on the bare corner `ay`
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
  have base := tag2_oldPorts W bl hub hb D rf step F oldNP oldPorts
  dsimp only [tag2Prepare]
  -- the clearing of the bare corner `ay`
  refine PortsOnFaces.sideBY T ?yA _ _ _ _ _ _ _ _ (A := (dartCrosswalk M.count (M.vertexErased d)).idxOf
    (M.leafRep d (M.pair (M.rot (M.rot (M.face d)))))) (A' := A₀) ?yB1 ?yB2 ?yB3 ?yB4
  case yB1 => exact tag2Face_anchor W bl hub rf step _ (BYout (by simp))
  case yB2 =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact tag2Face_anchor W bl hub rf step _ ayS.1
    · exact tag2Face_anchor W bl hub rf step _ (sides _ ayB l hl).1
  case yB3 => exact viaRotE _ (by rw [BYB,ray]; exact M.sameFace_refl _)
  case yB4 =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact viaRotE _ (by
        show M.SameFace _ (G (sweepName b 5 (2 * (tag1OthersY M legs root d).length + 2)))
        rw [ayS.2,ray]; exact M.sameFace_refl _)
    · exact viaRotE _ (by have h := (sides _ ayB l hl).2; rwa [ray] at h)
  -- the first clearing at the hub
  refine PortsOnFaces.sideA T ?leaf _ _ _ _ _ _ _ (A := A₀) (A' := A₀) ?yA1 ?yA2 ?yA3 ?yA4
  case yA1 => exact mgE _ (AYout (by simp))
  case yA2 =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact newLow 4 1 (by omega) (by omega) (by omega)
    · exact mgE _ (sides _ eB l hl).1
  case yA3 => exact eqD _ (AYB.trans ped)
  case yA4 =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact newLow 4 2 (by omega) (by omega) (by omega)
    · exact mgD _ (by have h := (sides _ eB l hl).2; rwa [ped] at h)
  -- the preparation of the leaf: the contraction of its chain and the strip on the empty word
  unfold ReplayTable.leafPrepare
  rw [T.nonPhys_insertStrip]
  refine PortsOnFaces.append ?drop (ReplayTable.portsOnFaces_stripJ _ _ _)
  rw [T.nonPhys_dropChain]
  refine PortsOnFaces.rename_face ?pass fun x => ?mrg
  case mrg =>
    rcases mergeRename_mem (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2))) x with e | ⟨p,hp,e₁,e₂⟩
    · rw [e]; exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
    · rw [e₂,← e₁]
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
      have ys : OnFace M' Fn A₀ l.1 ∧ OnFace M' Fn A₀ l.2.1 := by
        unfold passLinks at hl
        split_ifs at hl
        · exact onFace_ys (mgD _ (sides _ dB l hl).1)
            (mgD _ (sR.trans (by have h := (sides _ dB l hl).2; rwa [pdr] at h)))
        · rcases List.mem_append.mp hl with hl | hl
          · exact onFace_ys (mgD _ (sides _ dB l hl).1)
              (mgD _ (sR.trans (by have h := (sides _ dB l hl).2; rwa [pdr] at h)))
          · rw [List.mem_singleton.mp hl]
            exact ⟨newLow 0 1 (by omega) (by omega) (by omega),newLow 0 2 (by omega) (by omega) (by omega)⟩
      exact OnFace.pair ys.1 ys.2
  -- the pass of the corner of `d`
  refine PortsOnFaces.passOpt T ?keep _ _ _ _ _ _ _ _ _ _ _ (A := A₀) (A' := A₀) ?p0 ?p1 ?p2 ?p3 ?p4
  case p0 => exact fun f hf => (W.leaves d dB f hf).1
  case p1 => exact newLow 0 2 (by omega) (by omega) (by omega)
  case p2 =>
    intro x hx
    obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
    exact mgD _ (leafG d dB f hf x hx)
  case p3 => exact newLow 0 1 (by omega) (by omega) (by omega)
  case p4 =>
    intro x _
    unfold passName
    exact newLow 0 _ (by omega) (by omega) (by omega)
  rw [T.nonPhys_permCopy,T.nonPhys_insertHostCopy]
  exact base

include W bl hub hb D step in
/-- **The grouping junctions of the black leaf petal with grafts have their ports on one face** (Section 14):
the junctions of the preparation; those of the sweep, of the clearing of the stem of the leaf onto its grafts and of
the clearing that closes the face at the hub, on the white face; the old nodes through the renaming of the slides and
the last merge, which only exchange names read at `A₀`. -/
theorem tag2Write_ports (F : StemFaces T M m old stem fringe rf) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d)) :
    PortsOnFaces M' (T.tag2Face M m hostIn legs root stem fringe rf d b midY)
      (T.nonPhys (T.tag2Write M hostIn legs root stem fringe d b m).2.2) := by
  have col := W.coloured
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨pe,sR,-,ped,-,-⟩ := blackLeaf_whiteFace col W.shored bl
  obtain ⟨-,cBY,cCY⟩ := D.chains W bl hub b hb (tag2StepY M hostIn fringe d b)
  obtain ⟨y₁U,leavesS,low,odd,hosts,trackF,-⟩ := tag2_sweepFaces W bl hub hb D rf step F
  set G := tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b) with hG
  set Fn := T.tag2Face M m hostIn legs root stem fringe rf d b midY with hFn
  set A₀ := (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d (M.pair d)) with hA₀
  obtain ⟨-,BYk,-,-⟩ := cBY.faces col _ G (tag2Face₁_agreeBY W bl hub hb D _)
  obtain ⟨CYB,-,-,CYout⟩ := cCY.faces col _ G (tag2Face₁_agreeCY W bl hub hb D _)
  have mgD : ∀ x, M.SameFace (M.pair d) (G x) → OnFace M' Fn A₀ x := fun x h =>
    tag2Face_anchor W bl hub rf step _ h
  have mgE : ∀ x, M.SameFace (M.pair (M.face d)) (G x) → OnFace M' Fn A₀ x := fun x h =>
    mgD x (sR.trans (by rwa [pe] at h))
  have eqD : ∀ x, G x = M.pair d → OnFace M' Fn A₀ x := fun x h => mgD x (by rw [h]; exact M.sameFace_refl _)
  have onA : ∀ x, Fn x = A₀ → OnFace M' Fn A₀ x := fun x h => by
    rw [OnFace,h]; exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
  -- the second wire of the strip of the hub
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
  have nb : ¬ ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d) := fun h => by
    obtain ⟨f,hf,hs⟩ := graft
    exact hs (h f hf)
  have eK : tag2StepY M hostIn fringe d b = 8 + 2 * (tag1Interval M hostIn fringe d b).length + 1 :=
    ite_eq_right nb
  have newS : ∀ k' j, 8 ≤ k' → k' < 8 + 2 * (tag1Interval M hostIn fringe d b).length →
      OnFace M' Fn A₀ (sweepName b k' j) := fun k' j h₁ h₂ => onA _ (low k' j (by omega) (by omega) (by omega))
  have vy₂ : OnFace M' Fn A₀ (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2)) b 1).y₂ := onA _ (low 1 2 (by omega) (by omega) (by omega))
  have sw := T.sweep2_portsOnFaces (M.shore (M.face d)) b m.1.length odd (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) _ (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
    (low 0 4 (by omega) (by omega) (by omega)) newS leavesS (tag2Prepare_ports W bl hub hb D rf step F oldNP oldPorts)
  have ends := sweepEnd2_onFace (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d))) newS y₁U vy₂
  obtain ⟨fUy₂,fVy₁⟩ := sweepEnd2_fixed (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  obtain ⟨-,sUr,-,sUo,-,-,-,-⟩ := sweepEnd2_sides (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have chainV : ∀ os, OnFace M' Fn A₀ (chainOut (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
      (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length) os 0)) := fun os => by
    obtain ⟨j,hj⟩ := chainOut_step b (8 + 2 * (tag1Interval M hostIn fringe d b).length) os
    rw [hj]; exact onA _ (low _ j (by omega) (by omega) (by omega))
  dsimp only [tag2Write]
  refine PortsOnFaces.mergeRegion T ?close _ _ ?R ?ab
  case R => intro v hv; rw [List.mem_singleton.mp hv]; exact T.physNode_copy _
  case ab =>
    show Fn (tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d))))) =
      Fn (tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4))
    rw [trackF,trackF,(hosts _ ayB).1,low 0 4 (by omega) (by omega) (by omega)]
  refine PortsOnFaces.close2 T sw _ _ _ _ _ _ _ _ (A := A₀) ?c₁ ?c₂ ?c₃ ?c₄ ?c₅ ?c₆ ?c₇ ?c₈
  case c₁ => exact chainV _
  case c₂ => exact onA _ (low _ 0 (by omega) (by omega) (by omega))
  case c₃ => rw [fVy₁]; exact onA _ (low 1 1 (by omega) (by omega) (by omega))
  case c₄ => exact ends.2
  case c₅ => rw [sUr,sUo,← eK]; exact mgE _ (CYout (by simp))
  case c₆ => rw [← eK]; exact eqD _ (CYB.trans ped)
  case c₇ => exact ends.1
  case c₈ => rw [fUy₂]; exact eqD _ (uS.trans ped)

include W bl hub hb D step in
/-- **The grouping junctions of the black leaf petal without grafts have their ports on one face**
(Section 14): the junctions of the preparation, of the sweep and of the clearing that closes the face at the hub, on the
white face; the merge of the endpoint of degree two identifies host ribbons and names of step 1, all read at `A₀`. -/
theorem tag2WriteBare_ports (F : StemFaces T M m old stem fringe rf) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d)) :
    PortsOnFaces M' (T.tag2Face M m hostIn legs root stem fringe rf d b midY)
      (T.nonPhys (T.tag2WriteBare M hostIn legs root stem fringe d b m).2.2) := by
  have col := W.coloured
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨pe,sR,-,ped,-,-⟩ := blackLeaf_whiteFace col W.shored bl
  obtain ⟨-,cBY,cCY⟩ := D.chains W bl hub b hb (tag2StepY M hostIn fringe d b)
  obtain ⟨y₁U,leavesS,low,odd,hosts,trackF,-⟩ := tag2_sweepFaces W bl hub hb D rf step F
  set G := tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b) with hG
  set Fn := T.tag2Face M m hostIn legs root stem fringe rf d b midY with hFn
  set A₀ := (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d (M.pair d)) with hA₀
  obtain ⟨-,BYk,-,-⟩ := cBY.faces col _ G (tag2Face₁_agreeBY W bl hub hb D _)
  obtain ⟨CYB,-,-,CYout⟩ := cCY.faces col _ G (tag2Face₁_agreeCY W bl hub hb D _)
  have mgD : ∀ x, M.SameFace (M.pair d) (G x) → OnFace M' Fn A₀ x := fun x h =>
    tag2Face_anchor W bl hub rf step _ h
  have mgE : ∀ x, M.SameFace (M.pair (M.face d)) (G x) → OnFace M' Fn A₀ x := fun x h =>
    mgD x (sR.trans (by rwa [pe] at h))
  have eqD : ∀ x, G x = M.pair d → OnFace M' Fn A₀ x := fun x h => mgD x (by rw [h]; exact M.sameFace_refl _)
  have onA : ∀ x, Fn x = A₀ → OnFace M' Fn A₀ x := fun x h => by
    rw [OnFace,h]; exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
  -- the second wire of the strip of the hub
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
  have eK : tag2StepY M hostIn fringe d b = 8 + 2 * (tag1Interval M hostIn fringe d b).length := ite_eq_left bare
  have newS : ∀ k' j, 8 ≤ k' → k' < 8 + 2 * (tag1Interval M hostIn fringe d b).length →
      OnFace M' Fn A₀ (sweepName b k' j) := fun k' j h₁ h₂ => onA _ (low k' j (by omega) (by omega) (by omega))
  have vy₂ : OnFace M' Fn A₀ (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2)) b 1).y₂ := onA _ (low 1 2 (by omega) (by omega) (by omega))
  have sw := T.sweep2_portsOnFaces (M.shore (M.face d)) b m.1.length odd (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) _ (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
    (low 0 4 (by omega) (by omega) (by omega)) newS leavesS (tag2Prepare_ports W bl hub hb D rf step F oldNP oldPorts)
  have ends := sweepEnd2_onFace (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d))) newS y₁U vy₂
  obtain ⟨fUy₂,fVy₁⟩ := sweepEnd2_fixed (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  obtain ⟨-,sUr,-,sUo,-,-,-,-⟩ := sweepEnd2_sides (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  dsimp only [tag2WriteBare]
  refine PortsOnFaces.mergeRegion T ?close _ _ ?R ?ab
  case R => intro v hv; rw [List.mem_singleton.mp hv]; exact T.physNode_copy _
  case ab =>
    show Fn (tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d))))) =
      Fn (tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4))
    rw [trackF,trackF,(hosts _ ayB).1,low 0 4 (by omega) (by omega) (by omega)]
  refine PortsOnFaces.closeBare T sw _ _ _ _ _ _ _ _ (A := A₀) ?hw ?hy ?c₅ ?c₆ ?c₇ ?c₈
  case hw =>
    rw [sweepEnd2_vIn_bare _ _ _ _ _ _ _ _ bare]
    unfold passIn
    split_ifs
    · rw [(hosts d dB).1,(hosts _ eB).1]
    · rw [(hosts d dB).2,(hosts _ eB).1]
  case hy =>
    rw [sweepEnd2_bare _ _ _ _ _ _ _ _ bare]
    show Fn (sweepName b 1 1) = Fn (sweepName b 1 2)
    rw [low 1 1 (by omega) (by omega) (by omega),low 1 2 (by omega) (by omega) (by omega)]
  case c₅ => rw [sUr,sUo,← eK]; exact mgE _ (CYout (by simp))
  case c₆ => rw [← eK]; exact eqD _ (CYB.trans ped)
  case c₇ => exact ends.1
  case c₈ => rw [fUy₂]; exact eqD _ (uS.trans ped)

include W bl hub hb D step in
/-- **The grouping junctions of the black leaf petal at a hub of degree at least three have their ports on one face**
(Section 14). -/
theorem tag2WriteHub_ports (F : StemFaces T M m old stem fringe rf) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    PortsOnFaces M' (T.tag2Face M m hostIn legs root stem fringe rf d b midY)
      (T.nonPhys (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.2) := by
  unfold tag2WriteHub
  split_ifs with h
  · exact tag2WriteBare_ports W bl hub hb D rf step F oldNP oldPorts h
  · refine tag2Write_ports W bl hub hb D rf step F oldNP oldPorts ?_
    by_contra hc
    exact h fun f hf => Classical.byContradiction fun hs => hc ⟨f,hf,hs⟩

end Faces

end SymPlGH.Record.Direct
