module

public import SymPlGH.Even.Direct.White.WhiteBigonChordTerms
public import SymPlGH.Even.Direct.White.WhiteBigonCutFaces
public import SymPlGH.Even.Direct.White.WhiteBigonChordWords
public import SymPlGH.Even.Direct.DrawingDisk
public import SymPlGH.Even.Direct.Degree.DegreeTwoTyped
public import SymPlGH.Even.Direct.White.WhiteBigonChordInner

/-!
# The face assignment after the move on a white bigon read as one chord

See Section 14. Before the move the inner sides `u` and `w` of the
strips on the deleted stems lie in the white bigon (`ChordAt.sidesP`, `ChordAt.sidesQ`), and so does every node of the
interior joined to them through its ribbons. The cut removes the bigon: its ribbons are read at the white dart before
the deleted `P`, whose rotation after the cut leads to the surviving `P`, where the first new strip reads `w`. The new
`Y` ribbons of the `j`-th corner of the segment lie in the white face after the dart of that corner, the face of its
mate, which is the white face before the dart of the next corner; the last junction writes the outer ribbon `e₃` of the
deleted `Q` stem, which lies in the face before the deleted `Q`, the face after the last dart of the segment. So the
outer ribbon of every strip lies in the face after its dart and the inner ribbon in the face before it, the ribbons of
every old node and every grouping junction lie in one face, and the face assignment before the move gives the one after
it (`tag3WriteChord_faces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- The orbit of a dart of the white bigon stays on the bigon. -/
theorem bigon_orbit {M : LiveMap} {d : ℕ} (two : M.face (M.face d) = d) :
    ∀ n, M.face^[n] d = d ∨ M.face^[n] d = M.face d
  | 0 => Or.inl rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      rcases bigon_orbit two n with h | h
      · rw [h]; exact Or.inr rfl
      · rw [h, two]; exact Or.inl rfl

/-- **A ribbon read on the white bigon has no white survivor of the cut on its face.** -/
theorem bigon_noSurvivor {M : LiveMap} {d a : ℕ} (two : M.face (M.face d) = d)
    (ha : M.SameFace d a ∨ M.SameFace (M.face d) a) : ¬ ∃ j, WhiteSurvivor M d (M.face^[j] a) := by
  rintro ⟨j, -, -, hj⟩
  have orbit : ∃ n, M.face^[n] d = M.face^[j] a := by
    rcases ha with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨j + n, by rw [Function.iterate_add_apply, hn]⟩
    · exact ⟨j + n + 1, by rw [Function.iterate_succ_apply, Function.iterate_add_apply, hn]⟩
  obtain ⟨n, hn⟩ := orbit
  rw [← hn] at hj
  apply hj
  rw [LiveMap.mem_bigonErased]
  rcases bigon_orbit two n with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Chord

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
  (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)

include W b in
/-- **The face assignment after the move on a white bigon read as one chord** (Section 14): from the face
assignment of the state before the move, with every node of the interior joined to `u` or to `w` through its ribbons.
-/
theorem tag3WriteChord_faces (M' : LiveMap) (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base)
    (mod : base % 3 = 2) {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (attached : ∀ v ∈ Oold, ∃ q ∈ v.2, NamesLinked Oold u q.1 ∨ NamesLinked Oold w q.1)
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    (rf : ℕ → ℕ) (f₂ : ∀ v ∈ old, ∀ p ∈ v.2, ∀ p' ∈ v.2, M.SameFace (rf p.1) (rf p'.1))
    (f₃ : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, M.SameFace (M.pair i) (rf f.input) ∧
      ∀ link ∈ f.links, M.SameFace (M.pair i) (rf link.1) ∧ M.SameFace (M.pair i) (rf link.2.1))
    (f₄ : ∀ i ∈ M.blackDarts, ∀ link ∈ stem i, ∃ w ∈ M.darts, M.rot w = i ∧
      M.SameFace (M.pair i) (rf (if link.2.2.2 then link.2.1 else link.1)) ∧
      M.SameFace w (rf (if link.2.2.2 then link.1 else link.2.1))) :
    ∃ ribbonFace : ℕ → ℕ,
      (M'.count ≠ 0 → ∀ e ∈ (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).ribbonNames,
        (∃ a ∈ macroWord (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) e,
          a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M'.darts ∧ M'.black (ribbonFace e) = false) ∧
      (∀ v ∈ chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base m, ∀ p ∈ v.2, ∀ p' ∈ v.2,
        M'.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ f ∈ chordFringeAfter M fringe base d w i,
        M'.SameFace (M'.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M'.SameFace (M'.pair i) (ribbonFace link.1) ∧ M'.SameFace (M'.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ link ∈ chordStemAfter M stem fringe base d w i,
        ∃ w' ∈ M'.darts, M'.rot w' = i ∧
        M'.SameFace (M'.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
        M'.SameFace w' (ribbonFace (if link.2.2.2 then link.1 else link.2.1))) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨elt,-,fe,-,-,-,-,bp₁,-,bp₂,-,fp₁,fp₂⟩ := b.facts col
  obtain ⟨⟨pB,qB,-,-⟩,-,-,-⟩ := b.byShore col sh
  obtain ⟨q,qpos,Deq,lastF,Dnd,DB,pDD,qDD,-⟩ := chordDarts_facts col sh b
  obtain ⟨r,rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1,by omega⟩
  obtain ⟨spP,-,spOther⟩ := b.splice col sh
  obtain ⟨dist,-⟩ := b.distinct col sh
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at dist
  obtain ⟨⟨p₁r₁,-,p₁r₂⟩,⟨r₁p₂,-⟩,p₂r₂⟩ := dist
  obtain ⟨fixOld,-⟩ := chordRename_fixes T W b base below mod
  obtain ⟨-,sep⟩ := W.slots_nodup T
  have nd : (dartCrosswalk M.count (M.bigonErased d)).Nodup := dartCrosswalk_nodup _ _
  have memS : ∀ t, WhiteSurvivor M d t → t ∈ dartCrosswalk M.count (M.bigonErased d) := fun t ht =>
    mem_dartCrosswalk.mpr ⟨ht.1,ht.2.2⟩
  have idxLt : ∀ t, WhiteSurvivor M d t → (dartCrosswalk M.count (M.bigonErased d)).idxOf t < M'.count := fun t ht => by
    rw [step.count]; exact List.idxOf_lt_length_of_mem (memS t ht)
  have survWhite : ∀ t, WhiteSurvivor M d t → (dartCrosswalk M.count (M.bigonErased d)).idxOf t ∈ M'.darts ∧
      M'.black ((dartCrosswalk M.count (M.bigonErased d)).idxOf t) = false := fun t ht =>
    ⟨List.mem_range.mpr (idxLt t ht),by rw [step.black _ (idxLt t ht),getD_idxOf (memS t ht)]; exact ht.2.1⟩
  -- the white dart `w₀` before the deleted `P`; after the cut its rotation leads to the surviving `P`
  have pDlt : M.bigonP d < M.count := ((M.mem_blackDarts _).mp pB).1
  obtain ⟨w₀,w₀lt,hw₀⟩ := col.rot_surj _ pDlt
  have w₀b : M.black w₀ = false := by
    have := col.black_rot w₀ w₀lt
    rw [hw₀,((M.mem_blackDarts _).mp pB).2] at this
    revert this; cases M.black w₀ <;> simp
  have pDis := (M.bigonPQ_iff d (M.bigonP d)).mp (Or.inl rfl)
  have w₀S : WhiteSurvivor M d w₀ := by
    refine ⟨w₀lt,w₀b,fun h => ?_⟩
    rcases (M.mem_bigonErased d w₀).mp h with e | e | e | e
    · rw [e] at hw₀
      rcases pDis with h' | h' <;> rw [h'] at hw₀
      · exact p₁r₁ hw₀.symm
      · exact r₁p₂ hw₀
    · rw [e] at hw₀
      rcases pDis with h' | h' <;> rw [h'] at hw₀
      · exact p₁r₂ hw₀.symm
      · exact p₂r₂ hw₀.symm
    · rw [e,bp₁] at w₀b; cases w₀b
    · rw [e,bp₂] at w₀b; cases w₀b
  have rotW₀ : M'.rot ((dartCrosswalk M.count (M.bigonErased d)).idxOf w₀) =
      (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.bigonQ d)) := by
    rw [step.rot _ (idxLt _ w₀S),getD_idxOf (memS _ w₀S)]
    show (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonSplice d (M.rot w₀)) = _
    rw [hw₀,spP]
  -- the black survivors and their mates
  have pairS : ∀ k ∈ M'.blackDarts, WhiteSurvivor M d (M.pair ((dartCrosswalk M.count (M.bigonErased d)).getD k 0)) ∧
      M'.pair k = (dartCrosswalk M.count (M.bigonErased d)).idxOf
        (M.pair ((dartCrosswalk M.count (M.bigonErased d)).getD k 0)) := by
    intro k hk
    obtain ⟨klt,oB,-,-⟩ := bigon_survivor col b step hk
    have olt := ((M.mem_blackDarts _).mp oB).1
    have ob := ((M.mem_blackDarts _).mp oB).2
    have oS := step.getD_mem k klt
    have poS := pair_mem_dartCrosswalk col (x := d) (y := M.face d) b.lt elt oS
    refine ⟨⟨col.pairLt _ olt,by rw [col.blackPair _ olt,ob]; rfl,(mem_dartCrosswalk.mp poS).2⟩,?_⟩
    rw [step.pair k klt]
  -- the darts of the segment are black survivors with surviving mates
  have Dsurv : ∀ o ∈ M.chordDarts d, o ∈ dartCrosswalk M.count (M.bigonErased d) ∧
      WhiteSurvivor M d (M.pair o) := by
    intro o ho
    have oB := DB o ho
    have olt := ((M.mem_blackDarts _).mp oB).1
    have ob := ((M.mem_blackDarts _).mp oB).2
    have oS : o ∈ dartCrosswalk M.count (M.bigonErased d) := by
      refine mem_dartCrosswalk.mpr ⟨olt,fun h => ?_⟩
      rcases (M.mem_bigonErased d o).mp h with e | e | e | e
      · rw [e,b.white] at ob; cases ob
      · rw [e,col.blackFace d b.lt,b.white] at ob; cases ob
      · exact (M.bigonPQ_iff d o).mpr (Or.inl e) |>.elim (fun h => pDD (h ▸ ho)) (fun h => qDD (h ▸ ho))
      · exact (M.bigonPQ_iff d o).mpr (Or.inr e) |>.elim (fun h => pDD (h ▸ ho)) (fun h => qDD (h ▸ ho))
    have poS := pair_mem_dartCrosswalk col (x := d) (y := M.face d) b.lt elt oS
    exact ⟨oS,col.pairLt _ olt,by rw [col.blackPair _ olt,ob]; rfl,(mem_dartCrosswalk.mp poS).2⟩
  -- the ribbons
  set TD := chordTermDarts fringe (M.chordDarts d) with hTD
  set rf' : ℕ → ℕ := fun e => if base ≤ e then (dartCrosswalk M.count (M.bigonErased d)).idxOf
      (M.pair (TD.getD (((e - base) / 3 - 2) / 5) 0))
    else (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w₀ (rf e)) with hrf'
  have rfOld : ∀ e, e < base → rf' e = (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w₀ (rf e)) :=
    fun e he => by
      simp only [hrf']
      exact ite_eq_right (show ¬ base ≤ e by omega)
  have rfNew : ∀ j s, s < 5 → rf' (chordFresh base j s) =
      (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.pair (TD.getD j 0)) := fun j s hs => by
    have h₁ : base ≤ chordFresh base j s := by unfold chordFresh; omega
    have h₂ : ((chordFresh base j s - base) / 3 - 2) / 5 = j := by unfold chordFresh; omega
    simp only [hrf']
    rw [ite_eq_left h₁,h₂]
  -- reading a face before the cut from a white survivor
  have anchor : ∀ x t, x < base → WhiteSurvivor M d t → M.SameFace t (rf x) →
      M'.SameFace ((dartCrosswalk M.count (M.bigonErased d)).idxOf t) (rf' x) ∧
        M'.SameFace (rf' x) ((dartCrosswalk M.count (M.bigonErased d)).idxOf t) := by
    intro x t hx ht h
    have := bigonRep_sameFace col col' b step (w := w₀) h
    rw [bigonRep_self ht,← rfOld x hx] at this
    exact this
  -- the darts of the corners of the segment
  have TDlen : TD.length = (chordSeg M fringe base d).length := chordTermDarts_length M fringe base 0 _
  have TDmem : ∀ j < TD.length, TD.getD j 0 ∈ M.chordDarts d := fun j hj => by
    rw [List.getD_eq_getElem _ _ hj]
    obtain ⟨o,ho,h⟩ := List.mem_flatMap.mp (List.getElem_mem hj)
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact ho
    · obtain ⟨-,-,h⟩ := List.mem_map.mp h
      rw [← h]; exact ho
  have newSurv : ∀ j < TD.length, WhiteSurvivor M d (M.pair (TD.getD j 0)) := fun j hj =>
    (Dsurv _ (TDmem j hj)).2
  have cons : SegConsec base 0 (chordSeg M fringe base d) := chordTerms_consec M fringe base 0 (M.chordDarts d)
  -- the inner sides and the interior lie on the white bigon
  have inBigon : ∀ a, M.SameFace (M.pair (M.bigonP d)) a ∨ M.SameFace (M.pair (M.bigonQ d)) a →
      M.SameFace d a ∨ M.SameFace (M.face d) a := by
    intro a ha
    have hP := (M.bigonPQ_iff d (M.bigonP d)).mp (Or.inl rfl)
    have hQ := (M.bigonPQ_iff d (M.bigonQ d)).mp (Or.inr rfl)
    rcases ha with ha | ha
    · rcases hP with h | h
      · rw [h,col.pairPair _ b.lt] at ha; exact Or.inl ha
      · rw [h,col.pairPair _ elt] at ha; exact Or.inr ha
    · rcases hQ with h | h
      · rw [h,col.pairPair _ b.lt] at ha; exact Or.inl ha
      · rw [h,col.pairPair _ elt] at ha; exact Or.inr ha
  obtain ⟨wP,wPD,rwP,uIn,e₁In⟩ := C.sidesP f₄ pB
  obtain ⟨wQ,wQD,rwQ,wIn,e₃In⟩ := C.sidesQ f₄ qB
  have wPeq : w₀ = wP := (col.rotInj _ (List.mem_range.mp wPD) _ w₀lt (rwP.trans hw₀.symm)).symm
  subst wPeq
  have oldIn : ∀ v ∈ old, v ∈ m.2.2 := fun v hv => W.nodes.symm.subset (List.mem_append_right _ hv)
  have lowOld : ∀ v ∈ old, ∀ p ∈ v.2, p.1 < base := fun v hv p hp => below _ (W.wf.ports v (oldIn v hv) p hp)
  have linked : ∀ a c, NamesLinked Oold a c → ∀ x, M.SameFace x (rf a) → M.SameFace x (rf c) := by
    intro a c h
    induction h with
    | refl => exact fun x hx => hx
    | tail _ hst ih =>
        obtain ⟨v,hv,hb,hc⟩ := hst
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
        obtain ⟨p',hp',rfl⟩ := List.mem_map.mp hc
        exact fun x hx => (ih x hx).trans (f₂ v (C.interior.subset hv) p hp p' hp')
  have interiorIn : ∀ v ∈ Oold, ∀ p ∈ v.2, ¬ ∃ j, WhiteSurvivor M d (M.face^[j] (rf p.1)) := by
    intro v hv p hp
    obtain ⟨q₀,hq₀,hl⟩ := attached v hv
    refine bigon_noSurvivor fe (inBigon _ ?_)
    rcases hl with hl | hl
    · exact Or.inl ((linked _ _ hl _ uIn).trans (f₂ v (C.interior.subset hv) q₀ hq₀ p hp))
    · exact Or.inr ((linked _ _ hl _ wIn).trans (f₂ v (C.interior.subset hv) q₀ hq₀ p hp))
  have wNone : rf' w = (dartCrosswalk M.count (M.bigonErased d)).idxOf w₀ := by
    have wLow : w < base := below w (W.stemNames qB w (List.mem_append_right _ (by rw [C.stemQ]; simp [chainYs])))
    rw [rfOld w wLow,bigonRep_none (bigon_noSurvivor fe (inBigon _ (Or.inr wIn)))]
  have e₁Low : e₁ < base := below e₁ (W.stemNames pB e₁ (List.mem_append_right _ (by rw [C.stemP]; simp [chainYs])))
  have e₃Low : e₃ < base := below e₃ (W.stemNames qB e₃ (List.mem_append_right _ (by rw [C.stemQ]; simp [chainYs])))
  -- the darts of the segment along the face, and the last one: the face after it is the face before the deleted `Q`
  have Dlen : (M.chordDarts d).length = r + 1 := by rw [Deq]; simp
  have getD_D : ∀ n < r + 1, (M.chordDarts d).getD n 0 = M.face^[n] (M.face (M.bigonQ d)) := fun n hn => by
    rw [Deq,List.getD_eq_getElem _ _ (by simp; omega),List.getElem_map,List.getElem_range]
  have memD : ∀ n < r + 1, (M.chordDarts d).getD n 0 ∈ M.chordDarts d := fun n hn => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have lastRot : M.rot (M.pair ((M.chordDarts d).getD r 0)) = M.bigonQ d := by
    show M.face _ = _
    rw [getD_D r (by omega)]
    exact (Function.iterate_succ_apply' M.face r _).symm.trans lastF
  have lastB := DB _ (memD r (by omega))
  have wQeq : wQ = M.pair ((M.chordDarts d).getD r 0) :=
    col.rotInj _ (List.mem_range.mp wQD) _ (col.pairLt _ ((M.mem_blackDarts _).mp lastB).1)
      (rwQ.trans lastRot.symm)
  subst wQeq
  -- the white darts of the cut and the stems of the surviving corners
  have rotErased : ∀ t, t < M.count → t ∈ M.bigonErased d → M.black t = false → M.rot t = M.rot d ∨
      M.rot t = M.rot (M.face d) := by
    intro t _ ht bt
    rcases (M.mem_bigonErased d t).mp ht with h | h | h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
    · rw [h,bp₁] at bt; cases bt
    · rw [h,bp₂] at bt; cases bt
  have bareR : stem (M.rot d) = [] ∧ stem (M.rot (M.face d)) = [] := by
    have hP := C.bareQ
    have hQ := C.bareP
    simp only [LiveMap.bigonP,LiveMap.bigonQ] at hP hQ
    cases hs : M.shore (M.pair d) <;> simp only [hs,Bool.false_eq_true,↓reduceIte,fp₁,fp₂] at hP hQ
    · exact ⟨hP,hQ⟩
    · exact ⟨hQ,hP⟩
  have stemLow : ∀ o ∈ M.blackDarts, ∀ l ∈ stem o, l.1 < base ∧ l.2.1 < base := fun o oB l hl =>
    ⟨below _ (W.stemNames oB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))),
      below _ (W.stemNames oB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)))⟩
  have leafLow : ∀ o ∈ M.blackDarts, ∀ f ∈ fringe o, ∀ x ∈ ReplayTable.leafRibbons f, x < base :=
    fun o oB f hf x hx => below x (W.fringe_names oB x (List.mem_flatMap.mpr ⟨f,hf,hx⟩))
  have inputIn : ∀ f : FringeLeaf, f.input ∈ ReplayTable.leafRibbons f := fun f => by
    simp [ReplayTable.leafRibbons]
  have linkIn : ∀ f : FringeLeaf, ∀ link ∈ f.links,
      link.1 ∈ ReplayTable.leafRibbons f ∧ link.2.1 ∈ ReplayTable.leafRibbons f := by
    intro f link hl
    refine ⟨?_,?_⟩ <;> simp only [ReplayTable.leafRibbons,List.mem_cons,List.mem_append,List.mem_flatMap] <;>
      exact Or.inr (Or.inr (Or.inr ⟨link,hl,by simp⟩))
  refine ⟨rf',fun _ e he hold => ?_,fun v hv p hp p' hp' => ?_,fun k hk f hf => ?_,fun k hk link hl => ?_⟩
  · -- the faces of the ribbons with old letters
    rcases tag3WriteChord_ribbons T W b base below mod C e he with ⟨lt,-,-⟩ | ⟨-,hy,-⟩ | ⟨-,sh',hw'⟩
    · rw [rfOld e lt]
      exact survWhite _ (bigonRep_survivor w₀S)
    · rcases List.mem_append.mp hy with h | h
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ht
        have := segConsec_getElem? base 0 _ cons i _ (List.getElem?_eq_getElem hi)
        rw [this.1,Nat.zero_add,rfNew i 2 (by omega)]
        exact survWhite _ (newSurv i (by rw [TDlen]; exact hi))
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        obtain ⟨i,hi,hti⟩ := List.getElem_of_mem ht
        rw [List.getElem_dropLast] at hti
        have hi' : i < (chordSeg M fringe base d).length := by simp at hi; omega
        have := segConsec_getElem? base 0 _ cons i _ (List.getElem?_eq_getElem hi')
        rw [← hti,this.2,Nat.zero_add,rfNew i 3 (by omega)]
        exact survWhite _ (newSurv i (by rw [TDlen]; exact hi'))
    · obtain ⟨a,ha,hl⟩ := hold
      rw [hw'] at ha
      rw [List.mem_singleton.mp ha] at hl
      cases sh'
      · exact absurd hl T.physicalLetters.1
      · exact absurd hl T.physicalLetters.2.1
  · -- the ports of the old nodes after the move lie on one face
    simp only [chordOldAfter,List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · have hv₀ := eraseAll_subset _ _ v hv
      rw [rfOld _ (lowOld v hv₀ p hp),rfOld _ (lowOld v hv₀ p' hp')]
      exact (bigonRep_sameFace col col' b step (f₂ v hv₀ p hp p' hp')).1
    · obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv
      have key : ∀ x ∈ (renameNode (fun e => if e = (chordNamesOf M hostIn root d e₁ u w e₃ base).u then
          (chordNamesOf M hostIn root d e₁ u w e₃ base).e₁ else e) v₀).2,
          M'.SameFace ((dartCrosswalk M.count (M.bigonErased d)).idxOf w₀) (rf' x.1) ∧
            M'.SameFace (rf' x.1) ((dartCrosswalk M.count (M.bigonErased d)).idxOf w₀) := by
        intro x hx
        simp only [renameNode,List.mem_map] at hx
        obtain ⟨p₀,hp₀,rfl⟩ := hx
        by_cases hu : p₀.1 = u
        · simp only [chordNamesOf,hu,↓reduceIte]
          exact anchor e₁ w₀ e₁Low w₀S e₁In
        · simp only [chordNamesOf,hu,↓reduceIte]
          rw [rfOld _ (lowOld v₀ (C.interior.subset hv₀) p₀ hp₀),bigonRep_none (interiorIn v₀ hv₀ p₀ hp₀)]
          exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
      exact (key p hp).2.trans (key p' hp').1
    · obtain ⟨i,t,hi,hports⟩ := unfoldJunctions_ports _ _ e₃ _ v hv
      obtain ⟨t₀,ht₀,rfl⟩ : ∃ t₀, (chordSeg M fringe base d)[i]? = some t₀ ∧ t = t₀.xOut := by
        rw [List.getElem?_map] at hi
        cases h : (chordSeg M fringe base d)[i]? with
        | none => rw [h] at hi; cases hi
        | some t₀ => rw [h] at hi; exact ⟨t₀,rfl,(Option.some.inj hi).symm⟩
      have names := segConsec_getElem? base 0 _ cons i t₀ ht₀
      -- every port of the junction is read on the face after the dart of the corner, both ways
      have onFace : ∀ x ∈ v.2, M'.SameFace ((dartCrosswalk M.count (M.bigonErased d)).idxOf
          (M.pair (TD.getD i 0))) (rf' x.1) ∧ M'.SameFace (rf' x.1)
            ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.pair (TD.getD i 0))) := by
        intro x hx
        rcases hports x hx with h | ⟨-,h⟩ | ⟨hlast,h⟩
        · rw [h,show t₀.xOut.yo = t₀.yo from rfl,names.1,Nat.zero_add,rfNew i 2 (by omega)]
          exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
        · rw [h,show t₀.xOut.y = t₀.y from rfl,names.2,Nat.zero_add,rfNew i 3 (by omega)]
          exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
        · rw [h]
          simp only [List.length_map] at hlast
          have lastIdx := chordIdx_last M fringe base 0 (M.chordDarts d) Dnd (by rw [Deq]; simp)
          rw [Dlen,Nat.add_sub_cancel] at lastIdx
          have tdLast := chordTermDarts_getD fringe 0 (M.chordDarts d) Dnd _ (memD r (by omega)) _ le_rfl
          have ie : chordIdx fringe 0 (M.chordDarts d) ((M.chordDarts d).getD r 0) - 0 +
              (fringe ((M.chordDarts d).getD r 0)).length = i := by
            have : (chordSeg M fringe base d).length = (chordTerms M fringe base 0 (M.chordDarts d)).length := rfl
            omega
          rw [ie] at tdLast
          rw [tdLast]
          exact anchor e₃ _ e₃Low (Dsurv _ (memD r (by omega))).2 e₃In
      exact (onFace p hp).2.trans (onFace p' hp').1
  · -- the fringe leaves after the move
    obtain ⟨klt,oB,-,-⟩ := bigon_survivor col b step hk
    obtain ⟨ps,hp⟩ := pairS k hk
    rw [hp]
    set o := (dartCrosswalk M.count (M.bigonErased d)).getD k 0 with ho
    have hf' : f ∈ chordFringe fringe (M.chordDarts d) base w o := hf
    unfold chordFringe at hf'
    by_cases oD : o ∈ M.chordDarts d
    · rw [ite_eq_left oD] at hf'
      obtain ⟨⟨f₀,pi⟩,hfp,rfl⟩ := List.mem_map.mp hf'
      have f₀In : f₀ ∈ fringe o := List.fst_mem_of_mem_zipIdx hfp
      have piLt : pi < (fringe o).length :=
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hfp)).1
      obtain ⟨g₁,g₂⟩ := f₃ _ oB f₀ f₀In
      have tdA : TD.getD (chordIdx fringe 0 (M.chordDarts d) o + pi) 0 = o := by
        have := chordTermDarts_getD fringe 0 (M.chordDarts d) Dnd o oD pi (by omega)
        simpa using this
      have tdB : TD.getD (chordIdx fringe 0 (M.chordDarts d) o + 1 + pi) 0 = o := by
        have := chordTermDarts_getD fringe 0 (M.chordDarts d) Dnd o oD (pi + 1) (by omega)
        rw [show chordIdx fringe 0 (M.chordDarts d) o - 0 + (pi + 1) =
          chordIdx fringe 0 (M.chordDarts d) o + 1 + pi by omega] at this
        exact this
      refine ⟨(anchor _ _ (leafLow o oB f₀ f₀In _ (inputIn f₀)) ps g₁).1,fun link hl => ?_⟩
      simp only [chordLeaf,List.mem_append,List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact ⟨(anchor _ _ (leafLow o oB f₀ f₀In _ (linkIn f₀ link hl).1) ps (g₂ link hl).1).1,
          (anchor _ _ (leafLow o oB f₀ f₀In _ (linkIn f₀ link hl).2) ps (g₂ link hl).2).1⟩
      · simp only [chordYIn,show chordIdx fringe 0 (M.chordDarts d) o + 1 + pi ≠ 0 by omega,↓reduceIte,
          show chordIdx fringe 0 (M.chordDarts d) o + 1 + pi - 1 = chordIdx fringe 0 (M.chordDarts d) o + pi by omega]
        rw [rfNew _ 3 (by omega),rfNew _ 2 (by omega),tdA,tdB]
        exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
    · rw [ite_eq_right oD] at hf'
      obtain ⟨g₁,g₂⟩ := f₃ _ oB f hf'
      exact ⟨(anchor _ _ (leafLow o oB f hf' _ (inputIn f)) ps g₁).1,fun link hl =>
        ⟨(anchor _ _ (leafLow o oB f hf' _ (linkIn f link hl).1) ps (g₂ link hl).1).1,
          (anchor _ _ (leafLow o oB f hf' _ (linkIn f link hl).2) ps (g₂ link hl).2).1⟩⟩
  · -- the stems after the move
    obtain ⟨klt,oB,oP,oQ⟩ := bigon_survivor col b step hk
    obtain ⟨ps,hp⟩ := pairS k hk
    rw [hp]
    set o := (dartCrosswalk M.count (M.bigonErased d)).getD k 0 with ho
    have kIdx : (dartCrosswalk M.count (M.bigonErased d)).idxOf o = k := step.idxOf_getD nd k klt
    have hl' : link ∈ chordStem M stem fringe (chordRename M fringe base d) (M.chordDarts d) base w o := hl
    unfold chordStem at hl'
    rcases List.mem_append.mp hl' with hl' | hl'
    · -- an old strip: the renaming fixes its `Y` ribbons
      obtain ⟨l,hlS,rfl⟩ := List.mem_map.mp hl'
      have fy : ∀ y ∈ chainYs (stem o), chordRename M fringe base d y = y := fun y hy =>
        fixOld y (W.stemNames oB y (List.mem_append_right _ hy))
          (fun hs => sep y hs (List.mem_flatMap.mpr ⟨o,oB,List.mem_append_left _ hy⟩))
      have l1 := fy l.1 (List.mem_flatMap.mpr ⟨l,hlS,by simp⟩)
      have l2 := fy l.2.1 (List.mem_flatMap.mpr ⟨l,hlS,by simp⟩)
      simp only [renameLink,l1,l2]
      obtain ⟨w₁,wD₁,rw₁,c₁,c₂⟩ := f₄ _ oB l hlS
      have wlt : w₁ < M.count := List.mem_range.mp wD₁
      have ob := ((M.mem_blackDarts _).mp oB).2
      have wb : M.black w₁ = false := by
        have := col.black_rot w₁ wlt
        rw [rw₁,ob] at this
        revert this; cases M.black w₁ <;> simp
      have wS : WhiteSurvivor M d w₁ := by
        refine ⟨wlt,wb,fun h => ?_⟩
        rcases rotErased w₁ wlt h wb with e | e
        · rw [rw₁] at e; rw [e,bareR.1] at hlS; exact absurd hlS List.not_mem_nil
        · rw [rw₁] at e; rw [e,bareR.2] at hlS; exact absurd hlS List.not_mem_nil
      have lows := stemLow o oB l hlS
      refine ⟨(dartCrosswalk M.count (M.bigonErased d)).idxOf w₁,List.mem_range.mpr (idxLt _ wS),?_,?_,?_⟩
      · rw [step.rot _ (idxLt _ wS),getD_idxOf (memS _ wS)]
        show (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonSplice d (M.rot w₁)) = k
        rw [rw₁,spOther o oP oQ,kIdx]
      · exact (anchor _ _ (by split <;> omega) ps c₁).1
      · exact (anchor _ _ (by split <;> omega) wS c₂).1
    · -- the new strip of a dart of the segment
      by_cases oD : o ∈ M.chordDarts d
      · rw [ite_eq_left oD,List.mem_singleton] at hl'
        subst hl'
        simp only [chordStemLink,↓reduceIte]
        have tdJ : TD.getD (chordIdx fringe 0 (M.chordDarts d) o) 0 = o := by
          simpa using chordTermDarts_getD fringe 0 (M.chordDarts d) Dnd o oD 0 (Nat.zero_le _)
        obtain ⟨n,hn,hon⟩ : ∃ n, n < r + 1 ∧ M.face^[n] (M.face (M.bigonQ d)) = o := by
          have oD' := oD
          rw [Deq] at oD'
          obtain ⟨n,hn,h⟩ := List.mem_map.mp oD'
          exact ⟨n,List.mem_range.mp hn,h⟩
        rcases n with _ | i
        · -- the surviving `P`: its strip reads `w`, on the face of `w₀`
          simp only [Function.iterate_zero,id] at hon
          have hJ0 : chordIdx fringe 0 (M.chordDarts d) o = 0 := by
            rw [← hon]; exact chordIdx_head fringe 0 _ _
          refine ⟨(dartCrosswalk M.count (M.bigonErased d)).idxOf w₀,List.mem_range.mpr (idxLt _ w₀S),
            by rw [rotW₀,hon,kIdx],?_,?_⟩
          · rw [rfNew _ 2 (by omega),tdJ]; exact M'.sameFace_refl _
          · simp only [chordYIn,hJ0,↓reduceIte]
            rw [wNone]; exact M'.sameFace_refl _
        · -- a later dart: its strip reads the ribbon written after the dart before it
          set oi := M.face^[i] (M.face (M.bigonQ d)) with hoi
          have oiD : oi ∈ M.chordDarts d := by rw [hoi,← getD_D i (by omega)]; exact memD i (by omega)
          have next := chordIdx_next fringe 0 (M.chordDarts d) Dnd i (by rw [Dlen]; omega)
          rw [getD_D (i+1) hn,getD_D i (by omega),hon,← hoi] at next
          have tdPrev : TD.getD (chordIdx fringe 0 (M.chordDarts d) o - 1) 0 = oi := by
            have := chordTermDarts_getD fringe 0 (M.chordDarts d) Dnd oi oiD (fringe oi).length le_rfl
            rw [show chordIdx fringe 0 (M.chordDarts d) oi - 0 + (fringe oi).length =
              chordIdx fringe 0 (M.chordDarts d) o - 1 by omega] at this
            exact this
          have oiS := (Dsurv oi oiD).2
          have rotPrev : M'.rot ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.pair oi)) = k := by
            rw [step.rot _ (idxLt _ oiS),getD_idxOf (memS _ oiS)]
            show (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonSplice d (M.rot (M.pair oi))) = k
            have e : M.rot (M.pair oi) = o := by
              show M.face oi = o
              rw [← hon,Function.iterate_succ_apply']
            rw [e,spOther o oP oQ,kIdx]
          refine ⟨(dartCrosswalk M.count (M.bigonErased d)).idxOf (M.pair oi),List.mem_range.mpr (idxLt _ oiS),
            rotPrev,?_,?_⟩
          · rw [rfNew _ 2 (by omega),tdJ]; exact M'.sameFace_refl _
          · simp only [chordYIn,show chordIdx fringe 0 (M.chordDarts d) o ≠ 0 by omega,↓reduceIte]
            rw [rfNew _ 3 (by omega),tdPrev]; exact M'.sameFace_refl _
      · rw [ite_eq_right oD] at hl'
        exact absurd hl' List.not_mem_nil

end Chord

end SymPlGH.Record.Direct
