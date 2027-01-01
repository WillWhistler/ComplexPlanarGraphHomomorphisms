module

public import SymPlGH.Even.Direct.Tag3.Tag3ClearData
public import SymPlGH.Even.Direct.White.WhitePetalTyped

@[expose] public section

attribute [local simp] Function.swap

/-!
# The steps of the clearing of a white bigon on the data

See Section 14. The steps of the clearing besides the corner pass,
on the data of a written drawing (`ClearData`): reading a COPY node from another leg (`rotateD`), clearing the stem of a
black dart through its COPY node with the moved chain in the slots of a step (`clearRootD`), a strip on the empty word
at the root of a stem (`insertRootD`), and bundling a stem read from the root (`bundleRootD`) or from the corner
(`bundleCornerD`). Each keeps the value, the written drawing, the face assignment and the plane drawing, names its new
ribbons in the slots of its step, and is a typed step (Theorem 14.1).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Reading the COPY node of the vertex `v` from another leg. -/
def rotateD (D : ClearData) (v : ℕ) (l' : List ℕ) : ClearData :=
  { D with m := T.permCopy D.m (D.legs v) l', legs := Function.update D.legs v l' }

/-- **Reading a COPY node from another leg keeps the written drawing**, and it is a typed step. -/
theorem rotateD_spec (M : LiveMap) (D : ClearData) (hW : D.Written T M) (hF : D.Faces T M) {v : ℕ}
    (hv : v ∈ M.vertexReps) (l' : List ℕ) (rot : (D.legs v).IsRotated l') (b kk : ℕ) (slots : SlotsBelow b kk D.m) :
    let D' := T.rotateD D v l'
    macroDenote T.alphabet D.m = macroDenote T.alphabet D'.m ∧ D'.Written T M ∧ D'.Faces T M ∧
      (D.m.toMap.IsPlanar → D'.m.toMap.IsPlanar) ∧ SlotsBelow b kk D'.m ∧ D'.m.1 = D.m.1 ∧
      (∀ e, macroWord D'.m e = macroWord D.m e) ∧ ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R D.m D'.m := by
  intro D'
  obtain ⟨val, W', names, words, prog, planar⟩ := T.rotateCopy_written M D.m D.hostIn D.legs
    (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem D.fringe hW hv l' rot
  refine ⟨val, W', T.rotateCopy_faces hF _ _, planar, fun e he => slots e ?_, prog, words,
    fun R P => T.typedStep_permCopy_any R P D.m (D.legs v) l'⟩
  have : e ∈ (T.permCopy D.m (D.legs v) l').2.1.map Prod.fst := he
  rwa [names] at this

/-- **The step of a clearing through a COPY node** (Theorem 14.10): the stem of `i` is cleared
through the COPY node of its
vertex read from the root of `i`, the other legs `others` crossed by the moved chain of the slots of the step `kk`;
nothing when the stem is bare. The darts `ds` of the other legs give the faces of the moved strips. -/
def clearRootD (M : LiveMap) (D : ClearData) (i : ℕ) (ds : List ℕ) (b kk e₀ : ℕ) : ClearData :=
  if D.stem i = [] then D else
    { m := T.clearOpt D.m (M.shore i) (D.root i) (D.stem i) (clearChain b kk (ds.map D.root) 0) (sweepName b kk 0)
        (chainOut (sweepName b kk 0) (clearChain b kk (ds.map D.root) 0)) e₀
      hostIn := D.hostIn
      legs := Function.update D.legs (M.vertex i)
        (legName (M.name i) :: (clearChain b kk (ds.map D.root) 0).map (·.2.1))
      root := clearedRoot D.root i (legName (M.name i)) (clearChain b kk (ds.map D.root) 0)
      stem := clearedStem D.root D.stem i (sweepName b kk 0) (clearChain b kk (ds.map D.root) 0)
      fringe := D.fringe
      old := D.old ++ bundleJunctions D.m (D.stem i) (sweepName b kk 0)
        (chainOut (sweepName b kk 0) (clearChain b kk (ds.map D.root) 0)) e₀
      rf := clearedFace M D.rf D.root i (sweepName b kk 0) (clearChain b kk (ds.map D.root) 0) ds }

set_option maxHeartbeats 800000 in
/-- **The step of a clearing keeps the written drawing** (Section 14), and it is a typed step. -/
theorem clearRootD_spec (M : LiveMap) (D : ClearData) (hW : D.Written T M) (hF : D.Faces T M) {i : ℕ}
    (hi : i ∈ M.blackDarts) (ds : List ℕ) (hl : D.legs (M.vertex i) = D.root i :: ds.map D.root)
    (hds : (i :: ds).Perm (M.blackDarts.filter fun k => M.vertex k = M.vertex i)) (dsne : ds ≠ [])
    (adj : ∀ (pre : List ℕ) (a b : ℕ) (post : List ℕ), i :: ds = pre ++ a :: b :: post → M.rot (M.rot a) = b)
    (last : ∀ z, ds.getLast? = some z → M.rot (M.rot z) = i)
    (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length) :
    let D' := T.clearRootD M D i ds b kk e₀
    macroDenote T.alphabet D.m = macroDenote T.alphabet D'.m ∧ D'.Written T M ∧ D'.Faces T M ∧
      (D.m.toMap.IsPlanar → D'.m.toMap.IsPlanar) ∧ SlotsBelow b (kk + 1) D'.m ∧
      D'.m.1.length ≥ D.m.1.length ∧ (∀ x < D.m.1.length, D'.m.1.word x = D.m.1.word x) ∧
      D'.stem i = [] ∧ ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R D.m D'.m := by
  intro D'
  by_cases hs : D.stem i = []
  · have e : D' = D := by simp [D', clearRootD, hs]
    rw [e]
    exact ⟨rfl, hW, hF, id, slots.mono (by omega), le_refl _, fun _ _ => rfl, hs,
      fun R _ => typedStep_refl T R D.m⟩
  set ts := clearChain b kk (ds.map D.root) 0 with hts
  have dmne : ds.map D.root ≠ [] := by simpa using dsne
  obtain ⟨tsne, tsFst, outNe, apartB, ndts, tsNames, outName⟩ := clearChain_props b kk (ds.map D.root) dmne
  have BNew := slots.fresh 0
  obtain ⟨jo, hjo⟩ := outName
  have B'New : chainOut (sweepName b kk 0) ts ∉ D.m.2.1.map Prod.fst := by rw [hjo]; exact slots.fresh jo
  have tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ D.m.2.1.map Prod.fst ∧ x ≠ sweepName b kk 0 ∧
      x ≠ chainOut (sweepName b kk 0) ts := by
    intro x hx
    obtain ⟨j, hj⟩ := tsNames x hx
    exact ⟨by rw [hj]; exact slots.fresh j, (apartB x hx).1, (apartB x hx).2⟩
  obtain ⟨v, W', -, names, -, progs, planar, X, hn, nd, -⟩ := T.clearRoot_written M D.m D.hostIn D.legs
    (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem D.fringe hW hi ds hl hds hs ts tsne tsFst
    (sweepName b kk 0) _ e₀ rfl BNew B'New (Ne.symm outNe) tsFresh ndts empty helen
  have typed : ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R D.m
      (T.clearOpt D.m (M.shore i) (D.root i) (D.stem i) ts (sweepName b kk 0) (chainOut (sweepName b kk 0) ts) e₀) :=
    fun R P => T.typedStep_clearOpt R P D.m hW.wf (M.shore i) (D.root i) (ds.map D.root) (D.stem i) X hn nd
      (hW.chains i hi) (sweepName b kk 0) _ e₀ BNew B'New (Ne.symm outNe) empty helen ts tsFst rfl tsFresh
  have F' := T.clearRoot_faces M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
    D.fringe D.rf hW hF hi ds hl hds hs ts tsne tsFst (sweepName b kk 0) _ e₀ rfl BNew B'New (Ne.symm outNe) tsFresh
    ndts empty helen adj last
  simp only [D', clearRootD, hs, ↓reduceIte]
  refine ⟨v, W', F', planar, fun x hx => ?_, progs.1, progs.2, by simp [clearedStem], typed⟩
  rcases names x hx with h | h
  · exact (slots x h).imp_right fun ⟨k, j, hk, e'⟩ => ⟨k, j, by omega, e'⟩
  · right
    simp only [clearFresh, hs, ↓reduceIte, List.mem_cons, List.mem_append] at h
    rcases h with rfl | rfl | h
    · exact ⟨kk, 0, by omega, rfl⟩
    · exact ⟨kk, jo, by omega, hjo⟩
    · obtain ⟨j, hj⟩ := tsNames x (by
        rcases h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h)
      exact ⟨kk, j, by omega, hj⟩

/-- **The step of a strip on the empty word at the root of `i`** (Section 14), in the slots `0, 1, 2` of the
step `kk`, the COPY node of the vertex of `i` read from the root of `i` with the other legs `others`. -/
def insertRootD (M : LiveMap) (D : ClearData) (i : ℕ) (others : List ℕ) (b kk e₀ : ℕ) : ClearData :=
  { m := T.insertStrip D.m (M.shore i) (D.root i) (sweepName b kk 0) (sweepName b kk 1) (sweepName b kk 2) e₀ others
    hostIn := D.hostIn
    legs := Function.update D.legs (M.vertex i) (sweepName b kk 0 :: others)
    root := Function.update D.root i (sweepName b kk 0)
    stem := Function.update D.stem i ((sweepName b kk 1, sweepName b kk 2, D.root i, false) :: D.stem i)
    fringe := D.fringe
    old := D.old ++ stripJ e₀ (sweepName b kk 1) (sweepName b kk 2)
    rf := fun e => if e = sweepName b kk 1 then M.pair i else if e = sweepName b kk 2 then M.rotBefore i else D.rf e }

/-- **The step of a strip on the empty word keeps the written drawing** (Section 14), and it is a typed step.
-/
theorem insertRootD_spec (M : LiveMap) (D : ClearData) (hW : D.Written T M) (hF : D.Faces T M) {i : ℕ}
    (hi : i ∈ M.blackDarts) (others : List ℕ) (hl : D.legs (M.vertex i) = D.root i :: others)
    (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length) :
    let D' := T.insertRootD M D i others b kk e₀
    macroDenote T.alphabet D.m = macroDenote T.alphabet D'.m ∧ D'.Written T M ∧ D'.Faces T M ∧
      (D.m.toMap.IsPlanar → D'.m.toMap.IsPlanar) ∧ SlotsBelow b (kk + 1) D'.m ∧ D'.m.1 = D.m.1 ∧
      D'.stem i = (sweepName b kk 1, sweepName b kk 2, D.root i, false) :: D.stem i ∧
        ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R D.m D'.m := by
  intro D'
  have new : ∀ e ∈ [sweepName b kk 0, sweepName b kk 1, sweepName b kk 2], e ∉ D.m.2.1.map Prod.fst := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact slots.fresh _
  have nd : [sweepName b kk 0, sweepName b kk 1, sweepName b kk 2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, by simp⟩⟩ <;> have := (sweepName_injective b e).2 <;> omega
  obtain ⟨v, W', keep, names, wra', wy, wy', prog⟩ := T.insertRoot_written M D.m D.hostIn D.legs
    (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem D.fringe hW hi others hl (sweepName b kk 0)
    (sweepName b kk 1) (sweepName b kk 2) e₀ new nd empty helen
  have yy' : sweepName b kk 1 ≠ sweepName b kk 2 := fun e => by have := (sweepName_injective b e).2; omega
  have F' := T.insertRoot_faces M D.m _ D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
    D.fringe D.rf hW hF hi (sweepName b kk 0) (sweepName b kk 1) (sweepName b kk 2) e₀ names (fun e he => (keep e he).2)
    wra' wy wy' (slots.fresh 1) (slots.fresh 2) yy'
  have vi : M.vertex i ∈ M.vertexReps := hW.coloured.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1
  have hn := WrittenData.copy_layout T hW vi
  rw [hl] at hn
  have planar : D.m.toMap.IsPlanar → D'.m.toMap.IsPlanar := fun pl =>
    T.insertStrip_isPlanar D.m hW.wf (M.shore i) (D.root i) (sweepName b kk 0) (sweepName b kk 1)
      (sweepName b kk 2) e₀ others _ hn new nd pl
  have typed : ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R D.m D'.m := fun R P =>
    T.typedStep_insertStrip R P D.m hW.wf (M.shore i) (D.root i) (sweepName b kk 0) (sweepName b kk 1)
      (sweepName b kk 2) e₀ others ((List.sublist_append_left _ _).subperm.trans hn.symm.subperm) new nd empty helen
  refine ⟨v, W', F', planar, fun x hx => ?_, prog, by simp [D', insertRootD], typed⟩
  rcases names x hx with h | h
  · exact (slots x h).imp_right fun ⟨k, j, hk, e'⟩ => ⟨k, j, by omega, e'⟩
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨kk, 0, by omega, rfl⟩
    · exact ⟨kk, 1, by omega, rfl⟩
    · exact ⟨kk, 2, by omega, rfl⟩

/-- **The step of a bundling of the stem of `i` read from the root**, the bundles in the slots `3, 4` of the step
`kk`. -/
def bundleRootD (M : LiveMap) (D : ClearData) (i b kk e₀ : ℕ) : ClearData :=
  { m := T.bundleChainStep D.m (M.shore i) (D.root i) (D.stem i) (sweepName b kk 3) (sweepName b kk 4) e₀
    hostIn := D.hostIn
    legs := D.legs
    root := D.root
    stem := bundledStem D.stem i (sweepName b kk 3, sweepName b kk 4, legName (M.name i), true)
    fringe := D.fringe
    old := D.old ++ bundleJunctions D.m (D.stem i) (sweepName b kk 3) (sweepName b kk 4) e₀
    rf := fun e => if e = sweepName b kk 4 then M.pair i else if e = sweepName b kk 3 then M.rotBefore i else D.rf e }

/-- **The step of a bundling from the root keeps the written drawing** (Theorem 14.10 and
Lemma 14.23), and it is a typed step.
-/
theorem bundleRootD_spec (M : LiveMap) (D : ClearData) (hW : D.Written T M) (hF : D.Faces T M) {i : ℕ}
    (hi : i ∈ M.blackDarts) (ne : D.stem i ≠ []) (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m)
    (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length) :
    let D' := T.bundleRootD M D i b kk e₀
    macroDenote T.alphabet D.m = macroDenote T.alphabet D'.m ∧ D'.Written T M ∧ D'.Faces T M ∧
      (D.m.toMap.IsPlanar → D'.m.toMap.IsPlanar) ∧ SlotsBelow b (kk + 1) D'.m ∧
      D'.m.1.length ≥ D.m.1.length ∧ (∀ x < D.m.1.length, D'.m.1.word x = D.m.1.word x) ∧
      D'.stem i = [(sweepName b kk 3, sweepName b kk 4, legName (M.name i), true)] ∧
        ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R D.m D'.m := by
  intro D'
  have BB' : sweepName b kk 3 ≠ sweepName b kk 4 := fun e => by have := (sweepName_injective b e).2; omega
  obtain ⟨v, W', ⟨more, hmore⟩, names, -, -, -⟩ := T.bundleRoot_written M D.m D.hostIn D.legs
    (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem D.fringe hW hi ne (sweepName b kk 3)
    (sweepName b kk 4) e₀ (slots.fresh 3) (slots.fresh 4) BB' empty helen
  have F' := bundleRoot_faces hW hF hi ne (sweepName b kk 3) (sweepName b kk 4) e₀ (slots.fresh 3) (slots.fresh 4) BB'
    empty helen
  obtain ⟨ndL, LY, -⟩ := hW.innerLegs_apart hi
  have nd : (linkLegs (D.root i) (D.stem i) ++ chainYs (D.stem i)).Nodup :=
    List.nodup_append.mpr ⟨ndL, hW.stemYs i hi, fun a ha c hc e => LY a ha (e ▸ hc)⟩
  have planar : D.m.toMap.IsPlanar → D'.m.toMap.IsPlanar := fun pl =>
    T.bundleChainStep_isPlanar D.m hW.wf (M.shore i) (D.root i) (D.stem i) ne _ (hW.bundleLayout hi) nd
      (hW.chains i hi) _ _ e₀ (slots.fresh 3) (slots.fresh 4) BB' empty helen pl
  have typed : ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R D.m D'.m := fun R P =>
    T.petalBundle_typed R P D.m hW.wf (M.shore i) (D.root i) (D.stem i) ne _ _ e₀ _ (hW.bundleLayout hi) nd
      (hW.chains i hi) (slots.fresh 3) (slots.fresh 4) BB' empty helen
      (fun l hl => T.matesOn_old _ ((hW.chains i hi).2 l hl).2.1)
  refine ⟨v, W', F', planar, fun x hx => ?_, ?_, fun x hx => ?_, by simp [D', bundleRootD, bundledStem], typed⟩
  · rcases (names x).mp hx with ⟨h, -⟩ | rfl | rfl
    · exact (slots x h).imp_right fun ⟨k, j, hk, e'⟩ => ⟨k, j, by omega, e'⟩
    · exact Or.inr ⟨kk, 3, by omega, rfl⟩
    · exact Or.inr ⟨kk, 4, by omega, rfl⟩
  · show (T.bundleChainStep D.m (M.shore i) (D.root i) (D.stem i) _ _ e₀).1.length ≥ _
    rw [hmore, List.length_append]; omega
  · show (T.bundleChainStep D.m (M.shore i) (D.root i) (D.stem i) _ _ e₀).1.word x = _
    rw [hmore]; exact WordProgram.word_append _ _ hx

/-- **The step of a bundling of the stem of `i` read from the corner**, the bundles in the slots `3, 4` of the step
`kk`. -/
def bundleCornerD (M : LiveMap) (D : ClearData) (i b kk e₀ : ℕ) : ClearData :=
  { m := T.bundleChainStep D.m (M.shore i) (legName (M.name i)) (revLinks (D.root i) (D.stem i)) (sweepName b kk 3)
      (sweepName b kk 4) e₀
    hostIn := D.hostIn
    legs := D.legs
    root := D.root
    stem := bundledStem D.stem i (sweepName b kk 3, sweepName b kk 4, legName (M.name i), false)
    fringe := D.fringe
    old := D.old ++ bundleJunctions D.m (revLinks (D.root i) (D.stem i)) (sweepName b kk 3) (sweepName b kk 4) e₀
    rf := fun e => if e = sweepName b kk 3 then M.pair i else if e = sweepName b kk 4 then M.rotBefore i else D.rf e }

/-- **The step of a bundling from the corner keeps the written drawing** (Theorem 14.10 and
Lemma 14.23), and it is a typed
step. -/
theorem bundleCornerD_spec (M : LiveMap) (D : ClearData) (hW : D.Written T M) (hF : D.Faces T M) {i : ℕ}
    (hi : i ∈ M.blackDarts) (ne : D.stem i ≠ []) (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m)
    (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length) :
    let D' := T.bundleCornerD M D i b kk e₀
    macroDenote T.alphabet D.m = macroDenote T.alphabet D'.m ∧ D'.Written T M ∧ D'.Faces T M ∧
      (D.m.toMap.IsPlanar → D'.m.toMap.IsPlanar) ∧ SlotsBelow b (kk + 1) D'.m ∧
      D'.m.1.length ≥ D.m.1.length ∧ (∀ x < D.m.1.length, D'.m.1.word x = D.m.1.word x) ∧
      D'.stem i = [(sweepName b kk 3, sweepName b kk 4, legName (M.name i), false)] ∧
        ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R D.m D'.m := by
  intro D'
  have BB' : sweepName b kk 3 ≠ sweepName b kk 4 := fun e => by have := (sweepName_injective b e).2; omega
  obtain ⟨v, W', ⟨more, hmore⟩, names, -, -, -⟩ := T.bundleCorner_written M D.m D.hostIn D.legs
    (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem D.fringe hW hi ne (sweepName b kk 3)
    (sweepName b kk 4) e₀ (slots.fresh 3) (slots.fresh 4) BB' empty helen
  have F' := bundleCorner_faces hW hF hi ne (sweepName b kk 3) (sweepName b kk 4) e₀ (slots.fresh 3) (slots.fresh 4)
    BB' empty helen
  have hend : linkEnd (D.root i) (D.stem i) = legName (M.name i) := hW.ends i hi
  obtain ⟨ndL, LY, -⟩ := hW.innerLegs_apart hi
  have ndY : (chainYs (D.stem i)).Nodup := hW.stemYs i hi
  obtain ⟨nodesRev, -⟩ := linkNodes_revLinks (T.strip (M.shore i)) (D.root i) (D.stem i)
  rw [hend] at nodesRev
  have legsRev := revLinks_legs (D.root i) (D.stem i)
  rw [hend] at legsRev
  have ysRev := revLinks_ys (D.root i) (D.stem i)
  have nd : (linkLegs (legName (M.name i)) (revLinks (D.root i) (D.stem i)) ++
      chainYs (revLinks (D.root i) (D.stem i))).Nodup := by
    rw [legsRev]
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr ndL, ysRev.nodup_iff.mpr ndY, fun a ha c hc e => ?_⟩
    subst e
    exact LY a (List.mem_reverse.mp ha) (ysRev.subset hc)
  have cw := revLinks_chainWords (hW.chains i hi)
  rw [hend] at cw
  have hn : D.m.2.2.Perm (linkNodes (T.strip (M.shore i)) (legName (M.name i)) (revLinks (D.root i) (D.stem i)) ++
      (M.corners T.L D.hostIn ++ M.copies T.L D.legs ++ ((D.fringe i).flatMap (FringeLeaf.nodes T) ++
        (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap (fun k =>
          linkNodes (T.strip (M.shore k)) (D.root k) (D.stem k) ++ (D.fringe k).flatMap (FringeLeaf.nodes T))) ++
            D.old)) := by
    rw [nodesRev]
    exact (hW.bundleLayout hi).trans ((List.reverse_perm _).symm.append_right _)
  have planar : D.m.toMap.IsPlanar → D'.m.toMap.IsPlanar := fun pl =>
    T.bundleChainStep_isPlanar D.m hW.wf (M.shore i) (legName (M.name i)) (revLinks (D.root i) (D.stem i))
      (revLinks_ne_nil ne) _ hn nd cw _ _ e₀ (slots.fresh 3) (slots.fresh 4) BB' empty helen pl
  have typed : ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R D.m D'.m := fun R P =>
    T.petalBundle_typed R P D.m hW.wf (M.shore i) (legName (M.name i)) (revLinks (D.root i) (D.stem i))
      (revLinks_ne_nil ne) _ _ e₀ _ hn nd cw (slots.fresh 3) (slots.fresh 4) BB' empty helen
      (fun l hl => T.matesOn_old _ (cw.2 l hl).2.1)
  refine ⟨v, W', F', planar, fun x hx => ?_, ?_, fun x hx => ?_, by simp [D', bundleCornerD, bundledStem], typed⟩
  · rcases (names x).mp hx with ⟨h, -⟩ | rfl | rfl
    · exact (slots x h).imp_right fun ⟨k, j, hk, e'⟩ => ⟨k, j, by omega, e'⟩
    · exact Or.inr ⟨kk, 3, by omega, rfl⟩
    · exact Or.inr ⟨kk, 4, by omega, rfl⟩
  · show (T.bundleChainStep D.m (M.shore i) (legName (M.name i)) (revLinks (D.root i) (D.stem i)) _ _ e₀).1.length ≥ _
    rw [hmore, List.length_append]; omega
  · show (T.bundleChainStep D.m (M.shore i) (legName (M.name i)) (revLinks (D.root i) (D.stem i)) _ _ e₀).1.word x = _
    rw [hmore]; exact WordProgram.word_append _ _ hx

end ReplayTable

end SymPlGH.Record.Direct
