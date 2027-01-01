module

public import SymPlGH.Even.Direct.Leaf.LeafPetalTrack
public import SymPlGH.Even.Direct.Leaf.LeafPetalTyped
public import SymPlGH.Even.Direct.Bigon.BigonTag1State

/-!
# The value of the writer of the black leaf petal

See Lemma 14.9. On a written state at a black leaf petal with a hub of degree at
least
three and at least one fringe leaf of the shore of the leaf on the petal, the writer of the black leaf petal
(`tag2Write`) multiplies the value by `q`: the value of the state is `q⁻¹` times the value of the written drawing, which
is well formed, and the typing of the route is kept (`tag2Write_value`). The sides at the end of the sweep
(`sweepEnd2_sides`, `sweepEnd2_others`), the closing (`tag2Close_keep`, `tag2Close_value`) and the merge of the identity
COPY node of the bare corner of the hub (`tag2Merge_data`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The sides at the end of the sweep of the black leaf petal**: the hub keeps its COPY leg, its legs, its bare corner
and its host ribbons; the leaf keeps its COPY leg and its corner leg, and its other legs grow. -/
theorem sweepEnd2_sides (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide)
    (vIn : ℕ), (sweepEnd2 s base n k fs U V vIn).1.n = U.n ∧ (sweepEnd2 s base n k fs U V vIn).1.r = U.r ∧
      (sweepEnd2 s base n k fs U V vIn).1.ℓ = U.ℓ ∧ (sweepEnd2 s base n k fs U V vIn).1.others = U.others ∧
      (sweepEnd2 s base n k fs U V vIn).1.bin = U.bin ∧ (sweepEnd2 s base n k fs U V vIn).1.bout = U.bout ∧
      (sweepEnd2 s base n k fs U V vIn).2.1.n = V.n ∧ (sweepEnd2 s base n k fs U V vIn).2.1.ℓ = V.ℓ
  | 0, _, _, _, _, _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | _ + 1, _, [], _, _, _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | n + 1, k, f :: rest, U, V, vIn => by
      simp only [sweepEnd2]
      split_ifs
      · exact sweepEnd2_sides s base n (k+1) rest _ V vIn
      · exact sweepEnd2_sides s base n (k+2) _ U _ _

/-- **The other legs of the leaf at the end of the sweep** are its other legs followed by distinct legs of grafts, of
the steps from `k` on. -/
theorem sweepEnd2_others (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide)
    (vIn : ℕ), ∃ l, (sweepEnd2 s base n k fs U V vIn).2.1.others = V.others ++ l ∧ l.Nodup ∧
      ∀ x ∈ l, ∃ k', k ≤ k' ∧ x = sweepName base k' 1
  | 0, _, _, _, _, _ => ⟨[],by simp [sweepEnd2],List.nodup_nil,fun _ h => absurd h List.not_mem_nil⟩
  | _ + 1, _, [], _, _, _ => ⟨[],by simp [sweepEnd2],List.nodup_nil,fun _ h => absurd h List.not_mem_nil⟩
  | n + 1, k, f :: rest, U, V, vIn => by
      simp only [sweepEnd2]
      split_ifs
      · obtain ⟨l,hl,nd,hx⟩ := sweepEnd2_others s base n (k+1) rest { U with y₁ := sweepName base k 0 } V vIn
        exact ⟨l,hl,nd,fun x h => by obtain ⟨k',hk,e⟩ := hx x h; exact ⟨k',by omega,e⟩⟩
      · obtain ⟨l,hl,nd,hx⟩ := sweepEnd2_others s base n (k+2) _ U
          { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } _
        refine ⟨sweepName base (k+1) 1 :: l,by rw [hl]; simp,List.nodup_cons.mpr ⟨fun h => ?_,nd⟩,fun x h => ?_⟩
        · obtain ⟨k',hk,e⟩ := hx _ h
          have := (sweepName_injective base e).1
          omega
        · rcases List.mem_cons.mp h with h | h
          · exact ⟨k+1,by omega,h⟩
          · obtain ⟨k',hk,e⟩ := hx x h
            exact ⟨k',by omega,e⟩

/-- **A leaf of the shore of the leaf on the interval gives a graft**: the other legs of the leaf at the end of the
sweep are not empty. -/
theorem sweepEnd2_others_ne (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide)
    (vIn : ℕ), fs.length ≤ n → (∃ f ∈ fs, f.shore ≠ s) → (sweepEnd2 s base n k fs U V vIn).2.1.others ≠ []
  | 0, _, fs, _, _, _, len, ⟨f,hf,_⟩ => by
      have : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; exact absurd hf List.not_mem_nil
  | _ + 1, _, [], _, _, _, _, ⟨f,hf,_⟩ => absurd hf List.not_mem_nil
  | n + 1, k, f :: rest, U, V, vIn, len, ⟨g,hg,hs⟩ => by
      simp only [sweepEnd2]
      split_ifs with hf
      · have lenRest : rest.length ≤ n := by simpa using len
        refine sweepEnd2_others_ne s base n (k+1) rest _ V vIn lenRest ⟨g,?_,hs⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact absurd hf hs
        · exact hg
      · obtain ⟨l,hl,-,-⟩ := sweepEnd2_others s base n (k+2) _ U
          { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } _
        rw [hl]
        simp

/-- **The host ribbon read by the bare corner of the hub is apart from the ribbons the preparation rewrites**
(Section 14): in a written state at a black leaf petal, the host ribbon read by `ay` is none of the internal ribbons
of the host path of `d`, none of the legs of the three stems and none of the `Y` ribbons of the stem of `d`. -/
theorem leaf_hostIn_apart {K : Type} [Field K] [StarRing K] {M : LiveMap} (T : ReplayTable K) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (bl : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d) :
    hostIn (M.rot (M.rot (M.face d))) ∉ hostName (M.name d) :: pathInternal (fringe d) ∧
    hostIn (M.rot (M.rot (M.face d))) ∉ linkLegs (root d) (stem d) ++ linkLegs (root (M.face d)) (stem (M.face d)) ++
      linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) ∧
    hostIn (M.rot (M.rot (M.face d))) ∉ chainYs (stem d) ∧
    hostIn (M.rot (M.rot (M.face d))) ≠ hostIn (M.face d) := by
  have col := W.coloured
  obtain ⟨nd3,inB,vby,vde,fe,se,sby,vx,vy,only⟩ :=
    blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have byB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  set j := M.rot (M.rot (M.face d)) with hj
  have jlt := ((M.mem_blackDarts j).mp byB).1
  obtain ⟨p,plt,hp⟩ := col.face_surj j jlt
  have pB : p ∈ M.blackDarts :=
    (M.mem_blackDarts p).mpr ⟨plt,by rw [← col.blackFace p plt,hp]; exact ((M.mem_blackDarts j).mp byB).2⟩
  have pd : p ≠ d := by
    rintro rfl
    exact hub hp.symm
  have inProgram : hostIn j ∈ shapePiece M root stem fringe (1,p) := by
    have := hostPath_ins (fringe p) _ _ (W.paths p pB)
    rw [hp] at this
    show hostIn j ∈ hostName (M.name p) :: (fringe p).map FringeLeaf.hostOut
    rw [← this]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨ndG,sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe col W.nodes W.phys W.ends
    W.copyLegs W.paths
  have apart : ∀ k i, k < 3 → i ∈ M.blackDarts → ((1 : ℕ),p) ≠ (k,i) →
      hostIn j ∈ shapePiece M root stem fringe (k,i) → False := fun k i hk hi ne hx =>
    slot_apart _ _ ndG (mem_shapeSlots M 1 p (by omega) pB) (mem_shapeSlots M k i hk hi) ne inProgram hx
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rcases List.mem_cons.mp h with h | h
    · exact apart 1 d (by omega) dB (by simp [pd]) (by rw [h]; exact List.mem_cons_self)
    · rcases pathInternal_mem (fringe d) h with h | h
      · exact apart 1 d (by omega) dB (by simp [pd]) (List.mem_cons_of_mem _ h)
      · exact apart 2 d (by omega) dB (by simp) h
  · simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact apart 0 d (by omega) dB (by simp) h
    · exact apart 0 _ (by omega) eB (by simp) h
    · exact apart 0 _ (by omega) byB (by simp) h
  · exact sepG _ (List.mem_flatMap.mpr ⟨(1,p),mem_shapeSlots M 1 p (by omega) pB,inProgram⟩)
      (List.mem_flatMap.mpr ⟨d,dB,List.mem_append_left _ h⟩)
  · have heMem : hostIn (M.face d) ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut := by
      rw [← hostPath_ins (fringe d) _ _ (W.paths d dB)]; simp
    exact apart 1 d (by omega) dB (by simp [pd]) (by rw [h]; exact heMem)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The closing of the black leaf petal after the preparation and the sweep keeps the other nodes** (Lemma 14.9): the
sweep ends in a state with an empty interval, carrying the other nodes of the prepared state; the closed drawing holds
them with the bare corner of the hub and the nodes of the clearings; every ribbon other than the two cleared COPY legs,
the two legs of the corners of the face and the two host ribbons of the face keeps its name and its word through the
closing. -/
theorem tag2Close_keep (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d)) (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    let se := M.shore (M.face d)
    let U := tag1SideY M legs root stem d b
    let V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
    let fs := tag1Interval M hostIn fringe d b
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let n := fs.length
    let E := sweepEnd2 se b n 8 fs U V vIn
    let mS := T.sweep2 se b m.1.length n 8 fs (T.tag2Prepare M hostIn legs root stem fringe d b m) U V
      (hostIn (M.face d)) vIn
    let mC := T.close2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
    ∃ X', T.SweepState2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 E.2.2 [] b m.1.length (8 + 2 * n) X' ∧
      (∀ v ∈ X, sweepTrack2 se b n 8 fs U V v ∈ X') ∧
      (∃ J, mC.2.2.Perm ([cornerNode (T.L.corner se) E.1.r E.1.bin E.1.bout] ++ X' ++ J ++
        [copyNode T.L ((clearChain b (8 + 2 * n) E.2.1.others 0).map (·.2.1)),
          copyNode T.L ((clearChain b (8 + 2 * n + 1) (E.1.r :: E.1.others) 0).map (·.2.1))])) ∧
      (∀ x ∈ mS.2.1.map Prod.fst, x ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] →
        x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = macroWord mS x) ∧
      (E.1.r :: E.1.others).Nodup ∧ E.2.1.others.Nodup ∧ E.2.1.others ≠ [] ∧
      ∀ o ∈ E.1.others, macroWord mS o = [(T.L.strand se,false)] := by
  intro se U V fs vIn n E mS mC
  have hU : U = tag1SideY M legs root stem d b := rfl
  have Ys := T.tag2_yStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  dsimp only at Ys
  obtain ⟨-,-,-,-,-,words₈,-,-,-,othJ,othNd,-,-,-⟩ := Ys
  obtain ⟨X',Sf,tr⟩ := T.sweep2_end se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  obtain ⟨en,er,eℓ,eo,eb,-,vn,vℓ⟩ := sweepEnd2_sides se b n 8 fs U V vIn
  obtain ⟨l,hl,ndl,-⟩ := sweepEnd2_others se b n 8 fs U V vIn
  have frame := T.sweep2_frame se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  have C := St.core
  -- the other legs of the COPY node of the hub
  have oIn : ∀ o ∈ U.others, o ∈ (T.tag2Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst :=
    fun o ho => C.othersIn T o (List.mem_append_left _ ho)
  have oF : ∀ o ∈ U.others, macroWord mS o =
      macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) o := fun o ho =>
    (frame o (oIn o ho) (C.others o (List.mem_append_left _ ho))).2
  have ndOU : (E.1.r :: E.1.others).Nodup := by
    rw [er,eo]
    refine List.nodup_cons.mpr ⟨fun h => C.others _ (List.mem_append_left _ h) (by simp [coreNames,hU]),othNd⟩
  have ndOV : E.2.1.others.Nodup := by
    rw [hl]; exact ndl
  have oneV : E.2.1.others ≠ [] := sweepEnd2_others_ne se b n 8 fs U V vIn le_rfl graft
  have wOU : ∀ o ∈ E.1.others, macroWord mS o = [(T.L.strand se,false)] := by
    rw [eo]
    intro o ho
    rw [oF o ho]
    exact words₈ o (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)))
  obtain ⟨perm,keep⟩ := T.close2_keep mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b m.1.length (8 + 2 * n) X' Sf mates
    ndOU ndOV oneV wOU
  exact ⟨X',Sf,tr,perm,keep,ndOU,ndOV,oneV,wOU⟩

/-- **The closing of the black face after the preparation and the sweep of the black leaf petal** (Lemma 14.9): the
value of the written state is `q⁻¹` times the value of the closed drawing, which is well formed, and every typing of the
route with physical labels of list `1` is kept. -/
theorem tag2Close_value (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d)) :
    let se := M.shore (M.face d)
    let U := tag1SideY M legs root stem d b
    let V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
    let fs := tag1Interval M hostIn fringe d b
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let n := fs.length
    let E := sweepEnd2 se b n 8 fs U V vIn
    let mS := T.sweep2 se b m.1.length n 8 fs (T.tag2Prepare M hostIn legs root stem fringe d b m) U V
      (hostIn (M.face d)) vIn
    let mC := T.close2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
    macroDenote T.alphabet m = (T.q : K)⁻¹ * macroDenote T.alphabet mC ∧ mC.WellFormed ∧
      ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m mC := by
  intro se U V fs vIn n E mS mC
  obtain ⟨val₈,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨X',Sf,-,-,-,ndOU,ndOV,oneV,wOU⟩ :=
    T.tag2Close_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft X St
  have valS := (T.sweep2_spec se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St).1
  have cv := T.close2_value mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b m.1.length (8 + 2 * n) X' Sf mates
    ndOU ndOV oneV wOU
  refine ⟨val₈.trans (valS.trans cv.1),cv.2,fun R P => ?_⟩
  exact (T.tag2Prepare_typed M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry R P).trans T
    ((T.sweep2_typed R P se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St).trans T
      (T.close2_typed R P mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b m.1.length (8 + 2 * n) X' Sf mates
        ndOU ndOV oneV wOU))

/-- **The data of the merge of the black leaf petal** (Section 14): in the closed drawing the identity COPY node
of the bare corner of the hub, carried along the sweep, is a node on `hy` and `hy'`; its two legs carry the host word
and differ. -/
theorem tag2Merge_data (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d)) :
    let ay := M.rot (M.rot (M.face d))
    let se := M.shore (M.face d)
    let U := tag1SideY M legs root stem d b
    let V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
    let fs := tag1Interval M hostIn fringe d b
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let n := fs.length
    let E := sweepEnd2 se b n 8 fs U V vIn
    let mS := T.sweep2 se b m.1.length n 8 fs (T.tag2Prepare M hostIn legs root stem fringe d b m) U V
      (hostIn (M.face d)) vIn
    let mC := T.close2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
    let hy := sweepTrackName2 se b n 8 fs U V (hostIn ay)
    let hy' := sweepTrackName2 se b n 8 fs U V U.bin
    copyNode T.L [hy,hy'] ∈ mC.2.2 ∧ macroWord mC hy = [(T.L.host,false)] ∧
      macroWord mC hy' = [(T.L.host,false)] ∧ hy ≠ hy' := by
  intro ay se U V fs vIn n E mS mC hy hy'
  have hU : U = tag1SideY M legs root stem d b := rfl
  obtain ⟨nd3,inB,vby,vde,fe,se',sby,vx,vy,only⟩ :=
    blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have byB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have col := W.coloured
  have hostInIn : ∀ i ∈ M.blackDarts, hostIn i ∈ m.2.1.map Prod.fst := fun i hi =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi))))))
      (hostIn i,false) (by simp [LiveMap.cornerOf,cornerNode])
  have hostIn' := hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord
  -- the word of the host ribbon of the bare corner in the prepared drawing
  have P := T.tag2_passStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have Kf := T.tag2Prepare_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  dsimp only at P Kf
  obtain ⟨-,-,-,keep₄,-,-,-,-,-,-,-,-,-⟩ := P
  have notS : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j h => by
    have := sweepName_ge b k j; omega
  obtain ⟨ap₁,ap₂,ap₃,-⟩ := leaf_hostIn_apart T m hostIn legs physical old root stem fringe W d bl hub
  have w₈ : macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) (hostIn ay) = [(T.L.host,false)] := by
    have lt := hb _ (hostInIn ay byB)
    have k₄ := keep₄ _ (hostInIn ay byB) ap₁
    have k₈ := Kf _ k₄.1 (fun h => by
      unfold passLinks at h
      split_ifs at h
      · exact ap₂ (by simp only [List.mem_append]; exact Or.inl (Or.inl (List.dropLast_subset _ h)))
      · rw [linkLegs_append_single] at h
        rcases List.mem_append.mp (List.dropLast_subset _ h) with h | h
        · exact ap₂ (by simp only [List.mem_append]; exact Or.inl (Or.inl h))
        · exact notS _ lt 0 0 (List.mem_singleton.mp h)) (fun h => by
      simp only [chainPairs,List.map_map,Function.comp_def,List.mem_map] at h
      obtain ⟨l,hl,e⟩ := h
      unfold passLinks at hl
      split_ifs at hl
      · exact ap₃ (e ▸ List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
      · rcases List.mem_append.mp hl with hl | hl
        · exact ap₃ (e ▸ List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
        · rw [List.mem_singleton] at hl
          rw [hl] at e
          exact notS _ lt 0 2 e.symm) (fun h => by
      rcases List.mem_append.mp h with h | h
      · exact ap₂ (by simp only [List.mem_append]; exact Or.inl (Or.inr h))
      · rcases List.mem_cons.mp h with h | h
        · exact notS _ lt 5 _ h
        · exact ap₂ (by simp only [List.mem_append]; exact Or.inr h))
    rw [k₈.2,k₄.2]; exact hostIn' ay byB
  -- the state of the sweep, the carried nodes and the closing
  obtain ⟨-,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have hX₂ := T.tag2Prepare_identityX M m hostIn legs physical old root stem fringe W d bl hub b hb X St
  have K := T.tag2Close_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft X St
  obtain ⟨X',Sf₀,tr₀,⟨J,perm₀⟩,keepC₀,-,-,-,-⟩ := K
  have Sf : T.SweepState2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 E.2.2 [] b m.1.length (8 + 2 * n) X' := Sf₀
  have tr : ∀ v ∈ X, sweepTrack2 se b n 8 fs U V v ∈ X' := tr₀
  have perm : mC.2.2.Perm ([cornerNode (T.L.corner se) E.1.r E.1.bin E.1.bout] ++ X' ++ J ++
      [copyNode T.L ((clearChain b (8 + 2 * n) E.2.1.others 0).map (·.2.1)),
        copyNode T.L ((clearChain b (8 + 2 * n + 1) (E.1.r :: E.1.others) 0).map (·.2.1))]) := perm₀
  have keepC : ∀ x ∈ mS.2.1.map Prod.fst, x ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] →
      x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = macroWord mS x := keepC₀
  have trW : ∀ v ∈ X, ∀ p ∈ v.2, macroWord mS (sweepTrackName2 se b n 8 fs U V p.1) =
      macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) p.1 :=
    T.sweep2_trackWord se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  set τ := sweepTrackName2 se b n 8 fs U V with hτ
  have τinj : Function.Injective τ := sweepTrackName2_injective se b n 8 fs U V
  have ecy : sweepTrack2 se b n 8 fs U V (copyNode T.L [hostIn ay,sweepName b 0 4]) =
      copyNode T.L [hy,hy'] := by
    rw [sweepTrack2_eq,renameNode_copyNode_two]; rfl
  have c₂ : copyNode T.L [hy,hy'] ∈ X' := ecy ▸ tr _ hX₂
  have inC : ∀ v ∈ X', v ∈ mC.2.2 := fun v hv => perm.symm.subset (by
    simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hv)))
  -- the words in the swept drawing
  have wSy : macroWord mS hy = [(T.L.host,false)] := by
    rw [trW _ hX₂ (hostIn ay,false) List.mem_cons_self]; exact w₈
  have wSy' : macroWord mS hy' = [(T.L.host,false)] := by
    show macroWord mS (sweepTrackName2 se b n 8 fs U V (sweepName b 0 4)) = _
    rw [trW _ hX₂ (sweepName b 0 4,false) (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact St.core.wordsU.2.2.2.2.2.2.1
  -- the kept words in the closed drawing
  have outX : ∀ v ∈ X', ∀ p ∈ v.2, p.1 ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] := by
    intro v hv p hp h
    refine Sf.xPorts T v hv p hp ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h <;> rw [h] <;>
      simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
  have keepX : ∀ v ∈ X', ∀ p ∈ v.2, macroWord mC p.1 = macroWord mS p.1 := fun v hv p hp =>
    (keepC p.1 (Sf.xName T v hv p hp) (outX v hv p hp)).2
  have oldNe : ∀ j, hostIn ay ≠ sweepName b 0 j := fun j h => by
    have := hb _ (hostInIn ay byB); have := sweepName_ge b 0 j; omega
  exact ⟨inC _ c₂,(keepX _ c₂ (hy,false) List.mem_cons_self).trans wSy,
    (keepX _ c₂ (hy',false) (List.mem_cons_of_mem _ List.mem_cons_self)).trans wSy',
    fun h => oldNe 4 (τinj h)⟩

/-- **The writer of the black leaf petal** (tag 2, Lemma 14.9): on a written state at a black leaf petal whose hub has
degree at least three and whose interval holds a fringe leaf of the shore of the leaf, with a base above every name of
the drawing, the value of the state is `q⁻¹` times the value of the written drawing, which is well formed, and every
typing of the route with physical labels of list `1` is kept. -/
theorem tag2Write_value (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d)) :
    macroDenote T.alphabet m = (T.q : K)⁻¹ * macroDenote T.alphabet (T.tag2Write M hostIn legs root stem fringe d b m) ∧
      (T.tag2Write M hostIn legs root stem fringe d b m).WellFormed ∧
      ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m (T.tag2Write M hostIn legs root stem fringe d b m) := by
  have Cl := T.tag2Close_value M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  have D := T.tag2Merge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  dsimp only at Cl D
  obtain ⟨val,wfC,typC⟩ := Cl
  obtain ⟨c₂,wy,w₂,a₂⟩ := D
  refine ⟨?_,?_,fun R P => ?_⟩
  · obtain ⟨v₂,-,-,-⟩ := T.removeHostCopy_spec _ wfC _ _ _ (List.perm_cons_erase c₂) wy w₂ a₂
    exact val.trans (by rw [v₂]; rfl)
  · exact (T.removeHostCopy_spec _ wfC _ _ _ (List.perm_cons_erase c₂) wy w₂ a₂).2.1
  · have t₂ : TypedStep T R _ (T.tag2Write M hostIn legs root stem fringe d b m) :=
      typedStep_mergeRegion T R _ wfC _ [] _ (List.singleton_sublist.mpr c₂).subperm
        (fun e he => absurd he List.not_mem_nil)
        (fun p hp => by rw [List.mem_singleton.mp hp]; exact w₂.trans wy.symm)
        (fun p hp => by
          rw [List.mem_singleton.mp hp]
          exact ⟨List.not_mem_nil,by simpa using a₂⟩)
        (by simpa using a₂)
    exact (typC R P).trans T t₂

end ReplayTable

end SymPlGH.Record.Direct
