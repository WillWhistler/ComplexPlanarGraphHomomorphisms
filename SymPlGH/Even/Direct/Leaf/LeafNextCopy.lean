module

public import SymPlGH.Even.Direct.Leaf.LeafNextNodes
public import SymPlGH.Even.Direct.Bigon.BigonTag1CopyRot

/-!
# The stems and COPY legs after the black leaf petal

See Section 14. The cut of a black leaf petal erases the leaf and,
at the hub, the white dart `pair d` and the corner `e = face d` after it; at a black survivor the second rotation
target after the cut is the second rotation before it, `e` passed over (`blackLeaf_cut_rot2`). After the black leaf
petal every stem ends at the leg of its corner (`tag2_ends`): a strip moved by a clearing reads the old leg of the dart
it lands on. The COPY node of the hub lists the new legs of the clearing that closes the face: read from the bare
corner `ay`, the dart after `e`, they run to the dart before `e`, each the old leg of its dart read through the three
clearings at the hub; every other COPY node keeps its legs. So the COPY legs after the move are the roots after the
move of the surviving black darts at each vertex (`tag2_copyLegs`), in the order of the rotation after the cut
(`tag2_copyRot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- A black dart after the cut of a black leaf petal reads back to a black dart other than `d` and `face d`. -/
theorem tag2_survivor {M M' : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (bl : M.BlackLeafAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {k : ℕ} (hk : k ∈ M'.blackDarts) :
    k < M'.count ∧ srcA M d k ∈ M.blackDarts ∧ srcA M d k ≠ d ∧ srcA M d k ≠ M.face d := by
  refine ⟨((M'.mem_blackDarts k).mp hk).1,?_⟩
  have : srcA M d k ∈ M.blackDarts.filter fun i => decide (i ∉ [d,M.face d]) := by
    rw [← blackLeaf_survivors col sh bl step]; exact List.mem_map_of_mem hk
  simpa using this

/-- **The second rotation after the cut of a black leaf petal** (Lemma 14.9): at a black dart `o` the second rotation
target after the cut is `rot (rot o)`, the erased corner `face d` passed over. -/
theorem blackLeaf_cut_rot2 {M : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (bl : M.BlackLeafAt d) {o : ℕ} (olt : o < M.count) (bo : M.black o = true) :
    M.vertexSplice d (M.rot (M.vertexSplice d (M.rot o))) =
      if M.rot (M.rot o) = M.face d then M.rot (M.rot (M.face d)) else M.rot (M.rot o) := by
  obtain ⟨ee,elt,eb,-,-,-,-,-,-⟩ := bl.facts col sh
  have pdlt := col.pairLt d bl.lt
  have pdw : M.black (M.pair d) = false := by rw [col.blackPair d bl.lt,bl.black]; rfl
  have wo : M.black (M.rot o) = false := by rw [col.black_rot o olt,bo]; rfl
  have Fb : M.black (M.rot (M.rot o)) = true := by rw [col.black_rot _ (col.rotLt o olt),wo]; rfl
  have r₂ : M.rot o ≠ M.pair (M.rot d) := fun h => by rw [h,← ee,eb] at wo; cases wo
  by_cases h₁ : M.rot o = M.pair d
  · -- the dart before `pair d`: its second rotation was `face d`
    have s : M.vertexSplice d (M.rot o) = M.rot (M.face d) := by
      unfold vertexSplice; rw [ite_eq_left h₁,← ee]
    have r2 : M.rot (M.rot o) = M.face d := by rw [h₁,bl.fold,← ee]
    have ayb : M.black (M.rot (M.rot (M.face d))) = true := by
      rw [col.black_rot _ (col.rotLt _ elt),col.black_rot _ elt,eb]; rfl
    have n₁ : M.rot (M.rot (M.face d)) ≠ M.pair d := fun h => by rw [h,pdw] at ayb; cases ayb
    rw [s,r2,ite_eq_left rfl]
    unfold vertexSplice
    rw [ite_eq_right n₁]
    by_cases h : M.rot (M.rot (M.face d)) = M.pair (M.rot d)
    · rw [ite_eq_left h,bl.fold,h]
    · rw [ite_eq_right h]
  · have s : M.vertexSplice d (M.rot o) = M.rot o := by
      unfold vertexSplice; rw [ite_eq_right h₁,ite_eq_right r₂]
    have ne : M.rot (M.rot o) ≠ M.face d := fun h =>
      h₁ (col.rotInj _ (col.rotLt o olt) _ pdlt (h.trans (ee.trans bl.fold.symm)))
    have n₁ : M.rot (M.rot o) ≠ M.pair d := fun h => by rw [h,pdw] at Fb; cases Fb
    have n₂ : M.rot (M.rot o) ≠ M.pair (M.rot d) := fun h => ne (h.trans ee.symm)
    rw [s,ite_eq_right ne]
    unfold vertexSplice
    rw [ite_eq_right n₁,ite_eq_right n₂]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The stems after the black leaf petal end at the corner legs.** -/
theorem tag2_ends (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, linkEnd (rootPetal M hostIn legs root stem fringe d b k)
      (stemPetal M hostIn legs root stem fringe d b k) = legName (M'.name k) := by
  intro k hk
  obtain ⟨klt,oB,-,-⟩ := tag2_survivor W.coloured W.shored bl step hk
  rw [step.name k klt]
  show linkEnd (tag2Root M hostIn legs root stem fringe d b (srcA M d k))
    (tag2Stem M hostIn legs root stem fringe d b (srcA M d k)) = legName (M.name (srcA M d k))
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  generalize srcA M d k = o at oB
  have single : ∀ (ts : List (ℕ × ℕ × ℕ)) (yIn r : ℕ),
      linkEnd (clearLeg ts r) ((clearLinks yIn ts).lookup r).toList = r := fun ts yIn r => by
    have := linkEnd_clearPrefix r [] yIn ts
    rwa [List.append_nil] at this
  by_cases h₂ : o = M.rot (M.rot (M.face d))
  · subst h₂
    simp only [tag2Root,tag2Stem,↓reduceIte,single]
    exact W.ends _ ayB
  by_cases hy : M.vertex o = M.vertex (M.face d)
  · simp only [tag2Root,tag2Stem,h₂,hy,↓reduceIte]
    rw [List.append_assoc,List.append_assoc,linkEnd_clearPrefix,linkEnd_clearPrefix,linkEnd_clearPrefix]
    exact W.ends _ oB
  · simp only [tag2Root,tag2Stem,h₂,hy,↓reduceIte]
    exact W.ends _ oB

/-- The new legs of the clearing at the hub that closes the face are the old legs read through it. -/
theorem tag2ChainCY_legs (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ)
    (nd : ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others).Nodup) :
    (clearChain b (tag2StepY M hostIn fringe d b)
        ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1) =
      ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others).map
        (clearLeg (tag2ChainCY M hostIn legs root stem fringe d b)) := by
  have h := revChain_legs (clearChain b (tag2StepY M hostIn fringe d b)
    ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0)
    (by rw [clearChain_fst]; exact nd)
  rw [clearChain_fst] at h
  exact h

/-- **The COPY legs after the black leaf petal** are the roots of the corners at each vertex after the cut: at the hub
the new legs of its closing clearing, elsewhere the old legs. -/
theorem tag2_copyLegs (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ v ∈ M'.vertexReps, (legsPetal M hostIn legs root stem fringe d b v).Perm
      ((M'.blackDarts.filter fun k => M'.vertex k = v).map (rootPetal M hostIn legs root stem fringe d b)) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨nd3,inB,vay,vde,-,-,-,-,vy,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  obtain ⟨ee,elt,-,-,-,rlt,-,-,-⟩ := bl.facts col sh
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have nd := nd3
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at nd
  obtain ⟨⟨de,day⟩,eay⟩ := nd
  have hBmap := blackLeaf_survivors col sh bl step
  have ndS : (dartCrosswalk M.count (M.vertexErased d)).Nodup := dartCrosswalk_nodup _ _
  have pdw : M.black (M.pair d) = false := by rw [col.blackPair d bl.lt,bl.black]; rfl
  have rdw : M.black (M.rot d) = false := by rw [col.black_rot d bl.lt,bl.black]; rfl
  -- the black survivors lie in the crosswalk
  have inS : ∀ o ∈ M.blackDarts, o ≠ d → o ≠ M.face d → o ∈ dartCrosswalk M.count (M.vertexErased d) := by
    intro o oB od oe
    obtain ⟨olt,ob⟩ := (M.mem_blackDarts o).mp oB
    refine mem_dartCrosswalk.mpr ⟨olt,fun h => ?_⟩
    rcases (mem_vertexErased M d o).mp h with h | h | h | h
    · exact od h
    · rw [h,rdw] at ob; cases ob
    · rw [h,pdw] at ob; cases ob
    · exact oe (h.trans ee.symm)
  obtain ⟨ndAY,ndBY,ndCY⟩ := T.tag2_nds M m hostIn legs physical old root stem fringe W d bl hub b hb
  have py₂ : (legs (M.vertex (M.face d))).Perm
      (root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) := by
    have p := (rotateAt_perm (root (M.face d)) (legs (M.vertex (M.face d)))).symm
    rw [W.tag2_hry bl hub] at p
    exact p
  have rootsY := roots_others_perm M legs root (M.vertex (M.face d)) (M.face d) (M.rot (M.rot (M.face d)))
    (tag1OthersY M legs root d) (W.copyLegs _ vy) py₂ eB ayB rfl vay eay
  have lAY := tag1ChainAY_legs M legs root d b ndAY
  have lBY := tag1ChainBY_legs M legs root stem d b ndBY
  have lCY := tag2ChainCY_legs M hostIn legs root stem fringe d b ndCY
  intro v hv
  obtain ⟨vlt,vrep⟩ : v < M'.count ∧ M'.vertex v = v := by simpa [LiveMap.vertexReps,LiveMap.darts] using hv
  have oS : (dartCrosswalk M.count (M.vertexErased d)).getD v 0 ∈ dartCrosswalk M.count (M.vertexErased d) :=
    step.getD_mem v vlt
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  set c := M.vertex (S.getD v 0) with hc
  -- the darts at `v` after the cut, read back
  have back : ∀ y, y ∈ (M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0) ↔
      (y ∈ M.blackDarts ∧ y ≠ d ∧ y ≠ M.face d) ∧ M.vertex y = c := by
    intro y
    simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨k,⟨hk,vk⟩,rfl⟩
      obtain ⟨klt,kB,kd,ke⟩ := tag2_survivor col sh bl step hk
      refine ⟨⟨kB,kd,ke⟩,(blackLeaf_cut_vertex col col' sh bl step (step.getD_mem k klt) oS).mp ?_⟩
      rw [step.idxOf_getD ndS k klt,step.idxOf_getD ndS v vlt,vk,vrep]
    · rintro ⟨⟨yB,yd,ye⟩,cy⟩
      have yS := inS y yB yd ye
      have yIn : y ∈ M'.blackDarts.map (fun k => S.getD k 0) := by
        rw [hBmap]; exact List.mem_filter.mpr ⟨yB,by simp [yd,ye]⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp yIn
      refine ⟨k,⟨hk,?_⟩,rfl⟩
      have := (blackLeaf_cut_vertex col col' sh bl step yS oS).mpr cy
      rw [step.idxOf_getD ndS k (tag2_survivor col sh bl step hk).1,step.idxOf_getD ndS v vlt,vrep] at this
      exact this
  have ndBack : ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).Nodup := by
    refine List.Nodup.map_on (fun a ha c' hc' e => ?_) (M'.blackDarts_nodup.filter _)
    have al := (tag2_survivor col sh bl step (List.mem_filter.mp ha).1).1
    have cl := (tag2_survivor col sh bl step (List.mem_filter.mp hc').1).1
    rw [← step.idxOf_getD ndS a al,← step.idxOf_getD ndS c' cl,e]
  have target : (M'.blackDarts.filter fun k => M'.vertex k = v).map (rootPetal M hostIn legs root stem fringe d b) =
      ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).map
        (tag2Root M hostIn legs root stem fringe d b) := by
    rw [List.map_map]; rfl
  rw [target]
  set Sy := M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.face d) ∧ i ≠ M.face d ∧
    i ≠ M.rot (M.rot (M.face d))) with hSy
  by_cases cy : c = M.vertex (M.face d)
  · -- the hub: the new legs of the closing clearing there
    have lV : legsPetal M hostIn legs root stem fringe d b v =
        (clearChain b (tag2StepY M hostIn fringe d b)
          ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1) := by
      unfold legsPetal srcA; exact ite_eq_left_iff.mpr fun h => absurd cy h
    rw [lV]
    have key : ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).Perm
        (M.rot (M.rot (M.face d)) :: Sy) := by
      refine (List.perm_ext_iff_of_nodup ndBack (List.nodup_cons.mpr ⟨fun h => ?_,M.blackDarts_nodup.filter _⟩)).mpr
        fun y => ?_
      · simp [hSy] at h
      · rw [back,cy]
        simp only [List.mem_cons,hSy,List.mem_filter,decide_eq_true_eq]
        constructor
        · rintro ⟨⟨yB,yd,ye⟩,vy'⟩
          by_cases ya : y = M.rot (M.rot (M.face d))
          · exact Or.inl ya
          · exact Or.inr ⟨yB,vy',ye,ya⟩
        · rintro (rfl | ⟨yB,vy',ye,-⟩)
          · exact ⟨⟨ayB,Ne.symm day,Ne.symm eay⟩,vay⟩
          · exact ⟨⟨yB,fun h => vde (by rw [← vy',h]),ye⟩,vy'⟩
    refine List.Perm.trans ?_ (key.map _).symm
    have hay : tag2Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))) =
        clearLeg (tag2ChainCY M hostIn legs root stem fringe d b) (tag1SideY M legs root stem d b).r := by
      simp only [tag2Root,↓reduceIte]; rfl
    rw [lCY,List.map_cons,List.map_cons,hay]
    refine List.Perm.cons _ ?_
    have rY : ∀ o ∈ Sy, tag2Root M hostIn legs root stem fringe d b o =
        clearLeg (tag2ChainCY M hostIn legs root stem fringe d b) (clearLeg (tag1ChainBY M legs root stem d b)
          (clearLeg (tag1ChainAY M legs root d b) (root o))) := by
      intro o ho
      obtain ⟨vo,-,oa⟩ : M.vertex o = M.vertex (M.face d) ∧ o ≠ M.face d ∧ o ≠ M.rot (M.rot (M.face d)) := by
        simpa using (List.mem_filter.mp ho).2
      simp only [tag2Root,oa,vo,↓reduceIte]
    rw [List.map_congr_left rY]
    have p : (((Sy.map root).map (clearLeg (tag1ChainAY M legs root d b))).map
        (clearLeg (tag1ChainBY M legs root stem d b))).Perm (tag1SideY M legs root stem d b).others := by
      rw [← lBY,← lAY]; exact (rootsY.map _).map _
    have e : Sy.map (fun o => clearLeg (tag2ChainCY M hostIn legs root stem fringe d b)
        (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o)))) =
        (((Sy.map root).map (clearLeg (tag1ChainAY M legs root d b))).map
          (clearLeg (tag1ChainBY M legs root stem d b))).map
            (clearLeg (tag2ChainCY M hostIn legs root stem fringe d b)) := by
      simp only [List.map_map,Function.comp_def]
    rw [e]
    exact (p.map _).symm
  · -- a vertex away from the move: its COPY node and roots are kept
    have lV : legsPetal M hostIn legs root stem fringe d b v = legs c := by
      unfold legsPetal srcA; exact ite_eq_right_iff.mpr fun h => absurd h cy
    rw [lV]
    have cR : c ∈ M.vertexReps := by
      rw [hc]; exact col.vertex_mem_reps _ (mem_dartCrosswalk.mp oS).1
    have cx : c ≠ M.vertex d := by
      intro h
      obtain ⟨olt,oe⟩ := mem_dartCrosswalk.mp oS
      rcases bl.atLeaf col olt h with h' | h'
      · exact oe ((mem_vertexErased M d _).mpr (Or.inl h'))
      · exact oe ((mem_vertexErased M d _).mpr (Or.inr (Or.inl h')))
    have key : ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).Perm
        (M.blackDarts.filter fun i => M.vertex i = c) := by
      refine (List.perm_ext_iff_of_nodup ndBack (M.blackDarts_nodup.filter _)).mpr fun y => ?_
      rw [back]
      simp only [List.mem_filter,decide_eq_true_eq]
      constructor
      · rintro ⟨⟨yB,-,-⟩,vy'⟩; exact ⟨yB,vy'⟩
      · rintro ⟨yB,vy'⟩
        exact ⟨⟨yB,fun h => cx (by rw [← vy',h]),fun h => cy (by rw [← vy',h])⟩,vy'⟩
    have rR : ∀ o ∈ M.blackDarts.filter (fun i => M.vertex i = c),
        tag2Root M hostIn legs root stem fringe d b o = root o := by
      intro o ho
      have vo : M.vertex o = c := by simpa using (List.mem_filter.mp ho).2
      have oy : M.vertex o ≠ M.vertex (M.face d) := fun h => cy (vo.symm.trans h)
      have oa : o ≠ M.rot (M.rot (M.face d)) := fun h => oy (by rw [h,vay])
      simp only [tag2Root,oa,oy,↓reduceIte]
    refine (W.copyLegs c cR).trans ?_
    rw [← List.map_congr_left rR]
    exact (key.map _).symm

/-- **The COPY legs after the black leaf petal follow the rotation** (Section 14): at the hub the new legs of
the clearing that closes the face are those of the bare corner `ay` and the darts after it, ending at the dart before
`e`; elsewhere they are the old legs; each list follows the rotation after the cut. -/
theorem tag2_copyRot (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    M'.CopyRot (legsPetal M hostIn legs root stem fringe d b) (rootPetal M hostIn legs root stem fringe d b) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨nd3,inB,vay,vde,-,-,-,-,-,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  obtain ⟨ee,elt,-,-,-,-,-,-,-⟩ := bl.facts col sh
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have nd' := nd3
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at nd'
  obtain ⟨⟨-,-⟩,eay⟩ := nd'
  have surv := blackLeaf_blackSurvivors col sh bl
  have nd : (dartCrosswalk M.count (M.vertexErased d)).Nodup := dartCrosswalk_nodup _ _
  have pdw : M.black (M.pair d) = false := by rw [col.blackPair d bl.lt,bl.black]; rfl
  have rdw : M.black (M.rot d) = false := by rw [col.black_rot d bl.lt,bl.black]; rfl
  -- the black survivors lie in the crosswalk
  have inS : ∀ o ∈ M.blackDarts, o ≠ d → o ≠ M.face d → o ∈ dartCrosswalk M.count (M.vertexErased d) := by
    intro o oB od oe
    obtain ⟨olt,ob⟩ := (M.mem_blackDarts o).mp oB
    refine mem_dartCrosswalk.mpr ⟨olt,fun h => ?_⟩
    rcases (mem_vertexErased M d o).mp h with h | h | h | h
    · exact od h
    · rw [h,rdw] at ob; cases ob
    · rw [h,pdw] at ob; cases ob
    · exact oe (h.trans ee.symm)
  -- the black survivors at a vertex
  have target : ∀ V i, i ∈ ((dartCrosswalk M.count (M.vertexErased d)).filter fun o => M.black o).filter
      (fun o => M.vertex o = V) ↔ i ∈ M.blackDarts ∧ i ≠ d ∧ i ≠ M.face d ∧ M.vertex i = V := by
    intro V i
    rw [List.mem_filter,surv,List.mem_filter]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq,and_assoc]
  -- the roots after the move, read back before the cut
  have back : ∀ L : List ℕ, (∀ o ∈ L, o ∈ dartCrosswalk M.count (M.vertexErased d)) →
      (L.map (dartCrosswalk M.count (M.vertexErased d)).idxOf).map (rootPetal M hostIn legs root stem fringe d b) =
        L.map (tag2Root M hostIn legs root stem fringe d b) := by
    intro L hL
    rw [List.map_map]
    refine List.map_congr_left fun o ho => ?_
    show tag2Root M hostIn legs root stem fringe d b
      ((dartCrosswalk M.count (M.vertexErased d)).getD ((dartCrosswalk M.count (M.vertexErased d)).idxOf o) 0) = _
    rw [getD_idxOf (hL o ho)]
  -- the second rotation after the cut
  have rot2 : ∀ o ∈ M.blackDarts, M.vertexSplice d (M.rot (M.vertexSplice d (M.rot o))) =
      if M.rot (M.rot o) = M.face d then M.rot (M.rot (M.face d)) else M.rot (M.rot o) := fun o oB =>
    blackLeaf_cut_rot2 col sh bl ((M.mem_blackDarts o).mp oB).1 ((M.mem_blackDarts o).mp oB).2
  -- the old COPY node of a vertex, read as a cyclic list of its black darts
  have cyc : ∀ V ∈ M.vertexReps, ∃ bs : List ℕ, bs.Nodup ∧ (∀ i, i ∈ bs ↔ i ∈ M.blackDarts ∧ M.vertex i = V) ∧
      legs V = bs.map root ∧ (∀ i ∈ bs, bs.formPerm i = M.rot (M.rot i)) ∧
      ∀ x ∈ bs, ∀ y ∈ bs, root x = root y → x = y := by
    intro V hV
    obtain ⟨bs,p,l,f⟩ := W.copy_rot V hV
    have memb : ∀ i, i ∈ bs ↔ i ∈ M.blackDarts ∧ M.vertex i = V := fun i => by rw [p.mem_iff]; simp
    exact ⟨bs,p.nodup_iff.mpr (M.blackDarts_nodup.filter _),memb,l,f,fun x hx y hy e =>
      W.root_inj ((memb x).mp hx).1 ((memb y).mp hy).1 e⟩
  -- the new legs of the clearings
  obtain ⟨ndAY,ndBY,ndCY⟩ := T.tag2_nds M m hostIn legs physical old root stem fringe W d bl hub b hb
  have lAY := tag1ChainAY_legs M legs root d b ndAY
  have lBY := tag1ChainBY_legs M legs root stem d b ndBY
  have lCY := tag2ChainCY_legs M hostIn legs root stem fringe d b ndCY
  refine step.copy_rot col' nd M.vertex (fun o ho o' ho' => blackLeaf_cut_vertex col col' sh bl step ho ho') _ _
    fun v' hv' => ?_
  obtain ⟨vlt,-⟩ : v' < M'.count ∧ M'.vertex v' = v' := by
    simpa [LiveMap.vertexReps,LiveMap.darts] using hv'
  have oS := step.getD_mem v' vlt
  have tnd : (((dartCrosswalk M.count (M.vertexErased d)).filter fun o => M.black o).filter
      (fun o => M.vertex o = M.vertex ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0))).Nodup :=
    (nd.filter _).filter _
  have cx : M.vertex ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0) ≠ M.vertex d := by
    intro h
    obtain ⟨olt,oe⟩ := mem_dartCrosswalk.mp oS
    rcases bl.atLeaf col olt h with h' | h'
    · exact oe ((mem_vertexErased M d _).mpr (Or.inl h'))
    · exact oe ((mem_vertexErased M d _).mpr (Or.inr (Or.inl h')))
  by_cases cy : M.vertex ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0) = M.vertex (M.face d)
  · -- the hub: from the bare corner `ay` to the dart before `e`
    have lV : legsPetal M hostIn legs root stem fringe d b v' =
        (clearChain b (tag2StepY M hostIn fringe d b)
          ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1) := by
      unfold legsPetal srcA; exact ite_eq_left_iff.mpr fun h => absurd cy h
    obtain ⟨bs,ndb,memb,l,f,binj⟩ := cyc _ (col.vertex_mem_reps _ elt)
    have eIn : M.face d ∈ bs := (memb _).mpr ⟨eB,rfl⟩
    have ayIn : M.rot (M.rot (M.face d)) ∈ bs := (memb _).mpr ⟨ayB,vay⟩
    have two : 2 ≤ bs.length := by
      have h₁ := List.length_erase_of_mem eIn
      have h₂ := List.length_pos_of_mem ((List.mem_erase_of_ne (Ne.symm eay)).mpr ayIn)
      omega
    obtain ⟨os,hos⟩ : ∃ os, rotateAt (M.face d) bs = M.face d :: M.rot (M.rot (M.face d)) :: os :=
      rotateAt_second ndb (fun i => M.rot (M.rot i)) f eIn two
    have hm : (rotateAt (M.face d) bs).map root =
        root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d := by
      rw [← rotateAt_map binj eIn,← l]; exact W.tag2_hry bl hub
    have hosy : os.map root = tag1OthersY M legs root d := by
      rw [hos,List.map_cons,List.map_cons] at hm
      exact (List.cons.inj (List.cons.inj hm).2).2
    have ndr : (M.face d :: M.rot (M.rot (M.face d)) :: os).Nodup := by
      rw [← hos]; exact rotateAt_nodup ndb
    have memr : ∀ i, i ∈ M.face d :: M.rot (M.rot (M.face d)) :: os ↔ i ∈ bs := fun i => by
      rw [← hos]; exact List.mem_rotate
    have frs : ∀ i ∈ M.face d :: M.rot (M.rot (M.face d)) :: os,
        (M.face d :: M.rot (M.rot (M.face d)) :: os).formPerm i = M.rot (M.rot i) := by
      rw [← hos]; intro i hi
      unfold rotateAt at hi ⊢
      rw [List.formPerm_rotate _ ndb]; exact f i (List.mem_rotate.mp hi)
    have ndL := (List.nodup_cons.mp ndr).2
    have memL : ∀ i, i ∈ M.rot (M.rot (M.face d)) :: os ↔ i ∈ bs ∧ i ≠ M.face d := fun i => by
      constructor
      · intro hi
        exact ⟨(memr i).mp (List.mem_cons_of_mem _ hi),fun h => (List.nodup_cons.mp ndr).1 (h ▸ hi)⟩
      · rintro ⟨hb',he⟩
        exact (List.mem_cons.mp ((memr i).mpr hb')).resolve_left he
    have atY : ∀ i ∈ bs, i ≠ d := fun i hi h => vde (by rw [← ((memb i).mp hi).2,h])
    refine ⟨M.rot (M.rot (M.face d)) :: os,(List.perm_ext_iff_of_nodup ndL tnd).mpr fun i => ?_,?_,
      fun o ho => ?_⟩
    · first | rw [memL,target,cy] | (rw [memL, target]; dsimp only; rw [cy])
      constructor
      · rintro ⟨hb',he⟩
        exact ⟨((memb i).mp hb').1,atY i hb',he,((memb i).mp hb').2⟩
      · rintro ⟨iB,-,he,iv⟩
        exact ⟨(memb i).mpr ⟨iB,iv⟩,he⟩
    · have LS : ∀ o ∈ M.rot (M.rot (M.face d)) :: os, o ∈ dartCrosswalk M.count (M.vertexErased d) :=
        fun o ho => by
          obtain ⟨hb',he⟩ := (memL o).mp ho
          exact inS o ((memb o).mp hb').1 (atY o hb') he
      have hay : tag2Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))) =
          clearLeg (tag2ChainCY M hostIn legs root stem fringe d b) (tag1SideY M legs root stem d b).r := by
        simp only [tag2Root,↓reduceIte]; rfl
      have rY : ∀ o ∈ os, tag2Root M hostIn legs root stem fringe d b o =
          clearLeg (tag2ChainCY M hostIn legs root stem fringe d b) (clearLeg (tag1ChainBY M legs root stem d b)
            (clearLeg (tag1ChainAY M legs root d b) (root o))) := by
        intro o ho
        obtain ⟨hb',-⟩ := (memL o).mp (List.mem_cons_of_mem _ ho)
        have vo : M.vertex o = M.vertex (M.face d) := ((memb o).mp hb').2
        have oa : o ≠ M.rot (M.rot (M.face d)) := fun h => (List.nodup_cons.mp ndL).1 (h ▸ ho)
        simp only [tag2Root,oa,vo,↓reduceIte]
      have e2 : (tag1SideY M legs root stem d b).others = os.map (fun o =>
          clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o))) := by
        rw [← lBY,← lAY,← hosy]
        simp only [List.map_map,Function.comp_def]
      rw [lV,lCY,back _ LS,List.map_cons,List.map_cons,hay,e2,List.map_congr_left rY]
      simp only [List.map_map,Function.comp_def]
    · obtain ⟨hb',he⟩ := (memL o).mp ho
      obtain ⟨oB,-⟩ := (memb o).mp hb'
      have fe := formPerm_erase_of_ne ndr List.mem_cons_self (List.mem_cons_of_mem _ ho) he
      rw [List.erase_cons_head] at fe
      show _ = M.vertexSplice d (M.rot (M.vertexSplice d (M.rot o)))
      rw [fe,frs o (List.mem_cons_of_mem _ ho),frs _ List.mem_cons_self,rot2 o oB]
  · -- a vertex away from the move: its COPY node and roots are kept
    have lV : legsPetal M hostIn legs root stem fringe d b v' =
        legs (M.vertex ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0)) := by
      unfold legsPetal srcA; exact ite_eq_right_iff.mpr fun h => absurd h cy
    obtain ⟨bs,ndb,memb,l,f,-⟩ := cyc _ (col.vertex_mem_reps _ (mem_dartCrosswalk.mp oS).1)
    have away : ∀ i ∈ bs, i ≠ d ∧ i ≠ M.face d := fun i hi =>
      ⟨fun h => cx (by rw [← ((memb i).mp hi).2,h]),fun h => cy (by rw [← ((memb i).mp hi).2,h])⟩
    refine ⟨bs,(List.perm_ext_iff_of_nodup ndb tnd).mpr fun i => ?_,?_,fun o ho => ?_⟩
    · rw [target]
      constructor
      · intro hi
        exact ⟨((memb i).mp hi).1,(away i hi).1,(away i hi).2,((memb i).mp hi).2⟩
      · rintro ⟨iB,-,-,iv⟩
        exact (memb i).mpr ⟨iB,iv⟩
    · have rR : ∀ o ∈ bs, tag2Root M hostIn legs root stem fringe d b o = root o := by
        intro o ho
        have vo := ((memb o).mp ho).2
        have oy : M.vertex o ≠ M.vertex (M.face d) := fun h => cy (vo.symm.trans h)
        have oa : o ≠ M.rot (M.rot (M.face d)) := fun h => oy (by rw [h,vay])
        simp only [tag2Root,oa,oy,↓reduceIte]
      rw [lV,l,back _ fun o ho => inS o ((memb o).mp ho).1 (away o ho).1 (away o ho).2,List.map_congr_left rR]
    · obtain ⟨oB,-⟩ := (memb o).mp ho
      have hF : M.rot (M.rot o) ∈ bs := by rw [← f o ho]; exact List.formPerm_apply_mem_of_mem ho
      show _ = M.vertexSplice d (M.rot (M.vertexSplice d (M.rot o)))
      rw [f o ho,rot2 o oB,ite_eq_right (away _ hF).2]

end ReplayTable

end SymPlGH.Record.Direct
