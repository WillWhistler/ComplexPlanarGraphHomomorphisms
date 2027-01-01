module

public import SymPlGH.Even.Direct.Leaf.LeafNextHub

/-!
# The nodes written by the black leaf petal

Lemmas 14.9 and 14.22. Read through the darts
after the vertex cut of the black leaf petal, the corners after the move are the bare corner `ay` and the corners away
from the move (`tag2_corners`), the COPY nodes are the COPY node of the hub on the new legs of its closing clearing and
those of the vertices away from the move (`tag2_copies`), and the stems, fringe leaves and grafted decoders are the
physical rest, the strips of the preparation and of the closing at the hub, the slid leaves and the grafted decoders
(`tag2_physical`). So the nodes of the drawing written by the black leaf petal are the corners and COPY nodes of the
live map after the cut, the detached COPY node of the leaf, the physical material after the move and the non-physical
nodes (`tag2WriteHub_nodes`, `tag2Write_nodes`, `tag2WriteBare_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The black dart before the bare corner `ay` in its face** (Lemma 14.9): `pair (rot e)` is a black dart other than
the three darts of the move, away from the hub and the leaf, whose face successor is `ay`. -/
theorem tag2_py (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) :
    M.pair (M.rot (M.face d)) ∈ M.blackDarts ∧ M.vertex (M.pair (M.rot (M.face d))) ≠ M.vertex (M.face d) ∧
      M.vertex (M.pair (M.rot (M.face d))) ≠ M.vertex d ∧
      M.face (M.pair (M.rot (M.face d))) = M.rot (M.rot (M.face d)) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨ee,elt,eb,fe,ed,rlt,rb,ve,vr⟩ := bl.facts col sh
  have r1 := col.rotLt _ elt
  have plt := col.pairLt _ r1
  have rw' : M.black (M.rot (M.face d)) = false := by rw [col.black_rot _ elt,eb]; rfl
  have pb : M.black (M.pair (M.rot (M.face d))) = true := by rw [col.blackPair _ r1,rw']; rfl
  have shp : M.shore (M.pair (M.rot (M.face d))) = !M.shore (M.face d) := by
    rw [(sh _ r1).2,(sh _ elt).1]
  have she : M.shore (M.face d) = !M.shore d := by rw [ee,(sh _ rlt).2,(sh d bl.lt).1]
  refine ⟨(M.mem_blackDarts _).mpr ⟨plt,pb⟩,fun h => ?_,fun h => ?_,?_⟩
  · have := shore_of_vertex col sh plt elt h
    rw [shp] at this
    cases hs : M.shore (M.face d) <;> simp [hs] at this
  · obtain ⟨-,-,-,-,-,-,-,-,-,only⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
    have hmem : M.pair (M.rot (M.face d)) ∈ M.blackDarts.filter fun i => M.vertex i = M.vertex d :=
      List.mem_filter.mpr ⟨(M.mem_blackDarts _).mpr ⟨plt,pb⟩,by simpa using h⟩
    rw [only] at hmem
    have e₁ : M.rot (M.face d) = M.pair d := by
      have h' := congrArg M.pair (List.mem_singleton.mp hmem)
      rwa [col.pairPair _ r1] at h'
    exact hub (by rw [e₁]; exact bl.fold.trans ee.symm)
  · show M.rot (M.pair (M.pair (M.rot (M.face d)))) = _
    rw [col.pairPair _ r1]

/-- **The black darts after the cut of a black leaf petal, read before the cut**: the bare corner `ay`, the other darts
at the hub and the darts away from the hub and the leaf. -/
theorem tag2_survivors_split (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) :
    (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d])).Perm
      (M.rot (M.rot (M.face d)) ::
        ((M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.face d) ∧ i ≠ M.face d ∧
           i ≠ M.rot (M.rot (M.face d)))) ++
         (M.blackDarts.filter fun i => decide (M.vertex i ≠ M.vertex d ∧ M.vertex i ≠ M.vertex (M.face d))))) ∧
    (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rot (M.rot (M.face d))])).Perm
      ((M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.face d) ∧ i ≠ M.face d ∧
           i ≠ M.rot (M.rot (M.face d)))) ++
         (M.blackDarts.filter fun i => decide (M.vertex i ≠ M.vertex d ∧ M.vertex i ≠ M.vertex (M.face d)))) := by
  obtain ⟨nd3,inB,vay,vde,-,-,-,-,-,only⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have nd := nd3
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at nd
  obtain ⟨⟨de,day⟩,eay⟩ := nd
  have ndB := M.blackDarts_nodup
  -- a black dart at the leaf is `d`
  have atLeaf : ∀ i ∈ M.blackDarts, M.vertex i = M.vertex d → i = d := fun i hi hv => by
    have : i ∈ M.blackDarts.filter fun j => M.vertex j = M.vertex d := List.mem_filter.mpr ⟨hi,by simpa using hv⟩
    rw [only] at this
    exact List.mem_singleton.mp this
  have hT : ((M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.face d) ∧ i ≠ M.face d ∧
      i ≠ M.rot (M.rot (M.face d)))) ++
      (M.blackDarts.filter fun i => decide (M.vertex i ≠ M.vertex d ∧ M.vertex i ≠ M.vertex (M.face d)))).Nodup := by
    refine List.nodup_append.mpr ⟨ndB.filter _,ndB.filter _,?_⟩
    intro a ha c hc e
    subst e
    simp only [List.mem_filter,decide_eq_true_eq] at ha hc
    exact hc.2.2 ha.2.1
  refine ⟨(List.perm_ext_iff_of_nodup (ndB.filter _) (List.nodup_cons.mpr ⟨?_,hT⟩)).mpr fun i => ?_,
    (List.perm_ext_iff_of_nodup (ndB.filter _) hT).mpr fun i => ?_⟩
  · simp only [List.mem_append,List.mem_filter,decide_eq_true_eq,not_or,and_assoc]
    exact ⟨fun h => h.2.2.2 rfl,fun h => h.2.2 vay⟩
  · simp only [List.mem_cons,List.mem_append,List.mem_filter,decide_eq_true_eq,List.not_mem_nil,or_false,not_or]
    constructor
    · rintro ⟨iB,id,ie⟩
      by_cases hy : M.vertex i = M.vertex (M.face d)
      · by_cases ia : i = M.rot (M.rot (M.face d))
        · exact Or.inl ia
        · exact Or.inr (Or.inl ⟨iB,hy,ie,ia⟩)
      · exact Or.inr (Or.inr ⟨iB,fun hx => id (atLeaf i iB hx),hy⟩)
    · rintro (rfl | ⟨iB,hy,ie,-⟩ | ⟨iB,hx,hy⟩)
      · exact ⟨ayB,Ne.symm day,Ne.symm eay⟩
      · exact ⟨iB,fun h => vde (by rw [← hy,h]),ie⟩
      · exact ⟨iB,fun h => hx (by rw [h]),fun h => hy (by rw [h])⟩
  · simp only [List.mem_cons,List.mem_append,List.mem_filter,decide_eq_true_eq,List.not_mem_nil,or_false,not_or]
    constructor
    · rintro ⟨iB,id,ie,ia⟩
      by_cases hy : M.vertex i = M.vertex (M.face d)
      · exact Or.inl ⟨iB,hy,ie,ia⟩
      · exact Or.inr ⟨iB,fun hx => id (atLeaf i iB hx),hy⟩
    · rintro (⟨iB,hy,ie,ia⟩ | ⟨iB,hx,hy⟩)
      · exact ⟨iB,fun h => vde (by rw [← hy,h]),ie,ia⟩
      · exact ⟨iB,fun h => hx (by rw [h]),fun h => hy (by rw [h]),fun h => hy (by rw [h,vay])⟩

/-- The black darts after the cut of a black leaf petal, read before the cut: `ay` and the darts away from the move. -/
theorem tag2_survivors_corners (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) :
    (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d])).Perm
      (M.rot (M.rot (M.face d)) ::
        M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rot (M.rot (M.face d))])) := by
  obtain ⟨s₁,s₂⟩ := T.tag2_survivors_split M m hostIn legs physical old root stem fringe W d bl hub
  exact s₁.trans (List.Perm.cons _ s₂.symm)

/-- **The physical material after the black leaf petal** (Lemma 14.9): the stems, fringe leaves and grafted decoders
after the move are the fringe leaves of `ay` and of the darts away from the move, the stems away from the hub, the
strips of the two clearings of the preparation of the hub, the slid leaves, the chain moved by the closing clearing of
the hub and the grafted decoders. -/
theorem tag2_physical (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (T.physicalPetal M M' hostIn legs root stem fringe d b).Perm
      ((fringe (M.rot (M.rot (M.face d)))).flatMap (FringeLeaf.nodes T) ++
        ((M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rot (M.rot (M.face d))])).flatMap fun i =>
          (fringe i).flatMap (FringeLeaf.nodes T)) ++
        ((M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rot (M.rot (M.face d))])).flatMap fun i =>
          linkNodes (T.strip (M.shore i)) (root i) (stem i)) ++
        T.tag1StripsAY M legs root d b ++ T.tag1StripsBY M legs root d b ++
        ((tag2SlidU M hostIn legs root stem fringe d b).map
          (FringeLeaf.renameAll (tag2Merge M hostIn legs root stem fringe d b))).flatMap (FringeLeaf.nodes T) ++
        stripChain (T.strip (M.shore (M.face d))) (sweepName b (tag2StepY M hostIn fringe d b) 0)
          (tag2ChainCY M hostIn legs root stem fringe d b) ++
        (graftsPetal M hostIn legs root stem fringe d b).flatMap (GraftedDecoder.nodes T)) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,inB,vay,vde,-,-,say,-,-,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨pyB,pyy,pyx,-⟩ := T.tag2_py M m hostIn legs physical old root stem fringe W d bl hub
  have ltB : ∀ i ∈ M.blackDarts, i < M.count := fun i hi => ((M.mem_blackDarts i).mp hi).1
  have spl := T.tag2_survivors_split M m hostIn legs physical old root stem fringe W d bl hub
  obtain ⟨split,split3⟩ := spl
  have surv := T.tag2_survivors_corners M m hostIn legs physical old root stem fringe W d bl hub
  have sumY := T.tag2_sumY M m hostIn legs physical old root stem fringe W d bl hub b hb
  obtain ⟨A,hA⟩ : ∃ A : ℕ → List MacroVertex, A = fun o => linkNodes (T.strip (M.shore o))
      (tag2Root M hostIn legs root stem fringe d b o) (tag2Stem M hostIn legs root stem fringe d b o) := ⟨_,rfl⟩
  obtain ⟨F,hF⟩ : ∃ F : ℕ → List MacroVertex, F = fun o =>
      (tag2Fringe M hostIn legs root stem fringe d b o).flatMap (FringeLeaf.nodes T) := ⟨_,rfl⟩
  have e₀ : T.physicalPetal M M' hostIn legs root stem fringe d b =
      ((M.blackDarts.filter fun i => decide (i ∉ [d,M.face d])).flatMap fun o => A o ++ F o) ++
        (graftsPetal M hostIn legs root stem fringe d b).flatMap (GraftedDecoder.nodes T) := by
    subst hA hF
    unfold physicalPetal
    congr 1
    rw [← blackLeaf_survivors col sh bl step,List.flatMap_map]
    refine List.flatMap_congr fun k hk => ?_
    have klt := ((M'.mem_blackDarts k).mp hk).1
    show linkNodes (T.strip (M'.shore k)) _ _ ++ _ = _
    rw [step.shore k klt]
    rfl
  rw [e₀]
  set S := M.blackDarts.filter fun i => decide (i ∉ [d,M.face d]) with hS
  set Sy := M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.face d) ∧ i ≠ M.face d ∧
    i ≠ M.rot (M.rot (M.face d))) with hSy
  set Sr := M.blackDarts.filter fun i => decide (M.vertex i ≠ M.vertex d ∧ M.vertex i ≠ M.vertex (M.face d)) with hSr
  set S3 := M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rot (M.rot (M.face d))]) with hS3
  have Snd : S.Nodup := M.blackDarts_nodup.filter _
  -- the stems
  have stemsSplit : (S.flatMap A).Perm (A (M.rot (M.rot (M.face d))) ++ Sy.flatMap A ++ Sr.flatMap A) := by
    refine (split.flatMap_right A).trans (List.Perm.of_eq ?_)
    simp only [List.flatMap_cons,List.flatMap_append,List.append_assoc]
  have shY : ∀ o ∈ Sy, M.shore o = M.shore (M.face d) := fun o ho => shore_of_vertex col sh
    (ltB o (List.mem_filter.mp ho).1) (ltB _ eB) (of_decide_eq_true (List.mem_filter.mp ho).2).1
  have AY : Sy.flatMap A = Sy.flatMap fun o => linkNodes (T.strip (M.shore (M.face d)))
      (tag2Root M hostIn legs root stem fringe d b o) (tag2Stem M hostIn legs root stem fringe d b o) :=
    List.flatMap_congr fun o ho => by simp only [hA,shY o ho]
  have Aay : A (M.rot (M.rot (M.face d))) = linkNodes (T.strip (M.shore (M.face d)))
      (tag2Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))))
      (tag2Stem M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d)))) := by simp only [hA,say]
  have AR : Sr.flatMap A = Sr.flatMap fun o => linkNodes (T.strip (M.shore o)) (root o) (stem o) := by
    refine List.flatMap_congr fun o ho => ?_
    have h := List.mem_filter.mp ho
    simp only [decide_eq_true_eq] at h
    simp only [hA]
    exact tag2Stem_rest M hostIn legs root stem fringe d b _ o (fun e => h.2.2 (by rw [e,vay])) h.2.2
  have restStems : (Sy.flatMap fun o => linkNodes (T.strip (M.shore (M.face d))) (root o) (stem o)) ++
      (Sr.flatMap fun o => linkNodes (T.strip (M.shore o)) (root o) (stem o)) =
      (Sy ++ Sr).flatMap fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) := by
    rw [List.flatMap_append]
    congr 1
    exact List.flatMap_congr fun o ho => by simp only [shY o ho]
  -- the fringe leaves
  have Fdec : ∀ o, F o = (fringe o).flatMap (FringeLeaf.nodes T) ++
      (if o = M.pair (M.rot (M.face d)) then
        ((tag2SlidU M hostIn legs root stem fringe d b).map
          (FringeLeaf.renameAll (tag2Merge M hostIn legs root stem fringe d b))).flatMap (FringeLeaf.nodes T)
        else []) := by
    intro o
    simp only [hF,tag2Fringe,List.flatMap_append]
    congr 1
    split_ifs <;> rfl
  have pyS : M.pair (M.rot (M.face d)) ∈ S := List.mem_filter.mpr ⟨pyB,by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq]
    exact ⟨fun h => pyx (by rw [h]),fun h => pyy (by rw [h])⟩⟩
  have fr : (S.flatMap F).Perm ((S.flatMap fun o => (fringe o).flatMap (FringeLeaf.nodes T)) ++
      ((tag2SlidU M hostIn legs root stem fringe d b).map
        (FringeLeaf.renameAll (tag2Merge M hostIn legs root stem fringe d b))).flatMap (FringeLeaf.nodes T)) := by
    rw [List.flatMap_congr fun o _ => Fdec o]
    refine (flatMap_append_perm _ _ S).trans (List.Perm.append_left _ (List.Perm.of_eq ?_))
    exact flatMap_ite_single (· = M.pair (M.rot (M.face d))) _ _ S pyS Snd (fun o _ h => h) rfl
  have frSplit : (S.flatMap fun o => (fringe o).flatMap (FringeLeaf.nodes T)).Perm
      ((fringe (M.rot (M.rot (M.face d)))).flatMap (FringeLeaf.nodes T) ++
        S3.flatMap fun i => (fringe i).flatMap (FringeLeaf.nodes T)) := by
    refine (surv.flatMap_right _).trans (List.Perm.of_eq ?_)
    simp only [List.flatMap_cons]
  -- assembly by counting
  rw [List.perm_iff_count]
  intro v
  have c₀ := (flatMap_append_perm A F S).count_eq v
  have c₁ := stemsSplit.count_eq v
  have c₃ := sumY.count_eq v
  have c₄ := fr.count_eq v
  have c₅ := frSplit.count_eq v
  have c₆ := (split3.flatMap_right fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i)).count_eq v
  rw [AY,Aay,AR] at c₁
  rw [← restStems] at c₆
  simp only [List.count_append] at c₀ c₁ c₃ c₄ c₅ c₆ ⊢
  omega

/-- **The corners after the black leaf petal** (Lemma 14.9): the corners of the darts of the live map after the cut are
the bare corner `ay`, reading its host ribbon after the move, and the corners of the darts away from the move. -/
theorem tag2_corners (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (M'.corners T.L (hostInPetal M hostIn legs root stem fringe d b)).Perm
      (cornerNode (T.L.corner (M.shore (M.rot (M.rot (M.face d))))) (legName (M.name (M.rot (M.rot (M.face d)))))
          (tag2HostIn M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))))
          (hostName (M.name (M.rot (M.rot (M.face d))))) ::
        (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rot (M.rot (M.face d))])).map
          (M.cornerOf T.L hostIn)) := by
  have col := W.coloured
  have sh := W.shored
  have surv := T.tag2_survivors_corners M m hostIn legs physical old root stem fringe W d bl hub
  have e₁ : M'.corners T.L (hostInPetal M hostIn legs root stem fringe d b) =
      (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d])).map (fun o => cornerNode (T.L.corner (M.shore o))
        (legName (M.name o)) (tag2HostIn M hostIn legs root stem fringe d b o) (hostName (M.name o))) := by
    unfold LiveMap.corners
    rw [← blackLeaf_survivors col sh bl step,List.map_map]
    refine List.map_congr_left fun k hk => ?_
    have klt := ((M'.mem_blackDarts k).mp hk).1
    simp only [Function.comp_apply]
    rw [LiveMap.cornerLabel_eq,step.shore k klt,step.name k klt]
    rfl
  rw [e₁]
  refine (surv.map _).trans (List.Perm.of_eq ?_)
  simp only [List.map_cons]
  refine congrArg₂ List.cons rfl (List.map_congr_left fun o ho => ?_)
  obtain ⟨-,hon⟩ := List.mem_filter.mp ho
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hon
  have hI : tag2HostIn M hostIn legs root stem fringe d b o = hostIn o := by
    unfold tag2HostIn; exact ite_eq_right_iff.mpr fun h => absurd h.1 hon.2.2
  simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,hI]

/-- **The COPY nodes after the black leaf petal** (Lemma 14.9): the COPY node of the hub on the new legs of the clearing
that closes the face there, and the COPY nodes of the vertices away from the move. -/
theorem tag2_copies (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (M'.copies T.L (legsPetal M hostIn legs root stem fringe d b)).Perm
      (copyNode T.L ((clearChain b (tag2StepY M hostIn fringe d b)
          ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1)) ::
        (M.vertexReps.filter fun v => decide (v ∉ [M.vertex d,M.vertex (M.face d)])).map
          (fun v => copyNode T.L (legs v))) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨nd3,inB,vay,vde,-,-,-,vxR,vyR,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have nd := nd3
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at nd
  obtain ⟨⟨-,day⟩,eay⟩ := nd
  -- the bare corner of the hub survives the cut
  have ayS : M.rot (M.rot (M.face d)) ∈ dartCrosswalk M.count (M.vertexErased d) := by
    refine mem_dartCrosswalk.mpr ⟨((M.mem_blackDarts _).mp ayB).1,fun h => ?_⟩
    rcases (mem_vertexErased M d _).mp h with h | h | h | h
    · exact day h.symm
    · exact vde (by rw [← vay,h,col.vertex_rot d bl.lt])
    · have b₁ := ((M.mem_blackDarts _).mp ayB).2
      rw [h,col.blackPair d bl.lt,bl.black] at b₁
      cases b₁
    · exact eay (by rw [h,← bl.fold]; rfl)
  have reps := (blackLeaf_cut_reps col col' sh bl step ⟨_,ayS,vay⟩).map (fun c => copyNode T.L
    (if c = M.vertex (M.face d) then (clearChain b (tag2StepY M hostIn fringe d b)
        ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1)
      else legs c))
  rw [List.map_map] at reps
  have hV : (M.vertexReps.filter fun c => decide (c ≠ M.vertex d)).Perm (M.vertex (M.face d) ::
      M.vertexReps.filter fun v => decide (v ∉ [M.vertex d,M.vertex (M.face d)])) := by
    have sp := perm_split (M.vertexReps.filter fun c => decide (c ≠ M.vertex d)) [M.vertex (M.face d)]
      (M.vertexReps_nodup.filter _) (List.nodup_singleton _) (by
        intro v hv
        rw [List.mem_singleton.mp hv]
        exact List.mem_filter.mpr ⟨vyR,by simpa using Ne.symm vde⟩)
    rw [List.filter_filter] at sp
    refine sp.trans (List.Perm.of_eq ?_)
    simp only [List.singleton_append]
    congr 1
    refine List.filter_congr fun v _ => ?_
    by_cases h₁ : v = M.vertex d <;> by_cases h₂ : v = M.vertex (M.face d) <;> simp [h₁,h₂]
  refine (List.Perm.of_eq ?_).trans (reps.trans ((hV.map _).trans (List.Perm.of_eq ?_)))
  · unfold LiveMap.copies
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_apply,legsPetal,srcA]
    by_cases h : M.vertex ((dartCrosswalk M.count (M.vertexErased d)).getD v 0) = M.vertex (M.face d) <;>
      simp only [h,↓reduceIte]
  · simp only [List.map_cons,↓reduceIte]
    refine congrArg₂ List.cons rfl (List.map_congr_left fun v hv => ?_)
    obtain ⟨-,hvn⟩ := List.mem_filter.mp hv
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hvn
    simp only [hvn.2,↓reduceIte]

/-- **The nodes after the black leaf petal at a hub of degree at least three** (Lemmas 14.9 and 14.22): the
corners and COPY nodes of the live map after the cut, the detached COPY node of the leaf, the physical material after
the move and the non-physical nodes. -/
theorem tag2WriteHub_nodes (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.2.Perm
      (M'.corners T.L (hostInPetal M hostIn legs root stem fringe d b) ++
        M'.copies T.L (legsPetal M hostIn legs root stem fringe d b) ++
        (detachedPetal M hostIn legs root stem fringe d b).map (copyNode T.L) ++
        T.physicalPetal M M' hostIn legs root stem fringe d b ++
        T.nonPhys (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.2) := by
  refine (T.physOf_nonPhys_perm _).trans (List.Perm.append_right _ ?_)
  have ph := T.tag2WriteHub_physOf M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP
  rw [T.tag2PhysPre_merge M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP] at ph
  refine ph.trans (List.perm_iff_count.mpr fun v => ?_)
  have c₁ := (T.tag2_corners M M' m hostIn legs physical old root stem fringe W d bl hub b step).count_eq v
  have c₂ := (T.tag2_copies M M' m hostIn legs physical old root stem fringe W d bl hub b col' step).count_eq v
  have c₃ := (T.tag2_physical M M' m hostIn legs physical old root stem fringe W d bl hub b hb step).count_eq v
  have c₄ := (flatMap_append_perm (fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i))
    (fun i => (fringe i).flatMap (FringeLeaf.nodes T))
    (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rot (M.rot (M.face d))]))).count_eq v
  simp only [blackLeafRest,List.append_nil,List.count_append,List.count_cons,List.count_nil] at c₁ c₂ c₃ c₄ ⊢
  omega

/-- **The nodes after the black leaf petal with grafts** (Lemmas 14.9 and 14.22). -/
theorem tag2Write_nodes (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d)) :
    (T.tag2Write M hostIn legs root stem fringe d b m).2.2.Perm
      (M'.corners T.L (hostInPetal M hostIn legs root stem fringe d b) ++
        M'.copies T.L (legsPetal M hostIn legs root stem fringe d b) ++
        (detachedPetal M hostIn legs root stem fringe d b).map (copyNode T.L) ++
        T.physicalPetal M M' hostIn legs root stem fringe d b ++
        T.nonPhys (T.tag2Write M hostIn legs root stem fringe d b m).2.2) := by
  have h := T.tag2WriteHub_nodes M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP col' step
  have bare : ¬ ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d) := fun h' => by
    obtain ⟨f,hf,ne⟩ := graft; exact ne (h' f hf)
  have e : T.tag2WriteHub M hostIn legs root stem fringe d b m = T.tag2Write M hostIn legs root stem fringe d b m := by
    unfold tag2WriteHub; exact ite_eq_right_iff.mpr fun h' => absurd h' bare
  rwa [e] at h

/-- **The nodes after the black leaf petal without grafts** (Section 14): no detached COPY node is written. -/
theorem tag2WriteBare_nodes (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d)) :
    (T.tag2WriteBare M hostIn legs root stem fringe d b m).2.2.Perm
      (M'.corners T.L (hostInPetal M hostIn legs root stem fringe d b) ++
        M'.copies T.L (legsPetal M hostIn legs root stem fringe d b) ++ ([] : List (List ℕ)).map (copyNode T.L) ++
        T.physicalPetal M M' hostIn legs root stem fringe d b ++
        T.nonPhys (T.tag2WriteBare M hostIn legs root stem fringe d b m).2.2) := by
  have h := T.tag2WriteHub_nodes M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP col' step
  have e : T.tag2WriteHub M hostIn legs root stem fringe d b m =
      T.tag2WriteBare M hostIn legs root stem fringe d b m := by
    unfold tag2WriteHub; exact ite_eq_left_iff.mpr fun h' => absurd bare h'
  have hdet : detachedPetal M hostIn legs root stem fringe d b = [] := by
    unfold detachedPetal; exact ite_eq_left_iff.mpr fun h' => absurd bare h'
  rwa [e,hdet] at h

end ReplayTable

end SymPlGH.Record.Direct
