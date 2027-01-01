module

public import SymPlGH.Even.Direct.CopyRotCut
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextBData
public import SymPlGH.Even.Direct.RotateAt

/-!
# The black darts around a vertex after a degree-two cut

Lemma 14.8 (the two stars are spliced where the edges of the path end, and the
two neighbour corners are replaced by the retained one; for a fusion the remaining legs of `x'` are concatenated before
those of `x`, starting at the seam, Lemma 14.23). Let `dz` be the black dart of the degree-two
vertex `z`, `dx = pair (rot dz)` the
black dart at `x` before it in the black face and `dx' = face dz` the black dart at `x'` after it. After the cut, the
black dart after a black survivor `o` around its vertex is `rot (rot o)`, except that `dx` is passed over to `dx'` and
the black dart before `dx'` continues to the black dart after `dx` (`LiveMap.cutNext`, `vertexCut_rot2`). So the black
darts at the merged vertex, read from `dx'`, are those of `x'` read from `dx'` followed by those of `x` after `dx`
(`vertexCut_merged`); at every other vertex the order is kept (`cutNext_away`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.LiveMap

/-- **The black dart after `o` around its vertex after a degree-two cut** (Section 14): the second rotation
`rot (rot o)`, except that `dx` is passed over to `dx'`, and the black dart before `dx'` continues to the black dart
after `dx` (to `dx'` itself when `dx` is the only black dart at `x`). -/
def LiveMap.cutNext (M : LiveMap) (d o : ℕ) : ℕ :=
  if M.rot (M.rot o) = M.face (M.degreeTwoBlack d) then
    (if M.rot (M.rot (M.pair (M.rot (M.degreeTwoBlack d)))) = M.pair (M.rot (M.degreeTwoBlack d)) then
      M.face (M.degreeTwoBlack d) else M.rot (M.rot (M.pair (M.rot (M.degreeTwoBlack d)))))
  else if M.rot (M.rot o) = M.pair (M.rot (M.degreeTwoBlack d)) then M.face (M.degreeTwoBlack d)
  else M.rot (M.rot o)

/-- The splice of a degree-two cut read on the darts of the move: the mate of `dz` continues to `rot dx`, and `dx` to
`dx'`. -/
theorem vertexSplice_eq {M : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) (t : ℕ) :
    M.vertexSplice d t = if t = M.pair (M.degreeTwoBlack d) then M.rot (M.pair (M.rot (M.degreeTwoBlack d)))
      else if t = M.pair (M.rot (M.degreeTwoBlack d)) then M.face (M.degreeTwoBlack d) else t := by
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,dxB,-,-,-,-,-,-,-,-,pzw,mates⟩ := D
  have dxb : M.black (M.pair (M.rot (M.degreeTwoBlack d))) = true := ((M.mem_blackDarts _).mp dxB).2
  have ne : M.pair (M.degreeTwoBlack d) ≠ M.pair (M.rot (M.degreeTwoBlack d)) := fun h => by
    rw [h,dxb] at pzw; cases pzw
  unfold vertexSplice
  rcases mates with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
  · simp only [LiveMap.face,e₁,e₂]
  · simp only [LiveMap.face,e₁,e₂]
    rw [e₁,e₂] at ne
    by_cases h₁ : t = M.pair d
    · subst h₁
      simp [ne.symm]
    · by_cases h₂ : t = M.pair (M.rot d)
      · subst h₂
        simp [ne]
      · simp [h₁,h₂]

/-- **The second rotation target after a degree-two cut** (Section 14): at a black dart `o` it is `cutNext d o`. -/
theorem vertexCut_rot2 {M : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) {o : ℕ} (olt : o < M.count)
    (bo : M.black o = true) : M.vertexSplice d (M.rot (M.vertexSplice d (M.rot o))) = M.cutNext d o := by
  have spl := vertexSplice_eq col z
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,-,-,-,-,-,-,-,-,pzw,-⟩ := D
  unfold LiveMap.cutNext
  generalize M.degreeTwoBlack d = dz at spl dzB dxB pzw ⊢
  have dzlt := ((M.mem_blackDarts _).mp dzB).1
  have dxlt := ((M.mem_blackDarts _).mp dxB).1
  have dxb := ((M.mem_blackDarts _).mp dxB).2
  have pzlt := col.pairLt dz dzlt
  have wo : M.black (M.rot o) = false := by rw [col.black_rot o olt,bo]; rfl
  have ro_dx : M.rot o ≠ M.pair (M.rot dz) := fun h => by rw [h,dxb] at wo; cases wo
  have Fo_b : M.black (M.rot (M.rot o)) = true := by rw [col.black_rot _ (col.rotLt o olt),wo]; rfl
  have Fdx_b : M.black (M.rot (M.rot (M.pair (M.rot dz)))) = true := by
    rw [col.black_rot _ (col.rotLt _ dxlt),col.black_rot _ dxlt,dxb]; rfl
  have dx_pz : M.pair (M.rot dz) ≠ M.pair dz := fun h => by rw [h,pzw] at dxb; cases dxb
  -- the splice at a black dart other than `dx`
  have splB : ∀ t, M.black t = true → t ≠ M.pair (M.rot dz) → M.vertexSplice d t = t := fun t bt tx => by
    rw [spl t,ite_eq_right (fun h => by rw [h,pzw] at bt; cases bt),ite_eq_right tx]
  have splDx : M.vertexSplice d (M.pair (M.rot dz)) = M.face dz := by
    rw [spl,ite_eq_right dx_pz,ite_eq_left rfl]
  by_cases hro : M.rot o = M.pair dz
  · -- `o` is the black dart before `dx'`
    have Fo : M.rot (M.rot o) = M.face dz := by rw [hro]; rfl
    rw [ite_eq_left Fo]
    have s₁ : M.vertexSplice d (M.rot o) = M.rot (M.pair (M.rot dz)) := by rw [hro,spl,ite_eq_left rfl]
    rw [s₁]
    by_cases h : M.rot (M.rot (M.pair (M.rot dz))) = M.pair (M.rot dz)
    · rw [ite_eq_left h,h,splDx]
    · rw [ite_eq_right h,splB _ Fdx_b h]
  · have Fo : M.rot (M.rot o) ≠ M.face dz := fun h =>
      hro (col.rotInj _ (col.rotLt o olt) _ pzlt (by rw [h]; rfl))
    rw [ite_eq_right Fo]
    have s₁ : M.vertexSplice d (M.rot o) = M.rot o := by rw [spl,ite_eq_right hro,ite_eq_right ro_dx]
    rw [s₁]
    by_cases h : M.rot (M.rot o) = M.pair (M.rot dz)
    · rw [ite_eq_left h,h,splDx]
    · rw [ite_eq_right h,splB _ Fo_b h]

/-- **Away from the merged vertex the order is kept**: at a black dart whose vertex is neither `x` nor `x'`, the
black dart after it is `rot (rot o)`. -/
theorem cutNext_away {M : LiveMap} (col : M.Coloured) {o d : ℕ} (olt : o < M.count)
    (vx : M.vertex o ≠ M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))
    (vx' : M.vertex o ≠ M.vertex (M.face (M.degreeTwoBlack d))) : M.cutNext d o = M.rot (M.rot o) := by
  have vF : M.vertex (M.rot (M.rot o)) = M.vertex o := by
    rw [col.vertex_rot _ (col.rotLt o olt),col.vertex_rot o olt]
  unfold LiveMap.cutNext
  rw [ite_eq_right (fun h => vx' (by rw [← vF,h])),ite_eq_right (fun h => vx (by rw [← vF,h]))]

/-- The class of a dart after a degree-two cut is the merged vertex exactly when the dart lies at `x` or `x'`. -/
theorem cutClass_merged {M : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) (t : ℕ) :
    M.cutClass d t = M.vertex (M.pair d) ↔
      (M.vertex t = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∨
        M.vertex t = M.vertex (M.face (M.degreeTwoBlack d))) := by
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,-,-,-,-,-,-,vface,-,-,-,mates⟩ := D
  obtain ⟨-,-,vab,-,-⟩ := z.mates col
  have mergedIff : (M.vertex t = M.vertex (M.pair d) ∨ M.vertex t = M.vertex (M.pair (M.rot d))) ↔
      (M.vertex t = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∨
        M.vertex t = M.vertex (M.face (M.degreeTwoBlack d))) := by
    rcases mates with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
    · rw [vface,e₁,e₂]; tauto
    · rw [vface,e₁,e₂]
  rw [← mergedIff]
  unfold cutClass
  constructor
  · intro h
    by_cases hb : M.vertex t = M.vertex (M.pair (M.rot d))
    · exact Or.inr hb
    · rw [ite_eq_right hb] at h
      exact Or.inl h
  · rintro (h | h)
    · rw [ite_eq_right (fun hb => vab (h.symm.trans hb))]
      exact h
    · rw [ite_eq_left h]

/-- The class of a dart not at the vertex of the mate of `rot d` is its vertex. -/
theorem cutClass_away {M : LiveMap} {d t : ℕ} (h : M.vertex t ≠ M.vertex (M.pair (M.rot d))) :
    M.cutClass d t = M.vertex t := by
  unfold cutClass
  exact ite_eq_right h

/-- **The black darts at the merged vertex after a degree-two cut** (Section 14): let `bs` list the black darts
at `x` and `bs'` those at `x'`, each in the order of the second rotation. The list of `dx'`, the darts of `x'` after
`dx'` and the darts of `x` after `dx` has no repetition, and the dart after each entry is `cutNext`. -/
theorem vertexCut_merged {M : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) {bs bs' : List ℕ}
    (nd : bs.Nodup) (nd' : bs'.Nodup)
    (mem : ∀ i, i ∈ bs ↔ i ∈ M.blackDarts ∧ M.vertex i = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))
    (mem' : ∀ i, i ∈ bs' ↔ i ∈ M.blackDarts ∧ M.vertex i = M.vertex (M.face (M.degreeTwoBlack d)))
    (fol : ∀ i ∈ bs, bs.formPerm i = M.rot (M.rot i)) (fol' : ∀ i ∈ bs', bs'.formPerm i = M.rot (M.rot i)) :
    (M.face (M.degreeTwoBlack d) :: ((rotateAt (M.face (M.degreeTwoBlack d)) bs').tail ++
        (rotateAt (M.pair (M.rot (M.degreeTwoBlack d))) bs).tail)).Nodup ∧
      ∀ o ∈ M.face (M.degreeTwoBlack d) :: ((rotateAt (M.face (M.degreeTwoBlack d)) bs').tail ++
          (rotateAt (M.pair (M.rot (M.degreeTwoBlack d))) bs).tail),
        (M.face (M.degreeTwoBlack d) :: ((rotateAt (M.face (M.degreeTwoBlack d)) bs').tail ++
          (rotateAt (M.pair (M.rot (M.degreeTwoBlack d))) bs).tail)).formPerm o = M.cutNext d o := by
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-,-,vxx',-,-,-,-,-,-⟩ := D
  unfold LiveMap.cutNext
  generalize M.pair (M.rot (M.degreeTwoBlack d)) = dx at mem dxB vxx' ⊢
  generalize M.face (M.degreeTwoBlack d) = dx' at mem' dx'B vxx' ⊢
  have dxIn : dx ∈ bs := (mem dx).mpr ⟨dxB,rfl⟩
  have dx'In : dx' ∈ bs' := (mem' dx').mpr ⟨dx'B,rfl⟩
  obtain ⟨A,hA⟩ := rotateAt_head dx'In
  obtain ⟨B,hB⟩ := rotateAt_head dxIn
  rw [hA,hB,List.tail_cons,List.tail_cons]
  -- the two rotated lists
  have rotNd : ∀ {a : ℕ} {l : List ℕ}, l.Nodup → (rotateAt a l).Nodup := fun h => rotateAt_nodup h
  have ndA : (dx' :: A).Nodup := hA ▸ rotNd nd'
  have ndB : (dx :: B).Nodup := hB ▸ rotNd nd
  have memRot : ∀ {a o : ℕ} {l : List ℕ}, o ∈ rotateAt a l ↔ o ∈ l := fun {a o l} => by
    unfold rotateAt; exact List.mem_rotate
  have fpRot : ∀ {a : ℕ} {l : List ℕ}, l.Nodup → (rotateAt a l).formPerm = l.formPerm := fun {a l} h => by
    unfold rotateAt; exact List.formPerm_rotate l h _
  have hfA : ∀ o ∈ dx' :: A, (dx' :: A).formPerm o = M.rot (M.rot o) := by
    intro o ho
    rw [← hA] at ho ⊢
    rw [fpRot nd']
    exact fol' o (memRot.mp ho)
  have hfB : ∀ o ∈ dx :: B, (dx :: B).formPerm o = M.rot (M.rot o) := by
    intro o ho
    rw [← hB] at ho ⊢
    rw [fpRot nd]
    exact fol o (memRot.mp ho)
  have inA : ∀ o ∈ dx' :: A, o ∈ M.blackDarts ∧ M.vertex o = M.vertex dx' := fun o ho =>
    (mem' o).mp (memRot.mp (by rw [hA]; exact ho))
  have inB : ∀ o ∈ dx :: B, o ∈ M.blackDarts ∧ M.vertex o = M.vertex dx := fun o ho =>
    (mem o).mp (memRot.mp (by rw [hB]; exact ho))
  have FA : ∀ o ∈ dx' :: A, M.rot (M.rot o) ∈ dx' :: A := fun o ho => by
    rw [← hfA o ho]; exact List.formPerm_apply_mem_of_mem ho
  have FB : ∀ o ∈ dx :: B, M.rot (M.rot o) ∈ dx :: B := fun o ho => by
    rw [← hfB o ho]; exact List.formPerm_apply_mem_of_mem ho
  -- the list has no repetition: the two stars are disjoint
  have ndN : (dx' :: (A ++ B)).Nodup := by
    have dxA : dx' ∉ A := (List.nodup_cons.mp ndA).1
    refine List.nodup_cons.mpr ⟨fun h => ?_,List.nodup_append.mpr ⟨(List.nodup_cons.mp ndA).2,
      (List.nodup_cons.mp ndB).2,fun a ha b hb e => ?_⟩⟩
    · rcases List.mem_append.mp h with h | h
      · exact dxA h
      · exact vxx' (inB dx' (List.mem_cons_of_mem _ h)).2.symm
    · subst e
      exact vxx' ((inB a (List.mem_cons_of_mem _ hb)).2.symm.trans (inA a (List.mem_cons_of_mem _ ha)).2)
  refine ⟨ndN,formPerm_merge ndN ndB hfA hfB (fun o ho Fo => ?_) (fun o ho Fo => ?_) (fun o ho Fo => ?_)
    (fun o ho Fo => ?_)⟩
  · -- inside the star of `x'`
    have vF : M.rot (M.rot o) ≠ dx := fun h => vxx' (by
      rw [← h]; exact ((inA _ (FA o ho)).2))
    rw [ite_eq_right Fo,ite_eq_right vF]
  · -- the black dart before `dx'` continues to the black dart after `dx`
    rw [ite_eq_left Fo]
    cases B with
    | nil =>
        have h : M.rot (M.rot dx) = dx := by
          rw [← hfB dx List.mem_cons_self]; simp
        rw [ite_eq_left h]
        rfl
    | cons y B' =>
        have h : M.rot (M.rot dx) = y := by
          rw [← hfB dx List.mem_cons_self]; exact List.formPerm_apply_head _ _ _ ndB
        have ne : y ≠ dx := fun e => (List.nodup_cons.mp ndB).1 (e ▸ List.mem_cons_self)
        rw [h,ite_eq_right ne]
        rfl
  · -- inside the star of `x`
    have vF : M.rot (M.rot o) ≠ dx' := fun h => vxx' (by
      rw [← h]; exact ((inB _ (FB o (List.mem_cons_of_mem _ ho))).2).symm)
    rw [ite_eq_right vF,ite_eq_right Fo]
  · -- the black dart before `dx` continues to `dx'`
    have vF : M.rot (M.rot o) ≠ dx' := by rw [Fo]; exact fun h => vxx' (congrArg M.vertex h)
    rw [ite_eq_right vF,ite_eq_left Fo]

/-- **The COPY legs after a degree-two cut follow the rotation** (Section 14): when the legs before the cut
follow the rotation, legs after the move that are the old legs at every vertex away from `x` and `x'` (with the old
roots there), and at the merged vertex the roots of a list of the black survivors at `x` and `x'` in which the dart
after `o` is `cutNext d o`, follow the rotation after the cut. -/
theorem vertexCut_copyRot {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {legs : ℕ → List ℕ} {root : ℕ → ℕ} (rot : M.CopyRot legs root) (legs' : ℕ → List ℕ) (root' : ℕ → ℕ)
    (hroot : ∀ o ∈ dartCrosswalk M.count (M.vertexErased d), M.black o = true →
      M.vertex o ≠ M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) → M.vertex o ≠ M.vertex (M.face (M.degreeTwoBlack d)) →
      root' ((dartCrosswalk M.count (M.vertexErased d)).idxOf o) = root o)
    (hlegs : ∀ v' ∈ M'.vertexReps, M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0) ≠
      M.vertex (M.pair d) → legs' v' = legs (M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0)))
    (merged : ∃ L : List ℕ, L.Perm (((dartCrosswalk M.count (M.vertexErased d)).filter fun o => M.black o).filter
        fun o => M.cutClass d o = M.vertex (M.pair d)) ∧
      (∀ v' ∈ M'.vertexReps, M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0) = M.vertex (M.pair d) →
        legs' v' = (L.map (dartCrosswalk M.count (M.vertexErased d)).idxOf).map root') ∧
      ∀ o ∈ L, L.formPerm o = M.cutNext d o) :
    M'.CopyRot legs' root' := by
  have nd : (dartCrosswalk M.count (M.vertexErased d)).Nodup := dartCrosswalk_nodup _ _
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,-,-,vzx,vzx',-,-,vface,vdz,-,-,mates⟩ := D
  have survB : ∀ o, o ∈ ((dartCrosswalk M.count (M.vertexErased d)).filter fun o => M.black o) ↔
      o ∈ M.blackDarts ∧ o ≠ M.degreeTwoBlack d ∧ o ≠ M.pair (M.rot (M.degreeTwoBlack d)) := by
    intro o
    rw [degreeTwo_blackSurvivors col z]
    simp
  -- the vertex of the mate of `rot d` is `x` or `x'`
  have vb : M.vertex (M.pair (M.rot d)) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∨
      M.vertex (M.pair (M.rot d)) = M.vertex (M.face (M.degreeTwoBlack d)) := by
    rcases mates with ⟨-,e₂⟩ | ⟨e₁,-⟩
    · exact Or.inl (by rw [e₂])
    · exact Or.inr (by rw [vface,e₁])
  refine step.copy_rot col' nd (M.cutClass d) (fun o ho o' ho' => cut_vertex col col' z step ho ho') legs' root'
    fun v' hv' => ?_
  obtain ⟨vlt,-⟩ : v' < M'.count ∧ M'.vertex v' = v' := by
    simpa [LiveMap.vertexReps,LiveMap.darts] using hv'
  have oS := step.getD_mem v' vlt
  by_cases hm : M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0) = M.vertex (M.pair d)
  · obtain ⟨L,hL,hlegsL,fol⟩ := merged
    refine ⟨L,by rw [hm]; exact hL,hlegsL v' hv' hm,fun o ho => ?_⟩
    have oB := ((survB o).mp (List.mem_filter.mp (hL.subset ho)).1).1
    rw [fol o ho,vertexCut_rot2 col z ((M.mem_blackDarts o).mp oB).1 ((M.mem_blackDarts o).mp oB).2]
  · -- a vertex away from `x` and `x'`
    have away := mt (cutClass_merged col z _).mpr hm
    rw [not_or] at away
    have notB : M.vertex ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0) ≠ M.vertex (M.pair (M.rot d)) := by
      rcases vb with h | h <;> rw [h]
      · exact away.1
      · exact away.2
    have cls0 := cutClass_away notB
    rw [cls0] at hm ⊢
    generalize hc : M.vertex ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0) = c at away notB hm
    have crep : c ∈ M.vertexReps := hc ▸ col.vertex_mem_reps _ (mem_dartCrosswalk.mp oS).1
    obtain ⟨bs,p,l,f⟩ := rot c crep
    have memb : ∀ i, i ∈ bs ↔ i ∈ M.blackDarts ∧ M.vertex i = c := fun i => by rw [p.mem_iff]; simp
    have cz : c ≠ M.vertex (M.degreeTwoBlack d) := by
      rw [← hc,vdz]; exact survivor_vertex col z oS
    have classOf : ∀ i, M.vertex i = c → M.cutClass d i = c := fun i hi => by
      rw [cutClass_away (by rw [hi]; exact hc ▸ notB),hi]
    have inS : ∀ i ∈ bs, i ∈ dartCrosswalk M.count (M.vertexErased d) := by
      intro i hi
      obtain ⟨iB,iv⟩ := (memb i).mp hi
      refine (List.mem_filter.mp ((survB i).mpr ⟨iB,fun e => cz (by rw [← iv,e]),fun e => away.1 (by rw [← iv,e])⟩)).1
    refine ⟨bs,(List.perm_ext_iff_of_nodup (p.nodup_iff.mpr (M.blackDarts_nodup.filter _))
      ((nd.filter _).filter _)).mpr fun i => ?_,?_,fun o ho => ?_⟩
    · rw [memb,List.mem_filter,survB]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨iB,iv⟩
        exact ⟨⟨iB,fun e => cz (by rw [← iv,e]),fun e => away.1 (by rw [← iv,e])⟩,classOf i iv⟩
      · rintro ⟨⟨iB,-,-⟩,ic⟩
        refine ⟨iB,?_⟩
        by_contra iv
        have iAway : M.cutClass d i ≠ M.vertex (M.pair d) := fun h => hm (ic ▸ h)
        have aw := mt (cutClass_merged col z i).mpr iAway
        rw [not_or] at aw
        have : M.vertex i ≠ M.vertex (M.pair (M.rot d)) := by
          rcases vb with h | h <;> rw [h]
          · exact aw.1
          · exact aw.2
        rw [cutClass_away this] at ic
        exact iv ic
    · rw [hlegs v' hv' (by rw [cls0,hc]; exact hm),cls0,hc,l,List.map_map]
      refine List.map_congr_left fun o ho => ?_
      obtain ⟨oB,ov⟩ := (memb o).mp ho
      exact (hroot o (inS o ho) ((M.mem_blackDarts o).mp oB).2 (by rw [ov]; exact away.1)
        (by rw [ov]; exact away.2)).symm
    · obtain ⟨oB,ov⟩ := (memb o).mp ho
      have olt := ((M.mem_blackDarts o).mp oB).1
      rw [f o ho,vertexCut_rot2 col z olt ((M.mem_blackDarts o).mp oB).2,
        cutNext_away col olt (by rw [ov]; exact away.1) (by rw [ov]; exact away.2)]

end SymPlGH.Record.Direct
