module

public import SymPlGH.Even.Direct.Cut.CutFaces
public import SymPlGH.Even.Direct.Degree.DegreeTwoShapeB
public import SymPlGH.Even.Direct.Degree.DegreeTwoState
public import SymPlGH.Even.Direct.StemFaces
public import SymPlGH.Even.Direct.FaceRep

/-!
# The face assignment after the degree-two move of case B

See Section 14. After the cut at the degree-two vertex `z` every
dart of the live map is read at the first surviving dart of its face (`LiveMap.cutRep`), so a face assignment
of the ribbons before the cut gives one after it (`tag0B_faces`): darts on one face before the cut lie on one
face after it (`cutRep_sameFace`). A white dart is read at a white dart (`cutRep_white`). A black dart `i` after the
cut reads back to a black dart `o` other than `dz` and `dx`: a dart on the face of the mate of `o` is read on the face
of the mate of `i`, and a dart on the face before `o` in the rotation is read on the face of the dart before `i`
(`degreeTwo_cutAnchors`). The dart before `dx'` in the rotation is `pair dz`, which the cut erases; after the cut the
dart before `dx'` is the dart before `dx`. The white face through `pair dz`, `rot dz` and `rot dx` carries the `Y`
ribbons of the two contracted stems, so renaming them along the stems keeps the faces of the old nodes; the dart before
`dx` in the black face receives the fringe leaves of `dx` and `dz`, whose faces lie on its mate `rot dx`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The first dart of the face of `a` (from `a` on) that survives the cut at `d`, or `a` if there is none. -/
def LiveMap.cutRep (M : LiveMap) (d a : ℕ) : ℕ :=
  M.firstOnFace (fun t => t < M.count ∧ t ∉ M.vertexErased d) a a

section CutRep

variable {M : LiveMap} {d : ℕ}

/-- The cut representative is an iterate of the face map that survives the cut, when one exists. -/
theorem cutRep_good {a : ℕ} (h : ∃ j, M.face^[j] a < M.count ∧ M.face^[j] a ∉ M.vertexErased d) :
    ∃ j, M.face^[j] a = M.cutRep d a ∧ (M.cutRep d a < M.count ∧ M.cutRep d a ∉ M.vertexErased d) ∧
      ∀ i < j, ¬ (M.face^[i] a < M.count ∧ M.face^[i] a ∉ M.vertexErased d) :=
  firstOnFace_good (P := fun t => t < M.count ∧ t ∉ M.vertexErased d) h

/-- The cut representative is the dart itself when no iterate survives. -/
theorem cutRep_none {a : ℕ} (h : ¬ ∃ j, M.face^[j] a < M.count ∧ M.face^[j] a ∉ M.vertexErased d) :
    M.cutRep d a = a :=
  firstOnFace_none (P := fun t => t < M.count ∧ t ∉ M.vertexErased d) h

/-- The cut representative of a dart is the dart. -/
theorem cutRep_self {a : ℕ} (alt : a < M.count) (aE : a ∉ M.vertexErased d) : M.cutRep d a = a :=
  firstOnFace_self (P := fun t => t < M.count ∧ t ∉ M.vertexErased d) ⟨alt,aE⟩

/-- A dart on the face of a surviving dart `c` is read at a surviving dart on that face. -/
theorem cutRep_to {b c : ℕ} (hbc : M.SameFace b c) (clt : c < M.count) (cE : c ∉ M.vertexErased d) :
    (M.cutRep d b < M.count ∧ M.cutRep d b ∉ M.vertexErased d) ∧ M.SameFace (M.cutRep d b) c := by
  obtain ⟨x,hx⟩ := hbc
  obtain ⟨y,hy,gy,min⟩ := cutRep_good (M := M) (d := d) (a := b) ⟨x,by rw [hx]; exact ⟨clt,cE⟩⟩
  have le : y ≤ x := by
    by_contra lt
    exact min x (by omega) (by rw [hx]; exact ⟨clt,cE⟩)
  refine ⟨gy,x - y,?_⟩
  rw [← hy,← Function.iterate_add_apply,Nat.sub_add_cancel le,hx]

/-- In a coloured map the face map keeps the colour. -/
theorem black_iterate (h : M.Coloured) (a : ℕ) (alt : a < M.count) : ∀ n, M.black (M.face^[n] a) = M.black a
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply',h.blackFace _ (h.face_iterate_lt a alt n),black_iterate h a alt n]

variable {M' : LiveMap} (h : M.Coloured) (z : M.DegreeTwoAt d)
  (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
include h z step

/-- **Darts on one face before the cut are read on one face after it.** -/
theorem cutRep_sameFace {a b : ℕ} (hab : M.SameFace a b) :
    M'.SameFace ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.cutRep d a))
        ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.cutRep d b)) ∧
      M'.SameFace ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.cutRep d b))
        ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.cutRep d a)) := by
  obtain ⟨n,hn⟩ := hab
  by_cases ex : ∃ j, M.face^[j] a < M.count ∧ M.face^[j] a ∉ M.vertexErased d
  · obtain ⟨j,hj,gc,_⟩ := cutRep_good ex
    have hbc : M.SameFace b (M.cutRep d a) := by
      by_cases le : n ≤ j
      · exact ⟨j - n,by rw [← hn,← Function.iterate_add_apply,Nat.sub_add_cancel le,hj]⟩
      · have : M.SameFace (M.cutRep d a) b :=
          ⟨n - j,by rw [← hj,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega),hn]⟩
        exact this.symm h gc.1
    obtain ⟨gb,hb⟩ := cutRep_to hbc gc.1 gc.2
    exact ⟨cut_sameFace' h z step gc.1 gc.2 gb.2 (hb.symm h gb.1),cut_sameFace' h z step gb.1 gb.2 gc.2 hb⟩
  · have exb : ¬ ∃ j, M.face^[j] b < M.count ∧ M.face^[j] b ∉ M.vertexErased d := fun ⟨j,hj⟩ =>
      ex ⟨j + n,by rw [Function.iterate_add_apply,hn]; exact hj⟩
    rw [cutRep_none ex,cutRep_none exb]
    have aS : a ∉ dartCrosswalk M.count (M.vertexErased d) := fun ha =>
      ex ⟨0,mem_dartCrosswalk.mp ha⟩
    have bS : b ∉ dartCrosswalk M.count (M.vertexErased d) := fun hb =>
      exb ⟨0,mem_dartCrosswalk.mp hb⟩
    rw [List.idxOf_eq_length aS,List.idxOf_eq_length bS]
    exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩

/-- A dart on the face of a surviving dart `b` is read on the face of `b` after the cut. -/
theorem cutRep_anchor {a b : ℕ} (hab : M.SameFace a b) (blt : b < M.count) (bE : b ∉ M.vertexErased d) :
    M'.SameFace ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.cutRep d a))
        ((dartCrosswalk M.count (M.vertexErased d)).idxOf b) ∧
      M'.SameFace ((dartCrosswalk M.count (M.vertexErased d)).idxOf b)
        ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.cutRep d a)) := by
  have := cutRep_sameFace h z step hab
  rwa [cutRep_self blt bE] at this

end CutRep

section Cut

variable {M M' : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
  (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
include col z step

/-- **A white dart is read at a white dart after a degree-two cut**: a white dart erased by the cut lies on the white
face of `rot dx`, which survives. -/
theorem cutRep_white {a : ℕ} (alt : a < M.count) (aw : M.black a = false) :
    (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.cutRep d a) ∈ M'.darts ∧
      M'.black ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.cutRep d a)) = false := by
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,-,vzx,-,vxx',-,vx',-,-,-,-⟩ := D
  have er := mem_vertexErased_degreeTwo z
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  obtain ⟨dzlt,dzb⟩ := (M.mem_blackDarts dz).mp dzB
  obtain ⟨dxlt,dxb⟩ := (M.mem_blackDarts dx).mp dxB
  have rdxlt := col.rotLt dx dxlt
  have rdxb : M.black (M.rot dx) = false := by rw [col.black_rot _ dxlt,dxb]; rfl
  have rdxE : M.rot dx ∉ M.vertexErased d := by
    rw [er]
    rintro (e | e | e | e)
    · rw [e] at rdxb; exact absurd (rdxb.symm.trans dzb) (by simp)
    · exact vzx (congrArg M.vertex (col.rotInj _ dxlt _ dzlt e)).symm
    · -- `rot dx = pair dz` would put `dx` at `x'`
      have v1 : M.vertex dx = M.vertex (M.pair dz) := by rw [← col.vertex_rot _ dxlt,e]
      exact vxx' (v1.trans vx'.symm)
    · exact col.rot_ne _ dxlt e
  -- the white face through `pair dz`, `rot dz` and `rot dx`
  have s₁ : M.SameFace (M.pair dz) (M.rot dx) := ⟨2,by
    show M.face (M.face (M.pair dz)) = _
    simp only [LiveMap.face]
    rw [col.pairPair _ dzlt]⟩
  have s₂ : M.SameFace (M.rot dz) (M.rot dx) := ⟨1,rfl⟩
  have good : (M.cutRep d a < M.count ∧ M.cutRep d a ∉ M.vertexErased d) ∧ M.black (M.cutRep d a) = false := by
    by_cases aE : a ∈ M.vertexErased d
    · have toR : M.SameFace a (M.rot dx) := by
        rcases (er _).mp aE with q | q | q | q
        · rw [q] at aw; exact absurd (aw.symm.trans dzb) (by simp)
        · rw [q]; exact s₂
        · rw [q]; exact s₁
        · rw [q] at aw; exact absurd (aw.symm.trans dxb) (by simp)
      obtain ⟨g,n,hn⟩ := cutRep_to toR rdxlt rdxE
      refine ⟨g,?_⟩
      rw [← black_iterate col _ g.1 n,hn,rdxb]
    · rw [cutRep_self alt aE]; exact ⟨⟨alt,aE⟩,aw⟩
  have klt : S.idxOf (M.cutRep d a) < M'.count := by
    rw [step.count]; exact List.idxOf_lt_length_of_mem (mem_dartCrosswalk.mpr good.1)
  refine ⟨List.mem_range.mpr klt,?_⟩
  rw [step.black _ klt,getD_idxOf (mem_dartCrosswalk.mpr good.1)]
  exact good.2

/-- **The anchors of a black dart after a degree-two cut** (Section 14). A black dart `i` after the cut reads
back to a black dart `o` other than `dz` and `dx`. A dart on the face of the mate of `o` is read on the face of the
mate of `i`; a dart on the face before `o` in the rotation (before `dx` when `o = dx'`) is read on the face of a dart
`w` with `rot w = i`. -/
theorem degreeTwo_cutAnchors {i : ℕ} (hi : i ∈ M'.blackDarts) :
    (dartCrosswalk M.count (M.vertexErased d)).getD i 0 ∈ M.blackDarts ∧
      (dartCrosswalk M.count (M.vertexErased d)).getD i 0 ≠ M.degreeTwoBlack d ∧
      (dartCrosswalk M.count (M.vertexErased d)).getD i 0 ≠ M.pair (M.rot (M.degreeTwoBlack d)) ∧
      (∀ x, M.SameFace (M.pair ((dartCrosswalk M.count (M.vertexErased d)).getD i 0)) x →
        M'.SameFace (M'.pair i) ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.cutRep d x))) ∧
      ∃ w ∈ M'.darts, M'.rot w = i ∧ ∀ x,
        M.SameFace (if (dartCrosswalk M.count (M.vertexErased d)).getD i 0 = M.face (M.degreeTwoBlack d)
          then M.rotBefore (M.pair (M.rot (M.degreeTwoBlack d)))
          else M.rotBefore ((dartCrosswalk M.count (M.vertexErased d)).getD i 0)) x →
        M'.SameFace w ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.cutRep d x)) := by
  obtain ⟨ilt,oB,oz,ox⟩ := tagB_survivor col z step hi
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,-,vzx,-,vxx',-,-,-,rr,pzW,mates⟩ := D
  have er := mem_vertexErased_degreeTwo z
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set o := S.getD i 0 with ho
  obtain ⟨olt,ob⟩ := (M.mem_blackDarts o).mp oB
  obtain ⟨dzlt,dzb⟩ := (M.mem_blackDarts dz).mp dzB
  obtain ⟨dxlt,dxb⟩ := (M.mem_blackDarts dx).mp dxB
  have polt := col.pairLt o olt
  have poE : M.pair o ∉ M.vertexErased d := by
    rw [er]
    rintro (e | e | e | e)
    · have := col.blackPair o olt; rw [e,ob] at this; exact absurd (this.symm.trans dzb) (by simp)
    · exact ox (by rw [← col.pairPair o olt,e])
    · exact oz (by rw [← col.pairPair o olt,e,col.pairPair dz dzlt])
    · have := col.blackPair o olt; rw [e,ob] at this; exact absurd (this.symm.trans dxb) (by simp)
  have idxLt : ∀ t, t < M.count → t ∉ M.vertexErased d → S.idxOf t < M'.count := fun t tlt tE => by
    rw [step.count]; exact List.idxOf_lt_length_of_mem (mem_dartCrosswalk.mpr ⟨tlt,tE⟩)
  have back : S.idxOf o = i := step.idxOf_getD (dartCrosswalk_nodup _ _) i ilt
  -- a surviving dart anchors the darts on its face
  have anchor : ∀ c, c < M.count → c ∉ M.vertexErased d → ∀ x, M.SameFace c x →
      M'.SameFace (S.idxOf c) (S.idxOf (M.cutRep d x)) := fun c clt cE x h =>
    (cutRep_anchor col z step (h.symm col clt) clt cE).2
  refine ⟨oB,oz,ox,fun x h => by rw [step.pair i ilt]; exact anchor _ polt poE x h,?_⟩
  by_cases fo : o = M.face dz
  · -- `o = dx'`: after the cut the dart before it is the dart before `dx`
    obtain ⟨rblt,rbw⟩ := col.rotBefore_white dxB
    have rr' := (col.rot_rotBefore dx dxlt).2
    have rbE : M.rotBefore dx ∉ M.vertexErased d := by
      rw [er]
      rintro (e | e | e | e)
      · rw [e] at rbw; exact absurd (rbw.symm.trans dzb) (by simp)
      · have := congrArg M.rot e
        rw [rr',rr] at this
        exact vzx (congrArg M.vertex this.symm)
      · have := congrArg M.rot e
        rw [rr'] at this
        exact vxx' (congrArg M.vertex this)
      · rw [e] at rbw; exact absurd (rbw.symm.trans dxb) (by simp)
    have k := idxLt _ rblt rbE
    refine ⟨S.idxOf (M.rotBefore dx),List.mem_range.mpr k,?_,fun x h => ?_⟩
    · rw [step.rot _ k,getD_idxOf (mem_dartCrosswalk.mpr ⟨rblt,rbE⟩)]
      show S.idxOf (M.vertexSplice d (M.rot (M.rotBefore dx))) = i
      rw [rr',z.splice_dx col,← back]
      exact congrArg S.idxOf fo.symm
    · rw [ite_eq_left fo] at h
      exact anchor _ rblt rbE x h
  · obtain ⟨rblt,rbw⟩ := col.rotBefore_white oB
    have rr' := (col.rot_rotBefore o olt).2
    have rbE : M.rotBefore o ∉ M.vertexErased d := by
      rw [er]
      rintro (e | e | e | e)
      · rw [e] at rbw; exact absurd (rbw.symm.trans dzb) (by simp)
      · have := congrArg M.rot e
        rw [rr',rr] at this
        exact oz this
      · have := congrArg M.rot e
        rw [rr'] at this
        exact fo this
      · rw [e] at rbw; exact absurd (rbw.symm.trans dxb) (by simp)
    have k := idxLt _ rblt rbE
    refine ⟨S.idxOf (M.rotBefore o),List.mem_range.mpr k,?_,fun x h => ?_⟩
    · rw [step.rot _ k,getD_idxOf (mem_dartCrosswalk.mpr ⟨rblt,rbE⟩)]
      show S.idxOf (M.vertexSplice d (M.rot (M.rotBefore o))) = i
      rw [rr',← back]
      congr 1
      unfold LiveMap.vertexSplice
      have o1 : o ≠ M.pair dz := fun e => by rw [e] at ob; exact absurd (ob.symm.trans pzW) (by simp)
      have n₁ : o ≠ M.pair d := by
        rcases mates with ⟨m₁,_⟩ | ⟨_,m₂⟩
        · rw [← m₁]; exact o1
        · rw [← m₂]; exact ox
      have n₂ : o ≠ M.pair (M.rot d) := by
        rcases mates with ⟨_,m₂⟩ | ⟨m₁,_⟩
        · rw [← m₂]; exact ox
        · rw [← m₁]; exact o1
      simp [n₁,n₂]
    · rw [ite_eq_right fo] at h
      exact anchor _ rblt rbE x h

end Cut

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The face assignment after the move of case B** (for Lemma 14.13): a face assignment of the state before
the move, for the same stems and fringe leaves, gives the face assignment of the state after it, read at the
first surviving dart of each face. The old nodes touch ribbons of old letters only, so their ports are never
host ribbons. -/
theorem tag0B_faces (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord s.1 p.1, a.1 ∈ T.oldLetters)
    (facesOld : ∃ ribbonFace : ℕ → ℕ,
      (M.count ≠ 0 → ∀ e ∈ s.1.ribbonNames, (∃ a ∈ macroWord s.1 e, a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M.darts ∧ M.black (ribbonFace e) = false) ∧
      (∀ v ∈ old, ∀ p ∈ v.2, ∀ p' ∈ v.2, M.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, M.SameFace (M.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M.SameFace (M.pair i) (ribbonFace link.1) ∧ M.SameFace (M.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M.blackDarts, ∀ link ∈ stem i, ∃ w ∈ M.darts, M.rot w = i ∧
        M.SameFace (M.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          M.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1)))) :
    ∃ ribbonFace : ℕ → ℕ,
      (M'.count ≠ 0 → ∀ e ∈ (T.tag0StateB M hostIn root stem d s).1.ribbonNames,
        (∃ a ∈ macroWord (T.tag0StateB M hostIn root stem d s).1 e, a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M'.darts ∧ M'.black (ribbonFace e) = false) ∧
      (∀ v ∈ old.map (renameNode (renameB M hostIn stem d)), ∀ p ∈ v.2, ∀ p' ∈ v.2,
        M'.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ f ∈ fringeB M hostIn stem fringe d i,
        M'.SameFace (M'.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M'.SameFace (M'.pair i) (ribbonFace link.1) ∧ M'.SameFace (M'.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ link ∈ stem ((dartCrosswalk M.count (M.vertexErased d)).getD i 0),
        ∃ w ∈ M'.darts, M'.rot w = i ∧
        M'.SameFace (M'.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          M'.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1))) := by
  obtain ⟨rf,f₁,f₂,f₃₀,f₄₀⟩ := facesOld
  have col := W.coloured
  have f₄ : ∀ i ∈ M.blackDarts, ∀ link ∈ stem i, ∃ w ∈ M.darts, M.rot w = i ∧
      M.SameFace (rf (if link.2.2.2 then link.2.1 else link.1)) (M.pair i) ∧
      M.SameFace (rf (if link.2.2.2 then link.1 else link.2.1)) w := by
    intro i hi link hl
    obtain ⟨w,wD,rw',a,b⟩ := f₄₀ i hi link hl
    exact ⟨w,wD,rw',a.symm col (col.pairLt i ((M.mem_blackDarts i).mp hi).1),b.symm col (List.mem_range.mp wD)⟩
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,-,vzx,-,vxx',-,vx',-,rr,-,-⟩ := D
  have er := mem_vertexErased_degreeTwo z
  set S := dartCrosswalk M.count (M.vertexErased d)
  set dz := M.degreeTwoBlack d
  set dx := M.pair (M.rot dz)
  set ρ := renameB M hostIn stem d with hρ
  have dzlt : dz < M.count := ((M.mem_blackDarts dz).mp dzB).1
  have dzb : M.black dz = true := ((M.mem_blackDarts dz).mp dzB).2
  have dxlt : dx < M.count := ((M.mem_blackDarts dx).mp dxB).1
  have dxb : M.black dx = true := ((M.mem_blackDarts dx).mp dxB).2
  have rzlt := col.rotLt dz dzlt
  have pzlt := col.pairLt dz dzlt
  have rdxlt := col.rotLt dx dxlt
  -- `x` has the darts `dx` and `rot dx` only
  have rrx : M.rot (M.rot dx) = dx := by
    have rrlt := col.rotLt _ rdxlt
    refine tagB_onlyX col legs root W.copyLegs dxB one _ ((M.mem_blackDarts _).mpr ⟨rrlt,?_⟩) ?_
    · rw [col.black_rot _ rdxlt,col.black_rot _ dxlt,dxb]; rfl
    · rw [col.vertex_rot _ rdxlt,col.vertex_rot _ dxlt]
  have rdxb : M.black (M.rot dx) = false := by rw [col.black_rot _ dxlt,dxb]; rfl
  have rdxE : M.rot dx ∉ M.vertexErased d := by
    rw [er]
    rintro (e | e | e | e)
    · rw [e] at rdxb; exact absurd (rdxb.symm.trans dzb) (by simp)
    · have := congrArg M.rot e
      rw [rrx,rr] at this
      exact vzx (by rw [this])
    · have := congrArg M.rot e
      rw [rrx] at this
      -- `dx = rot (pair dz) = face dz` would put `dx` on the vertex of `pair dz`
      have v1 : M.vertex dx = M.vertex (M.pair dz) := by rw [this]; exact col.vertex_rot _ pzlt
      exact vxx' (v1.trans vx'.symm)
    · exact col.rot_ne _ dxlt e
  have pdx : M.pair dx = M.rot dz := col.pairPair _ rzlt
  -- the white face through `pair dz`, `rot dz` and `rot dx`
  have s₁ : M.SameFace (M.pair dz) (M.rot dx) := ⟨2,by
    show M.face (M.face (M.pair dz)) = _
    simp only [LiveMap.face]
    rw [col.pairPair _ dzlt]⟩
  have s₂ : M.SameFace (M.rot dz) (M.rot dx) := ⟨1,rfl⟩
  -- the `Y` ribbons of the two contracted stems lie on the white face of `rot dx`
  have stemZ : ∀ l ∈ stem dz, M.SameFace (rf l.1) (M.rot dx) ∧ M.SameFace (rf l.2.1) (M.rot dx) := by
    intro l hl
    obtain ⟨w,wD,rw',c₁,c₂⟩ := f₄ dz dzB l hl
    have cs := LiveMap.sameFace_stem_or c₁ c₂
    have wlt : w < M.count := List.mem_range.mp wD
    have hw : w = M.rot dz := col.rotInj _ wlt _ rzlt (rw'.trans rr.symm)
    subst hw
    rcases cs with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨a.trans s₁,b.trans s₂⟩
    · exact ⟨a.trans s₂,b.trans s₁⟩
  have stemX : ∀ l ∈ stem dx, M.SameFace (rf l.1) (M.rot dx) ∧ M.SameFace (rf l.2.1) (M.rot dx) := by
    intro l hl
    obtain ⟨w,wD,rw',c₁,c₂⟩ := f₄ dx dxB l hl
    have cs := LiveMap.sameFace_stem_or c₁ c₂
    have wlt : w < M.count := List.mem_range.mp wD
    have hw : w = M.rot dx := col.rotInj _ wlt _ rdxlt (rw'.trans rrx.symm)
    subst hw
    rw [pdx] at cs
    rcases cs with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨a.trans s₂,b⟩
    · exact ⟨a,b.trans s₂⟩
  -- the words along a stem
  have pairsSame : ∀ j ∈ M.blackDarts, ∀ l ∈ stem j, macroWord s.1 l.1 = macroWord s.1 l.2.1 := fun j hj l hl =>
    ((W.chains j hj).2 l hl).1.symm
  have noHost : ∀ e, (∀ a ∈ macroWord s.1 e, a.1 ∈ T.oldLetters) → ∀ j ∈ M.blackDarts, e ≠ hostName (M.name j) := by
    intro e he j hj eq
    have := he (T.L.host,false) (by rw [eq,W.hostWord j hj]; exact List.mem_singleton_self _)
    exact T.physicalLetters.2.2 this
  -- a renamed ribbon of old letters lies, with its new name, on the white face of `rot dx`
  have renamed : ∀ e, (∀ a ∈ macroWord s.1 e, a.1 ∈ T.oldLetters) →
      ρ e = e ∨ (M.SameFace (rf e) (M.rot dx) ∧ M.SameFace (rf (ρ e)) (M.rot dx)) := by
    intro e he
    show mergeRename (stemPairs (hostIn dx) (hostName (M.name dx)) (stem dx))
        (mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) e) = e ∨
      (M.SameFace (rf e) (M.rot dx) ∧ M.SameFace (rf (mergeRename (stemPairs (hostIn dx) (hostName (M.name dx))
        (stem dx)) (mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) e))) (M.rot dx))
    rcases mergeRename_mem (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) e with h₁ | ⟨p,hp,hp2,h₁⟩
    · rw [h₁]
      rcases mergeRename_mem (stemPairs (hostIn dx) (hostName (M.name dx)) (stem dx)) e with h₂ | ⟨q,hq,hq2,h₂⟩
      · exact Or.inl h₂
      · rw [h₂]
        simp only [stemPairs,List.mem_cons,List.mem_map] at hq
        rcases hq with rfl | ⟨l,hl,rfl⟩
        · exact absurd hq2.symm (noHost e he dx dxB)
        · subst hq2
          dsimp only
          exact Or.inr ⟨(stemX l hl).2,(stemX l hl).1⟩
    · rw [h₁]
      simp only [stemPairs,List.mem_cons,List.mem_map] at hp
      rcases hp with rfl | ⟨l,hl,rfl⟩
      · exact absurd hp2.symm (noHost e he dz dzB)
      · subst hp2
        dsimp only at he ⊢
        have he' : ∀ a ∈ macroWord s.1 l.1, a.1 ∈ T.oldLetters := by rw [pairsSame dz dzB l hl]; exact he
        right
        refine ⟨(stemZ l hl).2,?_⟩
        rcases mergeRename_mem (stemPairs (hostIn dx) (hostName (M.name dx)) (stem dx)) l.1 with h₂ | ⟨q,hq,hq2,h₂⟩
        · rw [h₂]; exact (stemZ l hl).1
        · rw [h₂]
          simp only [stemPairs,List.mem_cons,List.mem_map] at hq
          rcases hq with rfl | ⟨l',hl',rfl⟩
          · exact absurd hq2.symm (noHost _ he' dx dxB)
          · exact (stemX l' hl').1
  -- the new face assignment
  refine ⟨fun e => S.idxOf (M.cutRep d (rf e)),?_,?_,?_,?_⟩
  · -- old letters lie on white faces
    intro _ e he ⟨a,ha,hold⟩
    have port : e ∈ (T.tag0WriteB M hostIn root stem d s.1).2.1.map Prod.fst := by
      have he' : e ∈ (T.tag0WriteB M hostIn root stem d s.1).ribbonNames := he
      simpa [Macro.ribbonNames] using he'
    obtain ⟨eo,ew⟩ := tag0WriteB_sub T M hostIn root stem d s.1 W.wf e port
    have ha' : a ∈ macroWord s.1 e := by rw [← ew]; exact ha
    obtain ⟨rD,rW⟩ := f₁ (by omega) e (by simpa [Macro.ribbonNames] using eo) ⟨a,ha',hold⟩
    exact cutRep_white col z step (List.mem_range.mp rD) rW
  · -- the ports of an old node lie on one face
    intro v' hv' p' hp' q' hq'
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hv'
    simp only [renameNode,List.mem_map] at hp' hq'
    obtain ⟨p,hp,rfl⟩ := hp'
    obtain ⟨q,hq,rfl⟩ := hq'
    have toOld : ∀ r ∈ v.2, M'.SameFace (S.idxOf (M.cutRep d (rf (ρ r.1)))) (S.idxOf (M.cutRep d (rf r.1))) ∧
        M'.SameFace (S.idxOf (M.cutRep d (rf r.1))) (S.idxOf (M.cutRep d (rf (ρ r.1)))) := by
      intro r hr
      rcases renamed r.1 (oldPorts v hv r hr) with e | ⟨a,b⟩
      · rw [e]; exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
      · have A := cutRep_anchor col z step a rdxlt rdxE
        have B := cutRep_anchor col z step b rdxlt rdxE
        exact ⟨B.1.trans A.2,A.1.trans B.2⟩
    exact ((toOld p hp).1.trans (cutRep_sameFace col z step (f₂ v hv p hp q hq)).1).trans (toOld q hq).2
  · -- the fringe leaves after the corner of a black dart
    intro i hi f hf
    obtain ⟨oB,-,-,anchorP,-⟩ := degreeTwo_cutAnchors col z step hi
    set o := S.getD i 0
    have polt := col.pairLt o ((M.mem_blackDarts o).mp oB).1
    have leafFaces : ∀ g, (g ∈ fringe o ∨ (M.face o = dx ∧ (g ∈ fringe dx ∨ g ∈ fringe dz))) →
        M.SameFace (M.pair o) (rf g.input) ∧
          ∀ link ∈ g.links, M.SameFace (M.pair o) (rf link.1) ∧ M.SameFace (M.pair o) (rf link.2.1) := by
      intro g hg
      rcases hg with hg | ⟨fo,hg⟩
      · exact f₃₀ o oB g hg
      · have po : M.pair o = M.rot dx := col.rotInj _ polt _ rdxlt (by
          show M.face o = _
          rw [fo,rrx])
        rw [po]
        rcases hg with hg | hg
        · obtain ⟨a,b⟩ := f₃₀ dx dxB g hg
          rw [pdx] at a b
          have t := s₂.symm col rzlt
          exact ⟨t.trans a,fun link hl => ⟨t.trans (b link hl).1,t.trans (b link hl).2⟩⟩
        · obtain ⟨a,b⟩ := f₃₀ dz dzB g hg
          have t := s₁.symm col pzlt
          exact ⟨t.trans a,fun link hl => ⟨t.trans (b link hl).1,t.trans (b link hl).2⟩⟩
    unfold fringeB at hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    have hg' : g ∈ fringe o ∨ (M.face o = dx ∧ (g ∈ fringe dx ∨ g ∈ fringe dz)) := by
      rcases List.mem_append.mp hg with hg | hg
      · exact Or.inl hg
      · split_ifs at hg with fo
        · exact Or.inr ⟨fo,List.mem_append.mp hg⟩
        · exact absurd hg List.not_mem_nil
    have jB : ∃ j ∈ M.blackDarts, g ∈ fringe j := by
      rcases hg' with hg | ⟨_,hg | hg⟩
      · exact ⟨o,oB,hg⟩
      · exact ⟨dx,dxB,hg⟩
      · exact ⟨dz,dzB,hg⟩
    obtain ⟨j,hj,hgj⟩ := jB
    have kl := keptB_leaf T M s.1 hostIn legs physical old root stem fringe W d z one j hj g hgj
    rw [← hρ] at kl
    rw [kl]
    obtain ⟨a,b⟩ := leafFaces g hg'
    exact ⟨anchorP _ a,fun link hl => ⟨anchorP _ (b link hl).1,anchorP _ (b link hl).2⟩⟩
  · -- the stems: the dart before `o` is the dart `w` of the stem, and `rot dx` when `o = dx'`
    intro i hi link hl
    obtain ⟨oB,-,-,anchorP,w,wD,rw',anchorW⟩ := degreeTwo_cutAnchors col z step hi
    set o := S.getD i 0
    have olt : o < M.count := ((M.mem_blackDarts o).mp oB).1
    obtain ⟨w₀,w₀D,rw₀,a,b⟩ := f₄₀ o oB link hl
    have w₀lt : w₀ < M.count := List.mem_range.mp w₀D
    refine ⟨w,wD,rw',anchorP _ a,anchorW _ ?_⟩
    by_cases fo : o = M.face dz
    · -- `rot w₀ = dx' = rot (pair dz)`, and the dart before `dx` is `rot dx`
      rw [ite_eq_left fo]
      have hw : w₀ = M.pair dz := col.rotInj _ w₀lt _ pzlt (rw₀.trans fo)
      rw [col.rotBefore_eq dx (M.rot dx) rdxlt rrx]
      rw [hw] at b
      exact (s₁.symm col pzlt).trans b
    · rw [ite_eq_right fo, col.rotBefore_eq o w₀ w₀lt rw₀]
      exact b

/-- **A written state gives the physical data together with its face assignment** (for Lemma 14.13),
when no physical node
is a host passage. -/
theorem Shape.writtenFaces {entrance : MacroState} {M : LiveMap} {m : MacroState}
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
    (shape : Shape T entrance M m hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (noPass : ∀ v ∈ physical, v.1 ≠ .inl T.hostPass) :
    ∃ (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf),
      WrittenData T M m.1 hostIn legs physical old root stem fringe ∧
      ∃ ribbonFace : ℕ → ℕ,
        (M.count ≠ 0 → ∀ e ∈ m.1.ribbonNames, (∃ a ∈ macroWord m.1 e, a.1 ∈ T.oldLetters) →
          ribbonFace e ∈ M.darts ∧ M.black (ribbonFace e) = false) ∧
        (∀ v ∈ old, ∀ p ∈ v.2, ∀ p' ∈ v.2, M.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
        (∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, M.SameFace (M.pair i) (ribbonFace f.input) ∧
          ∀ link ∈ f.links, M.SameFace (M.pair i) (ribbonFace link.1) ∧ M.SameFace (M.pair i) (ribbonFace link.2.1)) ∧
        (∀ i ∈ M.blackDarts, ∀ link ∈ stem i, ∃ w ∈ M.darts, M.rot w = i ∧
          M.SameFace (M.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          M.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1))) := by
  obtain ⟨root,stem,fringe,_,grafts,rf,D,hPath,hphys⟩ := shape.plainClause noPass
  have hg := (List.Perm.nil_eq D.roots).symm
  simp only [List.map_eq_nil_iff] at hg
  rw [hg] at hphys
  simp only [List.flatMap_nil,List.append_nil] at hphys
  exact ⟨root,stem,fringe,{
    wf := shape.wellFormed
    coloured := col
    shored := sh
    nodes := shape.nodes
    phys := hphys
    ends := D.ends
    copyLegs := D.copyLegs
    copy_rot := D.copy_rot
    paths := hPath
    chains := D.chains
    leaves := D.leaves
    hostWord := shape.hostWord
    hostOutWord := D.hostOutWord
    stemOld := D.stemOld
    stemYs := D.stemYs
    stemsApart := D.stemsApart
    leafOlds := D.leafOlds },rf,D.faceDarts,D.faceOld,D.faceLeaves,D.faceStems⟩

/-- **The state after the move of case B writes the live map after the cut** (for Lemma 14.13),
with its face assignment read at the first surviving dart of each face, when no physical node is a host passage. -/
theorem Shape.tag0StateB_next (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (shape : Shape T entrance M s hostIn legs [] physical old)
    (col : M.Coloured) (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (noPass : ∀ v ∈ physical, v.1 ≠ .inl T.hostPass)
    (d : ℕ) (z : M.DegreeTwoAt d) (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1)
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∃ (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf),
      WrittenData T M s.1 hostIn legs physical old root stem fringe ∧
      Shape T entrance M' (T.tag0StateB M hostIn root stem d s) (hostInB M hostIn stem d) (legsB M legs d) []
        (physicalB T M M' hostIn root stem fringe d) (old.map (renameNode (renameB M hostIn stem d))) := by
  obtain ⟨root,stem,fringe,W,faces⟩ := shape.writtenFaces T col sh noPass
  exact ⟨root,stem,fringe,W,tag0StateB_shape T entrance M M' s hostIn legs physical old root stem fringe shape W d z
    one col' sh' step
    (tag0B_faces T M M' s hostIn legs physical old root stem fringe W d z one step shape.oldPorts faces)⟩

end SymPlGH.Record.Direct
