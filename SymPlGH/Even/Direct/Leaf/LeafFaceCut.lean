module

public import SymPlGH.Even.Direct.Leaf.LeafNextWritten
public import SymPlGH.Even.Direct.Degree.DegreeTwoCutFaces

/-!
# Faces through the cut of a black leaf petal

See Section 44. The cut of a black leaf petal at `d` erases the leaf (`d`,
`rot d`), the white dart `pair d` at the hub and the corner `e = face d` after it. The black face of `d` consists of
`d` and `e` and disappears; the white face through `pair d`, `rot d` and `rot e` loses its two erased darts, and the
dart before `pair d` on it is followed by `rot e` after the cut (`blackLeaf_cut_faceWhite`); every other surviving
dart keeps its face successor. So two surviving darts on one face before the cut lie on one face after it
(`blackLeaf_cut_sameFace`). A dart is read after the cut at the first surviving dart of its face when that dart is
white, at `rot e` otherwise (`LiveMap.leafRep`): every dart is read at a white dart (`leafRep_white`), darts on one
face are read on one face (`leafRep_sameFace`, `leafRep_anchor`), and a black dart `i` after the cut reads back to a
black dart `o` other than `d` and `e`; a dart on the face of the mate of `o` is read on the face of the mate of `i`,
and a dart on the face before `o` in the rotation on the face of the dart before `i` (`blackLeaf_cutAnchors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

section Cut

variable {M M' : LiveMap} (col : M.Coloured)
  (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
  (bl : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d)
  (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)

include col sh bl in
/-- The white dart `rot e` after the corner of the hub in the bigon survives the cut when the hub has degree at least
three. -/
theorem blackLeaf_rotE_survives (hub : M.rot (M.rot (M.face d)) ≠ M.face d) :
    M.rot (M.face d) < M.count ∧ M.rot (M.face d) ∉ M.vertexErased d := by
  obtain ⟨ee,elt,eb,-,ed,rlt,rb,ve,vr⟩ := bl.facts col sh
  have r1 := col.rotLt _ elt
  have pdlt := col.pairLt d bl.lt
  refine ⟨r1,fun h => ?_⟩
  rcases (mem_vertexErased M d _).mp h with h | h | h | h
  · -- `rot e = d` puts `e` at the leaf
    exact ve (by rw [← col.vertex_rot _ elt,h])
  · exact ve (by rw [← col.vertex_rot _ elt,h,vr])
  · -- `rot e = pair d`: then `rot (rot e) = rot (pair d) = e`
    exact hub (by rw [h,bl.fold,← ee])
  · exact col.rot_ne _ elt (h.trans ee.symm)

include col sh bl step in
/-- **The dart before `pair d` on its white face is followed by `rot e` after the cut.** -/
theorem blackLeaf_cut_faceWhite {a : ℕ} (alt : a < M.count) (aE : a ∉ M.vertexErased d)
    (fa : M.face a = M.pair d) :
    M'.face ((dartCrosswalk M.count (M.vertexErased d)).idxOf a) =
      (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.rot (M.face d)) := by
  obtain ⟨ee,-,-,-,-,rlt,-,-,-⟩ := bl.facts col sh
  have aS : a ∈ dartCrosswalk M.count (M.vertexErased d) := mem_dartCrosswalk.mpr ⟨alt,aE⟩
  have pS := pair_mem_dartCrosswalk col (x := d) (y := M.rot d) bl.lt rlt aS
  rw [step.face_idxOf aS pS]
  show (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.vertexSplice d (M.face a)) = _
  rw [fa]
  unfold vertexSplice
  rw [ite_eq_left rfl,← ee]

include col sh bl step in
/-- **Every other surviving dart keeps its face successor through the cut.** -/
theorem blackLeaf_cut_faceKeep {a : ℕ} (alt : a < M.count) (aE : a ∉ M.vertexErased d)
    (fE : M.face a ∉ M.vertexErased d) :
    M'.face ((dartCrosswalk M.count (M.vertexErased d)).idxOf a) =
      (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.face a) := by
  obtain ⟨-,-,-,-,-,rlt,-,-,-⟩ := bl.facts col sh
  have aS : a ∈ dartCrosswalk M.count (M.vertexErased d) := mem_dartCrosswalk.mpr ⟨alt,aE⟩
  have pS := pair_mem_dartCrosswalk col (x := d) (y := M.rot d) bl.lt rlt aS
  rw [step.face_idxOf aS pS]
  show (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.vertexSplice d (M.face a)) = _
  have n₁ : M.face a ≠ M.pair d := fun h => fE ((mem_vertexErased M d _).mpr (Or.inr (Or.inr (Or.inl h))))
  have n₂ : M.face a ≠ M.pair (M.rot d) := fun h => fE ((mem_vertexErased M d _).mpr (Or.inr (Or.inr (Or.inr h))))
  unfold vertexSplice
  rw [ite_eq_right n₁,ite_eq_right n₂]

include col sh bl hub step in
/-- **Faces survive the cut of a black leaf petal**: a surviving dart reached on a face from a surviving dart lies on
its face after the cut. -/
theorem blackLeaf_cut_sameFace {c : ℕ} (hc : c ∉ M.vertexErased d) :
    ∀ (n a : ℕ), a < M.count → a ∉ M.vertexErased d → M.face^[n] a = c →
      M'.SameFace ((dartCrosswalk M.count (M.vertexErased d)).idxOf a)
        ((dartCrosswalk M.count (M.vertexErased d)).idxOf c) := by
  obtain ⟨ee,elt,eb,fe,ed,rlt,rb,ve,vr⟩ := bl.facts col sh
  obtain ⟨reLt,reE⟩ := blackLeaf_rotE_survives col sh bl hub
  have pdlt := col.pairLt d bl.lt
  have faceInj : ∀ a c, a < M.count → c < M.count → M.face a = M.face c → a = c := by
    intro a c ha hc e
    have := col.rotInj _ (col.pairLt a ha) _ (col.pairLt c hc) e
    rw [← col.pairPair a ha,this,col.pairPair c hc]
  have facePd : M.face (M.pair d) = M.rot d := by simp only [LiveMap.face]; rw [col.pairPair _ bl.lt]
  have faceRd : M.face (M.rot d) = M.rot (M.face d) := by
    show M.rot (M.pair (M.rot d)) = M.rot (M.face d); rw [← ee]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a alt aE hab
    cases n with
    | zero => exact ⟨0,by simp only [Function.iterate_zero,id] at hab ⊢; rw [hab]⟩
    | succ n =>
      rw [Function.iterate_succ_apply] at hab
      have flt : M.face a < M.count := col.rotLt _ (col.pairLt a alt)
      by_cases fE : M.face a ∈ M.vertexErased d
      · rcases (mem_vertexErased M d _).mp fE with e | e | e | e
        · -- `face a = d` forces `a = e`
          exact absurd ((mem_vertexErased M d a).mpr (Or.inr (Or.inr (Or.inr
            ((faceInj a _ alt elt (by rw [e,fe])).trans ee))))) aE
        · -- `face a = rot d` forces `a = pair d`
          exact absurd ((mem_vertexErased M d a).mpr (Or.inr (Or.inr (Or.inl
            (faceInj a _ alt pdlt (by rw [e,facePd])))))) aE
        · -- the white face through `pair d`, `rot d` and `rot e`
          have fa := blackLeaf_cut_faceWhite col sh bl step alt aE e
          rcases n with _ | _ | n
          · exact absurd (hab ▸ fE) hc
          · change M.face (M.face a) = c at hab
            rw [e,facePd] at hab
            exact absurd ((mem_vertexErased M d c).mpr (Or.inr (Or.inl hab.symm))) hc
          · rw [e,Function.iterate_succ_apply,Function.iterate_succ_apply,facePd,faceRd] at hab
            obtain ⟨k,hk⟩ := ih n (by omega) _ reLt reE hab
            exact ⟨k+1,by rw [Function.iterate_succ_apply,fa,hk]⟩
        · -- `face a = e` forces `a = d`
          exact absurd ((mem_vertexErased M d a).mpr (Or.inl
            (faceInj a _ alt bl.lt (by rw [e,← ee])))) aE
      · have fa := blackLeaf_cut_faceKeep col sh bl step alt aE fE
        obtain ⟨k,hk⟩ := ih n (by omega) _ flt fE hab
        exact ⟨k+1,by rw [Function.iterate_succ_apply,fa,hk]⟩

include col sh bl hub step in
/-- Two surviving darts on one face before the cut of a black leaf petal lie on one face after it. -/
theorem blackLeaf_cut_sameFace' {a c : ℕ} (alt : a < M.count) (aE : a ∉ M.vertexErased d)
    (cE : c ∉ M.vertexErased d) (hac : M.SameFace a c) :
    M'.SameFace ((dartCrosswalk M.count (M.vertexErased d)).idxOf a)
      ((dartCrosswalk M.count (M.vertexErased d)).idxOf c) := by
  obtain ⟨n,hn⟩ := hac
  exact blackLeaf_cut_sameFace col sh bl hub step cE n a alt aE hn

include col sh bl in
/-- The two erased white darts, `rot d` and `pair d`, lie on the white face of `rot e`. -/
theorem blackLeaf_erasedWhite {a : ℕ} (aE : a ∈ M.vertexErased d) (aw : M.black a = false) :
    M.SameFace a (M.rot (M.face d)) := by
  obtain ⟨ee,-,eb,-,-,-,-,-,-⟩ := bl.facts col sh
  rcases (mem_vertexErased M d a).mp aE with q | q | q | q
  · rw [q] at aw; exact absurd (aw.symm.trans bl.black) (by simp)
  · rw [q]; exact ⟨1,by show M.rot (M.pair (M.rot d)) = _; rw [← ee]⟩
  · rw [q]; exact ⟨2,by
      show M.rot (M.pair (M.rot (M.pair (M.pair d)))) = M.rot (M.face d)
      rw [col.pairPair _ bl.lt,← ee]⟩
  · rw [q,← ee] at aw; exact absurd (aw.symm.trans eb) (by simp)

include col sh bl hub in
/-- A dart whose first surviving dart of its face is white is read at a survivor. -/
theorem cutRep_survives {a : ℕ} (w : M.black (M.cutRep d a) = false) :
    M.cutRep d a ∉ M.vertexErased d := by
  by_cases ex : ∃ j, M.face^[j] a < M.count ∧ M.face^[j] a ∉ M.vertexErased d
  · obtain ⟨-,-,⟨-,h⟩,-⟩ := cutRep_good ex
    exact h
  · intro hE
    rw [cutRep_none ex] at w hE
    obtain ⟨reLt,reE⟩ := blackLeaf_rotE_survives col sh bl hub
    obtain ⟨n,hn⟩ := blackLeaf_erasedWhite col sh bl hE w
    exact ex ⟨n,by rw [hn]; exact ⟨reLt,reE⟩⟩

end Cut

/-- **The reading of a dart after the cut of a black leaf petal** (Section 14): at the first surviving dart of its
face when that dart is white, otherwise at `rot e`, the white dart after the corner of the hub. -/
def LiveMap.leafRep (M : LiveMap) (d a : ℕ) : ℕ :=
  if M.cutRep d a < M.count ∧ M.black (M.cutRep d a) = false then M.cutRep d a else M.rot (M.face d)

/-- The leaf representative is the cut representative when that is a white dart of the map. -/
theorem leafRep_of {M : LiveMap} {d a : ℕ} (h : M.cutRep d a < M.count ∧ M.black (M.cutRep d a) = false) :
    M.leafRep d a = M.cutRep d a :=
  ite_eq_left h

/-- The leaf representative is the rotated face of `d` otherwise. -/
theorem leafRep_of_not {M : LiveMap} {d a : ℕ} (h : ¬ (M.cutRep d a < M.count ∧ M.black (M.cutRep d a) = false)) :
    M.leafRep d a = M.rot (M.face d) :=
  ite_eq_right h

/-- A white surviving dart is read at itself. -/
theorem leafRep_survivor {M : LiveMap} {d c : ℕ} (clt : c < M.count) (cE : c ∉ M.vertexErased d)
    (cw : M.black c = false) : M.leafRep d c = c := by
  rw [leafRep_of (by rw [cutRep_self clt cE]; exact ⟨clt,cw⟩),cutRep_self clt cE]

section Read

variable {M M' : LiveMap} (col : M.Coloured)
  (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
  (bl : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d)
  (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)

include col sh bl hub step in
/-- **Every dart is read at a white dart after the cut of a black leaf petal.** -/
theorem leafRep_white (a : ℕ) :
    (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d a) ∈ M'.darts ∧
      M'.black ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d a)) = false := by
  obtain ⟨-,elt,eb,-,-,-,-,-,-⟩ := bl.facts col sh
  obtain ⟨reLt,reE⟩ := blackLeaf_rotE_survives col sh bl hub
  have good : (M.leafRep d a < M.count ∧ M.leafRep d a ∉ M.vertexErased d) ∧ M.black (M.leafRep d a) = false := by
    by_cases h : M.cutRep d a < M.count ∧ M.black (M.cutRep d a) = false
    · rw [leafRep_of h]
      exact ⟨⟨h.1,cutRep_survives col sh bl hub h.2⟩,h.2⟩
    · rw [leafRep_of_not h]
      exact ⟨⟨reLt,reE⟩,by rw [col.black_rot _ elt,eb]; rfl⟩
  have klt : (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d a) < M'.count := by
    rw [step.count]; exact List.idxOf_lt_length_of_mem (mem_dartCrosswalk.mpr good.1)
  refine ⟨List.mem_range.mpr klt,?_⟩
  rw [step.black _ klt,getD_idxOf (mem_dartCrosswalk.mpr good.1)]
  exact good.2

include col sh bl hub step in
/-- **Darts on one face before the cut of a black leaf petal are read on one face after it.** -/
theorem leafRep_sameFace {a c : ℕ} (hac : M.SameFace a c) :
    M'.SameFace ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d a))
        ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d c)) ∧
      M'.SameFace ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d c))
        ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d a)) := by
  obtain ⟨n,hn⟩ := hac
  by_cases ex : ∃ j, M.face^[j] a < M.count ∧ M.face^[j] a ∉ M.vertexErased d
  · obtain ⟨j,hj,gc,_⟩ := cutRep_good ex
    have hbc : M.SameFace c (M.cutRep d a) := by
      by_cases le : n ≤ j
      · exact ⟨j - n,by rw [← hn,← Function.iterate_add_apply,Nat.sub_add_cancel le,hj]⟩
      · have : M.SameFace (M.cutRep d a) c :=
          ⟨n - j,by rw [← hj,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega),hn]⟩
        exact this.symm col gc.1
    obtain ⟨gb,hb⟩ := cutRep_to hbc gc.1 gc.2
    have same : M.black (M.cutRep d c) = M.black (M.cutRep d a) := by
      obtain ⟨k,hk⟩ := hb
      rw [← hk,black_iterate col _ gb.1 k]
    by_cases w : M.black (M.cutRep d a) = false
    · rw [leafRep_of ⟨gc.1,w⟩,leafRep_of ⟨gb.1,same.trans w⟩]
      exact ⟨blackLeaf_cut_sameFace' col sh bl hub step gc.1 gc.2 gb.2 (hb.symm col gb.1),
        blackLeaf_cut_sameFace' col sh bl hub step gb.1 gb.2 gc.2 hb⟩
    · rw [leafRep_of_not fun h => w h.2,leafRep_of_not fun h => w (same.symm.trans h.2)]
      exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
  · have exc : ¬ ∃ j, M.face^[j] c < M.count ∧ M.face^[j] c ∉ M.vertexErased d := fun ⟨j,hj⟩ =>
      ex ⟨j + n,by rw [Function.iterate_add_apply,hn]; exact hj⟩
    have none : ∀ t, (¬ ∃ j, M.face^[j] t < M.count ∧ M.face^[j] t ∉ M.vertexErased d) →
        M.leafRep d t = M.rot (M.face d) := fun t ht => leafRep_of_not fun h => by
      have s := cutRep_survives col sh bl hub h.2
      rw [cutRep_none ht] at h s
      exact ht ⟨0,h.1,s⟩
    rw [none a ex,none c exc]
    exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩

include col sh bl hub step in
/-- A dart on the face of a white surviving dart `c` is read on the face of `c` after the cut. -/
theorem leafRep_anchor {a c : ℕ} (hac : M.SameFace a c) (clt : c < M.count) (cE : c ∉ M.vertexErased d)
    (cw : M.black c = false) :
    M'.SameFace ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d a))
        ((dartCrosswalk M.count (M.vertexErased d)).idxOf c) ∧
      M'.SameFace ((dartCrosswalk M.count (M.vertexErased d)).idxOf c)
        ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d a)) := by
  have := leafRep_sameFace col sh bl hub step hac
  rwa [leafRep_survivor clt cE cw] at this

include col sh bl hub step in
/-- **The anchors of a black dart after the cut of a black leaf petal** (Section 14). A black dart `i` after the
cut reads back to a black dart `o` other than `d` and `e`. A dart on the face of the mate of `o` is read on the face of
the mate of `i`; a dart on the face before `o` in the rotation is read on the face of a dart `w` with `rot w = i`. -/
theorem blackLeaf_cutAnchors {i : ℕ} (hi : i ∈ M'.blackDarts) :
    (dartCrosswalk M.count (M.vertexErased d)).getD i 0 ∈ M.blackDarts ∧
      (dartCrosswalk M.count (M.vertexErased d)).getD i 0 ≠ d ∧
      (dartCrosswalk M.count (M.vertexErased d)).getD i 0 ≠ M.face d ∧
      (∀ x, M.SameFace (M.pair ((dartCrosswalk M.count (M.vertexErased d)).getD i 0)) x →
        M'.SameFace (M'.pair i) ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d x))) ∧
      ∃ w ∈ M'.darts, M'.rot w = i ∧ ∀ x,
        M.SameFace (M.rotBefore ((dartCrosswalk M.count (M.vertexErased d)).getD i 0)) x →
        M'.SameFace w ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d x)) := by
  obtain ⟨ilt,oB,od,oe⟩ := tag2_survivor col sh bl step hi
  unfold srcA at oB od oe
  obtain ⟨ee,elt,eb,-,-,rlt,rb,-,-⟩ := bl.facts col sh
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  set o := S.getD i 0 with ho
  obtain ⟨olt,ob⟩ := (M.mem_blackDarts o).mp oB
  have pdw : M.black (M.pair d) = false := by rw [col.blackPair d bl.lt,bl.black]; rfl
  have polt := col.pairLt o olt
  have pow : M.black (M.pair o) = false := by rw [col.blackPair o olt,ob]; rfl
  have poE : M.pair o ∉ M.vertexErased d := by
    rintro h
    rcases (mem_vertexErased M d _).mp h with e | e | e | e
    · have := col.blackPair o olt; rw [e,ob] at this; exact absurd (this.symm.trans bl.black) (by simp)
    · exact oe (by rw [← col.pairPair o olt,e,← ee])
    · exact od (by rw [← col.pairPair o olt,e,col.pairPair d bl.lt])
    · have h' : o = M.rot d := by rw [← col.pairPair o olt,e,col.pairPair _ rlt]
      rw [h',col.black_rot d bl.lt,bl.black] at ob
      simp at ob
  have back : S.idxOf o = i := step.idxOf_getD (dartCrosswalk_nodup _ _) i ilt
  -- a white surviving dart anchors the darts on its face
  have anchor : ∀ c, c < M.count → c ∉ M.vertexErased d → M.black c = false → ∀ x, M.SameFace c x →
      M'.SameFace (S.idxOf c) (S.idxOf (M.leafRep d x)) := fun c clt cE cw x h =>
    (leafRep_anchor col sh bl hub step (h.symm col clt) clt cE cw).2
  refine ⟨oB,od,oe,fun x h => by rw [step.pair i ilt]; exact anchor _ polt poE pow x h,?_⟩
  obtain ⟨rblt,rbw⟩ := col.rotBefore_white oB
  have rr' := (col.rot_rotBefore o olt).2
  have rbE : M.rotBefore o ∉ M.vertexErased d := by
    rintro h
    rcases (mem_vertexErased M d _).mp h with e | e | e | e
    · rw [e] at rbw; exact absurd (rbw.symm.trans bl.black) (by simp)
    · -- `rotBefore o = rot d` makes `o = rot (rot d) = d`
      have := congrArg M.rot e
      rw [rr',bl.rotRot] at this
      exact od this
    · -- `rotBefore o = pair d` makes `o = rot (pair d) = e`
      have := congrArg M.rot e
      rw [rr',bl.fold,← ee] at this
      exact oe this
    · rw [e,← ee] at rbw; exact absurd (rbw.symm.trans eb) (by simp)
  have k : S.idxOf (M.rotBefore o) < M'.count := by
    rw [step.count]; exact List.idxOf_lt_length_of_mem (mem_dartCrosswalk.mpr ⟨rblt,rbE⟩)
  refine ⟨S.idxOf (M.rotBefore o),List.mem_range.mpr k,?_,fun x h => anchor _ rblt rbE rbw x h⟩
  rw [step.rot _ k,getD_idxOf (mem_dartCrosswalk.mpr ⟨rblt,rbE⟩)]
  show S.idxOf (M.vertexSplice d (M.rot (M.rotBefore o))) = i
  rw [rr',← back]
  congr 1
  have n₁ : o ≠ M.pair d := fun e => by rw [e] at ob; exact absurd (ob.symm.trans pdw) (by simp)
  have n₂ : o ≠ M.pair (M.rot d) := fun e => oe (e.trans ee.symm)
  unfold LiveMap.vertexSplice
  rw [ite_eq_right n₁,ite_eq_right n₂]

end Read

end SymPlGH.Record.Direct
