module

public import SymPlGH.Even.Direct.White.WhiteBigonCutFaces
public import SymPlGH.Even.Direct.BlackBigonCut

/-!
# The white faces after the cut of a black bigon

See Section 14. The cut of a black
bigon at `d` erases its two black darts and their white mates `pair d` and `pair e`, `e = face d`. A white survivor is
followed after the cut by its face successor, or, past an erased mate, by the face successor of the other mate
(`blackCut_face_white`): the white faces of the two mates merge into one (`blackCut_merge`), and every other white face
keeps its darts and their order. Every white dart has a white survivor on its face, read after the cut through
`LiveMap.bigonRep`; darts on one face before the cut lie on one face after it (`blackRep_sameFace`, and for any two
darts `blackRep_anyFace`), and so do darts on the faces of the two mates (`blackRep_merged`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.LiveMap

section BlackCutFaces

variable {M M' : LiveMap} {d : ℕ}

/-- A white dart other than the two erased mates survives the cut of a black bigon. -/
theorem whiteSurvivor_of (col : M.Coloured) (b : M.BlackBigonAt d) {t : ℕ} (tlt : t < M.count)
    (tw : M.black t = false) (t₁ : t ≠ M.pair d) (t₂ : t ≠ M.pair (M.face d)) : WhiteSurvivor M d t := by
  obtain ⟨-,eb,-,-,-,-,-,-,-,-⟩ := b.facts col
  refine ⟨tlt,tw,fun h => ?_⟩
  rcases (M.mem_bigonErased d t).mp h with h | h | h | h
  · rw [h,b.black] at tw; cases tw
  · rw [h,eb] at tw; cases tw
  · exact t₁ h
  · exact t₂ h

/-- The colour of a dart is the colour of its face. -/
theorem black_face_iterate (col : M.Coloured) {a : ℕ} (alt : a < M.count) :
    ∀ n, M.black (M.face^[n] a) = M.black a
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply',col.blackFace _ (col.face_iterate_lt a alt n),black_face_iterate col alt n]

variable (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
include sh

/-- The face successors of the two erased mates survive the cut. -/
theorem blackCut_mates (col : M.Coloured) (b : M.BlackBigonAt d) :
    WhiteSurvivor M d (M.face (M.pair d)) ∧ WhiteSurvivor M d (M.face (M.pair (M.face d))) := by
  obtain ⟨elt,-,-,pd,pe,pdw,pew,-,-,-⟩ := b.facts col
  have fpd : M.face (M.pair d) = M.rot d := by unfold LiveMap.face; rw [col.pairPair d b.lt]
  have fpe : M.face (M.pair (M.face d)) = M.rot (M.face d) := by
    show M.rot (M.pair (M.pair (M.face d))) = M.rot (M.face d)
    rw [col.pairPair _ elt]
  refine ⟨whiteSurvivor_of col b (col.face_lt _ pd) (by rw [col.blackFace _ pd,pdw]) ?_ ?_,
    whiteSurvivor_of col b (col.face_lt _ pe) (by rw [col.blackFace _ pe,pew]) ?_ ?_⟩
  · rw [fpd]; exact shored_rot_pair sh d b.lt
  · simpa using (b.apart 1).1
  · simpa using (b.apart 1).2
  · rw [fpe]; exact shored_rot_pair sh _ elt

/-- The representative of an erased mate is its face successor. -/
theorem bigonRep_mate (col : M.Coloured) (b : M.BlackBigonAt d) {w t : ℕ}
    (ht : t = M.pair d ∨ t = M.pair (M.face d)) : M.bigonRep d w t = M.face t := by
  obtain ⟨m₁,m₂⟩ := blackCut_mates sh col b
  have st : WhiteSurvivor M d (M.face t) := by rcases ht with rfl | rfl <;> assumption
  have nt : ¬ WhiteSurvivor M d t := fun h => h.2.2 (by rcases ht with rfl | rfl <;> simp [LiveMap.bigonErased])
  obtain ⟨j,hj,gj,min⟩ := bigonRep_good (M := M) (d := d) (w := w) (a := t) ⟨1,st⟩
  rcases Nat.lt_trichotomy j 1 with lt | rfl | gt
  · obtain rfl : j = 0 := by omega
    exact absurd (by rw [← hj] at gj; exact gj) nt
  · exact hj.symm
  · exact absurd st (min 1 gt)

variable (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
include step

/-- **A white survivor is followed after the cut by its face successor, or past an erased mate by the face successor of
the other mate** (Lemma 14.9). -/
theorem blackCut_face_white (col : M.Coloured) (b : M.BlackBigonAt d) {o : ℕ} (ho : WhiteSurvivor M d o) :
    WhiteSurvivor M d (M.bigonSplice d (M.face o)) ∧
      M'.face ((dartCrosswalk M.count (M.bigonErased d)).idxOf o) =
        (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonSplice d (M.face o)) := by
  obtain ⟨olt,ow,oE⟩ := ho
  obtain ⟨elt,-,-,-,-,-,-,-,-,ed⟩ := b.facts col
  have hS : o ∈ dartCrosswalk M.count (M.bigonErased d) := mem_dartCrosswalk.mpr ⟨olt,oE⟩
  have hP := pair_mem_dartCrosswalk col (x := d) (y := M.face d) b.lt elt hS
  refine ⟨?_,step.face_idxOf hS hP⟩
  obtain ⟨m₁,m₂⟩ := blackCut_mates sh col b
  have hne : M.pair (M.face d) ≠ M.pair d := fun h => ed (by
    have := congrArg M.pair h
    rwa [col.pairPair _ elt,col.pairPair _ b.lt] at this)
  by_cases h₁ : M.face o = M.pair d
  · rw [h₁]; simpa [LiveMap.bigonSplice] using m₂
  by_cases h₂ : M.face o = M.pair (M.face d)
  · rw [h₂]; simpa [LiveMap.bigonSplice,hne] using m₁
  rw [M.bigonSplice_of_ne d _ h₁ h₂]
  exact whiteSurvivor_of col b (col.face_lt o olt) (by rw [col.blackFace o olt,ow]) h₁ h₂

/-- The cut keeps a stretch of a white face that avoids the two erased mates. -/
theorem blackCut_walk (col : M.Coloured) (b : M.BlackBigonAt d) {t : ℕ} (ht : WhiteSurvivor M d t) :
    ∀ n, (∀ i < n, M.face^[i+1] t ≠ M.pair d ∧ M.face^[i+1] t ≠ M.pair (M.face d)) →
      WhiteSurvivor M d (M.face^[n] t) ∧
        M'.face^[n] ((dartCrosswalk M.count (M.bigonErased d)).idxOf t) =
          (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face^[n] t)
  | 0, _ => ⟨ht,rfl⟩
  | n + 1, h => by
      obtain ⟨g,e⟩ := blackCut_walk col b ht n (fun i hi => h i (by omega))
      obtain ⟨g',e'⟩ := blackCut_face_white sh step col b g
      have hn := h n (by omega)
      rw [Function.iterate_succ_apply'] at hn
      rw [M.bigonSplice_of_ne d _ hn.1 hn.2] at g' e'
      refine ⟨by rw [Function.iterate_succ_apply']; exact g',?_⟩
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',e,e']

/-- **The white faces of the two erased mates merge** (Lemma 14.9): after the cut, the face of the face successor of
`pair d` reaches the face successor of `pair e`. -/
theorem blackCut_merge (col : M.Coloured) (b : M.BlackBigonAt d) :
    M'.SameFace ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d)))
      ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair (M.face d)))) := by
  obtain ⟨-,-,-,pd,-,-,-,-,-,ed⟩ := b.facts col
  obtain ⟨m₁,-⟩ := blackCut_mates sh col b
  obtain ⟨p,pp,per⟩ := col.face_period (M.pair d) pd
  have ex : ∃ j, M.face^[j] (M.face (M.pair d)) = M.pair d := by
    refine ⟨p - 1,?_⟩
    have h : M.face^[p - 1 + 1] (M.pair d) = M.pair d := by rw [Nat.sub_add_cancel pp]; exact per
    rwa [Function.iterate_succ_apply] at h
  have hk := Nat.find_spec ex
  have k0 : Nat.find ex ≠ 0 := by
    intro h
    have h0 : M.face (M.pair d) = M.pair d := by rw [h] at hk; exact hk
    exact m₁.2.2 (by rw [h0]; simp [LiveMap.bigonErased])
  obtain ⟨k,hk'⟩ : ∃ k, Nat.find ex = k + 1 := ⟨Nat.find ex - 1,by omega⟩
  rw [hk'] at hk
  have avoid : ∀ i < k, M.face^[i+1] (M.face (M.pair d)) ≠ M.pair d ∧
      M.face^[i+1] (M.face (M.pair d)) ≠ M.pair (M.face d) := fun i hi =>
    ⟨Nat.find_min ex (by omega),fun h => (b.apart (i+2)).1 (by rw [Function.iterate_succ_apply]; exact h)⟩
  obtain ⟨g,e⟩ := blackCut_walk sh step col b m₁ k avoid
  obtain ⟨-,e'⟩ := blackCut_face_white sh step col b g
  rw [← Function.iterate_succ_apply' M.face k,hk] at e'
  have spl : M.bigonSplice d (M.pair d) = M.face (M.pair (M.face d)) := by simp [LiveMap.bigonSplice]
  rw [spl] at e'
  exact ⟨k + 1,by rw [Function.iterate_succ_apply',e,e']⟩

/-- **A white dart and its face successor are read on one face after the cut.** -/
theorem blackRep_step (col : M.Coloured) (col' : M'.Coloured) (b : M.BlackBigonAt d) {w t : ℕ}
    (tlt : t < M.count) (tw : M.black t = false) :
    M'.SameFace ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w t))
      ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w (M.face t))) := by
  obtain ⟨elt,-,-,-,-,-,-,-,-,ed⟩ := b.facts col
  obtain ⟨m₁,-⟩ := blackCut_mates sh col b
  have idxLt : ∀ x, WhiteSurvivor M d x → (dartCrosswalk M.count (M.bigonErased d)).idxOf x < M'.count :=
    fun x hx => by rw [step.count]; exact List.idxOf_lt_length_of_mem (mem_dartCrosswalk.mpr ⟨hx.1,hx.2.2⟩)
  have merge := blackCut_merge sh step col b
  have mergeBack := merge.symm col' (idxLt _ m₁)
  have hne : M.pair (M.face d) ≠ M.pair d := fun h => ed (by
    have := congrArg M.pair h
    rwa [col.pairPair _ elt,col.pairPair _ b.lt] at this)
  by_cases ht : WhiteSurvivor M d t
  · rw [bigonRep_self ht]
    obtain ⟨g,e⟩ := blackCut_face_white sh step col b ht
    by_cases h₁ : M.face t = M.pair d
    · have spl : M.bigonSplice d (M.pair d) = M.face (M.pair (M.face d)) := by simp [LiveMap.bigonSplice]
      rw [h₁,spl] at e
      rw [h₁,bigonRep_mate sh col b (Or.inl rfl)]
      exact LiveMap.SameFace.trans ⟨1,e⟩ mergeBack
    by_cases h₂ : M.face t = M.pair (M.face d)
    · have spl : M.bigonSplice d (M.pair (M.face d)) = M.face (M.pair d) := by simp [LiveMap.bigonSplice,hne]
      rw [h₂,spl] at e
      rw [h₂,bigonRep_mate sh col b (Or.inr rfl)]
      exact LiveMap.SameFace.trans ⟨1,e⟩ merge
    · rw [M.bigonSplice_of_ne d _ h₁ h₂] at e g
      rw [bigonRep_self g]
      exact ⟨1,e⟩
  · have hm : t = M.pair d ∨ t = M.pair (M.face d) := by
      by_contra hn
      exact ht (whiteSurvivor_of col b tlt tw (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h)))
    rw [bigonRep_mate sh col b hm]
    have st : WhiteSurvivor M d (M.face t) := by
      obtain ⟨m₁,m₂⟩ := blackCut_mates sh col b
      rcases hm with rfl | rfl <;> assumption
    rw [bigonRep_self st]
    exact M'.sameFace_refl _

/-- **Darts on one white face before the cut are read on one face after it** (Lemma 14.9). -/
theorem blackRep_sameFace (col : M.Coloured) (col' : M'.Coloured) (b : M.BlackBigonAt d) {w a : ℕ}
    (alt : a < M.count) (aw : M.black a = false) :
    ∀ n, M'.SameFace ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a))
      ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w (M.face^[n] a)))
  | 0 => M'.sameFace_refl _
  | n + 1 => by
      refine (blackRep_sameFace col col' b alt aw n).trans ?_
      rw [Function.iterate_succ_apply']
      exact blackRep_step sh step col col' b (col.face_iterate_lt a alt n)
        (by rw [black_face_iterate col alt n]; exact aw)

/-- **Darts on one face before the cut are read on one face after it, both ways** (Lemma 14.9), for any two darts: past
the first white survivor of the face of `a` the faces are those of a white dart. -/
theorem blackRep_anyFace (col : M.Coloured) (col' : M'.Coloured) (b : M.BlackBigonAt d) {w a a' : ℕ}
    (h : M.SameFace a a') :
    M'.SameFace ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a))
        ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a')) ∧
      M'.SameFace ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a'))
        ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a)) := by
  have idxLt : ∀ t, WhiteSurvivor M d t → (dartCrosswalk M.count (M.bigonErased d)).idxOf t < M'.count := fun t ht => by
    rw [step.count]; exact List.idxOf_lt_length_of_mem (mem_dartCrosswalk.mpr ⟨ht.1,ht.2.2⟩)
  obtain ⟨n,hn⟩ := h
  by_cases ex : ∃ j, WhiteSurvivor M d (M.face^[j] a)
  · obtain ⟨j,hj,gj,min⟩ := bigonRep_good (w := w) ex
    by_cases le : n ≤ j
    · -- the first white survivor of `a'` is that of `a`
      have ex' : ∃ i, WhiteSurvivor M d (M.face^[i] a') :=
        ⟨j - n,by rw [← hn,← Function.iterate_add_apply,Nat.sub_add_cancel le,hj]; exact gj⟩
      obtain ⟨j',hj',gj',min'⟩ := bigonRep_good (w := w) ex'
      have eq : M.bigonRep d w a' = M.bigonRep d w a := by
        rcases Nat.lt_trichotomy j' (j - n) with lt | rfl | gt
        · exfalso
          refine min (j' + n) (by omega) ?_
          rw [Function.iterate_add_apply,hn,hj']; exact gj'
        · rw [← hj',← hn,← Function.iterate_add_apply,Nat.sub_add_cancel le,hj]
        · exfalso
          refine min' (j - n) gt ?_
          rw [← hn,← Function.iterate_add_apply,Nat.sub_add_cancel le,hj]; exact gj
      rw [eq]
      exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
    · -- `a'` lies on the white face of the representative of `a`
      have ha' : M.face^[n - j] (M.bigonRep d w a) = a' := by
        rw [← hj,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega),hn]
      have one := blackRep_sameFace sh step col col' b (w := w) gj.1 gj.2.1 (n - j)
      rw [bigonRep_self gj,ha'] at one
      exact ⟨one,one.symm col' (idxLt _ gj)⟩
  · have ex' : ¬ ∃ i, WhiteSurvivor M d (M.face^[i] a') := fun ⟨i,hi⟩ =>
      ex ⟨i + n,by rw [Function.iterate_add_apply,hn]; exact hi⟩
    rw [bigonRep_none ex,bigonRep_none ex']
    exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩

omit sh in
/-- **A white dart is read after the cut at a white dart of the map after the cut.** -/
theorem blackRep_white {w : ℕ} (hw : WhiteSurvivor M d w) (a : ℕ) :
    (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a) ∈ M'.darts ∧
      M'.black ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a)) = false := by
  have g := bigonRep_survivor (a := a) hw
  have mem : M.bigonRep d w a ∈ dartCrosswalk M.count (M.bigonErased d) := mem_dartCrosswalk.mpr ⟨g.1,g.2.2⟩
  have lt : (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a) < M'.count := by
    rw [step.count]; exact List.idxOf_lt_length_of_mem mem
  refine ⟨List.mem_range.mpr lt,?_⟩
  rw [step.black _ lt,getD_idxOf mem]
  exact g.2.1

/-- **The darts on the faces of the two erased mates are read on one face after the cut** (Lemma 14.9): the face of the
face successor of `pair d`. -/
theorem blackRep_merged (col : M.Coloured) (col' : M'.Coloured) (b : M.BlackBigonAt d) {w a : ℕ}
    (ha : M.SameFace (M.pair d) a ∨ M.SameFace (M.pair (M.face d)) a) :
    M'.SameFace ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d)))
        ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a)) ∧
      M'.SameFace ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a))
        ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d))) := by
  obtain ⟨elt,-,-,pd,pe,pdw,pew,-,-,-⟩ := b.facts col
  obtain ⟨m₁,-⟩ := blackCut_mates sh col b
  have mem₁ : M.face (M.pair d) ∈ dartCrosswalk M.count (M.bigonErased d) := mem_dartCrosswalk.mpr ⟨m₁.1,m₁.2.2⟩
  have lt₁ : (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d)) < M'.count := by
    rw [step.count]; exact List.idxOf_lt_length_of_mem mem₁
  have fwd : M'.SameFace ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face (M.pair d)))
      ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a)) := by
    rcases ha with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · have h := blackRep_sameFace sh step col col' b (w := w) pd pdw n
      rwa [bigonRep_mate sh col b (Or.inl rfl)] at h
    · have h := blackRep_sameFace sh step col col' b (w := w) pe pew n
      rw [bigonRep_mate sh col b (Or.inr rfl)] at h
      exact (blackCut_merge sh step col b).trans h
  exact ⟨fwd,fwd.symm col' lt₁⟩

end BlackCutFaces

end SymPlGH.Record.Direct
