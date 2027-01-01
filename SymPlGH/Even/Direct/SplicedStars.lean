module

public import SymPlGH.Even.Direct.Cut.CutDarts
public import SymPlGH.Even.Direct.LiveBigon

/-!
# The live map after a cut that splices stars

Lemma 14.9 and Theorem 14.10 and the black leaf petal of Lemma 14.9 (Section 14), Theorem 42.1
(Section 14). The cut of a bigon and the cut of a leaf petal erase two darts and their mates, and at every
vertex the erased darts are consecutive in the star: the rotation after the cut sends a surviving dart to the first
surviving dart after it in its star (`LiveMap.SkipsErased`). After such a cut two surviving darts lie at one vertex
exactly when they lay at one vertex before (`skip_cut_vertex`), and the vertex representatives after the cut, read back
through a surviving dart, are the vertex representatives before it that keep a surviving dart, each once
(`skip_cut_reps`). The bigon splice (`bigonSplice_skips`) and the vertex splice at a fold of the star
(`vertexSplice_skips`) are such cuts.

A cut step that keeps the pairing reads the face successor of a surviving dart whose mate survives through the rotation
target of the mate (`LiveMap.CutStep.face_idxOf`); the mate of a survivor of a cut erasing two darts and their mates
survives (`pair_mem_dartCrosswalk`), and the black survivors are the black darts other than the black erased darts
(`dartCrosswalk_filter_black`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.LiveMap

/-- **The rotation after a cut passes over the erased darts**: the rotation target of a surviving dart is the first
surviving dart after it in its star. -/
def LiveMap.SkipsErased (M : LiveMap) (S : List ℕ) (φ : ℕ → ℕ) : Prop :=
  ∀ t ∈ S, ∃ k, 0 < k ∧ φ t = M.rot^[k] t ∧ ∀ j, 0 < j → j < k → M.rot^[j] t ∉ S

/-- The rotation target of a surviving dart survives. -/
theorem LiveMap.CutStep.rot_mem {M M' : LiveMap} (col' : M'.Coloured) {S : List ℕ} {φ pt : ℕ → ℕ}
    (step : M.CutStep M' S φ pt) {t : ℕ} (ht : t ∈ S) : φ t ∈ S := by
  have lt : S.idxOf t < M'.count := by rw [step.count]; exact List.idxOf_lt_length_of_mem ht
  have := col'.rotLt _ lt
  rw [step.rot _ lt,getD_idxOf ht,step.count] at this
  exact List.idxOf_lt_length_iff.mp this

/-- Two surviving darts lie at one vertex after a cut step exactly when an iterate of the rotation target sends the
first to the second. -/
theorem LiveMap.CutStep.vertex_iff_iterate {M M' : LiveMap} (col' : M'.Coloured) {S : List ℕ} {φ pt : ℕ → ℕ}
    (step : M.CutStep M' S φ pt) {t t' : ℕ} (ht : t ∈ S) (ht' : t' ∈ S) :
    M'.vertex (S.idxOf t) = M'.vertex (S.idxOf t') ↔ ∃ n, φ^[n] t = t' := by
  have idxLt : ∀ u ∈ S, S.idxOf u < M'.count := fun u hu => by
    rw [step.count]; exact List.idxOf_lt_length_of_mem hu
  have iter : ∀ n, ∀ u ∈ S, φ^[n] u ∈ S ∧ M'.rot^[n] (S.idxOf u) = S.idxOf (φ^[n] u) := by
    intro n
    induction n with
    | zero => intro u hu; exact ⟨hu,rfl⟩
    | succ n ih =>
        intro u hu
        obtain ⟨m,eq⟩ := ih u hu
        refine ⟨by rw [Function.iterate_succ_apply']; exact step.rot_mem col' m,?_⟩
        rw [Function.iterate_succ_apply',eq,step.rot _ (idxLt _ m),getD_idxOf m,Function.iterate_succ_apply']
  rw [col'.vertex_eq_iff _ _ (idxLt t ht) (idxLt t' ht')]
  constructor
  · rintro ⟨n,hn⟩
    rw [(iter n t ht).2] at hn
    exact ⟨n,by rw [← getD_idxOf (iter n t ht).1,hn,getD_idxOf ht']⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by rw [(iter n t ht).2,hn]⟩

/-- **The vertices after a cut that splices stars**: when the rotation after the cut passes over the erased darts, two
surviving darts lie at one vertex of the live map after the cut exactly when they lay at one vertex before. -/
theorem skip_cut_vertex {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured) {S : List ℕ} {φ pt : ℕ → ℕ}
    (step : M.CutStep M' S φ pt) (lt : ∀ t ∈ S, t < M.count) (sk : M.SkipsErased S φ) {o o' : ℕ} (ho : o ∈ S)
    (ho' : o' ∈ S) :
    M'.vertex (S.idxOf o) = M'.vertex (S.idxOf o') ↔ M.vertex o = M.vertex o' := by
  rw [step.vertex_iff_iterate col' ho ho',col.vertex_eq_iff _ _ (lt o ho) (lt o' ho')]
  constructor
  · -- an iterate of the rotation target is an iterate of the rotation
    have orbit : ∀ n, ∀ t ∈ S, ∃ m, φ^[n] t = M.rot^[m] t := by
      intro n
      induction n with
      | zero => intro t _; exact ⟨0,rfl⟩
      | succ n ih =>
          intro t ht
          obtain ⟨k,-,hk,-⟩ := sk t ht
          obtain ⟨m,hm⟩ := ih (φ t) (step.rot_mem col' ht)
          exact ⟨m + k,by rw [Function.iterate_succ_apply,hm,hk,Function.iterate_add_apply]⟩
    rintro ⟨n,rfl⟩
    obtain ⟨m,hm⟩ := orbit n o ho
    exact ⟨m,hm.symm⟩
  · -- the rotation reaches a surviving dart through the first surviving darts after each other
    have reach : ∀ n, ∀ t ∈ S, M.rot^[n] t ∈ S → ∃ m, φ^[m] t = M.rot^[n] t := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
          intro t ht hn
          rcases Nat.eq_zero_or_pos n with rfl | npos
          · exact ⟨0,rfl⟩
          obtain ⟨k,kpos,hk,hmid⟩ := sk t ht
          have kn : k ≤ n := by
            by_contra h
            exact hmid n npos (by omega) hn
          have eq : M.rot^[n] t = M.rot^[n - k] (φ t) := by
            rw [hk,← Function.iterate_add_apply,Nat.sub_add_cancel kn]
          obtain ⟨m,hm⟩ := ih (n - k) (by omega) (φ t) (step.rot_mem col' ht) (by rw [← eq]; exact hn)
          exact ⟨m + 1,by rw [Function.iterate_succ_apply,hm,← eq]⟩
    rintro ⟨n,hn⟩
    obtain ⟨m,hm⟩ := reach n o ho (by rw [hn]; exact ho')
    exact ⟨m,by rw [hm,hn]⟩

/-- **The vertices after a cut that splices stars, listed**: read through a surviving dart, the vertex representatives
after the cut are the vertex representatives before it that keep a surviving dart (selected by `keep`), each once. -/
theorem skip_cut_reps {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured) {S : List ℕ} {φ pt : ℕ → ℕ}
    (step : M.CutStep M' S φ pt) (lt : ∀ t ∈ S, t < M.count) (nd : S.Nodup) (sk : M.SkipsErased S φ)
    (keep : ℕ → Bool) (hkeep : ∀ c ∈ M.vertexReps, keep c = true ↔ ∃ t ∈ S, M.vertex t = c) :
    (M'.vertexReps.map fun v' => M.vertex (S.getD v' 0)).Perm (M.vertexReps.filter keep) := by
  have repsLt : ∀ v ∈ M'.vertexReps, v < M'.count ∧ M'.vertex v = v := by
    intro v hv
    simp only [LiveMap.vertexReps,LiveMap.darts,List.mem_filter,List.mem_range,decide_eq_true_eq] at hv
    exact hv
  have σS : ∀ v, v < M'.count → S.getD v 0 ∈ S := fun v hv => step.getD_mem v hv
  have back : ∀ v, v < M'.count → S.idxOf (S.getD v 0) = v := fun v hv => step.idxOf_getD nd v hv
  refine (List.perm_ext_iff_of_nodup ?_ (M.vertexReps_nodup.filter _)).mpr fun c => ?_
  · refine List.Nodup.map_on (fun v₁ h₁ v₂ h₂ eq => ?_) M'.vertexReps_nodup
    obtain ⟨l₁,r₁⟩ := repsLt v₁ h₁
    obtain ⟨l₂,r₂⟩ := repsLt v₂ h₂
    have := (skip_cut_vertex col col' step lt sk (σS v₁ l₁) (σS v₂ l₂)).mpr eq
    rw [back v₁ l₁,back v₂ l₂,r₁,r₂] at this
    exact this
  · rw [List.mem_filter]
    constructor
    · intro hc
      obtain ⟨v',hv',rfl⟩ := List.mem_map.mp hc
      have oS := σS v' (repsLt v' hv').1
      have mem := col.vertex_mem_reps _ (lt _ oS)
      exact ⟨mem,(hkeep _ mem).mpr ⟨_,oS,rfl⟩⟩
    · rintro ⟨hc,hk⟩
      obtain ⟨o,oS,hoc⟩ := (hkeep c hc).mp hk
      have il := List.idxOf_lt_length_of_mem oS
      rw [← step.count] at il
      set v' := M'.vertex (S.idxOf o)
      have vl : v' < M'.count := col'.vertex_lt _ il
      refine List.mem_map.mpr ⟨v',col'.vertex_mem_reps _ il,?_⟩
      rw [← hoc]
      refine (skip_cut_vertex col col' step lt sk (σS v' vl) oS).mp ?_
      rw [back v' vl]
      exact col'.vertex_vertex _ il

/-- **The face successor after a cut step that keeps the pairing**: at a surviving dart whose mate survives, it is the
rotation target of the mate. -/
theorem LiveMap.CutStep.face_idxOf {M M' : LiveMap} {S : List ℕ} {φ : ℕ → ℕ} (step : M.CutStep M' S φ M.pair) {o : ℕ}
    (ho : o ∈ S) (hp : M.pair o ∈ S) : M'.face (S.idxOf o) = S.idxOf (φ (M.pair o)) := by
  have klt : S.idxOf o < M'.count := by rw [step.count]; exact List.idxOf_lt_length_of_mem ho
  have qlt : S.idxOf (M.pair o) < M'.count := by rw [step.count]; exact List.idxOf_lt_length_of_mem hp
  unfold LiveMap.face
  rw [step.pair _ klt,getD_idxOf ho,step.rot _ qlt,getD_idxOf hp]

/-- The mate of a survivor of a cut erasing two darts and their mates survives. -/
theorem pair_mem_dartCrosswalk {M : LiveMap} (col : M.Coloured) {x y o : ℕ} (hx : x < M.count) (hy : y < M.count)
    (ho : o ∈ dartCrosswalk M.count [x,y,M.pair x,M.pair y]) :
    M.pair o ∈ dartCrosswalk M.count [x,y,M.pair x,M.pair y] := by
  obtain ⟨olt,oe⟩ := mem_dartCrosswalk.mp ho
  refine mem_dartCrosswalk.mpr ⟨col.pairLt o olt,fun eq => oe ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at eq ⊢
  rcases eq with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl (by rw [← h,col.pairPair o olt])))
  · exact Or.inr (Or.inr (Or.inr (by rw [← h,col.pairPair o olt])))
  · exact Or.inl (by rw [← col.pairPair o olt,h,col.pairPair x hx])
  · exact Or.inr (Or.inl (by rw [← col.pairPair o olt,h,col.pairPair y hy]))

/-- **The black survivors of a cut**: when a black dart is erased exactly when it is one of the darts `B`, the black
survivors are the black darts outside `B`. -/
theorem dartCrosswalk_filter_black {M : LiveMap} {E B : List ℕ}
    (key : ∀ i < M.count, M.black i = true → (i ∈ E ↔ i ∈ B)) :
    (dartCrosswalk M.count E).filter (fun o => M.black o) = M.blackDarts.filter fun i => decide (i ∉ B) := by
  unfold dartCrosswalk LiveMap.blackDarts LiveMap.darts
  rw [List.filter_filter,List.filter_filter]
  refine List.filter_congr fun i hi => ?_
  by_cases bi : M.black i = true
  · simp only [key i (List.mem_range.mp hi) bi,bi,Bool.true_and,Bool.and_true]
  · simp [bi]

/-- **The bigon splice passes over the erased darts** (Lemma 14.9 and Theorem 14.10): at a bigon
(`face (face d) = d`) the
erased darts `pair d`, `face d` are consecutive in the star of `pair d`, and `pair (face d)`, `d` in the star of
`pair (face d)`; the rotation after the cut passes over them. -/
theorem bigonSplice_skips {M : LiveMap} (col : M.Coloured) {d : ℕ} (hd : d < M.count) (two : M.face (M.face d) = d) :
    M.SkipsErased (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) := by
  intro t _
  have elt : M.face d < M.count := col.rotLt _ (col.pairLt d hd)
  have erased : ∀ u ∈ M.bigonErased d, u ∉ dartCrosswalk M.count (M.bigonErased d) := fun u hu hS =>
    (mem_dartCrosswalk.mp hS).2 hu
  by_cases e₁ : M.rot t = M.pair d
  · refine ⟨3,by omega,?_,fun j j0 j3 => ?_⟩
    · show M.bigonSplice d (M.rot t) = M.rot (M.rot (M.rot t))
      rw [e₁]
      have spl : M.bigonSplice d (M.pair d) = M.face (M.pair (M.face d)) := by simp [LiveMap.bigonSplice]
      rw [spl]
      show M.rot (M.pair (M.pair (M.face d))) = M.rot (M.face d)
      rw [col.pairPair _ elt]
    · rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · show M.rot t ∉ _
        rw [e₁]
        exact erased _ (by simp [LiveMap.bigonErased])
      · show M.rot (M.rot t) ∉ _
        rw [e₁]
        exact erased _ (by show M.face d ∈ M.bigonErased d; simp [LiveMap.bigonErased])
  · by_cases e₂ : M.rot t = M.pair (M.face d)
    · have ne : M.pair (M.face d) ≠ M.pair d := fun h => e₁ (e₂.trans h)
      refine ⟨3,by omega,?_,fun j j0 j3 => ?_⟩
      · show M.bigonSplice d (M.rot t) = M.rot (M.rot (M.rot t))
        rw [e₂]
        have spl : M.bigonSplice d (M.pair (M.face d)) = M.face (M.pair d) := by simp [LiveMap.bigonSplice,ne]
        rw [spl]
        show M.rot (M.pair (M.pair d)) = M.rot (M.face (M.face d))
        rw [col.pairPair _ hd,two]
      · rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
        · show M.rot t ∉ _
          rw [e₂]
          exact erased _ (by simp [LiveMap.bigonErased])
        · show M.rot (M.rot t) ∉ _
          rw [e₂]
          exact erased _ (by show M.face (M.face d) ∈ M.bigonErased d; rw [two]; simp [LiveMap.bigonErased])
    · refine ⟨1,by omega,?_,fun j j0 j1 => absurd j1 (by omega)⟩
      show M.bigonSplice d (M.rot t) = M.rot t
      simp [LiveMap.bigonSplice,e₁,e₂]

/-- **The vertex splice at a fold passes over the erased darts** (Lemma 14.9, the black leaf petal): when
`rot (pair d) = pair (rot d)` the erased darts `pair d`, `pair (rot d)` are consecutive in their star, and the rotation
after the cut passes over them. -/
theorem vertexSplice_skips {M : LiveMap} (col : M.Coloured) {d : ℕ} (hd : d < M.count)
    (fold : M.rot (M.pair d) = M.pair (M.rot d)) :
    M.SkipsErased (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) := by
  intro t ht
  have tlt := (mem_dartCrosswalk.mp ht).1
  have alt := col.pairLt d hd
  have erased : ∀ u ∈ M.vertexErased d, u ∉ dartCrosswalk M.count (M.vertexErased d) := fun u hu hS =>
    (mem_dartCrosswalk.mp hS).2 hu
  by_cases e₁ : M.rot t = M.pair d
  · refine ⟨3,by omega,?_,fun j j0 j3 => ?_⟩
    · show M.vertexSplice d (M.rot t) = M.rot (M.rot (M.rot t))
      rw [e₁,fold]
      simp [LiveMap.vertexSplice]
    · rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · show M.rot t ∉ _
        rw [e₁]
        exact erased _ (by simp [LiveMap.vertexErased])
      · show M.rot (M.rot t) ∉ _
        rw [e₁,fold]
        exact erased _ (by simp [LiveMap.vertexErased])
  · by_cases e₂ : M.rot t = M.pair (M.rot d)
    · exfalso
      have tp : t = M.pair d := col.rotInj _ tlt _ alt (by rw [e₂,fold])
      exact erased t (by rw [tp]; simp [LiveMap.vertexErased]) ht
    · refine ⟨1,by omega,?_,fun j j0 j1 => absurd j1 (by omega)⟩
      show M.vertexSplice d (M.rot t) = M.rot t
      simp [LiveMap.vertexSplice,e₁,e₂]

end SymPlGH.Record.Direct
