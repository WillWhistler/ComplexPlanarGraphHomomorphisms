module

public import SymPlGH.Even.Direct.White.WhitePetalStateEvents

/-!
# The faces after the cut of a white petal

See Section 14. The cut of a white leaf petal erases the petal, the white
face `{d, pair (rot d)}`, and keeps every other white face with its order: a white dart off the petal survives
(`whitePetal_white_survives`) with its face successor, so two white darts on one face off the petal lie on one face
after the cut (`whitePetal_cut_sameFace`). The face assignment after the move (`tag4FaceAfter`) reads a ribbon through
the assignment of the bundled front before the cut (`tag4Face`) when that is a white dart off the petal, and puts every
other ribbon, among them those on the petal and the born wire, on the face before `pair d` (`tag4Dart`). So every
ribbon lies on a white dart after the cut (`tag4FaceAfter_dart`), the ports of a node on one face off the born wire stay
on one face (`tag4FaceAfter_ports`), and a ribbon on the face of the mate of a black dart, or on the face before it,
keeps that relation after the cut (`tag4FaceAfter_pair`, `tag4FaceAfter_rot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

section Cut

variable {M M' : LiveMap}

/-- **A white dart off the petal survives the cut.** -/
theorem whitePetal_white_survives (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d) {x : ℕ} (hx : x < M.count) (xw : M.black x = false) (x₁ : x ≠ d)
    (x₂ : x ≠ M.pair (M.rot d)) : x ∈ dartCrosswalk M.count (M.vertexErased d) := by
  obtain ⟨-,-,-,ab,dvb,-,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col sh
  refine mem_dartCrosswalk.mpr ⟨hx,fun h => ?_⟩
  rcases (mem_vertexErased M d x).mp h with e | e | e | e
  · exact x₁ e
  · rw [e,dvb] at xw; cases xw
  · rw [e,ab] at xw; cases xw
  · exact x₂ e

/-- **Two white darts on one face off the petal lie on one face after the cut** (Lemma 14.11): the face of a white dart
off the petal keeps its darts and their order. -/
theorem whitePetal_cut_sameFace (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {x y : ℕ} (hx : x < M.count) (xw : M.black x = false) (x₁ : x ≠ d) (x₂ : x ≠ M.pair (M.rot d))
    (h : M.SameFace x y) :
    y < M.count ∧ M.black y = false ∧ y ≠ d ∧ y ≠ M.pair (M.rot d) ∧
      M'.SameFace ((dartCrosswalk M.count (M.vertexErased d)).idxOf x)
        ((dartCrosswalk M.count (M.vertexErased d)).idxOf y) := by
  obtain ⟨-,dvlt,-,ab,-,-,-,-,-,faceD,faceP,-,-,-,-,-,-⟩ := w.facts col sh
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => exact ⟨hx,xw,x₁,x₂,M'.sameFace_refl _⟩
  | succ n ih =>
    obtain ⟨tl,tw,t₁,t₂,⟨k,hk⟩⟩ := ih
    rw [Function.iterate_succ_apply']
    have tS := whitePetal_white_survives col sh w tl tw t₁ t₂
    have flt : M.face (M.face^[n] x) < M.count := Coloured.face_lt col _ tl
    have fw : M.black (M.face (M.face^[n] x)) = false := by rw [col.blackFace _ tl,tw]
    have f₁ : M.face (M.face^[n] x) ≠ d := fun e =>
      t₂ (col.faceInj _ _ tl (col.pairLt _ dvlt) (e.trans faceP.symm))
    have f₂ : M.face (M.face^[n] x) ≠ M.pair (M.rot d) := fun e =>
      t₁ (col.faceInj _ _ tl w.lt (e.trans faceD.symm))
    refine ⟨flt,fw,f₁,f₂,k + 1,?_⟩
    rw [Function.iterate_succ_apply',hk,step.face_idxOf tS (pair_mem_dartCrosswalk col w.lt dvlt tS)]
    have n₁ : M.face (M.face^[n] x) ≠ M.pair d := fun e => by rw [e,ab] at fw; cases fw
    have spl : M.vertexSplice d (M.rot (M.pair (M.face^[n] x))) = M.face (M.face^[n] x) := by
      show M.vertexSplice d (M.face (M.face^[n] x)) = M.face (M.face^[n] x)
      unfold LiveMap.vertexSplice
      simp only [n₁,f₂,↓reduceIte]
    rw [spl]

/-- **A ribbon on the petal stays on the petal**: the petal is a face. -/
theorem whitePetal_sameFace_petal (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d) {x y : ℕ} (hx : x = d ∨ x = M.pair (M.rot d)) (h : M.SameFace x y) :
    y = d ∨ y = M.pair (M.rot d) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,faceD,-,-,-,-,-,-,-⟩ := w.facts col sh
  rcases hx with rfl | rfl
  · exact w.sameFace_petal col sh h
  · exact w.sameFace_petal col sh ((show M.SameFace d (M.pair (M.rot d)) from ⟨1,faceD⟩).trans h)

/-- The dart before `pair d` at the hub survives the cut: a white dart off the petal. -/
theorem whitePetal_rotBefore_survives (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d) :
    M.rotBefore (M.pair d) < M.count ∧ M.black (M.rotBefore (M.pair d)) = false ∧ M.rotBefore (M.pair d) ≠ d ∧
      M.rotBefore (M.pair d) ≠ M.pair (M.rot d) := by
  obtain ⟨alt,dvlt,-,ab,-,-,-,bEq,-,-,-,-,vdv,-,va,-,-⟩ := w.facts col sh
  have aB : M.pair d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨alt,ab⟩
  obtain ⟨lt,wt⟩ := col.rotBefore_white aB
  obtain ⟨-,r⟩ := col.rot_rotBefore _ alt
  refine ⟨lt,wt,fun e => ?_,fun e => ?_⟩
  · rw [e] at r
    exact va (by rw [← r,vdv])
  · rw [e,← w.fold] at r
    exact hub (bEq.trans r)

end Cut

namespace ReplayTable

/-- The dart of a ribbon after the move of a white petal, read before the cut: its face in the bundled front when that
is a white dart off the petal and the ribbon is not the born wire, else the dart before `pair d`. -/
def tag4Dart (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (rf : ℕ → ℕ) (ds : List ℕ) (e : ℕ) : ℕ :=
  if e ≠ sweepName base 6 0 ∧ tag4Face M hostIn legs root stem fringe d base rf ds e < M.count ∧
      M.black (tag4Face M hostIn legs root stem fringe d base rf ds e) = false ∧
      tag4Face M hostIn legs root stem fringe d base rf ds e ≠ d ∧
      tag4Face M hostIn legs root stem fringe d base rf ds e ≠ M.pair (M.rot d)
    then tag4Face M hostIn legs root stem fringe d base rf ds e else M.rotBefore (M.pair d)

/-- **The face assignment after the move of a white petal** (for Lemma 14.13). -/
def tag4FaceAfter (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (rf : ℕ → ℕ) (ds : List ℕ) (e : ℕ) : ℕ :=
  (dartCrosswalk M.count (M.vertexErased d)).idxOf (tag4Dart M hostIn legs root stem fringe d base rf ds e)

section Faces

variable {M M' : LiveMap} (col : M.Coloured)
  (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
  (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
  (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (base : ℕ) (rf : ℕ → ℕ) (ds : List ℕ)

include col sh w hub in
/-- The dart of a ribbon after the move is a white dart off the petal. -/
theorem tag4Dart_white (e : ℕ) :
    tag4Dart M hostIn legs root stem fringe d base rf ds e < M.count ∧
      M.black (tag4Dart M hostIn legs root stem fringe d base rf ds e) = false ∧
      tag4Dart M hostIn legs root stem fringe d base rf ds e ≠ d ∧
      tag4Dart M hostIn legs root stem fringe d base rf ds e ≠ M.pair (M.rot d) := by
  unfold tag4Dart
  split_ifs with h
  · exact h.2
  · exact whitePetal_rotBefore_survives col sh w hub

/-- The tag-4 dart of a name whose face is a black dart is that face. -/
theorem tag4Dart_of_face {e : ℕ} (h₆ : e ≠ sweepName base 6 0)
    (h : tag4Face M hostIn legs root stem fringe d base rf ds e < M.count ∧
      M.black (tag4Face M hostIn legs root stem fringe d base rf ds e) = false ∧
      tag4Face M hostIn legs root stem fringe d base rf ds e ≠ d ∧
      tag4Face M hostIn legs root stem fringe d base rf ds e ≠ M.pair (M.rot d)) :
    tag4Dart M hostIn legs root stem fringe d base rf ds e =
      tag4Face M hostIn legs root stem fringe d base rf ds e := by
  unfold tag4Dart
  rw [ite_eq_left ⟨h₆,h⟩]

/-- The tag-4 dart of a name whose face is not a black dart is the dart rotated before the pair of
    `d`. -/
theorem tag4Dart_of_not {e : ℕ}
    (h : ¬(tag4Face M hostIn legs root stem fringe d base rf ds e < M.count ∧
      M.black (tag4Face M hostIn legs root stem fringe d base rf ds e) = false ∧
      tag4Face M hostIn legs root stem fringe d base rf ds e ≠ d ∧
      tag4Face M hostIn legs root stem fringe d base rf ds e ≠ M.pair (M.rot d))) :
    tag4Dart M hostIn legs root stem fringe d base rf ds e = M.rotBefore (M.pair d) := by
  unfold tag4Dart
  rw [ite_eq_right fun h' => h h'.2]

/-- The tag-4 dart of the born wire is the dart before the pair of `d`. -/
theorem tag4Dart_born :
    tag4Dart M hostIn legs root stem fringe d base rf ds (sweepName base 6 0) = M.rotBefore (M.pair d) := by
  unfold tag4Dart
  rw [ite_eq_right fun h' => h'.1 rfl]

include col sh w hub in
/-- **Every ribbon lies on a white dart after the cut** (for Lemma 14.13). -/
theorem tag4FaceAfter_dart
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (e : ℕ) :
    tag4FaceAfter M hostIn legs root stem fringe d base rf ds e ∈ M'.darts ∧
      M'.black (tag4FaceAfter M hostIn legs root stem fringe d base rf ds e) = false := by
  obtain ⟨lt,wt,n₁,n₂⟩ := tag4Dart_white col sh w hub hostIn legs root stem fringe base rf ds e
  have S := whitePetal_white_survives col sh w lt wt n₁ n₂
  have klt : tag4FaceAfter M hostIn legs root stem fringe d base rf ds e < M'.count := by
    rw [step.count]; exact List.idxOf_lt_length_of_mem S
  refine ⟨List.mem_range.mpr klt,?_⟩
  rw [step.black _ klt]
  unfold tag4FaceAfter
  rw [getD_idxOf S]
  exact wt

include col sh w in
/-- **The ports of a node on one face before the cut lie on one face after it** (Section 14): unless the node
reads the born wire. -/
theorem tag4FaceAfter_ports
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {v : MacroVertex} (h₆ : ∀ p ∈ v.2, p.1 ≠ sweepName base 6 0)
    (hv : ∀ p ∈ v.2, ∀ p' ∈ v.2, M.SameFace (tag4Face M hostIn legs root stem fringe d base rf ds p.1)
      (tag4Face M hostIn legs root stem fringe d base rf ds p'.1)) :
    ∀ p ∈ v.2, ∀ p' ∈ v.2, M'.SameFace (tag4FaceAfter M hostIn legs root stem fringe d base rf ds p.1)
      (tag4FaceAfter M hostIn legs root stem fringe d base rf ds p'.1) := by
  intro p hp p' hp'
  set G := tag4Face M hostIn legs root stem fringe d base rf ds with hG
  unfold tag4FaceAfter
  by_cases hx : G p.1 < M.count ∧ M.black (G p.1) = false ∧ G p.1 ≠ d ∧ G p.1 ≠ M.pair (M.rot d)
  · obtain ⟨lt',wt',n₁',n₂',S⟩ := whitePetal_cut_sameFace col sh w step hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 (hv p hp p' hp')
    rw [tag4Dart_of_face hostIn legs root stem fringe base rf ds (h₆ p hp) hx,
      tag4Dart_of_face hostIn legs root stem fringe base rf ds (h₆ p' hp') ⟨lt',wt',n₁',n₂'⟩]
    exact S
  · have hx' : ¬(G p'.1 < M.count ∧ M.black (G p'.1) = false ∧ G p'.1 ≠ d ∧ G p'.1 ≠ M.pair (M.rot d)) := by
      intro hy
      obtain ⟨lt',wt',n₁',n₂',-⟩ :=
        whitePetal_cut_sameFace col sh w step hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 (hv p' hp' p hp)
      exact hx ⟨lt',wt',n₁',n₂'⟩
    rw [tag4Dart_of_not hostIn legs root stem fringe base rf ds hx,
      tag4Dart_of_not hostIn legs root stem fringe base rf ds hx']
    exact M'.sameFace_refl _

include col sh w in
/-- **A ribbon on the face of the mate of a black dart keeps that face after the cut** (Section 14). -/
theorem tag4FaceAfter_pair
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {i : ℕ} (hi : i ∈ M'.blackDarts) {x : ℕ} (h₆ : x ≠ sweepName base 6 0)
    (h : M.SameFace (M.pair ((dartCrosswalk M.count (M.vertexErased d)).getD i 0))
      (tag4Face M hostIn legs root stem fringe d base rf ds x)) :
    M'.SameFace (M'.pair i) (tag4FaceAfter M hostIn legs root stem fringe d base rf ds x) := by
  obtain ⟨alt,dvlt,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col sh
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  obtain ⟨ilt,ib⟩ := (M'.mem_blackDarts i).mp hi
  have oS : S.getD i 0 ∈ S := step.getD_mem i ilt
  obtain ⟨olt,oe⟩ := mem_dartCrosswalk.mp oS
  have ob : M.black (S.getD i 0) = true := by rw [← step.black i ilt]; exact ib
  have pw : M.black (M.pair (S.getD i 0)) = false := by rw [col.blackPair _ olt,ob]; rfl
  have p₁ : M.pair (S.getD i 0) ≠ d := fun e => oe ((mem_vertexErased M d _).mpr (Or.inr (Or.inr (Or.inl (by
    rw [← e,col.pairPair _ olt])))))
  have p₂ : M.pair (S.getD i 0) ≠ M.pair (M.rot d) := fun e => oe ((mem_vertexErased M d _).mpr (Or.inr (Or.inl (by
    rw [← col.pairPair _ olt,e,col.pairPair _ dvlt]))))
  obtain ⟨lt',wt',n₁',n₂',T'⟩ := whitePetal_cut_sameFace col sh w step (col.pairLt _ olt) pw p₁ p₂ h
  rw [step.pair i ilt]
  unfold tag4FaceAfter
  rw [tag4Dart_of_face hostIn legs root stem fringe base rf ds h₆ ⟨lt',wt',n₁',n₂'⟩]
  exact T'

include col sh w in
/-- **A ribbon on the face before a black dart other than `P_j` keeps that face after the cut** (Section 14):
the dart before it survives and still rotates onto it. -/
theorem tag4FaceAfter_rot
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {i : ℕ} (hi : i ∈ M'.blackDarts) (hb : (dartCrosswalk M.count (M.vertexErased d)).getD i 0 ≠ M.face (M.rot d)) :
    (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.rotBefore ((dartCrosswalk M.count (M.vertexErased d)).getD i 0))
        ∈ M'.darts ∧
      M'.rot ((dartCrosswalk M.count (M.vertexErased d)).idxOf
        (M.rotBefore ((dartCrosswalk M.count (M.vertexErased d)).getD i 0))) = i ∧
      ∀ x, x ≠ sweepName base 6 0 →
        M.SameFace (M.rotBefore ((dartCrosswalk M.count (M.vertexErased d)).getD i 0))
          (tag4Face M hostIn legs root stem fringe d base rf ds x) →
        M'.SameFace ((dartCrosswalk M.count (M.vertexErased d)).idxOf
            (M.rotBefore ((dartCrosswalk M.count (M.vertexErased d)).getD i 0)))
          (tag4FaceAfter M hostIn legs root stem fringe d base rf ds x) := by
  obtain ⟨alt,dvlt,-,ab,dvb,-,-,bEq,-,-,-,bp,-,-,-,-,-⟩ := w.facts col sh
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  obtain ⟨ilt,ib⟩ := (M'.mem_blackDarts i).mp hi
  have oS : S.getD i 0 ∈ S := step.getD_mem i ilt
  obtain ⟨olt,oe⟩ := mem_dartCrosswalk.mp oS
  have ob : M.black (S.getD i 0) = true := by rw [← step.black i ilt]; exact ib
  have oB : S.getD i 0 ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨olt,ob⟩
  obtain ⟨rlt,rw'⟩ := col.rotBefore_white oB
  obtain ⟨-,rr⟩ := col.rot_rotBefore _ olt
  have r₁ : M.rotBefore (S.getD i 0) ≠ d := fun e => by
    rw [e] at rr
    exact oe ((mem_vertexErased M d _).mpr (Or.inr (Or.inl rr.symm)))
  have r₂ : M.rotBefore (S.getD i 0) ≠ M.pair (M.rot d) := fun e => by
    rw [e,← w.fold] at rr
    exact hb (rr.symm.trans bEq.symm)
  have rS := whitePetal_white_survives col sh w rlt rw' r₁ r₂
  have nd : S.Nodup := dartCrosswalk_nodup _ _
  have klt : S.idxOf (M.rotBefore (S.getD i 0)) < M'.count := by
    rw [step.count]; exact List.idxOf_lt_length_of_mem rS
  have o₁ : S.getD i 0 ≠ M.pair d := fun e => oe ((mem_vertexErased M d _).mpr (Or.inr (Or.inr (Or.inl e))))
  have o₂ : S.getD i 0 ≠ M.pair (M.rot d) := fun e => by rw [e,bp] at ob; cases ob
  refine ⟨List.mem_range.mpr klt,?_,fun x h₆ h => ?_⟩
  · rw [step.rot _ klt,getD_idxOf rS]
    show S.idxOf (M.vertexSplice d (M.rot (M.rotBefore (S.getD i 0)))) = i
    rw [rr]
    unfold LiveMap.vertexSplice
    simp only [o₁,o₂,↓reduceIte]
    exact step.idxOf_getD nd i ilt
  · obtain ⟨lt',wt',n₁',n₂',T'⟩ := whitePetal_cut_sameFace col sh w step rlt rw' r₁ r₂ h
    unfold tag4FaceAfter
    rw [tag4Dart_of_face hostIn legs root stem fringe base rf ds h₆ ⟨lt',wt',n₁',n₂'⟩]
    exact T'

end Faces

end ReplayTable

end SymPlGH.Record.Direct
