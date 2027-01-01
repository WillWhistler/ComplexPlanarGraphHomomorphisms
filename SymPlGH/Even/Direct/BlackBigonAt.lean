module

public import SymPlGH.Even.Direct.White.WhiteBigonAt
public import SymPlGH.Even.Direct.LiveBigon
public import SymPlGH.Even.Direct.LiveVertex
public import SymPlGH.Even.Direct.Cut.CutVertices

/-!
# The darts of a black bigon

See Lemma 14.9: a black face with just two live corners `P_i,Q_j` can always be removed for the factor `q^{-1}`,
leaving a graft at each root, and both roots have another corner, since the opposite faces are
distinct. A black bigon of the live map is a black face
`F = {d, face d}` of two darts whose two opposite white faces (the faces of `pair d` and `pair (face d)`)
are distinct. Its corners are `d` (at `x`) and `face d` (at `y`). The dart before `d` in the rotation at
`x` is `pair (face d)`, and the black dart before that is another corner `bx` of `x`; the black dart before
`pair d` at `y` is another corner `by` of `y`: both exist because the two opposite white faces are
distinct, so `x` and `y` have degree at least four. The fringe leaves after the corner of `bx` lie in the
white face of `pair (face d)`, those after `by` in the white face of `pair d` (Section 14: the fringes after
the corner of a dart `i` lie in the white face of `pair i`, and `face (pair i) = rot i`).

* `LiveMap.rotBefore`, `LiveMap.Coloured.rot_rotBefore`.
* `LiveMap.BlackBigonAt`, `LiveMap.BlackBigonAt.facts`, `LiveMap.BlackBigonAt.others`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace LiveMap

variable {M : LiveMap}

/-- The dart before `i` in the rotation (`0` when there is none). -/
def rotBefore (M : LiveMap) (i : ℕ) : ℕ := ((List.range M.count).find? fun p => M.rot p = i).getD 0

/-- In a coloured map the rotation is onto the darts. -/
alias Coloured.rot_surj' := SymPlGH.Record.Direct.LiveMap.Coloured.rot_surj

/-- **The dart before `i` in the rotation** is a dart whose rotation successor is `i`. -/
theorem Coloured.rot_rotBefore (h : M.Coloured) (i : ℕ) (hi : i < M.count) :
    M.rotBefore i < M.count ∧ M.rot (M.rotBefore i) = i := by
  obtain ⟨p,hp,e⟩ := h.rot_surj' i hi
  have some : ((List.range M.count).find? fun p => M.rot p = i).isSome := by
    rw [List.find?_isSome]
    exact ⟨p,List.mem_range.mpr hp,by simpa using e⟩
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp some
  have mem := List.mem_of_find?_eq_some hq
  have val := List.find?_some hq
  simp only [decide_eq_true_eq] at val
  unfold rotBefore
  rw [hq,Option.getD_some]
  exact ⟨List.mem_range.mp mem,val⟩

/-- In a coloured map the predecessor under rotation is the dart rotating to `i`. -/
theorem Coloured.rotBefore_eq (h : M.Coloured) (i p : ℕ) (hp : p < M.count) (e : M.rot p = i) : M.rotBefore i = p := by
  have hi : i < M.count := e ▸ h.rotLt p hp
  obtain ⟨lt,r⟩ := h.rot_rotBefore i hi
  exact h.rotInj _ lt _ hp (r.trans e.symm)

/-- **A black bigon at the dart `d`** (Lemma 14.9): `d` is black, its face has the two darts `d` and `face d`,
and the opposite white faces are distinct. -/
structure BlackBigonAt (M : LiveMap) (d : ℕ) : Prop where
  lt : d < M.count
  black : M.black d = true
  two : M.face (M.face d) = d
  apart : ∀ n, M.face^[n] (M.pair d) ≠ M.pair (M.face d) ∧ M.face^[n] (M.pair (M.face d)) ≠ M.pair d

/-- **The darts of a black bigon** (Lemma 14.9): with `e = face d`, `e` is black, `face e = d`, the rotation
successor of `pair e` is `d` and that of `pair d` is `e`. -/
theorem BlackBigonAt.facts (h : M.Coloured) {d : ℕ} (b : M.BlackBigonAt d) :
    let e := M.face d
    e < M.count ∧ M.black e = true ∧ M.face e = d ∧ M.pair d < M.count ∧ M.pair e < M.count ∧
      M.black (M.pair d) = false ∧ M.black (M.pair e) = false ∧ M.rot (M.pair e) = d ∧ M.rot (M.pair d) = e ∧
      e ≠ d := by
  intro e
  have elt : e < M.count := Coloured.face_lt h d b.lt
  have eb : M.black e = true := by rw [h.blackFace d b.lt,b.black]
  have pd := h.pairLt d b.lt
  have pe := h.pairLt e elt
  refine ⟨elt,eb,b.two,pd,pe,by rw [h.blackPair d b.lt,b.black]; rfl,by rw [h.blackPair e elt,eb]; rfl,b.two,rfl,?_⟩
  intro ed
  have := (b.apart 0).1
  simp only [Function.iterate_zero,id] at this
  exact this (congrArg M.pair ed.symm)

/-- On a shored map the rotation of a dart differs from its pair. -/
theorem shored_rot_pair (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (i : ℕ) (hi : i < M.count) : M.rot i ≠ M.pair i := by
  intro e
  have h₁ := (sh i hi).1
  have h₂ := (sh i hi).2
  rw [e,h₂] at h₁
  cases hs : M.shore i <;> simp [hs] at h₁

/-- **The other corners of a black bigon** (Lemma 14.9): `bx`, the black dart before `pair (face d)` in the
rotation at `x`, and `by`, the black dart before `pair d` at `y`, are black darts at the two vertices,
outside the four darts of the cut. -/
theorem BlackBigonAt.others (h : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.BlackBigonAt d) :
    let e := M.face d
    let bx := M.rotBefore (M.pair e)
    let by' := M.rotBefore (M.pair d)
    bx < M.count ∧ M.rot bx = M.pair e ∧ M.black bx = true ∧ bx ∉ M.bigonErased d ∧
      by' < M.count ∧ M.rot by' = M.pair d ∧ M.black by' = true ∧ by' ∉ M.bigonErased d ∧
      M.vertex bx = M.vertex d ∧ M.vertex by' = M.vertex e := by
  intro e bx by'
  obtain ⟨elt,eb,fe,pd,pe,pdw,pew,rpe,rpd,ed⟩ := b.facts h
  have bxlt : bx < M.count := (h.rot_rotBefore (M.pair e) pe).1
  have rbx : M.rot bx = M.pair e := (h.rot_rotBefore (M.pair e) pe).2
  have bylt : by' < M.count := (h.rot_rotBefore (M.pair d) pd).1
  have rby : M.rot by' = M.pair d := (h.rot_rotBefore (M.pair d) pd).2
  clear_value bx by'
  have bxb : M.black bx = true := by
    have := h.black_rot bx bxlt
    rw [rbx,pew] at this
    cases hb : M.black bx
    · rw [hb] at this; cases this
    · rfl
  have byb : M.black by' = true := by
    have := h.black_rot by' bylt
    rw [rby,pdw] at this
    cases hb : M.black by'
    · rw [hb] at this; cases this
    · rfl
  have ndx : bx ≠ d := by
    intro hx
    rw [hx] at rbx
    apply (b.apart 1).1
    simp only [Function.iterate_one,LiveMap.face,h.pairPair d b.lt]
    exact rbx
  have ndy : by' ≠ e := by
    intro hy
    rw [hy] at rby
    apply (b.apart 1).2
    have fpe : M.face (M.pair e) = M.rot e := by unfold LiveMap.face; rw [h.pairPair e elt]
    show M.face (M.pair e) = M.pair d
    exact fpe.trans rby
  have white : ∀ j, M.black j = true → j ≠ M.pair d ∧ j ≠ M.pair e := by
    intro j hj
    constructor
    · intro x
      rw [x,pdw] at hj
      cases hj
    · intro x
      rw [x,pew] at hj
      cases hj
  refine ⟨bxlt,rbx,bxb,?_,bylt,rby,byb,?_,?_,?_⟩
  · simp only [bigonErased,List.mem_cons,List.not_mem_nil,or_false,not_or]
    refine ⟨ndx,fun x => ?_,(white bx bxb).1,(white bx bxb).2⟩
    rw [x] at rbx
    exact shored_rot_pair sh e elt rbx
  · simp only [bigonErased,List.mem_cons,List.not_mem_nil,or_false,not_or]
    refine ⟨fun x => ?_,ndy,(white by' byb).1,(white by' byb).2⟩
    rw [x] at rby
    exact shored_rot_pair sh d b.lt rby
  · rw [← h.vertex_rot bx bxlt,rbx,← h.vertex_rot _ pe,rpe]
  · rw [← h.vertex_rot by' bylt,rby,← h.vertex_rot _ pd,rpd]

end LiveMap

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The selected dart of a cut of tag 1 is a black bigon** (Lemma 14.9 and Theorem 42.1): its face has two darts, it
is black, and the two opposite white faces are distinct. -/
theorem liveMapAt_blackBigonAt (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (tag : cut.physicalTag = 1) :
    (liveMapAt shoreBit x clock).BlackBigonAt cut.dart.val := by
  obtain ⟨count,rot,pair⟩ := liveMapAt_current shoreBit x clock active cut
  have phys := cut.physical
  rw [tag] at phys
  simp only [PermutationSystem.PhysicalMoveAt,one_ne_zero,↓reduceIte] at phys
  obtain ⟨⟨two,_,apart⟩,colour⟩ := phys
  set M := liveMapAt shoreBit x clock with hM
  have black := liveMapAt_black shoreBit x clock active cut cut.dart
  have faceEq : ∀ a : Fin cut.current.dartCount, M.face a.val =
      ((cut.current.componentPermutationSystem cut.plane.1).left * (cut.current.componentPermutationSystem cut.plane.1).right) a := by
    intro a
    simp only [MapCode.componentPermutationSystem,Equiv.Perm.mul_apply,MapCode.pairingPermutation_apply,
      MapCode.rotationPermutation_apply,LiveMap.face]
    rw [pair a,rot]
  set φ := (cut.current.componentPermutationSystem cut.plane.1).left *
    (cut.current.componentPermutationSystem cut.plane.1).right with hφ
  have iter : ∀ (n : ℕ) (a : Fin cut.current.dartCount), M.face^[n] a.val = ((φ ^ n) a).val := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
        intro a
        rw [Function.iterate_succ_apply',ih,pow_succ',Equiv.Perm.mul_apply,faceEq]
  have pairEq : ∀ a : Fin cut.current.dartCount, M.pair a.val =
      ((cut.current.componentPermutationSystem cut.plane.1).right a).val := by
    intro a
    simp only [MapCode.componentPermutationSystem,MapCode.pairingPermutation_apply]
    exact pair a
  have lt : cut.dart.val < M.count := by rw [count]; exact cut.dart.isLt
  refine ⟨lt,by rw [black]; exact colour,?_,fun n => ⟨fun e => apart ?_,fun e => apart ?_⟩⟩
  · rw [faceEq cut.dart,show ((φ cut.dart).val) = ((φ cut.dart : Fin _)).val from rfl,faceEq (φ cut.dart)]
    exact congrArg Fin.val two.second_to_first
  · refine ⟨n,?_⟩
    simp only [zpow_natCast]
    apply Fin.ext
    rw [← iter,← pairEq,← pairEq,← faceEq]
    exact e
  · refine Equiv.Perm.SameCycle.symm ⟨n,?_⟩
    simp only [zpow_natCast]
    apply Fin.ext
    rw [← iter,← pairEq,← pairEq,← faceEq]
    exact e

end SymPlGH.Record.Direct
