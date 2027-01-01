module

public import SymPlGH.Even.Direct.LiveStep

/-!
# The live map at a degree-two cut

Lemma 14.8 (the stars are spliced where the edges of the path end, and the numbers of vertices and of edges
both fall by two) and Lemma 14.23 (the checkerboard of the core). On a live
map with a checkerboard (`LiveMap.Coloured`: the pairing is an involution reversing the face colour, the
face successor keeps it, the rotation is injective) a vertex `z` of degree two has exactly one black dart
`dz` (`LiveMap.degreeTwoBlack`). In its black face the corner of `x` comes just before it and the corner
of `x'` just after it: `dx = pair (rot dz)` with `face dx = dz`, and `dx' = face dz`; both are black. The
vertex cut erases `dz`, `rot dz`, their mates `pair dz` and `dx`; the dart `dx'` survives, and the dart
before `dx` in the face gets `dx'` as its face successor (`LiveMap.vertexSplice`).

* `LiveMap.Coloured`, `LiveMap.Coloured.black_rot`, `LiveMap.Coloured.rot_ne`.
* `LiveMap.degreeTwoBlack`, `LiveMap.DegreeTwoAt`, `LiveMap.DegreeTwoAt.facts`.
* `LiveMap.DegreeTwoAt.splice_dx`: the splice sends `dx` to `dx'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-- A live map with a checkerboard of its faces (Section 14): the pairing is an involution reversing the face
colour, the face successor keeps the colour, and the rotation is injective. -/
structure LiveMap.Coloured (M : LiveMap) : Prop where
  rotLt : ∀ i < M.count, M.rot i < M.count
  pairLt : ∀ i < M.count, M.pair i < M.count
  pairPair : ∀ i < M.count, M.pair (M.pair i) = i
  blackPair : ∀ i < M.count, M.black (M.pair i) = !M.black i
  blackFace : ∀ i < M.count, M.black (M.face i) = M.black i
  rotInj : ∀ i < M.count, ∀ j < M.count, M.rot i = M.rot j → i = j

namespace LiveMap

variable {M : LiveMap}

/-- In a coloured map the rotation flips the colour. -/
theorem Coloured.black_rot (h : M.Coloured) (i : ℕ) (hi : i < M.count) : M.black (M.rot i) = !M.black i := by
  have e : M.face (M.pair i) = M.rot i := by simp [LiveMap.face,h.pairPair i hi]
  rw [← e,h.blackFace _ (h.pairLt i hi),h.blackPair i hi]

/-- In a coloured map no dart is fixed by the rotation. -/
theorem Coloured.rot_ne (h : M.Coloured) (i : ℕ) (hi : i < M.count) : M.rot i ≠ i := by
  intro e
  have := h.black_rot i hi
  rw [e] at this
  cases hb : M.black i <;> simp [hb] at this

/-- In a coloured map no dart is fixed by the pairing. -/
theorem Coloured.pair_ne (h : M.Coloured) (i : ℕ) (hi : i < M.count) : M.pair i ≠ i := by
  intro e
  have := h.blackPair i hi
  rw [e] at this
  cases hb : M.black i <;> simp [hb] at this

/-- The black dart of a vertex of degree two. -/
def degreeTwoBlack (M : LiveMap) (d : ℕ) : ℕ := if M.black d then d else M.rot d

/-- A vertex of degree two at the dart `d` whose two neighbours are distinct vertices (the selected cut
of Lemma 14.8): `d` and `rot d` form the vertex and no power of the rotation joins the two mates. -/
structure DegreeTwoAt (M : LiveMap) (d : ℕ) : Prop where
  lt : d < M.count
  rotRot : M.rot (M.rot d) = d
  apart : ∀ n, M.rot^[n] (M.pair d) ≠ M.pair (M.rot d) ∧ M.rot^[n] (M.pair (M.rot d)) ≠ M.pair d

/-- **The darts of a degree-two move** (Section 14): the black dart `dz` of `z`, the dart `dx = pair (rot dz)`
of the corner of `x` before it and the dart `dx' = face dz` of the corner of `x'` after it in the black face;
`dx` is one of the four erased darts and `dx'` is not. -/
theorem DegreeTwoAt.facts (h : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) :
    let dz := M.degreeTwoBlack d
    dz < M.count ∧ M.black dz = true ∧ M.rot (M.rot dz) = dz ∧
      M.face (M.pair (M.rot dz)) = dz ∧ M.black (M.pair (M.rot dz)) = true ∧ M.black (M.face dz) = true ∧
      M.pair (M.rot dz) ∈ M.vertexErased d ∧ M.face dz ∉ M.vertexErased d ∧ M.face dz < M.count := by
  intro dz
  have rlt := h.rotLt d z.lt
  have hz : (dz = d ∧ M.black d = true) ∨ (dz = M.rot d ∧ M.black d = false) := by
    unfold dz degreeTwoBlack
    cases hb : M.black d <;> simp
  have dzlt : dz < M.count := by rcases hz with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e]; exacts [z.lt,rlt]
  have rr : M.rot (M.rot dz) = dz := by
    rcases hz with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e]
    · exact z.rotRot
    · rw [z.rotRot]
  have black : M.black dz = true := by
    rcases hz with ⟨e,hb⟩ | ⟨e,hb⟩ <;> rw [e]
    · exact hb
    · rw [h.black_rot d z.lt,hb]; rfl
  have rzlt := h.rotLt dz dzlt
  have faceDx : M.face (M.pair (M.rot dz)) = dz := by
    simp only [LiveMap.face]; rw [h.pairPair _ rzlt,rr]
  have pzlt := h.pairLt dz dzlt
  have prlt := h.pairLt _ rzlt
  have blackDx : M.black (M.pair (M.rot dz)) = true := by
    rw [← h.blackFace _ prlt,faceDx,black]
  have blackDx' : M.black (M.face dz) = true := by rw [h.blackFace _ dzlt,black]
  -- the two mates of `z` in terms of `dz`
  have apartZ : M.rot (M.pair dz) ≠ M.pair (M.rot dz) := by
    rcases hz with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e]
    · exact (z.apart 1).1
    · rw [z.rotRot]; exact (z.apart 1).2
  have erased : ∀ t, t ∈ M.vertexErased d ↔ t = dz ∨ t = M.rot dz ∨ t = M.pair dz ∨ t = M.pair (M.rot dz) := by
    intro t
    simp only [vertexErased,List.mem_cons,List.not_mem_nil,or_false]
    rcases hz with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e]
    rw [z.rotRot]; tauto
  refine ⟨dzlt,black,rr,faceDx,blackDx,blackDx',(erased _).mpr (Or.inr (Or.inr (Or.inr rfl))),?_,h.rotLt _ pzlt⟩
  rw [erased]
  simp only [LiveMap.face]
  rintro (e | e | e | e)
  · -- `rot (pair dz) = dz` puts `pair dz` at `z`
    have : M.pair dz = M.rot dz := h.rotInj _ pzlt _ rzlt (by rw [e,rr])
    apply apartZ
    rw [this,rr]
    have := congrArg M.pair this
    rw [h.pairPair _ dzlt] at this
    exact this
  · exact h.pair_ne dz dzlt (h.rotInj _ pzlt _ dzlt e)
  · exact h.rot_ne _ pzlt e
  · exact apartZ e

/-- **The splice of the stars sends `dx` to `dx'`** (Section 14): a dart whose rotation successor was
`dx` gets the face successor `dx'` after the cut. -/
theorem DegreeTwoAt.splice_dx (h : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) :
    M.vertexSplice d (M.pair (M.rot (M.degreeTwoBlack d))) = M.face (M.degreeTwoBlack d) := by
  have rlt := h.rotLt d z.lt
  have mates : M.pair d ≠ M.pair (M.rot d) := by
    intro e
    have := congrArg M.pair e
    rw [h.pairPair d z.lt,h.pairPair _ rlt] at this
    exact h.rot_ne d z.lt this.symm
  unfold degreeTwoBlack vertexSplice LiveMap.face
  cases hb : M.black d
  · simp only [Bool.false_eq_true,↓reduceIte,z.rotRot]
  · simp only [↓reduceIte,Ne.symm mates]

end LiveMap

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The face colour of the live map is the checkerboard of the cut read** (for Lemma 14.13): the colour of a
live dart is the colour of its original dart. -/
theorem liveMapAt_black (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (i : Fin cut.current.dartCount) :
    (liveMapAt shoreBit x clock).black i.val = cut.colour.faceColour i := by
  obtain ⟨old,_⟩ := fieldedEvenCheckerboardTraceProgram_prefixes D.residuePalette x.val.val x.val.property.1 clock active
  have addr := cut.forest.address i
  rw [old] at addr
  rw [cut.faceRead i]
  unfold liveMapAt LiveMap.ofSchedule originalFaceBit
  simp only
  have key : (fieldedEvenCheckerboardSchedulePrefix D.residuePalette x.val.val (List.replicate clock ())).1.1.getD i.val 0 =
      (cut.origin i).val := by
    rw [List.getD_eq_getElem?_getD]; exact addr.symm
  rw [key,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp

/-- **The live map at a cut carries the checkerboard** (for Lemma 14.13). -/
theorem liveMapAt_coloured (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) :
    (liveMapAt shoreBit x clock).Coloured := by
  obtain ⟨count,rot,pair⟩ := liveMapAt_current shoreBit x clock active cut
  set M := liveMapAt shoreBit x clock with hM
  have black := liveMapAt_black shoreBit x clock active cut

  let fin : ∀ i, i < M.count → Fin cut.current.dartCount := fun i hi => ⟨i,count ▸ hi⟩
  have finVal : ∀ i (hi : i < M.count), (fin i hi).val = i := fun _ _ => rfl
  have pairFin : ∀ i (hi : i < M.count), M.pair i = (cut.current.pairing (fin i hi)).val := fun i hi => pair (fin i hi)
  have rotFin : ∀ i (hi : i < M.count), M.rot i = (cut.current.rotation (fin i hi)).val := fun i hi => rot (fin i hi)
  have pairLt : ∀ i < M.count, M.pair i < M.count := fun i hi => by
    rw [pairFin i hi,count]; exact Fin.isLt _
  have rotLt : ∀ i < M.count, M.rot i < M.count := fun i hi => by
    rw [rotFin i hi,count]; exact Fin.isLt _
  have pairEq : ∀ i (hi : i < M.count), fin (M.pair i) (pairLt i hi) = cut.current.pairing (fin i hi) :=
    fun i hi => Fin.ext (pairFin i hi)
  have rotEq : ∀ i (hi : i < M.count), fin (M.rot i) (rotLt i hi) = cut.current.rotation (fin i hi) :=
    fun i hi => Fin.ext (rotFin i hi)
  refine ⟨rotLt,pairLt,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_,fun i hi j hj e => ?_⟩
  · rw [pairFin _ (pairLt i hi),pairEq i hi]
    exact congrArg Fin.val (cut.colour.pairInvolutive (fin i hi))
  · rw [black ⟨_,count ▸ pairLt i hi⟩,black ⟨i,count ▸ hi⟩]
    convert cut.colour.colourAcrossEdge (fin i hi) using 2
    exact Fin.ext (pairFin i hi)
  · have flt : M.face i < M.count := rotLt _ (pairLt i hi)
    rw [black ⟨_,count ▸ flt⟩,black ⟨i,count ▸ hi⟩]
    convert cut.colour.colourAtFace (fin i hi) using 2
    apply Fin.ext
    show M.rot (M.pair i) = _
    rw [rotFin _ (pairLt i hi),pairEq i hi]
    rfl
  · have inj := (cut.current.rotationPermutation cut.plane.1).injective
    have : fin i hi = fin j hj := inj (by
      show cut.current.rotation (fin i hi) = cut.current.rotation (fin j hj)
      rw [← rotEq i hi,← rotEq j hj]
      exact Fin.ext e)
    exact congrArg Fin.val this

/-- **The selected dart of a degree-two cut** (for Lemma 14.13): its vertex has the two darts `d`, `rot d`, and the
two neighbours are distinct vertices. -/
theorem liveMapAt_degreeTwoAt (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (tag : cut.physicalTag = 0) :
    (liveMapAt shoreBit x clock).DegreeTwoAt cut.dart.val := by
  obtain ⟨lt,rr,_⟩ := liveMapAt_degreeTwo shoreBit x clock active cut tag
  obtain ⟨count,rot,pair⟩ := liveMapAt_current shoreBit x clock active cut
  have phys := cut.physical
  rw [tag] at phys
  simp only [PermutationSystem.PhysicalMoveAt,↓reduceIte] at phys
  have notSame := phys.2.2
  set M := liveMapAt shoreBit x clock with hM
  set σ := cut.current.rotationPermutation cut.plane.1 with hσ
  -- iterates of the rotation of the live map are iterates of the rotation permutation
  have iter : ∀ (n : ℕ) (a : Fin cut.current.dartCount), M.rot^[n] a.val = ((σ ^ n) a).val := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
        intro a
        rw [Function.iterate_succ_apply',ih,pow_succ',Equiv.Perm.mul_apply,rot]
        rfl
  refine ⟨lt,rr,fun n => ⟨fun e => notSame ?_,fun e => notSame ?_⟩⟩
  · refine ⟨n,?_⟩
    simp only [MapCode.componentPermutationSystem,zpow_natCast] at *
    apply Fin.ext
    rw [← iter]
    simp only [MapCode.pairingPermutation_apply,MapCode.rotationPermutation_apply]
    rw [← pair,← pair,← rot] at *
    exact e
  · refine Equiv.Perm.SameCycle.symm ⟨n,?_⟩
    simp only [MapCode.componentPermutationSystem,zpow_natCast] at *
    apply Fin.ext
    rw [← iter]
    simp only [MapCode.pairingPermutation_apply,MapCode.rotationPermutation_apply]
    rw [← pair,← pair,← rot] at *
    exact e

/-- The entry at the index of a member is the member. -/
theorem getD_idxOf {l : List ℕ} {a : ℕ} (h : a ∈ l) : l.getD (l.idxOf a) 0 = a := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem h),List.getElem_idxOf]

/-- **The dart before `dx` in the black face gets `dx'` as its face successor** (Section 14): after the vertex
cut of a degree-two move, the face successor of a surviving dart `p` with `face p = dx` is `dx'`. -/
theorem LiveMap.DegreeTwoAt.face_after {M M' : LiveMap} (h : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (p : ℕ) (hp : p < M.count) (pOut : p ∉ M.vertexErased d)
    (face : M.face p = M.pair (M.rot (M.degreeTwoBlack d))) :
    M'.face ((dartCrosswalk M.count (M.vertexErased d)).idxOf p) =
      (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.face (M.degreeTwoBlack d)) := by
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  have pS : p ∈ S := mem_dartCrosswalk.mpr ⟨hp,pOut⟩
  have plt := h.pairLt p hp
  have pairOut : M.pair p ∉ M.vertexErased d := by
    intro e
    simp only [LiveMap.vertexErased,List.mem_cons,List.not_mem_nil,or_false] at e pOut
    have rlt := h.rotLt d z.lt
    rcases e with e | e | e | e
    · exact pOut (Or.inr (Or.inr (Or.inl (by rw [← e,h.pairPair p hp]))))
    · exact pOut (Or.inr (Or.inr (Or.inr (by rw [← e,h.pairPair p hp]))))
    · exact pOut (Or.inl (by rw [← h.pairPair p hp,e,h.pairPair d z.lt]))
    · exact pOut (Or.inr (Or.inl (by rw [← h.pairPair p hp,e,h.pairPair _ rlt])))
  have qS : M.pair p ∈ S := mem_dartCrosswalk.mpr ⟨plt,pairOut⟩
  have klt : S.idxOf p < M'.count := by rw [step.count]; exact List.idxOf_lt_length_of_mem pS
  have qlt : S.idxOf (M.pair p) < M'.count := by rw [step.count]; exact List.idxOf_lt_length_of_mem qS
  unfold LiveMap.face
  rw [step.pair _ klt,getD_idxOf pS,step.rot _ qlt,getD_idxOf qS]
  show S.idxOf (M.vertexSplice d (M.face p)) = _
  rw [face,z.splice_dx h]
  rfl

end SymPlGH.Record.Direct
