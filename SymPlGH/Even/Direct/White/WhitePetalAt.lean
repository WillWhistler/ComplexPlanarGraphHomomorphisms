module

public import SymPlGH.Even.Direct.BlackLeafCut

/-!
# The darts of a white leaf petal

Lemma 14.11 and Lemma 14.5 (the move LP). The selected
dart `d` of a white leaf move is white and lies at the leaf `v` of degree two (`rot (rot d) = d`); the two edges of `v`
go to one hub (`rot (pair d) = pair (rot d)`). The petal is the white face `{d, pair (rot d)}`.

In the black face outside the petal the corner of the hub at `a = pair d` comes just before the corner of `v` at
`dv = rot d`, and the corner of the hub at `b = face dv = rot (rot a)` just after it: these are the two hub occurrences
`P_i`, `P_j` of Lemma 14.11, with the corner leaf of `v` between them. The hub has degree two
exactly when `a = b`; then the
component is the digon of Lemma 14.11, and `dv` is a black leaf petal (`WhitePetalAt.blackLeafAt_rot`). Otherwise the
dart `p` before `a` in the black face is a fourth black dart (`WhitePetalAt.facePred`): the shores alternate along a
face.

* `LiveMap.WhitePetalAt`, `LiveMap.WhitePetalAt.facts`, `LiveMap.WhitePetalAt.hub_two_iff`,
  `LiveMap.WhitePetalAt.blackLeafAt_rot`, `LiveMap.WhitePetalAt.facePred`.
* `liveMapAt_whitePetalAt`: the selected dart of a cut of tag 4 is a white leaf petal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace LiveMap

variable {M : LiveMap}

/-- **A white leaf petal at `d`** (Lemma 14.11): `d` is white, at a vertex of degree two whose two
edges go to one vertex
and are consecutive there. -/
structure WhitePetalAt (M : LiveMap) (d : ℕ) : Prop where
  lt : d < M.count
  white : M.black d = false
  rotRot : M.rot (M.rot d) = d
  two : M.rot d ≠ d
  fold : M.rot (M.pair d) = M.pair (M.rot d)

/-- **The darts of a white leaf petal** (Lemma 14.11). With `a = pair d` (the corner `P_i` of the hub before the leaf in
the black face), `dv = rot d` (the corner of the leaf) and `b = face dv` (the corner `P_j` of the hub after the leaf):
the three are black; `face a = dv` and `b = rot (rot a)`; the petal is the white face `{d, pair dv}`, with
`pair dv = rot a`; the leaf and the hub are distinct vertices on opposite shores. -/
theorem WhitePetalAt.facts (h : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d) :
    M.pair d < M.count ∧ M.rot d < M.count ∧ M.face (M.rot d) < M.count ∧
      M.black (M.pair d) = true ∧ M.black (M.rot d) = true ∧ M.black (M.face (M.rot d)) = true ∧
      M.face (M.pair d) = M.rot d ∧ M.face (M.rot d) = M.rot (M.rot (M.pair d)) ∧
      M.rot (M.pair d) = M.pair (M.rot d) ∧ M.face d = M.pair (M.rot d) ∧ M.face (M.pair (M.rot d)) = d ∧
      M.black (M.pair (M.rot d)) = false ∧ M.vertex (M.rot d) = M.vertex d ∧
      M.vertex (M.face (M.rot d)) = M.vertex (M.pair d) ∧ M.vertex (M.pair d) ≠ M.vertex d ∧
      M.shore (M.face (M.rot d)) = M.shore (M.pair d) ∧ M.shore (M.rot d) = !M.shore (M.pair d) := by
  have alt := h.pairLt d w.lt
  have dvlt := h.rotLt d w.lt
  have blt := Coloured.face_lt h _ dvlt
  have ralt := h.rotLt _ alt
  have ba : M.black (M.pair d) = true := by rw [h.blackPair d w.lt,w.white]; rfl
  have bdv : M.black (M.rot d) = true := by rw [h.black_rot d w.lt,w.white]; rfl
  have bb : M.black (M.face (M.rot d)) = true := by rw [h.blackFace _ dvlt,bdv]
  have fa : M.face (M.pair d) = M.rot d := by
    unfold LiveMap.face; rw [h.pairPair d w.lt]
  have fb : M.face (M.rot d) = M.rot (M.rot (M.pair d)) := by
    unfold LiveMap.face; rw [← w.fold]
  have fd : M.face d = M.pair (M.rot d) := w.fold
  have fp : M.face (M.pair (M.rot d)) = d := by
    unfold LiveMap.face; rw [h.pairPair _ dvlt,w.rotRot]
  have bp : M.black (M.pair (M.rot d)) = false := by rw [h.blackPair _ dvlt,bdv]; rfl
  have vdv : M.vertex (M.rot d) = M.vertex d := h.vertex_rot d w.lt
  have vb : M.vertex (M.face (M.rot d)) = M.vertex (M.pair d) := by
    rw [fb,h.vertex_rot _ ralt,h.vertex_rot _ alt]
  have va : M.vertex (M.pair d) ≠ M.vertex d := by
    intro v
    have s := shore_of_vertex h sh alt w.lt v
    rw [(sh d w.lt).2] at s
    cases hs : M.shore d <;> simp [hs] at s
  have sb : M.shore (M.face (M.rot d)) = M.shore (M.pair d) := by
    rw [fb,(sh _ ralt).1,(sh _ alt).1]
  have sdv : M.shore (M.rot d) = !M.shore (M.pair d) := by
    rw [(sh d w.lt).1,(sh d w.lt).2,Bool.not_not]
  exact ⟨alt,dvlt,blt,ba,bdv,bb,fa,fb,w.fold,fd,fp,bp,vdv,vb,va,sb,sdv⟩

/-- **The hub has degree two exactly when its two occurrences coincide** (Lemma 14.11). -/
theorem WhitePetalAt.hub_two_iff {d : ℕ} (w : M.WhitePetalAt d) :
    M.face (M.rot d) = M.pair d ↔ M.rot (M.rot (M.pair d)) = M.pair d := by
  have fb : M.face (M.rot d) = M.rot (M.rot (M.pair d)) := by
    unfold LiveMap.face; rw [← w.fold]
  rw [fb]

/-- **At a hub of degree two the corner of the leaf is a black leaf petal** (Lemma 14.11): the component is the digon,
and the black dart `rot d` at the leaf has its two edges at the hub. -/
theorem WhitePetalAt.blackLeafAt_rot (h : M.Coloured) {d : ℕ} (w : M.WhitePetalAt d)
    (hub : M.rot (M.rot (M.pair d)) = M.pair d) : M.BlackLeafAt (M.rot d) where
  lt := h.rotLt d w.lt
  black := by rw [h.black_rot d w.lt,w.white]; rfl
  rotRot := by rw [w.rotRot]
  two := by rw [w.rotRot]; exact Ne.symm w.two
  fold := by rw [w.rotRot,← w.fold,hub]

/-- **At a hub of degree at least four the black face has a fourth corner** (Lemma 14.11): the dart
`p` before `a = pair d`
in the black face is black and differs from `a`, from `dv = rot d` and from `b = face dv`. -/
theorem WhitePetalAt.facePred (h : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d) :
    ∃ p < M.count, M.face p = M.pair d ∧ M.black p = true ∧ p ≠ M.pair d ∧ p ≠ M.rot d ∧ p ≠ M.face (M.rot d) := by
  obtain ⟨alt,dvlt,blt,ba,-,-,-,-,-,-,-,-,-,-,-,sb,-⟩ := w.facts h sh
  obtain ⟨p,plt,fp⟩ := h.face_surj (M.pair d) alt
  have bp : M.black p = true := by rw [← h.blackFace p plt,fp,ba]
  refine ⟨p,plt,fp,bp,fun e => face_pred_ne h sh plt (by rw [fp,e]),fun e => hub (by rw [← e,fp]),fun e => ?_⟩
  have s := shore_face sh h p plt
  rw [fp,e,sb] at s
  cases hs : M.shore (M.pair d) <;> simp [hs] at s

end LiveMap

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The selected dart of a cut of tag 4 is a white leaf petal** (Lemma 14.11 and Theorem 42.1): it
is white, at a vertex of degree
two whose two edges go to one vertex. -/
theorem liveMapAt_whitePetalAt (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (tag : cut.physicalTag = 4) :
    (liveMapAt shoreBit x clock).WhitePetalAt cut.dart.val := by
  obtain ⟨count,rot,pair⟩ := liveMapAt_current shoreBit x clock active cut
  have phys := cut.physical
  rw [tag] at phys
  simp only [PermutationSystem.PhysicalMoveAt,↓reduceIte,Fin.reduceEq] at phys
  obtain ⟨⟨two,_,fold,_⟩,colour⟩ := phys
  have black := liveMapAt_black shoreBit x clock active cut cut.dart
  have r₂ := two.second_to_first
  have dist := two.distinct
  simp only [MapCode.componentPermutationSystem,MapCode.rotationPermutation_apply,
    MapCode.pairingPermutation_apply] at r₂ fold
  refine ⟨by rw [count]; exact cut.dart.isLt,by rw [black]; exact colour,?_,?_,?_⟩
  · rw [rot cut.dart,rot (cut.current.rotation cut.dart)]
    exact congrArg Fin.val r₂
  · rw [rot cut.dart]
    intro h
    exact dist (Fin.ext h).symm
  · rw [pair cut.dart,rot (cut.current.pairing cut.dart),rot cut.dart,pair (cut.current.rotation cut.dart)]
    exact congrArg Fin.val fold

end SymPlGH.Record.Direct
