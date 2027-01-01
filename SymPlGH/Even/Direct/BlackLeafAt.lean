module

public import SymPlGH.Even.Direct.Bigon.BigonSeparation

/-!
# The darts of a black leaf petal

See Lemma 14.9. The selected dart `d` of a leaf move lies at a leaf `v` of degree two
(`rot (rot d) = d`) whose two edges go to
one hub (`rot (pair d) = pair (rot d)`). Its face is the black petal `{d, face d}`, with the corner `d` at `v` and
the corner `face d = pair (rot d)` at the hub; the two darts at `v` are `d` and `rot d`.

* `LiveMap.BlackLeafAt`, `LiveMap.BlackLeafAt.facts`.
* `liveMapAt_blackLeafAt`: the selected dart of a cut of tag 2 is a black leaf petal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace LiveMap

variable {M : LiveMap}

/-- **A black leaf petal at `d`** (Lemma 14.9): `d` is black, at a vertex of degree two whose two
edges go to one vertex. -/
structure BlackLeafAt (M : LiveMap) (d : ℕ) : Prop where
  lt : d < M.count
  black : M.black d = true
  rotRot : M.rot (M.rot d) = d
  two : M.rot d ≠ d
  fold : M.rot (M.pair d) = M.pair (M.rot d)

/-- **The darts of a black leaf petal** (Lemma 14.9): with `e = face d = pair (rot d)`, `e` is black, `face e = d`, `e`
and `rot (pair d)` are one dart at the hub, the hub differs from the leaf, and `rot d` is the white dart at the leaf. -/
theorem BlackLeafAt.facts (h : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (b : M.BlackLeafAt d) :
    let e := M.face d
    e = M.pair (M.rot d) ∧ e < M.count ∧ M.black e = true ∧ M.face e = d ∧ e ≠ d ∧
      M.rot d < M.count ∧ M.black (M.rot d) = false ∧ M.vertex e ≠ M.vertex d ∧ M.vertex (M.rot d) = M.vertex d := by
  intro e
  have elt : e < M.count := Coloured.face_lt h d b.lt
  have rlt := h.rotLt d b.lt
  have ee : e = M.pair (M.rot d) := b.fold
  have eb : M.black e = true := by rw [h.blackFace d b.lt,b.black]
  have fe : M.face e = d := by
    show M.rot (M.pair e) = d
    rw [ee,h.pairPair _ rlt,b.rotRot]
  have rb : M.black (M.rot d) = false := by rw [h.black_rot d b.lt,b.black]; rfl
  have ve : M.vertex e ≠ M.vertex d := by
    intro v
    have s := shore_of_vertex h sh elt b.lt v
    rw [ee,(sh _ rlt).2,(sh d b.lt).1] at s
    cases hs : M.shore d <;> simp [hs] at s
  refine ⟨ee,elt,eb,fe,fun h' => ve (by rw [h']),rlt,rb,ve,?_⟩
  exact h.vertex_rot d b.lt

end LiveMap

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The selected dart of a cut of tag 2 is a black leaf petal** (Lemma 14.9 and Theorem 42.1): it
is black, at a vertex of degree
two whose two edges go to one vertex. -/
theorem liveMapAt_blackLeafAt (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (tag : cut.physicalTag = 2) :
    (liveMapAt shoreBit x clock).BlackLeafAt cut.dart.val := by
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
