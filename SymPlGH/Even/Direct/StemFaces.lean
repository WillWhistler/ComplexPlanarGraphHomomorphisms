module

public import SymPlGH.Even.Direct.Cut.CutFaces
public import SymPlGH.Even.Direct.BlackBigonAt

/-!
# The face assignment of a written drawing, with the strips of the stems oriented

Lemma 14.23 (the physical graph, its faces are the white faces of the core) and
Theorem 14.10. The four face clauses of the
physical material of a state (`StemFaces`): every ribbon of old letters lies on a white face; the ports of an old node
lie on one face; the old ribbons of a fringe leaf after the corner of `i` lie on the face of `pair i`; the outer ribbon
of a strip on the stem of `i` (the second `Y` ribbon of a strip reading its leg from the root, the first of one reading
it from the corner, `linkOuter`) lies on the face of `pair i`, the face after `i`, and its inner ribbon (`linkInner`)
on the face of the dart before `i` in the rotation. Each of the last two clauses reaches the face of the ribbon from a
dart of the map, so the face of the ribbon is a dart of the map (`StemFaces.leaf_lt`, `StemFaces.outer_lt`,
`StemFaces.inner_lt`) and two ribbons reached from one dart lie on one face both ways (`sameFace_of_anchor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- A dart reached on a face from a dart of the map is a dart of the map. -/
theorem LiveMap.SameFace.lt {M : LiveMap} (h : M.Coloured) {a b : ℕ} (ha : a < M.count) (hab : M.SameFace a b) :
    b < M.count := by
  obtain ⟨n,rfl⟩ := hab
  exact h.face_iterate_lt a ha n

/-- **Two darts reached on a face from one dart of the map lie on one face.** -/
theorem sameFace_of_anchor {M : LiveMap} (h : M.Coloured) {c a b : ℕ} (hc : c < M.count) (ha : M.SameFace c a)
    (hb : M.SameFace c b) : M.SameFace a b :=
  (ha.symm h hc).trans hb

/-- **The face assignment of a written drawing** (for Lemma 14.13), the strips of the stems oriented (Theorem 14.10). -/
structure StemFaces {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (old : List MacroVertex) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (rf : ℕ → ℕ) : Prop where
  /-- Every ribbon of old letters lies on a white face of the live map. -/
  darts : M.count ≠ 0 → ∀ e ∈ m.ribbonNames, (∃ a ∈ macroWord m e, a.1 ∈ T.oldLetters) →
    rf e ∈ M.darts ∧ M.black (rf e) = false
  /-- The ports of an old node lie on one face. -/
  olds : ∀ v ∈ old, ∀ p ∈ v.2, ∀ p' ∈ v.2, M.SameFace (rf p.1) (rf p'.1)
  /-- The decoder and the strips of a fringe leaf after the corner of `i` lie on the face of `pair i`. -/
  leaves : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, M.SameFace (M.pair i) (rf f.input) ∧
    ∀ link ∈ f.links, M.SameFace (M.pair i) (rf link.1) ∧ M.SameFace (M.pair i) (rf link.2.1)
  /-- The outer ribbon of a strip on the stem of `i` lies on the face after `i`, its inner ribbon on the face before
  `i`. -/
  stems : ∀ i ∈ M.blackDarts, ∀ link ∈ stem i, ∃ w ∈ M.darts, M.rot w = i ∧
    M.SameFace (M.pair i) (rf (if link.2.2.2 then link.2.1 else link.1)) ∧
    M.SameFace w (rf (if link.2.2.2 then link.1 else link.2.1))

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {old : List MacroVertex}
  {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}

/-- The pairing keeps darts of the map. -/
theorem LiveMap.mem_blackDarts_pair_lt (h : M.Coloured) {i : ℕ} (hi : i ∈ M.blackDarts) : M.pair i < M.count :=
  h.pairLt i ((M.mem_blackDarts i).mp hi).1

/-- The faces of the old ribbons of a fringe leaf are darts of the map. -/
theorem StemFaces.leaf_lt (F : StemFaces T M m old stem fringe rf) (h : M.Coloured) {i : ℕ} (hi : i ∈ M.blackDarts)
    {f : FringeLeaf} (hf : f ∈ fringe i) :
    rf f.input < M.count ∧ ∀ link ∈ f.links, rf link.1 < M.count ∧ rf link.2.1 < M.count := by
  have pl := M.mem_blackDarts_pair_lt h hi
  obtain ⟨a,b⟩ := F.leaves i hi f hf
  exact ⟨a.lt h pl,fun link hl => ⟨(b link hl).1.lt h pl,(b link hl).2.lt h pl⟩⟩

/-- The face of the dart before `i` in the rotation, of a strip on the stem of `i`. -/
theorem StemFaces.anchor (F : StemFaces T M m old stem fringe rf) (h : M.Coloured) {i : ℕ} (hi : i ∈ M.blackDarts)
    {link : StripLink} (hl : link ∈ stem i) :
    M.SameFace (M.pair i) (rf (if link.2.2.2 then link.2.1 else link.1)) ∧
      M.SameFace (M.rotBefore i) (rf (if link.2.2.2 then link.1 else link.2.1)) := by
  obtain ⟨w,wD,rw',a,b⟩ := F.stems i hi link hl
  have wlt : w < M.count := List.mem_range.mp wD
  rw [h.rotBefore_eq i w wlt rw']
  exact ⟨a,b⟩

/-- The dart before a black dart in the rotation is a white dart of the map. -/
theorem LiveMap.Coloured.rotBefore_white (h : M.Coloured) {i : ℕ} (hi : i ∈ M.blackDarts) :
    M.rotBefore i < M.count ∧ M.black (M.rotBefore i) = false := by
  obtain ⟨ilt,ib⟩ := (M.mem_blackDarts i).mp hi
  obtain ⟨lt,r⟩ := h.rot_rotBefore i ilt
  refine ⟨lt,?_⟩
  have := h.black_rot _ lt
  rw [r,ib] at this
  cases hb : M.black (M.rotBefore i)
  · rfl
  · rw [hb] at this; exact absurd this (by decide)

/-- The mate of a black dart is a white dart of the map. -/
theorem LiveMap.Coloured.pair_white (h : M.Coloured) {i : ℕ} (hi : i ∈ M.blackDarts) :
    M.pair i < M.count ∧ M.black (M.pair i) = false := by
  obtain ⟨ilt,ib⟩ := (M.mem_blackDarts i).mp hi
  refine ⟨h.pairLt i ilt,?_⟩
  rw [h.blackPair i ilt,ib]; rfl

end SymPlGH.Record.Direct
