module

public import SymPlGH.Even.Direct.White.WhiteBigonChordConfig

/-!
# The inner sides of the two strips of a white bigon read as one chord

See Theorem 14.10. The face clause of the physical data (Section 14) puts the outer ribbon of every
strip on a stem in the face after
its black dart, read from the mate of that dart. The strip on the stem of the deleted `Q` of a chord (`ChordAt`) reads
its leg from the corner, so its outer ribbon is its inner side `w`, which lies in the face of `pair qD`, the white bigon
(`ChordAt.inner`); the strip on the stem of the deleted `P` reads its leg from the root, its outer ribbon is its inner
side `u`, in the face of `pair pD`, the white bigon too (`ChordAt.innerP`). Both are read from the face clause of the
stems alone, with the outer sides `e₃`, `e₁` in the faces before the deleted corners (`ChordAt.sidesQ`,
`ChordAt.sidesP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : MacroState} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex} {root : ℕ → ℕ}
  {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {items : ℕ → List HostItem}
  {grafts : List GraftedDecoder} {ribbonFace : ℕ → ℕ}

/-- **The two sides of the strip on the deleted `Q` stem** (Section 14), from the face clause of the stems: read
from the corner, its inner side `w` lies in the white bigon, the face after the deleted `Q`, and its outer side `e₃` in
the face before it. -/
theorem ChordAt.sidesQ {rf : ℕ → ℕ}
    (faceStems : ∀ i ∈ M.blackDarts, ∀ link ∈ stem i, ∃ w ∈ M.darts, M.rot w = i ∧
      M.SameFace (M.pair i) (rf (if link.2.2.2 then link.2.1 else link.1)) ∧
      M.SameFace w (rf (if link.2.2.2 then link.1 else link.2.1)))
    {d e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (qB : M.bigonQ d ∈ M.blackDarts) :
    ∃ w' ∈ M.darts, M.rot w' = M.bigonQ d ∧ M.SameFace (M.pair (M.bigonQ d)) (rf w) ∧ M.SameFace w' (rf e₃) := by
  obtain ⟨w',hw',r,outer,inner⟩ := faceStems _ qB (w,e₃,legName (M.name (M.bigonQ d)),false)
    (by rw [C.stemQ]; exact List.mem_singleton_self _)
  exact ⟨w',hw',r,by simpa using outer,by simpa using inner⟩

/-- **The two sides of the strip on the deleted `P` stem** (Section 14), from the face clause of the stems: read
from the root, its inner side `u` lies in the white bigon, the face after the deleted `P`, and its outer side `e₁` in
the face before it. -/
theorem ChordAt.sidesP {rf : ℕ → ℕ}
    (faceStems : ∀ i ∈ M.blackDarts, ∀ link ∈ stem i, ∃ w ∈ M.darts, M.rot w = i ∧
      M.SameFace (M.pair i) (rf (if link.2.2.2 then link.2.1 else link.1)) ∧
      M.SameFace w (rf (if link.2.2.2 then link.1 else link.2.1)))
    {d e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (pB : M.bigonP d ∈ M.blackDarts) :
    ∃ w' ∈ M.darts, M.rot w' = M.bigonP d ∧ M.SameFace (M.pair (M.bigonP d)) (rf u) ∧ M.SameFace w' (rf e₁) := by
  obtain ⟨w',hw',r,outer,inner⟩ := faceStems _ pB (e₁,u,legName (M.name (M.bigonP d)),true)
    (by rw [C.stemP]; exact List.mem_singleton_self _)
  exact ⟨w',hw',r,by simpa using outer,by simpa using inner⟩

/-- **The inner side of the strip on the deleted `Q` stem lies in the bigon** (Theorem 14.10). -/
theorem ChordAt.inner
    (P : PhysicalData T M m hostIn legs detached physical old root stem fringe items grafts ribbonFace)
    {d e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (qB : M.bigonQ d ∈ M.blackDarts) : M.SameFace (M.pair (M.bigonQ d)) (ribbonFace w) :=
  (C.sidesQ P.faceStems qB).elim fun _ h => h.2.2.1

/-- **The inner side of the strip on the deleted `P` stem lies in the bigon** (Theorem 14.10). -/
theorem ChordAt.innerP
    (P : PhysicalData T M m hostIn legs detached physical old root stem fringe items grafts ribbonFace)
    {d e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (pB : M.bigonP d ∈ M.blackDarts) : M.SameFace (M.pair (M.bigonP d)) (ribbonFace u) :=
  (C.sidesP P.faceStems pB).elim fun _ h => h.2.2.1

end SymPlGH.Record.Direct
