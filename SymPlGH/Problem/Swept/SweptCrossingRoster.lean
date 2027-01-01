module

public import SymPlGH.Problem.Swept.SweptLinearCrossing

/-!
# Complete named crossing roster in a common segment chart

Every original trace is read by its own finite segment row in the
common chart. Crossings are addressed by both original labels and
both segment indices.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set

/-- Exact support read for one bank of old traces or new fingers.
The segment rows describe the traces written in the argument,
including the case of a separately supplied replacement bank. -/
structure SweptSegmentChart (C : Plane ≃ₜ Plane) {ι : Type*} (trace : ι → Set Plane) where
  count : ι → ℕ
  piece : ∀ i, Fin (count i) → SweptLinearPiece
  read : ∀ i, trace i = C '' ⋃ j, (piece i j).support

namespace SweptSegmentChart

variable {ι κ : Type*} {C : Plane ≃ₜ Plane} {first : ι → Set Plane} {second : κ → Set Plane}
    (A : SweptSegmentChart C first) (B : SweptSegmentChart C second)

/-- The addresses of the pieces of a subdivision: a segment and a piece index. -/
abbrev Address : Type _ := Σ i, Fin (A.count i)

/-- The piece at an address. -/
abbrev segmentAt (a : A.Address) := A.piece a.1 a.2

variable [Fintype ι] [Fintype κ]

/-- The addresses of all interior transverse contacts. -/
noncomputable def crossings : Finset (A.Address × B.Address) :=
  letI := Classical.propDecidable
  Finset.univ.filter fun p => Nonempty (SweptLinearPiece.Contact (A.segmentAt p.1) (B.segmentAt p.2))

/-- A pair of addresses is a crossing exactly when its segments meet. -/
theorem mem_crossings_iff {p : A.Address × B.Address} :
    p ∈ A.crossings B ↔ Nonempty (SweptLinearPiece.Contact (A.segmentAt p.1) (B.segmentAt p.2)) := by
  classical
  simp [crossings]

/-- The contact of a listed crossing pair. -/
noncomputable def contactAt {p : A.Address × B.Address} (listed : p ∈ A.crossings B) :
    SweptLinearPiece.Contact (A.segmentAt p.1) (B.segmentAt p.2) :=
  Classical.choice ((A.mem_crossings_iff B).mp listed)

/-- The point of a listed crossing in the plane. -/
noncomputable def crossingPoint {p : A.Address × B.Address} (listed : p ∈ A.crossings B) : Plane :=
  C (A.contactAt B listed).point

end SweptSegmentChart

end PlanarHom.MultiGraph
