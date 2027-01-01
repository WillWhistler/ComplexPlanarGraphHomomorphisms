module

public import SymPlGH.Source.Map.MapFaceDualCode

/-!
# Side propagation along a numbered map

A face step preserves the side of a rim. The paired dart reverses the side
exactly on a marked rim edge. An absolute side read needs a seed in the
same component, since a disjoint drawing can sit on either side.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- Interleave the two states belonging to each original dart. -/
def rimSideNumber (code : MapCode) : (Fin code.dartCount × Bool) ≃ Fin (code.dartCount * 2) :=
  ((Equiv.refl (Fin code.dartCount)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

/-- The rim side `(d, s)` is numbered `2d + s`. -/
@[simp] theorem rimSideNumber_val (code : MapCode) (dart : Fin code.dartCount) (side : Bool) :
    (code.rimSideNumber (dart, side)).val = 2 * dart.val + side.toNat := by
  cases side
  · change 0 + 2 * dart.val = 2 * dart.val + 0
    omega
  · change 1 + 2 * dart.val = 2 * dart.val + 1
    omega

/-- Use the face walk for the first transition and the marked edge crossing
for the second. Only the latter can change the side bit. -/
def rimSideCover (code : MapCode) (rim : Fin code.dartCount → Bool) : MapCode where
  dartCount := code.dartCount * 2
  rotation := fun index =>
    let (dart, side) := code.rimSideNumber.symm index
    code.rimSideNumber (code.faceRotation dart, side)
  pairing := fun index =>
    let (dart, side) := code.rimSideNumber.symm index
    code.rimSideNumber (code.pairing dart, side ^^ rim dart)

/-- The rim side cover rotates by face rotation keeping the side. -/
@[simp] theorem rimSideCover_rotation (code : MapCode) (rim : Fin code.dartCount → Bool)
    (dart : Fin code.dartCount) (side : Bool) :
    (code.rimSideCover rim).rotation (code.rimSideNumber (dart, side)) =
      code.rimSideNumber (code.faceRotation dart, side) := by
  simp [rimSideCover]

/-- The rim side cover pairs flipping the side at rim darts. -/
@[simp] theorem rimSideCover_pairing (code : MapCode) (rim : Fin code.dartCount → Bool)
    (dart : Fin code.dartCount) (side : Bool) :
    (code.rimSideCover rim).pairing (code.rimSideNumber (dart, side)) =
      code.rimSideNumber (code.pairing dart, side ^^ rim dart) := by
  simp [rimSideCover]

/-- Local rules for the side of the face incident to a dart. -/
structure RimSide (code : MapCode) (rim : Fin code.dartCount → Bool) where
  inside : Fin code.dartCount → Bool
  face (dart) : inside (code.faceRotation dart) = inside dart
  edge (dart) : inside (code.pairing dart) = (inside dart ^^ rim dart)

namespace RimSide

variable {code : MapCode} {rim : Fin code.dartCount → Bool} (side : code.RimSide rim)

private def agrees (index : Fin (code.dartCount * 2)) : Prop :=
  let (dart, bit) := code.rimSideNumber.symm index
  bit = side.inside dart

private theorem agrees_number (dart : Fin code.dartCount) (bit : Bool) :
    side.agrees (code.rimSideNumber (dart, bit)) ↔ bit = side.inside dart := by
  simp [agrees]

private theorem agrees_step {start target : Fin (code.dartCount * 2)}
    (step : (code.rimSideCover rim).ComponentStep start target)
    (marked : side.agrees start) : side.agrees target := by
  obtain ⟨⟨dart, bit⟩, rfl⟩ := code.rimSideNumber.surjective start
  have bitExact := (side.agrees_number dart bit).mp marked
  subst bit
  rcases step with face | edge
  · rw [← face, rimSideCover_rotation, side.agrees_number, side.face]
  · rw [← edge, rimSideCover_pairing, side.agrees_number, side.edge]

private theorem reach_projects {start target : Fin (code.dartCount * 2)}
    (path : Relation.ReflTransGen (code.rimSideCover rim).ComponentStep start target) :
    Relation.EqvGen code.FaceDualStep
      (code.rimSideNumber.symm start).1 (code.rimSideNumber.symm target).1 := by
  induction path with
  | refl => exact .refl _
  | @tail first last _ step earlier =>
    apply earlier.trans
    apply Relation.EqvGen.rel
    obtain ⟨⟨dart, bit⟩, rfl⟩ := code.rimSideNumber.surjective first
    rcases step with face | edge
    · rw [← face, rimSideCover_rotation]
      simp [FaceDualStep]
    · rw [← edge, rimSideCover_pairing]
      simp [FaceDualStep]

/-- The full lift from a correctly marked seed contains exactly the correct
side above each dart in its original component. -/
theorem mem_reachableFrom_iff (well : code.WellFormed)
    (start target : Fin code.dartCount) (bit : Bool) :
    code.rimSideNumber (target, bit) ∈
        (code.rimSideCover rim).reachableFrom (code.rimSideNumber (start, side.inside start)) ↔
      Relation.EqvGen code.FaceDualStep start target ∧ bit = side.inside target := by
  refine ((code.rimSideCover rim).mem_reachableFrom_iff_reflTransGen
    (code.rimSideNumber (start, side.inside start)) (code.rimSideNumber (target, bit))).trans ?_
  constructor
  · intro path
    refine ⟨?_, (side.agrees_number target bit).mp ?_⟩
    · simpa using reach_projects path
    · have preserve {last : Fin (code.dartCount * 2)}
          (walk : Relation.ReflTransGen (code.rimSideCover rim).ComponentStep
            (code.rimSideNumber (start, side.inside start)) last) : side.agrees last := by
        induction walk with
        | refl => exact (side.agrees_number _ _).mpr rfl
        | tail _ step prior => exact side.agrees_step step prior
      exact preserve path
  · rintro ⟨connected, rfl⟩
    have walk : Relation.ReflTransGen code.faceDualCode.ComponentStep start target :=
      ((code.faceDualCode).mem_reachableFrom_iff_reflTransGen _ _).mp
        ((code.faceDualCode_reachableFrom_iff well start target).mpr connected)
    clear connected
    induction walk with
    | refl => exact .refl
    | @tail prior next _ step earlier =>
      apply earlier.tail
      rcases step with face | edge
      · left
        rw [rimSideCover_rotation, ← face]
        exact congrArg (fun bit => code.rimSideNumber (code.faceRotation prior, bit))
          (side.face prior).symm
      · right
        rw [rimSideCover_pairing, ← edge]
        exact congrArg (fun bit => code.rimSideNumber (code.pairing prior, bit))
          (side.edge prior).symm

end RimSide
end SymPlGH.Source.MapCode
