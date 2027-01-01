module

public import SymPlGH.Problem.Odd.OddDerivativeCubeTensor
public import SymPlGH.Problem.Odd.OddDerivativeCubeAffine
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.DirectSum.AddChar
public import Mathlib.Algebra.Field.ModEq

/-!
# Character orthogonality at the six derivative-cube faces

Each face has two positive and two negative incident corners. A
unit exponent on the fixed prime group makes its exact face sum a
constant times the indicator of the signed additive relation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube

open SymPlGH.TwoSorted.StarCube (Face Corner Axis Arm armFace evenCorner)
open scoped Classical BigOperators

/-- Each face arm in even-even-odd-odd order. -/
def orderedFaceArms (v : Face) : Fin 4 → Arm :=
  (![![(0,0),(6,0),(2,0),(4,0)],![(3,0),(5,0),(1,0),(7,0)],
    ![(0,1),(5,1),(1,1),(4,1)],![(3,1),(6,1),(2,1),(7,1)],
    ![(0,2),(3,2),(1,2),(2,2)],![(5,2),(6,2),(4,2),(7,2)]] : Face → Fin 4 → Arm) v

/-- The ordered list of the four arms at a cube face is injective. -/
theorem orderedFaceArms_injective (v : Face) : Function.Injective (orderedFaceArms v) := by
  fin_cases v <;> decide

/-- The ordered arms at a face are exactly the arms lying on that face. -/
theorem orderedFaceArms_image (v : Face) :
    Finset.univ.image (orderedFaceArms v) = Finset.univ.filter (fun e : Arm => armFace e.1 e.2 = v) := by
  fin_cases v <;> decide

/-- All four ordered arms at a face run along the same axis. -/
theorem orderedFaceArms_axis :
    ∀ (v : Face) (i : Fin 4), (orderedFaceArms v i).2 = (orderedFaceArms v 0).2 := by
  decide

/-- The first two ordered arms at a face start at even corners and the last two at odd corners. -/
theorem orderedFaceArms_parity :
    ∀ (v : Face) (i : Fin 4), evenCorner (orderedFaceArms v i).1 = decide (i < 2) := by
  decide

/-- The sign-weighted additive defect at a face. -/
def faceDefect {A : Type*} [AddCommGroup A] (v : Face) (state : Corner → A) : A :=
  (state (orderedFaceArms v 0).1 + state (orderedFaceArms v 1).1) -
    (state (orderedFaceArms v 2).1 + state (orderedFaceArms v 3).1)

/-- A corner state satisfies the face law exactly when every face defect vanishes. -/
theorem faceDefect_eq_zero_iff_faceLaw {A : Type*} [AddCommGroup A] (state : Corner → A) :
    (∀ v, faceDefect v state = 0) ↔ FaceLaw state := by
  constructor
  · intro all
    exact ⟨sub_eq_zero.mp (all 0),sub_eq_zero.mp (all 1),sub_eq_zero.mp (all 2),
      sub_eq_zero.mp (all 3),sub_eq_zero.mp (all 4),sub_eq_zero.mp (all 5)⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩ v
    fin_cases v
    · exact sub_eq_zero.mpr h0
    · exact sub_eq_zero.mpr h1
    · exact sub_eq_zero.mpr h2
    · exact sub_eq_zero.mpr h3
    · exact sub_eq_zero.mpr h4
    · exact sub_eq_zero.mpr h5

variable {A : Type*} [AddCommGroup A] [Fintype A]

end SymPlGH.TwoSorted.DerivativeCube
