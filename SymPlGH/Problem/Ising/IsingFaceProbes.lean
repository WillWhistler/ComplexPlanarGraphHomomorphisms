module

public import PlanarHom.CubeDirections
public import SymPlGH.Core.Finite.FiniteTupleKronecker
/-!
# Two-coordinate product probes

A signed rectangle is tested by a product dressing supported on
the four indicated words. The correlation on its two-coordinate
directions reduces to four literal terms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube unitBit flip_apply_ne flip_apply_same)
open SymPlGH
open scoped Classical BigOperators

variable {d : ℕ} {K : Type*} [Field K]

/-- Toggle the two named bits of the base word independently. -/
def faceWord (x : Cube d) (i j : Fin d) (v : Bool × Bool) : Cube d :=
  fun k => if k = i then (x k).xor v.1 else if k = j then (x k).xor v.2 else x k

/-- The face word of `x` at `(i, j)` with value `v` has coordinate `i` equal to `x i` xor `v.1`. -/
@[simp] theorem faceWord_first (x : Cube d) (i j : Fin d) (v : Bool × Bool) :
    faceWord x i j v i = (x i).xor v.1 := by simp [faceWord]

/-- For `i ≠ j`, the face word of `x` at `(i, j)` with value `v` has coordinate `j` equal to `x j`
    xor `v.2`. -/
@[simp] theorem faceWord_second (x : Cube d) (i j : Fin d) (other : i ≠ j) (v : Bool × Bool) :
    faceWord x i j v j = (x j).xor v.2 := by simp [faceWord,Ne.symm other]

/-- The face word keeps the other coordinates. -/
@[simp] theorem faceWord_off (x : Cube d) (i j k : Fin d) (left : k ≠ i) (right : k ≠ j)
    (v : Bool × Bool) : faceWord x i j v k = x k := by simp [faceWord,left,right]

/-- The face word of `x` with value `(false, false)` is `x`. -/
@[simp] theorem faceWord_zero (x : Cube d) (i j : Fin d) : faceWord x i j (false,false) = x := by
  funext k
  simp [faceWord]

end SymPlGH.IsingProbes
