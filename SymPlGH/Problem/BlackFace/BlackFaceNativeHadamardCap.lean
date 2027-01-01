module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeWireTrace
public import SymPlGH.Problem.Marked.MarkedSignedEqualityPath

/-!
# Native checkerboard evaluation caps from a torsion Hadamard block

The signed equality paths supply the two opposite port currents
on the same left shore. Viewing one such path as an evaluation
cap preserves its original graph and its scaled equality table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {grade : R.PortCurrent}
    (wire : MarkedRectangularOperator R (fun _ : Fin 1 => false) (fun _ : Fin 1 => false)
      (fun _ => grade) (fun _ => grade))

theorem left_wire_contour :
    operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) =
      (fun _ : Fin 2 => false) := by
  funext i
  fin_cases i <;> rfl

/-- Bend the logical split between input and output without
moving a physical port or changing its original marked graph. -/
def nativeFaceCapOfLeftWire : ResidueBoundaryGadget R (fun _ : Fin 2 => false) :=
  left_wire_contour ▸ wire.gadget

/-- The native face cap of a left wire is current-neutral on the false side after compensating its
    port current by `+grade` at port `0` and `-grade` at port `1`. -/
theorem nativeFaceCapOfLeftWire_compensated (j : Fin 2) :
    R.CurrentNeutral false
      ((nativeFaceCapOfLeftWire wire).portCurrent j + if j = 0 then grade else -grade) := by
  unfold nativeFaceCapOfLeftWire
  rw [ResidueBoundaryGadget.castMarkedWord_current]
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 from by decide) j with rfl | rfl
  · exact wire.entry (0 : Fin 1)
  · have atOne : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := Fin.ext rfl
    simpa only [atOne,one_ne_zero,ite_false,← sub_eq_add_neg] using wire.exit (0 : Fin 1)

/-- The new reading is the original left wire entry with its
same first and second physical pins. -/
theorem nativeFaceCapOfLeftWire_read (x y : Fin l) :
    (nativeFaceCapOfLeftWire wire).tensor ![.inl x,.inl y] =
      wire.table (fun _ => .inl y) (fun _ => .inl x) := by
  unfold nativeFaceCapOfLeftWire
  rw [ResidueBoundaryGadget.castMarkedWord_tensor]
  change wire.gadget.tensor ![.inl x,.inl y] =
    wire.gadget.tensor (operatorContour (fun _ : Fin 1 => .inl x) (fun _ : Fin 1 => .inl y))
  congr 1
  funext i
  fin_cases i <;> rfl

variable {d : ℕ} {Q : Presentation d d}
    (S : ResiduePalette Q)
    (period : ℕ) (positive : 0 < period) (right : S.rightOrder ∣ period) (left : S.leftOrder ∣ period)
    (torsion : ∀ x y, Q.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => Q.field.complexEmbedding (Q.block x y)))

include period positive right left torsion hadamard in
/-- Both choices of the unit grade have actual native cap
witnesses in the original palette. Each cap has scale `d²`. -/
theorem exists_nativeFaceCap_of_hadamard (sign : Bool) :
    let signedGrade : S.PortCurrent := if sign then 1 else -1
    ∃ cap : ResidueBoundaryGadget S (fun _ : Fin 2 => false),
      (∀ j : Fin 2, S.CurrentNeutral false (cap.portCurrent j + if j = 0 then signedGrade else -signedGrade)) ∧
      ∀ x y : Fin d, cap.tensor ![.inl x,.inl y] = (d : Q.field.K)^2 * (if x = y then 1 else 0) := by
  obtain ⟨forward,back,forwardRead,backRead⟩ :=
    exists_signedLeftPaths_of_hadamard S period positive right left torsion hadamard
  have prepare {g : S.PortCurrent} (G : MarkedRectangularOperator S (fun _ : Fin 1 => false)
      (fun _ : Fin 1 => false) (fun _ => g) (fun _ => g))
      (read : ∀ x y : Fin d ⊕ Fin d,
        G.table (fun _ => y) (fun _ => x) = if y = x ∧ shoreSide x = false then (d : Q.field.K)^2 else 0) :
      ∃ cap : ResidueBoundaryGadget S (fun _ : Fin 2 => false),
        (∀ j : Fin 2, S.CurrentNeutral false (cap.portCurrent j + if j = 0 then g else -g)) ∧
        ∀ x y : Fin d, cap.tensor ![.inl x,.inl y] = (d : Q.field.K)^2 * (if x = y then 1 else 0) := by
    refine ⟨nativeFaceCapOfLeftWire G,nativeFaceCapOfLeftWire_compensated G,?_⟩
    intro x y
    rw [nativeFaceCapOfLeftWire_read,read]
    by_cases same : x = y
    · simp [same,shoreSide]
    · simp [same,Ne.symm same,shoreSide]
  cases sign
  · exact prepare back backRead
  · exact prepare forward forwardRead

end SymPlGH.Record
