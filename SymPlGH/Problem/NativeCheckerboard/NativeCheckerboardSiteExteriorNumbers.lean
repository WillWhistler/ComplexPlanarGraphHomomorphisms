module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteRosterExact
public import SymPlGH.Problem.BlackFace.BlackFaceSiteRailSlots
public import SymPlGH.Problem.NativeSeam.NativeSeamRosterCurrent

/-!
# Number the original exterior of a rooted site

The fine-colour input is followed by the indexed arm triples.
Within each triple the signed arm is followed by the two
face rails. Reanchoring at an exchanged outside word uses
the same slot indices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator NativeRailPiece
open SymPlGH.Record.CheckerboardBodyWire

def exteriorWireMap (n : ℕ) : Fin (1+checkerboardSiteArity n) → Option (CheckerboardBodyWire n) :=
  Fin.addCases (fun _ : Fin 1 => none)
    (fun (i : Fin (checkerboardSiteArity n)) => some (.inl ((checkerboardSiteTripleIndex n).symm i)))

/-- The original root colour followed by the original output contour. -/
def exteriorWire (n : ℕ) : Fin (1+checkerboardSiteArity n) ↪ Option (CheckerboardBodyWire n) where
  toFun := exteriorWireMap n
  inj' := by
    intro i j
    refine Fin.addCases (m := 1) (n := checkerboardSiteArity n) (fun a => ?_) (fun a => ?_) i <;>
      refine Fin.addCases (m := 1) (n := checkerboardSiteArity n) (fun b => ?_) (fun b => ?_) j <;>
      simp only [exteriorWireMap,Fin.addCases_left,Fin.addCases_right,Option.some.injEq,Sum.inl.injEq]
    · intro _
      exact congrArg (Fin.castAdd _) (Subsingleton.elim a b)
    · intro h; cases h
    · intro h; cases h
    · intro h
      exact congrArg (Fin.natAdd 1) ((checkerboardSiteTripleIndex n).symm.injective h)

/-- The root exterior position of the site carries no wire. -/
@[simp] theorem exteriorWire_root (n : ℕ) (i : Fin 1) :
    exteriorWire n (Fin.castAdd (checkerboardSiteArity n) i) = none := by
  change exteriorWireMap n _ = _
  simp only [exteriorWireMap,Fin.addCases_left]

/-- The exterior arm ports are output wires. -/
@[simp] theorem exteriorWire_arm (n : ℕ) (a : Fin (n+1)) (k : Fin 3) :
    exteriorWire n (Fin.natAdd 1 (checkerboardSiteTripleIndex n (a,k))) = some (output a k) := by
  change exteriorWireMap n _ = _
  simp only [exteriorWireMap,Fin.addCases_right,Equiv.symm_apply_apply,output]

/-- The exterior wires of the site are the operator contour of the empty root and the site outputs. -/
theorem exteriorWire_contour (n : ℕ) (i : Fin (1+checkerboardSiteArity n)) :
    exteriorWire n i = operatorContour (fun _ : Fin 1 => none) (some ∘ outputs n) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [exteriorWire_root,operatorContour,Fin.append_left,Function.comp_apply]
  · obtain ⟨⟨a,k⟩,rfl⟩ := (checkerboardSiteTripleIndex n).surjective j
    rw [exteriorWire_arm,operatorContour,Fin.append_right]
    exact congrArg some (checkerboardSitePins_at_triple n output a k).symm

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

/-- The exterior ports of the site layout. -/
def layoutExterior (n : ℕ) :
    Fin (1+checkerboardSiteArity n) ↪ ShoreVertices (names D n).layout.graph :=
  (names D n).layoutPorts ((exteriorWire n).trans ⟨Sum.inl,Sum.inl_injective⟩)

/-- Each exterior port has the rooted address of its wire. -/
theorem layoutExterior_number (n : ℕ) (i : Fin (1+checkerboardSiteArity n)) :
    localSocketNumber (layoutExterior D n i) = rootedAddress side n (exteriorWire n i) :=
  (names D n).layoutWire_number (exteriorWire n i)

/-- The root exterior vertex of the site layout has socket number `(side, 0)`. -/
theorem layoutExterior_root (n : ℕ) (i : Fin 1) :
    localSocketNumber (layoutExterior D n (Fin.castAdd (checkerboardSiteArity n) i)) = (side,0) := by
  rw [layoutExterior_number,exteriorWire_root,rootedAddress_root]

/-- The signed exterior vertex of the `a`-th triple has socket number `(side, a+1)`. -/
theorem layoutExterior_signed (n : ℕ) (a : Fin (n+1)) :
    localSocketNumber (layoutExterior D n (Fin.natAdd 1 (checkerboardSiteTripleIndex n (a,0)))) =
      (side,a.val+1) := by
  rw [layoutExterior_number,exteriorWire_arm,rootedAddress_signed]

/-- The face exterior vertex `k` of the `a`-th triple has a left socket number at offset `2a + k`
    within its face block. -/
theorem layoutExterior_face (n : ℕ) (a : Fin (n+1)) (k : Fin 2) :
    localSocketNumber (layoutExterior D n (Fin.natAdd 1 (checkerboardSiteTripleIndex n (a,k.succ)))) =
      (false,(if side then 0 else 1+(n+1))+(a.val+a.val)+k.val) := by
  rw [layoutExterior_number,exteriorWire_arm,rootedAddress_face]

end SymPlGH.Record.CheckerboardSiteCoupon
