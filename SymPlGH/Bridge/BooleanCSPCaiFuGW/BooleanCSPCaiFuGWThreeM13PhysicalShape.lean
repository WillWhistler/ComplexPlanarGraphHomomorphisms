module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeM13SpinNetwork
public import SymPlGH.Source.Map.MapReachUntil

/-!
# Literal open shape of Kowalczyk's cubic gadget 13

The vertex roster is, in order: top binary generator, top EQ₃,
upper-left and upper-right generators, middle-left and middle-right
EQ₃, horizontal generator, lower-left and lower-right generators,
bottom EQ₃.  Paired flags are edge-major; the last two pairs meet
the top and bottom external ports.  The local port order follows the
clockwise drawing of thesis Fig. 3.4(d).
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram

/-- Literal edge-major open shape.  The eleven nonboundary graph edges
are exactly the six generator links after EQ₃ contraction; the two
external edges expose top generator and bottom EQ₃ respectively. -/
def kowalczykDegreeThreeM13Shape : ShapeCode where
  flag_count := 26
  vertexCount := 10
  boundaryCount := 2
  attach := ![
    Sum.inl 0, Sum.inl 1,
    Sum.inl 1, Sum.inl 2,
    Sum.inl 1, Sum.inl 3,
    Sum.inl 2, Sum.inl 4,
    Sum.inl 3, Sum.inl 5,
    Sum.inl 4, Sum.inl 6,
    Sum.inl 6, Sum.inl 5,
    Sum.inl 4, Sum.inl 7,
    Sum.inl 5, Sum.inl 8,
    Sum.inl 7, Sum.inl 9,
    Sum.inl 8, Sum.inl 9,
    Sum.inl 0, Sum.inr 0,
    Sum.inl 9, Sum.inr 1]
  pairing := ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,
    15,14,17,16,19,18,21,20,23,22,25,24]
  arity := ![2,3,2,2,3,3,2,2,2,3]
  portFlag := fun v p => Fin.ofNat 26
    (((![([22,0] : List ℕ), [1,4,2], [3,6], [5,8],
      [7,10,14], [9,16,13], [12,11], [15,18],
      [17,20], [19,21,24]] : Fin 10 → List ℕ) v).getD p.val 0)
  boundaryFlag := ![23,25]
  circles := 0

/-- The degree-three `M13` shape is well formed. -/
theorem kowalczykDegreeThreeM13Shape_wellFormed :
    kowalczykDegreeThreeM13Shape.WellFormed := by
  decide

/-- The rotation of the 26 flags of gadget 13. -/
def kowalczykDegreeThreeM13Rotation : Equiv.Perm (Fin 26) where
  toFun := ![22,2,4,6,1,8,3,14,5,13,7,12,11,16,
    10,18,9,20,15,24,17,19,0,25,21,23]
  invFun := ![22,4,1,6,2,8,3,10,5,16,14,12,11,9,
    7,18,13,20,15,21,17,24,0,25,19,23]
  left_inv := by decide
  right_inv := by decide

/-- Gadget 13 as an embedded shape code. -/
def kowalczykDegreeThreeM13Embedded :
    SymPlGH.Source.EmbeddedShapeCode where
  shape := kowalczykDegreeThreeM13Shape
  rotation := kowalczykDegreeThreeM13Rotation

/-- The embedded `M13` gadget is well formed. -/
theorem kowalczykDegreeThreeM13Embedded_wellFormed :
    kowalczykDegreeThreeM13Embedded.WellFormed := by
  decide

set_option maxRecDepth 4096 in
/-- The embedded `M13` gadget has genus zero. -/
theorem kowalczykDegreeThreeM13Embedded_outerPlane :
    kowalczykDegreeThreeM13Embedded.toMapCode.HasTotalGenus 0 := by
  have hwellFormed : kowalczykDegreeThreeM13Embedded.toMapCode.WellFormed := by decide +kernel
  have hcomponents := SymPlGH.Source.MapCode.componentCount_eq_one_of_connected _
    (SymPlGH.Source.MapCode.connected_of_reachUntil _ hwellFormed (by decide) (by decide +kernel)) (by decide)
  refine ⟨hwellFormed, ?_⟩
  rw [hcomponents]
  decide +kernel

/-- The canonical map of the degree-three `M13` shape is plane with the boundary on the outer face. -/
theorem kowalczykDegreeThreeM13Shape_outerPlane :
    (SymPlGH.Source.canonicalMap
      kowalczykDegreeThreeM13Shape
      kowalczykDegreeThreeM13Shape_wellFormed).HasTotalGenus 0 := by
  have heq := SymPlGH.Source.toMapCode_eq_canonicalMap
    kowalczykDegreeThreeM13Embedded
    kowalczykDegreeThreeM13Embedded_wellFormed
  exact heq ▸ kowalczykDegreeThreeM13Embedded_outerPlane

end SymPlGH.Bridge
