module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF2ActualBoundary
public import SymPlGH.Bridge.OuterPairContractionKernel

/-!
# Degree-four F₂ as two parallel binary paths between EQ₄ vertices

Two actual left EQ₄ corollas are connected by two named right binary
generators. Each generator attaches to one upper port; two adjacent
wrap closures connect its free end to the corresponding lower port.
The ordered surviving ports are upper-left, upper-right, lower-left,
lower-right. The planar certificate is carried by the physical
boundary operations, and the table is the exact printed F₂ transfer.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement
open SymPlGH.Diagram.HalfEdge
variable {K : Type} [Field K]

/-- The `EQ₄` vertex as a boundary. -/
def guoWilliamsF2DegreeFourEq (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 4 => true) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    (guoWilliamsF2Palette a b) false
    (⟨4, by simp [guoWilliamsF2Palette, caiFuBoundedCopyPalette, paletteSide]⟩)
    4 (by simp [guoWilliamsF2Palette, caiFuBoundedCopyPalette,
      paletteSide, List.get_eq_getElem, List.getElem_map,
      List.getElem_range, caiFuCopySignature])

/-- `EQ₄` with one generator edge attached. -/
def guoWilliamsF2DegreeFourFirst (a b : K) :=
  (guoWilliamsF2DegreeFourEq a b).attachTwoPortAtLast
    (guoWilliamsF2GeneratorBoundary a b) (by decide)

/-- `EQ₄` with two generator edges attached. -/
def guoWilliamsF2DegreeFourSecond (a b : K) :=
  (guoWilliamsF2DegreeFourFirst a b).attachTwoPortAtLast
    (guoWilliamsF2GeneratorBoundary a b) (by decide)

/-- `guoWilliamsF2DegreeFourSecond` and a further `EQ₄` side by side. -/
def guoWilliamsF2DegreeFourPair (a b : K) :=
  (guoWilliamsF2DegreeFourSecond a b).juxtapose (guoWilliamsF2DegreeFourEq a b)

/-- The pair with one adjacent pair of ports joined. -/
def guoWilliamsF2DegreeFourClosedFirst (a b : K) :=
  (guoWilliamsF2DegreeFourPair a b).closeAdjacentCanonical
    (7 : Fin 8) (0 : Fin 8) (6 : Fin 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The pair with both adjacent pairs of ports joined. -/
def guoWilliamsF2DegreeFourClosedSecond (a b : K) :=
  (guoWilliamsF2DegreeFourClosedFirst a b).closeAdjacentCanonical
    (5 : Fin 6) (0 : Fin 6) (4 : Fin 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Degree-four `F₂` as a four-port planar boundary: two parallel binary paths between `EQ₄`
    vertices. -/
def guoWilliamsF2DegreeFourActualBoundary (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 4 => true) :=
  (guoWilliamsF2DegreeFourClosedSecond a b).relabelColour (by
    funext i
    fin_cases i <;> decide)

/-- The first closed degree-four `F2` gadget contracts the second gadget with the equality on one
    edge. -/
theorem guoWilliamsF2DegreeFourClosedFirst_value (a b : K)
    (w u v x y q : Fin 2) :
    (guoWilliamsF2DegreeFourClosedFirst a b).sourceValue ![w, u, v, x, y, q] =
      ∑ z : Fin 2,
        (guoWilliamsF2DegreeFourSecond a b).sourceValue ![z, w, u, v] *
          (guoWilliamsF2DegreeFourEq a b).sourceValue ![x, y, q, z] := by
  rw [guoWilliamsF2DegreeFourClosedFirst, PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  change contractBoundaryPair (guoWilliamsF2DegreeFourPair a b).sourceValue
    (wrapPairFirst 6) (wrapPairSecond 6)
    (![w,u,v,x,y,q] ∘ Encoding.FinRemoval.removeTwoEquivOfDistinct
      (wrapPairFirst 6) (wrapPairSecond 6) (wrapPair_distinct 6)) = _
  rw [wrapPair_contract_value]
  simp only [guoWilliamsF2DegreeFourPair, PaletteFormalBoundary.sourceValue_juxtapose,
    juxtaposeBoundaryTensor]
  have hleft (z : Fin 2) :
      (Fin.cons z (Fin.snoc ![w,u,v,x,y,q] z) ∘ Fin.castAdd 4) =
        ![z,w,u,v] := by
    funext i
    fin_cases i <;> rfl
  have hright (z : Fin 2) :
      (Fin.cons z (Fin.snoc ![w,u,v,x,y,q] z) ∘ Fin.natAdd 4) =
        ![x,y,q,z] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hleft, hright]


/-- The `EQ₄` corolla of the degree-four `F₂` palette has the four-port equality as its value. -/
theorem guoWilliamsF2DegreeFourEq_sourceValue (a b : K) :
    (guoWilliamsF2DegreeFourEq a b).sourceValue =
      (caiFuCopySignature (F := K) 4).table := by
  funext ports
  rw [guoWilliamsF2DegreeFourEq,
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue]
  rfl

/-- The actual degree-four `F₂` boundary has the degree-four port tensor as its value. -/
theorem guoWilliamsF2DegreeFourActualBoundary_value (a b : K) (u v x y : Fin 2) :
    (guoWilliamsF2DegreeFourActualBoundary a b).sourceValue ![u,v,x,y] =
      guoWilliamsF2PortTensor 4 a b ![u,v] ![x,y] := by
  rw [guoWilliamsF2DegreeFourActualBoundary, PaletteFormalBoundary.sourceValue_relabelColour,
    guoWilliamsF2DegreeFourClosedSecond, PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  change contractBoundaryPair (guoWilliamsF2DegreeFourClosedFirst a b).sourceValue
    (wrapPairFirst 4) (wrapPairSecond 4)
    (![u,v,x,y] ∘ Encoding.FinRemoval.removeTwoEquivOfDistinct
      (wrapPairFirst 4) (wrapPairSecond 4) (wrapPair_distinct 4)) = _
  rw [wrapPair_contract_value]
  have houter (z : Fin 2) :
      Fin.cons z (Fin.snoc ![u,v,x,y] z) = ![z,u,v,x,y,z] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [houter]
  simp only [guoWilliamsF2DegreeFourClosedFirst_value]
  simp only [guoWilliamsF2DegreeFourSecond,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtLast,
    PaletteFormalBoundary.twoPortLastContract]
  simp only [guoWilliamsF2DegreeFourFirst,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtLast,
    PaletteFormalBoundary.twoPortLastContract]
  simp only [guoWilliamsF2DegreeFourEq_sourceValue,
    guoWilliamsF2GeneratorBoundary_sourceValue]
  fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;>
    simp [caiFuCopySignature, guoWilliamsF2PortTensor,
      guoWilliamsGenerator, funext_iff, Fin.forall_fin_succ] <;> ring


end SymPlGH.Bridge
