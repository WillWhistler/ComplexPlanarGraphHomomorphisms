module

public import SymPlGH.Problem.NativeSeam.NativeSeamExteriorPieceRead
public import SymPlGH.Problem.NativeSeam.NativeSeamSharedExterior

/-!
# Replace a region on its original exterior wire names
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamGraph

open SymPlGH.TwoSorted.NativeSourceOneRoster
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
theorem scaledContraction_eq_zero_of_region {C W : Type} [Fintype C] [Fintype W] {Port : C → Type}
    (graph : NativeSeamGraph P Port W) (inside : Set W) (region : Finset C)
    (closed : ∀ c ∉ region, ∀ p, graph.seam c p ∉ inside)
    (factor : P.field.K) (zero : ∀ a, factor * graph.cutInsideTensor inside region a = 0) :
    factor * graph.tensorContraction = 0 := by
  by_cases pins : Nonempty (graph.CutInterior inside)
  · rw [graph.tensorContraction_atCut inside region closed (Classical.choice pins),
      cutTensorContraction,Finset.mul_sum]
    exact Finset.sum_eq_zero (fun a _ => by rw [mul_left_comm,zero a,mul_zero])
  · let : IsEmpty graph.SharedAssignment := ⟨fun a => pins ⟨(graph.cutColourChart inside a).2⟩⟩
    rw [tensorContraction,Fintype.sum_empty,mul_zero]


variable {X Y W V : Type} [Fintype X] [Fintype Y] [Fintype W] [Fintype V]
  {XPort : X → Type} {YPort : Y → Type}
  (oldSeam : ∀ c, XPort c → W) (newSeam : ∀ c, YPort c → V)
  (oldShore : W → Bool) (newShore : V → Bool)
  (oldPieces : ∀ c, NativeOrderedRailPiece R (XPort c) (oldShore ∘ oldSeam c))
  (newPieces : ∀ c, NativeOrderedRailPiece R (YPort c) (newShore ∘ newSeam c))
  (insideBefore : Set W) (insideAfter : Set V) (oldRegion : Finset X) (newRegion : Finset Y)
  (named : {w : W // w ∉ insideBefore} ≃ {v : V // v ∉ insideAfter})
  (sameShore : ∀ w, newShore (named w).val = oldShore w.val)

local notation "Before" => NativeSeamGraph.ofOrderedPieces oldSeam oldShore oldPieces
local notation "After" => NativeSeamGraph.ofOrderedPieces newSeam newShore newPieces
local notation "OldPiece" => {c : X // c ∉ oldRegion}
local notation "NewPiece" => {c : Y // c ∉ newRegion}
local notation "ExteriorColours" => cutExteriorOfWireNames (Before) (After) insideBefore insideAfter named sameShore
omit [Fintype X] [Fintype Y] [Fintype W] [Fintype V] in
theorem newSeamsOutside
    (retained : OldPiece ≃ NewPiece)
    (socket : ∀ c : OldPiece, XPort c.val ≃ YPort (retained c).val)
    (outside : ∀ (c : OldPiece) (p : XPort c.val), oldSeam c.val p ∉ insideBefore)
    (seams : ∀ (c : OldPiece) (p : XPort c.val),
      newSeam (retained c).val (socket c p) = (named ⟨oldSeam c.val p,outside c p⟩).val) :
    ∀ c ∉ newRegion, ∀ p, newSeam c p ∉ insideAfter := by
  intro c off
  obtain ⟨d,exactSite⟩ := retained.surjective ⟨c,off⟩
  have kept (p : YPort (retained d).val) : newSeam (retained d).val p ∉ insideAfter := by
    obtain ⟨q,rfl⟩ := (socket d).surjective p
    rw [seams d q]
    exact (named ⟨oldSeam d.val q,outside d q⟩).property
  rw [exactSite] at kept
  exact kept

/-- The named retained pieces agree on the same typed colours. It
is enough to compare the local values where those pieces contribute. -/
theorem tensorContraction_replace_atNamedExterior_onSupport
    (oldBase : (Before).CutInterior insideBefore) (newBase : (After).CutInterior insideAfter)
    (retained : OldPiece ≃ NewPiece)
    (socket : ∀ c : OldPiece, XPort c.val ≃ YPort (retained c).val)
    (outside : ∀ (c : OldPiece) (p : XPort c.val), oldSeam c.val p ∉ insideBefore)
    (seams : ∀ (c : OldPiece) (p : XPort c.val),
      newSeam (retained c).val (socket c p) = (named ⟨oldSeam c.val p,outside c p⟩).val)
    (kept : ∀ c : OldPiece,
      let typed (p : XPort c.val) := (congrArg newShore (seams c p)).trans (sameShore ⟨oldSeam c.val p,outside c p⟩)
      newPieces (retained c).val = (oldPieces c.val).renameSocketType (socket c) typed)
    (factor : P.field.K)
    (atRegion : ∀ a : (Before).CutExterior insideBefore,
      (Before).cutExteriorWeight insideBefore oldRegion oldBase a ≠ 0 →
      (Before).cutInsideTensor insideBefore oldRegion a =
        factor * (After).cutInsideTensor insideAfter newRegion ((ExteriorColours) a)) :
    (Before).tensorContraction = factor * (After).tensorContraction := by
  refine tensorContraction_replace_atExterior_onSupport (Before) (After) insideBefore insideAfter oldRegion newRegion
    oldBase newBase (ExteriorColours) retained (fun c off p => outside ⟨c,off⟩ p)
    (newSeamsOutside oldSeam newSeam insideBefore insideAfter oldRegion newRegion named retained socket outside seams)
    ?_ factor atRegion
  intro a c
  exact entranceLocalTensor_atUnchangedExteriorPiece oldSeam newSeam oldShore newShore oldPieces newPieces
    insideBefore insideAfter named sameShore c.val (retained c).val (socket c) (outside c) (seams c)
    a oldBase newBase (kept c)


/-- The retained ordered pieces and their named sockets determine the
unchanged exterior factors. A pointwise paid replacement on these
same exterior colours gives the corresponding whole contraction. -/
theorem tensorContraction_replace_atNamedExterior
    (retained : OldPiece ≃ NewPiece)
    (socket : ∀ c : OldPiece, XPort c.val ≃ YPort (retained c).val)
    (outside : ∀ (c : OldPiece) (p : XPort c.val), oldSeam c.val p ∉ insideBefore)
    (seams : ∀ (c : OldPiece) (p : XPort c.val),
      newSeam (retained c).val (socket c p) = (named ⟨oldSeam c.val p,outside c p⟩).val)
    (kept : ∀ c : OldPiece,
      let typed (p : XPort c.val) := (congrArg newShore (seams c p)).trans (sameShore ⟨oldSeam c.val p,outside c p⟩)
      newPieces (retained c).val = (oldPieces c.val).renameSocketType (socket c) typed)
    (factor : P.field.K)
    (atRegion : ∀ a : (Before).CutExterior insideBefore,
      (Before).cutInsideTensor insideBefore oldRegion a =
        factor * (After).cutInsideTensor insideAfter newRegion ((ExteriorColours) a)) :
    (Before).tensorContraction = factor * (After).tensorContraction := by
  have oldClosed : ∀ c ∉ oldRegion, ∀ p, (Before).seam c p ∉ insideBefore :=
    fun c hc p => outside ⟨c,hc⟩ p
  have newClosed : ∀ c ∉ newRegion, ∀ p, (After).seam c p ∉ insideAfter :=
    newSeamsOutside oldSeam newSeam insideBefore insideAfter oldRegion newRegion named retained socket outside seams
  by_cases old_pins : Nonempty ((Before).CutInterior insideBefore)
  · by_cases newPins : Nonempty ((After).CutInterior insideAfter)
    · exact tensorContraction_replace_atNamedExterior_onSupport oldSeam newSeam oldShore newShore oldPieces newPieces
        insideBefore insideAfter oldRegion newRegion named sameShore (Classical.choice old_pins) (Classical.choice newPins)
        retained socket outside seams kept factor (fun a _ => atRegion a)
    · let : IsEmpty ((After).CutInterior insideAfter) := not_nonempty_iff.mp newPins
      have newZero (b : (After).CutExterior insideAfter) :
          (After).cutInsideTensor insideAfter newRegion b = 0 := by rw [cutInsideTensor,Fintype.sum_empty]
      have oldZero := scaledContraction_eq_zero_of_region (Before) insideBefore oldRegion oldClosed 1
        (fun a => by rw [one_mul,atRegion,newZero,mul_zero])
      rw [one_mul] at oldZero
      exact oldZero.trans (scaledContraction_eq_zero_of_region (After) insideAfter newRegion newClosed factor
        (fun b => by rw [newZero,mul_zero])).symm
  · let : IsEmpty ((Before).CutInterior insideBefore) := not_nonempty_iff.mp old_pins
    have oldZero (a : (Before).CutExterior insideBefore) :
        (Before).cutInsideTensor insideBefore oldRegion a = 0 := by rw [cutInsideTensor,Fintype.sum_empty]
    have wholeOld := scaledContraction_eq_zero_of_region (Before) insideBefore oldRegion oldClosed 1
      (fun a => by rw [oldZero,mul_zero])
    rw [one_mul] at wholeOld
    refine wholeOld.trans (scaledContraction_eq_zero_of_region (After) insideAfter newRegion newClosed factor ?_).symm
    intro b
    obtain ⟨a,rfl⟩ := (ExteriorColours).surjective b
    exact (atRegion a).symm.trans (oldZero a)

end SymPlGH.TwoSorted.NativeSeamGraph
