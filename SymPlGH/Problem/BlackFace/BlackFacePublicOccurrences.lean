module

public import SymPlGH.Problem.Public.PublicBoundaryDiscHosts
public import SymPlGH.Problem.TwoSorted.TwoSortedBlock
public import SymPlGH.Problem.BlackFace.BlackFaceHostRead
public import SymPlGH.Problem.BlackFace.BlackFaceOriginalWireRead
public import SymPlGH.Problem.BlackFace.BlackFaceScheduleValue
public import SymPlGH.Problem.BlackFace.BlackFaceProductPatchProgram
public import SymPlGH.Problem.BlackFace.BlackFaceNumberedPayload
public import SymPlGH.Problem.BlackFace.BlackFaceClosedValue
public import SymPlGH.Problem.BlackFace.BlackFaceHostPatchValue
/-!
# Original two-shore vertices of public face occurrences

The old dart number reads an endpoint of a literal edge occurrence.
A revisit to a vertex reads the same coordinate of its original
assignment. The two matrix-leaf vectors are thus indexed by visits
while their colours are indexed by public vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted

/-- The boundary disc map of a public input. -/
abbrev publicBlockFaceMap (input : PlaneInput) := publicBoundaryDiscMap input.toOrdinaryInput

/-- Original typed vertex at the current end of the public dart. -/
def publicBlockFaceHost (input : PlaneInput) (dart : Fin (publicBlockFaceMap input).dartCount) :
    Fin input.val.leftVertices ⊕ Fin input.val.rightVertices :=
  finSumFinEquiv.symm (publicBoundaryDiscHost input.toOrdinaryInput dart)

/-- Keep the precise input edge occurrence even when the endpoints repeat. -/
def publicBlockFaceEdge (input : PlaneInput) (dart : Fin (publicBlockFaceMap input).dartCount) :
    Fin input.val.edges.length :=
  input.val.edgeEquiv.symm (publicDiscDartEdge input.toOrdinaryInput dart)

/-- The public successor trace visits the two endpoints of the
same source edge in their face order. -/
theorem publicBlockFaceHosts_endpoints (input : PlaneInput)
    (dart : Fin (publicBlockFaceMap input).dartCount) :
    let g := input.val.toGraph (Classical.choose input.property)
    let edge := publicBlockFaceEdge input dart
    (publicBlockFaceHost input dart,publicBlockFaceHost input ((publicBlockFaceMap input).faceRotation dart)) =
      if dart.val % 2 = 1 then (g.src edge,g.dst edge) else (g.dst edge,g.src edge) := by
  intro g edge
  let ordinary := input.toOrdinaryInput
  let h := Classical.choose input.property
  have sameEdge : input.val.edgeEquiv edge = publicDiscDartEdge ordinary dart :=
    input.val.edgeEquiv.apply_symm_apply _
  have source : (ordinary.val.toGraph (Classical.choose ordinary.property)).src
      (publicDiscDartEdge ordinary dart) = finSumFinEquiv (g.src edge) := by
    have value := input.val.toOrdinaryCode_src h edge
    rw [sameEdge] at value
    exact value
  have target : (ordinary.val.toGraph (Classical.choose ordinary.property)).dst
      (publicDiscDartEdge ordinary dart) = finSumFinEquiv (g.dst edge) := by
    have value := input.val.toOrdinaryCode_dst h edge
    rw [sameEdge] at value
    exact value
  have ordered := publicBoundaryDiscHosts_endpoints ordinary dart
  dsimp only at ordered
  rw [source,target] at ordered
  unfold publicBlockFaceHost
  by_cases forward : dart.val % 2 = 1
  · rw [ite_eq_left forward] at ordered ⊢
    exact Prod.ext (by rw [(Prod.mk.inj ordered).1,Equiv.symm_apply_apply])
      (by rw [(Prod.mk.inj ordered).2,Equiv.symm_apply_apply])
  · rw [ite_eq_right forward] at ordered ⊢
    exact Prod.ext (by rw [(Prod.mk.inj ordered).1,Equiv.symm_apply_apply])
      (by rw [(Prod.mk.inj ordered).2,Equiv.symm_apply_apply])

variable {K : Type} [CommSemiring K] {l r : ℕ}

/-- Decode a standard-basis vector on the left and a supplied
column of the right inclusion on the right. Off-row addresses
use zero. The same read serves for the dual inclusion. -/
def publicBlockFaceLeaf (input : PlaneInput) (column : Fin l → Fin r → K)
    (left : Fin input.val.leftVertices → Fin l) (right : Fin input.val.rightVertices → Fin r)
    (occurrence : ℕ × FaceHostWord) (x : Fin l) : K :=
  if kept : occurrence.1 < (publicBlockFaceMap input).dartCount then
    (publicBlockFaceHost input ⟨occurrence.1,kept⟩).elim
      (fun v => if x = left v then 1 else 0) (fun v => column x (right v))
  else 0

/-- The block face leaf at a dart is the indicator of `left v` when the dart's host is a left
    vertex `v`, and `column x (right v)` when it is a right vertex `v`. -/
@[simp] theorem publicBlockFaceLeaf_at_dart (input : PlaneInput) (column : Fin l → Fin r → K)
    (left : Fin input.val.leftVertices → Fin l) (right : Fin input.val.rightVertices → Fin r)
    (dart : Fin (publicBlockFaceMap input).dartCount) (label : FaceHostWord) (x : Fin l) :
    publicBlockFaceLeaf input column left right (dart.val,label) x =
      (publicBlockFaceHost input dart).elim
        (fun v => if x = left v then 1 else 0) (fun v => column x (right v)) := by
  unfold publicBlockFaceLeaf
  rw [dite_eq_left dart.isLt]

end SymPlGH.Record
