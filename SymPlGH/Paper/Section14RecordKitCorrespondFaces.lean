module

public import SymPlGH.Paper.Section14RecordKitCorrespondBoxes
public import SymPlGH.Paper.Section14RecordKitCorrespondSeed
public import SymPlGH.Paper.Section14RecordKitMachines
public import SymPlGH.Paper.Section14RecordEntranceFacesSectors

/-!
# The boxes of the entrance of an instance at the kit of the record (Lemma 14.21)

At the matrix of the datum, with the codes of the kit at the entrance (`routeCodes`), the weight code of every vertex
the position of its key (`routeWt`) and the box `B_f` of the vertex state chosen at it (`routeVcp`), the boxes of the
entrance of the record are those of the entrance kit (`routeEntranceFaceKit`): the class wires are one wire type
each, the readout string of a vertex is the dual of the wire type of its readout, and at their legs the box `w_f`,
the split box of a corner and the box of an edge are the box `B_f`, the junction of the grade of the corner and the
box of an edge.

Lemma 14.21, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record
open SymPlGH.Record SymPlGH.Source
open SymPlGH.Decision.Even.Cert (dimsOf)
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

variable (x : Input D) {period' : ℕ} (Cp : FramedCyclicPresentation D period')

theorem routeKeyAt_wt (v : PublicExteriorSite (seedGraph x)) :
    Section14RecordKit.keyAt X Cp.tagPeriod (routeWt X Cp.tagPeriod x v) = routeSiteKey X Cp.tagPeriod x v := by
  unfold Section14RecordKit.keyAt
  rw [List.getD_eq_getElem?_getD, routeWt_key X Cp.tagPeriod x Cp.tag_period_positive v]
  rfl

theorem routeWt_lt (v : PublicExteriorSite (seedGraph x)) :
    routeWt X Cp.tagPeriod x v < (routeKeys X Cp.tagPeriod).length :=
  List.idxOf_lt_length_of_mem (vertexKey_mem (framedFieldsOf D) Cp.tagPeriod (routeEnt X).N Cp.tag_period_positive
    (routeEnt X).N_pos _ _ _)

set_option maxHeartbeats 1600000 in
/-- The grade of the corner `j` of a vertex is the grade of `j`. -/
theorem routeVcp_gr (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ halfDegree x v) :
    (instSeedMap x).gr (routeEntKit X) (routeVcp X Cp.tagPeriod x) v j = gradeOf (routeEnt X).N j := by
  have e₁ : (instSeedMap x).half v = halfDegree x v := rfl
  have e₂ : halfDegree x v = (siteBlacks x v).length := rfl
  have hg : (routeVcp X Cp.tagPeriod x v).grade = gradeOf (routeEnt X).N (halfDegree x v) := by
    rw [e₂]; exact (routeSiteKey_spec X x Cp v).2.1
  unfold SeedMap.gr
  rw [hg, e₁]
  show (predGrade (routeEnt X).N)^[halfDegree x v - j] (gradeOf (routeEnt X).N (halfDegree x v)) = _
  rw [iterate_predGrade_gradeOf (routeEnt X).N_pos (halfDegree x v - j) (by omega),
    show halfDegree x v - (halfDegree x v - j) = j by omega]

/-- The vertex state of the weight code of a vertex is the state chosen at its key. -/
theorem routeKeyStateIdx_wt (v : PublicExteriorSite (seedGraph x)) :
    keyStateIdx X Cp.tagPeriod (routeWt X Cp.tagPeriod x v) =
      (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).1 := by
  unfold keyStateIdx
  rw [routeKeyAt_wt X x Cp v]

set_option maxHeartbeats 1600000 in
/-- **The boxes of the entrance of an instance at the kit of the record** (Lemma 14.21). -/
theorem routeEntranceFaceKit :
    Section14Record.EntranceFaceKit (routeCodes X Cp.tagPeriod) x (routeWt X Cp.tagPeriod x) (routeEntKit X)
      (routeVcp X Cp.tagPeriod x) (recordKit X Cp.tagPeriod) := by
  have hN := (routeEnt X).N_pos
  have spec := routeSiteKey_spec X x Cp
  have hkey := routeKeyAt_wt X x Cp
  refine
    { dim := recordKit_dim X Cp.tagPeriod
      classWires := fun s m => by rw [routeCodes_classWire, routeCodes_classWire]
      strOne := fun s => ?_
      strip := fun v j h₁ h₂ => ?_
      dec := fun v => ?_
      wbox := fun v y vy => ?_
      split := fun v i h₂ hi y vy => ?_
      edge := fun y vy => ?_ }
  · rw [routeCodes_classWire]
    show [(strBlock s 1, false)] = [(strBlock s (gradeOf (routeEnt X).N 1), false)]
    simp [gradeOf]
  · show (routeEntKit X).str (shoreSide v) ((instSeedMap x).gr (routeEntKit X) (routeVcp X Cp.tagPeriod x) v j) = _
    rw [routeVcp_gr X x Cp v j h₁ h₂, routeCodes_classWire]
    rfl
  · rw [routeCodes_readoutWire X Cp.tagPeriod (routeWt_lt X x Cp v), hkey, routeKeyStateIdx_wt X x Cp v]
    show [((routeBlocks X).block (shoreSide v) (2 * _), true)] = _
    rw [show (routeBlocks X).block (shoreSide v)
        (2 * (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).1) =
        zBlock (shoreSide v) (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).1 by
      show (if _ % 2 = 0 then _ else _) = _
      rw [if_pos (by omega), Nat.mul_div_cancel_left _ (by omega)]]
    rfl
  · have hn := (spec v).1
    have hw : Section14Record.wboxWord (routeCodes X Cp.tagPeriod) (shoreSide v) (halfDegree x v)
        ((routeCodes X Cp.tagPeriod).readoutWire (routeWt X Cp.tagPeriod x v)) =
        vboxWord X (shoreSide v) (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).1 := by
      rw [routeCodes_readoutWire X Cp.tagPeriod (routeWt_lt X x Cp v), hkey, routeKeyStateIdx_wt X x Cp v]
      unfold Section14Record.wboxWord vboxWord
      rw [routeCodes_classWire, (spec v).2.1]
      rfl
    rw [routeCodes_wbox X Cp.tagPeriod (routeWt_lt X x Cp v), hkey, routeKeyStateIdx_wt X x Cp v]
    rw [hw] at vy ⊢
    exact recordKit_vbox X Cp.tagPeriod (shoreSide v) hn y (valid_record X Cp.tagPeriod vy)
  · have hj := gradeOf_range hN i
    have hw : Section14Record.splitWord (routeCodes X Cp.tagPeriod) (shoreSide v) (halfDegree x v) i =
        jnWord X (shoreSide v) (gradeOf (routeEnt X).N i) := by
      unfold Section14Record.splitWord Section14Record.incLetter jnWord
      rw [routeCodes_classWire, routeCodes_classWire, routeCodes_classWire, predGrade_gradeOf _ _ hN h₂]
      simp [gradeOf]
    rw [routeCodes_split, routeVcp_gr X x Cp v i (by omega) hi]
    rw [hw] at vy ⊢
    exact recordKit_split X Cp.tagPeriod (shoreSide v) _ hj.1 hj.2 y (valid_record X Cp.tagPeriod vy)
  · have hw : Section14Record.edgeWord (routeCodes X Cp.tagPeriod) = Section14RecordKit.entEdgeWord := by
      unfold Section14Record.edgeWord Section14RecordKit.entEdgeWord
      rw [routeCodes_classWire, routeCodes_classWire]
      simp [gradeOf]
    show (recordKit X Cp.tagPeriod).A.coupon (entEdgeTag X) [] _ y [] = _
    rw [hw] at vy ⊢
    exact recordKit_edge X Cp.tagPeriod y (valid_record X Cp.tagPeriod vy)

end Route

end SymPlGH.Paper.Section14RecordKit
