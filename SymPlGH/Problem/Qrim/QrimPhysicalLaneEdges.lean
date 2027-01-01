module

public import SymPlGH.Problem.Qrim.QrimPhysicalVertexChart

/-!
# Read the drawn gap and flank occurrences in compiler order

The component order comes from the actual numbered scan. Within a
component the gap order is cyclic visit order, and each visit has
the lower and upper flank at its same named cap.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open SymPlGH.Complexity.Structured Kasteleyn
open scoped Classical


attribute [local irreducible] numberedQrimContactRowsProgram numberedQrimVerticesProgram

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)

def gapSlot (c : QrimRowComponent G returns column) (i : Fin (C.row c).contour.word.length) :
    C.RimEdge :=
  .inl ⟨c,i⟩

def flankSlots (c : QrimRowComponent G returns column) (i : Fin (C.row c).contour.word.length) :
    List C.RimEdge :=
  [.inr (⟨c,i⟩,false),.inr (⟨c,i⟩,true)]

def laneRowSlots (c : QrimRowComponent G returns column) : List C.RimEdge :=
  List.ofFn (C.gapSlot c) ++ (List.ofFn (C.flankSlots c)).flatten

private def laneRowComponent : C.RimEdge → QrimRowComponent G returns column
  | .inl visit => visit.1
  | .inr tip => tip.1.1

private theorem laneRowSlots_mem (c : QrimRowComponent G returns column) (e : C.RimEdge) :
    e ∈ C.laneRowSlots c ↔ C.laneRowComponent e = c := by
  constructor
  · intro mem
    rcases List.mem_append.mp mem with gap | flank
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp gap
      rfl
    · obtain ⟨row,present,there⟩ := List.mem_flatten.mp flank
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp present
      simp only [flankSlots,List.mem_cons,List.not_mem_nil,or_false] at there
      rcases there with rfl | rfl <;> rfl
  · intro same
    rcases e with ⟨row,i⟩ | ⟨⟨row,i⟩,side⟩
    · change row = c at same
      subst row
      exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · change row = c at same
      subst row
      exact List.mem_append_right _ (List.mem_flatten.mpr
        ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,by cases side <;> simp [flankSlots]⟩)

private theorem laneRowSlots_nodup (c : QrimRowComponent G returns column) :
    (C.laneRowSlots c).Nodup := by
  rw [laneRowSlots,List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · rw [List.ofFn_eq_map]
    exact (List.nodup_finRange _).map
      (fun _ _ same => (Sigma.mk.inj_iff.mp (Sum.inl.inj same)).2.eq)
  · rw [List.ofFn_eq_map,← List.flatMap_def]
    refine List.nodup_flatMap.mpr ⟨fun i _ => by simp [flankSlots],?_⟩
    refine (List.nodup_finRange _).imp ?_
    intro i j apart
    refine List.disjoint_left.mpr fun e one two => ?_
    simp only [flankSlots,List.mem_cons,List.not_mem_nil,or_false] at one two
    rcases one with rfl | rfl <;> rcases two with same | same <;>
      exact apart ((Sigma.mk.inj_iff.mp (congrArg Prod.fst (Sum.inr.inj same))).2.eq)
  · intro e one f two same
    subst f
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp one
    obtain ⟨row,present,there⟩ := List.mem_flatten.mp two
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp present
    simp [gapSlot,flankSlots] at there

variable (input : QrimRowsInput)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃ QrimRowComponent G returns column)

/-- Enumerate the actual rims in precisely the order of the issued
row component table. -/
def numberedRimLaneSlots : List C.RimEdge :=
  (numberedQrimRowPartsProgram.run input.1).attach.flatMap fun p => C.laneRowSlots (component p)

theorem numberedRimLaneSlots_nodup : (C.numberedRimLaneSlots input component).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun p _ => C.laneRowSlots_nodup (component p),?_⟩
  refine (List.nodup_attach.mpr (numberedQrimRowParts_nodup input)).imp ?_
  intro p q apart
  refine List.disjoint_left.mpr fun e one two => ?_
  exact apart (component.injective (((C.laneRowSlots_mem (component p) e).mp one).symm.trans
    ((C.laneRowSlots_mem (component q) e).mp two)))

theorem numberedRimLaneSlots_mem (e : C.RimEdge) : e ∈ C.numberedRimLaneSlots input component := by
  let p := component.symm (C.laneRowComponent e)
  exact List.mem_flatMap.mpr ⟨p,List.mem_attach _ _,(C.laneRowSlots_mem (component p) e).mpr
    (component.apply_symm_apply _).symm⟩

variable {n : ℕ} (site : V ≃ Fin n) (number : E ↪ ℕ)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map
      (realQrimContact (G := G) (site.toEmbedding.trans Fin.valEmbedding) number column)))

/-- The numeric entry is read on the same shared chart as the
crossing and old body endpoints. -/
def numberedRimLaneEntry (paidQ : ℕ) (e : C.RimEdge) : QrimBinaryOccurrence :=
  let chart := C.numberedQrimVertexEquiv site number input component read
  ((chart (C.rimLaneGraph.src e)).val,(chart (C.rimLaneGraph.dst e)).val,paidQ)

private theorem laneRowSlots_entries (paidQ : ℕ) (c : QrimRowComponent G returns column) :
    let word := (C.row c).contour.word.map
      (realQrimContact (G := G) (site.toEmbedding.trans Fin.valEmbedding) number column)
    let laid := (qrimCouponLayout n
      (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input))).1
    (C.laneRowSlots c).map (C.numberedRimLaneEntry input component site number read paidQ) =
      ((numberedQrimLaneEdgesProgram.run word).1 ++
        (numberedQrimLaneEdgesProgram.run word).2.flatMap (fun pair => [pair.1,pair.2])).map
          (fun e => (qrimColumnAddress laid e.1,qrimColumnAddress laid e.2,paidQ)) := by
  intro word laid
  let names := site.toEmbedding.trans Fin.valEmbedding
  let stamp (e : QrimLaneEdge) := (qrimColumnAddress laid e.1,qrimColumnAddress laid e.2,paidQ)
  let entry := C.numberedRimLaneEntry input component site number read paidQ
  let both := numberedQrimLaneEdgesProgram.run word
  have gapLength : both.1.length = (C.row c).contour.word.length := by
    simp [both,numberedQrimLaneEdgesProgram_run,numberedQrimGapsProgram_length,word]
  have flankLength : both.2.length = (C.row c).contour.word.length := by
    simp [both,numberedQrimLaneEdgesProgram_run,word]
  have named (e : C.RimEdge) (wired : QrimLaneEdge)
      (anchors : (some wired.1,some wired.2) =
        (C.laneSiteName names number (C.rimLaneGraph.src e),
          C.laneSiteName names number (C.rimLaneGraph.dst e))) :
      entry e = stamp wired := by
    exact Prod.ext (C.numberedQrimVertexEquiv_atLaneSite site number input component read
      _ _ (congrArg Prod.fst anchors).symm)
      (Prod.ext (C.numberedQrimVertexEquiv_atLaneSite site number input component read
        _ _ (congrArg Prod.snd anchors).symm) rfl)
  have gaps : (List.ofFn (C.gapSlot c)).map entry = both.1.map stamp := by
    rw [List.map_ofFn]
    apply List.ext_getElem
    · simp [gapLength]
    · intro i left right
      have pos : i < (C.row c).contour.word.length := by simpa using left
      have there : i < both.1.length := gapLength.symm ▸ pos
      rw [List.getElem_ofFn,List.getElem_map]
      have arm := C.numberedQrimLaneEdges_atGap names number ⟨c,⟨i,pos⟩⟩
      change (both.1[i]?).map (fun e => (some e.1,some e.2)) = _ at arm
      rw [List.getElem?_eq_getElem there,Option.map_some] at arm
      exact named (.inl ⟨c,⟨i,pos⟩⟩) _ (Option.some.inj arm)
  have flankAt (i : Fin (C.row c).contour.word.length) (upper : Bool) :
      entry (.inr (⟨c,i⟩,upper)) =
        if upper then stamp (both.2[i.val]'(flankLength.symm ▸ i.isLt)).2
        else stamp (both.2[i.val]'(flankLength.symm ▸ i.isLt)).1 := by
    have there : i.val < both.2.length := flankLength.symm ▸ i.isLt
    have arm := C.numberedQrimLaneEdges_atFlank names number ⟨c,i⟩ upper
    change (both.2[i.val]?).map _ = _ at arm
    rw [List.getElem?_eq_getElem there,Option.map_some] at arm
    cases upper
    · exact named (.inr (⟨c,i⟩,false)) _ (Option.some.inj arm)
    · exact named (.inr (⟨c,i⟩,true)) _ (Option.some.inj arm)
  change (C.laneRowSlots c).map entry = (both.1 ++ both.2.flatMap (fun pair => [pair.1,pair.2])).map stamp
  simp only [laneRowSlots,List.map_append,gaps]
  apply congrArg (both.1.map stamp ++ ·)
  change ((List.ofFn (C.flankSlots c)).flatten).map entry =
    (both.2.flatMap (fun pair => [pair.1,pair.2])).map stamp
  rw [List.map_flatten,List.map_flatMap]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  rw [List.map_ofFn]
  apply List.ext_getElem
  · simp [flankLength]
  · intro i l r
    rw [List.getElem_ofFn,List.getElem_map]
    simp [flankSlots,flankAt]

/-- The numbered gap and flank word used in the query is exactly
the serialization of those physical occurrences. -/
theorem numberedRimLaneSlots_entries (paidQ : ℕ) :
    let laid := (qrimCouponLayout n
      (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input))).1
    (C.numberedRimLaneSlots input component).map (C.numberedRimLaneEntry input component site number read paidQ) =
      (qrimNumberedLaneOccurrencesProgram paidQ).run (laid,numberedQrimContactRowsProgram.run input) := by
  intro laid
  rw [numberedRimLaneSlots,List.map_flatMap,qrimNumberedLaneOccurrencesProgram_run,
    List.map_flatMap,numberedQrimContactRowsProgram_run,List.flatMap_map]
  conv_rhs => rw [← List.attach_map_subtype_val (numberedQrimRowPartsProgram.run input.1),List.flatMap_map]
  apply List.flatMap_congr
  intro p _
  rw [read p]
  exact C.laneRowSlots_entries input component site number read paidQ (component p)

end SymPlGH.TwoSorted.QrimPlacedRows
