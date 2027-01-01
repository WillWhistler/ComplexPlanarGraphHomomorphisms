module

public import SymPlGH.Problem.Qrim.QrimMeasuredWireValue

/-!
# Read the paid Q cycle as the actual gap, flank and through entries

The two external flanks use their literal lower and upper cap
tips. A return contributes its transverse Q relation once. This
section keeps the original cyclic visit positions when the
rectangular crossing values are gathered into a single rim sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing Kasteleyn
open scoped Classical BigOperators

variable {V E Y Q K : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)

variable (c : QrimRowComponent G returns column)

abbrev ColumnCycleSite := C.Column ⊕ C.WirePrivate c

def tipSite (i : C.Index c) (upper : Bool) : C.ColumnCycleSite c :=
  .inr (.inl (i,upper))

def flankSite (i : C.Index c) (upper : Bool) : C.ColumnCycleSite c :=
  let v := (G.dartPair (C.dart ⟨c,i⟩)).2
  if target : column v = true then .inl ⟨v,target⟩
  else .inr (.inr (⟨i,Bool.eq_false_of_not_eq_true target⟩,upper))

def ingress (i : C.Index c) : C.ColumnCycleSite c :=
  C.tipSite c i (!(C.dart ⟨c,i⟩).2)

def egress (i : C.Index c) : C.ColumnCycleSite c :=
  C.tipSite c i (C.dart ⟨c,i⟩).2

def visitBlock (i : C.Index c) : List (C.ColumnCycleSite c) :=
  let direction := (C.dart ⟨c,i⟩).2
  if column (G.dartPair (C.dart ⟨c,i⟩)).2 then
    [C.ingress c i,C.flankSite c i (!direction),C.egress c i]
  else [C.ingress c i,C.flankSite c i (!direction),C.flankSite c i direction,C.egress c i]

private theorem wireSites_blocks :
    C.wireSites c = (List.ofFn (C.visitBlock c)).flatten := by
  rw [wireSites,List.ofFn_eq_map,← List.flatMap_def]
  apply List.flatMap_congr
  intro i _
  let head := (G.dartPair (C.dart ⟨c,i⟩)).2
  let b := (C.dart ⟨c,i⟩).2
  change (C.ingress c i :: (if columnSide : column head = true then [.inl ⟨head,columnSide⟩]
    else [.inr (.inr (⟨i,Bool.eq_false_of_not_eq_true columnSide⟩,!b)),
      .inr (.inr (⟨i,Bool.eq_false_of_not_eq_true columnSide⟩,b))]) ++ [C.egress c i]) = _
  by_cases col : column head = true
  · rw [dite_eq_left col]
    simp [visitBlock,flankSite,head,col]
  · rw [dite_eq_right col]
    simp [visitBlock,flankSite,head,b,col]

@[simp] theorem visitBlock_head (i : C.Index c) :
    (C.visitBlock c i).head? = some (C.ingress c i) := by
  unfold visitBlock
  split <;> rfl

@[simp] theorem visitBlock_last (i : C.Index c) :
    (C.visitBlock c i).getLast? = some (C.egress c i) := by
  unfold visitBlock
  split <;> rfl

private theorem visitBlock_mem_wireSites (i : C.Index c) (v : C.ColumnCycleSite c)
    (member : v ∈ C.visitBlock c i) : v ∈ C.wireSites c := by
  rw [C.wireSites_blocks c]
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,member⟩

private theorem visitBlock_hasEnds (i : C.Index c) :
    C.ingress c i ∈ C.visitBlock c i ∧ C.egress c i ∈ C.visitBlock c i := by
  unfold visitBlock
  split <;> simp

private theorem wireSites_chain (tag : C.ColumnCycleSite c → Q) :
    (C.wireSites c).IsChain (fun x y => tag x = tag y) ↔
      (∀ i, (C.visitBlock c i).IsChain (fun x y => tag x = tag y)) ∧
        ∀ i : C.Index c, tag (C.egress c i) = tag (C.ingress c (qrimNextCap i)) := by
  let words := List.ofFn (C.visitBlock c)
  have allNonempty : [] ∉ words := by
    intro has
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp has
    have heads := C.visitBlock_head c i
    rw [eq] at heads
    cases heads
  have read := List.isChain_flatten (R := fun x y : C.ColumnCycleSite c => tag x = tag y) allNonempty
  rw [C.wireSites_blocks c]
  constructor
  · intro all
    have each := (read.mp all).1
    refine ⟨fun i => each _ (List.mem_ofFn.mpr ⟨i,rfl⟩),fun i => ?_⟩
    have atFirst := C.visitBlock_mem_wireSites c i _ (C.visitBlock_hasEnds c i).2
    have atSecond := C.visitBlock_mem_wireSites c (qrimNextCap i) _ (C.visitBlock_hasEnds c _).1
    rw [C.wireSites_blocks c] at atFirst atSecond
    exact Option.some.inj ((QrimCoverage.headLabel_of_contact tag _ _ atFirst all).symm.trans
      (QrimCoverage.headLabel_of_contact tag _ _ atSecond all))
  · rintro ⟨within,between⟩
    apply read.mpr
    constructor
    · intro w member
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
      exact within i
    · rw [List.isChain_iff_getElem]
      intro i adjacent x xAt y yAt
      have hi : i+1 < (C.row c).contour.word.length := by simpa [words] using adjacent
      let a : C.Index c := ⟨i,by omega⟩
      have next : qrimNextCap a = ⟨i+1,hi⟩ := dite_eq_left hi
      simp only [words,List.getElem_ofFn] at xAt yAt
      change x ∈ (C.visitBlock c a).getLast? at xAt
      change y ∈ (C.visitBlock c ⟨i+1,hi⟩).head? at yAt
      rw [C.visitBlock_last c a] at xAt
      rw [C.visitBlock_head c ⟨i+1,hi⟩] at yAt
      have one : C.egress c a = x := Option.mem_some_iff.mp xAt
      have two : C.ingress c ⟨i+1,hi⟩ = y := Option.mem_some_iff.mp yAt
      rw [← one,← two,← next]
      exact between a


variable [CommSemiring K]

/-- The local physical row factor after eliminating the P cuts.
The visiting direction changes neither of the paid Q entries. -/
def placedWireLaneProduct (mask : Y → Y → K)
    (old : C.Column → Y) (fresh : C.WirePrivate c → Y) : K :=
  let assign := Sum.elim old fresh
  ∏ i : C.Index c,
    mask (assign (C.egress c i)) (assign (C.ingress c (qrimNextCap i))) *
    mask (assign (C.tipSite c i false)) (assign (C.flankSite c i false)) *
    mask (assign (C.tipSite c i true)) (assign (C.flankSite c i true)) *
    (if column (G.dartPair (C.dart ⟨c,i⟩)).2 then 1
     else mask (assign (C.flankSite c i false)) (assign (C.flankSite c i true)))

/-- The physically issued flanks and both paid crossing directions
give precisely the same cyclic mask product, pointwise on the
unchanged old assignments and measured private names. -/
theorem placedWireLaneProduct_eq_cycle (tag : Y → Q) (mask : Y → Y → K)
    (entry : ∀ i j, mask i j = if tag i = tag j then 1 else 0)
    (old : C.Column → Y) (fresh : C.WirePrivate c → Y) :
    let assign := Sum.elim old fresh
    C.placedWireLaneProduct c mask old fresh =
      ((qRimEdges (C.wireSites c)).map (fun e => mask (assign e.1) (assign e.2))).prod := by
  intro assign
  let label := tag ∘ assign
  let path (i : C.Index c) := (C.visitBlock c i).IsChain (fun x y => label x = label y)
  let gap (i : C.Index c) := label (C.egress c i) = label (C.ingress c (qrimNextCap i))
  have atVisit (i : C.Index c) :
      (if gap i then (1 : K) else 0) *
        mask (assign (C.tipSite c i false)) (assign (C.flankSite c i false)) *
        mask (assign (C.tipSite c i true)) (assign (C.flankSite c i true)) *
        (if column (G.dartPair (C.dart ⟨c,i⟩)).2 then 1
         else mask (assign (C.flankSite c i false)) (assign (C.flankSite c i true))) =
      if path i ∧ gap i then 1 else 0 := by
    have route :
        path i ↔ label (C.tipSite c i false) = label (C.flankSite c i false) ∧
          label (C.tipSite c i true) = label (C.flankSite c i true) ∧
          (column (G.dartPair (C.dart ⟨c,i⟩)).2 = false →
            label (C.flankSite c i false) = label (C.flankSite c i true)) := by
      have same (atColumn : column (G.dartPair (C.dart ⟨c,i⟩)).2 = true) :
          C.flankSite c i false = C.flankSite c i true := by simp [flankSite,atColumn]
      cases col : column (G.dartPair (C.dart ⟨c,i⟩)).2 <;> cases side : (C.dart ⟨c,i⟩).2
      all_goals simp only [path,visitBlock,ingress,egress,col,side,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,List.isChain_cons_cons,List.isChain_singleton,
        and_true,eq_self,true_implies,false_implies]
      · exact ⟨fun ⟨hi,middle,lo⟩ => ⟨lo.symm,hi,middle.symm⟩,
          fun ⟨lo,hi,middle⟩ => ⟨hi,middle.symm,lo.symm⟩⟩
      · exact ⟨fun ⟨lo,middle,hi⟩ => ⟨lo,hi.symm,middle⟩,
          fun ⟨lo,hi,middle⟩ => ⟨lo,middle,hi.symm⟩⟩
      · rw [same col]
        exact ⟨fun ⟨hi,lo⟩ => ⟨lo.symm,hi⟩,fun ⟨lo,hi⟩ => ⟨hi,lo.symm⟩⟩
      · rw [same col]
        exact ⟨fun ⟨lo,hi⟩ => ⟨lo,hi.symm⟩,fun ⟨lo,hi⟩ => ⟨lo,hi.symm⟩⟩
    simp only [route]
    simp only [entry]
    cases col : column (G.dartPair (C.dart ⟨c,i⟩)).2 <;>
      by_cases low : label (C.tipSite c i false) = label (C.flankSite c i false) <;>
      by_cases high : label (C.tipSite c i true) = label (C.flankSite c i true) <;>
      by_cases middle : label (C.flankSite c i false) = label (C.flankSite c i true) <;>
      by_cases linked : gap i <;>
      simp only [label,Function.comp_apply] at low high middle <;>
      simp [low,high,middle,linked,label]
  have live : (∀ i, path i ∧ gap i) ↔
      (C.wireSites c).IsChain (fun x y => label x = label y) :=
    forall_and.trans (C.wireSites_chain c label).symm
  unfold placedWireLaneProduct
  rw [show (∏ i : C.Index c,
      mask (assign (C.egress c i)) (assign (C.ingress c (qrimNextCap i))) *
      mask (assign (C.tipSite c i false)) (assign (C.flankSite c i false)) *
      mask (assign (C.tipSite c i true)) (assign (C.flankSite c i true)) *
      (if column (G.dartPair (C.dart ⟨c,i⟩)).2 then 1
       else mask (assign (C.flankSite c i false)) (assign (C.flankSite c i true)))) =
      ∏ i : C.Index c, if path i ∧ gap i then 1 else 0 from
    Finset.prod_congr rfl (fun i _ => by rw [entry]; exact atVisit i)]
  rw [Fintype.prod_boole]
  simp only [live]
  simp_rw [entry]
  exact (qRimEdges_product_eq_admits label (C.wireSites c)).symm

end SymPlGH.TwoSorted.QrimPlacedRows
