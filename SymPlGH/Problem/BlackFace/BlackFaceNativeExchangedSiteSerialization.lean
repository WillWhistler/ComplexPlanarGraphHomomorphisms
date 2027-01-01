module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeExchangedSiteAddresses
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardMarkedSiteTemplate
public import SymPlGH.Problem.BlackFace.BlackFaceNativeExchangedPieces

/-!
# Serialize the actual marked site in its exchanged socket order

A positive arm count selects the numbered site circuit. The
original mark word and the computed shared sockets are passed to
its local serializer. A zero count emits the original isolated
marked point.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.NativeRailPiece SymPlGH.Record.CheckerboardSiteCoupon
open scoped Classical

variable {l r : ℕ} {P : Presentation l r}

/-- Original site socket controls with labels in the actual palette. -/
abbrev CheckerboardShoreSiteControl (P : Presentation l r) (side : Bool) :=
  {raw : CheckerboardSiteSocketControl // ∀ i ∈ raw.2, i < shoreMarkCount P side}

/-- The bit encoding of `CheckerboardShoreSiteControl P side`. -/
abbrev checkerboardShoreSiteControlBits (P : Presentation l r) (side : Bool) :
    BitEncoding (CheckerboardShoreSiteControl P side) :=
  BitEncoding.restrict checkerboardSiteSocketControlBits _

abbrev Marks_blackFaceNativeExchangedSiteSerialization := listBitEncoding natBitEncoding
abbrev BlackFaceNativeExchangedSiteSerialization.Addresses := listBitEncoding templateSocketBits
open BlackFaceNativeExchangedSiteSerialization

def siteMarkWord (side : Bool) :
    Program (CheckerboardShoreSiteControl P side) (NumberedShoreWord P side)
      (checkerboardShoreSiteControlBits P side) (numberedShoreWordBits side) :=
  ((projectSecond (listBitEncoding (prodBitEncoding exteriorSiteFlagBits Addresses)) Marks_blackFaceNativeExchangedSiteSerialization).restrictInput
    (predicate := fun raw : CheckerboardSiteSocketControl => ∀ i ∈ raw.2, i < shoreMarkCount P side)).certifyOutput
      (fun raw => raw.property)

variable {R : ResiduePalette P} {side : Bool} {grade leaf : R.PortCurrent}
    (D : CheckerboardSiteCouponMenu R side false grade leaf)

/-- The same polynomial-time local program handles every number
of signed arms and preserves the entire old mark word. -/
def checkerboardShoreSiteTemplateProgram :
    Program (CheckerboardShoreSiteControl P side) (TemplateOccurrence P)
      (checkerboardShoreSiteControlBits P side) (templateOccurrenceBits P) :=
  let I := checkerboardShoreSiteControlBits P side
  let M := templateOccurrenceBits P
  let raw := (Program.identity checkerboardSiteSocketControlBits).restrictInput
    (predicate := fun row : CheckerboardSiteSocketControl => ∀ i ∈ row.2, i < shoreMarkCount P side)
  let marks := siteMarkWord (P := P) side
  let arms := checkerboardSiteArmCountProgram.comp raw
  let positive := lessThan.comp ((constant I natBitEncoding 0).fanout (unaryToBinary.comp arms))
  let sockets := checkerboardExchangedSiteAddressesProgram.comp raw
  let site := (siteMarkedTemplateProgram D).comp ((predecessorUnary.comp arms).fanout (marks.fanout sockets))
  let isolated := (isolatedNativeSiteTemplateProgram R side).comp marks
  (selectByBool M).comp (positive.fanout (site.fanout isolated))

/-- The shore site template program serializes the site coupon when the site has arms, and the
    nullary site otherwise. -/
theorem checkerboardShoreSiteTemplateProgram_run (raw : CheckerboardShoreSiteControl P side) :
    (checkerboardShoreSiteTemplateProgram D).run raw =
      let arms := checkerboardSiteArmCountProgram.run raw.val
      let marks : NumberedShoreWord P side := ⟨raw.val.2,raw.property⟩
      if 0 < arms then
        (siteMarkedTemplateProgram D).run (arms-1,(marks,checkerboardExchangedSiteAddressesProgram.run raw.val))
      else (isolatedNativeSiteTemplateProgram R side).run marks := by
  simp only [checkerboardShoreSiteTemplateProgram,Program.comp_run,Program.fanout_run,Program.restrictInput_run,
    Program.identity_run,lessThan_run,constant_run,unaryToBinary_run,predecessorUnary_run,selectByBool_run,
    decide_eq_true_eq]
  rfl

variable (input : SeededCheckerboardInput P)
    (well : (publicBlockFaceMap input.source.graph).WellFormed)
    (v : PublicExteriorSite input.source.graph)

abbrev BlackFaceNativeExchangedSiteSerialization.graph := input.source.graph
abbrev BlackFaceNativeExchangedSiteSerialization.armCount := (checkerboardArmWord (checkerboardPrintedSiteRow (graph input) v)).length
abbrev BlackFaceNativeExchangedSiteSerialization.marks := NumberedShoreWord.ofMarks (shoreSide v) (checkerboardOriginalMarkedWord P input v)

/-- Retain the exact original mark labels, including at isolated sites. -/
def checkerboardShoreSiteSource : CheckerboardShoreSiteControl P (shoreSide v) :=
  ⟨checkerboardSiteSocketControl (publicNegativeRoster (graph input))
    (checkerboardPrintedSiteRow (graph input) v,(marks input v).val),(marks input v).property⟩

variable (D' : CheckerboardSiteCouponMenu R (shoreSide v) false grade leaf)
    (perArm : shoreComponent R (shoreSide v) grade = -2) (legal : R.Law input.source)
    (even : Even (v.elim (graph input).val.leftDegree (graph input).val.rightDegree))

abbrev BlackFaceNativeExchangedSiteSerialization.socket := CheckerboardSiteRailSlot (graph input) v
abbrev BlackFaceNativeExchangedSiteSerialization.wire := checkerboardNativeSocketWire (graph input) input.success input.seed (.inl v)
abbrev BlackFaceNativeExchangedSiteSerialization.shore := checkerboardNativeWireShore (graph input) input.success
abbrev BlackFaceNativeExchangedSiteSerialization.shared := checkerboardNativeSharedAddress (graph input) input.success ∘ wire input v
abbrev order_blackFaceNativeExchangedSiteSerialization (n : ℕ) (paid : armCount input v = n+1) :=
  checkerboardReversedSiteOrder (graph input) well input.success input.seed v n paid

include perArm legal even in
theorem BlackFaceNativeExchangedSiteSerialization.balance (n : ℕ) (paid : armCount input v = n+1) :
    shoreComponent R (shoreSide v) (checkerboardWorkCurrent grade n) =
      -(EffectiveProduct.markGrade R (shoreSide v) ((marks input v).labels (shoreSide v)) :
        ZMod (R.shoreOrder (shoreSide v))) := by
  rw [NumberedShoreWord.labels_ofMarks]
  exact checkerboardOriginalPoint_charge P R input v grade perArm legal even n paid

private theorem typed_by_address (n : ℕ) (paid : armCount input v = n+1) :
    operatorContour (Fin.elim0 : Fin 0 → Bool) (checkerboardSiteShore (shoreSide v) false n) =
      (Prod.fst ∘ shared input v) ∘ order_blackFaceNativeExchangedSiteSerialization input well v n paid :=
  checkerboardReversedSiteOrder_typed (graph input) well input.success input.seed v n paid

theorem typed_by_wire (n : ℕ) (paid : armCount input v = n+1) :
    operatorContour (Fin.elim0 : Fin 0 → Bool) (checkerboardSiteShore (shoreSide v) false n) =
      (shore input ∘ wire input v) ∘ order_blackFaceNativeExchangedSiteSerialization input well v n paid := by
  refine (typed_by_address input well v n paid).trans (funext fun i => ?_)
  exact checkerboardNativeSharedAddress_shore (graph input) input.success _

abbrev closed_blackFaceNativeExchangedSiteSerialization (n : ℕ) (paid : armCount input v = n+1) :=
  closeNumberedMarkedRoot (numberedSite D' n) ((marks input v).labels (shoreSide v))
    (balance input v perArm legal even n paid)

theorem positive_width (present : armCount input v ≠ 0) :
    armCount input v = armCount input v-1+1 := by
  have positive := Nat.pos_of_ne_zero present
  omega

include perArm legal even in
/-- The polynomial serializer's actual ordered piece on the
compiled checkerboard ribbon. -/
def checkerboardNumberedExchangedSite :
    NativeOrderedRailPiece R (socket input v) (shore input ∘ wire input v) :=
  if empty : armCount input v = 0 then
    checkerboardNativeIsolatedSite R input legal v
      (checkerboardPrintedArmCount_zero_isolated (graph input) input.success well v empty)
  else
    let n := armCount input v-1
    let paid := positive_width input v empty
    nameSockets (closed_blackFaceNativeExchangedSiteSerialization input v D' perArm legal even n paid).gadget
      (order_blackFaceNativeExchangedSiteSerialization input well v n paid) (typed_by_wire input well v n paid)

private theorem occurrence_of_named {m : ℕ} {S : Type} {b : Fin m → Bool}
    (G : ResidueBoundaryGadget R b) (order : Fin m ≃ S) {s : S → Bool}
    (typed : b = s ∘ order) (shared : S → TemplateSocket) :
    (nameSockets G order typed).templateOccurrence order shared =
      (G.input,(TemplateAddresses.ofPorts G.input G.ports
        (order.trans order.symm) (shared ∘ order) (0,0)).1) :=
  congrArg (fun a : FieldedInput P × TemplateAddresses => (a.1,a.2.1))
    (nameSockets_templateInput G order typed order shared (0,0))

include perArm legal even in
/-- The row serializer gives the literal marked input and every
shared socket of the corresponding placed piece. -/
theorem checkerboardShoreSiteTemplateProgram_exact :
    (checkerboardShoreSiteTemplateProgram D').run (checkerboardShoreSiteSource input v) =
      let G := checkerboardNumberedExchangedSite input well v D' perArm legal even
      G.templateOccurrence G.order (shared input v) := by
  rw [checkerboardShoreSiteTemplateProgram_run,checkerboardNumberedExchangedSite]
  have rawCount : checkerboardSiteArmCountProgram.run (checkerboardShoreSiteSource input v).val = armCount input v :=
    checkerboardSiteArmCountProgram_control _ _
  rw [rawCount]
  split
  · rename_i empty
    have width := checkerboardPrintedArmCount_zero_isolated (graph input) input.success well v empty
    rw [empty,ite_eq_right (Nat.lt_irrefl 0)]
    exact isolatedNativeSiteTemplateProgram_exact R input legal v width _ (shared input v)
  · rename_i present
    rw [ite_eq_left (Nat.pos_of_ne_zero present)]
    let n := armCount input v-1
    let paid := positive_width input v present
    change (siteMarkedTemplateProgram D').run (n, (marks input v,
      checkerboardExchangedSiteAddressesProgram.run (checkerboardShoreSiteSource input v).val)) =
      (nameSockets (closed_blackFaceNativeExchangedSiteSerialization input v D' perArm legal even n paid).gadget
        (order_blackFaceNativeExchangedSiteSerialization input well v n paid) (typed_by_wire input well v n paid)).templateOccurrence
          (order_blackFaceNativeExchangedSiteSerialization input well v n paid) (shared input v)
    rw [show checkerboardExchangedSiteAddressesProgram.run (checkerboardShoreSiteSource input v).val =
      List.ofFn (shared input v ∘ order_blackFaceNativeExchangedSiteSerialization input well v n paid) from
      checkerboardExchangedSiteAddressesProgram_exact (graph input) well input.success input.seed v n paid _]
    rw [siteMarkedTemplateProgram_exact D' n (marks input v)
      (balance input v perArm legal even n paid) (order_blackFaceNativeExchangedSiteSerialization input well v n paid) (shared input v)
      (typed_by_address input well v n paid),occurrence_of_named,occurrence_of_named]

include perArm legal even in
/-- Both nonempty and isolated site rows fit the exchanged
drawing with their original labelled socket owners. -/
theorem checkerboardNumberedExchangedSite_order_next :
    let G := checkerboardNumberedExchangedSite input well v D' perArm legal even
    ∀ i : Fin G.width,
      checkerboardNativeSocketDart (graph input) input.success input.seed (.inl v) (G.order (finRotate G.width i)) =
        checkerboardNativeExchangedRotation (graph input) input.success input.seed
          (checkerboardNativeSocketDart (graph input) input.success input.seed (.inl v) (G.order i)) := by
  let d := checkerboardNativeSocketDart (graph input) input.success input.seed (.inl v)
  let turn := checkerboardNativeExchangedRotation (graph input) input.success input.seed
  let fits (G : NativeOrderedRailPiece R (socket input v) (shore input ∘ wire input v)) : Prop :=
    ∀ i : Fin G.width, d (G.order (finRotate G.width i)) = turn (d (G.order i))
  change fits (checkerboardNumberedExchangedSite input well v D' perArm legal even)
  by_cases empty : armCount input v = 0
  · rw [checkerboardNumberedExchangedSite,dite_eq_left empty]
    exact fun i => Fin.elim0 i
  · rw [checkerboardNumberedExchangedSite,dite_eq_right empty]
    let n := armCount input v-1
    let paid := positive_width input v empty
    let W := order_blackFaceNativeExchangedSiteSerialization input well v n paid
    change ∀ i : Fin (0+checkerboardSiteArity n),
      d (W (finRotate (0+checkerboardSiteArity n) i)) = turn (d (W i))
    intro i
    exact (congrArg d (checkerboardReversedSiteOrder_next (graph input) well input.success input.seed v n paid i)).trans
      (checkerboardExchangedSiteRotation_dart (graph input) input.success input.seed v (W i))

end SymPlGH.Record
