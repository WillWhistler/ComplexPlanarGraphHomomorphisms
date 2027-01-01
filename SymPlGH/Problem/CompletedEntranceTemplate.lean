module

public import SymPlGH.Problem.Native.NativeCompletedEntranceSlotReader
public import SymPlGH.Problem.Native.NativeRailRosterExact
public import SymPlGH.Complexity.Structured.FramedList

/-!
# Assign the actual shared ports of a completed entrance owner

The local graph is the selected completed owner's marked graph.
The supplied shared addresses follow its right and left inputs
and its retained outputs. The template allocator reads these
addresses at the same original boundary ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {l r : ℕ} (P : Presentation l r)

/-- The shared ports of a completed entrance. -/
abbrev CompletedEntranceSharedPorts :=
  (List TemplateSocket × List TemplateSocket) × List TemplateSocket

abbrev Sockets_completedEntranceTemplate := listBitEncoding templateSocketBits
abbrev CompletedEntranceTemplate.Columns := prodBitEncoding (prodBitEncoding Sockets_completedEntranceTemplate Sockets_completedEntranceTemplate) Sockets_completedEntranceTemplate
open CompletedEntranceTemplate
abbrev Coupon_completedEntranceTemplate := prodBitEncoding (localCouponBits P) Columns
abbrev Input_completedEntranceTemplate := prodBitEncoding (Coupon_completedEntranceTemplate P) Columns

/-- The shared names follow the original physical contour:
reverse the two input words together, then keep the output order. -/
def completedEntranceTemplateProgram : Program (CompletedEntranceCoupon P × CompletedEntranceSharedPorts)
    (TemplateOccurrence P) (Input_completedEntranceTemplate P) (templateOccurrenceBits P) := by
  let data := (projectFirst (localCouponBits P) Columns).comp (projectFirst (Coupon_completedEntranceTemplate P) Columns)
  let graph := (projectFirst (fieldedInputBits P) Sockets_completedEntranceTemplate).comp data
  let physical := (projectSecond (fieldedInputBits P) Sockets_completedEntranceTemplate).comp data
  let assigned := projectSecond (Coupon_completedEntranceTemplate P) Columns
  let banks := (projectFirst (prodBitEncoding Sockets_completedEntranceTemplate Sockets_completedEntranceTemplate) Sockets_completedEntranceTemplate).comp assigned
  let output := (projectSecond (prodBitEncoding Sockets_completedEntranceTemplate Sockets_completedEntranceTemplate) Sockets_completedEntranceTemplate).comp assigned
  let orderedInput := (reverseFramedList templateSocketBits).comp
    ((appendFramedList templateSocketBits).comp banks)
  let contour := (appendFramedList templateSocketBits).comp (orderedInput.fanout output)
  let positions := (mapFramedList (projectFirst natBitEncoding templateSocketBits)).comp
    ((enumerateFramedList templateSocketBits).comp physical)
  exact graph.fanout (physical.fanout (positions.fanout contour))

private theorem mappedEnumerate_ranges {A : Type} (xs : List A) :
    (xs.mapIdx (fun i x => (i,x))).map Prod.fst = List.range xs.length := by
  rw [List.mapIdx_eq_ofFn,List.map_ofFn,List.ofFn_eq_map,← List.map_coe_finRange_eq_range]
  rfl

/-- The completed entrance template keeps both coupon parts, lists the positions `0, …, n-1` of the
    second part, and takes as ports the reversed concatenation of the two first shared port lists
    followed by the second. -/
theorem completedEntranceTemplateProgram_run (coupon : CompletedEntranceCoupon P)
    (names : CompletedEntranceSharedPorts) :
    (completedEntranceTemplateProgram P).run (coupon,names) =
      (coupon.1.1,coupon.1.2,(List.range coupon.1.2.length),
        (names.1.1 ++ names.1.2).reverse ++ names.2) := by
  have read : (mapFramedList (projectFirst natBitEncoding templateSocketBits)).run =
      List.map (Prod.fst : ℕ × TemplateSocket → ℕ) := rfl
  have banks : (appendFramedList templateSocketBits).run names.1 = names.1.1 ++ names.1.2 :=
    appendFramedList_run templateSocketBits names.1.1 names.1.2
  simp only [completedEntranceTemplateProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,appendFramedList_run,reverseFramedList_run,enumerateFramedList_run,read,
    mappedEnumerate_ranges,banks]

variable {P} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {state : EntranceState source one} (J : EntranceCompletion DL DR state)

/-- Both original input intervals and the retained output use
their supplied shared names at the literal paid boundary indices. -/
theorem EntranceCompletion.completedEntranceTemplateProgram_exact
    (right left : Fin 2 → TemplateSocket) (out : Fin state.arity → TemplateSocket) :
    let actual := J.completedLocalCoupon
    let entry := (completedEntranceTemplateProgram P).run
      (actual,((List.ofFn right,List.ofFn left),List.ofFn out))
    entry.1 = J.owner.placed.gadget.input ∧
      entry.2.1 = (readCoupon J.owner.placed.gadget).2 ∧
      entry.2.2.1 = List.range (4+state.arity) ∧
      entry.2.2.2 = List.ofFn (operatorContour (Fin.append right left) out) := by
  intro actual entry
  rw [show entry = _ from completedEntranceTemplateProgram_run P actual _]
  refine ⟨rfl,rfl,?_,?_⟩
  · simp only [actual,EntranceCompletion.completedLocalCoupon,readCoupon,List.length_ofFn]
  · calc
      _ = (List.ofFn (Fin.append right left)).reverse ++ List.ofFn out := by rw [List.ofFn_fin_append]
      _ = _ := by
        rw [reverse_of_fn_rev,operatorContour,List.ofFn_fin_append]
        rfl

end SymPlGH.TwoSorted.NativeSourceOneRoster
