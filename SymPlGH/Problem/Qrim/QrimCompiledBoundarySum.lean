module

public import SymPlGH.Problem.Qrim.QrimCompiledDrawing
public import PlanarHom.FixedGadgetNetworkSemantics

/-!
# Sum the actual paid coupon interiors at their issued boundary

The shared assignment in the mixed evaluator is kept at the
printed old, column and row-cut vertices. Each original directed
return contributes the template read on its own numbered pins.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.Complexity PlanarHom.FixedGadgetNetwork PlanarHom.MultiGraph
open PlanarHom.MultiGraph.PlaneDrawing SymPlGH.Complexity.Structured Kasteleyn
open scoped Classical BigOperators


attribute [local irreducible] numberedQrimNetworkProgram numberedQrimContactRowsProgram numberedQrimVerticesProgram

variable {g : MixedCode} {b domains : ℕ} {valid : g.Valid b (domains+2)}
  {D : PlaneDrawing (g.toMultiGraph valid)} {A : ExactRibbonAtlas D}
  {returns : Finset (Fin g.edges.length)} {column : Fin g.vertices → Bool}
  (C : QrimPlacedRows A returns column) (input : QrimRowsInput)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃
    QrimRowComponent (g.toMultiGraph valid) returns column)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map
      (realQrimContact (G := g.toMultiGraph valid) Fin.valEmbedding Fin.valEmbedding column)))

abbrev QrimCompiledBoundarySum.issued := numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)
open QrimCompiledBoundarySum

abbrev bare_qrimCompiledBoundarySum (paidP maskQ : Fin b) (tag : Fin 2) :=
  (numberedQrimNetworkProgram paidP.val maskQ.val tag domains).run (g,numberedQrimContactRowsProgram.run input)

def placedGate (d : QrimReturnDart C.activeReturns) : Gate :=
  (0, qrimNumberedCrossingPortsProgram.run (qrimCouponLayout g.vertices (issued input),
      bodyPortNumber Fin.valEmbedding d.val))

include read in
private theorem placedGate_mem (paidP maskQ : Fin b) (tag : Fin 2) (d : QrimReturnDart C.activeReturns) :
    C.placedGate input d ∈ (bare_qrimCompiledBoundarySum (g := g) (domains := domains) input paidP maskQ tag).gates := by
  rw [actualNetwork_gates]
  exact List.mem_map.mpr ⟨_,(C.numberedQrimVertices_dart_read input Fin.valEmbedding Fin.valEmbedding
    component read _).mpr ⟨d,rfl⟩,rfl⟩

include read in
theorem placedGate_valid (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h : ℕ)
    (d : QrimReturnDart C.activeReturns) :
    (C.placedGate input d).Valid [qrimCrossingTemplate cross maskP maskQ tag h domains]
      (bare_qrimCompiledBoundarySum (g := g) (domains := domains) input paidP maskQ tag).base.vertices :=
  (C.actualNetwork_valid input component read cross maskP maskQ paidP tag h).2.2 _
    (C.placedGate_mem input component read paidP maskQ tag d)

/-- The boundary colours are read from the same numeric assignment,
at the fixed ordered pins of the actual gate on this directed return. -/
def numberedQrimCouponColours {X : Type} (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h : ℕ)
    (σ : Fin (bare_qrimCompiledBoundarySum (g := g) (domains := domains) input paidP maskQ tag).base.vertices → X)
    (d : QrimReturnDart C.activeReturns) : Fin 4 → X :=
  let fit := C.placedGate_valid input component read cross maskP maskQ paidP tag h d
  portsColor (qrimCrossingTemplate cross maskP maskQ tag h domains) (C.placedGate input d).2
    fit.2.1 fit.2.2 σ

theorem numberedQrimCouponColours_at {X : Type} (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h : ℕ)
    (σ : Fin (bare_qrimCompiledBoundarySum (g := g) (domains := domains) input paidP maskQ tag).base.vertices → X)
    (d : QrimReturnDart C.activeReturns) (i : Fin 4) :
    ∃ atPort : Fin (bare_qrimCompiledBoundarySum (g := g) (domains := domains) input paidP maskQ tag).base.vertices,
      atPort.val = (qrimNumberedCrossingPortsProgram.run
        (qrimCouponLayout g.vertices (issued input),bodyPortNumber Fin.valEmbedding d.val)).getD i.val 0 ∧
      C.numberedQrimCouponColours input component read cross maskP maskQ paidP tag h σ d i = σ atPort :=
  ⟨_,rfl,rfl⟩

variable {X K : Type} [Fintype X] [CommSemiring K]

private theorem qrim_gate_product (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h : ℕ)
    (M : Fin b → Matrix X X K) (U : Fin (domains+2) → X → K)
    (σ : Fin (bare_qrimCompiledBoundarySum (g := g) (domains := domains) input paidP maskQ tag).base.vertices → X) :
    let w := bare_qrimCompiledBoundarySum (g := g) (domains := domains) input paidP maskQ tag
    let T := qrimCrossingTemplate cross maskP maskQ tag h domains
    (w.gates.map (gateFactor [T] M U w.base.vertices σ)).prod =
      ∏ d : QrimReturnDart C.activeReturns,
        templateSignature T M U (C.numberedQrimCouponColours input component read cross maskP maskQ paidP tag h σ
            d) := by
  intro w T
  have printed := actualNetwork_gates (g := g) (domains := domains) input paidP.val maskQ.val tag
  have count : w.gates.length = (issued input).1.1.length :=
    (congrArg List.length printed).trans (List.length_map _)
  let pos := (C.numberedQrimDartRank input Fin.valEmbedding Fin.valEmbedding component read).trans (finCongr count.symm)
  have atGate (d : QrimReturnDart C.activeReturns) : w.gates[(pos d).val] = C.placedGate input d := by
    have visible := (C.numberedQrimVertices_dart_read input Fin.valEmbedding Fin.valEmbedding
      component read _).mpr ⟨d,rfl⟩
    have lookup := List.getElem?_idxOf visible
    have same := congrArg (fun xs => xs[(pos d).val]?) printed
    change (issued input).1.1[(pos d).val]? = _ at lookup
    rw [List.getElem?_eq_getElem (pos d).isLt,List.getElem?_map,lookup,Option.map_some] at same
    exact Option.some.inj same
  rw [← List.ofFn_getElem (xs := w.gates),List.map_ofFn,List.prod_ofFn]
  symm
  refine Fintype.prod_equiv pos _ _ (fun d => ?_)
  simp only [Function.comp_apply,atGate]
  have fit := C.placedGate_valid input component read cross maskP maskQ paidP tag h d
  rw [gateFactor,dite_eq_left fit]
  rfl

/-- The evaluated compiled graph sums the private template interiors
at the exact directed original Q/P/Q/P ports. The base still retains
all original unary entries and the numbered gap/return factors. -/
theorem actualQrimCompile_boundarySum (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h : ℕ)
    (M : Fin b → Matrix X X K) (U : Fin (domains+2) → X → K) :
    let w := bare_qrimCompiledBoundarySum (g := g) (domains := domains) input paidP maskQ tag
    let T := qrimCrossingTemplate cross maskP maskQ tag h domains
    (∑ σ : Fin (compile [T] w).vertices → X, factor (compile [T] w) M U σ) =
      ∑ σ : Fin w.base.vertices → X, factor w.base M U σ *
        ∏ d : QrimReturnDart C.activeReturns,
          templateSignature T M U (C.numberedQrimCouponColours input component read cross maskP maskQ paidP tag h σ
              d) := by
  intro w T
  have fit := C.actualNetwork_valid input component read cross maskP maskQ paidP tag h
  rw [sum_factor_compile [T] fit.2.1 M U w.base.vertices w.base w.gates fit.1 le_rfl fit.2.2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact congrArg (factor w.base M U σ * ·)
    (C.qrim_gate_product input component read cross maskP maskQ paidP tag h M U σ)

end SymPlGH.TwoSorted.QrimPlacedRows
