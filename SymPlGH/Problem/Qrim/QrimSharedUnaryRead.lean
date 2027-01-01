module

public import SymPlGH.Problem.Qrim.QrimSharedAssignments

/-!
# Read every original unary and the two new domain blocks

The unaries on the old chart remain in their original order.
The two added readouts evaluate at the same private column sites
and four-cut row blocks just used by the paid gates.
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

private abbrev issued := numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)

abbrev QrimSharedUnaryRead.network (paidP paidQ : Fin b) (tag : Fin 2) :=
  (numberedQrimNetworkProgram paidP.val paidQ.val tag domains).run
    (g,numberedQrimContactRowsProgram.run input)
open QrimSharedUnaryRead

variable {X K : Type} [CommSemiring K]

private theorem shared_read_unary (paidP paidQ : Fin b) (tag : Fin 2)
    (U : Fin (domains+2) → X → K) (a : C.SharedSite → X)
    (s : C.SharedSite) (l : Fin (domains+2)) :
    let w := network (g := g) (domains := domains) input paidP paidQ tag
    let chart := C.numberedQrimNetworkSiteEquiv input component read paidP paidQ tag
    MixedCode.unaryValue w.base.vertices (domains+2) U (a ∘ chart.symm) ((chart s).val,l.val) =
      U l (a s) := by
  intro w chart
  have bound : (chart s).val < w.base.vertices ∧ l.val < domains+2 := ⟨(chart s).isLt,l.isLt⟩
  simp only [MixedCode.unaryValue,dite_eq_left bound,Function.comp_apply,chart.symm_apply_apply,Fin.eta]

/-- Unchanged original unary values and each printed sort pin,
specialised only to the reached numeric chart of this same network. -/
theorem actualQrimBase_unaryProduct (paidP paidQ : Fin b) (tag : Fin 2)
    (U : Fin (domains+2) → X → K) (a : C.SharedSite → X) :
    let w := network (g := g) (domains := domains) input paidP paidQ tag
    let chart := C.numberedQrimNetworkSiteEquiv input component read paidP paidQ tag
    let old (v : Fin g.vertices) := a (.inl (.inl v))
    (w.base.unaries.map (MixedCode.unaryValue w.base.vertices (domains+2) U (a ∘ chart.symm))).prod =
      (g.unaries.map (MixedCode.unaryValue g.vertices (domains+2) U old)).prod *
      (∏ p : C.PrivateColumnSite, U (Fin.natAdd domains (1-tag)) (a (.inl (.inr p)))) *
      ∏ p : {e // e ∈ C.activeReturns} × Fin 4, U (Fin.natAdd domains tag) (a (.inr p)) := by
  intro w chart old
  let q := (issued input).2.length
  let cuts := (issued input).1.2.length
  let F := MixedCode.unaryValue w.base.vertices (domains+2) U (a ∘ chart.symm)
  let colMarks := (List.range q).map (fun i => (g.vertices+i,domains+(1-tag).val))
  let rowMarks := (List.range (4*cuts)).map (fun i => (g.vertices+q+i,domains+tag.val))
  have written : w.base.unaries = g.unaries ++ colMarks ++ rowMarks := by
    change ((numberedQrimNetworkProgram paidP.val paidQ.val tag domains).run
      (g,numberedQrimContactRowsProgram.run input)).base.unaries = _
    rw [numberedQrimNetworkProgram_run]
    change g.unaries ++ (colMarks ++ rowMarks) = _
    exact (List.append_assoc g.unaries colMarks rowMarks).symm
  have orig :
      g.unaries.map F = g.unaries.map (MixedCode.unaryValue g.vertices (domains+2) U old) := by
    apply List.map_congr_left
    intro entry onTape
    obtain ⟨oldFits,labelFits⟩ := valid.2 entry onTape
    let s : C.SharedSite := .inl (.inl ⟨entry.1,oldFits⟩)
    let k : Fin (domains+2) := ⟨entry.2,labelFits⟩
    have name : (chart s).val = entry.1 := rfl
    have paid := C.shared_read_unary input component read paidP paidQ tag U a s k
    change F ((chart s).val,k.val) = _ at paid
    rw [name] at paid
    exact paid.trans (by
      simp only [MixedCode.unaryValue,dite_eq_left (And.intro oldFits labelFits),old]
      rfl)
  let qRank := C.numberedQrimColumnRank input Fin.valEmbedding Fin.valEmbedding component read
  have qProduct :
      (colMarks.map F).prod =
        ∏ p : C.PrivateColumnSite, U (Fin.natAdd domains (1-tag)) (a (.inl (.inr p))) := by
    simp only [colMarks,List.map_map]
    rw [← List.map_coe_finRange_eq_range,List.map_map,← List.ofFn_eq_map,List.prod_ofFn]
    symm
    refine Fintype.prod_equiv qRank _ _ (fun p => ?_)
    have name : (chart (.inl (.inr p))).val = g.vertices+(qRank p).val := rfl
    have paid := C.shared_read_unary input component read paidP paidQ tag U a (.inl (.inr p)) (Fin.natAdd domains (1-tag))
    change F ((chart (.inl (.inr p))).val,(Fin.natAdd domains (1-tag)).val) = _ at paid
    rw [name] at paid
    exact paid.symm
  let rRank := C.numberedQrimReturnRank input Fin.valEmbedding Fin.valEmbedding component read
  let block := ((rRank.prodCongr (Equiv.refl (Fin 4))).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm cuts 4))
  have rProduct :
      (rowMarks.map F).prod =
        ∏ p : {e // e ∈ C.activeReturns} × Fin 4, U (Fin.natAdd domains tag) (a (.inr p)) := by
    simp only [rowMarks,List.map_map]
    rw [← List.map_coe_finRange_eq_range,List.map_map,← List.ofFn_eq_map,List.prod_ofFn]
    symm
    refine Fintype.prod_equiv block _ _ (fun p => ?_)
    have name : (chart (.inr p)).val = g.vertices+q+(block p).val := rfl
    have paid := C.shared_read_unary input component read paidP paidQ tag U a (.inr p) (Fin.natAdd domains tag)
    change F ((chart (.inr p)).val,(Fin.natAdd domains tag).val) = _ at paid
    rw [name] at paid
    exact paid.symm
  change (w.base.unaries.map F).prod = _
  rw [written,List.map_append,List.map_append,List.prod_append,List.prod_append,orig,qProduct,rProduct]

end SymPlGH.TwoSorted.QrimPlacedRows
