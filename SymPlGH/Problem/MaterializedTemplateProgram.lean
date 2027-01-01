module

public import SymPlGH.Problem.MaterializedTemplateLayout
public import PlanarHom.ListPrefixMachines
public import PlanarHom.ListFlattenMachines

/-!
# Polynomial-time substitution of a materialized two-port body

Each source occurrence gets its own block of private vertices.
The writer computes its offset from the preceding private widths,
copies the corresponding fragment and flattens the occurrence
lists. The serialized family includes a runtime body at its last
label and retains every fixed companion template.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.FixedGadgetNetwork

open Complexity PairProjectionMachines Polynomial

private abbrev N := BitEncoding.nat
private abbrev un := BitEncoding.unaryNat
private abbrev E := edgeItemEncoding
abbrev MaterializedTemplateProgram.G := MixedCode.encoding
open MaterializedTemplateProgram
private abbrev Val := ℕ × ℕ × ℕ

private theorem fp_sumUnary : FP un.list un (List.sum : List ℕ → ℕ) := by
  have foldSum (a : ℕ) (xs : List ℕ) : xs.foldl (·+·) a = a+xs.sum := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  have loop := ListFoldMachines.fp_foldl un un (·+·) UnaryPolynomialMachines.fp_add (X+1) (by
    intro a xs i _
    have h := ListFlattenMachines.payloadSize_le_word un xs
    rw [ListFlattenMachines.payloadSize_eq] at h
    simp only [un,BitEncoding.unaryNat_length] at h
    change 2*(xs.map id).sum+xs.length ≤ _ at h
    rw [List.map_id] at h
    have smaller : (xs.take i).sum ≤ xs.sum := by
      have split := congrArg (List.sum : List ℕ → ℕ) (List.take_append_drop i xs)
      simp only [List.sum_append] at split
      omega
    simp only [foldSum,un,BitEncoding.unaryNat_length,BitEncoding.prod_length,eval_add,eval_X,eval_one]
    omega)
  exact (((fp_const un.list un 0).pair (fp_id un.list)).comp loop).congr
    (fun xs => by simp [Function.comp_apply,foldSum])

private theorem fp_fragment (companions : List Template) :
    FP (G.prod (un.prod E)) G (fun p : MixedCode × ℕ × Val => materializedFragment companions p.1 p.2.1 p.2.2) := by
  let input := G.prod (un.prod E)
  have body := fp_fst G (un.prod E)
  have rest := fp_snd G (un.prod E)
  have offset := rest.comp (fp_fst un E)
  have e := rest.comp (fp_snd un E)
  have src := e.comp (fp_fst N (N.prod N))
  have dstAndLabel := e.comp (fp_snd N (N.prod N))
  have dst := dstAndLabel.comp (fp_fst N N)
  have label := dstAndLabel.comp (fp_snd N N)
  have blank : FP input G (fun p => ⟨p.2.1,[],[]⟩) :=
    (offset.pair ((fp_const input E.list []).pair (fp_const input unaryItemEncoding.list []))).transportOutput
      (fun _ => rfl)
  have useBody := (body.pair (blank.pair (src.pair dst))).comp fp_attachTwoPortBody
  have useFixed := (blank.pair (e.comp EdgeSubstitution.fp_gate)).comp (fp_compileStep companions)
  have selected := (label.pair (fp_const input N companions.length)).comp NatListSumMachines.fp_equal
  exact (selected.ite useBody useFixed).congr (fun p => (materializedFragment_choice companions p.1 p.2.1 p.2.2).symm)

private theorem fp_width (companions : List Template) :
    FP (G.prod E) un (fun p : MixedCode × Val => materializedWidth companions p.1 p.2) := by
  have body := fp_fst G E
  have e := fp_snd G E
  exact ((body.pair ((fp_const (G.prod E) un 0).pair e)).comp (fp_fragment companions)).comp MixedCode.fp_vertices

private theorem fp_widths (companions : List Template) :
    FP (G.prod E.list) un.list (fun p : MixedCode × List Val => p.2.map (materializedWidth companions p.1)) :=
  ListContextMachines.fp_mapWithContext G E un _ (fp_width companions)

private theorem fp_fragments (companions : List Template) :
    FP (G.prod (un.prod E.list)) G.list
      (fun p : MixedCode × ℕ × List Val => materializedFragments companions p.1 p.2.1 p.2.2) := by
  let context := G.prod (un.prod E.list)
  let row := E.prod N
  have ctx := fp_fst context row
  have arg := fp_snd context row
  have body := ctx.comp (fp_fst G (un.prod E.list))
  have carried := ctx.comp (fp_snd G (un.prod E.list))
  have offset := carried.comp (fp_fst un E.list)
  have es := carried.comp (fp_snd un E.list)
  have e := arg.comp (fp_fst E N)
  have i := arg.comp (fp_snd E N)
  have precedingEdges := (es.pair i).comp (ListPrefixMachines.fp_take E)
  have width := ((body.pair precedingEdges).comp (fp_widths companions)).comp fp_sumUnary
  have absolute := (offset.pair width).comp UnaryPolynomialMachines.fp_add
  have bodyProgram := (body.pair (absolute.pair e)).comp (fp_fragment companions)
  have rows := (fp_snd G (un.prod E.list)).comp ((fp_snd un E.list).comp (ListIndexMachines.fp_zipIdx E))
  exact ((fp_id context).pair rows).comp (ListContextMachines.fp_mapWithContext context row G _ bodyProgram)

/-- The actual compiler for a runtime body and its fixed companion
templates gives the same word as the instantiated template bank. -/
theorem fp_substituteMaterialized (companions : List Template) :
    FP (G.prod G) G (fun p => EdgeSubstitution.substitute (companions ++ [twoPortTemplate p.1]) p.2) := by
  have body := fp_fst G G
  have host := fp_snd G G
  have offset := host.comp MixedCode.fp_vertices
  have es := host.comp MixedCode.fp_edges
  have widths := ((body.pair es).comp (fp_widths companions)).comp fp_sumUnary
  have vertices := (offset.pair widths).comp UnaryPolynomialMachines.fp_add
  have frags := (body.pair (offset.pair es)).comp (fp_fragments companions)
  have edges := (frags.comp (ListMapMachines.fp_map G E.list _ MixedCode.fp_edges)).comp (ListFlattenMachines.fp_flatten E)
  have newMarks := (frags.comp (ListMapMachines.fp_map G unaryItemEncoding.list _ MixedCode.fp_unaries)).comp
    (ListFlattenMachines.fp_flatten unaryItemEncoding)
  have unaries := ((host.comp MixedCode.fp_unaries).pair newMarks).comp (ListMutationMachines.fp_append unaryItemEncoding)
  apply (vertices.pair (edges.pair unaries)).transportOutput
  intro p
  rw [substitute_eq_materializedFragments]
  simp only [MixedCode.encoding,BitEncoding.retract,Function.comp_apply,List.flatMap]
  rfl

end PlanarHom.FixedGadgetNetwork
