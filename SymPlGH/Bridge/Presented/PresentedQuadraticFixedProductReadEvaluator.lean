module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductReadCoset
public import SymPlGH.Bridge.Presented.PresentedQuadraticAffineCosetSum
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicRootExtension

/-!
# A polynomial-time evaluator with a physical fixed-product weight reader
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Bridge.FixedAffineProductPresentation

open SymPlGH.Statement SymPlGH.Core SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]
  (C : FixedAffineProductPresentation G)
  {d : ℕ} (P : Presentation d) (basis : Fin d ≃ G)
  {X : Type} (bits : BitEncoding X)

abbrev Word_presentedQuadraticFixedProductReadEvaluator := listBitEncoding natBitEncoding

/-- Fixed-product summation from source-paid affine rows and a weight
reader. Its certificates are the support equation for each physical
assignment and quadraticity on the support. There is no ambient
extension requirement on the source's quadratic phase. -/
theorem exists_fixedProductReadEvaluator
    (source : Program X (FixedProductQuadraticNetworkWord P) bits (fixedProductQuadraticNetworkEncoding P))
    (read : Program (X × List ℕ) P.K (prodBitEncoding bits Word_presentedQuadraticFixedProductReadEvaluator) P.bitEncoding)
    (width : ∀ x, (source.run x).2.1.1 = (source.run x).1 * C.factorCount)
    (live : ∀ x (a : Fin (source.run x).1 → G),
      let word := C.encodeLabelWord basis (List.ofFn fun i => (basis.symm (a i)).val)
      SystemSolution C.commonModulus (source.run x).2.1 word ↔ read.run (x,word) ≠ 0)
    (easy : ∀ x, GroupCopyEasyMark (fun a : Fin (source.run x).1 → G =>
      qbarComplexEmbedding (P.intoQbar
        (read.run (x,C.encodeLabelWord basis (List.ofFn fun i => (basis.symm (a i)).val)))))) :
    ∃ program : Program X P.K bits P.bitEncoding,
      ∀ x, program.run x =
        ∑ a : Fin (source.run x).1 → G,
          read.run (x,C.encodeLabelWord basis (List.ofFn fun i => (basis.symm (a i)).val)) := by
  have : NeZero C.commonModulus := ⟨C.commonPositive.ne'⟩
  let embedding := qbarComplexEmbedding.comp P.intoQbar
  obtain ⟨evaluate, exactValue⟩ := exists_fixedCyclicQuadraticEvaluator P C.commonModulus C.commonPositive
  let solve := (fixedCyclicQuadraticSupportProgram P C.commonModulus C.commonPositive).comp
    ((C.liftQuadraticNetworkProgram P).comp source)
  let sumRead := affineCosetReadSumProgram P C.commonModulus bits read evaluate
  let sumClient := sumRead.comp (swapProduct cosetEncoding bits)
  let sumOptional := mapOptionWithRetained sumClient (0,[],[])
  let out := (mapOptionProgram (projectSecond cosetEncoding P.bitEncoding) ((0,[],[]),0)).comp
    (sumOptional.comp (solve.fanout (Program.identity bits)))
  refine ⟨(optionGetD P.bitEncoding 0).comp out, fun x => ?_⟩
  let input := source.run x
  have hsolve : solve.run x =
      (fixedCyclicQuadraticSupportProgram P C.commonModulus C.commonPositive).run
        (C.liftQuadraticNetwork input) := by
    simp only [solve,Program.comp_run,C.liftQuadraticNetworkProgram_run,input]
  simp only [out,Program.comp_run,optionGetD_run,mapOptionProgram_run,
    sumOptional,mapOptionWithRetained_run,Program.fanout_run,Program.identity_run]
  cases answered : solve.run x with
  | none =>
    have absent := (fixedCyclicQuadraticSupportProgram_none_iff
      P C.commonModulus C.commonPositive (C.liftQuadraticNetwork input)).mp (hsolve.symm.trans answered)
    symm
    apply Finset.sum_eq_zero
    intro a _
    by_contra nonzero
    exact absent ⟨_, C.liftQuadraticNetwork_solution_of_encoded basis input (width x)
      (fun i => basis.symm (a i)) ((live x a).mpr nonzero)⟩
  | some coset =>
    obtain ⟨phase, valid, base, quadratic, localRead, total⟩ :=
      C.affineRead_of_liftedSmith P basis input (width x) (fun word => read.run (x,word))
        embedding coset (hsolve.symm.trans answered) (live x) (easy x)
    simp only [Option.map_some,Option.getD_some,projectSecond_run,sumClient,Program.comp_run,swapProduct_run]
    rw [affineCosetReadSumProgram_exact P C.commonModulus C.commonPositive embedding bits read
      evaluate exactValue x coset valid phase quadratic base localRead]
    exact total.symm

end SymPlGH.Bridge.FixedAffineProductPresentation
