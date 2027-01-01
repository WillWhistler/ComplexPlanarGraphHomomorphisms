module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductFiniteTableRead
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductReadEvaluator
public import SymPlGH.Core.Finite.FiniteGroupCopyEasyMarkFactorClosure

/-!
# Finite table network evaluation from local certificates
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Bridge.FixedAffineProductPresentation

open SymPlGH.Statement SymPlGH.Complexity.Structured SymPlGH.Core
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] (C : FixedAffineProductPresentation G)
  {d : ℕ} (P : Presentation d) (basis : Fin d ≃ G)

private theorem listProd_easy {X I : Type*} [AddCommGroup X]
    (f : I → X → ℂ) (indices : List I) (localLaw : ∀ i ∈ indices, GroupCopyEasyMark (f i)) :
    GroupCopyEasyMark (fun a => (indices.map (fun i => f i a)).prod) := by
  induction indices with
  | nil => exact groupCopyEasyMark_one
  | cons i tail ih =>
    change GroupCopyEasyMark (fun a => f i a * (tail.map (fun j => f j a)).prod)
    exact groupCopyEasyMark_mul (localLaw i (List.mem_cons_self ..))
      (ih (fun j mem => localLaw j (List.mem_cons_of_mem i mem)))

omit [Fintype G] in
private theorem packetRows_solution_iff
    (input : FixedProductFiniteTableWord P)
    (width : input.2.1 = input.1*C.factorCount)
    (assignment : Fin input.1 → Fin d)
    (word : List ℕ)
    (encoded : word = C.encodeLabelWord basis (List.ofFn fun i => (assignment i).val)) :
    SystemSolution C.commonModulus (input.2.1,(input.2.2.map Prod.fst).flatten) word ↔
      ∀ packet ∈ input.2.2, SystemSolution C.commonModulus (input.2.1,packet.1) word := by
  have labels : word.length = input.2.1 ∧ ∀ a ∈ word, a < C.commonModulus := by
    subst word
    exact ⟨(C.encodeLabelWord_typed_length basis assignment).trans width.symm,
      ((C.annihilatorSystem_solution_iff input.1 _).mpr
        (C.labelWord_valid_of_typed basis assignment)).2.2.1⟩
  constructor
  · intro global packet present
    refine ⟨⟨global.1.1,?_⟩,labels.1,labels.2,?_⟩
    · intro row mem
      exact global.1.2 row (List.mem_flatten.mpr ⟨packet.1,List.mem_map_of_mem present,mem⟩)
    · intro row mem
      exact global.2.2.2 row (List.mem_flatten.mpr ⟨packet.1,List.mem_map_of_mem present,mem⟩)
  · intro localLaw
    refine ⟨⟨C.commonPositive,?_⟩,labels.1,labels.2,?_⟩
    · intro row mem
      obtain ⟨rows,fromPacket,present⟩ := List.mem_flatten.mp mem
      obtain ⟨packet,used,rfl⟩ := List.mem_map.mp fromPacket
      exact (localLaw packet used).1.2 row present
    · intro row mem
      obtain ⟨rows,fromPacket,present⟩ := List.mem_flatten.mp mem
      obtain ⟨packet,used,rfl⟩ := List.mem_map.mp fromPacket
      exact (localLaw packet used).2.2.2 row present

set_option backward.isDefEq.respectTransparency false in
/-- Exact polynomial-time summation of a printed finite-table
network. Each table supplies the affine support equations and its
quadratic-coset certificate at the actual physical positions. -/
theorem exists_fixedProductFiniteTableEvaluator
    {X : Type} (bits : BitEncoding X)
    (print : Program X (FixedProductFiniteTableWord P) bits (fixedProductFiniteTableWordBits P))
    (width : ∀ x, (print.run x).2.1 = (print.run x).1*C.factorCount)
    (supports : ∀ x (assignment : Fin (print.run x).1 → Fin d)
      (packet : FixedProductFiniteTablePacket P), packet ∈ (print.run x).2.2 →
      (SystemSolution C.commonModulus ((print.run x).2.1,packet.1)
        (C.encodeLabelWord basis (List.ofFn fun i => (assignment i).val)) ↔
      fixedProductFiniteTableRead P (List.ofFn fun i => (assignment i).val) packet ≠ 0))
    (easy : ∀ x (packet : FixedProductFiniteTablePacket P), packet ∈ (print.run x).2.2 →
      GroupCopyEasyMark (fun a : Fin (print.run x).1 → G =>
        qbarComplexEmbedding (P.intoQbar
          (fixedProductFiniteTableRead P (List.ofFn fun i => (basis.symm (a i)).val) packet)))) :
    ∃ program : Program X P.K bits P.bitEncoding,
      ∀ x, program.run x = ∑ assignment : Fin (print.run x).1 → Fin d,
        (((print.run x).2.2.map
          (fixedProductFiniteTableRead P (List.ofFn fun i => (assignment i).val))).prod) := by
  let source := (fixedProductFiniteTableSupportProgram P).comp print
  let read := (fixedProductFiniteTableProductProgram P C basis).comp (print.mapFirst (listBitEncoding natBitEncoding))
  have exactSource (x : X) : source.run x =
      ((print.run x).1, (((print.run x).2.1, ((print.run x).2.2.map Prod.fst).flatten),(1,[],[]))) :=
    fixedProductFiniteTableSupportProgram_run P (print.run x)
  have exactRead (x : X) (a : Fin (print.run x).1 → Fin d) :
      read.run (x,C.encodeLabelWord basis (List.ofFn fun i => (a i).val)) =
        ((print.run x).2.2.map (fixedProductFiniteTableRead P (List.ofFn fun i => (a i).val))).prod :=
    fixedProductFiniteTableProductProgram_read P C basis (print.run x) a
  have sourceWidth (x : X) : (source.run x).2.1.1 = (source.run x).1*C.factorCount := by
    simp only [exactSource,width]
  have live (x : X) (a : Fin (source.run x).1 → G) :
      let word := C.encodeLabelWord basis (List.ofFn fun i => (basis.symm (a i)).val)
      SystemSolution C.commonModulus (source.run x).2.1 word ↔ read.run (x,word) ≠ 0 := by
    let b : Fin (print.run x).1 → Fin d := fun i => basis.symm (a i)
    change SystemSolution C.commonModulus (source.run x).2.1
      (C.encodeLabelWord basis (List.ofFn fun i => (b i).val)) ↔
        read.run (x,C.encodeLabelWord basis (List.ofFn fun i => (b i).val)) ≠ 0
    rw [exactSource, exactRead, packetRows_solution_iff C P basis (print.run x) (width x) b _ rfl]
    constructor
    · intro all zero
      obtain ⟨p,mem,hp⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp zero)
      exact (supports x b p mem).mp (all p mem) hp
    · intro nonzero p mem
      apply (supports x b p mem).mpr
      intro zero
      exact nonzero (List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨p,mem,zero⟩))
  have encodedEasy (x : X) :
      GroupCopyEasyMark (fun a : Fin (source.run x).1 → G =>
        qbarComplexEmbedding (P.intoQbar
          (read.run (x,C.encodeLabelWord basis (List.ofFn fun i => (basis.symm (a i)).val))))) := by
    have reads (a : Fin (source.run x).1 → G) :
        qbarComplexEmbedding (P.intoQbar
          (read.run (x,C.encodeLabelWord basis (List.ofFn fun i => (basis.symm (a i)).val)))) =
        ((print.run x).2.2.map (fun packet => qbarComplexEmbedding (P.intoQbar
          (fixedProductFiniteTableRead P (List.ofFn fun i => (basis.symm (a i)).val) packet)))).prod := by
      have exactTable := exactRead x (fun i => basis.symm (a i))
      exact (congrArg (fun y => qbarComplexEmbedding (P.intoQbar y)) exactTable).trans
        (by
          simp only [map_list_prod,List.map_map,Function.comp_def]
          rfl)
    rw [funext reads]
    exact listProd_easy _ _ (easy x)
  obtain ⟨program, evaluated⟩ := C.exists_fixedProductReadEvaluator P basis bits source read sourceWidth live
      encodedEasy
  refine ⟨program,fun x => ?_⟩
  rw [evaluated x]
  apply Fintype.sum_equiv (Equiv.piCongrRight fun _ => basis.symm)
  intro a
  exact exactRead x _

end SymPlGH.Bridge.FixedAffineProductPresentation
