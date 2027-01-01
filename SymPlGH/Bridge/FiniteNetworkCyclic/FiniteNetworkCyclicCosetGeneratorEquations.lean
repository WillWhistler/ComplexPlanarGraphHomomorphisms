module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetAllPairIndicesProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicLinearRows
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedSystem
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithRowAddition
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# The homogeneous equations among the printed Smith generators
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.Structured
open scoped BigOperators

abbrev FiniteNetworkCyclicCosetGeneratorEquations.N := natBitEncoding
open FiniteNetworkCyclicCosetGeneratorEquations
abbrev FiniteNetworkCyclicCosetGeneratorEquations.W := listBitEncoding N
abbrev FiniteNetworkCyclicCosetGeneratorEquations.G := listBitEncoding W
abbrev FiniteNetworkCyclicCosetGeneratorEquations.Pair := prodBitEncoding N N
abbrev FiniteNetworkCyclicCosetGeneratorEquations.Row := prodBitEncoding (listBitEncoding Pair) N
abbrev FiniteNetworkCyclicCosetGeneratorEquations.Entry := prodBitEncoding N (prodBitEncoding N W)

def generatorEquationTermProgram :
    Program (ℕ × (ℕ × List ℕ)) (ℕ × ℕ) Entry Pair := by
  let coordinate := projectFirst N (prodBitEncoding N W)
  let generator := projectSecond N (prodBitEncoding N W)
  let index := (projectFirst N W).comp generator
  let word := (projectSecond N W).comp generator
  let entry := (selectFramedListGetD N 0).comp (coordinate.fanout word)
  exact index.fanout entry

def generatorEquationProgram :
    Program (List (List ℕ) × ℕ) NumericRow (prodBitEncoding G N) Row := by
  let generators := (enumerateFramedList W).comp (projectFirst G N)
  let terms := (retainedWordRow generatorEquationTermProgram).comp
    ((projectSecond G N).fanout generators)
  exact terms.fanout (constant _ N 0)

private theorem generatorEquationProgram_run (generators : List (List ℕ)) (coordinate : ℕ) :
    generatorEquationProgram.run (generators,coordinate) =
      (List.ofFn fun i : Fin generators.length => (i.val, (generators.get i)[coordinate]?.getD 0),0) := by
  simp only [generatorEquationProgram,generatorEquationTermProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,constant_run,retainedWordRow_run,enumerateFramedList_run,
    List.mapIdx_eq_ofFn,List.map_ofFn,Function.comp_def,selectFramedListGetD_run]

/-- Print one equation per ambient coordinate. The unknowns are the
coefficients of the printed generators in their original order. -/
def cosetGeneratorKernelSystemProgram :
    Program CosetWord SystemWord cosetEncoding sizedSystemEncoding := by
  let tail := projectSecond N (prodBitEncoding W G)
  let offset := (projectFirst W G).comp tail
  let generators := (projectSecond W G).comp tail
  let coordinates := unaryRange.comp ((framedListLengthUnary N).comp offset)
  let rows := (retainedWordRow generatorEquationProgram).comp (generators.fanout coordinates)
  exact ((framedListLengthUnary W).comp generators).fanout rows

/-- The generator kernel program writes the kernel system of the coset generators. -/
theorem cosetGeneratorKernelSystemProgram_run (coset : CosetWord) :
    cosetGeneratorKernelSystemProgram.run coset =
      (coset.2.2.length,List.ofFn fun coordinate : Fin coset.2.1.length =>
        (List.ofFn fun i : Fin coset.2.2.length =>
          (i.val,(coset.2.2.get i)[coordinate.val]?.getD 0),0)) := by
  simp only [cosetGeneratorKernelSystemProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    framedListLengthUnary_run,unaryRange_run,retainedWordRow_run,generatorEquationProgram_run]
  rw [← List.map_coe_finRange_eq_range,List.map_map,← List.ofFn_eq_map]
  rfl

/-- The kernel equations admit exactly the coefficient words that
give the zero homogeneous displacement on the original coset. -/
theorem cosetGeneratorKernelSystemProgram_solution_iff
    (modulus : ℕ) (coset : CosetWord) (valid : CosetValid modulus coset)
    (c : Fin coset.2.2.length → ZMod modulus) :
    SystemSolution modulus (cosetGeneratorKernelSystemProgram.run coset) (List.ofFn fun i => (c i).val) ↔
      cosetTypedGeneratorHom modulus coset c = 0 := by
  have : NeZero modulus := ⟨valid.1.ne'⟩
  let equation (j : Fin coset.2.1.length) : NumericRow :=
    (List.ofFn fun i : Fin coset.2.2.length => (i.val,(coset.2.2.get i)[j.val]?.getD 0),0)
  have canonical (i : Fin coset.2.2.length) (j : ℕ) :
      (coset.2.2.get i)[j]?.getD 0 < modulus := by
    by_cases h : j < (coset.2.2.get i).length
    · rw [List.getElem?_eq_getElem h,Option.getD_some]
      exact (valid.2.2.2.2 _ (List.get_mem _ _)).2 _ (List.getElem_mem h)
    · simpa only [List.getElem?_eq_none (Nat.le_of_not_gt h),Option.getD_none] using valid.1
  have systemValid : SystemValid modulus (coset.2.2.length,List.ofFn equation) := by
    refine ⟨valid.1,?_⟩
    intro row mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    refine ⟨valid.1,?_⟩
    intro term used
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp used
    exact ⟨i.isLt,canonical i j.val⟩
  have evaluates (j : Fin coset.2.1.length) :
      linearRowValue modulus (List.ofFn fun i => (c i).val) (equation j).1 =
        (cosetTypedGeneratorHom modulus coset c) (Fin.cast valid.2.1 j) := by
    simp only [equation,linearRowValue,List.map_ofFn,List.sum_ofFn,List.getElem?_ofFn,
      cosetTypedGeneratorHom,
      AddMonoidHom.coe_mk,ZeroHom.coe_mk,cosetTypedGenerator,cosetTypedVector,Fin.val_cast]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply,dite_eq_left i.isLt,Option.getD_some,ZMod.natCast_zmod_val,
      List.get_eq_getElem,List.getElem?_eq_getElem i.isLt]
    exact mul_comm _ _
  rw [cosetGeneratorKernelSystemProgram_run,systemSolution_iff_linearRows]
  change (SystemValid modulus (coset.2.2.length,List.ofFn equation) ∧ _ ∧ _ ∧ _) ↔ _
  have canonicalWord : ∀ value ∈ (List.ofFn fun i => (c i).val), value < modulus := by
    intro _ mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact ZMod.val_lt _
  constructor
  · rintro ⟨_,_,_,sat⟩
    funext coordinate
    let j : Fin coset.2.1.length := Fin.cast valid.2.1.symm coordinate
    have h := sat (equation j) (List.mem_ofFn.mpr ⟨j,rfl⟩)
    rw [evaluates] at h
    simpa only [j,Fin.cast_cast,Fin.cast_eq_self,equation,Nat.cast_zero,Pi.zero_apply] using h
  · intro h
    refine ⟨systemValid,List.length_ofFn,canonicalWord,fun r mem => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    rw [evaluates,h]
    simp only [Nat.cast_zero,Pi.zero_apply]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
