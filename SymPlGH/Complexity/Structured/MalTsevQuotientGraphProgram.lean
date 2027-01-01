module

public import SymPlGH.Complexity.Structured.MalTsevQuotientRepresentatives
public import SymPlGH.Core.MalTsevQuotientGraph
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.FinitePiGet
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Print the numerical frame of the quotient-last graph

The two sorts occupy disjoint parts of one finite encoding.
Append the actual label to each original witness and to the
computed representative of each attained label.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

noncomputable section

variable {d r n : ℕ} {Context : Type}

local notation "Tuple" => Fin n → Fin d
local notation "W" => listBitEncoding (finBitEncoding d)
local notation "R" => listBitEncoding W
local notation "T" => quotientRepresentativeBits d r
local notation "V" => listBitEncoding (finBitEncoding (d+r))

/-- Interpret a numerical graph row in the original disjoint sorts. -/
def NumericalQuotientGraph (support : Tuple → Prop) (label : Tuple → Fin r)
    (row : Fin (n+1) → Fin (d+r)) : Prop :=
  quotientGraph support label (finSumFinEquiv.symm ∘ row)

/-- The graph operation in the fixed finite encoding. -/
def numericalQuotientOperation (operation : Fin d → Fin d → Fin d → Fin d)
    (quotient : Fin r → Fin r → Fin r → Fin r) (a b c : Fin (d+r)) : Fin (d+r) :=
  finSumFinEquiv (quotientGraphOperation operation quotient
    (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) (finSumFinEquiv.symm c))

/-- Combining two Mal'tsev operations on the two sorts gives a Mal'tsev operation on the numerical
    quotient domain. -/
theorem numericalQuotientOperation_malTsev
    {operation : Fin d → Fin d → Fin d → Fin d} {quotient : Fin r → Fin r → Fin r → Fin r}
    (first : IsMalTsev operation) (second : IsMalTsev quotient) :
    IsMalTsev (numericalQuotientOperation operation quotient) := by
  have laws := quotientGraphOperation_malTsev first second
  exact ⟨fun a b => by simp [numericalQuotientOperation,laws.1],
    fun a b => by simp [numericalQuotientOperation,laws.2]⟩

/-- If the operation preserves the support and the labels are compatible with the quotient
    operation, the combined operation preserves the quotient-last graph. -/
theorem numericalQuotientGraph_preserved {support : Tuple → Prop} {label : Tuple → Fin r}
    {operation : Fin d → Fin d → Fin d → Fin d} {quotient : Fin r → Fin r → Fin r → Fin r}
    (closure : PreservesRelation operation support)
    (hom : ∀ a b c, support a → support b → support c →
      label (tupleTernaryOperation operation a b c) = quotient (label a) (label b) (label c)) :
    PreservesRelation (numericalQuotientOperation operation quotient) (NumericalQuotientGraph support label) := by
  intro a b c ha hb hc
  have preserved := quotientGraph_preserved closure hom _ _ _ ha hb hc
  change quotientGraph support label (fun i => finSumFinEquiv.symm
    (numericalQuotientOperation operation quotient (a i) (b i) (c i)))
  simpa only [numericalQuotientOperation, Function.comp_apply,
    Equiv.symm_apply_apply] using preserved

/-- The quotient graph with a coordinate for each original entry
and the extra, separately typed label at the end. -/
def numericalQuotientGraphRow (label : Tuple → Fin r) (row : Tuple) : Fin (n+1) → Fin (d+r) :=
  finSumFinEquiv ∘ quotientGraphRow label row

def printQuotientGraphRowProgram (bits : BitEncoding Context)
    (query : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) (finBitEncoding r)) :
    Program (Context × List (Fin d)) (List (Fin (d+r))) (prodBitEncoding bits W) V := by
  let encoding := finBitEncoding (d+r)
  let old := mapFramedList (ofFiniteDomain (finBitEncoding d) encoding (Fin.castAdd r))
  let tag := (ofFiniteDomain (finBitEncoding r) encoding (Fin.natAdd d)).comp query
  exact (appendFramedList encoding).comp ((old.comp (projectSecond bits W)).fanout
    ((singletonFramedList encoding).comp tag))

private theorem printQuotientGraphRowProgram_run (bits : BitEncoding Context)
    (query : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) (finBitEncoding r))
    (context : Context) (word : List (Fin d)) :
    (printQuotientGraphRowProgram bits query).run (context,word) =
      word.map (Fin.castAdd r) ++ [Fin.natAdd d (query.run (context,word))] := by
  simp [printQuotientGraphRowProgram]

private theorem printQuotientGraphRowProgram_ofFn (bits : BitEncoding Context)
    (query : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) (finBitEncoding r))
    (context : Context) (label : Tuple → Fin r) (a : Tuple)
    (read : query.run (context,List.ofFn a) = label a) :
    (printQuotientGraphRowProgram bits query).run (context,List.ofFn a) =
      List.ofFn (numericalQuotientGraphRow label a) := by
  rw [printQuotientGraphRowProgram_run, read, List.ofFn_succ_last, List.map_ofFn]
  congr 1
  · apply congrArg List.ofFn
    funext i
    simp [numericalQuotientGraphRow]
  · simp [numericalQuotientGraphRow]

def quotientRepresentativeWordsProgram :
    Program (Fin r → Option (List (Fin d))) (List (List (Fin d))) T R :=
  let slots := listFixedPrograms T (optionBitEncoding W) (List.ofFn (finitePiGet fun _ => optionBitEncoding W))
  (compactOptionFramedList W []).comp slots

private theorem mem_quotientRepresentativeWordsProgram_iff
    (table : Fin r → Option (List (Fin d))) (word : List (Fin d)) :
    word ∈ quotientRepresentativeWordsProgram.run table ↔ ∃ i, table i = some word := by
  simp only [quotientRepresentativeWordsProgram, Program.comp_run, compactOptionFramedList_run,
    listFixedPrograms_run, List.map_ofFn, List.mem_filterMap, List.mem_ofFn]
  constructor
  · rintro ⟨entry,⟨i,same⟩,read⟩
    exact ⟨i,same.trans read⟩
  · rintro ⟨i,read⟩
    exact ⟨some word,⟨i,read⟩,rfl⟩

/-- Write an original-support frame with a final numerical label,
including a witness of each occupied label slot. -/
def numericalQuotientGraphFrameProgram (bits : BitEncoding Context)
    (query : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) (finBitEncoding r))
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (Context × List (List (Fin d))) (List (List (Fin (d+r))))
      (prodBitEncoding bits R) (listBitEncoding V) := by
  let context := projectFirst bits R
  let base := projectSecond bits R
  let slots := quotientRepresentativesProgram bits query fallback operation
  let witnesses := quotientRepresentativeWordsProgram.comp slots
  let all := (appendFramedList W).comp (base.fanout witnesses)
  exact (retainedWordRow (printQuotientGraphRowProgram bits query)).comp (context.fanout all)

private theorem relabel_frame {A B : Type*} {m : ℕ} (e : A ≃ B)
    {relation frame : (Fin m → A) → Prop} (source : MalTsevFrame relation frame) :
    MalTsevFrame (fun a => relation (e.symm ∘ a)) (fun a => frame (e.symm ∘ a)) := by
  have same (a : Fin m → A) : e.symm ∘ (e ∘ a) = a := by
    funext i
    exact e.symm_apply_apply (a i)
  refine ⟨fun a => source.subset (e.symm ∘ a), ?_, ?_⟩
  · intro row live
    obtain ⟨a,read⟩ := source.nonempty_of_nonempty (e.symm ∘ row) live
    exact ⟨e ∘ a, by rwa [same]⟩
  · intro i a b activeA activeB sharedPrefix
    obtain ⟨u,v,hu,hv,atU,atV,earlier⟩ := source.commonPrefix i (e.symm ∘ a) (e.symm ∘ b)
      activeA activeB (fun j h => congrArg e.symm (sharedPrefix j h))
    refine ⟨e ∘ u,e ∘ v,by rwa [same],by rwa [same],?_,?_,fun j h => congrArg e (earlier j h)⟩
    · exact (congrArg e atU).trans (e.apply_symm_apply (a i))
    · exact (congrArg e atV).trans (e.apply_symm_apply (b i))

/-- The printed rows give an exact common-prefix frame for the labelled
graph and have one more coordinate than the original support. -/
theorem numericalQuotientGraphFrameProgram_isFrame (bits : BitEncoding Context)
    (query : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) (finBitEncoding r))
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (context : Context) (seeds : List (List (Fin d))) (support : Tuple → Prop) (label : Tuple → Fin r)
    (frame : MalTsevFrame support (fun a => List.ofFn a ∈ seeds))
    (wellFormed : ∀ word ∈ seeds, ∃ a : Tuple, List.ofFn a = word)
    (read : ∀ a, support a → query.run (context,List.ofFn a) = label a)
    (preserves : PreservesRelation operation support) (malTsev : IsMalTsev operation)
    (congruent : LabelCongruence operation support label) :
    let output := (numericalQuotientGraphFrameProgram bits query fallback operation).run (context,seeds)
    (∀ row ∈ output, row.length = n+1) ∧
      MalTsevFrame (NumericalQuotientGraph support label) (fun row => List.ofFn row ∈ output) := by
  let reps := (quotientRepresentativesProgram bits query fallback operation).run (context,seeds)
  obtain ⟨repSound,repCover⟩ := quotientRepresentativesProgram_exact bits query fallback operation
    context seeds support label frame wellFormed read preserves malTsev congruent
  let available (a : Tuple) := List.ofFn a ∈ seeds ∨ ∃ i, reps i = some (List.ofFn a)
  have extendedSound (a : Tuple) (live : available a) : support a := by
    rcases live with seed | ⟨i,sel⟩
    · exact frame.subset a seed
    · obtain ⟨b,hb,same,_⟩ := repSound i _ sel
      exact (List.ofFn_injective same).symm ▸ hb
  have extendedCover (a : Tuple) (live : support a) : ∃ b, available b ∧ label b = label a := by
    obtain ⟨word,slot⟩ := (repCover (label a)).mpr ⟨a,live,rfl⟩
    obtain ⟨b,hb,rfl,same⟩ := repSound (label a) word slot
    exact ⟨b,Or.inr ⟨label a,slot⟩,same⟩
  have originalFrame := frame.quotientGraph_frame label (extended := available)
    (fun _ h => Or.inl h) extendedSound extendedCover
  let e : Fin d ⊕ Fin r ≃ Fin (d+r) := finSumFinEquiv
  have codedFrame := relabel_frame e originalFrame
  intro output
  have outputRead (word : List (Fin (d+r))) :
      word ∈ output ↔ ∃ a, available a ∧ List.ofFn (numericalQuotientGraphRow label a) = word := by
    change word ∈ (retainedWordRow (printQuotientGraphRowProgram bits query)).run
      (context,seeds ++ quotientRepresentativeWordsProgram.run reps) ↔ _
    rw [retainedWordRow_run, List.mem_map]
    constructor
    · rintro ⟨raw,present,rfl⟩
      rcases List.mem_append.mp present with seed | generated
      · obtain ⟨a,rfl⟩ := wellFormed raw seed
        have live := frame.subset a seed
        exact ⟨a,Or.inl seed,(printQuotientGraphRowProgram_ofFn bits query context label a (read a live)).symm⟩
      · obtain ⟨i,slot⟩ := (mem_quotientRepresentativeWordsProgram_iff reps raw).mp generated
        obtain ⟨a,live,rfl,_⟩ := repSound i raw slot
        exact ⟨a,Or.inr ⟨i,slot⟩,(printQuotientGraphRowProgram_ofFn bits query context label a (read a live)).symm⟩
    · rintro ⟨a,present,rfl⟩
      refine ⟨List.ofFn a, List.mem_append.mpr ?_, printQuotientGraphRowProgram_ofFn bits query context label a
        (read a (extendedSound a present))⟩
      exact present.imp id ((mem_quotientRepresentativeWordsProgram_iff reps _).mpr)
  refine ⟨fun word live => ?_, ?_⟩
  · obtain ⟨a,_,rfl⟩ := (outputRead word).mp live
    exact List.length_ofFn
  have sameFrame : (fun row : Fin (n+1) → Fin (d+r) => List.ofFn row ∈ output) =
      (fun row => quotientGraph available label (e.symm ∘ row)) := by
    funext row
    apply propext
    rw [outputRead]
    constructor
    · rintro ⟨a,ha,code⟩
      refine ⟨a,ha,?_⟩
      rw [← List.ofFn_injective code]
      funext i
      exact (e.symm_apply_apply _).symm
    · rintro ⟨a,ha,readRow⟩
      refine ⟨a,ha,congrArg List.ofFn ?_⟩
      funext i
      exact (congrArg e (congrFun readRow i)).trans (e.apply_symm_apply (row i))
  rw [sameFrame]
  exact codedFrame

end
end SymPlGH.Complexity.Structured
