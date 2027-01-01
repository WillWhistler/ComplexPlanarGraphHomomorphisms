module

public import SymPlGH.Problem.CaiChen.CaiChenLastCoordinateFibre
public import SymPlGH.Complexity.Structured.MalTsevQuotientGraphProgram
public import SymPlGH.Complexity.Structured.MalTsevQuotientOperationProgram
public import SymPlGH.Complexity.Structured.FiniteProgramSelection

/-!
# Exact support frames for finite label fibres

Compute the quotient graph, using the original support's oracle.
The induced operation is read from representatives of the current
record. Pinning its last coordinate produces the requested fibre.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Complexity.Structured
open scoped Classical

noncomputable section

variable {d r n : ℕ} {Context : Type}

local notation "Tuple" => Fin n → Fin d
local notation "W" => listBitEncoding (finBitEncoding d)
local notation "R" => listBitEncoding W
local notation "M" => listBitEncoding unitBitEncoding
local notation "Q" => finBitEncoding r
local notation "V" => listBitEncoding (finBitEncoding (d+r))

def readTaggedLetter (fallback : Fin d) (letter : Fin (d+r)) : Fin d :=
  (finSumFinEquiv.symm letter).elim id (fun _ => fallback)

@[simp] theorem readTaggedLetter_castAdd (fallback a : Fin d) :
    readTaggedLetter (r := r) fallback (Fin.castAdd r a) = a := by
  rw [← finSumFinEquiv_apply_left]
  simp [readTaggedLetter]

private theorem numericalQuotientTagProjection_iff (support : Tuple → Prop) (label : Tuple → Fin r)
    (tag : Fin r) (projected : Fin n → Fin (d+r)) :
    lastCoordinateProjection
        (fun row => NumericalQuotientGraph support label row ∧ row (Fin.last n) = Fin.natAdd d tag) projected ↔
      ∃ a, support a ∧ label a = tag ∧ projected = Fin.castAdd r ∘ a := by
  constructor
  · rintro ⟨row,⟨⟨a,live,read⟩,last⟩,prefixRead⟩
    have originalRow : numericalQuotientGraphRow label a = row := by
      funext i
      exact (congrArg finSumFinEquiv (congrFun read i)).trans (finSumFinEquiv.apply_symm_apply _)
    rw [← originalRow] at last prefixRead
    have tagRead : Fin.natAdd d (label a) = Fin.natAdd d tag := by
      simpa only [numericalQuotientGraphRow, Function.comp_apply, quotientGraphRow_label,
        finSumFinEquiv_apply_right] using last
    have sameTag : label a = tag := by
      apply Fin.ext
      have h := congrArg Fin.val tagRead
      simp only [Fin.val_natAdd] at h
      omega
    refine ⟨a,live,sameTag,funext fun i => ?_⟩
    simpa only [numericalQuotientGraphRow, Function.comp_apply, quotientGraphRow_prefix,
      finSumFinEquiv_apply_left] using (prefixRead i).symm
  · rintro ⟨a,live,sameTag,rfl⟩
    refine ⟨numericalQuotientGraphRow label a,⟨⟨a,live,?_⟩,?_⟩,?_⟩
    · funext i
      simp [numericalQuotientGraphRow]
    · simp [numericalQuotientGraphRow,sameTag,finSumFinEquiv_apply_right]
    · intro i
      simp [numericalQuotientGraphRow,finSumFinEquiv_apply_left]

private theorem tuple_of_length {A : Type} (row : List A) {n : ℕ} (width : row.length = n) :
    ∃ tuple : Fin n → A, List.ofFn tuple = row := by
  subst n
  exact ⟨row.get,List.ofFn_get row⟩

private theorem decode_quotient_fibre_frame (fallback : Fin d) (support : Tuple → Prop)
    (label : Tuple → Fin r) (tag : Fin r) (rows : List (List (Fin (d+r))))
    (rowsWidth : ∀ row ∈ rows, row.length = n)
    (frame : MalTsevFrame (lastCoordinateProjection
      (fun row => NumericalQuotientGraph support label row ∧ row (Fin.last n) = Fin.natAdd d tag))
      (fun row => List.ofFn row ∈ rows)) :
    MalTsevFrame (fun a => support a ∧ label a = tag)
      (fun a => List.ofFn a ∈ rows.map (List.map (readTaggedLetter fallback))) := by
  let lift : Tuple → Fin n → Fin (d+r) := fun a => Fin.castAdd r ∘ a
  have injective (x y : Fin d) (same : Fin.castAdd r x = Fin.castAdd r y) : x = y :=
    Fin.ext (congrArg (fun letter : Fin (d+r) => letter.val) same)
  have rowRead (a : Tuple) : (List.ofFn (lift a)).map (readTaggedLetter fallback) = List.ofFn a := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => readTaggedLetter_castAdd fallback (a i))
  have decoded (a : Tuple) :
      List.ofFn a ∈ rows.map (List.map (readTaggedLetter fallback)) ↔ List.ofFn (lift a) ∈ rows := by
    rw [List.mem_map]
    constructor
    · rintro ⟨numerals,mem,read⟩
      obtain ⟨b,rfl⟩ := tuple_of_length numerals (rowsWidth numerals mem)
      obtain ⟨original,_,_,(hb : b = lift original)⟩ :=
        (numericalQuotientTagProjection_iff support label tag b).mp (frame.subset b mem)
      subst b
      rw [rowRead] at read
      exact (List.ofFn_injective read) ▸ mem
    · intro mem
      exact ⟨List.ofFn (lift a),mem,rowRead a⟩
  have liftLive (a : Tuple) (live : support a ∧ label a = tag) :=
    (numericalQuotientTagProjection_iff support label tag (lift a)).mpr ⟨a,live.1,live.2,rfl⟩
  have unpack (b : Fin n → Fin (d+r)) (mem : List.ofFn b ∈ rows) :
      ∃ a, (support a ∧ label a = tag) ∧ b = lift a := by
    obtain ⟨a,ha,ht,hr⟩ := (numericalQuotientTagProjection_iff support label tag b).mp (frame.subset b mem)
    exact ⟨a,⟨ha,ht⟩,hr⟩
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,same⟩ := unpack (lift a) ((decoded a).mp ha)
    have equal : a = b := funext fun i => injective _ _ (congrFun same i)
    exact equal ▸ hb
  · intro a ha
    obtain ⟨b,hb⟩ := frame.nonempty_of_nonempty (lift a) (liftLive a ha)
    obtain ⟨original,_,rfl⟩ := unpack b hb
    exact ⟨original,(decoded original).mpr hb⟩
  · intro i a b ha hb shared
    obtain ⟨u,v,hu,hv,atU,atV,earlier⟩ := frame.commonPrefix i (lift a) (lift b)
      (liftLive a ha) (liftLive b hb) (fun j h => congrArg (Fin.castAdd r) (shared j h))
    obtain ⟨u',_,rfl⟩ := unpack u hu
    obtain ⟨v',_,rfl⟩ := unpack v hv
    exact ⟨u',v',(decoded u').mpr hu,(decoded v').mpr hv,injective _ _ atU,injective _ _ atV,
      fun j h => injective _ _ (earlier j h)⟩

/-- Compute a support frame of one exact probe fibre with the
original variable order and alphabet. The label alphabet and the
list of its possible operations are fixed for the palette. -/
def quotientFibreProgram (bits : BitEncoding Context)
    (query : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) Q)
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) :
    Program ((Context × (List Unit × List (List (Fin d)))) × Fin r) (List (List (Fin d)))
      (prodBitEncoding (prodBitEncoding bits (prodBitEncoding M R)) Q) R := by
  let prefixBits := prodBitEncoding bits (prodBitEncoding M R)
  let original := projectFirst prefixBits Q
  let context := (projectFirst bits (prodBitEncoding M R)).comp original
  let support := (projectSecond bits (prodBitEncoding M R)).comp original
  let source := context.fanout ((projectSecond M R).comp support)
  let reps := (quotientRepresentativesProgram bits query fallback operation).comp source
  let operations := (quotientOperationTableProgram bits query fallback operation).comp (context.fanout reps)
  let graph := (numericalQuotientGraphFrameProgram bits query fallback operation).comp source
  let markers := (appendFramedList unitBitEncoding).comp
    (((projectFirst M R).comp support).fanout (constant (prodBitEncoding prefixBits Q) M [()]))
  let labelTag := (ofFiniteDomain Q (finBitEncoding (d+r)) (Fin.natAdd d)).comp (projectSecond prefixBits Q)
  let select := selectFiniteProgram (quotientOperationTableBits r)
    (prodBitEncoding (prodBitEncoding M (listBitEncoding V)) (finBitEncoding (d+r)))
    (listBitEncoding V) (fun quotient =>
      lastCoordinateFibreProgram (Fin.castAdd r fallback) (numericalQuotientOperation operation quotient)) []
  let pinned := select.comp (operations.fanout ((markers.fanout graph).fanout labelTag))
  let decode := mapFramedList (ofFiniteDomain (finBitEncoding (d+r)) (finBitEncoding d)
    (readTaggedLetter (r := r) fallback))
  exact (mapFramedList decode).comp pinned

/-- A paid frame and a paid label oracle suffice to compute the
frame of any fibre of the quotient. -/
theorem quotientFibreProgram_exact (bits : BitEncoding Context)
    (query : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) Q)
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) (context : Context)
    (markers : List Unit) (seeds : List (List (Fin d))) (tag : Fin r)
    (support : Tuple → Prop) (label : Tuple → Fin r) (width : markers.length = n)
    (frame : MalTsevFrame support (fun a => List.ofFn a ∈ seeds))
    (wellFormed : ∀ word ∈ seeds, word.length = n)
    (read : ∀ a, support a → query.run (context,List.ofFn a) = label a)
    (preserves : PreservesRelation operation support) (malTsev : IsMalTsev operation)
    (congruent : LabelCongruence operation support label) :
    let output := (quotientFibreProgram bits query fallback operation).run ((context,markers,seeds),tag)
    (∀ row ∈ output, row.length = n) ∧
      MalTsevFrame (fun a => support a ∧ label a = tag) (fun a => List.ofFn a ∈ output) := by
  have typedSeeds (word : List (Fin d)) (live : word ∈ seeds) := tuple_of_length word (wellFormed word live)
  have ⟨repSound,repCover⟩ := quotientRepresentativesProgram_exact bits query fallback operation
    context seeds support label frame typedSeeds read preserves malTsev congruent
  let reps := (quotientRepresentativesProgram bits query fallback operation).run (context,seeds)
  let quotient := (quotientOperationTableProgram bits query fallback operation).run (context,reps)
  have occupied (a : Tuple) (live : support a) : ∃ word, reps (label a) = some word :=
    (repCover (label a)).mpr ⟨a,live,rfl⟩
  have ⟨laws,hom⟩ := quotientOperationTableProgram_correct bits query fallback operation
    support label context reps repSound occupied read preserves malTsev congruent
  let graph := (numericalQuotientGraphFrameProgram bits query fallback operation).run (context,seeds)
  have ⟨graphWidth,graphFrame⟩ := numericalQuotientGraphFrameProgram_isFrame bits query fallback operation
    context seeds support label frame typedSeeds read preserves malTsev congruent
  let tagged := numericalQuotientOperation operation quotient
  let pinned := (lastCoordinateFibreProgram (Fin.castAdd r fallback) tagged).run
    ((markers ++ [()],graph),Fin.natAdd d tag)
  have ⟨pinnedWidth,pinnedFrame⟩ := lastCoordinateFibreProgram_exact (Fin.castAdd r fallback) tagged
    (numericalQuotientOperation_malTsev malTsev laws) (NumericalQuotientGraph support label)
    (numericalQuotientGraph_preserved preserves hom) (markers ++ [()]) graph
    (by simp [width]) graphWidth graphFrame (Fin.natAdd d tag)
  intro output
  have outputRead : output = pinned.map (List.map (readTaggedLetter fallback)) := by
    simp only [output, quotientFibreProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, appendFramedList_run, constant_run, ofFiniteDomain_run, selectFiniteProgram_run,
      mapFramedList_run, pinned, tagged, quotient, reps, graph]
    rfl
  rw [outputRead]
  refine ⟨?_,decode_quotient_fibre_frame fallback support label tag pinned pinnedWidth pinnedFrame⟩
  intro row live
  obtain ⟨old,mem,rfl⟩ := List.mem_map.mp live
  rw [List.length_map, pinnedWidth old mem]

end
end SymPlGH.Problem.CaiChen
