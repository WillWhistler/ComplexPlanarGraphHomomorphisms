module

public import SymPlGH.Problem.Record.RecordCompressedIntersection
public import SymPlGH.Problem.Record.RecordStateBankBounds
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.MalTsevCSPFrameProgram
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Intersect an ordered list of supports on one chart

After each join keep only a base witness and the common-prefix witnesses.
The chart pays for every intermediate state, including the initial full
relation and the zero-arity case.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter stateAfter_nil foldWords_eq_stateAfter)

variable {d n : ℕ}

abbrev Markers_recordIntersectionFold := listBitEncoding unitBitEncoding
local notation "Frame" => recordFrameCodeBits d
local notation "Frames" => listBitEncoding Frame

abbrev frameQuadraticCoeff (d : ℕ) := 7 + 2 * (d + 1) * (2 * finBitEncodingUniformBound d + 5)

/-- The program that intersects an ordered list of supports on one chart, starting from the full
    frame. -/
def recordIntersectFramesProgram (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d) :
    Program (List Unit × List (RecordFrameCode d)) (RecordFrameCode d)
      (prodBitEncoding Markers_recordIntersectionFold Frames) Frame := by
  let markers := projectFirst Markers_recordIntersectionFold Frames
  let seed := markers.fanout ((malTsevFullFrameProgram d fallback).comp markers)
  let cap := (physicalMonomialBudget Markers_recordIntersectionFold (frameQuadraticCoeff d) 2).comp markers
  let entries := projectSecond Markers_recordIntersectionFold Frames
  let fold := cappedThreadFold Frame Frame (recordCompressedIntersectionProgram fallback op) ([],[])
  exact (projectSecond unaryNatBitEncoding Frame).comp (fold.comp ((cap.fanout seed).fanout entries))

private theorem intersectFramesPrefix_for {Key : Type} (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
    (malTsev : IsMalTsev op) (keys : List Key) (code : Key → RecordFrameCode d)
    (relation : Key → (Fin n → Fin d) → Prop)
    (closed : ∀ key ∈ keys, PreservesRelation op (relation key))
    (certified : ∀ key ∈ keys, RecordFrameFor (relation key) (code key))
    (initial : RecordFrameCode d) (base : (Fin n → Fin d) → Prop)
    (baseClosed : PreservesRelation op base) (initialGood : RecordFrameFor base initial)
    (initialSmall : initial.2.length ≤ 1+n*d) :
    let result := stateAfter (recordCompressedIntersectionProgram fallback op).run initial (keys.map code)
    RecordFrameFor (fun x => base x ∧ ∀ key ∈ keys, relation key x) result ∧
      result.2.length ≤ 1+n*d := by
  induction keys generalizing initial base with
  | nil => simpa only [List.map_nil, stateAfter_nil, List.not_mem_nil, false_implies, implies_true, and_true] using
      And.intro initialGood initialSmall
  | cons key keys ih =>
    let combined (x : Fin n → Fin d) := base x ∧ relation key x
    let next := (recordCompressedIntersectionProgram fallback op).run (initial,code key)
    have two := recordCompressedIntersectionProgram_for fallback op malTsev base (relation key)
      baseClosed (closed key List.mem_cons_self) initial (code key) initialGood (certified key List.mem_cons_self)
    have combinedClosed : PreservesRelation op combined :=
      fun x y z hx hy hz => ⟨baseClosed x y z hx.1 hy.1 hz.1,
        closed key List.mem_cons_self x y z hx.2 hy.2 hz.2⟩
    have rest := ih (fun k read => closed k (List.mem_cons_of_mem _ read))
      (fun k read => certified k (List.mem_cons_of_mem _ read)) next combined combinedClosed two.1 two.2
    have same : (fun x => combined x ∧ ∀ k ∈ keys, relation k x) =
        fun x => base x ∧ ∀ k ∈ key :: keys, relation k x := by
      funext x
      apply propext
      constructor
      · rintro ⟨⟨hb, atKey⟩, inTail⟩
        refine ⟨hb, ?_⟩
        intro k read
        rcases List.mem_cons.mp read with rfl | read
        · exact atKey
        · exact inTail _ read
      · intro both
        exact ⟨⟨both.1, both.2 key List.mem_cons_self⟩, fun k read => both.2 k (List.mem_cons_of_mem _ read)⟩
    rw [same] at rest
    exact rest

/-- Each printed frame belongs to the same logical scope. The fold
represents the simultaneous support, with at most `1+n*d` rows. -/
theorem recordIntersectFramesProgram_for {Key : Type} (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
    (malTsev : IsMalTsev op) (markers : List Unit) (arity : markers.length = n)
    (keys : List Key) (code : Key → RecordFrameCode d) (relation : Key → (Fin n → Fin d) → Prop)
    (closed : ∀ key ∈ keys, PreservesRelation op (relation key))
    (certified : ∀ key ∈ keys, RecordFrameFor (relation key) (code key)) :
    let result := (recordIntersectFramesProgram fallback op).run (markers, keys.map code)
    RecordFrameFor (fun x => ∀ key ∈ keys, relation key x) result ∧ result.2.length ≤ 1+n*d := by
  let seed : RecordFrameCode d := (markers,malTsevFullFrameRows fallback markers)
  let step := recordCompressedIntersectionProgram fallback op
  have start : RecordFrameFor (fun _ : Fin n → Fin d => True) seed := by
    refine ⟨arity, fun row mem => (malTsevFullFrameRows_row_length fallback markers row mem).trans arity, ?_⟩
    simpa only [seed, malTsevFullFrameProgram_run] using malTsevFullFrameProgram_isFrame_on_markers fallback markers
        arity
  have startSmall : seed.2.length ≤ 1+n*d := by
    simp only [seed,malTsevFullFrameRows_length,arity,le_refl]
  have pref (used : List Key) (subset : ∀ k ∈ used, k ∈ keys) :=
    intersectFramesPrefix_for fallback op malTsev used code relation
      (fun k read => closed k (subset k read)) (fun k read => certified k (subset k read))
      seed (fun _ => True) (fun _ _ _ _ _ _ => trivial) start startSmall
  let cap := (physicalMonomialBudget Markers_recordIntersectionFold (frameQuadraticCoeff d) 2).run markers
  have fits : ∀ used rest, keys.map code = used ++ rest → (Frame).size (stateAfter step.run seed used) ≤ cap := by
    intro used rest split
    have samePrefix : (keys.take used.length).map code = used := by
      rw [List.map_take,split,List.take_append_of_le_length le_rfl,List.take_length]
    have good := pref (keys.take used.length) (fun _ => List.mem_of_mem_take)
    rw [samePrefix] at good
    have charge : n ≤ Markers_recordIntersectionFold.size markers := arity ▸ length_le_listBitEncodingSize unitBitEncoding markers
    refine (recordFrameCode_size_le _ good.1.markers good.1.rowLength good.2).trans
      ((compactRecordFrameBitBound_le_quadratic d n).trans ?_)
    dsimp only [cap]
    rw [physicalMonomialBudget_run]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right charge 1) 2)
  intro result
  have read : result = stateAfter step.run seed (keys.map code) := by
    change ((cappedThreadFold Frame Frame step ([],[])).run
      ((cap,(markers,(malTsevFullFrameProgram d fallback).run markers)),keys.map code)).2 = _
    rw [malTsevFullFrameProgram_run]
    change ((cappedThreadFold Frame Frame step ([],[])).run ((cap,seed),keys.map code)).2 = _
    rw [cappedThreadFold_run_of_prefixBound Frame Frame step _ seed _ _ fits,foldWords_eq_stateAfter]
  rw [read]
  simpa only [true_and] using pref keys (fun _ mem => mem)

end SymPlGH.Record
