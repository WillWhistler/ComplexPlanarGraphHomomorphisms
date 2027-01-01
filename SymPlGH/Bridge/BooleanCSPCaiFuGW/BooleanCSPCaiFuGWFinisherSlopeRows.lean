module

public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFinisherFiniteSlopes
public import SymPlGH.Complexity.Structured.FramedListDedupByKey
public import SymPlGH.Complexity.Structured.FramedListEqual
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Paid finite-slope selection for a finisher column list

The index stays with its original two field coordinates. The machine
filters zero denominators and keeps the first printed row for each
distinct exact slope.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Classical Matrix

noncomputable section

variable {d : ℕ}

/-- A finisher slope row: an index and a pair of field elements. -/
abbrev GuoWilliamsFinisherSlopeRow (P : Presentation d) := ℕ × (P.K × P.K)

/-- The bit encoding of `GuoWilliamsFinisherSlopeRow P`. -/
def guoWilliamsFinisherSlopeRowEncoding (P : Presentation d) : BitEncoding (GuoWilliamsFinisherSlopeRow P) :=
  prodBitEncoding natBitEncoding (prodBitEncoding (valueBitEncoding P) (valueBitEncoding P))

def finisherSlopeCoordinates (P : Presentation d) :
    Program (GuoWilliamsFinisherSlopeRow P) (P.K × P.K)
      (guoWilliamsFinisherSlopeRowEncoding P)
      (prodBitEncoding (valueBitEncoding P) (valueBitEncoding P)) :=
  projectSecond natBitEncoding (prodBitEncoding (valueBitEncoding P) (valueBitEncoding P))

def finiteSlopeEntry (P : Presentation d) :
    Program (GuoWilliamsFinisherSlopeRow P) Bool
      (guoWilliamsFinisherSlopeRowEncoding P) boolBitEncoding := by
  let V := valueBitEncoding P
  let E := guoWilliamsFinisherSlopeRowEncoding P
  let denominator := (projectFirst V V).comp (finisherSlopeCoordinates P)
  let fieldZero := constant E (listBitEncoding V) [0]
  let isZero := (equalFramedLists V).comp
    (((singletonFramedList V).comp denominator).fanout fieldZero)
  exact (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp isZero

private theorem finiteSlopeEntry_run (P : Presentation d) (row : GuoWilliamsFinisherSlopeRow P) :
    (finiteSlopeEntry P).run row = decide (row.2.1 ≠ 0) := by
  by_cases zero : row.2.1 = 0
  · simp [finiteSlopeEntry, finisherSlopeCoordinates, zero]
    exact zero
  · simp [finiteSlopeEntry, finisherSlopeCoordinates, zero]
    exact zero

def finisherSlopeKey (P : Presentation d) :
    Program (GuoWilliamsFinisherSlopeRow P) P.K
      (guoWilliamsFinisherSlopeRowEncoding P) (valueBitEncoding P) := by
  let V := valueBitEncoding P
  let pair := finisherSlopeCoordinates P
  let numerator := (projectSecond V V).comp pair
  let denominator := (projectFirst V V).comp pair
  exact (bitizedFieldDivisionProgram P).comp (numerator.fanout denominator)

private theorem finisherSlopeKey_run (P : Presentation d) (row : GuoWilliamsFinisherSlopeRow P) :
    (finisherSlopeKey P).run row = row.2.2 / row.2.1 := rfl

/-- The program selecting the rows with finite slope. -/
def guoWilliamsFinisherFiniteSlopeRowsProgram (P : Presentation d) :
    Program (List (GuoWilliamsFinisherSlopeRow P)) (List (GuoWilliamsFinisherSlopeRow P))
      (listBitEncoding (guoWilliamsFinisherSlopeRowEncoding P))
      (listBitEncoding (guoWilliamsFinisherSlopeRowEncoding P)) :=
  (dedupFramedListByKey (guoWilliamsFinisherSlopeRowEncoding P)
    (valueBitEncoding P) (finisherSlopeKey P)).comp (filterFramedList (finiteSlopeEntry P))

/-- Every retained finite slope row is an input row with nonzero first coordinate. -/
theorem guoWilliamsFinisherFiniteSlopeRows_retained (P : Presentation d)
    (rows : List (GuoWilliamsFinisherSlopeRow P)) (row : GuoWilliamsFinisherSlopeRow P)
    (member : row ∈ (guoWilliamsFinisherFiniteSlopeRowsProgram P).run rows) :
    row ∈ rows ∧ row.2.1 ≠ 0 := by
  have keep := mem_dedupFramedListByKey_run (guoWilliamsFinisherSlopeRowEncoding P)
    (valueBitEncoding P) (finisherSlopeKey P) ((filterFramedList (finiteSlopeEntry P)).run rows) row member
  simpa only [filterFramedList_run, List.mem_filter, finiteSlopeEntry_run, decide_eq_true_eq] using keep

/-- The retained finite slope rows have distinct slopes. -/
theorem guoWilliamsFinisherFiniteSlopeRows_nodup (P : Presentation d)
    (rows : List (GuoWilliamsFinisherSlopeRow P)) :
    (((guoWilliamsFinisherFiniteSlopeRowsProgram P).run rows).map
      (fun row => row.2.2 / row.2.1)).Nodup := by
  have key : (finisherSlopeKey P).run = fun row => row.2.2 / row.2.1 :=
    funext (finisherSlopeKey_run P)
  rw [← key]
  exact dedupFramedListByKey_keys_nodup (guoWilliamsFinisherSlopeRowEncoding P)
    (valueBitEncoding P) (finisherSlopeKey P) ((filterFramedList (finiteSlopeEntry P)).run rows)

/-- A slope occurs among the slopes of the rows returned by the finite slope rows program exactly
    when some input row with nonzero first coordinate has that slope. -/
theorem mem_guoWilliamsFinisherFiniteSlopeRows_keys (P : Presentation d)
    (rows : List (GuoWilliamsFinisherSlopeRow P)) (slope : P.K) :
    slope ∈ ((guoWilliamsFinisherFiniteSlopeRowsProgram P).run rows).map
        (fun row => row.2.2 / row.2.1) ↔
      ∃ row ∈ rows, row.2.1 ≠ 0 ∧ row.2.2 / row.2.1 = slope := by
  have exactKeys := mem_keys_dedupFramedListByKey (guoWilliamsFinisherSlopeRowEncoding P)
    (valueBitEncoding P) (finisherSlopeKey P) ((filterFramedList (finiteSlopeEntry P)).run rows) slope
  simpa only [guoWilliamsFinisherFiniteSlopeRowsProgram, Program.comp_run, finisherSlopeKey_run,
    filterFramedList_run, List.mem_map, List.mem_filter, finiteSlopeEntry_run, decide_eq_true_eq, and_assoc]
    using exactKeys

/-- A list of finisher slope rows. -/
abbrev GuoWilliamsFinisherSlopeRows (P : Presentation d) := List (GuoWilliamsFinisherSlopeRow P)

/-- A batch of finisher slope rows with a count. -/
abbrev GuoWilliamsFinisherSlopeBatch (P : Presentation d) :=
  ℕ × (GuoWilliamsFinisherSlopeRows P × GuoWilliamsFinisherSlopeRows P × GuoWilliamsFinisherSlopeRows P)

/-- The bit encoding of `GuoWilliamsFinisherSlopeBatch P`. -/
def guoWilliamsFinisherSlopeBatchEncoding (P : Presentation d) : BitEncoding (GuoWilliamsFinisherSlopeBatch P) :=
  let L := listBitEncoding (guoWilliamsFinisherSlopeRowEncoding P)
  prodBitEncoding natBitEncoding (prodBitEncoding L (prodBitEncoding L L))

/-- The bit encoding of `ℕ × GuoWilliamsFinisherSlopeRows P`. -/
def guoWilliamsFinisherSlopeSelectionEncoding (P : Presentation d) :
    BitEncoding (ℕ × GuoWilliamsFinisherSlopeRows P) :=
  prodBitEncoding natBitEncoding (listBitEncoding (guoWilliamsFinisherSlopeRowEncoding P))

/-- Select the first finisher with enough finite slopes and keep the
requested prefix. The third finisher is the default when the earlier
lists are too short. -/
def guoWilliamsFinisherSelectSlopeBatchProgram (P : Presentation d) :
    Program (GuoWilliamsFinisherSlopeBatch P) (ℕ × GuoWilliamsFinisherSlopeRows P)
      (guoWilliamsFinisherSlopeBatchEncoding P) (guoWilliamsFinisherSlopeSelectionEncoding P) := by
  let E := guoWilliamsFinisherSlopeRowEncoding P
  let L := listBitEncoding E
  let Input := guoWilliamsFinisherSlopeBatchEncoding P
  let Output := guoWilliamsFinisherSlopeSelectionEncoding P
  let count := projectFirst natBitEncoding (prodBitEncoding L (prodBitEncoding L L))
  let lists := projectSecond natBitEncoding (prodBitEncoding L (prodBitEncoding L L))
  let right := (projectSecond L (prodBitEncoding L L)).comp lists
  let finite := guoWilliamsFinisherFiniteSlopeRowsProgram P
  let first := finite.comp ((projectFirst L (prodBitEncoding L L)).comp lists)
  let second := finite.comp ((projectFirst L L).comp right)
  let third := finite.comp ((projectSecond L L).comp right)
  let tooShort (rows : Program (GuoWilliamsFinisherSlopeBatch P) (GuoWilliamsFinisherSlopeRows P) Input L) :=
    lessThan.comp (((lengthFramedList E).comp rows).fanout count)
  let select (label : ℕ)
      (rows : Program (GuoWilliamsFinisherSlopeBatch P) (GuoWilliamsFinisherSlopeRows P) Input L) :=
    (constant Input natBitEncoding label).fanout ((takeFramedList E).comp (count.fanout rows))
  let later := (selectByBool Output).comp ((tooShort second).fanout ((select 2 third).fanout (select 1 second)))
  exact (selectByBool Output).comp ((tooShort first).fanout (later.fanout (select 0 first)))

/-- The slope batch program takes the first of the three row lists whose finite slope rows number
    at least `count` (the third if neither of the first two does), and returns its index with its
    first `count` finite slope rows. -/
theorem guoWilliamsFinisherSelectSlopeBatchProgram_run (P : Presentation d)
    (count : ℕ) (first second third : GuoWilliamsFinisherSlopeRows P) :
    let finite := (guoWilliamsFinisherFiniteSlopeRowsProgram P).run
    let a := finite first
    let b := finite second
    let c := finite third
    (guoWilliamsFinisherSelectSlopeBatchProgram P).run (count, first, second, third) =
      if a.length < count then
        if b.length < count then (2, c.take count) else (1, b.take count)
      else (0, a.take count) := by
  let a := (guoWilliamsFinisherFiniteSlopeRowsProgram P).run first
  let b := (guoWilliamsFinisherFiniteSlopeRowsProgram P).run second
  let c := (guoWilliamsFinisherFiniteSlopeRowsProgram P).run third
  change (if decide (a.length < count) then
      if decide (b.length < count) then (2, c.take count) else (1, b.take count)
    else (0, a.take count)) =
    (if a.length < count then
      if b.length < count then (2, c.take count) else (1, b.take count)
    else (0, a.take count))
  simp

/-- The paid selection retains a full prefix whenever one candidate
list has enough finite slopes. All selected rows keep their original
indices and have distinct exact slopes. -/
theorem guoWilliamsFinisherSelectSlopeBatchProgram_ready (P : Presentation d)
    (count : ℕ) (first second third : GuoWilliamsFinisherSlopeRows P)
    (enough : count ≤ ((guoWilliamsFinisherFiniteSlopeRowsProgram P).run first).length ∨
      count ≤ ((guoWilliamsFinisherFiniteSlopeRowsProgram P).run second).length ∨
      count ≤ ((guoWilliamsFinisherFiniteSlopeRowsProgram P).run third).length) :
    let result := (guoWilliamsFinisherSelectSlopeBatchProgram P).run (count, first, second, third)
    result.1 < 3 ∧ result.2.length = count ∧
      (result.2.map (fun row => row.2.2 / row.2.1)).Nodup ∧
      ∀ row ∈ result.2, row.2.1 ≠ 0 ∧
        row ∈ (if result.1 = 0 then first else if result.1 = 1 then second else third) := by
  let finite := (guoWilliamsFinisherFiniteSlopeRowsProgram P).run
  have selectedPrefix (rows : GuoWilliamsFinisherSlopeRows P) (available : count ≤ (finite rows).length) :
      ((finite rows).take count).length = count ∧
        (((finite rows).take count).map (fun row => row.2.2 / row.2.1)).Nodup ∧
        ∀ row ∈ (finite rows).take count, row.2.1 ≠ 0 ∧ row ∈ rows := by
    refine ⟨by simp [List.length_take, Nat.min_eq_left available], ?_, ?_⟩
    · exact (guoWilliamsFinisherFiniteSlopeRows_nodup P rows).sublist
        ((List.take_sublist count (finite rows)).map (fun row => row.2.2 / row.2.1))
    · intro row member
      exact (guoWilliamsFinisherFiniteSlopeRows_retained P rows row
        ((List.take_sublist count (finite rows)).subset member)).symm
  dsimp only
  rw [guoWilliamsFinisherSelectSlopeBatchProgram_run]
  change (if (finite first).length < count then
      if (finite second).length < count then (2, (finite third).take count)
      else (1, (finite second).take count)
    else (0, (finite first).take count)).1 < 3 ∧ _
  by_cases shortFirst : (finite first).length < count
  · rw [ite_eq_left shortFirst]
    by_cases shortSecond : (finite second).length < count
    · have available : count ≤ (finite third).length :=
        enough.resolve_left (not_le_of_gt shortFirst) |>.resolve_left (not_le_of_gt shortSecond)
      rw [ite_eq_left shortSecond]
      exact ⟨show (2 : ℕ) < 3 from by decide, by simpa using selectedPrefix third available⟩
    · rw [ite_eq_right shortSecond]
      exact ⟨show (1 : ℕ) < 3 from by decide, by simpa using selectedPrefix second (le_of_not_gt shortSecond)⟩
  · rw [ite_eq_right shortFirst]
    exact ⟨show (0 : ℕ) < 3 from by decide, by simpa using selectedPrefix first (le_of_not_gt shortFirst)⟩

private theorem slopeRows_length_ge_of_family (P : Presentation d)
    (rows : GuoWilliamsFinisherSlopeRows P) {count : ℕ} (slope : Fin count → P.K)
    (distinct : Function.Injective slope)
    (represented : ∀ i, ∃ row ∈ rows, row.2.1 ≠ 0 ∧ row.2.2 / row.2.1 = slope i) :
    count ≤ ((guoWilliamsFinisherFiniteSlopeRowsProgram P).run rows).length := by
  let slopes := ((guoWilliamsFinisherFiniteSlopeRowsProgram P).run rows).map (fun row => row.2.2 / row.2.1)
  have inside (i : Fin count) : slope i ∈ slopes.toFinset :=
    List.mem_toFinset.mpr ((mem_guoWilliamsFinisherFiniteSlopeRows_keys P rows (slope i)).mpr (represented i))
  let f (i : Fin count) : ↥slopes.toFinset := ⟨slope i, inside i⟩
  have injective : Function.Injective f := fun _ _ equal => distinct (congrArg Subtype.val equal)
  have size := Fintype.card_le_of_injective f injective
  rw [Fintype.card_fin, Fintype.card_coe, List.toFinset_card_of_nodup
    (guoWilliamsFinisherFiniteSlopeRows_nodup P rows)] at size
  simpa only [slopes, List.length_map] using size

/-- The physical table rows for one finisher, labelled by the starter
indices used by the query printer. -/
def guoWilliamsFinisherColumnRows (P : Presentation d) {width : ℕ}
    (finisher : Matrix (Fin 2) (Fin 3) P.K) (starter : Fin width → Fin 3 → P.K) :
    GuoWilliamsFinisherSlopeRows P :=
  List.ofFn fun i =>
    let output := finisher *ᵥ starter i
    (i.val, output 0, output 1)

/-- The finite projective selection bound guarantees enough rows for
the paid selector on the exact finisher column lists. -/
theorem guoWilliamsFinisherColumnRows_enough (P : Presentation d) (n : ℕ)
    (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) P.K)
    (starter : Fin ((n + 2) ^ 3 + 1) → Fin 3 → P.K)
    (normals : (guoWilliamsFinisherNormalMatrix finisher).det ≠ 0)
    (separated : ∀ i j, i ≠ j → starter i ⨯₃ starter j ≠ 0) :
    let finite (label : Fin 3) := ((guoWilliamsFinisherFiniteSlopeRowsProgram P).run
      (guoWilliamsFinisherColumnRows P (finisher label) starter)).length
    n + 1 ≤ finite 0 ∨ n + 1 ≤ finite 1 ∨ n + 1 ≤ finite 2 := by
  obtain ⟨label, sample, good, independent⟩ :=
    guoWilliamsFinisher_exists_distinct_finite_slopes n finisher starter normals separated
  have size : n + 1 ≤ ((guoWilliamsFinisherFiniteSlopeRowsProgram P).run
      (guoWilliamsFinisherColumnRows P (finisher label) starter)).length := by
    apply slopeRows_length_ge_of_family P _ _ independent
    intro i
    let value := finisher label *ᵥ starter (sample i)
    refine ⟨((sample i).val, value 0, value 1), ?_, good i, rfl⟩
    exact List.mem_ofFn.mpr ⟨sample i, rfl⟩
  fin_cases label
  · exact Or.inl size
  · exact Or.inr (Or.inl size)
  · exact Or.inr (Or.inr size)

end

end SymPlGH.Bridge
