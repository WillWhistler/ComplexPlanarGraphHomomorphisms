module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassFrameSourceProgram
public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapSourceAnchor

/-!
# Correctness of the source-paid ray-class frame

The selected-coordinate seed program supplies one row for every
value of the class at every coordinate. The original-order co-prefix
group program supplies a second row sharing the seed's earlier prefix.
A faithful completed original-order type cache is used by the group.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured


/-- The physical class-frame rows are sound, cover every required
coordinate pair, and form a common-prefix frame. -/
theorem classFrameSourceProgram_sound_pair_frame
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext Context) d)
    (context : Context)
    (hpositive : 0 < arity context)
    (hpreservesSupport : PreservesRelation operation
      (support context))
    (hpartition : IsPrefixTypePartition
      (support context) (label context))
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = arity context)
    (hframe : MalTsevFrame (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (hclosed : IsSuccessorClosedTypeList
      (support context) (label context)
        (physicalKnownTypes cache))
    (hroot : physicalKnownTypes cache
      ⟨0, Nat.zero_lt_succ (arity context)⟩ =
        levelTypes (support context)
          (label context) 0)
    (classId : Fin d)
    (hpreservesClass : PreservesRelation operation
      (LabelledClassFiber (support context)
        (label context) classId))
    (hmovedPartition : ∀ chosen : Fin (arity context),
      IsPrefixTypePartition
        (AdjacentSwapRelationSequence (support context)
          (selectedSwapWordPositionsPositive
            hpositive chosen))
        (fun tuple => label context
          (inverseTypedSwapSequence
            (selectedSwapWordPositionsPositive
              hpositive chosen) tuple))) :
    let fiber := LabelledClassFiber
      (support context) (label context) classId
    let output := (classFrameSourceProgram contextEncoding d
      fallback operation arity support label oracle reset).run
        ((context, ((markers, rows), cache)), classId)
    (∀ row ∈ output,
      ∃ witness : Fin (arity context) → Fin d,
        List.ofFn witness = row ∧ fiber witness) ∧
    (∀ (index : Fin (arity context))
        (first second : Fin (arity context) → Fin d),
      fiber first → fiber second →
      (∀ earlier : Fin (arity context),
        earlier.val < index.val →
          first earlier = second earlier) →
      ∃ witnessFirst witnessSecond,
        List.ofFn witnessFirst ∈ output ∧
        List.ofFn witnessSecond ∈ output ∧
        witnessFirst index = first index ∧
        witnessSecond index = second index ∧
        ∀ earlier : Fin (arity context),
          earlier.val < index.val →
            witnessFirst earlier = witnessSecond earlier) ∧
    MalTsevFrame fiber
      (fun tuple => List.ofFn tuple ∈ output) := by
  let fiber := LabelledClassFiber
    (support context) (label context) classId
  let seed : Fin (arity context) →
      List (List (Fin d)) := fun index =>
    (selectedSwapSourceClassRowsProgram
      contextEncoding d fallback operation arity
      support label oracle reset).run
        ((context, ((markers, rows), index.val)),
          classId)
  let group : Fin (arity context) →
      List (Fin d) → List (List (Fin d)) :=
    fun index anchor =>
      (classAnchorGroupRowsProgram contextEncoding d
        fallback operation arity support label oracle).run
          ((((context, (markers, rows)),
            (index.val, anchor)), cache), classId)
  let output := (classFrameSourceProgram contextEncoding d
    fallback operation arity support label oracle reset).run
      ((context, ((markers, rows), cache)), classId)
  have hrun : output = classSeedGroupRows seed group := by
    exact classFrameSourceProgram_run_typed
      contextEncoding d (arity context) fallback
      operation arity support label oracle reset
      context markers hlen rows cache classId
  have hseedSound : ∀ index row,
      row ∈ seed index →
        ∃ witness, List.ofFn witness = row ∧
          fiber witness := by
    intro index row hrow
    obtain ⟨witness, hsame, hsupport,
      hlabel⟩ :=
      selectedSwapSourceClassRowsProgram_sound
        contextEncoding d fallback operation hmalTsev
        arity support label oracle reset context
        hpositive hpreservesSupport markers hlen rows
        hrows hframe index (hmovedPartition index)
        classId row hrow
    exact ⟨witness, hsame, ⟨hsupport, hlabel⟩⟩
  have hseedCover : ∀ index target,
      fiber target →
        ∃ anchor, List.ofFn anchor ∈ seed index ∧
          fiber anchor ∧
          anchor index = target index := by
    intro index target htarget
    obtain ⟨anchor, hrow, hsupport, hlabel,
      hvalue⟩ :=
      selectedSwapSourceClassRowsProgram_anchor
        contextEncoding d fallback operation hmalTsev
        arity support label oracle reset context
        hpositive hpreservesSupport markers hlen rows
        hrows hframe index (hmovedPartition index)
        classId target htarget
    exact ⟨anchor, hrow, ⟨hsupport, hlabel⟩,
      hvalue⟩
  have hgroupSound : ∀ index anchor row,
      anchor ∈ seed index →
      row ∈ group index anchor →
        ∃ witness, List.ofFn witness = row ∧
          fiber witness := by
    intro index anchor row hanchor hrow
    obtain ⟨anchorTuple, hanchorEq,
      hanchorFiber⟩ := hseedSound index anchor hanchor
    subst anchor
    obtain ⟨witness, hwitnessRow,
      hwitnessFiber⟩ :=
      classAnchorGroupRowsProgram_sound
        contextEncoding d fallback operation hmalTsev
        arity support label oracle context
        hpreservesSupport hpartition markers hlen rows
        hrows hframe cache hcache hclosed hroot
        classId hpreservesClass anchorTuple hanchorFiber
        index row hrow
    exact ⟨witness, hwitnessRow, hwitnessFiber⟩
  have hgroupCover : ∀ index anchor value,
      List.ofFn anchor ∈ seed index →
      fiber anchor →
      CoPrefixAt fiber index (anchor index) value →
        ∃ witness,
          List.ofFn witness ∈
            group index (List.ofFn anchor) ∧
          fiber witness ∧
          witness index = value ∧
          ∀ earlier : Fin (arity context),
            earlier < index →
              witness earlier = anchor earlier := by
    intro index anchor value _ hanchor hconnected
    exact classAnchorGroupRowsProgram_covers
      contextEncoding d fallback operation hmalTsev
      arity support label oracle context
      hpreservesSupport hpartition markers hlen rows
      hrows hframe cache hcache hclosed hroot classId
      hpreservesClass anchor hanchor index value
      hconnected
  have hsound : ∀ row ∈ output,
      ∃ witness : Fin (arity context) → Fin d,
        List.ofFn witness = row ∧ fiber witness := by
    intro row hrow
    rw [hrun] at hrow
    exact classSeedGroupRows_sound fiber seed group
      hseedSound hgroupSound row hrow
  have hpair : ∀ (index : Fin (arity context))
      (first second : Fin (arity context) → Fin d),
      fiber first → fiber second →
      (∀ earlier : Fin (arity context),
        earlier.val < index.val →
          first earlier = second earlier) →
      ∃ witnessFirst witnessSecond,
        List.ofFn witnessFirst ∈ output ∧
        List.ofFn witnessSecond ∈ output ∧
        witnessFirst index = first index ∧
        witnessSecond index = second index ∧
        ∀ earlier : Fin (arity context),
          earlier.val < index.val →
            witnessFirst earlier = witnessSecond earlier := by
    intro index first second hfirst hsecond hprefix
    rw [hrun]
    exact classSeedGroupRows_coordinatePair fiber
      seed group hseedCover hgroupCover
      index first second hfirst hsecond hprefix
  have hclassFrame : MalTsevFrame fiber
      (fun tuple => List.ofFn tuple ∈ output) := by
    rw [hrun]
    exact classSeedGroupRows_isFrame hpositive fiber
      seed group hseedSound hseedCover hgroupSound
      hgroupCover
  exact ⟨hsound, hpair, hclassFrame⟩

end SymPlGH.Problem.CaiChen
