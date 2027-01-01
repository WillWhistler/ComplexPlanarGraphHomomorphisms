module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentBatchWitness
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentGroupRemovalProgram

/-!
# Pair coverage through one adjacent-swap group removal

The bounded physical driver processes one co-prefix class at a time.
This module isolates its state invariant: a related pair of coordinate
values is either still wholly unhandled, or already has two printed
rows with a shared earlier prefix. The proof uses exact group
membership and the physical list filter; the construction of the
group and its batch are separate inputs.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- Two values have common-prefix witnesses in the physically
accumulated complete rows. -/
def AdjacentFramePairAt {d n : ℕ}
    (rows : List (List (Fin d)))
    (index : Fin n) (first second : Fin d) : Prop :=
  ∃ witnessFirst witnessSecond : Fin n → Fin d,
    List.ofFn witnessFirst ∈ rows ∧
    List.ofFn witnessSecond ∈ rows ∧
    witnessFirst index = first ∧
    witnessSecond index = second ∧
    ∀ earlier : Fin n, earlier < index →
      witnessFirst earlier = witnessSecond earlier

/-- The loop invariant for one affected coordinate: pairs still in
the residual list have yet to be represented, while removed pairs
already have common-prefix rows. -/
def AdjacentGroupPairInvariant {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (index : Fin n)
    (remaining : List (Fin d))
    (accumulated : List (List (Fin d))) : Prop :=
  ∀ first second : Fin d,
    CoPrefixAt relation index first second →
      (first ∈ remaining ∧ second ∈ remaining) ∨
        AdjacentFramePairAt accumulated index
          first second

/-- An exact co-prefix group is closed under transport along a
co-prefix pair. -/
theorem adjacentGroup_closed_under_coPrefix
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (index : Fin n) (root : Fin d)
    (group : List (Fin d))
    (hexact : ∀ value : Fin d,
      value ∈ group ↔
        CoPrefixAt relation index root value)
    (first second : Fin d)
    (hfirst : first ∈ group)
    (hpair : CoPrefixAt relation index first second) :
    second ∈ group := by
  apply (hexact second).2
  exact coPrefixAt_trans operation hmalTsev
    relation hpreserves
      ((hexact first).1 hfirst) hpair

/-- A one-class removal and witness append preserves the
unhandled-or-covered pair invariant. This theorem is independent of
the concrete anchor search and works for both affected levels. -/
theorem adjacentGroupPairInvariant_step
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (index : Fin n) (root : Fin d)
    (remaining group : List (Fin d))
    (accumulated batch : List (List (Fin d)))
    (hexact : ∀ value : Fin d,
      value ∈ group ↔
        CoPrefixAt relation index root value)
    (hbatch : ∀ first second : Fin d,
      first ∈ group → second ∈ group →
        AdjacentFramePairAt batch index first second)
    (hinvariant : AdjacentGroupPairInvariant
      relation index remaining accumulated) :
    AdjacentGroupPairInvariant relation index
      (remaining.filter (fun value => value ∉ group))
      (accumulated ++ batch) := by
  intro first second hpair
  rcases hinvariant first second hpair with
    hremaining | hcovered
  · by_cases hfirst : first ∈ group
    · right
      have hsecond := adjacentGroup_closed_under_coPrefix
        operation hmalTsev relation hpreserves
        index root group hexact first second
        hfirst hpair
      obtain ⟨witnessFirst, witnessSecond,
        hrowFirst, hrowSecond, hvalueFirst,
        hvalueSecond, hprefix⟩ :=
          hbatch first second hfirst hsecond
      exact ⟨witnessFirst, witnessSecond,
        List.mem_append.mpr (Or.inr hrowFirst),
        List.mem_append.mpr (Or.inr hrowSecond),
        hvalueFirst, hvalueSecond, hprefix⟩
    · left
      have hsecond : second ∉ group := by
        intro hsecond
        exact hfirst (adjacentGroup_closed_under_coPrefix
          operation hmalTsev relation hpreserves
          index root group hexact second first
          hsecond (coPrefixAt_symm hpair))
      exact ⟨by simpa [hfirst] using hremaining.1,
        by simpa [hsecond] using hremaining.2⟩
  · right
    obtain ⟨witnessFirst, witnessSecond,
      hrowFirst, hrowSecond, hvalueFirst,
      hvalueSecond, hprefix⟩ := hcovered
    exact ⟨witnessFirst, witnessSecond,
      List.mem_append.mpr (Or.inl hrowFirst),
      List.mem_append.mpr (Or.inl hrowSecond),
      hvalueFirst, hvalueSecond, hprefix⟩

/-- The unary physical group producer, removal filter, and full-row
batch satisfy the pair invariant at the new first affected level. -/
theorem adjacentUnaryGroupPairInvariant_step
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (anchor : Fin n → Fin d)
    (hanchor : relation anchor)
    (remaining : List (Fin d))
    (accumulated : List (List (Fin d)))
    (hinvariant : AdjacentGroupPairInvariant
      (SwappedRelation relation left right) left
      remaining accumulated) :
    AdjacentGroupPairInvariant
      (SwappedRelation relation left right) left
      ((adjacentGroupRemoveProgram d).run
        (remaining,
          (adjacentUnaryGroupProgram d default
            operation).run
              ((markers, rows),
                (left.val, List.ofFn anchor))))
      (accumulated ++
        (adjacentUnaryWitnessRowsProgram d default
          operation).run
            ((markers, rows),
              (left.val, List.ofFn anchor))) := by
  rw [adjacentGroupRemoveProgram_run]
  apply adjacentGroupPairInvariant_step
    operation hmalTsev
    (SwappedRelation relation left right)
    (swappedRelation_preserved operation relation
      hpreserves left right)
    left (anchor right)
  · intro value
    exact adjacentUnaryGroupProgram_exact
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext anchor hanchor value
  · intro first second hfirst hsecond
    exact adjacentUnaryGroup_has_frame_pair
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext anchor first second
      hfirst hsecond
  · exact hinvariant

/-- The binary group and same-old-right witness filter satisfy the
pair invariant at the new second affected level. -/
theorem adjacentBinaryGroupPairInvariant_step
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (anchor : Fin n → Fin d)
    (hanchor : relation anchor)
    (remaining : List (Fin d))
    (accumulated : List (List (Fin d)))
    (hinvariant : AdjacentGroupPairInvariant
      (SwappedRelation relation left right) right
      remaining accumulated) :
    AdjacentGroupPairInvariant
      (SwappedRelation relation left right) right
      ((adjacentGroupRemoveProgram d).run
        (remaining,
          (adjacentBinaryGroupProgram d default
            operation).run
              ((markers, rows),
                (left.val, List.ofFn anchor))))
      (accumulated ++
        (adjacentBinaryWitnessRowsProgram d default
          operation).run
            ((markers, rows),
              (left.val, List.ofFn anchor))) := by
  rw [adjacentGroupRemoveProgram_run]
  apply adjacentGroupPairInvariant_step
    operation hmalTsev
    (SwappedRelation relation left right)
    (swappedRelation_preserved operation relation
      hpreserves left right)
    right (anchor left)
  · intro value
    exact adjacentBinaryGroupProgram_exact
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext anchor hanchor value
  · intro first second hfirst hsecond
    exact adjacentBinaryGroup_has_frame_pair
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext anchor first second
      hfirst hsecond
  · exact hinvariant

end SymPlGH.Problem.CaiChen
