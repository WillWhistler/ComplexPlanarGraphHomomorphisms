module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassCoPrefixType
public import SymPlGH.Core.MalTsevFrameGeneration

/-!
# A class frame from coordinate seeds and co-prefix groups

For each coordinate, seed rows cover the values occurring in one
class. The group at each seed prints a row for every co-prefix
connected value with the seed's earlier prefix. The union of these
physical rows is a common-prefix frame of the class.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core

/-- The class frame rows built from coordinate seeds and co-prefix groups. -/
def classSeedGroupRows {d n : ℕ}
    (seeds : Fin n → List (List (Fin d)))
    (groups : Fin n → List (Fin d) →
      List (List (Fin d))) :
    List (List (Fin d)) :=
  ((List.finRange n).flatMap seeds) ++
    ((List.finRange n).flatMap fun index =>
      (seeds index).flatMap (groups index))

private theorem seed_mem_classSeedGroupRows
    {d n : ℕ}
    (seeds : Fin n → List (List (Fin d)))
    (groups : Fin n → List (Fin d) →
      List (List (Fin d)))
    (index : Fin n) (row : List (Fin d))
    (hrow : row ∈ seeds index) :
    row ∈ classSeedGroupRows seeds groups := by
  apply List.mem_append.mpr
  left
  exact List.mem_flatMap.mpr
    ⟨index, List.mem_finRange index, hrow⟩

private theorem group_mem_classSeedGroupRows
    {d n : ℕ}
    (seeds : Fin n → List (List (Fin d)))
    (groups : Fin n → List (Fin d) →
      List (List (Fin d)))
    (index : Fin n) (anchor row : List (Fin d))
    (hanchor : anchor ∈ seeds index)
    (hrow : row ∈ groups index anchor) :
    row ∈ classSeedGroupRows seeds groups := by
  apply List.mem_append.mpr
  right
  exact List.mem_flatMap.mpr
    ⟨index, List.mem_finRange index,
      List.mem_flatMap.mpr ⟨anchor, hanchor, hrow⟩⟩

/-- Every expanded physical row belongs to the intended class
provided each seed and each corresponding group is sound. -/
theorem classSeedGroupRows_sound
    {d n : ℕ}
    (fiber : (Fin n → Fin d) → Prop)
    (seeds : Fin n → List (List (Fin d)))
    (groups : Fin n → List (Fin d) →
      List (List (Fin d)))
    (hseedSound : ∀ index row,
      row ∈ seeds index →
        ∃ witness, List.ofFn witness = row ∧
          fiber witness)
    (hgroupSound : ∀ index anchor row,
      anchor ∈ seeds index →
      row ∈ groups index anchor →
        ∃ witness, List.ofFn witness = row ∧
          fiber witness)
    (row : List (Fin d))
    (hrow : row ∈ classSeedGroupRows seeds groups) :
    ∃ witness, List.ofFn witness = row ∧
      fiber witness := by
  rcases List.mem_append.mp hrow with
    hseed | hgroup
  · obtain ⟨index, _, hmember⟩ :=
      List.mem_flatMap.mp hseed
    exact hseedSound index row hmember
  · obtain ⟨index, _, hinner⟩ :=
      List.mem_flatMap.mp hgroup
    obtain ⟨anchor, hanchor, hmember⟩ :=
      List.mem_flatMap.mp hinner
    exact hgroupSound index anchor row hanchor hmember

/-- Coordinate seeds and their co-prefix groups supply the exact
pair of framed rows needed at every shared prefix. -/
theorem classSeedGroupRows_coordinatePair
    {d n : ℕ}
    (fiber : (Fin n → Fin d) → Prop)
    (seeds : Fin n → List (List (Fin d)))
    (groups : Fin n → List (Fin d) →
      List (List (Fin d)))
    (hseedCover : ∀ index target,
      fiber target →
        ∃ anchor,
          List.ofFn anchor ∈ seeds index ∧
          fiber anchor ∧
          anchor index = target index)
    (hgroupCover : ∀ index anchor value,
      List.ofFn anchor ∈ seeds index →
      fiber anchor →
      CoPrefixAt fiber index (anchor index) value →
        ∃ witness,
          List.ofFn witness ∈
            groups index (List.ofFn anchor) ∧
          fiber witness ∧
          witness index = value ∧
          ∀ earlier : Fin n,
            earlier < index →
              witness earlier = anchor earlier)
    (index : Fin n)
    (first second : Fin n → Fin d)
    (hfirst : fiber first)
    (hsecond : fiber second)
    (hprefix : ∀ earlier : Fin n,
      earlier.val < index.val →
        first earlier = second earlier) :
    ∃ witnessFirst witnessSecond,
      List.ofFn witnessFirst ∈
        classSeedGroupRows seeds groups ∧
      List.ofFn witnessSecond ∈
        classSeedGroupRows seeds groups ∧
      witnessFirst index = first index ∧
      witnessSecond index = second index ∧
      ∀ earlier : Fin n,
        earlier.val < index.val →
          witnessFirst earlier = witnessSecond earlier := by
  obtain ⟨anchor, hseed, hanchor, hvalue⟩ :=
    hseedCover index first hfirst
  have hconnected : CoPrefixAt fiber index
      (anchor index) (second index) :=
    ⟨first, second, hfirst, hsecond,
      hvalue.symm, rfl, fun earlier hlt =>
        hprefix earlier (Fin.lt_def.mp hlt)⟩
  obtain ⟨witness, hgroup, _, hwitnessValue,
    hearlier⟩ :=
    hgroupCover index anchor (second index)
      hseed hanchor hconnected
  refine ⟨anchor, witness,
    seed_mem_classSeedGroupRows seeds groups
      index (List.ofFn anchor) hseed,
    group_mem_classSeedGroupRows seeds groups
      index (List.ofFn anchor) (List.ofFn witness)
      hseed hgroup,
    hvalue, hwitnessValue, ?_⟩
  intro earlier hlt
  exact (hearlier earlier (Fin.lt_def.mpr hlt)).symm

private theorem bounded_flatMap_length
    {α β : Type*}
    (xs : List α) (f : α → List β) (bound : ℕ)
    (hf : ∀ x ∈ xs, (f x).length ≤ bound) :
    (xs.flatMap f).length ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : (f x).length ≤ bound :=
        hf x (by simp)
      have htail : ∀ y ∈ xs,
          (f y).length ≤ bound := by
        intro y hy
        exact hf y (List.mem_cons_of_mem _ hy)
      have hrest := ih htail
      calc
        (List.flatMap f (x :: xs)).length =
            (f x).length + (xs.flatMap f).length := by simp
        _ ≤ bound + xs.length * bound :=
          Nat.add_le_add hx hrest
        _ = (x :: xs).length * bound := by
          simp [Nat.succ_mul, Nat.add_comm]

/-- With at most `d` seeds and `d` group rows per seed at each
coordinate, the complete row list is polynomially bounded. -/
theorem classSeedGroupRows_length_le
    {d n : ℕ}
    (seeds : Fin n → List (List (Fin d)))
    (groups : Fin n → List (Fin d) →
      List (List (Fin d)))
    (hseeds : ∀ index,
      (seeds index).length ≤ d)
    (hgroups : ∀ index anchor,
      (groups index anchor).length ≤ d) :
    (classSeedGroupRows seeds groups).length ≤
      n * d + n * d * d := by
  have hseedTotal :
      ((List.finRange n).flatMap seeds).length ≤
        n * d := by
    simpa using bounded_flatMap_length
      (List.finRange n) seeds d
        (fun index _ => hseeds index)
  have hgroupAt (index : Fin n) :
      ((seeds index).flatMap (groups index)).length ≤
        d * d := by
    exact (bounded_flatMap_length
      (seeds index) (groups index) d
        (fun anchor _ => hgroups index anchor)).trans
          (Nat.mul_le_mul_right d (hseeds index))
  have hgroupTotal :
      ((List.finRange n).flatMap fun index =>
        (seeds index).flatMap (groups index)).length ≤
          n * (d * d) := by
    simpa using bounded_flatMap_length
      (List.finRange n)
      (fun index => (seeds index).flatMap (groups index))
      (d * d) (fun index _ => hgroupAt index)
  unfold classSeedGroupRows
  rw [List.length_append]
  calc
    _ ≤ n * d + n * (d * d) :=
      Nat.add_le_add hseedTotal hgroupTotal
    _ = n * d + n * d * d := by ring

/-- The sound, paired, nonempty physical rows constitute a full
common-prefix Mal'tsev frame of the selected class. -/
theorem classSeedGroupRows_isFrame
    {d n : ℕ} (hpositive : 0 < n)
    (fiber : (Fin n → Fin d) → Prop)
    (seeds : Fin n → List (List (Fin d)))
    (groups : Fin n → List (Fin d) →
      List (List (Fin d)))
    (hseedSound : ∀ index row,
      row ∈ seeds index →
        ∃ witness, List.ofFn witness = row ∧
          fiber witness)
    (hseedCover : ∀ index target,
      fiber target →
        ∃ anchor,
          List.ofFn anchor ∈ seeds index ∧
          fiber anchor ∧
          anchor index = target index)
    (hgroupSound : ∀ index anchor row,
      anchor ∈ seeds index →
      row ∈ groups index anchor →
        ∃ witness, List.ofFn witness = row ∧
          fiber witness)
    (hgroupCover : ∀ index anchor value,
      List.ofFn anchor ∈ seeds index →
      fiber anchor →
      CoPrefixAt fiber index (anchor index) value →
        ∃ witness,
          List.ofFn witness ∈
            groups index (List.ofFn anchor) ∧
          fiber witness ∧
          witness index = value ∧
          ∀ earlier : Fin n,
            earlier < index →
              witness earlier = anchor earlier) :
    MalTsevFrame fiber
      (fun tuple => List.ofFn tuple ∈
        classSeedGroupRows seeds groups) := by
  refine ⟨?_, ?_, ?_⟩
  · intro tuple hrow
    obtain ⟨witness, hsame, hwitness⟩ :=
      classSeedGroupRows_sound fiber seeds groups
        hseedSound hgroupSound (List.ofFn tuple) hrow
    exact (List.ofFn_injective hsame).symm ▸ hwitness
  · intro tuple htuple
    let index : Fin n := ⟨0, hpositive⟩
    obtain ⟨anchor, hrow, _, _⟩ :=
      hseedCover index tuple htuple
    exact ⟨anchor,
      seed_mem_classSeedGroupRows seeds groups
        index (List.ofFn anchor) hrow⟩
  · intro index first second hfirst hsecond hprefix
    exact classSeedGroupRows_coordinatePair
      fiber seeds groups hseedCover hgroupCover
      index first second hfirst hsecond hprefix

end SymPlGH.Problem.CaiChen
