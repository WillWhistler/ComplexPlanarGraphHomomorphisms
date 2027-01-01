module

public import SymPlGH.Complexity.Structured.MalTsevIndexedPinAvailableProgram
public import SymPlGH.Complexity.Structured.MalTsevFirstPinAvailableSemantic

/-!
# Semantic contract of indexed-pin availability witnesses

The physically supplied pin index k is required to be a valid
coordinate in the theorem. The program itself has an exact run on
all encoded inputs. Its output retains full related rows and
covers every coordinate value occurring under x_k=a.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- Every availability row is a tuple of the relation taking the pinned value at the pin index. -/
theorem malTsevIndexedPinAvailableRows_sound
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (frames : List (Fin n → Fin d))
    (hframes : ∀ tuple ∈ frames, relation tuple)
    (markers : List Unit) (pinIndex : Fin n)
    (value : Fin d)
    (row : List (Fin d))
    (hrow : row ∈ malTsevIndexedPinAvailableRows
      default operation pinIndex.val value
        (frames.map List.ofFn) markers) :
    ∃ tuple : Fin n → Fin d,
      row = List.ofFn tuple ∧ relation tuple ∧
        tuple pinIndex = value := by
  obtain ⟨block, hblock, hwithin⟩ :=
    List.mem_flatten.mp hrow
  obtain ⟨entry, hentry, rfl⟩ :=
    List.mem_map.mp hblock
  have hin :
      row ∈ (malTsevProjectedWitnessBoundedProgram d 2
        default operation).run
          ([pinIndex.val, entry.1],
            frames.map List.ofFn) :=
    malTsevFilterProjectedWitnesses_subset
      default [pinIndex.val] [[value]] _ row hwithin
  obtain ⟨tuple, rfl, hrelation⟩ :=
    malTsevProjectedWitnessRounds_sound default
      operation relation hpreserves
        [pinIndex.val, entry.1]
        (d ^ 2) (frames.map List.ofFn)
        (by
          intro source hsource
          obtain ⟨original, horiginal, rfl⟩ :=
            List.mem_map.mp hsource
          exact ⟨original, rfl,
            hframes original horiginal⟩)
        row (by simpa using hin)
  refine ⟨tuple, rfl, hrelation, ?_⟩
  have haccept := (List.mem_filter.mp hwithin).2
  have hentryPin :
      (List.ofFn tuple)[pinIndex.val]?.getD default =
        value := by
    simpa [malTsevFilterProjectedWitnesses,
      malTsevProjectedKey] using
        (of_decide_eq_true haccept)
  simpa [pinIndex.isLt] using hentryPin

private theorem projectedKey_indexedPair_ofFn
    {d n : ℕ} (default : Fin d)
    (pinIndex index : Fin n)
    (tuple : Fin n → Fin d) :
    malTsevProjectedKey default
      [pinIndex.val, index.val]
      (List.ofFn tuple) =
        [tuple pinIndex, tuple index] := by
  simp [malTsevProjectedKey,
    pinIndex.isLt, index.isLt]

/-- For a Mal'tsev operation and a frame, every target of the relation with the pinned value is
    matched at each coordinate by some availability row with that pinned value. -/
theorem malTsevIndexedPinAvailableRows_covers
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation
      (fun tuple => tuple ∈ frames))
    (markers : List Unit) (hlen : markers.length = n)
    (pinIndex : Fin n) (value : Fin d)
    (index : Fin n) (target : Fin n → Fin d)
    (htarget : relation target)
    (hpin : target pinIndex = value) :
    ∃ witness : Fin n → Fin d,
      List.ofFn witness ∈
        malTsevIndexedPinAvailableRows default operation
          pinIndex.val value (frames.map List.ofFn)
            markers ∧
      witness pinIndex = value ∧
      witness index = target index := by
  have hindices : ∀ coordinate ∈
      [pinIndex.val, index.val], coordinate < n := by
    intro coordinate hcoordinate
    simp only [List.mem_cons] at hcoordinate
    rcases hcoordinate with rfl | hrest
    · exact pinIndex.isLt
    · simp only [List.not_mem_nil,
        or_false] at hrest
      subst coordinate
      exact index.isLt
  have hkey := projectedWitnessBounded_covers_relation
    default operation hmalTsev relation hpreserves
      frames hframe [pinIndex.val, index.val]
        hindices target htarget
  obtain ⟨row, hrow, heq⟩ := List.mem_map.mp hkey
  obtain ⟨witness, hsame, _⟩ :=
    malTsevProjectedWitnessRounds_sound default
      operation relation hpreserves
      [pinIndex.val, index.val] (d ^ 2)
      (frames.map List.ofFn)
      (by
        intro source hsource
        obtain ⟨original, horiginal, rfl⟩ :=
          List.mem_map.mp hsource
        exact ⟨original, rfl,
          hframe.subset original horiginal⟩)
      row (by simpa using hrow)
  subst row
  have hpair :
      [witness pinIndex, witness index] =
        [value, target index] := by
    rw [projectedKey_indexedPair_ofFn default
      pinIndex index witness,
      projectedKey_indexedPair_ofFn default
        pinIndex index target, hpin] at heq
    exact heq
  have hfirst : witness pinIndex = value :=
    (List.cons.inj hpair).1
  have hcoordinate : witness index = target index :=
    (List.cons.inj (List.cons.inj hpair).2).1
  have hfiltered : List.ofFn witness ∈
      malTsevFilterProjectedWitnesses default
        [pinIndex.val] [[value]]
        ((malTsevProjectedWitnessBoundedProgram d 2
          default operation).run
            ([pinIndex.val, index.val],
              frames.map List.ofFn)) := by
    apply List.mem_filter.mpr
    refine ⟨by simpa using hrow, ?_⟩
    simp [malTsevProjectedKey,
      pinIndex.isLt, hfirst]
  have hentry : (index.val, ()) ∈
      markers.mapIdx (fun position marker =>
        (position, marker)) := by
    apply List.mem_mapIdx.mpr
    exact ⟨index.val, by omega, rfl⟩
  have hprinted : List.ofFn witness ∈
      malTsevIndexedPinAvailableRows default
        operation pinIndex.val value
          (frames.map List.ofFn) markers := by
    apply List.mem_flatten.mpr
    refine ⟨malTsevFilterProjectedWitnesses default
      [pinIndex.val] [[value]]
      ((malTsevProjectedWitnessBoundedProgram d 2
        default operation).run
          ([pinIndex.val, index.val],
            frames.map List.ofFn)), ?_, hfiltered⟩
    exact List.mem_map.mpr
      ⟨(index.val, ()), hentry, rfl⟩
  exact ⟨witness, hprinted, hfirst, hcoordinate⟩

end SymPlGH.Complexity.Structured
