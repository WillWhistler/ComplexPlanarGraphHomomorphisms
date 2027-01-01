module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPRowRayFirstIndex
public import SymPlGH.Problem.Nonplanar.NonplanarRowRayClassCount
public import SymPlGH.Problem.CaiChen.CaiChenSuppliedRayClassLabelOracle
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid incremental registry of original row rays

A class split can discover a nonzero row before a complete class table
exists. This program assigns the first matching numeric index or
appends the new row and assigns the old table length. Its standard-TM2
cost is paid by the encoded target and current table. The proofs below
show that existing names remain stable as the table grows and that a
new typed row really has a previously unseen projective ray.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Insert one exact field row into a physical registry if no prior
nonzero projective-ray match exists. -/
noncomputable def registerNonzeroRowRayProgram
    {d : ℕ} (P : Presentation d) :
    Program (List P.K × List (List P.K))
      (List (List P.K) × ℕ)
      (prodBitEncoding
        (listBitEncoding P.bitEncoding)
        (listBitEncoding (listBitEncoding P.bitEncoding)))
      (prodBitEncoding
        (listBitEncoding (listBitEncoding P.bitEncoding))
        natBitEncoding) := by
  let Row := listBitEncoding P.bitEncoding
  let Rows := listBitEncoding Row
  let Input := prodBitEncoding Row Rows
  let target : Program _ (List P.K) Input Row :=
    projectFirst Row Rows
  let current : Program _ (List (List P.K)) Input Rows :=
    projectSecond Row Rows
  let index := firstNonzeroRowRayIndexProgram P
  let length : Program _ ℕ Input natBitEncoding :=
    (lengthFramedList Row).comp current
  let found : Program _ Bool Input boolBitEncoding :=
    lessThan.comp (index.fanout length)
  let appended : Program _ (List (List P.K)) Input Rows :=
    (appendFramedList Row).comp
      (current.fanout
        ((singletonFramedList Row).comp target))
  let updated : Program _ (List (List P.K)) Input Rows :=
    (selectByBool Rows).comp
      (found.fanout (current.fanout appended))
  exact updated.fanout index

/-- Registering a row returns the registry, extended by the row when no registered ray matches it,
    together with the index of the matching ray. -/
@[simp] theorem registerNonzeroRowRayProgram_run
    {d : ℕ} (P : Presentation d)
    (target : List P.K) (current : List (List P.K)) :
    (registerNonzeroRowRayProgram P).run
      (target, current) =
      (let index := (firstNonzeroRowRayIndexProgram P).run
          (target, current)
       (if index < current.length then current
        else current ++ [target], index)) := by
  simp [registerNonzeroRowRayProgram]

/-- Evaluate one row from a source-paid client, then register its ray
in the mutable physical table. The program returns both the updated
table and numeric class index. -/
noncomputable def incrementalRowRayLabelProgram
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context)
    (rowWriter : Program (Context × List (Fin d)) (List P.K)
      (prodBitEncoding contextEncoding
        (listBitEncoding (finBitEncoding d)))
      (listBitEncoding P.bitEncoding)) :
    Program
      (RayClassTableContext P Context × List (Fin d))
      (List (List P.K) × ℕ)
      (prodBitEncoding
        (rayClassTableContextEncoding P contextEncoding)
        (listBitEncoding (finBitEncoding d)))
      (prodBitEncoding
        (listBitEncoding (listBitEncoding P.bitEncoding))
        natBitEncoding) := by
  let Row := listBitEncoding P.bitEncoding
  let Reps := listBitEncoding Row
  let Tuple := listBitEncoding (finBitEncoding d)
  let Table := rayClassTableContextEncoding P contextEncoding
  let Input := prodBitEncoding Table Tuple
  let supplied : Program _ (RayClassTableContext P Context)
      Input Table := projectFirst Table Tuple
  let context : Program _ Context Input contextEncoding :=
    (projectFirst contextEncoding Reps).comp supplied
  let representatives : Program _ (List (List P.K))
      Input Reps :=
    (projectSecond contextEncoding Reps).comp supplied
  let tuple : Program _ (List (Fin d)) Input Tuple :=
    projectSecond Table Tuple
  let target : Program _ (List P.K) Input Row :=
    rowWriter.comp (context.fanout tuple)
  exact (registerNonzeroRowRayProgram P).comp
    (target.fanout representatives)

/-- Running `incrementalRowRayLabelProgram` on `((context, representatives), tuple)` returns
    `(registerNonzeroRowRayProgram P).run (rowWriter.run (context, tuple), representatives)`. -/
@[simp] theorem incrementalRowRayLabelProgram_run
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context)
    (rowWriter : Program (Context × List (Fin d)) (List P.K)
      (prodBitEncoding contextEncoding
        (listBitEncoding (finBitEncoding d)))
      (listBitEncoding P.bitEncoding))
    (context : Context) (representatives : List (List P.K))
    (tuple : List (Fin d)) :
    (incrementalRowRayLabelProgram P contextEncoding rowWriter).run
      ((context, representatives), tuple) =
    (registerNonzeroRowRayProgram P).run
      (rowWriter.run (context, tuple), representatives) := by
  rfl

/-- A hit leaves the physical registry unchanged and returns its
existing first-match index. -/
theorem registerNonzeroRowRayProgram_hit
    {d : ℕ} (P : Presentation d)
    (target : List P.K) (current : List (List P.K))
    (hindex : (firstNonzeroRowRayIndexProgram P).run
      (target, current) < current.length) :
    (registerNonzeroRowRayProgram P).run
      (target, current) =
      (current,
        (firstNonzeroRowRayIndexProgram P).run
          (target, current)) := by
  rw [registerNonzeroRowRayProgram_run]
  exact congrArg (fun rows : List (List P.K) =>
    (rows, (firstNonzeroRowRayIndexProgram P).run
      (target, current))) (ite_eq_left hindex)

/-- A miss appends exactly the target row and returns the old table
length. The miss branch is total even for malformed or zero inputs. -/
theorem registerNonzeroRowRayProgram_miss
    {d : ℕ} (P : Presentation d)
    (target : List P.K) (current : List (List P.K))
    (hmiss : ¬ (firstNonzeroRowRayIndexProgram P).run
      (target, current) < current.length) :
    (registerNonzeroRowRayProgram P).run
      (target, current) =
      (current ++ [target], current.length) := by
  have hindex : (firstNonzeroRowRayIndexProgram P).run
      (target, current) = current.length := by
    have hle : (firstNonzeroRowRayIndexProgram P).run
        (target, current) ≤ current.length := by
      rw [firstNonzeroRowRayIndexProgram_run]
      simpa only [List.length_map] using
        (List.idxOf_le_length (a := true)
          (l := current.map fun row =>
            (fieldRowsSameNonzeroRayProgram P).run
              (target, row)))
    exact Nat.le_antisymm hle (Nat.le_of_not_gt hmiss)
  rw [registerNonzeroRowRayProgram_run]
  simp only [hindex, lt_self_iff_false, ite_false]

/-- The returned name always indexes the updated physical row table,
including the first miss from an empty table. -/
theorem registerNonzeroRowRayProgram_index_lt_rows
    {d : ℕ} (P : Presentation d)
    (target : List P.K) (current : List (List P.K)) :
    ((registerNonzeroRowRayProgram P).run
      (target, current)).2 <
      ((registerNonzeroRowRayProgram P).run
        (target, current)).1.length := by
  by_cases hhit : (firstNonzeroRowRayIndexProgram P).run
      (target, current) < current.length
  · rw [registerNonzeroRowRayProgram_hit P target current hhit]
    exact hhit
  · rw [registerNonzeroRowRayProgram_miss P target current hhit]
    simp

/-- A missed nonzero typed row has a ray distinct from every typed
row already registered. -/
theorem registerNonzeroRowRayProgram_miss_new_ray
    {d : ℕ} (P : Presentation d)
    (target : Fin d → P.K)
    (current : List (Fin d → P.K))
    (htarget : target ≠ 0)
    (hmiss : ¬ (firstNonzeroRowRayIndexProgram P).run
      (List.ofFn target,
        current.map List.ofFn) < current.length) :
    ∀ row ∈ current,
      projectiveRay P.K target ≠ projectiveRay P.K row := by
  intro row hrow hray
  have hrowNonzero : row ≠ 0 := by
    intro hzero
    have htargetRay : projectiveRay P.K target = ⊥ := by
      simpa [hzero] using hray
    exact htarget
      ((projectiveRay_eq_bot_iff P.K target).mp htargetRay)
  exact hmiss
    (firstNonzeroRowRayIndexProgram_lt_of_match P
      target current
      ⟨row, hrow, htarget, hrowNonzero, hray⟩)

/-- Inserting a missed nonzero row preserves distinct projective-ray
names in a typed registry. The finite-type `≤ d` class bound can then
cap the number of insertions in a stateful search. -/
theorem registerNonzeroRowRayProgram_miss_nodup
    {d : ℕ} (P : Presentation d)
    (target : Fin d → P.K)
    (current : List (Fin d → P.K))
    (htarget : target ≠ 0)
    (hcurrent :
      (current.map (projectiveRay P.K)).Nodup)
    (hmiss : ¬ (firstNonzeroRowRayIndexProgram P).run
      (List.ofFn target,
        current.map List.ofFn) < current.length) :
    ((current ++ [target]).map
      (projectiveRay P.K)).Nodup := by
  rw [List.map_append]
  apply List.nodup_append.mpr
  refine ⟨hcurrent, by simp, ?_⟩
  intro first hfirst second hsecond
  have hsecondEq : second = projectiveRay P.K target := by
    simpa using hsecond
  subst second
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hfirst
  exact (registerNonzeroRowRayProgram_miss_new_ray
    P target current htarget hmiss row hrow).symm

/-- A registry of distinct rays drawn from a finite semantic class
set cannot exceed that set's cardinality. In the finite-type CSP
application, `nonzeroRowRaySet_card_le` supplies the `≤ d` premise. -/
theorem typedRowRayRegistry_length_le
    {d : ℕ} (P : Presentation d)
    (rows : List (Fin d → P.K))
    (classes : Finset (Submodule P.K (Fin d → P.K)))
    (hnodup : (rows.map (projectiveRay P.K)).Nodup)
    (hcontained : ∀ row ∈ rows,
      projectiveRay P.K row ∈ classes)
    (hcard : classes.card ≤ d) :
    rows.length ≤ d := by
  classical
  let rays := rows.map (projectiveRay P.K)
  have hsubset : rays.toFinset ⊆ classes := by
    intro ray hray
    obtain ⟨row, hrow, hvalue⟩ :=
      List.mem_map.mp (List.mem_toFinset.mp hray)
    exact hvalue ▸ hcontained row hrow
  have hlength : rows.length = rays.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup]
    simp
  calc
    rows.length = rays.toFinset.card := hlength
    _ ≤ classes.card := Finset.card_le_card hsubset
    _ ≤ d := hcard

/-- In a finite-type original-language marginal, every registry row
that comes from a nonzero actual prefix is covered by the proved
`d`-class bound. This supplies the size cap for incremental naming. -/
theorem NonplanarRealizable.typedRowRayRegistry_length_le_domain
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (rows : List (Fin d → P.K))
    (hnodup : (rows.map (projectiveRay P.K)).Nodup)
    (hactual : ∀ row ∈ rows,
      ∃ pre : Fin n → Fin d,
        row = nonplanarRowVector f pre ∧ row ≠ 0) :
    rows.length ≤ d := by
  apply typedRowRayRegistry_length_le P rows
    (nonplanarNonzeroRowRaySet P f) hnodup
  · intro row hrow
    obtain ⟨pre, hvalue, hnonzero⟩ := hactual row hrow
    apply Finset.mem_erase.mpr
    constructor
    · exact (projectiveRay_eq_bot_iff P.K row).not.mpr
        hnonzero
    · apply Finset.mem_image.mpr
      exact ⟨pre, Finset.mem_univ _, by rw [← hvalue]⟩
  · exact hf.nonzeroRowRaySet_card_le P L hfinite

/-- A genuine new ray in a finite-type marginal has an unused
`Fin d` class index. This is the numerical capacity invariant needed
when a stateful split assigns the old registry length to a new class. -/
theorem NonplanarRealizable.registry_miss_index_lt_domain
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (current : List (Fin d → P.K))
    (hnodup : (current.map (projectiveRay P.K)).Nodup)
    (hactual : ∀ row ∈ current,
      ∃ pre : Fin n → Fin d,
        row = nonplanarRowVector f pre ∧ row ≠ 0)
    (targetPre : Fin n → Fin d)
    (htarget : nonplanarRowVector f targetPre ≠ 0)
    (hmiss : ¬ (firstNonzeroRowRayIndexProgram P).run
      (List.ofFn (nonplanarRowVector f targetPre),
        current.map List.ofFn) < current.length) :
    current.length < d := by
  let target := nonplanarRowVector f targetPre
  have hnextNodup := registerNonzeroRowRayProgram_miss_nodup
    P target current htarget hnodup hmiss
  have hnextActual : ∀ row ∈ current ++ [target],
      ∃ pre : Fin n → Fin d,
        row = nonplanarRowVector f pre ∧ row ≠ 0 := by
    intro row hrow
    rcases List.mem_append.mp hrow with hprior | hnew
    · exact hactual row hprior
    · have heq : row = target := by
        simpa using hnew
      subst row
      exact ⟨targetPre, rfl, htarget⟩
  have hbound := NonplanarRealizable.typedRowRayRegistry_length_le_domain
    P L hfinite f hf (current ++ [target])
    hnextNodup hnextActual
  simp only [List.length_append, List.length_singleton] at hbound
  omega

end SymPlGH.Problem.CaiChen
