module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPRowRayRegistryProgram

/-!
# Typed registry for discovered marginal row rays

The physical registry program stores field rows and numeric names. This
module gives its semantic state invariant for one original-language
marginal: every stored row is nonzero and comes from an actual prefix,
and no two stored rows have the same projective ray. A supported query
either reuses its existing name or appends one new ray. Finite type
provides a `Fin d` name in both branches.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement

/-- The rows already discovered at one fixed original marginal. -/
structure ActualMarginalRayRegistry
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K) where
  rows : List (Fin d → P.K)
  nodupRays : (rows.map (projectiveRay P.K)).Nodup
  actual : ∀ row ∈ rows,
    ∃ pre : Fin n → Fin d,
      row = nonplanarRowVector f pre ∧ row ≠ 0

/-- No class names have been assigned before the first query. -/
def ActualMarginalRayRegistry.empty
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K) :
    ActualMarginalRayRegistry P f where
  rows := []
  nodupRays := by simp
  actual := by simp

/-- Finite type bounds the number of stored semantic row rays. -/
theorem ActualMarginalRayRegistry.length_le_domain
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f) :
    registry.rows.length ≤ d :=
  NonplanarRealizable.typedRowRayRegistry_length_le_domain P L hfinite f hf
    registry.rows registry.nodupRays registry.actual

/-- Insert the row of a supported prefix. The returned finite index
is the numeric name assigned by the physical registry machine. -/
noncomputable def ActualMarginalRayRegistry.register
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (pre : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f pre ≠ 0) :
    ActualMarginalRayRegistry P f × Fin d := by
  let target := nonplanarRowVector f pre
  let index := (firstNonzeroRowRayIndexProgram P).run
    (List.ofFn target, registry.rows.map List.ofFn)
  by_cases hhit : index < registry.rows.length
  · exact (registry,
      ⟨index, hhit.trans_le
        (registry.length_le_domain P L hfinite f hf)⟩)
  · have hroom : registry.rows.length < d :=
      NonplanarRealizable.registry_miss_index_lt_domain P L hfinite f hf
        registry.rows registry.nodupRays registry.actual
        pre hnonzero hhit
    have hnodup := registerNonzeroRowRayProgram_miss_nodup
      P target registry.rows hnonzero
        registry.nodupRays hhit
    have hactual : ∀ row ∈ registry.rows ++ [target],
        ∃ pre' : Fin n → Fin d,
          row = nonplanarRowVector f pre' ∧ row ≠ 0 := by
      intro row hrow
      rcases List.mem_append.mp hrow with hold | hnew
      · exact registry.actual row hold
      · have heq : row = target := by simpa using hnew
        subst row
        exact ⟨pre, rfl, hnonzero⟩
    exact (⟨registry.rows ++ [target], hnodup, hactual⟩,
      ⟨registry.rows.length, hroom⟩)

/-- The typed transition is exactly the row and index printed by the
physical standard-TM2 registration program. -/
theorem ActualMarginalRayRegistry.register_run
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (pre : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f pre ≠ 0) :
    (registerNonzeroRowRayProgram P).run
      (List.ofFn (nonplanarRowVector f pre),
        registry.rows.map List.ofFn) =
      (((registry.register P L hfinite f hf pre hnonzero).1.rows.map
        List.ofFn),
        (registry.register P L hfinite f hf pre hnonzero).2.val) := by
  let target := nonplanarRowVector f pre
  let index := (firstNonzeroRowRayIndexProgram P).run
    (List.ofFn target, registry.rows.map List.ofFn)
  dsimp only [ActualMarginalRayRegistry.register]
  by_cases hhit : index < registry.rows.length
  · rw [registerNonzeroRowRayProgram_hit P (List.ofFn target)
      (registry.rows.map List.ofFn) (by simpa [index] using hhit)]
    have hhit' :
        (firstNonzeroRowRayIndexProgram P).run
          (List.ofFn (nonplanarRowVector f pre),
            registry.rows.map List.ofFn) < registry.rows.length := by
      simpa only [index, target] using hhit
    simp only [dite_eq_left hhit']
    rfl
  · rw [registerNonzeroRowRayProgram_miss P (List.ofFn target)
      (registry.rows.map List.ofFn) (by simpa [index] using hhit)]
    have hmiss' : ¬
        (firstNonzeroRowRayIndexProgram P).run
          (List.ofFn (nonplanarRowVector f pre),
            registry.rows.map List.ofFn) < registry.rows.length := by
      simpa only [index, target] using hhit
    simp only [dite_eq_right hmiss', List.map_append, List.map_singleton]
    simp only [List.length_map, target]

/-- The machine's finite name is within the semantic updated table. -/
theorem ActualMarginalRayRegistry.register_index_lt_rows
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (pre : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f pre ≠ 0) :
    (registry.register P L hfinite f hf pre hnonzero).2.val <
      (registry.register P L hfinite f hf pre hnonzero).1.rows.length := by
  have hbound := registerNonzeroRowRayProgram_index_lt_rows
    P (List.ofFn (nonplanarRowVector f pre))
      (registry.rows.map List.ofFn)
  rw [registry.register_run P L hfinite f hf pre hnonzero] at hbound
  simpa only [List.length_map] using hbound

/-- A hit retains the table and returns the first matching index. -/
theorem ActualMarginalRayRegistry.register_hit
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (pre : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f pre ≠ 0)
    (hhit : (firstNonzeroRowRayIndexProgram P).run
      (List.ofFn (nonplanarRowVector f pre),
        registry.rows.map List.ofFn) < registry.rows.length) :
    (registry.register P L hfinite f hf pre hnonzero).1.rows =
        registry.rows ∧
      (registry.register P L hfinite f hf pre hnonzero).2.val =
        (firstNonzeroRowRayIndexProgram P).run
          (List.ofFn (nonplanarRowVector f pre),
            registry.rows.map List.ofFn) := by
  dsimp only [ActualMarginalRayRegistry.register]
  simp only [dite_eq_left hhit]
  exact ⟨trivial, trivial⟩

/-- A miss adds one actual row and assigns the old table length. -/
theorem ActualMarginalRayRegistry.register_miss
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (pre : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f pre ≠ 0)
    (hmiss : ¬ (firstNonzeroRowRayIndexProgram P).run
      (List.ofFn (nonplanarRowVector f pre),
        registry.rows.map List.ofFn) < registry.rows.length) :
    (registry.register P L hfinite f hf pre hnonzero).1.rows =
        registry.rows ++ [nonplanarRowVector f pre] ∧
      (registry.register P L hfinite f hf pre hnonzero).2.val =
        registry.rows.length := by
  dsimp only [ActualMarginalRayRegistry.register]
  simp only [dite_eq_right hmiss]
  exact ⟨trivial, trivial⟩

/-- The assigned name points to a row on the queried prefix's exact
projective ray. No complete representative table is assumed. -/
theorem ActualMarginalRayRegistry.register_selected
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (pre : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f pre ≠ 0) :
    projectiveRay P.K (nonplanarRowVector f pre) =
      projectiveRay P.K
        ((registry.register P L hfinite f hf pre hnonzero).1.rows[
          (registry.register P L hfinite f hf pre hnonzero).2.val]'
            (registry.register_index_lt_rows P L hfinite f hf
              pre hnonzero)) := by
  by_cases hhit : (firstNonzeroRowRayIndexProgram P).run
      (List.ofFn (nonplanarRowVector f pre),
        registry.rows.map List.ofFn) < registry.rows.length
  · obtain ⟨hrows, hindex⟩ := registry.register_hit
      P L hfinite f hf pre hnonzero hhit
    have hray := (firstNonzeroRowRayIndexProgram_selected
      P (nonplanarRowVector f pre) registry.rows hhit).2.2
    simpa only [hrows, hindex] using hray
  · obtain ⟨hrows, hindex⟩ := registry.register_miss
      P L hfinite f hf pre hnonzero hhit
    simp only [hrows, hindex]
    simp

end SymPlGH.Problem.CaiChen
