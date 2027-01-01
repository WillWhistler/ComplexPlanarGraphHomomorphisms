module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBORegistryCapacity

/-!
# Row registration from a projective-ray capacity bound

The physical registration machine only needs a bound on the number
of nonzero rays of its fixed marginal. This module separates that
resource from the finite-frame and paper-BO proofs that can supply it.
The typed transition is identified with the standard-TM2
row-registration program.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem

theorem registry_length_le_of_rayBound
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hbound : (nonplanarNonzeroRowRaySet P f).card ≤ d)
    (registry : ActualMarginalRayRegistry P f) :
    registry.rows.length ≤ d := by
  apply typedRowRayRegistry_length_le P registry.rows
    (nonplanarNonzeroRowRaySet P f)
      registry.nodupRays
  · intro row hrow
    obtain ⟨pre, hvalue, hnonzero⟩ :=
      registry.actual row hrow
    apply Finset.mem_erase.mpr
    constructor
    · exact (projectiveRay_eq_bot_iff P.K row).not.mpr
        hnonzero
    · exact Finset.mem_image.mpr
        ⟨pre, Finset.mem_univ _, by rw [← hvalue]⟩
  · exact hbound

theorem registry_miss_room_of_rayBound
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hbound : (nonplanarNonzeroRowRaySet P f).card ≤ d)
    (registry : ActualMarginalRayRegistry P f)
    (pre : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f pre ≠ 0)
    (hmiss : ¬ (firstNonzeroRowRayIndexProgram P).run
      (List.ofFn (nonplanarRowVector f pre),
        registry.rows.map List.ofFn) < registry.rows.length) :
    registry.rows.length < d := by
  let target := nonplanarRowVector f pre
  have hnodup := registerNonzeroRowRayProgram_miss_nodup
    P target registry.rows hnonzero registry.nodupRays hmiss
  have hactual : ∀ row ∈ registry.rows ++ [target],
      ∃ pre' : Fin n → Fin d,
        row = nonplanarRowVector f pre' ∧ row ≠ 0 := by
    intro row hrow
    rcases List.mem_append.mp hrow with hprior | hnew
    · exact registry.actual row hprior
    · have heq : row = target := by simpa using hnew
      subst row
      exact ⟨pre, rfl, hnonzero⟩
  let hnext : ActualMarginalRayRegistry P f :=
    ⟨registry.rows ++ [target], hnodup, hactual⟩
  have hsize := registry_length_le_of_rayBound P f hbound hnext
  have hsize' : (registry.rows ++ [target]).length ≤ d := by
    simpa only [hnext] using hsize
  simp only [List.length_append, List.length_singleton] at hsize'
  omega

/-- Register one actual nonzero row using only the cardinality bound
on all nonzero marginal rays. The assigned name is a `Fin d`. -/
noncomputable def ActualMarginalRayRegistry.registerWithRayBound
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hbound : (nonplanarNonzeroRowRaySet P f).card ≤ d)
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
        (registry_length_le_of_rayBound P f hbound registry)⟩)
  · have hroom : registry.rows.length < d :=
      registry_miss_room_of_rayBound P f hbound registry
        pre hnonzero hhit
    have hnodup := registerNonzeroRowRayProgram_miss_nodup
      P target registry.rows hnonzero registry.nodupRays hhit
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

/-- The ray-bound transition has exactly the row list and numeric
index printed by the physical registration machine. -/
theorem ActualMarginalRayRegistry.registerWithRayBound_run
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hbound : (nonplanarNonzeroRowRaySet P f).card ≤ d)
    (registry : ActualMarginalRayRegistry P f)
    (pre : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f pre ≠ 0) :
    (registerNonzeroRowRayProgram P).run
      (List.ofFn (nonplanarRowVector f pre),
        registry.rows.map List.ofFn) =
      (((registry.registerWithRayBound P f hbound pre hnonzero).1.rows.map
        List.ofFn),
        (registry.registerWithRayBound P f hbound pre hnonzero).2.val) := by
  let target := nonplanarRowVector f pre
  let index := (firstNonzeroRowRayIndexProgram P).run
    (List.ofFn target, registry.rows.map List.ofFn)
  dsimp only [ActualMarginalRayRegistry.registerWithRayBound]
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
    simp only [dite_eq_right hmiss', List.map_append,
      List.map_singleton, List.length_map, target]

/-- The numeric name returned by the ray-bound transition indexes
the updated typed registry. -/
theorem ActualMarginalRayRegistry.registerWithRayBound_index_lt_rows
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hbound : (nonplanarNonzeroRowRaySet P f).card ≤ d)
    (registry : ActualMarginalRayRegistry P f)
    (pre : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f pre ≠ 0) :
    (registry.registerWithRayBound P f hbound pre hnonzero).2.val <
      (registry.registerWithRayBound P f hbound pre hnonzero).1.rows.length := by
  have hsize := registerNonzeroRowRayProgram_index_lt_rows
    P (List.ofFn (nonplanarRowVector f pre))
      (registry.rows.map List.ofFn)
  rw [registry.registerWithRayBound_run P f hbound pre hnonzero] at hsize
  simpa only [List.length_map] using hsize

/-- The numeric name from a ray-bound transition points to a row
with the queried row's exact projective ray. -/
theorem ActualMarginalRayRegistry.registerWithRayBound_selected
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hbound : (nonplanarNonzeroRowRaySet P f).card ≤ d)
    (registry : ActualMarginalRayRegistry P f)
    (pre : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f pre ≠ 0) :
    projectiveRay P.K (nonplanarRowVector f pre) =
      projectiveRay P.K
        ((registry.registerWithRayBound P f hbound pre hnonzero).1.rows[
          (registry.registerWithRayBound P f hbound pre hnonzero).2.val]'
            (registry.registerWithRayBound_index_lt_rows
              P f hbound pre hnonzero)) := by
  by_cases hhit : (firstNonzeroRowRayIndexProgram P).run
      (List.ofFn (nonplanarRowVector f pre),
        registry.rows.map List.ofFn) < registry.rows.length
  · have hray := (firstNonzeroRowRayIndexProgram_selected
      P (nonplanarRowVector f pre) registry.rows hhit).2.2
    dsimp only [ActualMarginalRayRegistry.registerWithRayBound]
    simp only [dite_eq_left hhit]
    exact hray
  · dsimp only [ActualMarginalRayRegistry.registerWithRayBound]
    simp only [dite_eq_right hhit]
    simp

/-- Paper BO supplies the ray bound required by the typed physical
registration transition. -/
noncomputable def ActualMarginalRayRegistry.registerOfPaperBO
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (pre : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f pre ≠ 0) :
    ActualMarginalRayRegistry P f × Fin d :=
  registry.registerWithRayBound P f
    (primePurifiedSingletonBO_nonzeroRowRaySet_card_le
      P f ((primeGlobalBO_iff_paperPurifiedBO P L).mpr hBO n f hf))
    pre hnonzero

/-- Paper-BO registration retains the exact physical row-and-index
output, with no finite-frame premise. -/
theorem ActualMarginalRayRegistry.registerOfPaperBO_run
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (pre : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f pre ≠ 0) :
    (registerNonzeroRowRayProgram P).run
      (List.ofFn (nonplanarRowVector f pre),
        registry.rows.map List.ofFn) =
      (((registry.registerOfPaperBO P L hBO f hf pre hnonzero).1.rows.map
        List.ofFn),
        (registry.registerOfPaperBO P L hBO f hf pre hnonzero).2.val) := by
  exact registry.registerWithRayBound_run P f _ pre hnonzero

end SymPlGH.Problem.CaiChen
