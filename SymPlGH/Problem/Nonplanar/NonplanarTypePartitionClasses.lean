module

public import SymPlGH.Problem.Nonplanar.NonplanarRowRays
public import SymPlGH.Core.Finite.FiniteClassGram

/-!
# Finite projective classes of nonplanar rows

The phase-pair count produced by the actual prefix gadget is the Gram
matrix of extension counts, indexed by the finitely many projective
row rays of the original function. Zero rows are excluded from every
count. This makes the abstract flat-Gram Type Partition lemma apply to
the actual realizable function.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators
open scoped Classical

variable {d n front suffix : ℕ}

/-- The finite set of projective rays of all complete rows of `f`. -/
noncomputable def nonplanarRowRayFinset
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K) :
    Finset (Submodule P.K (Fin d → P.K)) :=
  Finset.univ.image
    (fun row : Fin n → Fin d =>
      projectiveRay P.K (nonplanarRowVector f row))

/-- A finite index type for the rays actually occurring among rows. -/
abbrev NonplanarRowRayClass
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K) :=
  {ray : Submodule P.K (Fin d → P.K) //
    ray ∈ nonplanarRowRayFinset P f}

/-- The projective class of one row, including the bottom class of a
zero row. -/
noncomputable def nonplanarRowRayClass
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (row : Fin n → Fin d) : NonplanarRowRayClass P f :=
  ⟨projectiveRay P.K (nonplanarRowVector f row),
    Finset.mem_image.mpr ⟨row, Finset.mem_univ _, rfl⟩⟩

/-- A suffix extension is active when its complete row is nonzero. -/
def NonplanarExtensionActive {K : Type*}
    (f : (Fin ((front + suffix) + 1) → Fin d) → K)
    [Field K] (a : Fin front → Fin d)
    (u : Fin suffix → Fin d) : Prop :=
  nonplanarRowVector f (Fin.append a u) ≠ 0

/-- The projective ray assigned to a suffix extension. -/
noncomputable def nonplanarExtensionClass
    (P : Statement.Presentation d)
    (f : (Fin ((front + suffix) + 1) → Fin d) → P.K)
    (a : Fin front → Fin d) (u : Fin suffix → Fin d) :
    NonplanarRowRayClass P f :=
  nonplanarRowRayClass P f (Fin.append a u)

/-- The actual phase-pair count equals the Gram matrix of counts of
active extensions in each finite projective class. -/
theorem NonplanarRealizable.phasePairCount_eq_classGram
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    {f : (Fin ((front + suffix) + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L ((front + suffix) + 1) f)
    (a b : Fin front → Fin d) :
    (nonplanarPhasePairCount P f a b : ℝ) =
      extensionCountGram
        (finiteClassCount
          (NonplanarExtensionActive f)
          (nonplanarExtensionClass P f)) a b := by
  classical
  let active := NonplanarExtensionActive f
  let label := nonplanarExtensionClass P f
  have hterm (u v : Fin suffix → Fin d) :
      (if nonplanarPhaseGram P f
            (Fin.append (Fin.append a u) (Fin.append b v)) = 0
        then (0 : ℝ) else 1) =
      (if active a u ∧ active b v ∧ label a u = label b v
        then 1 else 0) := by
    let x := Fin.append a u
    let y := Fin.append b v
    have hphase : nonplanarPhaseGram P f (Fin.append x y) ≠ 0 ↔
        active a u ∧ active b v ∧ label a u = label b v := by
      constructor
      · intro hnonzero
        obtain ⟨colour, hx, hy⟩ :=
          phaseGram_nonzero_common_support P f x y hnonzero
        refine ⟨?_, ?_, ?_⟩
        · intro hzero
          have hz := congrFun hzero colour
          exact hx hz
        · intro hzero
          have hz := congrFun hzero colour
          exact hy hz
        · apply Subtype.ext
          exact hf.phaseGram_nonzero_ray_eq
            P L hfinite embedding x y hnonzero
      · rintro ⟨hx, _, hxy⟩
        exact hf.phaseGram_nonzero_of_ray_eq
          P L hfinite x y hx (congrArg Subtype.val hxy)
    by_cases hzero : nonplanarPhaseGram P f
        (Fin.append (Fin.append a u) (Fin.append b v)) = 0
    · simp only [ite_eq_left hzero]
      have hn : ¬ (active a u ∧ active b v ∧
          label a u = label b v) := by
        intro hc
        exact (hphase.mpr hc) hzero
      exact (ite_eq_right hn).symm
    · simp only [ite_eq_right hzero]
      exact (ite_eq_left (hphase.mp hzero)).symm
  rw [← finiteClassPairCount_eq_gram active label a b]
  unfold finiteClassPairCount nonplanarPhasePairCount
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases hcond : active a u ∧ active b v ∧ label a u = label b v
  · have hnonzero : nonplanarPhaseGram P f
        (Fin.append (Fin.append a u) (Fin.append b v)) ≠ 0 := by
      intro hzero
      have h := hterm u v
      simp [hzero, hcond] at h
    simp [hcond, hnonzero]
  · have hzero : nonplanarPhaseGram P f
        (Fin.append (Fin.append a u) (Fin.append b v)) = 0 := by
      by_contra hnonzero
      have h := hterm u v
      simp [hnonzero, hcond] at h
    simp [hcond, hzero]

/-- Positive entries of the real class-count Gram matrix are flat,
because they are the actual phase-pair counts cast to the reals. -/
theorem NonplanarRealizable.phaseClassGram_flat_on_positive
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    {f : (Fin ((front + suffix) + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L ((front + suffix) + 1) f)
    (row : Fin (front + suffix) → Fin d)
    (colour : Fin d)
    (hentry : f (Fin.snoc row colour) ≠ 0)
    (a b c e : Fin front → Fin d) :
    let count := finiteClassCount
      (NonplanarExtensionActive f)
      (nonplanarExtensionClass P f)
    0 < extensionCountGram count a b →
    0 < extensionCountGram count c e →
    extensionCountGram count a b =
      extensionCountGram count c e := by
  classical
  let count := finiteClassCount
    (NonplanarExtensionActive f)
    (nonplanarExtensionClass P f)
  dsimp only
  intro hab hce
  have habEq := hf.phasePairCount_eq_classGram
    P L hfinite embedding a b
  have hceEq := hf.phasePairCount_eq_classGram
    P L hfinite embedding c e
  change (nonplanarPhasePairCount P f a b : ℝ) =
    extensionCountGram count a b at habEq
  change (nonplanarPhasePairCount P f c e : ℝ) =
    extensionCountGram count c e at hceEq
  have habPos : 0 < nonplanarPhasePairCount P f a b := by
    exact_mod_cast (habEq.symm ▸ hab)
  have hcePos : 0 < nonplanarPhasePairCount P f c e := by
    exact_mod_cast (hceEq.symm ▸ hce)
  calc
    extensionCountGram count a b =
        (nonplanarPhasePairCount P f a b : ℝ) := habEq.symm
    _ = (nonplanarPhasePairCount P f c e : ℝ) :=
      congrArg (fun k : ℕ => (k : ℝ))
        (hf.phasePairCount_flat_on_positive
          P L hfinite row colour hentry a b c e
          habPos hcePos)
    _ = extensionCountGram count c e := hceEq

/-- Under the square-arity finite-frame condition, the sets of
nonzero projective extension types of two prefixes are either equal or
disjoint. Equality follows from equality of the complete count vectors. -/
theorem NonplanarRealizable.phaseExtensionTypes_equal_or_disjoint
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    {f : (Fin ((front + suffix) + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L ((front + suffix) + 1) f)
    (row : Fin (front + suffix) → Fin d)
    (colour : Fin d)
    (hentry : f (Fin.snoc row colour) ≠ 0)
    (a b : Fin front → Fin d) :
    let count := finiteClassCount
      (NonplanarExtensionActive f)
      (nonplanarExtensionClass P f)
    {j | 0 < count a j} = {j | 0 < count b j} ∨
      Disjoint {j | 0 < count a j} {j | 0 < count b j} := by
  classical
  let count := finiteClassCount
    (NonplanarExtensionActive f)
    (nonplanarExtensionClass P f)
  have hnonneg (a : Fin front → Fin d)
      (j : NonplanarRowRayClass P f) : 0 ≤ count a j :=
    finiteClassCount_nonneg _ _ a j
  have hflat (a b c e : Fin front → Fin d)
      (hab : 0 < extensionCountGram count a b)
      (hce : 0 < extensionCountGram count c e) :
      extensionCountGram count a b =
        extensionCountGram count c e :=
    hf.phaseClassGram_flat_on_positive
      P L hfinite embedding row colour hentry a b c e hab hce
  exact extensionTypes_equal_or_disjoint
    count hnonneg hflat a b

/-- Type Partition for every realizable function over a fixed exact
presentation, including the identically zero function. The complex
embedding and the nonzero pivot used in the proof are derived from the
presentation and the function. -/
theorem NonplanarRealizable.phaseExtensionTypes_partition
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin ((front + suffix) + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L ((front + suffix) + 1) f)
    (a b : Fin front → Fin d) :
    let count := finiteClassCount
      (NonplanarExtensionActive f)
      (nonplanarExtensionClass P f)
    {j | 0 < count a j} = {j | 0 < count b j} ∨
      Disjoint {j | 0 < count a j} {j | 0 < count b j} := by
  classical
  by_cases hex : ∃ assignment, f assignment ≠ 0
  · obtain ⟨assignment, hnonzero⟩ := hex
    let row := Fin.init assignment
    let colour := assignment (Fin.last (front + suffix))
    have hentry : f (Fin.snoc row colour) ≠ 0 := by
      simpa only [row, colour, Fin.snoc_init_self] using hnonzero
    exact hf.phaseExtensionTypes_equal_or_disjoint
      P L hfinite (presentationComplexEmbedding P)
      row colour hentry a b
  · have hzero (assignment : Fin ((front + suffix) + 1) → Fin d) :
        f assignment = 0 := by
      by_contra hnonzero
      exact hex ⟨assignment, hnonzero⟩
    have hcount (pre : Fin front → Fin d)
        (j : NonplanarRowRayClass P f) :
        finiteClassCount (NonplanarExtensionActive f)
          (nonplanarExtensionClass P f) pre j = 0 := by
      unfold finiteClassCount
      apply Finset.sum_eq_zero
      intro u _
      have hinactive : ¬ NonplanarExtensionActive f pre u := by
        intro hactive
        apply hactive
        funext z
        exact hzero (Fin.snoc (Fin.append pre u) z)
      simp [hinactive]
    left
    ext j
    simp [hcount]

end SymPlGH.Problem
