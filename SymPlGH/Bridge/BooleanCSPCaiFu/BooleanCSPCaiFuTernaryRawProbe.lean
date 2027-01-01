module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryProjectiveFiveProbe
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOneTableScaleProductType

/-!
# Arbitrary Boolean unary probes and projective normalization

The paper states its ternary lemmas for nonzero unary vectors
`[a,b]` rather than choosing a normalized chart. A nonzero unary
is a nonzero scalar times either `[1,b/a]` or `[0,1]`. This file
records that scalar exactly at every physical contraction port.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {K : Type} [Field K]

/-- The finite or infinite projective coordinate of a Boolean
unary vector. -/
noncomputable def caiFuUnaryProjectiveProbe
    (unary : Fin 2 → K) : Option K :=
  if unary 0 = 0 then none else some (unary 1 / unary 0)

/-- The scalar retained when an arbitrary unary is normalized. -/
noncomputable def caiFuUnaryProjectiveScale
    (unary : Fin 2 → K) : K :=
  if unary 0 = 0 then unary 1 else unary 0

/-- The normalized unary table for a projective coordinate. -/
def caiFuProjectiveProbeValue
    (probe : Option K) (bit : Fin 2) : K :=
  match probe with
  | some weight => if bit = 0 then 1 else weight
  | none => if bit = 0 then 0 else 1

/-- Exact scalar decomposition of a nonzero arbitrary unary. -/
theorem caiFuUnaryProjective_value
    (unary : Fin 2 → K)
    (bit : Fin 2) :
    unary bit =
      caiFuUnaryProjectiveScale unary *
        caiFuProjectiveProbeValue
          (caiFuUnaryProjectiveProbe unary) bit := by
  by_cases hzero : unary 0 = 0
  · fin_cases bit <;>
      simp [caiFuUnaryProjectiveScale,
        caiFuUnaryProjectiveProbe,
        caiFuProjectiveProbeValue, hzero]
  · fin_cases bit
    · simp [caiFuUnaryProjectiveScale,
        caiFuUnaryProjectiveProbe,
        caiFuProjectiveProbeValue, hzero]
    · simp [caiFuUnaryProjectiveScale,
        caiFuUnaryProjectiveProbe,
        caiFuProjectiveProbeValue, hzero]
      field_simp [hzero]

/-- The projective scalar is nonzero whenever the unary vector is
nonzero. -/
theorem caiFuUnaryProjectiveScale_ne_zero
    (unary : Fin 2 → K)
    (hnonzero : unary 0 ≠ 0 ∨ unary 1 ≠ 0) :
    caiFuUnaryProjectiveScale unary ≠ 0 := by
  by_cases hzero : unary 0 = 0
  · have hone : unary 1 ≠ 0 :=
      hnonzero.resolve_left (by simpa using hzero)
    simp [caiFuUnaryProjectiveScale, hzero, hone]
  · simp [caiFuUnaryProjectiveScale, hzero]

/-- Attach an arbitrary unary to the first ternary port. -/
def caiFuTernaryFirstRawContraction
    (table : (Fin 3 → Fin 2) → K)
    (unary : Fin 2 → K) : (Fin 2 → Fin 2) → K :=
  fun bits => unary 0 * table ![0, bits 0, bits 1] +
    unary 1 * table ![1, bits 0, bits 1]

/-- Attach an arbitrary unary to the middle ternary port. -/
def caiFuTernaryMiddleRawContraction
    (table : (Fin 3 → Fin 2) → K)
    (unary : Fin 2 → K) : (Fin 2 → Fin 2) → K :=
  fun bits => unary 0 * table ![bits 0, 0, bits 1] +
    unary 1 * table ![bits 0, 1, bits 1]

/-- Attach an arbitrary unary to the last ternary port. -/
def caiFuTernaryLastRawContraction
    (table : (Fin 3 → Fin 2) → K)
    (unary : Fin 2 → K) : (Fin 2 → Fin 2) → K :=
  fun bits => unary 0 * table ![bits 0, bits 1, 0] +
    unary 1 * table ![bits 0, bits 1, 1]

/-- The raw first-port contraction is the scaled projective one. -/
theorem caiFuTernaryFirstRaw_projective
    (table : (Fin 3 → Fin 2) → K)
    (unary : Fin 2 → K) :
    caiFuTernaryFirstRawContraction table unary =
      (fun bits => caiFuUnaryProjectiveScale unary *
        caiFuTernaryFirstProjectiveContraction table
          (caiFuUnaryProjectiveProbe unary) bits) := by
  funext bits
  have hcons (state : Fin 2) :
      Fin.cons state bits = ![state, bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  unfold caiFuTernaryFirstRawContraction
  rw [caiFuUnaryProjective_value unary 0,
    caiFuUnaryProjective_value unary 1]
  cases hprobe : caiFuUnaryProjectiveProbe unary with
  | none =>
      simp [caiFuProjectiveProbeValue, hcons,
        caiFuTernaryFirstProjectiveContraction,
        caiFuTernaryFirstInfiniteContraction]
  | some weight =>
      simp [caiFuProjectiveProbeValue, hcons,
        caiFuTernaryFirstProjectiveContraction,
        caiFuFirstUnaryContraction]
      ring

/-- The same exact scalar law at the middle port. -/
theorem caiFuTernaryMiddleRaw_projective
    (table : (Fin 3 → Fin 2) → K)
    (unary : Fin 2 → K) :
    caiFuTernaryMiddleRawContraction table unary =
      (fun bits => caiFuUnaryProjectiveScale unary *
        caiFuTernaryMiddleProjectiveContraction table
          (caiFuUnaryProjectiveProbe unary) bits) := by
  funext bits
  unfold caiFuTernaryMiddleRawContraction
  rw [caiFuUnaryProjective_value unary 0,
    caiFuUnaryProjective_value unary 1]
  cases hprobe : caiFuUnaryProjectiveProbe unary with
  | none =>
      simp [caiFuProjectiveProbeValue,
        caiFuTernaryMiddleProjectiveContraction]
  | some weight =>
      simp [caiFuProjectiveProbeValue,
        caiFuTernaryMiddleProjectiveContraction]
      ring

/-- The same exact scalar law at the last port. -/
theorem caiFuTernaryLastRaw_projective
    (table : (Fin 3 → Fin 2) → K)
    (unary : Fin 2 → K) :
    caiFuTernaryLastRawContraction table unary =
      (fun bits => caiFuUnaryProjectiveScale unary *
        caiFuTernaryLastProjectiveContraction table
          (caiFuUnaryProjectiveProbe unary) bits) := by
  funext bits
  unfold caiFuTernaryLastRawContraction
  rw [caiFuUnaryProjective_value unary 0,
    caiFuUnaryProjective_value unary 1]
  cases hprobe : caiFuUnaryProjectiveProbe unary with
  | none =>
      simp [caiFuProjectiveProbeValue,
        caiFuTernaryLastProjectiveContraction]
  | some weight =>
      simp [caiFuProjectiveProbeValue,
        caiFuTernaryLastProjectiveContraction]
      ring

/-- Nonzero determinant of two Boolean unary vectors forces the
first vector to be nonzero. -/
theorem caiFuUnaryPairIndependent_nonzero_left
    (first second : Fin 2 → K)
    (hindependent :
      first 0 * second 1 - first 1 * second 0 ≠ 0) :
    first 0 ≠ 0 ∨ first 1 ≠ 0 := by
  by_cases hzero : first 0 = 0
  · right
    intro hone
    apply hindependent
    simp [hzero, hone]
  · exact Or.inl hzero

/-- Pairwise linearly independent Boolean unary vectors have
distinct finite-or-infinite projective coordinates. -/
theorem caiFuUnaryPairIndependent_projective_ne
    (first second : Fin 2 → K)
    (hindependent :
      first 0 * second 1 - first 1 * second 0 ≠ 0) :
    caiFuUnaryProjectiveProbe first ≠
      caiFuUnaryProjectiveProbe second := by
  intro heq
  by_cases hfirst : first 0 = 0
  · by_cases hsecond : second 0 = 0
    · apply hindependent
      simp [hfirst, hsecond]
    · simp [caiFuUnaryProjectiveProbe,
        hfirst, hsecond] at heq
  · by_cases hsecond : second 0 = 0
    · simp [caiFuUnaryProjectiveProbe,
        hfirst, hsecond] at heq
    · have hratio :
          first 1 / first 0 = second 1 / second 0 := by
        have hsome : some (first 1 / first 0) =
            some (second 1 / second 0) := by
          simpa [caiFuUnaryProjectiveProbe,
            hfirst, hsecond] using heq
        exact Option.some.inj hsome
      have hcross : first 1 * second 0 =
          second 1 * first 0 :=
        (div_eq_div_iff hfirst hsecond).mp hratio
      apply hindependent
      rw [hcross]
      ring

/-- All three physical contractions by an arbitrary Boolean unary
vector lie in the official product-type class. -/
def CaiFuTernaryRawProducts
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K) : Prop :=
  FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryFirstRawContraction table unary)) ∧
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleRawContraction table unary)) ∧
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastRawContraction table unary))

/-- A nonzero raw unary whose three contractions are product type
also has product-type projectively normalized contractions. -/
theorem caiFuTernaryRawProducts_projective
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K)
    (hnonzero : unary 0 ≠ 0 ∨ unary 1 ≠ 0)
    (hraw : CaiFuTernaryRawProducts P table unary) :
    CaiFuTernaryProjectiveProducts P table
      (caiFuUnaryProjectiveProbe unary) := by
  have hscale := caiFuUnaryProjectiveScale_ne_zero
    unary hnonzero
  have hfirst : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryFirstProjectiveContraction table
          (caiFuUnaryProjectiveProbe unary))) := by
    have h := hraw.1
    rw [caiFuTernaryFirstRaw_projective] at h
    exact (caiFuOneTableProductType_scale_iff
      P (caiFuTernaryFirstProjectiveContraction table
        (caiFuUnaryProjectiveProbe unary))
      (caiFuUnaryProjectiveScale unary) hscale).mp h
  have hmiddle : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleProjectiveContraction table
          (caiFuUnaryProjectiveProbe unary))) := by
    have h := hraw.2.1
    rw [caiFuTernaryMiddleRaw_projective] at h
    exact (caiFuOneTableProductType_scale_iff
      P (caiFuTernaryMiddleProjectiveContraction table
        (caiFuUnaryProjectiveProbe unary))
      (caiFuUnaryProjectiveScale unary) hscale).mp h
  have hlast : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastProjectiveContraction table
          (caiFuUnaryProjectiveProbe unary))) := by
    have h := hraw.2.2
    rw [caiFuTernaryLastRaw_projective] at h
    exact (caiFuOneTableProductType_scale_iff
      P (caiFuTernaryLastProjectiveContraction table
        (caiFuUnaryProjectiveProbe unary))
      (caiFuUnaryProjectiveScale unary) hscale).mp h
  exact ⟨hfirst, hmiddle, hlast⟩

/-- Cai–Fu Lemma 7.4 at the paper's unary-vector strength:
five pairwise linearly independent arbitrary nonzero vectors
`[a_j,b_j]`, with product-type contractions at all three physical
ports, force product type of the original ordered ternary table.
The finite/infinite chart and every scalar correction are derived
internally. -/
theorem caiFuTernary_fiveIndependentRawProbes_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 5 → Fin 2 → P.K)
    (hindependent : ∀ i j : Fin 5, i ≠ j →
      unary i 0 * unary j 1 - unary i 1 * unary j 0 ≠ 0)
    (hproducts : ∀ index : Fin 5,
      CaiFuTernaryRawProducts P table (unary index)) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  let other (index : Fin 5) : Fin 5 :=
    if index = 0 then 1 else 0
  have hother (index : Fin 5) : index ≠ other index := by
    fin_cases index <;> decide
  have hnonzero (index : Fin 5) :
      unary index 0 ≠ 0 ∨ unary index 1 ≠ 0 :=
    caiFuUnaryPairIndependent_nonzero_left
      (unary index) (unary (other index))
      (hindependent index (other index) (hother index))
  let probe : Fin 5 → Option P.K :=
    fun index => caiFuUnaryProjectiveProbe (unary index)
  have hinjective : Function.Injective probe := by
    intro i j heq
    by_contra hij
    exact (caiFuUnaryPairIndependent_projective_ne
      (unary i) (unary j)
      (hindependent i j hij)) heq
  have hprojective (index : Fin 5) :
      CaiFuTernaryProjectiveProducts P table (probe index) :=
    caiFuTernaryRawProducts_projective
      P table (unary index) (hnonzero index) (hproducts index)
  exact caiFuTernary_fiveProjectiveProbes_productType
    P table probe hinjective hprojective

end SymPlGH.Bridge
