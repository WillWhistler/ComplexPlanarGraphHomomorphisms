module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryFiveProbe

/-!
# Projective five-probe ternary product theorem

A projective unary probe is either `[1,w]` for a finite weight or
`[0,1]`. Its first-, middle-, and last-port contractions preserve
the physical order of the two surviving ports. The exact binary
product-type criterion classifies each first-port contraction into
Cai–Fu's D, E, or determinant cases, including the probe at
infinity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {K : Type} [Field K]

/-- Contract a ternary table at its first port with a projective
unary probe, retaining the physical second and third ports. -/
def caiFuTernaryFirstProjectiveContraction
    (table : (Fin 3 → Fin 2) → K)
    (probe : Option K) : (Fin 2 → Fin 2) → K :=
  match probe with
  | some weight => caiFuFirstUnaryContraction table weight
  | none => caiFuTernaryFirstInfiniteContraction table

/-- The first projective contraction at a finite weight is the first unary contraction. -/
@[simp] theorem caiFuTernaryFirstProjectiveContraction_some
    (table : (Fin 3 → Fin 2) → K) (weight : K) :
    caiFuTernaryFirstProjectiveContraction table (some weight) =
      caiFuFirstUnaryContraction table weight := rfl

/-- The first projective contraction at infinity is the first infinite contraction. -/
@[simp] theorem caiFuTernaryFirstProjectiveContraction_none
    (table : (Fin 3 → Fin 2) → K) :
    caiFuTernaryFirstProjectiveContraction table none =
      caiFuTernaryFirstInfiniteContraction table := rfl

/-- The middle-port contraction keeps first and last in order. -/
def caiFuTernaryMiddleProjectiveContraction
    (table : (Fin 3 → Fin 2) → K)
    (probe : Option K) : (Fin 2 → Fin 2) → K :=
  match probe with
  | some weight => fun bits =>
      table ![bits 0, 0, bits 1] +
        weight * table ![bits 0, 1, bits 1]
  | none => fun bits => table ![bits 0, 1, bits 1]

/-- The middle projective contraction at a finite weight is the middle contraction. -/
@[simp] theorem caiFuTernaryMiddleProjectiveContraction_some
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) :
    caiFuTernaryMiddleProjectiveContraction table (some weight) =
      caiFuTernaryMiddleContraction P table weight := rfl

/-- The last-port contraction keeps first and middle in order. -/
def caiFuTernaryLastProjectiveContraction
    (table : (Fin 3 → Fin 2) → K)
    (probe : Option K) : (Fin 2 → Fin 2) → K :=
  match probe with
  | some weight => fun bits =>
      table ![bits 0, bits 1, 0] +
        weight * table ![bits 0, bits 1, 1]
  | none => fun bits => table ![bits 0, bits 1, 1]

/-- The last projective contraction at a finite weight is the last contraction. -/
@[simp] theorem caiFuTernaryLastProjectiveContraction_some
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) :
    caiFuTernaryLastProjectiveContraction table (some weight) =
      caiFuTernaryLastContraction P table weight := rfl

/-- All three physical contractions of one projective probe have
product-type binary tables. -/
def CaiFuTernaryProjectiveProducts
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (probe : Option P.K) : Prop :=
  FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryFirstProjectiveContraction table probe)) ∧
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleProjectiveContraction table probe)) ∧
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastProjectiveContraction table probe))

/-- The determinant-zero case for a projective first-port probe. -/
def CaiFuTernaryFirstProjectiveDetZero
    (table : (Fin 3 → Fin 2) → K)
    (probe : Option K) : Prop :=
  let contraction := caiFuTernaryFirstProjectiveContraction table probe
  contraction ![0, 0] * contraction ![1, 1] -
    contraction ![0, 1] * contraction ![1, 0] = 0

/-- At a finite weight the first projective determinant vanishes exactly when the first determinant
    does. -/
@[simp] theorem caiFuTernaryFirstProjectiveDetZero_some_iff
    (table : (Fin 3 → Fin 2) → K) (weight : K) :
    CaiFuTernaryFirstProjectiveDetZero table (some weight) ↔
      caiFuTernaryFirstDet table weight = 0 := Iff.rfl

/-- At infinity the first projective determinant vanishes exactly when the infinite contraction is
    degenerate. -/
@[simp] theorem caiFuTernaryFirstProjectiveDetZero_none_iff
    (table : (Fin 3 → Fin 2) → K) :
    CaiFuTernaryFirstProjectiveDetZero table none ↔
      caiFuTernaryFirstInfiniteContraction table ![0, 0] *
          caiFuTernaryFirstInfiniteContraction table ![1, 1] -
        caiFuTernaryFirstInfiniteContraction table ![0, 1] *
          caiFuTernaryFirstInfiniteContraction table ![1, 0] = 0 := Iff.rfl

/-- The finite-weight form of the three physical product-type
contraction premises. -/
def CaiFuTernaryFiniteProducts
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) : Prop :=
  FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuFirstUnaryContraction table weight)) ∧
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table weight)) ∧
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastContraction P table weight))

/-- At a finite weight the projective product condition is the finite product condition. -/
@[simp] theorem caiFuTernaryProjectiveProducts_some_iff
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) :
    CaiFuTernaryProjectiveProducts P table (some weight) ↔
      CaiFuTernaryFiniteProducts P table weight := Iff.rfl

/-- D means both diagonal entries of the first-port contraction
vanish. -/
def CaiFuTernaryFirstProjectiveD
    (table : (Fin 3 → Fin 2) → K)
    (probe : Option K) : Prop :=
  let contraction := caiFuTernaryFirstProjectiveContraction table probe
  contraction ![0, 0] = 0 ∧ contraction ![1, 1] = 0

/-- E means both off-diagonal entries vanish. -/
def CaiFuTernaryFirstProjectiveE
    (table : (Fin 3 → Fin 2) → K)
    (probe : Option K) : Prop :=
  let contraction := caiFuTernaryFirstProjectiveContraction table probe
  contraction ![0, 1] = 0 ∧ contraction ![1, 0] = 0

/-- The projective first-port binary contraction has exactly the
same exhaustive determinant/D/E product-type classification. -/
theorem caiFuTernaryFirstProjective_productCases
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (probe : Option P.K)
    (hproduct : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryFirstProjectiveContraction table probe))) :
    CaiFuTernaryFirstProjectiveDetZero table probe ∨
      CaiFuTernaryFirstProjectiveD table probe ∨
      CaiFuTernaryFirstProjectiveE table probe := by
  rcases (caiFuBinaryOneTable_productType_iff_entrywise
      P (caiFuTernaryFirstProjectiveContraction table probe)).mp
      hproduct with hdet | hE | hD
  · exact Or.inl (sub_eq_zero.mpr hdet)
  · exact Or.inr (Or.inr hE)
  · exact Or.inr (Or.inl hD)

/-- Five distinct projective unary probes contain a finite probe
with nonzero normalized weight. At most one probe can be infinity
and at most one can be `[1,0]`. -/
theorem caiFuFiveProjective_hasNonzeroFinite
    (probe : Fin 5 → Option K)
    (hinjective : Function.Injective probe) :
    ∃ index : Fin 5, ∃ weight : K,
      probe index = some weight ∧ weight ≠ 0 := by
  by_contra hnone
  have hrestricted (index : Fin 5) :
      probe index = none ∨ probe index = some 0 := by
    cases hprobe : probe index with
    | none => exact Or.inl rfl
    | some weight =>
        by_cases hweight : weight = 0
        · subst weight
          exact Or.inr rfl
        · exfalso
          apply hnone
          exact ⟨index, weight, hprobe, hweight⟩
  have h01 : probe 0 ≠ probe 1 :=
    fun h => (by decide : (0 : Fin 5) ≠ 1) (hinjective h)
  have h02 : probe 0 ≠ probe 2 :=
    fun h => (by decide : (0 : Fin 5) ≠ 2) (hinjective h)
  have h12 : probe 1 ≠ probe 2 :=
    fun h => (by decide : (1 : Fin 5) ≠ 2) (hinjective h)
  rcases hrestricted 0 with h0 | h0 <;>
    rcases hrestricted 1 with h1 | h1 <;>
    rcases hrestricted 2 with h2 | h2 <;>
    simp_all

/-- A pair of distinct projective first-port D probes closes the
ternary product-type case. The supplied nonzero finite middle
probe can be one of the pair or a third probe. -/
theorem caiFuTernary_projectiveD_pair_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (probeA probeB : Option P.K)
    (hdistinct : probeA ≠ probeB)
    (hDA : CaiFuTernaryFirstProjectiveD table probeA)
    (hDB : CaiFuTernaryFirstProjectiveD table probeB)
    (hmiddleA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleProjectiveContraction table probeA)))
    (hmiddleB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleProjectiveContraction table probeB)))
    (anchorWeight : P.K) (hanchorWeight : anchorWeight ≠ 0)
    (hmiddleAnchor : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleProjectiveContraction table
          (some anchorWeight)))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  cases hA : probeA with
  | none =>
      subst probeA
      cases hB : probeB with
      | none =>
          subst probeB
          exact False.elim (hdistinct rfl)
      | some b =>
          subst probeB
          have hfinite : CaiFuTernaryFirstD P table b := by
            simpa [CaiFuTernaryFirstProjectiveD,
              caiFuTernaryFirstProjectiveContraction,
              CaiFuTernaryFirstD] using hDB
          have hinfinite : CaiFuTernaryFirstInfiniteD P table := by
            simpa [CaiFuTernaryFirstProjectiveD,
              caiFuTernaryFirstProjectiveContraction,
              CaiFuTernaryFirstInfiniteD] using hDA
          have hmiddle : FixedLanguageProductType P
              (caiFuOneTableLanguage
                (caiFuTernaryMiddleContraction P table anchorWeight)) := by
            simpa only [caiFuTernaryMiddleProjectiveContraction_some] using hmiddleAnchor
          exact caiFuTernaryFirstD_finiteInfinite_productType
            P table b anchorWeight hanchorWeight
            hfinite hinfinite hmiddle
  | some a =>
      subst probeA
      cases hB : probeB with
      | none =>
          subst probeB
          have hfinite : CaiFuTernaryFirstD P table a := by
            simpa [CaiFuTernaryFirstProjectiveD,
              caiFuTernaryFirstProjectiveContraction,
              CaiFuTernaryFirstD] using hDA
          have hinfinite : CaiFuTernaryFirstInfiniteD P table := by
            simpa [CaiFuTernaryFirstProjectiveD,
              caiFuTernaryFirstProjectiveContraction,
              CaiFuTernaryFirstInfiniteD] using hDB
          have hmiddle : FixedLanguageProductType P
              (caiFuOneTableLanguage
                (caiFuTernaryMiddleContraction P table anchorWeight)) := by
            simpa only [caiFuTernaryMiddleProjectiveContraction_some] using hmiddleAnchor
          exact caiFuTernaryFirstD_finiteInfinite_productType
            P table a anchorWeight hanchorWeight
            hfinite hinfinite hmiddle
      | some b =>
          subst probeB
          have hab : a ≠ b := by
            intro heq
            exact hdistinct (by simp [heq])
          have hfiniteA : CaiFuTernaryFirstD P table a := by
            simpa [CaiFuTernaryFirstProjectiveD,
              caiFuTernaryFirstProjectiveContraction,
              CaiFuTernaryFirstD] using hDA
          have hfiniteB : CaiFuTernaryFirstD P table b := by
            simpa [CaiFuTernaryFirstProjectiveD,
              caiFuTernaryFirstProjectiveContraction,
              CaiFuTernaryFirstD] using hDB
          have hmiddleA' : FixedLanguageProductType P
              (caiFuOneTableLanguage
                (caiFuTernaryMiddleContraction P table a)) := by
            simpa only [caiFuTernaryMiddleProjectiveContraction_some] using hmiddleA
          have hmiddleB' : FixedLanguageProductType P
              (caiFuOneTableLanguage
                (caiFuTernaryMiddleContraction P table b)) := by
            simpa only [caiFuTernaryMiddleProjectiveContraction_some] using hmiddleB
          exact caiFuTernaryFirstD_twoWeights_productType
            P table a b hab hfiniteA hfiniteB
            hmiddleA' hmiddleB'

/-- The symmetric projective E-pair closure. -/
theorem caiFuTernary_projectiveE_pair_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (probeA probeB : Option P.K)
    (hdistinct : probeA ≠ probeB)
    (hEA : CaiFuTernaryFirstProjectiveE table probeA)
    (hEB : CaiFuTernaryFirstProjectiveE table probeB)
    (hmiddleA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleProjectiveContraction table probeA)))
    (hmiddleB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleProjectiveContraction table probeB)))
    (anchorWeight : P.K) (hanchorWeight : anchorWeight ≠ 0)
    (hmiddleAnchor : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleProjectiveContraction table
          (some anchorWeight)))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  cases hA : probeA with
  | none =>
      subst probeA
      cases hB : probeB with
      | none =>
          subst probeB
          exact False.elim (hdistinct rfl)
      | some b =>
          subst probeB
          have hfinite : CaiFuTernaryFirstE P table b := by
            simpa [CaiFuTernaryFirstProjectiveE,
              caiFuTernaryFirstProjectiveContraction,
              CaiFuTernaryFirstE] using hEB
          have hinfinite : CaiFuTernaryFirstInfiniteE P table := by
            simpa [CaiFuTernaryFirstProjectiveE,
              caiFuTernaryFirstProjectiveContraction,
              CaiFuTernaryFirstInfiniteE] using hEA
          have hmiddle : FixedLanguageProductType P
              (caiFuOneTableLanguage
                (caiFuTernaryMiddleContraction P table anchorWeight)) := by
            simpa only [caiFuTernaryMiddleProjectiveContraction_some] using hmiddleAnchor
          exact caiFuTernaryFirstE_finiteInfinite_productType
            P table b anchorWeight hanchorWeight
            hfinite hinfinite hmiddle
  | some a =>
      subst probeA
      cases hB : probeB with
      | none =>
          subst probeB
          have hfinite : CaiFuTernaryFirstE P table a := by
            simpa [CaiFuTernaryFirstProjectiveE,
              caiFuTernaryFirstProjectiveContraction,
              CaiFuTernaryFirstE] using hEA
          have hinfinite : CaiFuTernaryFirstInfiniteE P table := by
            simpa [CaiFuTernaryFirstProjectiveE,
              caiFuTernaryFirstProjectiveContraction,
              CaiFuTernaryFirstInfiniteE] using hEB
          have hmiddle : FixedLanguageProductType P
              (caiFuOneTableLanguage
                (caiFuTernaryMiddleContraction P table anchorWeight)) := by
            simpa only [caiFuTernaryMiddleProjectiveContraction_some] using hmiddleAnchor
          exact caiFuTernaryFirstE_finiteInfinite_productType
            P table a anchorWeight hanchorWeight
            hfinite hinfinite hmiddle
      | some b =>
          subst probeB
          have hab : a ≠ b := by
            intro heq
            exact hdistinct (by simp [heq])
          have hfiniteA : CaiFuTernaryFirstE P table a := by
            simpa [CaiFuTernaryFirstProjectiveE,
              caiFuTernaryFirstProjectiveContraction,
              CaiFuTernaryFirstE] using hEA
          have hfiniteB : CaiFuTernaryFirstE P table b := by
            simpa [CaiFuTernaryFirstProjectiveE,
              caiFuTernaryFirstProjectiveContraction,
              CaiFuTernaryFirstE] using hEB
          have hmiddleA' : FixedLanguageProductType P
              (caiFuOneTableLanguage
                (caiFuTernaryMiddleContraction P table a)) := by
            simpa only [caiFuTernaryMiddleProjectiveContraction_some] using hmiddleA
          have hmiddleB' : FixedLanguageProductType P
              (caiFuOneTableLanguage
                (caiFuTernaryMiddleContraction P table b)) := by
            simpa only [caiFuTernaryMiddleProjectiveContraction_some] using hmiddleB
          exact caiFuTernaryFirstE_twoWeights_productType
            P table a b hab hfiniteA hfiniteB
            hmiddleA' hmiddleB'

/-- Three distinct determinant-zero projective probes force the
whole ternary table into product type. At most one probe is the
point at infinity; the other two supply the finite contractions
used by the checked rank-one pencil closure. -/
theorem caiFuTernary_projectiveDet_triple_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (probeA probeB probeC : Option P.K)
    (hAB : probeA ≠ probeB)
    (hAC : probeA ≠ probeC)
    (hBC : probeB ≠ probeC)
    (hdetA : CaiFuTernaryFirstProjectiveDetZero table probeA)
    (hdetB : CaiFuTernaryFirstProjectiveDetZero table probeB)
    (hdetC : CaiFuTernaryFirstProjectiveDetZero table probeC)
    (hproductsA : CaiFuTernaryProjectiveProducts P table probeA)
    (hproductsB : CaiFuTernaryProjectiveProducts P table probeB)
    (hproductsC : CaiFuTernaryProjectiveProducts P table probeC) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  cases hpA : probeA with
  | none =>
      subst probeA
      cases hpB : probeB with
      | none =>
          subst probeB
          exact False.elim (hAB rfl)
      | some b =>
          subst probeB
          cases hpC : probeC with
          | none =>
              subst probeC
              exact False.elim (hAC rfl)
          | some c =>
              subst probeC
              have hbc : b ≠ c := by
                intro heq
                exact hBC (by simp [heq])
              have hfiniteB : CaiFuTernaryFiniteProducts P table b := by
                simpa only [caiFuTernaryProjectiveProducts_some_iff]
                  using hproductsB
              have hfiniteC : CaiFuTernaryFiniteProducts P table c := by
                simpa only [caiFuTernaryProjectiveProducts_some_iff]
                  using hproductsC
              have hdetB' : caiFuTernaryFirstDet table b = 0 := by
                simpa only [caiFuTernaryFirstProjectiveDetZero_some_iff]
                  using hdetB
              have hdetC' : caiFuTernaryFirstDet table c = 0 := by
                simpa only [caiFuTernaryFirstProjectiveDetZero_some_iff]
                  using hdetC
              have hdetInf :
                  caiFuTernaryFirstInfiniteContraction table ![0, 0] *
                      caiFuTernaryFirstInfiniteContraction table ![1, 1] -
                    caiFuTernaryFirstInfiniteContraction table ![0, 1] *
                      caiFuTernaryFirstInfiniteContraction table ![1, 0] = 0 := by
                simpa only [caiFuTernaryFirstProjectiveDetZero_none_iff]
                  using hdetA
              exact caiFuTernaryFirstDet_twoFinite_oneInfinite_productType
                P table b c hbc hdetB' hdetC' hdetInf
                hfiniteB.1 hfiniteC.1
                hfiniteB.2.2 hfiniteC.2.2
                hfiniteB.2.1 hfiniteC.2.1
  | some a =>
      subst probeA
      cases hpB : probeB with
      | none =>
          subst probeB
          cases hpC : probeC with
          | none =>
              subst probeC
              exact False.elim (hBC rfl)
          | some c =>
              subst probeC
              have hac : a ≠ c := by
                intro heq
                exact hAC (by simp [heq])
              have hfiniteA : CaiFuTernaryFiniteProducts P table a := by
                simpa only [caiFuTernaryProjectiveProducts_some_iff]
                  using hproductsA
              have hfiniteC : CaiFuTernaryFiniteProducts P table c := by
                simpa only [caiFuTernaryProjectiveProducts_some_iff]
                  using hproductsC
              have hdetA' : caiFuTernaryFirstDet table a = 0 := by
                simpa only [caiFuTernaryFirstProjectiveDetZero_some_iff]
                  using hdetA
              have hdetC' : caiFuTernaryFirstDet table c = 0 := by
                simpa only [caiFuTernaryFirstProjectiveDetZero_some_iff]
                  using hdetC
              have hdetInf :
                  caiFuTernaryFirstInfiniteContraction table ![0, 0] *
                      caiFuTernaryFirstInfiniteContraction table ![1, 1] -
                    caiFuTernaryFirstInfiniteContraction table ![0, 1] *
                      caiFuTernaryFirstInfiniteContraction table ![1, 0] = 0 := by
                simpa only [caiFuTernaryFirstProjectiveDetZero_none_iff]
                  using hdetB
              exact caiFuTernaryFirstDet_twoFinite_oneInfinite_productType
                P table a c hac hdetA' hdetC' hdetInf
                hfiniteA.1 hfiniteC.1
                hfiniteA.2.2 hfiniteC.2.2
                hfiniteA.2.1 hfiniteC.2.1
      | some b =>
          subst probeB
          cases hpC : probeC with
          | none =>
              subst probeC
              have hab : a ≠ b := by
                intro heq
                exact hAB (by simp [heq])
              have hfiniteA : CaiFuTernaryFiniteProducts P table a := by
                simpa only [caiFuTernaryProjectiveProducts_some_iff]
                  using hproductsA
              have hfiniteB : CaiFuTernaryFiniteProducts P table b := by
                simpa only [caiFuTernaryProjectiveProducts_some_iff]
                  using hproductsB
              have hdetA' : caiFuTernaryFirstDet table a = 0 := by
                simpa only [caiFuTernaryFirstProjectiveDetZero_some_iff]
                  using hdetA
              have hdetB' : caiFuTernaryFirstDet table b = 0 := by
                simpa only [caiFuTernaryFirstProjectiveDetZero_some_iff]
                  using hdetB
              have hdetInf :
                  caiFuTernaryFirstInfiniteContraction table ![0, 0] *
                      caiFuTernaryFirstInfiniteContraction table ![1, 1] -
                    caiFuTernaryFirstInfiniteContraction table ![0, 1] *
                      caiFuTernaryFirstInfiniteContraction table ![1, 0] = 0 := by
                simpa only [caiFuTernaryFirstProjectiveDetZero_none_iff]
                  using hdetC
              exact caiFuTernaryFirstDet_twoFinite_oneInfinite_productType
                P table a b hab hdetA' hdetB' hdetInf
                hfiniteA.1 hfiniteB.1
                hfiniteA.2.2 hfiniteB.2.2
                hfiniteA.2.1 hfiniteB.2.1
          | some c =>
              subst probeC
              have hab : a ≠ b := by
                intro heq
                exact hAB (by simp [heq])
              have hac : a ≠ c := by
                intro heq
                exact hAC (by simp [heq])
              have hbc : b ≠ c := by
                intro heq
                exact hBC (by simp [heq])
              have hfiniteA : CaiFuTernaryFiniteProducts P table a := by
                simpa only [caiFuTernaryProjectiveProducts_some_iff]
                  using hproductsA
              have hfiniteB : CaiFuTernaryFiniteProducts P table b := by
                simpa only [caiFuTernaryProjectiveProducts_some_iff]
                  using hproductsB
              have hdetA' : caiFuTernaryFirstDet table a = 0 := by
                simpa only [caiFuTernaryFirstProjectiveDetZero_some_iff]
                  using hdetA
              have hdetB' : caiFuTernaryFirstDet table b = 0 := by
                simpa only [caiFuTernaryFirstProjectiveDetZero_some_iff]
                  using hdetB
              have hdetC' : caiFuTernaryFirstDet table c = 0 := by
                simpa only [caiFuTernaryFirstProjectiveDetZero_some_iff]
                  using hdetC
              exact caiFuTernaryFirstDet_threeWeights_productType
                P table a b c hab hac hbc
                hdetA' hdetB' hdetC'
                hfiniteA.1 hfiniteB.1
                hfiniteA.2.2 hfiniteB.2.2
                hfiniteA.2.1 hfiniteB.2.1

/-- Cai–Fu Lemma 7.4 for five pairwise distinct projective
Boolean unary probes. Every contraction at all three physical
ports is product type. The cases with `[0,1]` are reduced to the
checked finite/infinite D, E, and determinant branches; the
nonzero finite middle probe needed by D/E follows from five-way
injectivity. -/
theorem caiFuTernary_fiveProjectiveProbes_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (probe : Fin 5 → Option P.K)
    (hinjective : Function.Injective probe)
    (hproducts : ∀ index : Fin 5,
      CaiFuTernaryProjectiveProducts P table (probe index)) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  have hbranch (index : Fin 5) :
      CaiFuTernaryFirstProjectiveDetZero table (probe index) ∨
        CaiFuTernaryFirstProjectiveD table (probe index) ∨
        CaiFuTernaryFirstProjectiveE table (probe index) :=
    caiFuTernaryFirstProjective_productCases
      P table (probe index) (hproducts index).1
  have hchoice (index : Fin 5) :
      ∃ tag : Fin 3,
        (tag = 0 →
          CaiFuTernaryFirstProjectiveD table (probe index)) ∧
        (tag = 1 →
          CaiFuTernaryFirstProjectiveE table (probe index)) ∧
        (tag = 2 →
          CaiFuTernaryFirstProjectiveDetZero table (probe index)) := by
    rcases hbranch index with hdet | hD | hE
    · refine ⟨2, ?_⟩
      simp [hdet]
    · refine ⟨0, ?_⟩
      simp [hD]
    · refine ⟨1, ?_⟩
      simp [hE]
  let colour : Fin 5 → Fin 3 :=
    fun index => Classical.choose (hchoice index)
  have hcolour (index : Fin 5) :
      (colour index = 0 →
        CaiFuTernaryFirstProjectiveD table (probe index)) ∧
      (colour index = 1 →
        CaiFuTernaryFirstProjectiveE table (probe index)) ∧
      (colour index = 2 →
        CaiFuTernaryFirstProjectiveDetZero table (probe index)) :=
    Classical.choose_spec (hchoice index)
  obtain ⟨anchor, anchorWeight, hanchor, hanchorWeight⟩ :=
    caiFuFiveProjective_hasNonzeroFinite probe hinjective
  have hmiddleAnchor : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleProjectiveContraction table
          (some anchorWeight))) := by
    rw [← hanchor]
    exact (hproducts anchor).2.1
  rcases caiFuFiveThreeColour_pigeonhole colour with
    ⟨i, j, hij, hi, hj⟩ |
      ⟨i, j, hij, hi, hj⟩ |
      ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩
  · have hpij : probe i ≠ probe j :=
      fun h => hij (hinjective h)
    exact caiFuTernary_projectiveD_pair_productType
      P table (probe i) (probe j) hpij
      ((hcolour i).1 hi) ((hcolour j).1 hj)
      (hproducts i).2.1 (hproducts j).2.1
      anchorWeight hanchorWeight hmiddleAnchor
  · have hpij : probe i ≠ probe j :=
      fun h => hij (hinjective h)
    exact caiFuTernary_projectiveE_pair_productType
      P table (probe i) (probe j) hpij
      ((hcolour i).2.1 hi) ((hcolour j).2.1 hj)
      (hproducts i).2.1 (hproducts j).2.1
      anchorWeight hanchorWeight hmiddleAnchor
  · have hpij : probe i ≠ probe j :=
      fun h => hij (hinjective h)
    have hpik : probe i ≠ probe k :=
      fun h => hik (hinjective h)
    have hpjk : probe j ≠ probe k :=
      fun h => hjk (hinjective h)
    exact caiFuTernary_projectiveDet_triple_productType
      P table (probe i) (probe j) (probe k)
      hpij hpik hpjk
      ((hcolour i).2.2 hi)
      ((hcolour j).2.2 hj)
      ((hcolour k).2.2 hk)
      (hproducts i) (hproducts j) (hproducts k)

end SymPlGH.Bridge
