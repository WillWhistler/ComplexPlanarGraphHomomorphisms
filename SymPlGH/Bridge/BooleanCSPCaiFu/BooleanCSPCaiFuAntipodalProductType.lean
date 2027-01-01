module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAntipodalFactorWitness

/-!
# A two-point antipodal table belongs to Cai–Fu product type

The exact anchor-parity factorization is converted to the repository's
published-class interface: one unary factor and a finite list of
ordered equality/disequality constraints between the anchor and each
port. This works for any ordered arity, including zero or singleton
support within the two antipodal patterns.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Interpret one fixed ordered Boolean table as a singleton
weighted language. -/
def caiFuOneTableLanguage
    {K : Type} {n : ℕ}
    (table : (Fin n → Fin 2) → K) :
    SymPlGH.Problem.WeightedLanguage K 2 where
  signatureCount := 1
  arity := fun _ => n
  signature := fun _ => table

/-- On Boolean bits, matching a reference bit at two ports has the
same truth value exactly when their pair parity matches the
reference pair parity. -/
theorem caiFuBooleanPairParity_iff
    (left right referenceLeft referenceRight : Fin 2) :
    (if decide (referenceLeft ≠ referenceRight) then
      left ≠ right else left = right) ↔
    ((left = referenceLeft) ↔
      (right = referenceRight)) := by
  fin_cases left <;> fin_cases right <;>
    fin_cases referenceLeft <;>
    fin_cases referenceRight <;> decide

/-- The ordered parity relation tying a port to the anchor with
the same orientation as one selected antipodal pattern. -/
def caiFuAnchorRelation
    {n : ℕ} (alpha : Fin n → Fin 2)
    (anchor port : Fin n) :
    SymPlGH.Problem.CSP.BooleanPortParity n where
  left := port
  right := anchor
  unequal := decide (alpha port ≠ alpha anchor)

/-- The relation is precisely the local anchor-parity condition in
the exact two-point product formula. -/
theorem caiFuAnchorRelation_holds_iff
    {n : ℕ} (alpha bits : Fin n → Fin 2)
    (anchor port : Fin n) :
    (caiFuAnchorRelation alpha anchor port).Holds bits ↔
      ((bits port = alpha port) ↔
        (bits anchor = alpha anchor)) := by
  simpa [caiFuAnchorRelation,
    SymPlGH.Problem.CSP.BooleanPortParity.Holds] using
    caiFuBooleanPairParity_iff
      (bits port) (bits anchor)
      (alpha port) (alpha anchor)

/-- All parity relations in the finite list hold exactly when the
anchor-parity condition holds at every ordered port. -/
theorem caiFuAnchorRelations_all_iff
    {n : ℕ} (alpha bits : Fin n → Fin 2)
    (anchor : Fin n) :
    (∀ relation ∈
      ((Finset.univ : Finset (Fin n)).toList.map
        (caiFuAnchorRelation alpha anchor)),
        relation.Holds bits) ↔
      ∀ port : Fin n,
        (bits port = alpha port) ↔
          (bits anchor = alpha anchor) := by
  constructor
  · intro hall port
    apply (caiFuAnchorRelation_holds_iff
      alpha bits anchor port).mp
    apply hall
    simp
  · intro hall relation hmem
    obtain ⟨port, _, rfl⟩ := List.mem_map.mp hmem
    exact (caiFuAnchorRelation_holds_iff
      alpha bits anchor port).mpr (hall port)

/-- Every ordered Boolean table supported on two pointwise
antipodal assignments belongs to the checked fixed-language
product-type class. The witness has one anchor unary and literal
equality/disequality factors. -/
theorem caiFuAntipodalTable_fixedLanguageProductType
    (P : SymPlGH.Statement.Presentation 2)
    {n : ℕ}
    (table : (Fin n → Fin 2) → P.K)
    (alpha beta : Fin n → Fin 2)
    (anchor : Fin n)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (hsupport : ∀ bits, table bits ≠ 0 →
      bits = alpha ∨ bits = beta) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  classical
  intro label
  let unary : Fin n → Fin 2 → P.K :=
    fun port colour =>
      if port = anchor then
        if colour = alpha anchor then
          table alpha else table beta
      else 1
  let relations :=
    (Finset.univ : Finset (Fin n)).toList.map
      (caiFuAnchorRelation alpha anchor)
  refine ⟨1, unary, relations, ?_⟩
  intro bits
  have hunary :
      (∏ port : Fin n, unary port (bits port)) =
        if bits anchor = alpha anchor then
          table alpha else table beta := by
    simp [unary]
  have hrelations :
      (∀ relation ∈ relations,
        relation.Holds bits) ↔
      ∀ port : Fin n,
        (bits port = alpha port) ↔
          (bits anchor = alpha anchor) :=
    caiFuAnchorRelations_all_iff
      alpha bits anchor
  have htable :=
    caiFuAntipodalTable_eq_anchorParityProduct
      table alpha beta anchor hantipodal hsupport bits
  have hindicator :
      (∏ port : Fin n,
        if (bits port = alpha port) ↔
            (bits anchor = alpha anchor) then
          (1 : P.K) else 0) =
        if ∀ port : Fin n,
          (bits port = alpha port) ↔
            (bits anchor = alpha anchor) then
          1 else 0 := by
    by_cases hall : ∀ port : Fin n,
        (bits port = alpha port) ↔
          (bits anchor = alpha anchor)
    · rw [ite_eq_left hall]
      apply Finset.prod_eq_one
      intro port _
      exact ite_eq_left (hall port)
    · obtain ⟨port, hbad⟩ :=
        Classical.not_forall.mp hall
      rw [ite_eq_right hall]
      exact Finset.prod_eq_zero
        (Finset.mem_univ port) (ite_eq_right hbad)
  have hite :
      (if ∀ relation ∈ relations,
        relation.Holds bits then (1 : P.K) else 0) =
      (if ∀ port : Fin n,
        (bits port = alpha port) ↔
          (bits anchor = alpha anchor) then
        1 else 0) := by
    by_cases hall : ∀ relation ∈ relations,
        relation.Holds bits
    · have hparity := hrelations.mp hall
      simp only [ite_eq_left hall, ite_eq_left hparity]
    · have hnotParity : ¬ ∀ port : Fin n,
          (bits port = alpha port) ↔
            (bits anchor = alpha anchor) := by
        intro hparity
        exact hall (hrelations.mpr hparity)
      simp only [ite_eq_right hall, ite_eq_right hnotParity]
  change table bits =
    (1 : P.K) *
      (∏ port : Fin n, unary port (bits port)) *
      (if ∀ relation ∈ relations,
        relation.Holds bits then 1 else 0)
  rw [hunary]
  rw [hindicator] at htable
  rw [hite]
  simpa using htable

/-- Reindex a finite physical port table to an ordered `Fin n`
presentation through a supplied port equivalence. -/
def caiFuReindexedTable
    {K Port : Type} {n : ℕ}
    (equiv : Fin n ≃ Port)
    (table : (Port → Fin 2) → K)
    (bits : Fin n → Fin 2) : K :=
  table (fun port => bits (equiv.symm port))

/-- The antipodal product-type witness is invariant under any
ordering of the finite physical ports. -/
theorem caiFuAntipodalTable_reindexedProductType
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} {n : ℕ}
    (equiv : Fin n ≃ Port)
    (table : (Port → Fin 2) → P.K)
    (alpha beta : Port → Fin 2)
    (anchor : Port)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (hsupport : ∀ bits, table bits ≠ 0 →
      bits = alpha ∨ bits = beta) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable equiv table)) := by
  let alphaOrdered : Fin n → Fin 2 :=
    fun port => alpha (equiv port)
  let betaOrdered : Fin n → Fin 2 :=
    fun port => beta (equiv port)
  have horderedAntipodal : ∀ port,
      alphaOrdered port ≠ betaOrdered port := by
    intro port
    exact hantipodal (equiv port)
  have horderedSupport : ∀ bits : Fin n → Fin 2,
      caiFuReindexedTable equiv table bits ≠ 0 →
        bits = alphaOrdered ∨ bits = betaOrdered := by
    intro bits hvalue
    rcases hsupport
      (fun port => bits (equiv.symm port)) hvalue with
      hfirst | hsecond
    · left
      funext port
      have h := congrFun hfirst (equiv port)
      simpa [alphaOrdered] using h
    · right
      funext port
      have h := congrFun hsecond (equiv port)
      simpa [betaOrdered] using h
  exact caiFuAntipodalTable_fixedLanguageProductType
    P (caiFuReindexedTable equiv table)
    alphaOrdered betaOrdered
    (equiv.symm anchor)
    horderedAntipodal horderedSupport

/-- In the diagonal or antidiagonal branch, the entire recovered
component, including its original port, has a checked product-type
witness after any ordering of its finite physical ports. -/
theorem caiFuRecoveredWholeSignature_reindexedProductType
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    {n : ℕ}
    (equiv : Fin n ≃ Option Port)
    (a b : P.K)
    (first second : (Port → Fin 2) → P.K)
    (alpha beta : Port → Fin 2)
    (anchor : Port)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (hfirstSupport : ∀ bits, first bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hsecondSupport : ∀ bits, second bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hbinary :
      (caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          0 1 = 0 ∧
       caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          1 0 = 0) ∨
      (caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          0 0 = 0 ∧
       caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          1 1 = 0)) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable equiv
          (caiFuRecoveredWholeSignature
            a b first second))) := by
  obtain ⟨firstPattern, secondPattern,
    hpatternsAntipodal, hfactor⟩ :=
    caiFuRecoveredWholeSignature_generalizedEqualityWitness
      a b first second alpha beta anchor
      hantipodal hfirstSupport hsecondSupport
      hbinary
  have hsupport : ∀ assignment,
      caiFuRecoveredWholeSignature
        a b first second assignment ≠ 0 →
      assignment = firstPattern ∨
        assignment = secondPattern := by
    intro assignment hvalue
    have heq := hfactor assignment
    by_contra houtside
    have hparity : ¬ ∀ port : Option Port,
        (assignment port = firstPattern port) ↔
          (assignment none = firstPattern none) := by
      intro hall
      exact houtside
        (caiFuAnchorParity_characterizesAntipodes
          firstPattern secondPattern assignment none
          hpatternsAntipodal hall)
    obtain ⟨port, hbad⟩ :=
      Classical.not_forall.mp hparity
    have hproduct :
        (∏ current : Option Port,
          if (assignment current = firstPattern current) ↔
              (assignment none = firstPattern none) then
            (1 : P.K) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ port)
        (ite_eq_right hbad)
    rw [heq, hproduct, mul_zero] at hvalue
    exact hvalue rfl
  exact caiFuAntipodalTable_reindexedProductType
    P equiv (caiFuRecoveredWholeSignature
      a b first second)
    firstPattern secondPattern none
    hpatternsAntipodal hsupport

end SymPlGH.Bridge
