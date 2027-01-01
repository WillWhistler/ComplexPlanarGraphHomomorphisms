module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeTriangleEForm

/-!
# First-bit flip in the second triangle case of Cai–Fu Lemma 7.7

The remaining three-probe triangle has an E condition at the first
port and D conditions at the middle and last ports. Flipping the
first Boolean bit turns the latter into E conditions. This file
checks that spin flip against the official product-type factors
before transporting the normalized determinant roots.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open scoped Classical BigOperators

set_option maxRecDepth 8192

/-- Boolean bit complement. -/
def caiFuBitFlip (bit : Fin 2) : Fin 2 :=
  if bit = 0 then 1 else 0

/-- Complement the first coordinate of an ordered ternary
assignment, preserving the cyclic order of physical ports. -/
def caiFuTernaryFlipFirstAssignment
    (bits : Fin 3 → Fin 2) : Fin 3 → Fin 2 :=
  fun port =>
    if port = 0 then caiFuBitFlip (bits port)
    else bits port

/-- Flip the first bit of an ordered ternary table. -/
def caiFuTernaryFlipFirst
    {K : Type} [Field K]
    (table : (Fin 3 → Fin 2) → K) :
    (Fin 3 → Fin 2) → K :=
  fun bits => table (caiFuTernaryFlipFirstAssignment bits)

/-- Flipping a bit twice returns it. -/
theorem caiFuBitFlip_involutive
    (bit : Fin 2) :
    caiFuBitFlip (caiFuBitFlip bit) = bit := by
  fin_cases bit <;> rfl

/-- Flipping the first bit of an assignment twice returns it. -/
theorem caiFuTernaryFlipFirstAssignment_involutive
    (bits : Fin 3 → Fin 2) :
    caiFuTernaryFlipFirstAssignment
      (caiFuTernaryFlipFirstAssignment bits) = bits := by
  funext port
  fin_cases port
  · exact caiFuBitFlip_involutive (bits 0)
  · rfl
  · rfl

/-- Flipping the first input of a ternary table twice returns it. -/
theorem caiFuTernaryFlipFirst_involutive
    {K : Type} [Field K]
    (table : (Fin 3 → Fin 2) → K) :
    caiFuTernaryFlipFirst
      (caiFuTernaryFlipFirst table) = table := by
  funext bits
  simp only [caiFuTernaryFlipFirst,
    caiFuTernaryFlipFirstAssignment_involutive]

/-- Flipping the first bit of `bit :: bits` flips `bit`. -/
theorem caiFuTernaryFlipFirstAssignment_cons
    (bit : Fin 2) (bits : Fin 2 → Fin 2) :
    caiFuTernaryFlipFirstAssignment (Fin.cons bit bits) =
      Fin.cons (caiFuBitFlip bit) bits := by
  funext port
  fin_cases port <;> rfl

/-- Flipping the first bit of a ternary assignment `(a, b, c)` gives `(flip a, b, c)`. -/
theorem caiFuTernaryFlipFirstAssignment_vec
    (a b c : Fin 2) :
    caiFuTernaryFlipFirstAssignment ![a, b, c] =
      ![caiFuBitFlip a, b, c] := by
  funext port
  fin_cases port <;> rfl

/-- Toggle a parity relation precisely when one of its two
endpoints is the first physical port. -/
def caiFuTernaryFlipFirstRelation
    (relation : BooleanPortParity 3) :
    BooleanPortParity 3 where
  left := relation.left
  right := relation.right
  unequal := Bool.xor relation.unequal
    (Bool.xor (decide (relation.left = 0))
      (decide (relation.right = 0)))

/-- The toggled relation on the new assignment is the original
relation on the first-bit-flipped assignment, including self
relations. -/
theorem caiFuTernaryFlipFirstRelation_holds :
    ∀ (relation : BooleanPortParity 3)
      (bits : Fin 3 → Fin 2),
      (caiFuTernaryFlipFirstRelation relation).Holds bits ↔
        relation.Holds
          (caiFuTernaryFlipFirstAssignment bits) := by
  intro relation bits
  rcases relation with ⟨left, right, unequal⟩
  generalize hb0 : bits 0 = b0
  generalize hb1 : bits 1 = b1
  generalize hb2 : bits 2 = b2
  fin_cases left <;> fin_cases right <;>
    fin_cases unequal <;>
    fin_cases b0 <;> fin_cases b1 <;>
    fin_cases b2 <;>
    simp [caiFuTernaryFlipFirstRelation,
      caiFuTernaryFlipFirstAssignment,
      caiFuBitFlip, BooleanPortParity.Holds,
      hb0, hb1, hb2]

/-- First-bit flip preserves official product type by permuting
the first unary factor and toggling incident parity relations. -/
theorem caiFuTernaryFlipFirst_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hproduct : FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryFlipFirst table)) := by
  obtain ⟨scalar, unary, relations, hfactor⟩ :=
    (caiFuOneTable_productType_iff_signature P table).mp
      hproduct
  apply (caiFuOneTable_productType_iff_signature P
    (caiFuTernaryFlipFirst table)).2
  refine ⟨scalar,
    (fun port bit =>
      if port = 0 then unary port (caiFuBitFlip bit)
      else unary port bit),
    relations.map caiFuTernaryFlipFirstRelation, ?_⟩
  intro bits
  have hprod :
      (∏ port : Fin 3,
        unary port
          (caiFuTernaryFlipFirstAssignment bits port)) =
        ∏ port : Fin 3,
          (if port = 0 then
            unary port (caiFuBitFlip (bits port))
          else unary port (bits port)) := by
    apply Finset.prod_congr rfl
    intro port _
    by_cases hp : port = 0 <;>
      simp [caiFuTernaryFlipFirstAssignment, hp]
  have hrels :
      (∀ relation ∈
        relations.map caiFuTernaryFlipFirstRelation,
        relation.Holds bits) ↔
      (∀ relation ∈ relations,
        relation.Holds
          (caiFuTernaryFlipFirstAssignment bits)) := by
    constructor
    · intro h relation hmem
      have hmapped :
          caiFuTernaryFlipFirstRelation relation ∈
            relations.map caiFuTernaryFlipFirstRelation :=
        List.mem_map_of_mem hmem
      exact (caiFuTernaryFlipFirstRelation_holds
        relation bits).mp (h _ hmapped)
    · intro h relation hmem
      obtain ⟨original, horiginal, rfl⟩ :=
        List.mem_map.mp hmem
      exact (caiFuTernaryFlipFirstRelation_holds
        original bits).mpr (h original horiginal)
  change table (caiFuTernaryFlipFirstAssignment bits) =
    scalar *
      (∏ port : Fin 3,
        (if port = 0 then
          unary port (caiFuBitFlip (bits port))
        else unary port (bits port))) *
      (if ∀ relation ∈
        relations.map caiFuTernaryFlipFirstRelation,
        relation.Holds bits then 1 else 0)
  simpa only [hprod, hrels] using
    hfactor (caiFuTernaryFlipFirstAssignment bits)

/-- Product type is preserved and reflected by first-bit flip. -/
theorem caiFuTernaryFlipFirst_productType_iff
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) :
    FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryFlipFirst table)) ↔
      FixedLanguageProductType P
        (caiFuOneTableLanguage table) := by
  constructor
  · intro h
    have hback := caiFuTernaryFlipFirst_productType
      P (caiFuTernaryFlipFirst table) h
    rwa [caiFuTernaryFlipFirst_involutive] at hback
  · exact caiFuTernaryFlipFirst_productType P table

/-- Flipping the first spin swaps the two first-port sections. -/
theorem caiFuTernaryFlipFirst_firstContraction
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) (bits : Fin 2 → Fin 2) :
    caiFuFirstUnaryContraction
        (caiFuTernaryFlipFirst table) weight bits =
      table (Fin.cons 1 bits) +
        weight * table (Fin.cons 0 bits) := by
  simp [caiFuFirstUnaryContraction,
    caiFuTernaryFlipFirst,
    caiFuTernaryFlipFirstAssignment_cons,
    caiFuBitFlip]

/-- A nonzero first weight inverts under the first-spin flip,
and the binary contraction changes by exactly its inverse. -/
theorem caiFuTernaryFlipFirst_firstContraction_inv
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) (hweight : weight ≠ 0)
    (bits : Fin 2 → Fin 2) :
    caiFuFirstUnaryContraction
        (caiFuTernaryFlipFirst table) weight⁻¹ bits =
      weight⁻¹ *
        caiFuFirstUnaryContraction table weight bits := by
  rw [caiFuTernaryFlipFirst_firstContraction]
  simp only [caiFuFirstUnaryContraction]
  field_simp [hweight]
  ring

/-- The first-port E condition survives with reciprocal weight. -/
theorem caiFuTernaryFlipFirst_firstE_inv
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) (hweight : weight ≠ 0)
    (hE : CaiFuTernaryFirstE P table weight) :
    CaiFuTernaryFirstE P
      (caiFuTernaryFlipFirst table) weight⁻¹ := by
  constructor
  · rw [caiFuTernaryFlipFirst_firstContraction_inv
      P table weight hweight]
    simp [hE.1]
  · rw [caiFuTernaryFlipFirst_firstContraction_inv
      P table weight hweight]
    simp [hE.2]

/-- A first-spin flip interchanges diagonal and antidiagonal
zeros in the middle-port contraction. -/
theorem caiFuTernaryFlipFirst_middleD_to_E
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K)
    (hD : CaiFuTernaryMiddleD P table weight) :
    CaiFuTernaryMiddleE P
      (caiFuTernaryFlipFirst table) weight := by
  rcases hD with ⟨h00, h11⟩
  constructor
  · simpa [CaiFuTernaryMiddleE,
      CaiFuTernaryMiddleD,
      caiFuTernaryMiddleContraction,
      caiFuTernaryFlipFirst,
      caiFuTernaryFlipFirstAssignment_vec,
      caiFuBitFlip] using h11
  · simpa [CaiFuTernaryMiddleE,
      CaiFuTernaryMiddleD,
      caiFuTernaryMiddleContraction,
      caiFuTernaryFlipFirst,
      caiFuTernaryFlipFirstAssignment_vec,
      caiFuBitFlip] using h00

/-- The same diagonal-to-antidiagonal transport at the last port. -/
theorem caiFuTernaryFlipFirst_lastD_to_E
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K)
    (hD : CaiFuTernaryLastD P table weight) :
    CaiFuTernaryLastE P
      (caiFuTernaryFlipFirst table) weight := by
  rcases hD with ⟨h00, h11⟩
  constructor
  · simpa [CaiFuTernaryLastE,
      CaiFuTernaryLastD,
      caiFuTernaryLastContraction,
      caiFuTernaryFlipFirst,
      caiFuTernaryFlipFirstAssignment_vec,
      caiFuBitFlip] using h11
  · simpa [CaiFuTernaryLastE,
      CaiFuTernaryLastD,
      caiFuTernaryLastContraction,
      caiFuTernaryFlipFirst,
      caiFuTernaryFlipFirstAssignment_vec,
      caiFuBitFlip] using h00

/-- The first contraction determinant has degree two in the
normalizing scalar. -/
theorem caiFuTernaryFlipFirst_firstDet_inv
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) (hweight : weight ≠ 0) :
    caiFuTernaryFirstDet
        (caiFuTernaryFlipFirst table) weight⁻¹ =
      weight⁻¹ ^ 2 *
        caiFuTernaryFirstDet table weight := by
  simp only [caiFuTernaryFirstDet,
    caiFuTernaryFlipFirst_firstContraction_inv
      P table weight hweight]
  ring

/-- The primitive cube root has reciprocal equal to its square. -/
theorem caiFuThreeProbeCubeRoot_inv
    {K : Type} [Field K]
    (omega : K)
    (hpoly : omega ^ 2 + omega + 1 = 0) :
    omega⁻¹ = omega ^ 2 := by
  have hω := caiFuCubeRoot_ne_zero omega hpoly
  have hthree := caiFuCubeRoot_pow_three omega hpoly
  field_simp [hω]
  rw [hthree]

/-- The `{a,b,c}` triangle branch of Lemma 7.7 reduces by an
algebraic first-spin flip to the checked `{b,c,d}` triangle. The
result is an exact table identity; physical gadget realization is a
separate question. -/
theorem caiFuThreeProbe_firstE_middleLastD_exceptional
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega x y z : P.K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hfirstE : CaiFuTernaryFirstE P table x)
    (hmiddleD : CaiFuTernaryMiddleD P table y)
    (hlastD : CaiFuTernaryLastD P table z)
    (hdetOne :
      caiFuTernaryFirstDet table (x * omega) = 0)
    (hdetTwo :
      caiFuTernaryFirstDet table (x * omega ^ 2) = 0) :
    ∃ scalar : P.K,
      scalar ≠ 0 ∧
        table = caiFuTernaryFlipFirst
          (caiFuThreeProbeTriangleNormalForm
            scalar x⁻¹ y z (-2) (-2)) := by
  let flipped := caiFuTernaryFlipFirst table
  have hω := caiFuCubeRoot_ne_zero omega hpoly
  have hnotFlipped :
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage flipped) := by
    intro h
    exact hnot ((caiFuTernaryFlipFirst_productType_iff
      P table).mp h)
  have hfirstFlipped :
      CaiFuTernaryFirstE P flipped x⁻¹ :=
    caiFuTernaryFlipFirst_firstE_inv
      P table x hx hfirstE
  have hmiddleFlipped :
      CaiFuTernaryMiddleE P flipped y :=
    caiFuTernaryFlipFirst_middleD_to_E
      P table y hmiddleD
  have hlastFlipped :
      CaiFuTernaryLastE P flipped z :=
    caiFuTernaryFlipFirst_lastD_to_E
      P table z hlastD
  have hωinv := caiFuThreeProbeCubeRoot_inv omega hpoly
  have hωtwo : (omega ^ 2)⁻¹ = omega := by
    rw [← inv_pow, hωinv]
    have hthree := caiFuCubeRoot_pow_three omega hpoly
    calc
      _ = omega ^ 4 := by ring
      _ = omega ^ 3 * omega := by ring
      _ = omega := by rw [hthree]; ring
  have hbackOne :
      (x * omega ^ 2)⁻¹ = x⁻¹ * omega := by
    rw [mul_inv_rev, hωtwo]
    ring
  have hbackTwo :
      (x * omega)⁻¹ = x⁻¹ * omega ^ 2 := by
    rw [mul_inv_rev, hωinv]
    ring
  have hdetFlippedOne :
      caiFuTernaryFirstDet flipped
        (x⁻¹ * omega) = 0 := by
    have hsource :
        x * omega ^ 2 ≠ 0 :=
      mul_ne_zero hx (pow_ne_zero 2 hω)
    have h := caiFuTernaryFlipFirst_firstDet_inv
      P table (x * omega ^ 2) hsource
    rw [hdetTwo] at h
    simpa only [mul_zero, hbackOne] using h
  have hdetFlippedTwo :
      caiFuTernaryFirstDet flipped
        (x⁻¹ * omega ^ 2) = 0 := by
    have hsource : x * omega ≠ 0 := mul_ne_zero hx hω
    have h := caiFuTernaryFlipFirst_firstDet_inv
      P table (x * omega) hsource
    rw [hdetOne] at h
    simpa only [mul_zero, hbackTwo] using h
  obtain ⟨scalar, hscalar, htable⟩ :=
    caiFuThreeProbe_threeE_twoDets_exceptional
      P flipped omega x⁻¹ y z
      hpoly (inv_ne_zero hx) hy hz
      hnotFlipped hfirstFlipped hmiddleFlipped
      hlastFlipped hdetFlippedOne hdetFlippedTwo
  refine ⟨scalar, hscalar, ?_⟩
  calc
    table = caiFuTernaryFlipFirst flipped :=
      (caiFuTernaryFlipFirst_involutive table).symm
    _ = _ := congrArg caiFuTernaryFlipFirst htable

end SymPlGH.Bridge
