module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageMatchgateClassBridge
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightResources
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPUnaryMatchgateChart
public import SymPlGH.Core.GaussianBorderedRegularRecovery

/-!
# Fixed background matchgate charts for Boolean planar CSP

The fixed copy compiler uses a unary and ternary copy on the left,
and binary equality and an all-one marker on the right. After the
same unnormalized Hadamard basis change as Cai–Fu's `H₂M` class,
these four fixed tables have explicit ordinary bordered-Pfaffian
charts. The language symbols are handled separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Core.CaiFu
open SymPlGH.Algorithm.Pfaffian
open scoped Matrix

variable {F : Type} [Field F]

/-- The canonical three-port even matchgate has unit pair entries. -/
def caiFuCanonicalThreeQuadratic : Matrix (Fin 3) (Fin 3) F :=
  fun i j => if i < j then 1 else if j < i then -1 else 0

/-- The canonical three-mode quadratic form is skew. -/
theorem caiFuCanonicalThreeQuadratic_skew
    (i j : Fin 3) :
    caiFuCanonicalThreeQuadratic (F := F) j i =
      -caiFuCanonicalThreeQuadratic i j := by
  rcases lt_trichotomy i j with hij | heq | hji
  · have hnot : ¬ j < i := not_lt_of_ge (le_of_lt hij)
    simp [caiFuCanonicalThreeQuadratic, hij, hnot]
  · subst j
    simp [caiFuCanonicalThreeQuadratic]
  · have hnot : ¬ i < j := not_lt_of_ge (le_of_lt hji)
    simp [caiFuCanonicalThreeQuadratic, hji, hnot]

private theorem caiFuCanonicalThree_pair [CharZero F]
    (first second : Fin 3) (hfirstSecond : first < second) :
    pfaffian (occupiedQuadratic
      (caiFuCanonicalThreeQuadratic (F := F))
      ({first, second} : Finset (Fin 3))) = 1 := by
  have hne : first ≠ second := ne_of_lt hfirstSecond
  have hcard : ({first, second} : Finset (Fin 3)).card = 2 := by
    simp [hne]
  have horder (i : Fin 2) :
      (({first, second} : Finset (Fin 3)).orderEmbOfFin hcard) i =
        (if i = 0 then first else second) := by
    have hunique := Finset.orderEmbOfFin_unique hcard
      (f := fun j : Fin 2 => if j = 0 then first else second)
      (by intro j; fin_cases j <;> simp)
      (by intro j k hjk; fin_cases j <;> fin_cases k <;>
        simp_all)
    exact congrFun hunique.symm i
  have hzero :
      (({first, second} : Finset (Fin 3)).orderEmbOfFin hcard)
        (0 : Fin 2) = first := by simpa using horder 0
  have hone :
      (({first, second} : Finset (Fin 3)).orderEmbOfFin hcard)
        (1 : Fin 2) = second := by simpa using horder 1
  have hpf := pfaffian_fin_two
    (fun i j : Fin 2 =>
      occupiedQuadratic (caiFuCanonicalThreeQuadratic (F := F))
        ({first, second} : Finset (Fin 3))
        (Fin.cast hcard.symm i) (Fin.cast hcard.symm j))
    (by
      intro i j
      exact occupiedQuadratic_skew _
        caiFuCanonicalThreeQuadratic_skew _
          (Fin.cast hcard.symm i) (Fin.cast hcard.symm j))
  rw [pfaffian_fin_cast hcard] at hpf
  simpa [occupiedQuadratic, hzero, hone,
    caiFuCanonicalThreeQuadratic, hfirstSecond] using hpf

private theorem caiFuCanonicalThree_weight_card
    (bits : Fin 3 → Fin 2) :
    booleanHammingWeight bits =
      (occupiedBooleanPorts bits).card := by
  have hbits : bits = ![bits 0, bits 1, bits 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hbits]
  generalize h0 : bits 0 = x
  generalize h1 : bits 1 = y
  generalize h2 : bits 2 = z
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private theorem caiFuCanonicalThree_even_pfaffian [CharZero F]
    (occupied : Finset (Fin 3))
    (heven : occupied.card % 2 = 0) :
    pfaffian (occupiedQuadratic
      (caiFuCanonicalThreeQuadratic (F := F)) occupied) = 1 := by
  have hle : occupied.card ≤ 3 := by
    simpa using Finset.card_le_card
      (Finset.subset_univ occupied)
  have hcase : occupied.card = 0 ∨ occupied.card = 2 := by omega
  rcases hcase with hempty | htwo
  · have hset : occupied = ∅ := Finset.card_eq_zero.mp hempty
    subst occupied
    have hmatrix : occupiedQuadratic
        (caiFuCanonicalThreeQuadratic (F := F))
        (∅ : Finset (Fin 3)) =
          (0 : Matrix (Fin 0) (Fin 0) F) := by
      ext i
      exact i.elim0
    rw [hmatrix]
    exact pfaffian_fin_zero _
  · obtain ⟨first, second, hne, hset⟩ :=
      Finset.card_eq_two.mp htwo
    subst occupied
    rcases lt_or_gt_of_ne hne with horder | horder
    · exact caiFuCanonicalThree_pair first second horder
    · have hswap :
          ({first, second} : Finset (Fin 3)) =
            {second, first} := by
        ext x
        simp [or_comm]
      rw [hswap]
      exact caiFuCanonicalThree_pair second first horder

/-- The canonical three-port regular chart is twice even parity. -/
theorem caiFuCanonicalThree_evenParity [CharZero F]
    (bits : Fin 3 → Fin 2) :
    borderedGaussianCoefficient (2 : F)
      caiFuCanonicalThreeQuadratic
      (fun (_ : Fin 3) (aux : Fin 0) => aux.elim0)
      (occupiedBooleanPorts bits) =
    2 * (caiFuEvenParitySignature (F := F) 3).table bits := by
  rw [borderedGaussianCoefficient_zeroAux_eq_regular]
  change
    (if (occupiedBooleanPorts bits).card % 2 = 1 then (0 : F)
     else 2 * pfaffian
       (occupiedQuadratic caiFuCanonicalThreeQuadratic
         (occupiedBooleanPorts bits))) =
      2 * (if booleanHammingWeight bits % 2 = 0 then
        (1 : F) else 0)
  rw [caiFuCanonicalThree_weight_card]
  by_cases hodd : (occupiedBooleanPorts bits).card % 2 = 1
  · have hnot : (occupiedBooleanPorts bits).card % 2 ≠ 0 := by omega
    simp [hodd]
  · have heven : (occupiedBooleanPorts bits).card % 2 = 0 := by
      omega
    simp [heven,
      caiFuCanonicalThree_even_pfaffian
        (occupiedBooleanPorts bits) heven]

/-- The left three-copy resource becomes an ordinary regular
matchgate chart after the Cai–Fu Hadamard change. -/
noncomputable def caiFuHadamardThreeCopyChart
    (P : Presentation 2) :
    OrdinaryBorderedMatchgateChart P
      (SymPlGH.Problem.Holographic.leftSignature
        (caiFuHadamardMatrix (F := P.K))
        (caiFuCopySignature (F := P.K) 3)) where
  auxiliaryCount := 0
  scalar := 2
  quadratic := caiFuCanonicalThreeQuadratic
  skew := caiFuCanonicalThreeQuadratic_skew
  linear := fun _ aux => aux.elim0
  coefficients := by
    letI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
    intro bits
    calc
      _ = 2 * (caiFuEvenParitySignature (F := P.K) 3).table
          bits := caiFuHadamard_copy_eq_two_evenParity 3 bits
      _ = borderedGaussianCoefficient 2
          caiFuCanonicalThreeQuadratic
          (fun (_ : Fin 3) (aux : Fin 0) => aux.elim0)
          (occupiedBooleanPorts bits) :=
        (caiFuCanonicalThree_evenParity bits).symm

theorem caiFuHadamardOneCopy_signature
    (P : Presentation 2) :
    SymPlGH.Problem.Holographic.leftSignature
        (caiFuHadamardMatrix (F := P.K))
        (caiFuCopySignature (F := P.K) 1) =
      booleanUnarySignature P
        (fun state => if state = 0 then 2 else 0) := by
  have htable (bits : Fin 1 → Fin 2) :
      (SymPlGH.Problem.Holographic.leftSignature
        (caiFuHadamardMatrix (F := P.K))
        (caiFuCopySignature (F := P.K) 1)).table bits =
      (if bits 0 = 0 then 2 else 0) := by
    calc
      _ = 2 * (caiFuEvenParitySignature (F := P.K) 1).table
          bits := caiFuHadamard_copy_eq_two_evenParity 1 bits
      _ = (if bits 0 = 0 then 2 else 0) := by
        change 2 * (if booleanHammingWeight bits % 2 = 0
          then (1 : P.K) else 0) = _
        have hbits : bits = ![bits 0] := by
          funext i
          fin_cases i
          rfl
        rw [hbits]
        generalize h : bits 0 = state
        fin_cases state <;>
          norm_num [booleanHammingWeight, Fin.sum_univ_one]
  unfold SymPlGH.Problem.Holographic.leftSignature
    booleanUnarySignature caiFuCopySignature
  congr 1
  funext bits
  exact htable bits

/-- The left unary copy seed becomes an even zero-pin chart after
the Hadamard change, with its exact factor of two. -/
noncomputable def caiFuHadamardOneCopyChart
    (P : Presentation 2) :
    OrdinaryBorderedMatchgateChart P
      (SymPlGH.Problem.Holographic.leftSignature
        (caiFuHadamardMatrix (F := P.K))
        (caiFuCopySignature (F := P.K) 1)) := by
  rw [caiFuHadamardOneCopy_signature]
  exact booleanUnaryEvenChart P
    (fun state => if state = 0 then 2 else 0) (by simp)

/-- The right all-one marker becomes a zero-pin chart after the
Hadamard change. -/
noncomputable def caiFuHadamardOneMarkerChart
    (P : Presentation 2) :
    OrdinaryBorderedMatchgateChart P
      (SymPlGH.Problem.Holographic.rightSignature
        (caiFuHadamardMatrix (F := P.K))
        (caiFuRightOneMarkerSignature (F := P.K))) := by
  letI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  rw [caiFuHadamard_rightOneMarker_signature]
  exact booleanUnaryEvenChart P
    (fun state => if state = 0 then 1 else 0) (by simp)

/-- The regular binary matchgate for half-scaled right equality. -/
def caiFuCanonicalTwoQuadratic : Matrix (Fin 2) (Fin 2) F :=
  fun i j => if i < j then 1 else if j < i then -1 else 0

/-- The canonical two-mode quadratic form is skew. -/
theorem caiFuCanonicalTwoQuadratic_skew
    (i j : Fin 2) :
    caiFuCanonicalTwoQuadratic (F := F) j i =
      -caiFuCanonicalTwoQuadratic i j := by
  rcases lt_trichotomy i j with hij | heq | hji
  · have hnot : ¬ j < i := not_lt_of_ge (le_of_lt hij)
    simp [caiFuCanonicalTwoQuadratic, hij, hnot]
  · subst j
    simp [caiFuCanonicalTwoQuadratic]
  · have hnot : ¬ i < j := not_lt_of_ge (le_of_lt hji)
    simp [caiFuCanonicalTwoQuadratic, hji, hnot]

private theorem caiFuCanonicalTwo_univ_pfaffian [CharZero F] :
    pfaffian (occupiedQuadratic
      (caiFuCanonicalTwoQuadratic (F := F))
      (Finset.univ : Finset (Fin 2))) = 1 := by
  have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
  have horder (i : Fin 2) :
      ((Finset.univ : Finset (Fin 2)).orderEmbOfFin rfl)
        (Fin.cast hcard.symm i) = i := by
    have hunique := Finset.orderEmbOfFin_unique hcard
      (f := fun j : Fin 2 => j)
      (by intro; simp)
      (by intro a b hab; exact hab)
    exact congrFun hunique.symm i
  have hpf := pfaffian_fin_two
    (fun i j : Fin 2 =>
      occupiedQuadratic (caiFuCanonicalTwoQuadratic (F := F))
        (Finset.univ : Finset (Fin 2))
        (Fin.cast hcard.symm i) (Fin.cast hcard.symm j))
    (by
      intro i j
      exact occupiedQuadratic_skew _
        caiFuCanonicalTwoQuadratic_skew _
          (Fin.cast hcard.symm i) (Fin.cast hcard.symm j))
  rw [pfaffian_fin_cast hcard] at hpf
  simp only [occupiedQuadratic] at hpf
  rw [horder 0, horder 1] at hpf
  simpa [caiFuCanonicalTwoQuadratic] using hpf

private theorem caiFuCanonicalTwo_even_pfaffian [CharZero F]
    (occupied : Finset (Fin 2))
    (heven : occupied.card % 2 = 0) :
    pfaffian (occupiedQuadratic
      (caiFuCanonicalTwoQuadratic (F := F)) occupied) = 1 := by
  have hle : occupied.card ≤ 2 := by
    simpa using Finset.card_le_card
      (Finset.subset_univ occupied)
  have hcase : occupied.card = 0 ∨ occupied.card = 2 := by omega
  rcases hcase with hempty | htwo
  · have hset : occupied = ∅ := Finset.card_eq_zero.mp hempty
    subst occupied
    have hmatrix : occupiedQuadratic
        (caiFuCanonicalTwoQuadratic (F := F))
        (∅ : Finset (Fin 2)) =
          (0 : Matrix (Fin 0) (Fin 0) F) := by
      ext i
      exact i.elim0
    rw [hmatrix]
    exact pfaffian_fin_zero _
  · have hset : occupied = Finset.univ :=
      Finset.eq_of_subset_of_card_le
        (Finset.subset_univ occupied) (by simpa using htwo.ge)
    rw [hset]
    exact caiFuCanonicalTwo_univ_pfaffian

private theorem caiFuCanonicalTwo_even_iff_eq
    (bits : Fin 2 → Fin 2) :
    (occupiedBooleanPorts bits).card % 2 = 0 ↔
      bits 0 = bits 1 := by
  have hbits : bits = ![bits 0, bits 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hbits]
  generalize h0 : bits 0 = x
  generalize h1 : bits 1 = y
  fin_cases x <;> fin_cases y <;> decide

/-- The full binary coefficient table is half-scaled equality. -/
theorem caiFuCanonicalTwo_halfEquality [CharZero F]
    (bits : Fin 2 → Fin 2) :
    borderedGaussianCoefficient (2 : F)⁻¹
      caiFuCanonicalTwoQuadratic
      (fun (_ : Fin 2) (aux : Fin 0) => aux.elim0)
      (occupiedBooleanPorts bits) =
    (2 : F)⁻¹ * (if bits 0 = bits 1 then 1 else 0) := by
  rw [borderedGaussianCoefficient_zeroAux_eq_regular]
  by_cases heven : (occupiedBooleanPorts bits).card % 2 = 0
  · have hsame : bits 0 = bits 1 :=
      (caiFuCanonicalTwo_even_iff_eq bits).mp heven
    have hodd : (occupiedBooleanPorts bits).card % 2 ≠ 1 := by
      omega
    simp [hodd, hsame,
      caiFuCanonicalTwo_even_pfaffian
        (occupiedBooleanPorts bits) heven]
  · have hodd : (occupiedBooleanPorts bits).card % 2 = 1 := by
      omega
    have hdiff : bits 0 ≠ bits 1 := by
      intro hsame
      exact heven ((caiFuCanonicalTwo_even_iff_eq bits).mpr hsame)
    simp [hodd, hdiff]

/-- The transformed right equality connector has an exact ordinary
matchgate chart, including its inverse-two scalar. -/
noncomputable def caiFuHadamardRightPairChart
    (P : Presentation 2) :
    OrdinaryBorderedMatchgateChart P
      (SymPlGH.Problem.Holographic.rightSignature
        (caiFuHadamardMatrix (F := P.K))
        (caiFuRightEqualitySignature (F := P.K))) := by
  letI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  rw [caiFuHadamard_rightEquality_signature]
  exact {
    auxiliaryCount := 0
    scalar := (2 : P.K)⁻¹
    quadratic := caiFuCanonicalTwoQuadratic
    skew := caiFuCanonicalTwoQuadratic_skew
    linear := fun _ aux => aux.elim0
    coefficients := by
      intro bits
      exact (caiFuCanonicalTwo_halfEquality bits).symm }

end SymPlGH.Bridge
