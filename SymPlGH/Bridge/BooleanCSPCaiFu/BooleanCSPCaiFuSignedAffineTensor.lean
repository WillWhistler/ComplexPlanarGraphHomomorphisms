module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityProductAffine
public import SymPlGH.Core.Boolean.BooleanModFourOrthogonalSum

/-!
# Signed affine tables under ordered tensors

The generalized-equality factors in Cai–Fu Proposition 7.12 only
need mod-four unary coefficients zero or two. This restricted class
has explicit affine support rows, an ordinary scalar, and a product
of Boolean signs. It embeds in the published polynomial affine class.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem.CSP
open SymPlGH.Core SymPlGH.Core.CaiFu
open SymPlGH.Algorithm.Pfaffian
open scoped Classical BigOperators

variable {K : Type} [Field K]

/-- Sign of a selected subset of one Boolean assignment. -/
def caiFuSignedPhase {n : ℕ}
    (selected : Fin n → Bool)
    (bits : Fin n → Fin 2) : K :=
  ∏ port : Fin n,
    if selected port && decide (bits port = 1) then -1 else 1

/-- A support system and a mod-four linear sign for one table. -/
structure CaiFuSignedAffineData {n : ℕ}
    (table : (Fin n → Fin 2) → K) where
  supportRows : List BoolParityRow
  supportWidth : ∀ row ∈ supportRows, row.1.length = n
  scalar : K
  selected : Fin n → Bool
  exact : ∀ bits,
    table bits =
      if ∀ row ∈ supportRows,
          BoolParityRow.Satisfied row
            (List.ofFn fun port => decide (bits port = 1))
      then scalar * caiFuSignedPhase selected bits
      else 0

/-- The sign polynomial has no cross terms. -/
def caiFuSignedPolynomial {n : ℕ}
    (selected : Fin n → Bool) : CaiFuAffinePolynomial n where
  constant := 0
  unary := fun port => if selected port then 2 else 0
  cross := fun _ _ => 0

/-- The exponent of the signed polynomial is twice the sum of the selected bits in `ZMod 4`. -/
theorem caiFuSignedPolynomial_exponent {n : ℕ}
    (selected : Fin n → Bool) (bits : Fin n → ZMod 2) :
    (caiFuSignedPolynomial selected).rawExponent bits =
      ∑ port : Fin n,
        (if selected port then (2 : ZMod 4) else 0) *
          z4OfF2 (bits port) := by
  simp [CaiFuAffinePolynomial.rawExponent,
    caiFuSignedPolynomial]

/-- If `ι ^ 2 = -1`, the fourth-root phase of the signed polynomial at the indicator of `bits` is
    the signed phase of `bits` for the selected ports. -/
theorem caiFuSignedPolynomial_phase {n : ℕ}
    (ι : K) (hι : ι ^ 2 = -1)
    (selected : Fin n → Bool)
    (bits : Fin n → Fin 2) :
    fourthPhase ι
      ((caiFuSignedPolynomial selected).rawExponent
        (fun port => if bits port = 1 then 1 else 0)) =
      caiFuSignedPhase selected bits := by
  rw [caiFuSignedPolynomial_exponent,
    fourthPhase_sum ι hι]
  unfold caiFuSignedPhase
  apply Finset.prod_congr rfl
  intro port _
  cases hselected : selected port
  · simp
  · have hbit : bits port = 0 ∨ bits port = 1 := by omega
    rcases hbit with hzero | hone
    · simp [hzero]
    · simp [hone, fourthPhase_two ι hι]

private theorem caiFuBoolDot_append
    (leftCoeff leftBits rightCoeff rightBits : List Bool)
    (hwidth : leftCoeff.length = leftBits.length) :
    boolDot (leftCoeff ++ rightCoeff)
      (leftBits ++ rightBits) =
        (boolDot leftCoeff leftBits ^^
          boolDot rightCoeff rightBits) := by
  induction leftCoeff generalizing leftBits with
  | nil =>
      cases leftBits with
      | nil =>
          cases h : boolDot rightCoeff rightBits <;>
            simp [boolDot, h]
      | cons _ _ => simp at hwidth
  | cons coeff tail ih =>
      cases leftBits with
      | nil => simp at hwidth
      | cons bit rest =>
          simp only [List.length_cons, Nat.succ.injEq] at hwidth
          simp [boolDot, ih rest hwidth]

private theorem caiFuBoolDot_falseCoeff
    (width : ℕ) (bits : List Bool) :
    boolDot (List.replicate width false) bits = false := by
  induction width generalizing bits with
  | zero => simp
  | succ width ih =>
      cases bits with
      | nil => simp
      | cons bit rest =>
          change ((false && bit) ^^
            boolDot (List.replicate width false) rest) = false
          rw [ih rest]
          cases bit <;> decide

private theorem caiFuOfFn_addCases {n m : ℕ}
    {A : Type} (left : Fin n → A)
    (right : Fin m → A) :
    List.ofFn (Fin.addCases left right) =
      List.ofFn left ++ List.ofFn right := by
  have hfun : Fin.addCases left right = Fin.append left right := by
    funext port
    refine Fin.addCases (fun i => ?_) (fun j => ?_) port <;>
      simp
  rw [hfun]
  exact List.ofFn_fin_append left right

/-- A left support row extended by zero coefficients on the right. -/
def caiFuSignedLeftRow (m : ℕ)
    (row : BoolParityRow) : BoolParityRow :=
  (row.1 ++ List.replicate m false, row.2)

/-- A right support row extended by zero coefficients on the left. -/
def caiFuSignedRightRow (n : ℕ)
    (row : BoolParityRow) : BoolParityRow :=
  (List.replicate n false ++ row.1, row.2)

/-- The left-embedded signed row has width `n + m`. -/
theorem caiFuSignedLeftRow_width {n m : ℕ}
    (row : BoolParityRow) (hwidth : row.1.length = n) :
    (caiFuSignedLeftRow m row).1.length = n + m := by
  simp [caiFuSignedLeftRow, hwidth]

/-- The right-embedded signed row has width `n + m`. -/
theorem caiFuSignedRightRow_width {n m : ℕ}
    (row : BoolParityRow) (hwidth : row.1.length = m) :
    (caiFuSignedRightRow n row).1.length = n + m := by
  simp [caiFuSignedRightRow, hwidth]

private theorem caiFuSignedLeftRow_satisfied_iff {n m : ℕ}
    (row : BoolParityRow) (hwidth : row.1.length = n)
    (leftBits : Fin n → Bool) (rightBits : Fin m → Bool) :
    BoolParityRow.Satisfied (caiFuSignedLeftRow m row)
      (List.ofFn (Fin.addCases leftBits rightBits)) ↔
    BoolParityRow.Satisfied row (List.ofFn leftBits) := by
  simp only [BoolParityRow.Satisfied, caiFuSignedLeftRow,
    caiFuOfFn_addCases]
  rw [caiFuBoolDot_append row.1 (List.ofFn leftBits)
    (List.replicate m false) (List.ofFn rightBits)
      (by simpa using hwidth),
    caiFuBoolDot_falseCoeff]
  simp

private theorem caiFuSignedRightRow_satisfied_iff {n m : ℕ}
    (row : BoolParityRow) (_hwidth : row.1.length = m)
    (leftBits : Fin n → Bool) (rightBits : Fin m → Bool) :
    BoolParityRow.Satisfied (caiFuSignedRightRow n row)
      (List.ofFn (Fin.addCases leftBits rightBits)) ↔
    BoolParityRow.Satisfied row (List.ofFn rightBits) := by
  simp only [BoolParityRow.Satisfied, caiFuSignedRightRow,
    caiFuOfFn_addCases]
  rw [caiFuBoolDot_append (List.replicate n false)
    (List.ofFn leftBits) row.1 (List.ofFn rightBits)
      (by simp),
    caiFuBoolDot_falseCoeff]
  simp

/-- The signed phase of a concatenation is the product of the signed phases. -/
theorem caiFuSignedPhase_tensor {n m : ℕ}
    (leftSelected : Fin n → Bool)
    (rightSelected : Fin m → Bool)
    (leftBits : Fin n → Fin 2)
    (rightBits : Fin m → Fin 2) :
    caiFuSignedPhase (K := K)
      (Fin.addCases leftSelected rightSelected)
        (Fin.addCases leftBits rightBits) =
      caiFuSignedPhase (K := K) leftSelected leftBits *
        caiFuSignedPhase (K := K) rightSelected rightBits := by
  simp [caiFuSignedPhase, Fin.prod_univ_add]

/-- The exact affine support system for two disjoint ordered blocks. -/
theorem caiFuSignedTensorRows_iff {n m : ℕ}
    (leftRows rightRows : List BoolParityRow)
    (hleftWidth : ∀ row ∈ leftRows, row.1.length = n)
    (hrightWidth : ∀ row ∈ rightRows, row.1.length = m)
    (bits : Fin (n + m) → Fin 2) :
    (∀ row ∈
        leftRows.map (caiFuSignedLeftRow m) ++
          rightRows.map (caiFuSignedRightRow n),
      BoolParityRow.Satisfied row
        (List.ofFn fun port => decide (bits port = 1))) ↔
    (∀ row ∈ leftRows,
      BoolParityRow.Satisfied row
        (List.ofFn fun port =>
          decide (bits (port.castAdd m) = 1))) ∧
    (∀ row ∈ rightRows,
      BoolParityRow.Satisfied row
        (List.ofFn fun port =>
          decide (bits (port.natAdd n) = 1))) := by
  let leftBits : Fin n → Fin 2 :=
    fun port => bits (port.castAdd m)
  let rightBits : Fin m → Fin 2 :=
    fun port => bits (port.natAdd n)
  have hbits : bits = Fin.addCases leftBits rightBits :=
    ((caiFuTensorAssignmentEquiv n m).symm_apply_apply bits).symm
  have hvalueList :
      List.ofFn (fun port : Fin (n + m) =>
        decide (bits port = 1)) =
      List.ofFn (Fin.addCases
        (fun port : Fin n => decide (leftBits port = 1))
        (fun port : Fin m => decide (rightBits port = 1))) := by
    rw [hbits]
    congr 1
    funext port
    refine Fin.addCases (fun i => ?_) (fun j => ?_) port <;>
      simp
  have hleftRows :
      (∀ row ∈ leftRows.map (caiFuSignedLeftRow m),
        BoolParityRow.Satisfied row
          (List.ofFn fun port => decide (bits port = 1))) ↔
      ∀ row ∈ leftRows,
        BoolParityRow.Satisfied row
          (List.ofFn fun port => decide (leftBits port = 1)) := by
    constructor
    · intro hall row hmem
      have h := hall (caiFuSignedLeftRow m row)
        (List.mem_map_of_mem hmem)
      rw [hvalueList] at h
      exact (caiFuSignedLeftRow_satisfied_iff
        row (hleftWidth row hmem) _ _).mp h
    · intro hall row hmem
      obtain ⟨original, horiginal, rfl⟩ :=
        List.mem_map.mp hmem
      rw [hvalueList]
      exact (caiFuSignedLeftRow_satisfied_iff
        original (hleftWidth original horiginal)
        (fun port => decide (leftBits port = 1))
        (fun port => decide (rightBits port = 1))).mpr
          (hall original horiginal)
  have hrightRows :
      (∀ row ∈ rightRows.map (caiFuSignedRightRow n),
        BoolParityRow.Satisfied row
          (List.ofFn fun port => decide (bits port = 1))) ↔
      ∀ row ∈ rightRows,
        BoolParityRow.Satisfied row
          (List.ofFn fun port => decide (rightBits port = 1)) := by
    constructor
    · intro hall row hmem
      have h := hall (caiFuSignedRightRow n row)
        (List.mem_map_of_mem hmem)
      rw [hvalueList] at h
      exact (caiFuSignedRightRow_satisfied_iff
        row (hrightWidth row hmem) _ _).mp h
    · intro hall row hmem
      obtain ⟨original, horiginal, rfl⟩ :=
        List.mem_map.mp hmem
      rw [hvalueList]
      exact (caiFuSignedRightRow_satisfied_iff
        original (hrightWidth original horiginal)
        (fun port => decide (leftBits port = 1))
        (fun port => decide (rightBits port = 1))).mpr
          (hall original horiginal)
  simpa only [List.forall_mem_append] using
    and_congr hleftRows hrightRows

/-- Signed affine data tensor on consecutive ordered port blocks. -/
noncomputable def CaiFuSignedAffineData.tensor
    {n m : ℕ}
    {left : (Fin n → Fin 2) → K}
    {right : (Fin m → Fin 2) → K}
    (leftData : CaiFuSignedAffineData left)
    (rightData : CaiFuSignedAffineData right) :
    CaiFuSignedAffineData (caiFuTableTensor left right) where
  supportRows :=
    leftData.supportRows.map (caiFuSignedLeftRow m) ++
      rightData.supportRows.map (caiFuSignedRightRow n)
  supportWidth := by
    intro row hmem
    rcases List.mem_append.mp hmem with hleft | hright
    · obtain ⟨original, horiginal, rfl⟩ :=
        List.mem_map.mp hleft
      exact caiFuSignedLeftRow_width original
        (leftData.supportWidth original horiginal)
    · obtain ⟨original, horiginal, rfl⟩ :=
        List.mem_map.mp hright
      exact caiFuSignedRightRow_width original
        (rightData.supportWidth original horiginal)
  scalar := leftData.scalar * rightData.scalar
  selected := Fin.addCases leftData.selected rightData.selected
  exact := by
    intro bits
    let leftBits : Fin n → Fin 2 :=
      fun port => bits (port.castAdd m)
    let rightBits : Fin m → Fin 2 :=
      fun port => bits (port.natAdd n)
    have hbits : bits = Fin.addCases leftBits rightBits :=
      ((caiFuTensorAssignmentEquiv n m).symm_apply_apply bits).symm
    have hphase :
        caiFuSignedPhase (K := K)
          (Fin.addCases leftData.selected rightData.selected) bits =
        caiFuSignedPhase (K := K) leftData.selected leftBits *
          caiFuSignedPhase (K := K) rightData.selected rightBits := by
      rw [hbits]
      exact caiFuSignedPhase_tensor
        leftData.selected rightData.selected leftBits rightBits
    have hrows := caiFuSignedTensorRows_iff
      leftData.supportRows rightData.supportRows
      leftData.supportWidth rightData.supportWidth bits
    have hl := leftData.exact leftBits
    have hr := rightData.exact rightBits
    change left leftBits * right rightBits = _
    rw [hl, hr, hphase]
    by_cases hleft : ∀ row ∈ leftData.supportRows,
        BoolParityRow.Satisfied row
          (List.ofFn fun port => decide (leftBits port = 1))
    · by_cases hright : ∀ row ∈ rightData.supportRows,
          BoolParityRow.Satisfied row
            (List.ofFn fun port => decide (rightBits port = 1))
      · simp only [ite_eq_left hleft, ite_eq_left hright,
          ite_eq_left (hrows.mpr ⟨hleft, hright⟩)]
        ring
      · simp only [ite_eq_left hleft, ite_eq_right hright,
          ite_eq_right (fun h => hright (hrows.mp h).2), mul_zero]
    · simp only [ite_eq_right hleft,
        ite_eq_right (fun h => hleft (hrows.mp h).1), zero_mul]

/-- With no selected ports, the signed phase is `1`. -/
@[simp] theorem caiFuSignedPhase_none {n : ℕ}
    (bits : Fin n → Fin 2) :
    caiFuSignedPhase (K := K) (fun _ => false) bits = 1 := by
  simp [caiFuSignedPhase]

end SymPlGH.Bridge
