module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardCopyParity
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRightResource

/-!
# Right resources under the Boolean Hadamard basis

The fixed-copy compiler uses an actual right equality connector and
an all-one unary marker. Their Hadamard images are a half-scaled
binary equality and a zero pin, respectively. These formulas state
what the transformed right language would need to contain; they do
not add those signatures to an arbitrary finite language.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators Matrix

variable {F : Type} [Field F] [CharZero F]

/-- The inverse of the unnormalized Boolean Hadamard matrix. -/
theorem caiFuHadamardMatrix_inv :
    (caiFuHadamardMatrix (F := F))⁻¹ =
      fun i j => (2 : F)⁻¹ * caiFuHadamardMatrix i j := by
  apply Matrix.inv_eq_right_inv
  ext i j
  change (∑ k : Fin 2,
      caiFuHadamardMatrix (F := F) i k *
        ((2 : F)⁻¹ * caiFuHadamardMatrix k j)) =
      if i = j then 1 else 0
  fin_cases i <;> fin_cases j <;>
    norm_num [caiFuHadamardMatrix,
      booleanHadamardEntry, Fin.sum_univ_two]

/-- The right binary equality used as a physical connector. -/
def caiFuRightEqualitySignature : Statement.Signature F 2 where
  arity := 2
  table bits := if bits 0 = bits 1 then 1 else 0

/-- The right all-one marker used by the fixed-copy compiler. -/
def caiFuRightOneMarkerSignature : Statement.Signature F 2 where
  arity := 1
  table _ := 1

/-- The right equality connector after the Hadamard basis change. -/
def caiFuRightHalfEqualitySignature : Statement.Signature F 2 where
  arity := 2
  table bits := (2 : F)⁻¹ *
    (if bits 0 = bits 1 then 1 else 0)

/-- The right all-one marker after the Hadamard basis change. -/
def caiFuRightZeroPinSignature : Statement.Signature F 2 where
  arity := 1
  table bits := if bits 0 = 0 then 1 else 0

omit [CharZero F] in
private theorem cai_fu_sum_fin_one_assignment
    (g : (Fin 1 → Fin 2) → F) :
    (∑ bits : Fin 1 → Fin 2, g bits) =
      g (fun _ => 0) + g (fun _ => 1) := by
  let e := Equiv.funUnique (Fin 1) (Fin 2)
  calc
    _ = ∑ state : Fin 2, g (e.symm state) := by
      apply Fintype.sum_equiv e
      intro bits
      simp
    _ = _ := by
      simp only [Fin.sum_univ_two, e, Equiv.funUnique,
        Equiv.piUnique_symm_apply]
      rfl

omit [CharZero F] in
private theorem cai_fu_sum_fin_two_assignment
    (g : (Fin 2 → Fin 2) → F) :
    (∑ bits : Fin 2 → Fin 2, g bits) =
      ∑ first : Fin 2, ∑ second : Fin 2,
        g ![first, second] := by
  let e := finTwoArrowEquiv (Fin 2)
  calc
    _ = ∑ pair : Fin 2 × Fin 2, g (e.symm pair) := by
      apply Fintype.sum_equiv e
      intro bits
      simp
    _ = _ := by
      simp [e, Fintype.sum_prod_type]

/-- The transform of the marker is a zero pin. -/
theorem caiFuHadamard_rightOneMarker_table
    (output : Fin 1 → Fin 2) :
    (SymPlGH.Problem.Holographic.rightSignature
      (caiFuHadamardMatrix (F := F))
      caiFuRightOneMarkerSignature).table output =
      if output 0 = 0 then 1 else 0 := by
  simp only [SymPlGH.Problem.Holographic.rightSignature,
    caiFuRightOneMarkerSignature, one_mul, Fin.prod_univ_one]
  rw [cai_fu_sum_fin_one_assignment]
  generalize hstate : output 0 = state
  fin_cases state <;>
    norm_num [caiFuHadamardMatrix_inv,
      caiFuHadamardMatrix, booleanHadamardEntry]

/-- A right binary equality connector survives the basis change with
the scalar `1/2` per connector. -/
theorem caiFuHadamard_rightEquality_table
    (output : Fin 2 → Fin 2) :
    (SymPlGH.Problem.Holographic.rightSignature
      (caiFuHadamardMatrix (F := F))
      caiFuRightEqualitySignature).table output =
        (2 : F)⁻¹ *
          (if output 0 = output 1 then 1 else 0) := by
  simp only [SymPlGH.Problem.Holographic.rightSignature,
    caiFuRightEqualitySignature, Fin.prod_univ_two]
  rw [cai_fu_sum_fin_two_assignment]
  generalize hfirst : output 0 = first
  generalize hsecond : output 1 = second
  fin_cases first <;> fin_cases second <;>
    norm_num [caiFuHadamardMatrix_inv,
      caiFuHadamardMatrix, booleanHadamardEntry,
      Fin.sum_univ_two]

/-- The exact right equality signature, including the scalar. -/
theorem caiFuHadamard_rightEquality_signature :
    SymPlGH.Problem.Holographic.rightSignature
      (caiFuHadamardMatrix (F := F))
      caiFuRightEqualitySignature =
        caiFuRightHalfEqualitySignature := by
  unfold SymPlGH.Problem.Holographic.rightSignature
    caiFuRightHalfEqualitySignature
  congr 1
  funext output
  exact caiFuHadamard_rightEquality_table (F := F) output

/-- The exact transformed right marker signature. -/
theorem caiFuHadamard_rightOneMarker_signature :
    SymPlGH.Problem.Holographic.rightSignature
      (caiFuHadamardMatrix (F := F))
      caiFuRightOneMarkerSignature =
        caiFuRightZeroPinSignature := by
  unfold SymPlGH.Problem.Holographic.rightSignature
    caiFuRightZeroPinSignature
  congr 1
  funext output
  exact caiFuHadamard_rightOneMarker_table (F := F) output

end SymPlGH.Bridge
