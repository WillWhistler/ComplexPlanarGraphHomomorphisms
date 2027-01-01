module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeM13ActualBoundary

/-!
# Compatible assignments of cubic gadget 13

The edge-major shape has thirteen physical edges.  Pairing, the four
EQ₃ support conditions, and the two external assignments leave exactly
three independent spins, at the top, middle-left, and middle-right
EQ₃ vertices.  This file records the literal assignment roster before
the weighted sum is evaluated.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The edge states of gadget 13 determined by five free bits. -/
def m13EdgeStates (u v t left right : Fin 2) :
    Fin 13 → Fin 2 :=
  ![t,t,t,left,right,left,right,left,right,v,v,u,v]

/-- The flag assignment of gadget 13 determined by five free bits. -/
def kowalczykDegreeThreeM13FlagAssignment
    (u v t left right : Fin 2) : Fin 26 → Fin 2 :=
  fun flag => m13EdgeStates u v t left right
    (Fin.ofNat 13 (flag.val / 2))

/-- A flag assignment of gadget 13 is compatible with the boundary bits `u, v`. -/
def KowalczykDegreeThreeM13AssignmentValid
    (u v : Fin 2) (assignment : Fin 26 → Fin 2) : Prop :=
  (∀ edge : Fin 13,
    assignment (Fin.ofNat 26 (2 * edge.val)) =
      assignment (Fin.ofNat 26 (2 * edge.val + 1))) ∧
  assignment 1 = assignment 2 ∧
  assignment 2 = assignment 4 ∧
  assignment 7 = assignment 10 ∧
  assignment 10 = assignment 14 ∧
  assignment 9 = assignment 13 ∧
  assignment 13 = assignment 16 ∧
  assignment 19 = assignment 21 ∧
  assignment 21 = assignment 24 ∧
  assignment 23 = u ∧
  assignment 25 = v

/-- Every flag assignment of the degree-three `M13` gadget is valid. -/
theorem kowalczykDegreeThreeM13FlagAssignment_valid
    (u v t left right : Fin 2) :
    KowalczykDegreeThreeM13AssignmentValid u v
      (kowalczykDegreeThreeM13FlagAssignment u v t left right) := by
  unfold KowalczykDegreeThreeM13AssignmentValid
  constructor
  · intro edge
    fin_cases edge <;>
      rfl
  · norm_num [kowalczykDegreeThreeM13FlagAssignment, m13EdgeStates,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    change t = t ∧ t = t
    constructor <;> rfl

/-- A valid assignment of the `M13` gadget is determined by its boundary values and three internal
    values. -/
theorem kowalczykDegreeThreeM13AssignmentValid_unique
    (u v : Fin 2) (assignment : Fin 26 → Fin 2)
    (hvalid : KowalczykDegreeThreeM13AssignmentValid u v assignment) :
    assignment = kowalczykDegreeThreeM13FlagAssignment
      u v (assignment 0) (assignment 6) (assignment 8) := by
  obtain ⟨hpair, h12, h24, h7a, h1014, h9a, h1316,
    h1921, h2124, h23, h25⟩ := hvalid
  have h01 : assignment 0 = assignment 1 := by
    convert hpair (0 : Fin 13) using 1
  have h23a : assignment 2 = assignment 3 := by
    simpa using hpair (1 : Fin 13)
  have h45 : assignment 4 = assignment 5 := by
    simpa using hpair (2 : Fin 13)
  have h67 : assignment 6 = assignment 7 := by
    simpa using hpair (3 : Fin 13)
  have h89 : assignment 8 = assignment 9 := by
    simpa using hpair (4 : Fin 13)
  have h1011 : assignment 10 = assignment 11 := by
    simpa using hpair (5 : Fin 13)
  have h1213 : assignment 12 = assignment 13 := by
    simpa using hpair (6 : Fin 13)
  have h1415 : assignment 14 = assignment 15 := by
    simpa using hpair (7 : Fin 13)
  have h1617 : assignment 16 = assignment 17 := by
    simpa using hpair (8 : Fin 13)
  have h1819 : assignment 18 = assignment 19 := by
    simpa using hpair (9 : Fin 13)
  have h2021 : assignment 20 = assignment 21 := by
    simpa using hpair (10 : Fin 13)
  have h2223 : assignment 22 = assignment 23 := by
    simpa using hpair (11 : Fin 13)
  have h2425 : assignment 24 = assignment 25 := by
    simpa using hpair (12 : Fin 13)
  funext flag
  fin_cases flag <;>
    simp [kowalczykDegreeThreeM13FlagAssignment,
      m13EdgeStates] <;>
    aesop

/-- The supported physical flag assignments are exactly the three
independent EQ₃ spins in the network. -/
def kowalczykDegreeThreeM13AssignmentEquiv (u v : Fin 2) :
    (Fin 2 × Fin 2 × Fin 2) ≃
      {assignment : Fin 26 → Fin 2 //
        KowalczykDegreeThreeM13AssignmentValid u v assignment} where
  toFun spins :=
    ⟨kowalczykDegreeThreeM13FlagAssignment
      u v spins.1 spins.2.1 spins.2.2,
      kowalczykDegreeThreeM13FlagAssignment_valid
        u v spins.1 spins.2.1 spins.2.2⟩
  invFun assignment :=
    (assignment.1 0, assignment.1 6, assignment.1 8)
  left_inv spins := by
    rcases spins with ⟨top, left, right⟩
    simp [kowalczykDegreeThreeM13FlagAssignment,
      m13EdgeStates, Matrix.cons_val_zero]
  right_inv assignment := by
    apply Subtype.ext
    exact (kowalczykDegreeThreeM13AssignmentValid_unique
      u v assignment.1 assignment.2).symm

/-- A sum guarded by all physical edge and EQ₃ constraints reduces to
the literal triple-spin sum. -/
theorem kowalczykDegreeThreeM13_sum_valid
    {K : Type} [AddCommMonoid K]
    (u v : Fin 2) (weight : (Fin 26 → Fin 2) → K) :
    (∑ assignment : Fin 26 → Fin 2,
      if KowalczykDegreeThreeM13AssignmentValid u v assignment
      then weight assignment else 0) =
    ∑ top : Fin 2, ∑ left : Fin 2, ∑ right : Fin 2,
      weight (kowalczykDegreeThreeM13FlagAssignment
        u v top left right) := by
  classical
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  have hsum := Fintype.sum_equiv
    (kowalczykDegreeThreeM13AssignmentEquiv u v)
    (fun spins : Fin 2 × Fin 2 × Fin 2 =>
      weight (kowalczykDegreeThreeM13FlagAssignment
        u v spins.1 spins.2.1 spins.2.2))
    (fun assignment => weight assignment.1)
    (by intro; rfl)
  rw [← hsum]
  simp only [Fintype.sum_prod_type]

end SymPlGH.Bridge
