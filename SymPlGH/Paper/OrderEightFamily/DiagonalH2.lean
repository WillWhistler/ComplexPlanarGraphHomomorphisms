module

public import SymPlGH.Paper.OrderEightFamily.FastCheck
public import SymPlGH.Paper.OrderEightFamily.Orbits

/-!
# The phases over the core H2

For the core `b = 200000` with 2 twin classes: every `D K D` with `δ 0 = 0` and finite type is of
group type or equivalent to a recorded orbit representative, by the check of `FastCheck`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper

/-- The recorded witnesses for the core H2 at order 2. -/
def witnessesH22 : List (Witness 2) :=
  []

/-- The check over the core H2 at order 2. -/
theorem diagCheckH22 : diagCheck (castK (n := 2) (coreN 2 0 0 0 0 0 2)) (gtST (xorAdd 2) (id) (classCode 2 2)) witnessesH22 = true :=
  (diagCheckN_eq (coreN 2 0 0 0 0 0 2) _ _).symm.trans (by decide +kernel)

/-- The phases over the core H2 at order 2. -/
theorem diagH22 (δ : Fin 2 → ZMod 4) (h0 : δ 0 = 0)
    (hM : FiniteType (ofExponents (dkdExponent (castK (n := 2) (coreN 2 0 0 0 0 0 2)) δ))) :
    IsOfGroupType (ofExponents (dkdExponent (castK (n := 2) (coreN 2 0 0 0 0 0 2)) δ)) ∨
      ∃ w ∈ witnessesH22, EquivalentHere (ofExponents (dkdExponent (castK (n := 2) (coreN 2 0 0 0 0 0 2)) δ)) (wordMatrix 2 w.word) :=
  diagCheck_sound (diagCheckH22)
    (gtST_sound eH2 (by decide +kernel) (by decide +kernel) (classCode 2 2) (by decide +kernel) formH2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨1, 0⟩) (by decide)
      (by decide +kernel)) δ h0 hM

/-- The recorded witnesses for the core H2 at order 4. -/
def witnessesH24 : List (Witness 4) :=
  []

/-- The check over the core H2 at order 4. -/
theorem diagCheckH24 : diagCheck (castK (n := 4) (coreN 2 0 0 0 0 0 2)) (gtST (xorAdd 2) (id) (classCode 2 4)) witnessesH24 = true :=
  (diagCheckN_eq (coreN 2 0 0 0 0 0 2) _ _).symm.trans (by decide +kernel)

/-- The phases over the core H2 at order 4. -/
theorem diagH24 (δ : Fin 4 → ZMod 4) (h0 : δ 0 = 0)
    (hM : FiniteType (ofExponents (dkdExponent (castK (n := 4) (coreN 2 0 0 0 0 0 2)) δ))) :
    IsOfGroupType (ofExponents (dkdExponent (castK (n := 4) (coreN 2 0 0 0 0 0 2)) δ)) ∨
      ∃ w ∈ witnessesH24, EquivalentHere (ofExponents (dkdExponent (castK (n := 4) (coreN 2 0 0 0 0 0 2)) δ)) (wordMatrix 4 w.word) :=
  diagCheck_sound (diagCheckH24)
    (gtST_sound eH2 (by decide +kernel) (by decide +kernel) (classCode 2 4) (by decide +kernel) formH2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨2, 0⟩) (by decide)
      (by decide +kernel)) δ h0 hM

/-- The recorded witnesses for the core H2 at order 6. -/
def witnessesH26 : List (Witness 6) :=
  []

/-- The check over the core H2 at order 6. -/
theorem diagCheckH26 : diagCheck (castK (n := 6) (coreN 2 0 0 0 0 0 2)) (gtST (xorAdd 2) (id) (classCode 2 6)) witnessesH26 = true :=
  (diagCheckN_eq (coreN 2 0 0 0 0 0 2) _ _).symm.trans (by decide +kernel)

/-- The phases over the core H2 at order 6. -/
theorem diagH26 (δ : Fin 6 → ZMod 4) (h0 : δ 0 = 0)
    (hM : FiniteType (ofExponents (dkdExponent (castK (n := 6) (coreN 2 0 0 0 0 0 2)) δ))) :
    IsOfGroupType (ofExponents (dkdExponent (castK (n := 6) (coreN 2 0 0 0 0 0 2)) δ)) ∨
      ∃ w ∈ witnessesH26, EquivalentHere (ofExponents (dkdExponent (castK (n := 6) (coreN 2 0 0 0 0 0 2)) δ)) (wordMatrix 6 w.word) :=
  diagCheck_sound (diagCheckH26)
    (gtST_sound eH2 (by decide +kernel) (by decide +kernel) (classCode 2 6) (by decide +kernel) formH2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨3, 0⟩) (by decide)
      (by decide +kernel)) δ h0 hM

/-- The recorded witnesses for the core H2 at order 8. -/
def witnessesH28 : List (Witness 8) :=
  []

theorem chunkH28_0000 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkH28_0001 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkH28_0010 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkH28_0011 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkH28_0100 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkH28_0101 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkH28_0110 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkH28_0111 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkH28_1000 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkH28_1001 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkH28_1010 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkH28_1011 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkH28_1100 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkH28_1101 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkH28_1110 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkH28_1111 : (allVec 3 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem halfH28 : (allVec 7 fun v => diagBody (coreN 2 0 0 0 0 0 2) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core H2 at order 8. -/
theorem diagCheckH28 : diagCheck (castK (n := 8) (coreN 2 0 0 0 0 0 2)) (gtST (xorAdd 2) (id) (classCode 2 8)) witnessesH28 = true :=
  (diagCheckN_eq (coreN 2 0 0 0 0 0 2) _ _).symm.trans
    (allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons chunkH28_0000 chunkH28_0001) (allVec_cons chunkH28_0010 chunkH28_0011)) (allVec_cons (allVec_cons chunkH28_0100 chunkH28_0101) (allVec_cons chunkH28_0110 chunkH28_0111))) (allVec_cons (allVec_cons (allVec_cons chunkH28_1000 chunkH28_1001) (allVec_cons chunkH28_1010 chunkH28_1011)) (allVec_cons (allVec_cons chunkH28_1100 chunkH28_1101) (allVec_cons chunkH28_1110 chunkH28_1111)))) halfH28)

/-- The phases over the core H2 at order 8. -/
theorem diagH28 (δ : Fin 8 → ZMod 4) (h0 : δ 0 = 0)
    (hM : FiniteType (ofExponents (dkdExponent (castK (n := 8) (coreN 2 0 0 0 0 0 2)) δ))) :
    IsOfGroupType (ofExponents (dkdExponent (castK (n := 8) (coreN 2 0 0 0 0 0 2)) δ)) ∨
      ∃ w ∈ witnessesH28, EquivalentHere (ofExponents (dkdExponent (castK (n := 8) (coreN 2 0 0 0 0 0 2)) δ)) (wordMatrix 8 w.word) :=
  diagCheck_sound (diagCheckH28)
    (gtST_sound eH2 (by decide +kernel) (by decide +kernel) (classCode 2 8) (by decide +kernel) formH2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨4, 0⟩) (by decide)
      (by decide +kernel)) δ h0 hM

end SymPlGH.Paper.OrderEightFamily
