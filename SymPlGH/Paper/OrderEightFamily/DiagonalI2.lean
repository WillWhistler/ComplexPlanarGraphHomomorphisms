module

public import SymPlGH.Paper.OrderEightFamily.FastCheck
public import SymPlGH.Paper.OrderEightFamily.Orbits

/-!
# The phases over the core I2

For the core `b = 220000` with 4 twin classes: every `D K D` with `δ 0 = 0` and finite type is of
group type or equivalent to a recorded orbit representative, by the check of `FastCheck`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper

/-- The recorded witnesses for the core I2 at order 4. -/
def witnessesI24 : List (Witness 4) :=
  []

/-- The check over the core I2 at order 4. -/
theorem diagCheckI24 : diagCheck (castK (n := 4) (coreN 2 2 0 0 0 0 4)) (gtST (xorAdd 4) (id) (classCode 4 4)) witnessesI24 = true :=
  (diagCheckN_eq (coreN 2 2 0 0 0 0 4) _ _).symm.trans (by decide +kernel)

/-- The phases over the core I2 at order 4. -/
theorem diagI24 (δ : Fin 4 → ZMod 4) (h0 : δ 0 = 0)
    (hM : FiniteType (ofExponents (dkdExponent (castK (n := 4) (coreN 2 2 0 0 0 0 4)) δ))) :
    IsOfGroupType (ofExponents (dkdExponent (castK (n := 4) (coreN 2 2 0 0 0 0 4)) δ)) ∨
      ∃ w ∈ witnessesI24, EquivalentHere (ofExponents (dkdExponent (castK (n := 4) (coreN 2 2 0 0 0 0 4)) δ)) (wordMatrix 4 w.word) :=
  diagCheck_sound (diagCheckI24)
    (gtST_sound eV4 (by decide +kernel) (by decide +kernel) (classCode 4 4) (by decide +kernel) formI2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨1, 0⟩) (by decide)
      (by decide +kernel)) δ h0 hM

/-- The recorded witnesses for the core I2 at order 8. -/
def witnessesI28 : List (Witness 8) :=
  []

theorem chunkI28_0000 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkI28_0001 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkI28_0010 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkI28_0011 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkI28_0100 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkI28_0101 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkI28_0110 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkI28_0111 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkI28_1000 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkI28_1001 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkI28_1010 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkI28_1011 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkI28_1100 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkI28_1101 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkI28_1110 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkI28_1111 : (allVec 3 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem halfI28 : (allVec 7 fun v => diagBody (coreN 2 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core I2 at order 8. -/
theorem diagCheckI28 : diagCheck (castK (n := 8) (coreN 2 2 0 0 0 0 4)) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesI28 = true :=
  (diagCheckN_eq (coreN 2 2 0 0 0 0 4) _ _).symm.trans
    (allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons chunkI28_0000 chunkI28_0001) (allVec_cons chunkI28_0010 chunkI28_0011)) (allVec_cons (allVec_cons chunkI28_0100 chunkI28_0101) (allVec_cons chunkI28_0110 chunkI28_0111))) (allVec_cons (allVec_cons (allVec_cons chunkI28_1000 chunkI28_1001) (allVec_cons chunkI28_1010 chunkI28_1011)) (allVec_cons (allVec_cons chunkI28_1100 chunkI28_1101) (allVec_cons chunkI28_1110 chunkI28_1111)))) halfI28)

/-- The phases over the core I2 at order 8. -/
theorem diagI28 (δ : Fin 8 → ZMod 4) (h0 : δ 0 = 0)
    (hM : FiniteType (ofExponents (dkdExponent (castK (n := 8) (coreN 2 2 0 0 0 0 4)) δ))) :
    IsOfGroupType (ofExponents (dkdExponent (castK (n := 8) (coreN 2 2 0 0 0 0 4)) δ)) ∨
      ∃ w ∈ witnessesI28, EquivalentHere (ofExponents (dkdExponent (castK (n := 8) (coreN 2 2 0 0 0 0 4)) δ)) (wordMatrix 8 w.word) :=
  diagCheck_sound (diagCheckI28)
    (gtST_sound eV4 (by decide +kernel) (by decide +kernel) (classCode 4 8) (by decide +kernel) formI2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨2, 0⟩) (by decide)
      (by decide +kernel)) δ h0 hM

end SymPlGH.Paper.OrderEightFamily
