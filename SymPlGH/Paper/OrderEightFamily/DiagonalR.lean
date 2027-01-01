module

public import SymPlGH.Paper.OrderEightFamily.FastCheck
public import SymPlGH.Paper.OrderEightFamily.Orbits

/-!
# The phases over the core R

For the core `b = 002200` with 8 twin classes: every `D K D` with `δ 0 = 0` and finite type is of
group type or equivalent to a recorded orbit representative, by the check of `FastCheck`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper

/-- The recorded witnesses for the core R at order 8. -/
def witnessesR8 : List (Witness 8) :=
  []

theorem chunkR8_0000 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkR8_0001 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkR8_0010 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkR8_0011 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkR8_0100 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkR8_0101 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkR8_0110 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkR8_0111 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkR8_1000 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkR8_1001 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkR8_1010 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkR8_1011 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkR8_1100 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkR8_1101 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkR8_1110 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkR8_1111 : (allVec 3 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem halfR8 : (allVec 7 fun v => diagBody (coreN 0 0 2 2 0 0 8) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core R at order 8. -/
theorem diagCheckR8 : diagCheck (castK (n := 8) (coreN 0 0 2 2 0 0 8)) (gtST (xorAdd 8) (id) (classCode 8 8)) witnessesR8 = true :=
  (diagCheckN_eq (coreN 0 0 2 2 0 0 8) _ _).symm.trans
    (allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons chunkR8_0000 chunkR8_0001) (allVec_cons chunkR8_0010 chunkR8_0011)) (allVec_cons (allVec_cons chunkR8_0100 chunkR8_0101) (allVec_cons chunkR8_0110 chunkR8_0111))) (allVec_cons (allVec_cons (allVec_cons chunkR8_1000 chunkR8_1001) (allVec_cons chunkR8_1010 chunkR8_1011)) (allVec_cons (allVec_cons chunkR8_1100 chunkR8_1101) (allVec_cons chunkR8_1110 chunkR8_1111)))) halfR8)

/-- The phases over the core R at order 8. -/
theorem diagR8 (δ : Fin 8 → ZMod 4) (h0 : δ 0 = 0)
    (hM : FiniteType (ofExponents (dkdExponent (castK (n := 8) (coreN 0 0 2 2 0 0 8)) δ))) :
    IsOfGroupType (ofExponents (dkdExponent (castK (n := 8) (coreN 0 0 2 2 0 0 8)) δ)) ∨
      ∃ w ∈ witnessesR8, EquivalentHere (ofExponents (dkdExponent (castK (n := 8) (coreN 0 0 2 2 0 0 8)) δ)) (wordMatrix 8 w.word) :=
  diagCheck_sound (diagCheckR8)
    (gtST_sound eV8 (by decide +kernel) (by decide +kernel) (classCode 8 8) (by decide +kernel) formR
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨1, 0⟩) (by decide)
      (by decide +kernel)) δ h0 hM

end SymPlGH.Paper.OrderEightFamily
