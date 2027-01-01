module

public import SymPlGH.Paper.OrderEightFamily.FastCheck
public import SymPlGH.Paper.OrderEightFamily.Orbits

/-!
# The phases over the core Hyp

For the core `b = 020000` with 4 twin classes: every `D K D` with `δ 0 = 0` and finite type is of
group type or equivalent to a recorded orbit representative, by the check of `FastCheck`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper

/-- The recorded witnesses for the core Hyp at order 4. -/
def witnessesHyp4 : List (Witness 4) :=
  []

/-- The check over the core Hyp at order 4. -/
theorem diagCheckHyp4 : diagCheck (castK (n := 4) (coreN 0 2 0 0 0 0 4)) (gtST (xorAdd 4) (id) (classCode 4 4)) witnessesHyp4 = true :=
  (diagCheckN_eq (coreN 0 2 0 0 0 0 4) _ _).symm.trans (by decide +kernel)

/-- The phases over the core Hyp at order 4. -/
theorem diagHyp4 (δ : Fin 4 → ZMod 4) (h0 : δ 0 = 0)
    (hM : FiniteType (ofExponents (dkdExponent (castK (n := 4) (coreN 0 2 0 0 0 0 4)) δ))) :
    IsOfGroupType (ofExponents (dkdExponent (castK (n := 4) (coreN 0 2 0 0 0 0 4)) δ)) ∨
      ∃ w ∈ witnessesHyp4, EquivalentHere (ofExponents (dkdExponent (castK (n := 4) (coreN 0 2 0 0 0 0 4)) δ)) (wordMatrix 4 w.word) :=
  diagCheck_sound (diagCheckHyp4)
    (gtST_sound eV4 (by decide +kernel) (by decide +kernel) (classCode 4 4) (by decide +kernel) formHyp
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨1, 0⟩) (by decide)
      (by decide +kernel)) δ h0 hM

/-- The recorded witnesses for the core Hyp at order 8. -/
def witnessesHyp8 : List (Witness 8) :=
  []

theorem chunkHyp8_0000 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_0001 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_0010 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_0011 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_0100 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_0101 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_0110 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_0111 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_1000 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_1001 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_1010 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_1011 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_1100 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_1101 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_1110 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkHyp8_1111 : (allVec 3 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem halfHyp8 : (allVec 7 fun v => diagBody (coreN 0 2 0 0 0 0 4) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core Hyp at order 8. -/
theorem diagCheckHyp8 : diagCheck (castK (n := 8) (coreN 0 2 0 0 0 0 4)) (gtST (xorAdd 4) (id) (classCode 4 8)) witnessesHyp8 = true :=
  (diagCheckN_eq (coreN 0 2 0 0 0 0 4) _ _).symm.trans
    (allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons chunkHyp8_0000 chunkHyp8_0001) (allVec_cons chunkHyp8_0010 chunkHyp8_0011)) (allVec_cons (allVec_cons chunkHyp8_0100 chunkHyp8_0101) (allVec_cons chunkHyp8_0110 chunkHyp8_0111))) (allVec_cons (allVec_cons (allVec_cons chunkHyp8_1000 chunkHyp8_1001) (allVec_cons chunkHyp8_1010 chunkHyp8_1011)) (allVec_cons (allVec_cons chunkHyp8_1100 chunkHyp8_1101) (allVec_cons chunkHyp8_1110 chunkHyp8_1111)))) halfHyp8)

/-- The phases over the core Hyp at order 8. -/
theorem diagHyp8 (δ : Fin 8 → ZMod 4) (h0 : δ 0 = 0)
    (hM : FiniteType (ofExponents (dkdExponent (castK (n := 8) (coreN 0 2 0 0 0 0 4)) δ))) :
    IsOfGroupType (ofExponents (dkdExponent (castK (n := 8) (coreN 0 2 0 0 0 0 4)) δ)) ∨
      ∃ w ∈ witnessesHyp8, EquivalentHere (ofExponents (dkdExponent (castK (n := 8) (coreN 0 2 0 0 0 0 4)) δ)) (wordMatrix 8 w.word) :=
  diagCheck_sound (diagCheckHyp8)
    (gtST_sound eV4 (by decide +kernel) (by decide +kernel) (classCode 4 8) (by decide +kernel) formHyp
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨2, 0⟩) (by decide)
      (by decide +kernel)) δ h0 hM

end SymPlGH.Paper.OrderEightFamily
