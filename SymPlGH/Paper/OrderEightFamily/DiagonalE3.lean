module

public import SymPlGH.Paper.OrderEightFamily.FastCheck
public import SymPlGH.Paper.OrderEightFamily.Orbits

/-!
# The phases over the core E3

For the core `b = 312200` with 8 twin classes: every `D K D` with `δ 0 = 0` and finite type is of
group type or equivalent to a recorded orbit representative, by the check of `FastCheck`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper

/-- The recorded witnesses for the core E3 at order 8. -/
def witnessesE38 : List (Witness 8) :=
  [⟨[0, 0, 0, 1, 0, 2, 0, 3], rejected05Word, [3, 7, 1, 5, 0, 2, 4, 6], true⟩,
   ⟨[0, 0, 0, 1, 2, 0, 2, 1], rejected70Word, [3, 0, 1, 4, 2, 6, 7, 5], true⟩,
   ⟨[0, 0, 0, 3, 0, 2, 0, 1], rejected05Word, [0, 4, 6, 2, 1, 3, 5, 7], true⟩,
   ⟨[0, 0, 0, 3, 2, 0, 2, 3], familyClass3Word, [0, 1, 5, 2, 3, 7, 4, 6], true⟩,
   ⟨[0, 0, 2, 1, 0, 2, 2, 3], rejected05Word, [2, 6, 0, 4, 3, 5, 7, 1], true⟩,
   ⟨[0, 0, 2, 1, 2, 0, 0, 1], familyClass4Word, [0, 6, 1, 5, 3, 7, 2, 4], false⟩,
   ⟨[0, 0, 2, 3, 0, 2, 2, 1], rejected05Word, [1, 5, 7, 3, 2, 4, 6, 0], true⟩,
   ⟨[0, 0, 2, 3, 2, 0, 0, 3], rejected70Word, [0, 1, 6, 5, 3, 7, 4, 2], true⟩,
   ⟨[0, 2, 0, 1, 0, 0, 0, 3], rejected05Word, [0, 4, 6, 2, 5, 7, 1, 3], true⟩,
   ⟨[0, 2, 0, 1, 2, 2, 2, 1], familyClass3Word, [1, 2, 6, 3, 4, 0, 5, 7], true⟩,
   ⟨[0, 2, 0, 3, 0, 0, 0, 1], rejected05Word, [3, 7, 1, 5, 4, 6, 0, 2], true⟩,
   ⟨[0, 2, 0, 3, 2, 2, 2, 3], rejected70Word, [1, 2, 7, 6, 4, 0, 5, 3], true⟩,
   ⟨[0, 2, 2, 1, 0, 0, 2, 3], rejected05Word, [1, 5, 7, 3, 6, 0, 2, 4], true⟩,
   ⟨[0, 2, 2, 1, 2, 2, 0, 1], rejected70Word, [2, 3, 0, 7, 5, 1, 6, 4], true⟩,
   ⟨[0, 2, 2, 3, 0, 0, 2, 1], rejected05Word, [2, 6, 0, 4, 7, 1, 3, 5], true⟩,
   ⟨[0, 2, 2, 3, 2, 2, 0, 3], familyClass5Word, [0, 6, 3, 7, 2, 4, 5, 1], true⟩,
   ⟨[0, 0, 1, 0, 0, 2, 1, 2], rejected69Word, [0, 4, 1, 3, 6, 2, 7, 5], false⟩,
   ⟨[0, 0, 1, 0, 2, 0, 3, 0], rejected09Word, [0, 3, 1, 5, 7, 6, 4, 2], true⟩,
   ⟨[0, 0, 1, 2, 0, 2, 1, 0], familyClass1Word, [0, 4, 1, 7, 6, 2, 3, 5], false⟩,
   ⟨[0, 0, 1, 2, 2, 0, 3, 2], rejected38Word, [0, 1, 5, 6, 4, 7, 3, 2], true⟩,
   ⟨[0, 0, 3, 0, 0, 2, 3, 2], familyClass2Word, [0, 4, 1, 3, 2, 6, 7, 5], true⟩,
   ⟨[0, 0, 3, 0, 2, 0, 1, 0], rejected09Word, [0, 1, 3, 7, 5, 2, 4, 6], true⟩,
   ⟨[0, 0, 3, 2, 0, 2, 3, 0], rejected68Word, [0, 4, 1, 7, 2, 6, 5, 3], true⟩,
   ⟨[0, 0, 3, 2, 2, 0, 1, 2], rejected09Word, [2, 1, 7, 3, 5, 0, 6, 4], true⟩,
   ⟨[0, 2, 1, 0, 0, 0, 1, 2], familyClass1Word, [0, 4, 3, 5, 2, 6, 1, 7], false⟩,
   ⟨[0, 2, 1, 0, 2, 2, 3, 0], rejected09Word, [2, 3, 5, 1, 7, 4, 6, 0], true⟩,
   ⟨[0, 2, 1, 2, 0, 0, 1, 0], rejected69Word, [0, 4, 5, 7, 6, 2, 3, 1], false⟩,
   ⟨[0, 2, 1, 2, 2, 2, 3, 2], rejected38Word, [2, 1, 5, 4, 6, 3, 7, 0], true⟩,
   ⟨[0, 2, 3, 0, 0, 0, 3, 2], rejected68Word, [0, 4, 3, 5, 6, 2, 7, 1], true⟩,
   ⟨[0, 2, 3, 0, 2, 2, 1, 0], rejected38Word, [0, 3, 7, 2, 4, 5, 1, 6], true⟩,
   ⟨[0, 2, 3, 2, 0, 0, 3, 0], familyClass2Word, [0, 4, 5, 7, 2, 6, 3, 1], true⟩,
   ⟨[0, 2, 3, 2, 2, 2, 1, 2], rejected38Word, [2, 3, 7, 0, 6, 1, 5, 4], true⟩,
   ⟨[0, 1, 0, 0, 0, 3, 0, 2], rejected05Word, [1, 5, 3, 7, 0, 6, 4, 2], true⟩,
   ⟨[0, 1, 0, 0, 2, 1, 2, 0], familyClass4Word, [0, 2, 3, 7, 1, 5, 6, 4], false⟩,
   ⟨[0, 1, 0, 2, 0, 3, 0, 0], rejected05Word, [0, 4, 2, 6, 7, 5, 3, 1], true⟩,
   ⟨[0, 1, 0, 2, 2, 1, 2, 2], rejected70Word, [2, 1, 4, 5, 7, 3, 6, 0], true⟩,
   ⟨[0, 1, 2, 0, 0, 3, 2, 2], rejected05Word, [2, 6, 4, 0, 5, 3, 1, 7], true⟩,
   ⟨[0, 1, 2, 0, 2, 1, 0, 0], rejected70Word, [1, 0, 3, 4, 6, 2, 5, 7], true⟩,
   ⟨[0, 1, 2, 2, 0, 3, 2, 0], rejected05Word, [3, 7, 5, 1, 2, 0, 6, 4], true⟩,
   ⟨[0, 1, 2, 2, 2, 1, 0, 2], familyClass3Word, [1, 0, 4, 7, 6, 2, 5, 3], true⟩,
   ⟨[0, 3, 0, 0, 0, 1, 0, 2], rejected05Word, [0, 4, 2, 6, 3, 1, 7, 5], true⟩,
   ⟨[0, 3, 0, 0, 2, 3, 2, 0], rejected70Word, [0, 3, 2, 7, 1, 5, 4, 6], true⟩,
   ⟨[0, 3, 0, 2, 0, 1, 0, 0], rejected05Word, [1, 5, 3, 7, 4, 2, 0, 6], true⟩,
   ⟨[0, 3, 0, 2, 2, 3, 2, 2], familyClass5Word, [0, 2, 1, 5, 6, 4, 7, 3], true⟩,
   ⟨[0, 3, 2, 0, 0, 1, 2, 2], rejected05Word, [3, 7, 5, 1, 6, 4, 2, 0], true⟩,
   ⟨[0, 3, 2, 0, 2, 3, 0, 0], familyClass3Word, [0, 3, 7, 6, 1, 5, 4, 2], true⟩,
   ⟨[0, 3, 2, 2, 0, 1, 2, 0], rejected05Word, [2, 6, 4, 0, 1, 7, 5, 3], true⟩,
   ⟨[0, 3, 2, 2, 2, 3, 0, 2], rejected70Word, [3, 2, 5, 6, 0, 4, 7, 1], true⟩,
   ⟨[0, 1, 1, 1, 0, 3, 1, 3], rejected69Word, [1, 5, 0, 6, 3, 7, 2, 4], false⟩,
   ⟨[0, 1, 1, 1, 2, 1, 3, 1], rejected09Word, [3, 0, 2, 6, 4, 5, 7, 1], true⟩,
   ⟨[0, 1, 1, 3, 0, 3, 1, 1], familyClass2Word, [1, 5, 0, 6, 7, 3, 2, 4], true⟩,
   ⟨[0, 1, 1, 3, 2, 1, 3, 3], rejected38Word, [1, 0, 4, 3, 5, 2, 6, 7], true⟩,
   ⟨[0, 1, 3, 1, 0, 3, 3, 3], familyClass1Word, [1, 5, 0, 2, 3, 7, 6, 4], false⟩,
   ⟨[0, 1, 3, 1, 2, 1, 1, 1], rejected09Word, [1, 0, 6, 2, 4, 7, 5, 3], true⟩,
   ⟨[0, 1, 3, 3, 0, 3, 3, 1], rejected68Word, [1, 5, 0, 2, 7, 3, 4, 6], true⟩,
   ⟨[0, 1, 3, 3, 2, 1, 1, 3], rejected09Word, [1, 2, 4, 0, 6, 3, 5, 7], true⟩,
   ⟨[0, 3, 1, 1, 0, 1, 1, 3], familyClass2Word, [1, 5, 2, 4, 3, 7, 0, 6], true⟩,
   ⟨[0, 3, 1, 1, 2, 3, 3, 1], rejected09Word, [3, 2, 0, 4, 6, 1, 7, 5], true⟩,
   ⟨[0, 3, 1, 3, 0, 1, 1, 1], rejected69Word, [1, 5, 2, 4, 7, 3, 0, 6], false⟩,
   ⟨[0, 3, 1, 3, 2, 3, 3, 3], rejected38Word, [1, 2, 6, 7, 5, 0, 4, 3], true⟩,
   ⟨[0, 3, 3, 1, 0, 1, 3, 3], rejected68Word, [1, 5, 4, 6, 7, 3, 0, 2], true⟩,
   ⟨[0, 3, 3, 1, 2, 3, 1, 1], rejected38Word, [3, 0, 4, 1, 7, 6, 2, 5], true⟩,
   ⟨[0, 3, 3, 3, 0, 1, 3, 1], familyClass1Word, [1, 5, 4, 6, 3, 7, 2, 0], false⟩,
   ⟨[0, 3, 3, 3, 2, 3, 1, 3], rejected38Word, [3, 2, 6, 5, 7, 4, 0, 1], true⟩]

theorem chunkE38_0000 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE38_0001 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE38_0010 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE38_0011 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE38_0100 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE38_0101 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE38_0110 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE38_0111 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE38_1000 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE38_1001 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE38_1010 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE38_1011 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE38_1100 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE38_1101 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE38_1110 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE38_1111 : (allVec 3 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem halfE38 : (allVec 7 fun v => diagBody (coreN 3 1 2 2 0 0 8) (fun _ _ => false) witnessesE38 (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core E3 at order 8. -/
theorem diagCheckE38 : diagCheck (castK (n := 8) (coreN 3 1 2 2 0 0 8)) (fun _ _ => false) witnessesE38 = true :=
  (diagCheckN_eq (coreN 3 1 2 2 0 0 8) _ _).symm.trans
    (allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons chunkE38_0000 chunkE38_0001) (allVec_cons chunkE38_0010 chunkE38_0011)) (allVec_cons (allVec_cons chunkE38_0100 chunkE38_0101) (allVec_cons chunkE38_0110 chunkE38_0111))) (allVec_cons (allVec_cons (allVec_cons chunkE38_1000 chunkE38_1001) (allVec_cons chunkE38_1010 chunkE38_1011)) (allVec_cons (allVec_cons chunkE38_1100 chunkE38_1101) (allVec_cons chunkE38_1110 chunkE38_1111)))) halfE38)

/-- The phases over the core E3 at order 8. -/
theorem diagE38 (δ : Fin 8 → ZMod 4) (h0 : δ 0 = 0)
    (hM : FiniteType (ofExponents (dkdExponent (castK (n := 8) (coreN 3 1 2 2 0 0 8)) δ))) :
    IsOfGroupType (ofExponents (dkdExponent (castK (n := 8) (coreN 3 1 2 2 0 0 8)) δ)) ∨
      ∃ w ∈ witnessesE38, EquivalentHere (ofExponents (dkdExponent (castK (n := 8) (coreN 3 1 2 2 0 0 8)) δ)) (wordMatrix 8 w.word) :=
  diagCheck_sound (diagCheckE38)
    (fun _ _ h => absurd h (by decide)) δ h0 hM

end SymPlGH.Paper.OrderEightFamily
