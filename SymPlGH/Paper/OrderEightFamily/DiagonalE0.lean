module

public import SymPlGH.Paper.OrderEightFamily.FastCheck
public import SymPlGH.Paper.OrderEightFamily.Orbits

/-!
# The phases over the core E0

For the core `b = 012200` with 8 twin classes: every `D K D` with `δ 0 = 0` and finite type is of
group type or equivalent to a recorded orbit representative, by the check of `FastCheck`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper

/-- The recorded witnesses for the core E0 at order 8. -/
def witnessesE08 : List (Witness 8) :=
  [⟨[0, 0, 0, 1, 0, 2, 0, 3], rejected46Word, [0, 4, 2, 6, 1, 3, 5, 7], false⟩,
   ⟨[0, 0, 0, 1, 2, 0, 2, 1], rejected62Word, [0, 1, 2, 5, 7, 3, 4, 6], false⟩,
   ⟨[0, 0, 0, 3, 0, 2, 0, 1], rejected45Word, [0, 4, 2, 6, 1, 7, 5, 3], false⟩,
   ⟨[0, 0, 0, 3, 2, 0, 2, 3], rejected16Word, [0, 1, 5, 2, 3, 7, 4, 6], true⟩,
   ⟨[0, 0, 2, 1, 0, 2, 2, 3], rejected45Word, [2, 6, 0, 4, 3, 5, 7, 1], true⟩,
   ⟨[0, 0, 2, 1, 2, 0, 0, 1], rejected16Word, [0, 1, 5, 6, 7, 3, 4, 2], false⟩,
   ⟨[0, 0, 2, 3, 0, 2, 2, 1], rejected46Word, [1, 5, 3, 7, 0, 2, 4, 6], true⟩,
   ⟨[0, 0, 2, 3, 2, 0, 0, 3], rejected62Word, [0, 1, 6, 5, 3, 7, 4, 2], true⟩,
   ⟨[0, 2, 0, 1, 0, 0, 0, 3], rejected45Word, [0, 4, 2, 6, 5, 3, 1, 7], false⟩,
   ⟨[0, 2, 0, 1, 2, 2, 2, 1], rejected43Word, [0, 2, 3, 7, 6, 4, 1, 5], false⟩,
   ⟨[0, 2, 0, 3, 0, 0, 0, 1], rejected46Word, [0, 4, 2, 6, 5, 7, 1, 3], false⟩,
   ⟨[0, 2, 0, 3, 2, 2, 2, 3], rejected62Word, [2, 3, 4, 7, 1, 5, 6, 0], false⟩,
   ⟨[0, 2, 2, 1, 0, 0, 2, 3], rejected46Word, [1, 5, 3, 7, 4, 6, 0, 2], true⟩,
   ⟨[0, 2, 2, 1, 2, 2, 0, 1], rejected62Word, [2, 3, 0, 7, 5, 1, 6, 4], true⟩,
   ⟨[0, 2, 2, 3, 0, 0, 2, 1], rejected45Word, [2, 6, 0, 4, 7, 1, 3, 5], true⟩,
   ⟨[0, 2, 2, 3, 2, 2, 0, 3], rejected43Word, [0, 6, 3, 7, 2, 4, 5, 1], true⟩,
   ⟨[0, 0, 1, 0, 0, 2, 1, 2], rejected14Word, [0, 1, 3, 4, 6, 2, 5, 7], false⟩,
   ⟨[0, 0, 1, 0, 2, 0, 3, 0], rejected49Word, [0, 3, 1, 7, 5, 2, 4, 6], false⟩,
   ⟨[0, 0, 1, 2, 0, 2, 1, 0], rejected63Word, [0, 4, 1, 7, 6, 2, 5, 3], false⟩,
   ⟨[0, 0, 1, 2, 2, 0, 3, 2], rejected51Word, [0, 1, 5, 2, 4, 7, 3, 6], false⟩,
   ⟨[0, 0, 3, 0, 0, 2, 3, 2], rejected63Word, [0, 4, 1, 3, 2, 6, 5, 7], true⟩,
   ⟨[0, 0, 3, 0, 2, 0, 1, 0], rejected49Word, [0, 1, 3, 5, 7, 6, 4, 2], false⟩,
   ⟨[0, 0, 3, 2, 0, 2, 3, 0], rejected14Word, [0, 1, 7, 4, 2, 6, 5, 3], true⟩,
   ⟨[0, 0, 3, 2, 2, 0, 1, 2], rejected49Word, [1, 2, 0, 6, 4, 3, 5, 7], true⟩,
   ⟨[0, 2, 1, 0, 0, 0, 1, 2], rejected63Word, [0, 4, 3, 5, 2, 6, 7, 1], false⟩,
   ⟨[0, 2, 1, 0, 2, 2, 3, 0], rejected49Word, [2, 3, 1, 7, 5, 4, 6, 0], true⟩,
   ⟨[0, 2, 1, 2, 0, 0, 1, 0], rejected14Word, [0, 5, 7, 4, 6, 2, 1, 3], false⟩,
   ⟨[0, 2, 1, 2, 2, 2, 3, 2], rejected51Word, [1, 2, 6, 3, 5, 0, 4, 7], false⟩,
   ⟨[0, 2, 3, 0, 0, 0, 3, 2], rejected14Word, [0, 3, 5, 4, 6, 2, 7, 1], true⟩,
   ⟨[0, 2, 3, 0, 2, 2, 1, 0], rejected51Word, [0, 3, 7, 2, 4, 1, 5, 6], true⟩,
   ⟨[0, 2, 3, 2, 0, 0, 3, 0], rejected63Word, [0, 4, 5, 7, 2, 6, 1, 3], true⟩,
   ⟨[0, 2, 3, 2, 2, 2, 1, 2], rejected51Word, [2, 3, 7, 0, 6, 5, 1, 4], true⟩,
   ⟨[0, 1, 0, 0, 0, 3, 0, 2], rejected46Word, [0, 4, 2, 6, 3, 5, 7, 1], true⟩,
   ⟨[0, 1, 0, 0, 2, 1, 2, 0], rejected16Word, [0, 3, 7, 2, 5, 1, 4, 6], false⟩,
   ⟨[0, 1, 0, 2, 0, 3, 0, 0], rejected45Word, [0, 4, 2, 6, 7, 5, 3, 1], true⟩,
   ⟨[0, 1, 0, 2, 2, 1, 2, 2], rejected62Word, [1, 2, 7, 6, 4, 0, 5, 3], true⟩,
   ⟨[0, 1, 2, 0, 0, 3, 2, 2], rejected45Word, [1, 5, 3, 7, 6, 4, 2, 0], false⟩,
   ⟨[0, 1, 2, 0, 2, 1, 0, 0], rejected62Word, [0, 3, 6, 7, 5, 1, 4, 2], false⟩,
   ⟨[0, 1, 2, 2, 0, 3, 2, 0], rejected46Word, [2, 6, 0, 4, 5, 3, 1, 7], false⟩,
   ⟨[0, 1, 2, 2, 2, 1, 0, 2], rejected43Word, [0, 6, 1, 5, 2, 4, 3, 7], false⟩,
   ⟨[0, 3, 0, 0, 0, 1, 0, 2], rejected45Word, [0, 4, 2, 6, 3, 1, 7, 5], true⟩,
   ⟨[0, 3, 0, 0, 2, 3, 2, 0], rejected62Word, [0, 3, 2, 7, 1, 5, 4, 6], true⟩,
   ⟨[0, 3, 0, 2, 0, 1, 0, 0], rejected46Word, [0, 4, 2, 6, 7, 1, 3, 5], true⟩,
   ⟨[0, 3, 0, 2, 2, 3, 2, 2], rejected43Word, [0, 2, 1, 5, 6, 4, 7, 3], true⟩,
   ⟨[0, 3, 2, 0, 0, 1, 2, 2], rejected46Word, [2, 6, 0, 4, 1, 7, 5, 3], false⟩,
   ⟨[0, 3, 2, 0, 2, 3, 0, 0], rejected16Word, [0, 3, 7, 6, 1, 5, 4, 2], true⟩,
   ⟨[0, 3, 2, 2, 0, 1, 2, 0], rejected45Word, [1, 5, 3, 7, 2, 0, 6, 4], false⟩,
   ⟨[0, 3, 2, 2, 2, 3, 0, 2], rejected62Word, [1, 2, 3, 6, 0, 4, 5, 7], false⟩,
   ⟨[0, 1, 1, 1, 0, 3, 1, 3], rejected42Word, [0, 4, 2, 6, 3, 1, 5, 7], false⟩,
   ⟨[0, 1, 1, 1, 2, 1, 3, 1], rejected53Word, [0, 2, 3, 7, 5, 1, 4, 6], false⟩,
   ⟨[0, 1, 1, 3, 0, 3, 1, 1], rejected67Word, [0, 4, 2, 6, 7, 1, 5, 3], false⟩,
   ⟨[0, 1, 1, 3, 2, 1, 3, 3], rejected53Word, [2, 4, 3, 7, 5, 1, 6, 0], true⟩,
   ⟨[0, 1, 3, 1, 0, 3, 3, 3], rejected67Word, [0, 4, 2, 6, 5, 7, 3, 1], true⟩,
   ⟨[0, 1, 3, 1, 2, 1, 1, 1], rejected53Word, [0, 6, 1, 5, 7, 3, 4, 2], false⟩,
   ⟨[0, 1, 3, 3, 0, 3, 3, 1], rejected42Word, [0, 4, 2, 6, 5, 3, 7, 1], true⟩,
   ⟨[0, 1, 3, 3, 2, 1, 1, 3], rejected53Word, [1, 3, 2, 6, 4, 0, 5, 7], true⟩,
   ⟨[0, 3, 1, 1, 0, 1, 1, 3], rejected67Word, [0, 4, 2, 6, 3, 5, 1, 7], false⟩,
   ⟨[0, 3, 1, 1, 2, 3, 3, 1], rejected53Word, [2, 0, 3, 7, 1, 5, 6, 4], false⟩,
   ⟨[0, 3, 1, 3, 0, 1, 1, 1], rejected42Word, [0, 4, 2, 6, 7, 5, 1, 3], false⟩,
   ⟨[0, 3, 1, 3, 2, 3, 3, 3], rejected53Word, [0, 6, 3, 7, 1, 5, 4, 2], true⟩,
   ⟨[0, 3, 3, 1, 0, 1, 3, 3], rejected42Word, [0, 4, 2, 6, 1, 7, 3, 5], true⟩,
   ⟨[0, 3, 3, 1, 2, 3, 1, 1], rejected53Word, [1, 7, 2, 6, 0, 4, 5, 3], false⟩,
   ⟨[0, 3, 3, 3, 0, 1, 3, 1], rejected67Word, [0, 4, 2, 6, 1, 3, 7, 5], true⟩,
   ⟨[0, 3, 3, 3, 2, 3, 1, 3], rejected53Word, [0, 2, 1, 5, 3, 7, 4, 6], true⟩]

theorem chunkE08_0000 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE08_0001 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE08_0010 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE08_0011 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE08_0100 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE08_0101 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE08_0110 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE08_0111 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE08_1000 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE08_1001 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE08_1010 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE08_1011 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE08_1100 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE08_1101 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE08_1110 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE08_1111 : (allVec 3 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem halfE08 : (allVec 7 fun v => diagBody (coreN 0 1 2 2 0 0 8) (fun _ _ => false) witnessesE08 (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core E0 at order 8. -/
theorem diagCheckE08 : diagCheck (castK (n := 8) (coreN 0 1 2 2 0 0 8)) (fun _ _ => false) witnessesE08 = true :=
  (diagCheckN_eq (coreN 0 1 2 2 0 0 8) _ _).symm.trans
    (allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons chunkE08_0000 chunkE08_0001) (allVec_cons chunkE08_0010 chunkE08_0011)) (allVec_cons (allVec_cons chunkE08_0100 chunkE08_0101) (allVec_cons chunkE08_0110 chunkE08_0111))) (allVec_cons (allVec_cons (allVec_cons chunkE08_1000 chunkE08_1001) (allVec_cons chunkE08_1010 chunkE08_1011)) (allVec_cons (allVec_cons chunkE08_1100 chunkE08_1101) (allVec_cons chunkE08_1110 chunkE08_1111)))) halfE08)

/-- The phases over the core E0 at order 8. -/
theorem diagE08 (δ : Fin 8 → ZMod 4) (h0 : δ 0 = 0)
    (hM : FiniteType (ofExponents (dkdExponent (castK (n := 8) (coreN 0 1 2 2 0 0 8)) δ))) :
    IsOfGroupType (ofExponents (dkdExponent (castK (n := 8) (coreN 0 1 2 2 0 0 8)) δ)) ∨
      ∃ w ∈ witnessesE08, EquivalentHere (ofExponents (dkdExponent (castK (n := 8) (coreN 0 1 2 2 0 0 8)) δ)) (wordMatrix 8 w.word) :=
  diagCheck_sound (diagCheckE08)
    (fun _ _ h => absurd h (by decide)) δ h0 hM

end SymPlGH.Paper.OrderEightFamily
