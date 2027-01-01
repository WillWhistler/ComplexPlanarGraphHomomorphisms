module

public import SymPlGH.Paper.OrderEightFamily.FastCheck
public import SymPlGH.Paper.OrderEightFamily.Orbits

/-!
# The phases over the core E2

For the core `b = 212200` with 8 twin classes: every `D K D` with `δ 0 = 0` and finite type is of
group type or equivalent to a recorded orbit representative, by the check of `FastCheck`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper

/-- The recorded witnesses for the core E2 at order 8. -/
def witnessesE28 : List (Witness 8) :=
  [⟨[0, 0, 0, 1, 0, 2, 0, 3], rejected47Word, [0, 4, 2, 6, 1, 3, 5, 7], false⟩,
   ⟨[0, 0, 0, 1, 2, 0, 2, 1], rejected65Word, [0, 1, 5, 2, 3, 7, 4, 6], false⟩,
   ⟨[0, 0, 0, 3, 0, 2, 0, 1], rejected48Word, [0, 4, 2, 6, 1, 7, 5, 3], false⟩,
   ⟨[0, 0, 0, 3, 2, 0, 2, 3], rejected17Word, [0, 1, 5, 2, 7, 3, 4, 6], true⟩,
   ⟨[0, 0, 2, 1, 0, 2, 2, 3], rejected48Word, [2, 6, 0, 4, 3, 5, 7, 1], true⟩,
   ⟨[0, 0, 2, 1, 2, 0, 0, 1], rejected17Word, [0, 1, 5, 6, 3, 7, 4, 2], false⟩,
   ⟨[0, 0, 2, 3, 0, 2, 2, 1], rejected47Word, [1, 5, 3, 7, 4, 6, 0, 2], true⟩,
   ⟨[0, 0, 2, 3, 2, 0, 0, 3], rejected65Word, [0, 1, 5, 6, 7, 3, 4, 2], true⟩,
   ⟨[0, 2, 0, 1, 0, 0, 0, 3], rejected48Word, [0, 4, 2, 6, 5, 3, 1, 7], false⟩,
   ⟨[0, 2, 0, 1, 2, 2, 2, 1], rejected17Word, [1, 0, 4, 3, 6, 2, 5, 7], false⟩,
   ⟨[0, 2, 0, 3, 0, 0, 0, 1], rejected47Word, [0, 4, 2, 6, 5, 7, 1, 3], false⟩,
   ⟨[0, 2, 0, 3, 2, 2, 2, 3], rejected65Word, [1, 0, 4, 7, 6, 2, 5, 3], false⟩,
   ⟨[0, 2, 2, 1, 0, 0, 2, 3], rejected47Word, [1, 5, 3, 7, 0, 2, 4, 6], true⟩,
   ⟨[0, 2, 2, 1, 2, 2, 0, 1], rejected65Word, [1, 0, 4, 3, 2, 6, 5, 7], true⟩,
   ⟨[0, 2, 2, 3, 0, 0, 2, 1], rejected48Word, [2, 6, 0, 4, 7, 1, 3, 5], true⟩,
   ⟨[0, 2, 2, 3, 2, 2, 0, 3], rejected17Word, [1, 0, 4, 7, 2, 6, 5, 3], true⟩,
   ⟨[0, 0, 1, 0, 0, 2, 1, 2], rejected15Word, [0, 4, 1, 3, 6, 2, 5, 7], false⟩,
   ⟨[0, 0, 1, 0, 2, 0, 3, 0], rejected50Word, [0, 3, 7, 1, 5, 6, 4, 2], true⟩,
   ⟨[0, 0, 1, 2, 0, 2, 1, 0], rejected64Word, [0, 4, 1, 7, 6, 2, 3, 5], false⟩,
   ⟨[0, 0, 1, 2, 2, 0, 3, 2], rejected50Word, [3, 2, 6, 0, 4, 1, 7, 5], true⟩,
   ⟨[0, 0, 3, 0, 0, 2, 3, 2], rejected64Word, [0, 4, 1, 3, 2, 6, 7, 5], true⟩,
   ⟨[0, 0, 3, 0, 2, 0, 1, 0], rejected50Word, [0, 1, 5, 3, 7, 2, 4, 6], true⟩,
   ⟨[0, 0, 3, 2, 0, 2, 3, 0], rejected15Word, [0, 4, 1, 7, 2, 6, 5, 3], true⟩,
   ⟨[0, 0, 3, 2, 2, 0, 1, 2], rejected50Word, [2, 1, 5, 3, 7, 4, 6, 0], false⟩,
   ⟨[0, 2, 1, 0, 0, 0, 1, 2], rejected64Word, [0, 4, 3, 5, 2, 6, 1, 7], false⟩,
   ⟨[0, 2, 1, 0, 2, 2, 3, 0], rejected50Word, [2, 3, 7, 1, 5, 0, 6, 4], false⟩,
   ⟨[0, 2, 1, 2, 0, 0, 1, 0], rejected15Word, [0, 4, 5, 7, 6, 2, 1, 3], false⟩,
   ⟨[0, 2, 1, 2, 2, 2, 3, 2], rejected50Word, [3, 0, 4, 2, 6, 5, 7, 1], true⟩,
   ⟨[0, 2, 3, 0, 0, 0, 3, 2], rejected15Word, [0, 4, 3, 5, 6, 2, 7, 1], true⟩,
   ⟨[0, 2, 3, 0, 2, 2, 1, 0], rejected50Word, [1, 2, 6, 0, 4, 7, 5, 3], false⟩,
   ⟨[0, 2, 3, 2, 0, 0, 3, 0], rejected64Word, [0, 4, 5, 7, 2, 6, 3, 1], true⟩,
   ⟨[0, 2, 3, 2, 2, 2, 1, 2], rejected50Word, [1, 0, 4, 2, 6, 3, 5, 7], false⟩,
   ⟨[0, 1, 0, 0, 0, 3, 0, 2], rejected47Word, [0, 4, 2, 6, 3, 5, 7, 1], true⟩,
   ⟨[0, 1, 0, 0, 2, 1, 2, 0], rejected17Word, [0, 3, 7, 2, 1, 5, 4, 6], false⟩,
   ⟨[0, 1, 0, 2, 0, 3, 0, 0], rejected48Word, [0, 4, 2, 6, 7, 5, 3, 1], true⟩,
   ⟨[0, 1, 0, 2, 2, 1, 2, 2], rejected65Word, [2, 1, 5, 4, 3, 7, 6, 0], true⟩,
   ⟨[0, 1, 2, 0, 0, 3, 2, 2], rejected48Word, [1, 5, 3, 7, 2, 0, 6, 4], false⟩,
   ⟨[0, 1, 2, 0, 2, 1, 0, 0], rejected65Word, [0, 3, 7, 6, 1, 5, 4, 2], false⟩,
   ⟨[0, 1, 2, 2, 0, 3, 2, 0], rejected47Word, [2, 6, 0, 4, 5, 3, 1, 7], false⟩,
   ⟨[0, 1, 2, 2, 2, 1, 0, 2], rejected17Word, [1, 2, 6, 7, 4, 0, 5, 3], false⟩,
   ⟨[0, 3, 0, 0, 0, 1, 0, 2], rejected48Word, [0, 4, 2, 6, 3, 1, 7, 5], true⟩,
   ⟨[0, 3, 0, 0, 2, 3, 2, 0], rejected65Word, [0, 3, 7, 2, 5, 1, 4, 6], true⟩,
   ⟨[0, 3, 0, 2, 0, 1, 0, 0], rejected47Word, [0, 4, 2, 6, 7, 1, 3, 5], true⟩,
   ⟨[0, 3, 0, 2, 2, 3, 2, 2], rejected17Word, [1, 2, 6, 3, 0, 4, 5, 7], true⟩,
   ⟨[0, 3, 2, 0, 0, 1, 2, 2], rejected47Word, [2, 6, 0, 4, 1, 7, 5, 3], false⟩,
   ⟨[0, 3, 2, 0, 2, 3, 0, 0], rejected17Word, [0, 3, 7, 6, 5, 1, 4, 2], true⟩,
   ⟨[0, 3, 2, 2, 0, 1, 2, 0], rejected48Word, [1, 5, 3, 7, 6, 4, 2, 0], false⟩,
   ⟨[0, 3, 2, 2, 2, 3, 0, 2], rejected65Word, [2, 1, 5, 0, 7, 3, 6, 4], false⟩,
   ⟨[0, 1, 1, 1, 0, 3, 1, 3], rejected41Word, [0, 4, 2, 6, 3, 1, 5, 7], false⟩,
   ⟨[0, 1, 1, 1, 2, 1, 3, 1], rejected52Word, [0, 3, 2, 1, 7, 5, 4, 6], false⟩,
   ⟨[0, 1, 1, 3, 0, 3, 1, 1], rejected66Word, [0, 4, 2, 6, 7, 1, 5, 3], false⟩,
   ⟨[0, 1, 1, 3, 2, 1, 3, 3], rejected52Word, [2, 3, 4, 1, 7, 5, 6, 0], true⟩,
   ⟨[0, 1, 3, 1, 0, 3, 3, 3], rejected66Word, [0, 4, 2, 6, 5, 7, 3, 1], true⟩,
   ⟨[0, 1, 3, 1, 2, 1, 1, 1], rejected52Word, [0, 1, 6, 3, 5, 7, 4, 2], false⟩,
   ⟨[0, 1, 3, 3, 0, 3, 3, 1], rejected41Word, [0, 4, 2, 6, 5, 3, 7, 1], true⟩,
   ⟨[0, 1, 3, 3, 2, 1, 1, 3], rejected52Word, [1, 2, 7, 4, 6, 0, 5, 3], false⟩,
   ⟨[0, 3, 1, 1, 0, 1, 1, 3], rejected66Word, [0, 4, 2, 6, 3, 5, 1, 7], false⟩,
   ⟨[0, 3, 1, 1, 2, 3, 3, 1], rejected52Word, [2, 3, 0, 5, 7, 1, 6, 4], false⟩,
   ⟨[0, 3, 1, 3, 0, 1, 1, 1], rejected41Word, [0, 4, 2, 6, 7, 5, 1, 3], false⟩,
   ⟨[0, 3, 1, 3, 2, 3, 3, 3], rejected52Word, [0, 3, 6, 5, 7, 1, 4, 2], true⟩,
   ⟨[0, 3, 3, 1, 0, 1, 3, 3], rejected41Word, [0, 4, 2, 6, 1, 7, 3, 5], true⟩,
   ⟨[0, 3, 3, 1, 2, 3, 1, 1], rejected52Word, [1, 2, 3, 0, 6, 4, 5, 7], true⟩,
   ⟨[0, 3, 3, 3, 0, 1, 3, 1], rejected66Word, [0, 4, 2, 6, 1, 3, 7, 5], true⟩,
   ⟨[0, 3, 3, 3, 2, 3, 1, 3], rejected52Word, [0, 1, 2, 7, 5, 3, 4, 6], true⟩]

theorem chunkE28_0000 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE28_0001 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE28_0010 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE28_0011 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE28_0100 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE28_0101 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE28_0110 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE28_0111 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE28_1000 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE28_1001 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE28_1010 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE28_1011 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE28_1100 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE28_1101 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkE28_1110 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkE28_1111 : (allVec 3 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem halfE28 : (allVec 7 fun v => diagBody (coreN 2 1 2 2 0 0 8) (fun _ _ => false) witnessesE28 (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core E2 at order 8. -/
theorem diagCheckE28 : diagCheck (castK (n := 8) (coreN 2 1 2 2 0 0 8)) (fun _ _ => false) witnessesE28 = true :=
  (diagCheckN_eq (coreN 2 1 2 2 0 0 8) _ _).symm.trans
    (allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons chunkE28_0000 chunkE28_0001) (allVec_cons chunkE28_0010 chunkE28_0011)) (allVec_cons (allVec_cons chunkE28_0100 chunkE28_0101) (allVec_cons chunkE28_0110 chunkE28_0111))) (allVec_cons (allVec_cons (allVec_cons chunkE28_1000 chunkE28_1001) (allVec_cons chunkE28_1010 chunkE28_1011)) (allVec_cons (allVec_cons chunkE28_1100 chunkE28_1101) (allVec_cons chunkE28_1110 chunkE28_1111)))) halfE28)

/-- The phases over the core E2 at order 8. -/
theorem diagE28 (δ : Fin 8 → ZMod 4) (h0 : δ 0 = 0)
    (hM : FiniteType (ofExponents (dkdExponent (castK (n := 8) (coreN 2 1 2 2 0 0 8)) δ))) :
    IsOfGroupType (ofExponents (dkdExponent (castK (n := 8) (coreN 2 1 2 2 0 0 8)) δ)) ∨
      ∃ w ∈ witnessesE28, EquivalentHere (ofExponents (dkdExponent (castK (n := 8) (coreN 2 1 2 2 0 0 8)) δ)) (wordMatrix 8 w.word) :=
  diagCheck_sound (diagCheckE28)
    (fun _ _ h => absurd h (by decide)) δ h0 hM

end SymPlGH.Paper.OrderEightFamily
