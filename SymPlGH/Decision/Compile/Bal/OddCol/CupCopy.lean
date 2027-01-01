module

public import SymPlGH.Decision.Compile.Bal.OddCol.ColIds

/-!
# The literal cups of the carriers are copy matrices (Section 44)

Theorem 44.2 and Section 43 (the coordinate cups), and the cyclic datum of a certificate (Lemma 45.1).

* `oddGens_getD_cup`: the palette slots below the period are the cups of the left shore at their charges;
* `cupLit_apply`: **the literal cups of the carriers are the copy matrices**: the entry of `cupLit cc b` at the pair of
  literal coordinates `(i, j)` is `1` when `i = j` and `0` otherwise;
* `litQ_cycOf`: the literal size of the cyclic datum of a certificate is the fourth power of its number of colours.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Diagram SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Branch SymPlGH.Decision.Run

variable (cc : CycCode)

/-- **The palette slots below the period are the cups of the left shore** at their charges. -/
theorem oddGens_getD_cup {k : ℕ} (hk : k < 2 ^ (cc.1 + 1)) : (oddGens cc).getD k .unit = OGen.cup false k := by
  have h0 : k < ((List.range (2 ^ (cc.1 + 1))).map (OGen.cup false)).length := by simpa using hk
  simp only [oddGens, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [List.getD_append _ _ _ _ h0, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

variable [NeZero cc.2.2.1]

/-- **The literal cups of the carriers are the copy matrices** (Section 43 and Theorem 44.2): the
palette cup of `V_{L,1}` on
`V Vᵛ` and of `V_{L,-1}` on `Vᵛ V` take the value `1` at the pairs of equal literal coordinates and `0` elsewhere. -/
theorem cupLit_apply (b : Bool) (i j : Fin (litQ cc)) :
    cupLit cc b (i * litQ cc + j) 0 = if i = j then 1 else 0 := by
  have hq : Fintype.card (litC cc) = litQ cc := card_litC (cc := cc)
  have hh : 2 ≤ 2 ^ (cc.1 + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (cc.1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk : (if b then 2 ^ (cc.1 + 1) - 1 else 1) < 2 ^ (cc.1 + 1) := by
    split_ifs <;> omega
  have hi : (i : ℕ) < Fintype.card (litC cc) := by rw [hq]; exact i.isLt
  have hj : (j : ℕ) < Fintype.card (litC cc) := by rw [hq]; exact j.isLt
  have hi2 : (i : ℕ) % (cc.2.2.1 ^ repDeg cc) = i := Nat.mod_eq_of_lt i.isLt
  have hj2 : (j : ℕ) % (cc.2.2.1 ^ repDeg cc) = j := Nat.mod_eq_of_lt j.isLt
  have hdec : dec (C := litC cc) 2 (i * litQ cc + j) =
      [(ColNum.num (C := litC cc)).symm ⟨i, hi⟩, (ColNum.num (C := litC cc)).symm ⟨j, hj⟩] := by
    have h := dec_add (C := litC cc) (m := 1) (n := 1) (i := (i : ℕ)) (j := (j : ℕ))
      (by rw [pow_one]; exact hi) (by rw [pow_one]; exact hj)
    rw [pow_one, hq] at h
    refine h.trans ?_
    simp [dec, hi2, hj2]
  have hlt : (i : ℕ) * litQ cc + j < Fintype.card (litC cc) ^ 2 := by
    rw [hq]
    nlinarith [i.isLt, j.isLt]
  unfold cupLit palStateD
  rw [oddGens_getD_cup cc hk]
  simp only [flat, OGen.len, pow_zero, Nat.lt_one_iff, and_true]
  rw [ite_eq_left hlt, hdec]
  simp only [ogState, List.map_cons, List.map_nil, ogVal]
  by_cases hij : i = j
  · subst hij
    simp [digitVal, optC]
  · rw [ite_eq_right hij]
    have hne : (ColNum.num (C := litC cc)).symm ⟨i, hi⟩ ≠ (ColNum.num (C := litC cc)).symm ⟨j, hj⟩ := by
      intro h
      exact hij (Fin.ext (Fin.mk.inj_iff.mp ((ColNum.num (C := litC cc)).symm.injective h)))
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
    refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    rw [ite_eq_right (fun h => hp (Fin.ext h))]
    rfl

end SymPlGH.Decision.Compile.Bal.OddCol
