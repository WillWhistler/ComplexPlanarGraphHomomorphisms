module

public import SymPlGH.Decision.Compile.Bal.OddCol.SizeInts

/-!
# The declared slots of the odd branch within the integers

Theorem 45.2 with Theorem 44.4 and Lemma 43.8: the declared
slots of the odd branch (`oddDecl`: the palette and the encodings of the sorts) are within the word bound `dG` and the
literal bound `Lt` when the palette rows `n^(4·len)`, the encoding rows `litQ^k` (`k ≤ h`) and `litQ` are at most `dG`
and the literal columns of the palette have size at most `Lt` (`within_oddDecl`). At a certificate with at most
`x.1` two-power labels these rows are at most `oDeclX x = q^(h + 3)` (`within_oddDecl_of_inputs`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OddPal
open SymPlGH.Decision.Branch SymPlGH.Decision.Run SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

/-- **The rows of the declared slots** at the integers `x`: `q^(h + 3)`. -/
def oDeclX (x : OddInts) : ℕ := oQ x ^ (x.2.1 + 3)

/-- The number of reference letters of a sort index is at most `h`. -/
theorem sortKi_le (h i : ℕ) (hi : i < 2 * h) : sortKi h i ≤ h := by
  unfold sortKi
  split_ifs <;> omega

/-- The palette state of the `k`-th odd generator is boxed as a column of the size of its sorts. -/
theorem boxed_palStateD (cc : CycCode) [NeZero cc.2.2.1] (k : ℕ) :
    Boxed (cc.2.2.1 ^ (repDeg cc * ((oddGens cc).getD k .unit).len)) 1 (palStateD cc k) := by
  have h := SymPlGH.Decision.Diagram.boxed_flat (C := litC cc) ((oddGens cc).getD k .unit).len 0
    (fun ys _ => ogState cc (repDeg cc) ((oddGens cc).getD k .unit) ys)
  have e₁ : Fintype.card (litC cc) = cc.2.2.1 ^ repDeg cc := by simp [litC]
  rw [e₁, pow_zero, ← pow_mul] at h
  exact h

/-- **The declared slots are within the bounds** `dG` and `Lt`. -/
theorem within_oddDecl (cc : CycCode) [NeZero cc.2.2.1] (iota : OddSort (2 ^ (cc.1 + 1)) → FM)
    (hio : ∀ y, Boxed (litQ cc ^ sortK cc y) (litQ cc) (iota y)) {dG Lt : ℕ}
    (hdP : ∀ g ∈ oddGens cc, cc.2.2.1 ^ (repDeg cc * g.len) ≤ dG) (hdI : litQ cc ^ (2 ^ (cc.1 + 1)) ≤ dG)
    (hq : litQ cc ≤ dG) (hone : 1 ≤ dG)
    (hlit : ∀ g ∈ oddGens cc, tyNorm (.list (.list Prog.numT)) (oddPalState cc g).2.2 ≤ Lt) :
    ∀ h ∈ oddDecl cc iota, h.Within dG Lt := by
  have hn : 1 ≤ cc.2.2.1 := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hq1 : 1 ≤ litQ cc := Nat.one_le_pow _ _ hn
  intro h hh
  rcases List.mem_append.1 hh with hh | hh
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hh
    have hk := List.mem_zipIdx hp
    obtain ⟨-, hk2, hk3⟩ := hk
    have hlen : p.2 < (oddGens cc).length := by
      simp only [OddPal.oddPal, List.length_map] at hk2
      omega
    have hg : p.1 = oddPalState cc ((oddGens cc).getD p.2 .unit) := by
      rw [hk3]
      simp only [OddPal.oddPal, List.getElem_map, List.getD_eq_getElem _ _ hlen, Nat.sub_zero]
    have hgm : (oddGens cc).getD p.2 .unit ∈ oddGens cc := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    refine ⟨?_, ?_, ?_, fun l hl => ?_⟩
    · show p.1.1 ≤ dG
      rw [hg]
      exact hdP _ hgm
    · show p.1.2.1 ≤ dG
      rw [hg]
      exact hone
    · show Boxed p.1.1 p.1.2.1 (palStateD cc p.2)
      rw [hg]
      exact boxed_palStateD cc p.2
    · have hl' : l = p.1.2.2 := (Option.some.inj hl).symm
      rw [hl', hg]
      exact hlit _ hgm
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hh
    have hi' := List.mem_range.1 hi
    refine ⟨?_, hq, ?_, fun l hl => by cases hl⟩
    · show litQ cc ^ sortKi (2 ^ (cc.1 + 1)) i ≤ dG
      exact (Nat.pow_le_pow_right hq1 (sortKi_le _ i hi')).trans hdI
    · show Boxed (litQ cc ^ sortKi (2 ^ (cc.1 + 1)) i) (litQ cc) (iota (sortOfIdx cc i))
      rw [← sortK_sortOfIdx (cc := cc) hi']
      exact hio _

/-- **The declared slots of the inputs are within `oDeclX x`** and the literal bound `Lt`, at a certificate with at
most `x.1` two-power labels. -/
theorem within_oddDecl_of_inputs {x : OddInts} (cc : CycCode) [NeZero cc.2.2.1]
    (iota : OddSort (2 ^ (cc.1 + 1)) → FM) (hio : ∀ y, Boxed (litQ cc ^ sortK cc y) (litQ cc) (iota y))
    (hn : cc.2.2.1 ≤ x.1) (hh : 2 ^ (cc.1 + 1) = x.2.1) {dG Lt : ℕ} (hdG : oDeclX x ≤ dG)
    (hlit : ∀ g ∈ oddGens cc, tyNorm (.list (.list Prog.numT)) (oddPalState cc g).2.2 ≤ Lt) :
    ∀ h ∈ oddDecl cc iota, h.Within dG Lt := by
  have hn1 : 1 ≤ cc.2.2.1 := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hlq : litQ cc ≤ oQ x := by
    show cc.2.2.1 ^ 4 ≤ x.1 ^ 4
    exact Nat.pow_le_pow_left hn 4
  have hq1 : 1 ≤ oQ x := (Nat.one_le_pow _ _ hn1).trans hlq
  have hpow : ∀ m, m ≤ x.2.1 + 3 → oQ x ^ m ≤ dG := fun m hm =>
    (Nat.pow_le_pow_right hq1 hm).trans hdG
  refine within_oddDecl cc iota hio (fun g _ => ?_) ?_ ?_ ?_ hlit
  · have h3 : g.len ≤ 3 := by cases g <;> simp [OGen.len]
    calc cc.2.2.1 ^ (repDeg cc * g.len) = (cc.2.2.1 ^ 4) ^ g.len := by rw [← pow_mul]; rfl
      _ ≤ oQ x ^ g.len := Nat.pow_le_pow_left hlq _
      _ ≤ dG := hpow _ (by omega)
  · rw [hh]
    exact (Nat.pow_le_pow_left hlq _).trans (hpow _ (by omega))
  · exact (le_of_eq (pow_one _).symm |>.trans (Nat.pow_le_pow_left hlq 1)).trans (hpow 1 (by omega))
  · exact hq1.trans (le_of_eq (pow_one _).symm) |>.trans (hpow 1 (by omega))

end SymPlGH.Decision.Compile.Bal.OddCol
