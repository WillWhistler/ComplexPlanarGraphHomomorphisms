module

public import SymPlGH.Evaluation.Odd.Record.FrobNewCodes

/-!
# The blocks of the two outer codes through a carrier commute (Lemma 13.19 and Theorem 15.11)

Theorem 15.11 (the two outer codes cross literally), Lemma 13.19 (the passages of
a carrier braid with the crossings).

For a carrier of a family of codes whose crossing of `s` through `t` is the literal exchange, the half-braid of the
two passages says that their blocks commute (`FrobCodeFamily.Carrier.blocks_comm_of_literal`). The two outer codes of
a support pair cross literally, so the blocks of the passages of the old codes `false` and `true` through any carrier
of the family of the new codes commute (`FrobNewCodes.oldBlocks_comm`): the two orders `P_L P_R` and `P_R P_L` of the
old pair block agree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Kronecker

namespace FrobCodeFamilyLiteral

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **Literal crossings make the blocks commute**: if the crossing of `s` through `t` has the blocks
`[e = i]`, the blocks of the passages of `s` and `t` through a carrier commute. -/
theorem blocks_comm_of_literal (Cr : F.Carrier Y) (s t : σ)
    (hC : ∀ e i, passageBlock (F.T s t) e i = if e = i then 1 else 0) (u p : (F.code s).H) (v q : (F.code t).H) :
    passageBlock (Cr.pass s) u p * passageBlock (Cr.pass t) v q =
      passageBlock (Cr.pass t) v q * passageBlock (Cr.pass s) u p := by
  have hent : ∀ a b c d, F.T s t (a, b) (c, d) = if b = c ∧ a = d then 1 else 0 := by
    intro a b c d
    have e := congrFun (congrFun (hC b c) a) d
    simp only [passageBlock] at e
    rw [e]
    by_cases h1 : b = c
    · by_cases h2 : a = d
      · simp [h1, h2, Matrix.one_apply]
      · simp [h1, h2]
    · simp [h1]
  have hb := Cr.braid s t p u q v
  have hL : (∑ i : (F.code s).H × (F.code t).H, F.T s t (v, u) i •
      (passageBlock (Cr.pass s) i.1 p * passageBlock (Cr.pass t) i.2 q)) =
      passageBlock (Cr.pass s) u p * passageBlock (Cr.pass t) v q := by
    rw [Fintype.sum_eq_single (u, v)]
    · rw [hent]; simp
    · rintro ⟨a, b⟩ h
      rw [hent, ite_eq_right fun hh => h (by rw [hh.1, hh.2]), zero_smul]
  have hR : (∑ j : (F.code t).H × (F.code s).H, F.T s t j (p, q) •
      (passageBlock (Cr.pass t) v j.1 * passageBlock (Cr.pass s) u j.2)) =
      passageBlock (Cr.pass t) v q * passageBlock (Cr.pass s) u p := by
    rw [Fintype.sum_eq_single (q, p)]
    · rw [hent]; simp
    · rintro ⟨a, b⟩ h
      rw [hent, ite_eq_right fun hh => h (by rw [← hh.1, hh.2]), zero_smul]
  rw [← hL, ← hR]
  exact hb

end FrobCodeFamilyLiteral

namespace FrobNewCodes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} (N : FrobNewCodes S)

/-- **The blocks of the two old codes through a carrier of the family commute** (Section 15): the outer codes
`false` and `true` cross literally. -/
theorem oldBlocks_comm {Y : Type} [Fintype Y] [DecidableEq Y] (Cr : N.family.Carrier Y)
    (u p : (N.family.code (Sum.inl false)).H) (v w : (N.family.code (Sum.inl true)).H) :
    passageBlock (Cr.pass (Sum.inl false)) u p * passageBlock (Cr.pass (Sum.inl true)) v w =
      passageBlock (Cr.pass (Sum.inl true)) v w * passageBlock (Cr.pass (Sum.inl false)) u p :=
  FrobCodeFamilyLiteral.blocks_comm_of_literal Cr (Sum.inl false) (Sum.inl true)
    (fun e i => coordinateCodeExchange_block e i) u p v w

end FrobNewCodes

end SymPlGH.Evaluation.Odd.Record
