module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlaceBounds

/-! A polynomial allowance for the insertion of cups (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P)

private theorem placeContext_bound (c : SDiscCtx) :
    recordData.size c.1 ≤ sctxBits.size c ∧ c.1.program.length ≤ sctxBits.size c ∧
    c.2.2.1.length ≤ sctxBits.size c := by
  have hg := length_le_listBitEncodingSize NB c.2.2.1
  have hw := length_le_listBitEncodingSize wordNodeBits c.1.program
  have hr : programBits.size c.1.program ≤ recordData.size c.1 := by
    simp only [recordData, injBits_size, Record.fields, prodBitEncoding_size]
    omega
  have hw₁ := hw.trans hr
  change c.2.2.1.length ≤ LNB.size c.2.2.1 at hg
  simp only [sctxBits, prodBitEncoding_size]
  omega

private theorem placeAbs_bound (ws : WordProgram) (G : List ℕ) (N : ℕ)
    (hN : ws.length ≤ N) (hG : G.length ≤ N) (hW : programBits.size (Cat.plusProgram ws) ≤ N) :
    placeCupBudget Cat ws G + 128 ≤ 100000 * (N + 1)^4 := by
  let B := 1 + N * (2 * N)
  let I := 128 * (N * (8 * N + 24) + 2 + (8 * N + 24) + 100)
  have hL : (Cat.plusProgram ws).length ≤ N := (length_le_listBitEncodingSize wordNodeBits _).trans hW
  have hk : 1 + ws.length * (2 * G.length) ≤ B :=
    Nat.add_le_add_left (Nat.mul_le_mul hN (Nat.mul_le_mul_left _ hG)) _
  have hi : insertAllowance Cat ws (8 * programBits.size (Cat.plusProgram ws) + 24) ≤ I := by
    have hu := Nat.mul_le_mul hL (show 8 * programBits.size (Cat.plusProgram ws) + 24 ≤ 8 * N + 24 by omega)
    unfold insertAllowance splitAllowance I
    omega
  have hprod := Nat.mul_le_mul (Nat.add_le_add_right hk 1) hi
  have hx : 100 + 5 * B + (B + 1) * I + 128 ≤ 100000 * (N + 1)^4 := by
    unfold B I
    ring_nf
    omega
  unfold placeCupBudget
  dsimp only
  omega


theorem placeCupBudget_poly (expansion : Program Record WordProgram recordData programBits)
    (hW : ∀ r, expansion.run r = Cat.plusProgram r.program) :
    ∃ C d : ℕ, ∀ c : SDiscCtx, placeCupBudget Cat c.1.program c.2.2.1 + 128 ≤
      C * (sctxBits.size c + 1)^d := by
  obtain ⟨A,k,h⟩ := expansion.outputSize
  refine ⟨100000 * (A + 2)^4, (k + 1)*4, ?_⟩
  intro c
  obtain ⟨hr,hw,hg⟩ := placeContext_bound c
  let X := (sctxBits.size c + 1) ^ (k + 1)
  have hx : sctxBits.size c + 1 ≤ X := Nat.le_self_pow (by omega) _
  have hp : (sctxBits.size c + 1)^k ≤ X := Nat.pow_le_pow_right (by omega) (by omega)
  have h₁ : programBits.size (Cat.plusProgram c.1.program) ≤ A * X := by
    rw [← hW]
    exact (h _).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.add_le_add_right hr 1) _).trans hp))
  have h₂ := placeAbs_bound Cat c.1.program c.2.2.1 (A * X + X) (by omega) (by omega) (by omega)
  have h₃ : A * X + X + 1 ≤ (A + 2) * X := by rw [Nat.add_mul]; omega
  apply h₂.trans
  apply (Nat.mul_le_mul_left 100000 (Nat.pow_le_pow_left h₃ 4)).trans
  rw [Nat.mul_pow, ← Nat.mul_assoc, pow_mul]


end SymPlGH.Paper.Section14Record
