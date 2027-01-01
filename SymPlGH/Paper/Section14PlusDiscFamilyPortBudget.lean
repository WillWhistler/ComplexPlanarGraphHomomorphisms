module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlace
public import SymPlGH.Paper.Section14PlusDiscFamilyFold

/-! The token count and payload of a cup placed on an identity port. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
  SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- Duality reverses the ports and changes only the orientation bits. -/
theorem sDualW_size_port (w : List SItem) : swBits.size (sDualW w) = swBits.size w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [swBits, sDualW, WordNode.dualWord, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, lsize_snoc, listBitEncoding_size_cons', sitemBits,
      prodBitEncoding_size, BB, boolBitEncoding_size] at ih ⊢
    rw [ih]

theorem sPortCup_count (t : STerm P) (n : ℕ) (X : List SItem) :
    tokCount ((sPortCup Cat ws t n X).map (Term.stoks (P := P))) ≤ 5 := by
  cases t <;> simp [sPortCup, tokCount, Term.stoks]

/-- Each new identity contributes four times the size of its word. Only the
sum of the two word sizes matters, so the old identity pays for the common part. -/
theorem sPortCup_pay (t : STerm P) (n : ℕ) (X : List SItem) (B : ℕ)
    (h : ∀ w : List SItem, swBits.size (sTakeW Cat ws w n) + swBits.size (sDropW Cat ws w n) ≤
      swBits.size w + B) :
    paySum ((sPortCup Cat ws t n X).map (Term.stoks (P := P))) ≤
      paySum (some (Term.stoks (P := P) t)) + 128 * (B + swBits.size X + 100) := by
  cases t with
  | ident w =>
    have hX : swBits.size (X ++ sDualW X) ≤ swBits.size X + swBits.size X := by
      simpa only [sDualW_size_port] using lsize_append_le sitemBits X (sDualW X)
    have hn : swBits.size [] = 2 := lsize_nil _
    have n0 : NB.size 0 = 0 := rfl
    have n2 : NB.size 2 = 2 := rfl
    have n9 : NB.size 9 = 4 := rfl
    have n10 : NB.size 10 = 4 := rfl
    have n12 : NB.size 12 = 4 := rfl
    specialize h w
    simp only [sPortCup, Option.map_some, Term.stoks, List.cons_append, List.nil_append, paySum,
      Option.getD_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zeroLen, dtokBits,
      prodBitEncoding_size, lsize_singleton, lsize_nil, optionBitEncoding_size_some, optionBitEncoding_size_none,
      spieceBits, injBits_size, SPiece.fields, sKinds, sCupPiece, pieceKindCode, hn, n0, n2, n9, n10, n12]
    omega
  | atom _ | comp _ _ | tensor _ _ => exact Nat.zero_le _


end SymPlGH.Paper.Section14Record
