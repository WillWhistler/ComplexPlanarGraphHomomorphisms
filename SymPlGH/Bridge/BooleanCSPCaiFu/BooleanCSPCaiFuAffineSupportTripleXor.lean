module

public import SymPlGH.Problem.Binary.BinaryAffineSemanticSupport
public import SymPlGH.Problem.Binary.BinaryMatchgateIdentityParity

/-!
# Three-word closure of Boolean affine support

An affine support is a coset, so it is closed under XOR of three
supported words even when its vacuum entry vanishes. This is the
exact support fact used by the zero-vacuum tableau in Cai–Fu
Lemma 3.10.
-/

@[expose] public section

namespace SymPlGH.GHStatement

private theorem binaryWordBits_xor_for_triple
    {n : ℕ} (x y : Fin n → Fin 2) :
    binaryWordBits (binaryXor x y) =
      binaryWordBits x + binaryWordBits y := by
  have bit : ∀ a b : Fin 2,
      (if a + b = 1 then 1 else 0 : ZMod 2) =
        (if a = 1 then 1 else 0) +
          (if b = 1 then 1 else 0) := by decide
  funext i
  exact bit (x i) (y i)

private theorem binaryAffineRowEval_tripleXor
    {n : ℕ} (row : Fin n → ZMod 2)
    (x y z : Fin n → Fin 2) :
    binaryAffineRowEval row
        (binaryXor (binaryXor x y) z) =
      binaryAffineRowEval row x +
        binaryAffineRowEval row y +
          binaryAffineRowEval row z := by
  simp only [binaryAffineRowEval_eq_coefficientLinear,
    binaryWordBits_xor_for_triple, map_add]

/-- Three supported Boolean words of an affine-support signature
have a supported XOR. No nonzero-vacuum hypothesis is needed. -/
theorem IsBinaryAffineSupport.triple_xor
    {K : Type} [Field K]
    (f : SymPlGH.Statement.Signature K 2)
    (h : IsBinaryAffineSupport f)
    (x y z : Fin f.arity → Fin 2)
    (hx : f.table x ≠ 0)
    (hy : f.table y ≠ 0)
    (hz : f.table z ≠ 0) :
    f.table (binaryXor (binaryXor x y) z) ≠ 0 := by
  obtain ⟨rows, hexact⟩ := h
  apply (hexact _).mpr
  intro row hrow
  have hxrow := (hexact x).mp hx row hrow
  have hyrow := (hexact y).mp hy row hrow
  have hzrow := (hexact z).mp hz row hrow
  rw [binaryAffineRowEval_tripleXor,
    hxrow, hyrow, hzrow]
  have hcharacteristic : row.2 + row.2 + row.2 = row.2 := by
    have htwo : ∀ value : ZMod 2, value + value = 0 := by decide
    rw [htwo]
    exact zero_add _
  exact hcharacteristic

end SymPlGH.GHStatement
