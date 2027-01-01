module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapRootGram
public import SymPlGH.Evaluation.Odd.Record.Cap.CapChi

/-!
# The matrix of the spine as the value at the unit of the prefix expression

Lemmas 13.27 and 15.23. The prefix of a chain of layers of depth `j`
(`spinePrefix`) keeps its first `j` layers and ends with an identity; its labels (`spinePrefixLabels`) are those of the
chain, the final identity carrying the label of the comp node after the last layer kept. When the comp-node
labels of the chain are `1` (`tailOne`), the matrix of the spine of depth `j` is the value at the unit of the
prefix at these labels (`spineMat_eq_termX_prefix`): the label condition of a layer, `top rest · top m = ℓ`, is
the composite rule of the prefix, and the final identity at the label `1` is the identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The prefix of depth `j`** of a chain of layers. -/
def spinePrefix : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v → ℕ →
    Σ w : List (Fin R.letters), Expr R.signature u w
  | _, _, .comp m rest, j + 1 => ⟨(spinePrefix rest j).1, .comp m (spinePrefix rest j).2⟩
  | u, _, _, _ => ⟨u, .id u⟩

/-- **The labels of the prefix**: those of the chain, the final identity carrying the top label of the rest. -/
def spinePrefixLabels : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v), Expr.Labels R.Perms R.readerCount c →
    ∀ j : ℕ, Expr.Labels R.Perms R.readerCount (R.spinePrefix c j).2
  | _, _, .comp _ rest, ℓ, j + 1 => (ℓ.1, ℓ.2.1, spinePrefixLabels rest ℓ.2.2 j)
  | _, _, .comp _ _, ℓ, 0 => show R.Perms from ℓ.1
  | _, _, .coupon _, g, _ => show R.Perms from g
  | _, _, .id _, g, _ => show R.Perms from g
  | _, _, .read _, ℓ, _ => show R.Perms from ℓ.1
  | _, _, .tensor _ _, ℓ, _ => show R.Perms from ℓ.1

/-- The words of the prefix and of the matrix of the spine agree. -/
theorem spinePrefix_fst : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (j : ℕ), (R.spinePrefix c j).1 = (R.spineMat laws c ℓ j).1
  | _, _, .comp _ rest, ℓ, j + 1 => spinePrefix_fst rest ℓ.2.2 j
  | _, _, .comp _ _, _, 0 => rfl
  | _, _, .coupon _, _, 0 => rfl
  | _, _, .coupon _, _, _ + 1 => rfl
  | _, _, .id _, _, 0 => rfl
  | _, _, .id _, _, _ + 1 => rfl
  | _, _, .read _, _, 0 => rfl
  | _, _, .read _, _, _ + 1 => rfl
  | _, _, .tensor _ _, _, 0 => rfl
  | _, _, .tensor _ _, _, _ + 1 => rfl

/-- The top label of the prefix is that of the chain. -/
theorem topLabel_spinePrefix : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (j : ℕ),
    R.topLabel (R.spinePrefix c j).2 (R.spinePrefixLabels c ℓ j) = R.topLabel c ℓ
  | _, _, .comp _ _, _, _ + 1 => rfl
  | _, _, .comp _ _, _, 0 => rfl
  | _, _, .coupon _, _, 0 => rfl
  | _, _, .coupon _, _, _ + 1 => rfl
  | _, _, .id _, _, 0 => rfl
  | _, _, .id _, _, _ + 1 => rfl
  | _, _, .read _, _, 0 => rfl
  | _, _, .read _, _, _ + 1 => rfl
  | _, _, .tensor _ _, _, 0 => rfl
  | _, _, .tensor _ _, _, _ + 1 => rfl

/-- Right multiplication respects transport along an equality of words. -/
theorem heq_mul_right {X Y : Type} [Fintype X] {w w' : List (Fin R.letters)} (h : w = w')
    {A : Matrix (R.Reg × WordIdx R.letterDim w) X L.K} {C : Matrix (R.Reg × WordIdx R.letterDim w') X L.K}
    (hAC : HEq A C) (B : Matrix X Y L.K) : HEq (A * B) (C * B) := by
  subst h
  cases hAC
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
