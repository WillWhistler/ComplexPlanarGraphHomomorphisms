module

public import SymPlGH.Hardness.Ordinary.BlockRestriction
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# Access of a level of the chart

The plane constructions of Lemmas 31.2 and 31.3 and Section 32 are networks of
the class interaction `H` and its conjugate (odd, with opposite charges),
the code equality of arity two and finitely many available real even
binaries. `LevelAccess host H Av` says that every finite family of
available binaries (`Av`), together with `H`, `H̄` and the identity, is
carried by one binary palette whose balanced plane graphs reduce to the
public problem `host` (`BinaryPaletteAccess`). At the top level of the
chart `Av` is `RealAdjoinable L` and `host` is the presentation itself.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped ComplexConjugate

/-- **Access of a level**: every finite family of available binaries,
with the interaction `H` (charge one), its conjugate (charge minus one)
and the identity (charge zero), is carried by a binary palette with
access to `host`; the available binaries carry charge zero. -/
def LevelAccess {h : ℕ} (host : Presentation h) {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (Av : Matrix ι ι ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (Ts : Fin n → Matrix ι ι ℝ), (∀ i, Av (Ts i)) →
    ∃ (F : ExactFieldPresentation) (b : ℕ) (M : Fin b → Matrix ι ι F.K) (charge : Fin b → ℤ)
      (one hp hm : Fin b) (lab : Fin n → Fin b),
      BinaryPaletteAccessU host F M charge ∧
      (∀ x y, M one x y = if x = y then 1 else 0) ∧ charge one = 0 ∧
      (∀ x y, F.complexEmbedding (M hp x y) = H x y) ∧ charge hp = 1 ∧
      (∀ x y, F.complexEmbedding (M hm x y) = conj (H x y)) ∧ charge hm = -1 ∧
      (∀ i x y, F.complexEmbedding (M (lab i) x y) = (Ts i x y : ℂ)) ∧ ∀ i, charge (lab i) = 0

end SymPlGH.Hardness.Ordinary
