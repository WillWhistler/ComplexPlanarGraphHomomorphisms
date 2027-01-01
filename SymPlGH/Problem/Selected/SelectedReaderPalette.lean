module

public import SymPlGH.Problem.Selected.SelectedUnaryComparisons
public import SymPlGH.Problem.Selected.SelectedUnaryMirror
public import SymPlGH.Problem.NeutralProductFraming

/-!
# A single exact marked palette for the selected field readers

The original block and grade orders stay the same. The mirror period
may be enlarged to cover the new finite root bounds while every mixed
reader still uses its chosen powers at the original even period.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The exact palette hypotheses used at legal even charges. -/
structure NativeEvenReaderPalette (R : ResiduePalette P) (N : ℕ) (conj : P.field.K →+* P.field.K) where
  order : 0 < q
  positive : 0 < N
  leftDivides : R.leftOrder ∣ 2*N
  rightDivides : R.rightOrder ∣ 2*N
  compatible : ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z)
  hadamard : (Matrix.of fun x y => P.field.complexEmbedding (P.block x y)).IsHadamard
  periodic : ∀ x y, P.block x y ^ (2*N) = 1
  mirror : MarkedMirrorPlacement R
  mirrorEdge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y)
  mirrorLeft : ∀ i x, P.leftFields.get (mirror.leftLabel i) x = conj (P.leftFields.get i x)
  mirrorRight : ∀ i y, P.rightFields.get (mirror.rightLabel i) y = conj (P.rightFields.get i y)
  finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite

namespace SelectedUnaryBank

variable (B : SelectedUnaryBank R) (roots : ProductRootResources B.seed.presentation)

local notation "Augmented" => PlacedUnaryPalette.product (SelectedUnaryBank.seed B) roots
local notation "S" => PlacedUnaryPalette.residuePalette Augmented

end SelectedUnaryBank
end SymPlGH.TwoSorted
