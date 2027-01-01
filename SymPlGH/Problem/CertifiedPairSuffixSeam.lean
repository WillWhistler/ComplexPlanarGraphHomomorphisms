module

public import SymPlGH.Problem.CertifiedOuterContourCap
public import Mathlib.Data.List.OfFn

/-!
# Sew two fine rails in the certified contour

Rotate both discs to put the common wire intervals on the two
outer sides, reflecting the second disc. The two exterior caps
sum their original ordered pair. The second surviving interval
is reversed by the same boundary convention as the native seam.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.CertifiedOrdinaryRosterAssembly

open Matrix SymPlGH SymPlGH
open scoped Classical BigOperators Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : FramedProductData P R} {S C K : Type} {Code : S → Type}
  {shore : S → Bool} {coordinates : ∀ s, Code s ↪ C}
  {chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ}
  [Fintype C] [Field K] {embed : K →+* ℂ} {conjugate : K →+* K}
  {roster : Finset (OrderedCoupon C K)} {copies : Finset (Finset C)}
  {one : Set (Matrix (Fin 1 → C) (Fin 1 → C) K)}
  {two : Set (Matrix (Fin 2 → C) (Fin 2 → C) K)}
local notation "Assembly" => CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate roster copies one two

end SymPlGH.TwoSorted.CertifiedOrdinaryRosterAssembly
