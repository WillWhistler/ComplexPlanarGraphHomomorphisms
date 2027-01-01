module

public import SymPlGH.Problem.Ordinary.OrdinaryRosterContourJoin
public import SymPlGH.Problem.Native.NativeOrdinaryWordPlacement
public import SymPlGH.Problem.Marked.MarkedExactAdjacentCut
/-!
# Close one outer pair of a certified ordinary contour

Move the cut across the last port. The first and last original
ports then form one adjacent cap. Every intermediate visible port
keeps its original position and type.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.CertifiedOrdinaryRosterAssembly

open Matrix SymPlGH SymPlGH
open scoped Classical BigOperators Matrix

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : FramedProductData P R} {S C K : Type} {Code : S → Type}
  {shore : S → Bool} {coordinates : ∀ s, Code s ↪ C}
  {chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ}
  [Fintype C] [Field K] {embed : K →+* ℂ} {conjugate : K →+* K}
  {roster : Finset (OrderedCoupon C K)} {copies : Finset (Finset C)}
  {one : Set (Matrix (Fin 1 → C) (Fin 1 → C) K)}
  {two : Set (Matrix (Fin 2 → C) (Fin 2 → C) K)}
local notation "Assembly" => CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate roster copies one two

end SymPlGH.TwoSorted.CertifiedOrdinaryRosterAssembly
