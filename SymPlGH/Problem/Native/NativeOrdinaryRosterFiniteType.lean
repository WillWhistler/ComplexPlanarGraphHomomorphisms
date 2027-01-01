module

public import SymPlGH.Problem.Native.NativeOrdinaryWordPlacement
public import SymPlGH.Problem.Ordinary.OrdinaryRosterPairedClosure
public import SymPlGH.Problem.Ordinary.OrdinaryRosterAssembly
public import SymPlGH.Core.Finite.FiniteUnitGramRays
/-!
# Finite rays for certified native ordinary words

A compiled open tensor has a fixed coefficient roster and a
native placement in the common product chart. Its reflected
closure supplies the exact pairing certificate. The finite
one-site frames control all the Gram factors used by that
certificate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedRosterAssembly

open Matrix
open scoped Classical

variable {C K : Type} [Fintype C] [Field K]
  {conjugate : K →+* K} {two more : Set (Matrix (Fin 2 → C) (Fin 2 → C) K)}

/-- Paired cap reads are monotone in the read set. -/
theorem PairedCapReads.mono {n : ℕ} {f : (Fin (pairedPortCount n) → C) → K}
    (source : PairedCapReads conjugate two n f) (included : two ⊆ more) :
    PairedCapReads conjugate more n f := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨included source.1,ih source.2⟩

end SymPlGH.OrderedRosterAssembly

namespace SymPlGH.TwoSorted.FramedProductData

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.OrderedRosterAssembly
open scoped Classical NumberField

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {S C K : Type} {Code : S → Type} [∀ s, Fintype (Code s)]
  (shore : S → Bool) (chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ)
  (coordinates : ∀ s, Code s ↪ C) [Fintype C] [Finite S] [Field K] [NumberField K]
  (embed : K →+* ℂ) (conjugate : K →+* K)

local notation "siteWord[" k "]" => (fun _ : Fin 1 => k)
local notation "doubleWord[" k "]" => MarkedRectangularOperator.neutralChannelWord k

end SymPlGH.TwoSorted.FramedProductData
