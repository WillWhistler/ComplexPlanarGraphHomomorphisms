module

public import SymPlGH.Problem.Ordinary.OrdinaryWordCutCoordinates
/-!
# All paired cap reads of two native ordinary words

The two original open states have one literal word and one
collection of product charts. Its restriction supplies the
common chart at each prefix. The arithmetic cap iteration
then uses the actual normalized Gram of each native cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u v : Fin n → Bool}

/-- Casting the word keeps neutral ports. -/
theorem hasNeutralPorts_castWord
    (G : ResidueBoundaryGadget R u) (neutral : G.HasNeutralPorts) (same : u = v) :
    (same ▸ G : ResidueBoundaryGadget R v).HasNeutralPorts := by
  subst v
  exact neutral

end SymPlGH.TwoSorted.ResidueBoundaryGadget

namespace SymPlGH.TwoSorted.FramedProductData

open Matrix SymPlGH SymPlGH.OrderedRosterAssembly
open scoped Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {S C K : Type} {Code : S → Type} [∀ s, Fintype (Code s)]
  (shore : S → Bool) (chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ)
  [Fintype C] [Field K] (embed : K →+* ℂ) (conjugate : K →+* K)

end SymPlGH.TwoSorted.FramedProductData
