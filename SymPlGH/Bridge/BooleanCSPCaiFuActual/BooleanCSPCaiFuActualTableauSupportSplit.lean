module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualOrderedSections
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBooleanTableauSelectedTrace
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBooleanTableauTripleCoordinate

/-!
# Physical smaller-arity alternatives in the Boolean tableau

At arity `k+2`, the support witness gives either a physical child of
arity `k+1` with nonaffine support, or a physical all-one trace with
two distinct nonzero values. The zero and one sections retain the
original clockwise order. The one section retains its pin scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.GHStatement (IsBinaryAffineSupport binaryXor)

/-- Affine support depends only on which table entries are nonzero. -/
theorem isBinaryAffineSupport_of_sameNonzero
    {K : Type} [Field K] {n : ℕ}
    (f g : (Fin n → Fin 2) → K)
    (hsupport : ∀ bits, f bits ≠ 0 ↔ g bits ≠ 0)
    (hf : IsBinaryAffineSupport ⟨n, f⟩) :
    IsBinaryAffineSupport ⟨n, g⟩ := by
  obtain ⟨rows, hrows⟩ := hf
  exact ⟨rows, fun bits => (hsupport bits).symm.trans (hrows bits)⟩

/-- A nonzero scalar on a physical one section does not change its
affine-support status. The table equality itself still retains that
scalar for subsequent value and query calculations. -/
theorem caiFuActualOrderedOneSection_affineSupport_iff
    {K : Type} [Field K] {palette : Palette K 2} (k : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (scalar : K) (hscalar : scalar ≠ 0)
    (hpin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then scalar else 0)
    (port : Fin (k + 2)) :
    IsBinaryAffineSupport
        ⟨k + 1, (caiFuActualOrderedOneSection k source onePin port).sourceValue⟩ ↔
      IsBinaryAffineSupport
        ⟨k + 1, caiFuBooleanSectionAt source.sourceValue port 1⟩ := by
  let physical := (caiFuActualOrderedOneSection k source onePin port).sourceValue
  let sec := caiFuBooleanSectionAt source.sourceValue port 1
  have hnonzero (bits : Fin (k + 1) → Fin 2) :
      physical bits ≠ 0 ↔ sec bits ≠ 0 := by
    rw [show physical bits = sec bits * scalar by
      exact caiFuActualOrderedOneSection_value
        k source onePin scalar hpin port bits]
    exact mul_ne_zero_iff_right hscalar
  exact ⟨isBinaryAffineSupport_of_sameNonzero physical sec hnonzero,
    isBinaryAffineSupport_of_sameNonzero sec physical
      (fun bits => (hnonzero bits).symm)⟩

end SymPlGH.Bridge
