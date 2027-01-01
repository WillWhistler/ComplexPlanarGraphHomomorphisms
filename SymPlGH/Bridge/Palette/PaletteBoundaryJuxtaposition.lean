module

public import SymPlGH.Bridge.Palette.PaletteVisibleComparisonRotation
/-!
# Juxtaposition of actual palette boundaries

Side-by-side placement of two actual planar diagrams concatenates their
typed boundary words and multiplies their tensor values on the two
assignment blocks. The same labelled operation commutes with a change
of palette coefficients. These are statements about actual diagrams;
descending juxtaposition to context-visible quotients additionally
requires a legal partial-context gluing theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

/-- Product of two ordinary boundary tensors on consecutive blocks. -/
def juxtaposeBoundaryTensor (m n : ℕ)
    (first : boundaryTensor (F := F) (d := d) m)
    (second : boundaryTensor (F := F) (d := d) n) :
    boundaryTensor (F := F) (d := d) (m+n) :=
  fun assignment =>
    first (assignment ∘ Fin.castAdd n) *
      second (assignment ∘ Fin.natAdd m)

/-- Actual planar values are closed under certified side-by-side
placement, for arbitrary mixed colour words. -/
theorem actualBoundaryValues_juxtapose_mem
    (palette : Palette F d) {m n : ℕ}
    (firstWord : Fin m → Bool) (secondWord : Fin n → Bool)
    {first : boundaryTensor (F := F) (d := d) m}
    {second : boundaryTensor (F := F) (d := d) n}
    (hfirst : first ∈ actualBoundaryValues palette m firstWord)
    (hsecond : second ∈ actualBoundaryValues palette n secondWord) :
    juxtaposeBoundaryTensor m n first second ∈
      actualBoundaryValues palette (m+n)
        (Fin.append firstWord secondWord) := by
  obtain ⟨firstGadget, hfirstPlanar, ⟨firstCert, hfirstWord⟩,
    rfl⟩ := (mem_actualBoundaryValues_iff
      palette m firstWord first).mp hfirst
  obtain ⟨secondGadget, hsecondPlanar,
    ⟨secondCert, hsecondWord⟩, rfl⟩ :=
    (mem_actualBoundaryValues_iff
      palette n secondWord second).mp hsecond
  apply (mem_actualBoundaryValues_iff palette (m+n)
    (Fin.append firstWord secondWord) _).mpr
  refine ⟨firstGadget.juxtapose secondGadget,
    juxtapose_isComponentwiseOuterPlane firstGadget secondGadget
      hfirstPlanar hsecondPlanar,
    ⟨firstCert.juxtapose secondCert, ?_⟩, ?_⟩
  · rw [PaletteFlagGadget.typedColour_juxtapose,
      hfirstWord, hsecondWord]
  · funext assignment
    exact firstGadget.evaluate_juxtapose secondGadget assignment

namespace PaletteFormalBoundary

variable {K L : Type} [Field K] [Field L] {d m n : ℕ}
variable {palette : Palette K d}
variable {firstWord : Fin m → Bool} {secondWord : Fin n → Bool}

/-- A common labelled generator built by physical juxtaposition. -/
def juxtapose
    (first : PaletteFormalBoundary palette firstWord)
    (second : PaletteFormalBoundary palette secondWord) :
    PaletteFormalBoundary palette
      (Fin.append firstWord secondWord) where
  gadget := first.gadget.juxtapose second.gadget
  planar := juxtapose_isComponentwiseOuterPlane
    first.gadget second.gadget first.planar second.planar
  cert := first.cert.juxtapose second.cert
  word := by
    rw [PaletteFlagGadget.typedColour_juxtapose,
      first.word, second.word]

/-- The value of a juxtaposition is the tensor product of the values. -/
@[simp] theorem sourceValue_juxtapose
    (first : PaletteFormalBoundary palette firstWord)
    (second : PaletteFormalBoundary palette secondWord) :
    (first.juxtapose second).sourceValue =
      juxtaposeBoundaryTensor m n first.sourceValue second.sourceValue := by
  funext assignment
  exact first.gadget.evaluate_juxtapose second.gadget assignment

/-- The target value of a juxtaposition is the tensor product of the target values. -/
@[simp] theorem targetValue_juxtapose
    (target : Palette L d)
    (first : PaletteFormalBoundary palette firstWord)
    (second : PaletteFormalBoundary palette secondWord) :
    (first.juxtapose second).targetValue target =
      juxtaposeBoundaryTensor m n
        (first.targetValue target) (second.targetValue target) := by
  rw [targetValue, juxtapose,
    PaletteFlagGadget.reinterpretedGadget_juxtapose]
  funext assignment
  exact (first.cert.reinterpretedGadget target).evaluate_juxtapose
    (second.cert.reinterpretedGadget target) assignment

end PaletteFormalBoundary

end SymPlGH.Bridge
