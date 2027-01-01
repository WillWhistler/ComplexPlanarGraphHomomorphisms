module

public import SymPlGH.Bridge.Palette.PaletteOperatorFamily
public import SymPlGH.Diagram.OrderedGadgetRectangularHorizontal

/-!
# Actual fixed-palette rectangular horizontal placement

The generic rectangular tensor product has the standard bipartite
input and output boundary colours. This gives a physical palette
closure operation for unequal widths, needed to assemble cable-copy
gadgets from one-strand controls.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F]
  {domainCardinality : ℕ}
  {palette : Palette F domainCardinality}

private theorem standardColourFin_rectangularAssignment
    (input output : ℕ) :
    PaletteFlagGadget.standardColourFin input output =
      rectangularOperatorAssignment input output
        (fun _ => (1 : Fin 2)) (fun _ => (0 : Fin 2)) := by
  funext port
  refine Fin.addCases (fun old => ?_) (fun old => ?_) port
  · simp [PaletteFlagGadget.standardColourFin,
      PaletteFlagGadget.standardColour,
      PaletteFlagGadget.colourFin,
      rectangularOperatorAssignment]
  · simp [PaletteFlagGadget.standardColourFin,
      PaletteFlagGadget.standardColour,
      PaletteFlagGadget.colourFin,
      rectangularOperatorAssignment]

/-- The certificate follows the same rotations and disjoint union as
the rectangular ordered-gadget construction. -/
def PaletteFlagGadget.rectangularHorizontalJuxtapose
    {a b c d : ℕ}
    {first : OrderedGadget F domainCardinality (a + b)}
    {second : OrderedGadget F domainCardinality (c + d)}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second) :
    PaletteFlagGadget palette
      (first.rectangularHorizontalJuxtapose second) :=
  (((firstCert.rotateExternalN b).juxtapose secondCert).rotateExternalN
      (a + c + d)).castPortCount (by omega)

/-- The horizontal juxtaposition of standard rectangular gadgets is standard. -/
theorem PaletteFlagGadget.isStandard_rectangularHorizontalJuxtapose
    {a b c d : ℕ}
    {first : OrderedGadget F domainCardinality (a + b)}
    {second : OrderedGadget F domainCardinality (c + d)}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second)
    (hfirst : firstCert.IsStandard)
    (hsecond : secondCert.IsStandard) :
    (firstCert.rectangularHorizontalJuxtapose secondCert).IsStandard := by
  let hcount : (a + b) + (c + d) = (a + c) + (b + d) := by omega
  let target : Fin ((a + c) + (b + d)) → Fin 2 :=
    PaletteFlagGadget.standardColourFin (a + c) (b + d)
  let oldTarget : Fin ((a + b) + (c + d)) → Fin 2 :=
    target ∘ Fin.cast hcount
  let middleTarget := rotateAssignmentN (domainCardinality := 2)
    (a + c + d) oldTarget
  have hfirstWord : firstCert.typedColourFin =
      rotateAssignmentN (domainCardinality := 2) b
        (middleTarget ∘ Fin.castAdd (c + d)) := by
    have h := OrderedGadget.rectangularHorizontalFirst_assignment
      (domainCardinality := 2) a b c d hcount
      (fun _ : Fin (b + d) => (1 : Fin 2))
      (fun _ : Fin (a + c) => (0 : Fin 2))
    have hs := (firstCert.isStandard_iff_fin).mp hfirst
    rw [standardColourFin_rectangularAssignment] at hs
    rw [hs]
    have hconst :
        rectangularOperatorAssignment a b
          ((fun _ : Fin (b + d) => (1 : Fin 2)) ∘ Fin.castAdd d)
          ((fun _ : Fin (a + c) => (0 : Fin 2)) ∘ Fin.castAdd c) =
        rectangularOperatorAssignment a b
          (fun _ => (1 : Fin 2)) (fun _ => (0 : Fin 2)) := rfl
    rw [hconst] at h
    simpa [middleTarget, oldTarget, target,
      standardColourFin_rectangularAssignment] using h.symm
  have hfirstRot :=
    (PaletteFlagGadget.typedColourFin_rotateExternalN_eq_iff
      b firstCert (middleTarget ∘ Fin.castAdd (c + d))).2 hfirstWord
  have hsecondWord : secondCert.typedColourFin =
      middleTarget ∘ Fin.natAdd (a + b) := by
    have h := OrderedGadget.rectangularHorizontalSecond_assignment
      (domainCardinality := 2) a b c d hcount
      (fun _ : Fin (b + d) => (1 : Fin 2))
      (fun _ : Fin (a + c) => (0 : Fin 2))
    have hs := (secondCert.isStandard_iff_fin).mp hsecond
    rw [standardColourFin_rectangularAssignment] at hs
    rw [hs]
    have hconst :
        rectangularOperatorAssignment c d
          ((fun _ : Fin (b + d) => (1 : Fin 2)) ∘ Fin.natAdd b)
          ((fun _ : Fin (a + c) => (0 : Fin 2)) ∘ Fin.natAdd a) =
        rectangularOperatorAssignment c d
          (fun _ => (1 : Fin 2)) (fun _ => (0 : Fin 2)) := rfl
    rw [hconst] at h
    simpa [middleTarget, oldTarget, target,
      standardColourFin_rectangularAssignment] using h.symm
  let joined := (firstCert.rotateExternalN b).juxtapose secondCert
  have hjoined : joined.typedColourFin = middleTarget := by
    change ((firstCert.rotateExternalN b).juxtapose
      secondCert).typedColourFin = middleTarget
    rw [PaletteFlagGadget.typedColourFin_juxtapose,
      hfirstRot, hsecondWord]
    exact Fin.append_castAdd_natAdd
  have hrot :=
    (PaletteFlagGadget.typedColourFin_rotateExternalN_eq_iff
      (a + c + d) joined oldTarget).2 hjoined
  apply (PaletteFlagGadget.isStandard_iff_fin
    (firstCert.rectangularHorizontalJuxtapose secondCert)).2
  change ((joined.rotateExternalN (a + c + d)).castPortCount
    hcount).typedColourFin = target
  rw [PaletteFlagGadget.typedColourFin_castPortCount, hrot]
  funext port
  change target (Fin.cast hcount (Fin.cast hcount.symm port)) =
    target port
  simp

/-- The actual fixed-palette rectangular class is closed under
side-by-side placement, including zero-width factors. -/
theorem actual_rectangularHorizontalJuxtapose
    (palette : Palette F domainCardinality) {a b c d : ℕ}
    (first : OrderedGadget F domainCardinality (a + b))
    (second : OrderedGadget F domainCardinality (c + d))
    (hfirst : first ∈
      (paletteRectangularGadgetClass palette).allowed a b)
    (hsecond : second ∈
      (paletteRectangularGadgetClass palette).allowed c d) :
    first.rectangularHorizontalJuxtapose second ∈
      (paletteRectangularGadgetClass palette).allowed
        (a + c) (b + d) := by
  obtain ⟨hfirstPlanar, firstCert, hfirstStandard⟩ := hfirst
  obtain ⟨hsecondPlanar, secondCert, hsecondStandard⟩ := hsecond
  exact ⟨OrderedGadget.rectangularHorizontalJuxtapose_isComponentwiseOuterPlane
      first second hfirstPlanar hsecondPlanar,
    ⟨firstCert.rectangularHorizontalJuxtapose secondCert,
      PaletteFlagGadget.isStandard_rectangularHorizontalJuxtapose
        firstCert secondCert hfirstStandard hsecondStandard⟩⟩

/-- Reassociate an actual rectangular gadget's output width through an
equality without changing its physical code or table. -/
theorem actual_rectangularOutputCast
    (palette : Palette F domainCardinality)
    {input output output' : ℕ}
    (houtput : output = output')
    (gadget : OrderedGadget F domainCardinality (input + output))
    (hactual : gadget ∈
      (paletteRectangularGadgetClass palette).allowed input output) :
    gadget.castPortCount (congrArg (input + ·) houtput) ∈
      (paletteRectangularGadgetClass palette).allowed
        input output' := by
  cases houtput
  exact hactual

end SymPlGH.Bridge
