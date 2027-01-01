module

public import SymPlGH.Problem.Cyclic.CyclicFramedPresentation
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryRays

/-!
# The cyclic presentation at its tag period

Theorem 14.1 (the local palette of the route is read at the tag period of the
cyclic presentation), with Theorem 14.1 (the cyclic presentation of an even datum: the entry period
divides the tag period).

A framed cyclic presentation at an entry period `n` is also one at its tag period: the blocks of the datum have order
dividing `n`, which divides the tag period, and every other datum of the presentation is kept
(`FramedCyclicPresentation.atTagPeriod`). The finite raw type does not depend on the entry period: it is the finiteness
of the unmarked rays of the phase-loosened local palette at every charge, and the unmarked rays of the palette loosened
at any period of the blocks are those of the palette itself (`ResidueBoundaryGadget.phaseLoosened_unmarkedRays_eq`).
So the finite raw type at the entry period gives it at the tag period
(`FramedCyclicPresentation.hasFiniteRawType_atTagPeriod`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {n : ℕ}
  (C : FramedCyclicPresentation D n)

/-- **The blocks of the datum have order dividing the tag period**: their order divides the entry period, which divides
the tag period. -/
theorem block_pow_tagPeriod (i j : Fin q) : D.presentation.block i j ^ C.tagPeriod = 1 := by
  obtain ⟨m, hm⟩ := C.entryDivides
  rw [hm, pow_mul, C.entryPeriodic i j, one_pow]

/-- **The cyclic presentation at its tag period** (Section 14): the same tag period, field, square root and unitary
normalization, read at the entry period equal to the tag period. -/
def atTagPeriod : FramedCyclicPresentation D C.tagPeriod where
  entryPositive := C.tag_period_positive
  entryPeriodic := C.block_pow_tagPeriod
  tagPeriod := C.tagPeriod
  two_le := C.two_le
  even := C.even
  entryDivides := dvd_refl _
  leftDivides := C.leftDivides
  rightDivides := C.rightDivides
  leftRoots := C.leftRoots
  rightRoots := C.rightRoots
  field := C.field
  embed := C.embed
  preserve := C.preserve
  root := C.root
  rootNonzero := C.rootNonzero
  readRoot := C.readRoot
  unitary := C.unitary

/-- The presentation at its tag period has the same tag period. -/
@[simp] theorem atTagPeriod_tagPeriod : C.atTagPeriod.tagPeriod = C.tagPeriod := rfl

/-- The presentation at its tag period has the same field. -/
@[simp] theorem atTagPeriod_field : C.atTagPeriod.field = C.field := rfl

/-- **The unmarked rays of the local palette at a period of the blocks are those of the palette**
(Section 14): the phase
loosening at the entry period and at the tag period leaves the unmarked rays unchanged. -/
theorem unmarkedRays_localPalette_eq {m : ℕ} (word : Fin m → Bool) :
    ResidueBoundaryGadget.unmarkedRays (localPalette D C.tagPeriod) word =
      ResidueBoundaryGadget.unmarkedRays (localPalette D n) word := by
  rw [ResidueBoundaryGadget.phaseLoosened_unmarkedRays_eq D.residuePalette C.tagPeriod word C.block_pow_tagPeriod,
    ResidueBoundaryGadget.phaseLoosened_unmarkedRays_eq D.residuePalette n word C.entryPeriodic]

/-- **The finite raw type at the entry period gives the finite raw type at the tag period** (Section 14): both are the
finiteness of the unmarked rays of the palette at every ordered boundary word. -/
theorem hasFiniteRawType_atTagPeriod (raw : C.HasFiniteRawType) : C.atTagPeriod.HasFiniteRawType := by
  rw [finiteRawType_iff_local] at raw ⊢
  intro m word charge
  have h : (ResidueBoundaryGadget.unmarkedRays (localPalette D n) word).Finite :=
    (ResidueBoundaryGadget.unmarkedRays_finite_iff_all_charges _ word).mpr (raw m word)
  rw [← C.unmarkedRays_localPalette_eq word] at h
  exact (ResidueBoundaryGadget.unmarkedRays_finite_iff_all_charges _ word).mp h charge

end SymPlGH.TwoSorted.FramedCyclicPresentation
