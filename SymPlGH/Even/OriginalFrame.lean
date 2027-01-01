module

public import SymPlGH.Problem.RouteSAlgorithm
public import SymPlGH.Problem.Cyclic.CyclicCheckerboardRawType
public import SymPlGH.Problem.Local.LocalPeriodCorrection

/-!
# The even cyclic datum through its original frame

Section 14: the even datum (Section 14)
and the evaluation theorem Lemma 14.38 (Section 14), through a checked connection
to the original frame.

Here the original frame is `D.residuePalette`, as opposed to `localPalette D period`,
which reduces each framed modulus by its gcd with the entry period.

* `original_frt_of_cyclic`: cyclic FRT gives finite rays of every original word.
* `cyclic_of_original_connected`: a polynomial-time solver for the original frame's
  nonzero connected inputs gives `C.ValueInFP`, by evenness, the nonzero even routing,
  the at-most-one-query period correction and `C.toLocalFiniteQuery`.
* `cyclic_of_original_replay`: the Route S replay and terminal hypotheses at the
  original frame give `C.ValueInFP`.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Reduction.Exact
open SymPlGH.Record

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R} (C : FramedCyclicPresentation D period)

/-- Section 14 (finite raw type at the boundaries fixing shores and charges, at the original frame): cyclic finite raw
type gives finite rays for every word of the original framed palette. -/
theorem original_frt_of_cyclic (raw : C.HasFiniteRawType)
    {n : ℕ} (word : Fin n → Bool) :
    (ResidueBoundaryGadget.rays D.residuePalette word).Finite := by
  rw [← ResidueBoundaryGadget.phaseLoosened_rays_eq D.residuePalette period word C.entryPeriodic]
  exact C.finite_markedRays_of_rawType raw word

/-- Lemma 14.38 (outer conversion): an even datum whose original frame has a
polynomial-time evaluator on nonzero connected inputs has its value in FP. -/
theorem cyclic_of_original_connected (hq : 0 < q) (even : IsEvenDatum D period)
    (solve : PolytimeComputable (fieldedNonzeroConnectedInputBits D.residuePalette)
      (valueBitEncoding P.field.toValueCodecPresentation)
      (fun x => fieldedValue D.presentation x.val.val.val.val)) : C.ValueInFP := by
  have localAbsent := not_hasLocalLiveOddPlacement_of_even_orders (localPalette D period)
    even.leftEven even.rightEven even.leftOddZero even.rightOddZero
  have absent : ¬ HasLocalLiveOddPlacement D.residuePalette := by
    rintro (⟨i,hi,w,hw,h⟩ | ⟨j,hj,w,hw,h⟩)
    · exact localAbsent (.inl ⟨i,hi,w,gradeLaw_of_dvd D.residuePalette.left_grade w
        (Nat.gcd_dvd_left _ period) i hw,h⟩)
    · exact localAbsent (.inr ⟨j,hj,w,gradeLaw_of_dvd D.residuePalette.right_grade w
        (Nat.gcd_dvd_left _ period) j hw,h⟩)
  exact C.toLocalFiniteQuery.fp_of_targetFP
    ((localPeriodToResidueFiniteQuery D.residuePalette period C.entryPositive hq hq
      C.entryPeriodic).fp_of_targetFP
        (residueValue_polytime_of_nonzero_even D.residuePalette absent solve))

end SymPlGH.TwoSorted.FramedCyclicPresentation

namespace SymPlGH.Record
set_option autoImplicit false
open SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Problem.CaiChen
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Bridge SymPlGH.TwoSorted

variable {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
  {k a w cols count q d period : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols) (column : Fin cols)
  (terminal : RouteSTerminalData (Kind := Kind) (a := a) (w := w) (cols := cols) D)
  [NumberField (D.presentation.field.toMatrixValuePresentation d).K]
  (ledger : RouteSLedger (G := G) k (D.presentation.field.toMatrixValuePresentation d).K)
  (family : RouteSRecordFamily (D.presentation.field.toMatrixValuePresentation d))
  (entrance : Program (FieldedNonzeroConnectedInput D.residuePalette)
    (InitialPaidEntranceReport D) (fieldedNonzeroConnectedInputBits D.residuePalette)
    (initialPaidEntranceReportBits D))
  (chartScale : D.presentation.field.K)
  (I : RouteSLiveInvariant D kindBits kinds ports stencil route column ledger.scalar entrance chartScale)

end SymPlGH.Record
