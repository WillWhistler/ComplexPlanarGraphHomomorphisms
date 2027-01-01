module

public import SymPlGH.Evaluation.Odd.Record.PhaseField
public import SymPlGH.Evaluation.Odd.Record.PhaseProgramStatement
public import SymPlGH.Evaluation.Odd.Record.PhaseLiveSites
public import SymPlGH.Evaluation.Odd.Record.PhaseCollectionAt

/-!
# The actual collection of the phase data

See Section 15.

The diagrams of the verification data form a diagram system at its member (`VerificationData.diagramSystem`). For an
injective embedding `j : L′ → ℂ` whose image contains the field of the block coefficients, the fibre images of the
diagrams have all their entries in the image of `j` (`diagrams_omega`). Read back through `j⁻¹` (`readBack`), the
multiples of these images by nonzero scalars of `L′` (`phaseActual`) are closed under the operations of the fibre,
carried back along the injective ring map `j`, and have the finite type of the diagrams. The collection of the phase
data (`phaseCollection`) lives in the live alphabet of the member (`VerificationData.liveAlphabet`), where a dead piece
has no coordinates: on words of live pieces it is `phaseActual` with zero, carried to that alphabet; on the other
words it is their only tensor. These are the actual tensors and the collection of the diagram system at the member
(`PhaseComp.DiagramSystem.phaseActual`, `PhaseComp.DiagramSystem.phaseCollection`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix SiteTensor siteKron siteAdj siteSwap siteMul siteUnit
  siteTrace parityOp sgn ActualCollection)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The diagrams of the verification data as a diagram system at its member** (Section 15): they lie in
the span of the actual maps, are closed under composition, tensor product and adjoint, contain the structure maps, have
whole finite type and are read in the field of the block coefficients. -/
def VerificationData.diagramSystem (V : VerificationData R laws) : V.phaseComp.DiagramSystem where
  dg := V.diagrams
  dg_actual _ hf := (V.diagrams_span _ _).le (Submodule.subset_span hf)
  dg_comp := V.diagrams_comp
  dg_tensor := V.diagrams_tensor
  dg_adj := V.diagrams_adj
  dg_id := V.diagrams_id
  dg_mul := V.diagrams_mul
  dg_unit := V.diagrams_unit
  dg_symm := V.diagrams_symm
  dg_finiteType := V.diagrams_finiteType
  dg_omega := V.diagrams_omega

section Collection

variable (V : VerificationData R laws) {L' : ExactFieldPresentation} (conj' : L'.K →+* L'.K)
  (j : L'.K →+* ℂ) (hinj : Function.Injective j) (hconj : ∀ z, j (conj' z) = star (j z))
  (hj : ∀ z, L'.complexEmbedding z = j z)
  (hfield : (blockScalarField L V.blockCoeff : Set ℂ) ⊆ Set.range j)
  (htrace : ∀ a, V.Live a → V.omega [a] [] (cplx (oadj laws (ocut R V.comp (compress laws V.proj
    (letterUnit laws a))))) = siteTrace (S := pieceSites V.spin V.parity) a)

/-- The fibre entries of a diagram lie in the image of `j`. -/
theorem diagram_entries_mem (hfield : (blockScalarField L V.blockCoeff : Set ℂ) ⊆ Set.range j)
    {U W : List (Fin V.pieces)} {f : R.OMap (R.jflat V.base U) (R.jflat V.base W)}
    (hf : f ∈ V.diagrams U W) : ∀ y x, V.omega U W (cplx f) y x ∈ j.range :=
  V.diagramSystem.diagram_entries_mem j hfield hf

/-- The actual tensors of the phase data: nonzero multiples of the fibre images of diagrams, read
back in `L′`. -/
abbrev phaseActual (U W : List (Fin V.pieces)) : Set (SiteTensor L' (pieceSites V.spin V.parity) U W) :=
  V.diagramSystem.phaseActual j U W

include hfield in
/-- The complex image of `c` times the read-back fibre of an actual map is `j c` times the fibre. -/
theorem map_phaseActual_mem {U W : List (Fin V.pieces)} (c : L'.K)
    {g : R.OMap (R.jflat V.base U) (R.jflat V.base W)} (hg : g ∈ V.diagrams U W) :
    (c • readBack j (V.omega U W (cplx g))).map j = j c • V.omega U W (cplx g) :=
  V.diagramSystem.map_phaseActual_mem j hfield c hg

include hinj hfield in
/-- A site tensor whose complex image is a nonzero multiple of the fibre of an actual map is in the
actual collection. -/
theorem mem_phaseActual_of_map {U W : List (Fin V.pieces)}
    (f : SiteTensor L' (pieceSites V.spin V.parity) U W) (c : L'.K) (hc : c ≠ 0)
    {g : R.OMap (R.jflat V.base U) (R.jflat V.base W)} (hg : g ∈ V.diagrams U W)
    (h : f.map j = j c • V.omega U W (cplx g)) : f ∈ phaseActual V j U W :=
  V.diagramSystem.mem_phaseActual_of_map j hinj hfield f c hc hg h

include hinj hfield in
/-- Two diagrams on one complex ray give fibre images on one ray over `L′`. -/
theorem ray_readBack_eq {U W : List (Fin V.pieces)} {g g' : R.OMap (R.jflat V.base U) (R.jflat V.base W)}
    (hg : g ∈ V.diagrams U W) (hg' : g' ∈ V.diagrams U W)
    (h : SymPlGH.projectiveRay ℂ (cplx g) = SymPlGH.projectiveRay ℂ (cplx g')) :
    SymPlGH.projectiveRay L'.K (readBack j (V.omega U W (cplx g))) =
      SymPlGH.projectiveRay L'.K (readBack j (V.omega U W (cplx g'))) :=
  V.diagramSystem.ray_readBack_eq j hinj hfield hg hg' h

include hinj hfield in
/-- The actual collection is closed under composition. -/
theorem phaseActual_comp {U W X : List (Fin V.pieces)} {f : SiteTensor L' (pieceSites V.spin V.parity) U W}
    {g : SiteTensor L' (pieceSites V.spin V.parity) W X} (hf : f ∈ phaseActual V j U W)
    (hg : g ∈ phaseActual V j W X) : g * f ∈ phaseActual V j U X :=
  V.diagramSystem.phaseActual_comp j hinj hfield hf hg

include hinj hfield in
/-- The actual collection is closed under site Kronecker products. -/
theorem phaseActual_tensor {U W U' W' : List (Fin V.pieces)} {f : SiteTensor L' (pieceSites V.spin V.parity) U W}
    {g : SiteTensor L' (pieceSites V.spin V.parity) U' W'} (hf : f ∈ phaseActual V j U W)
    (hg : g ∈ phaseActual V j U' W') : siteKron f g ∈ phaseActual V j (U ++ U') (W ++ W') :=
  V.diagramSystem.phaseActual_tensor j hinj hfield hf hg

include hinj hfield hconj in
/-- The actual collection is closed under the site adjoint. -/
theorem phaseActual_adj {U W : List (Fin V.pieces)} {f : SiteTensor L' (pieceSites V.spin V.parity) U W}
    (hf : f ∈ phaseActual V j U W) : siteAdj conj' f ∈ phaseActual V j W U :=
  V.diagramSystem.phaseActual_adj conj' j hinj hconj hfield hf

/-- The actual collection is closed under nonzero scalar multiples. -/
theorem phaseActual_smul {U W : List (Fin V.pieces)} (c' : L'.K) (hc' : c' ≠ 0)
    {f : SiteTensor L' (pieceSites V.spin V.parity) U W} (hf : f ∈ phaseActual V j U W) :
    c' • f ∈ phaseActual V j U W :=
  V.diagramSystem.phaseActual_smul j c' hc' hf

include hinj hfield in
/-- The identity of a live word is in the actual collection. -/
theorem phaseActual_id {U : List (Fin V.pieces)} (hU : V.LiveWord U) :
    (1 : SiteTensor L' (pieceSites V.spin V.parity) U U) ∈ phaseActual V j U U :=
  V.diagramSystem.phaseActual_id j hinj hfield hU

include hinj hfield in
/-- The site swap of two live pieces is in the actual collection. -/
theorem phaseActual_swap {a c : Fin V.pieces} (ha : V.Live a) (hc : V.Live c) :
    siteSwap (S := pieceSites V.spin V.parity) a c ∈ phaseActual V j [a, c] [c, a] :=
  V.diagramSystem.phaseActual_swap j hinj hfield ha hc

include hinj hfield in
/-- The site product of a live piece is in the actual collection. -/
theorem phaseActual_mul {a : Fin V.pieces} (ha : V.Live a) :
    siteMul (S := pieceSites V.spin V.parity) a ∈ phaseActual V j [a, a] [a] :=
  V.diagramSystem.phaseActual_mul j hinj hfield ha

include hinj hfield in
/-- The site unit of a live piece is in the actual collection. -/
theorem phaseActual_unit {a : Fin V.pieces} (ha : V.Live a) :
    siteUnit (S := pieceSites V.spin V.parity) a ∈ phaseActual V j [] [a] :=
  V.diagramSystem.phaseActual_unit j hinj hfield ha

include hinj hfield in
/-- The site trace of a live piece is in the actual collection. -/
theorem phaseActual_trace {a : Fin V.pieces} (ha : V.Live a) :
    siteTrace (S := pieceSites V.spin V.parity) a ∈ phaseActual V j [a] [] :=
  V.diagramSystem.phaseActual_trace j hinj hfield ha

include hinj hfield in
/-- Every member of the actual collection commutes with the parity operators. -/
theorem phaseActual_even {U W : List (Fin V.pieces)} {f : SiteTensor L' (pieceSites V.spin V.parity) U W}
    (hf : f ∈ phaseActual V j U W) :
    f * parityOp (S := pieceSites V.spin V.parity) U = parityOp (S := pieceSites V.spin V.parity) W * f :=
  V.diagramSystem.phaseActual_even j hinj hfield hf

include hinj hfield in
/-- The actual collection between two words has finitely many projective rays. -/
theorem phaseActual_finite (U W : List (Fin V.pieces)) :
    (SymPlGH.projectiveRay L'.K '' phaseActual V j U W).Finite :=
  V.diagramSystem.phaseActual_finite j hinj hfield U W

/-! ## The collection in the live alphabet -/

/-- **The actual tensors of the phase data in the live alphabet** (Section 15): on words of live
pieces, zero and the tensors of `phaseActual` carried to the live alphabet; every tensor on a word with a dead piece,
which has no coordinates there. -/
abbrev phaseActualLive (U W : List (Fin V.pieces)) : Set (SiteTensor L' V.liveAlphabet U W) :=
  V.diagramSystem.phaseActualLive j U W

/-- On live words, the live collection consists of zero and the live matrices of the actual
collection. -/
theorem mem_phaseActualLive {U W : List (Fin V.pieces)} (hU : V.LiveWord U) (hW : V.LiveWord W)
    {f : SiteTensor L' V.liveAlphabet U W} :
    f ∈ phaseActualLive V j U W ↔ f = 0 ∨ ∃ g ∈ phaseActual V j U W, f = VerificationData.liveMat hU hW g :=
  V.diagramSystem.mem_phaseActualLive j hU hW

/-- On words that are not both live, the live collection contains every tensor. -/
theorem mem_phaseActualLive_of_not {U W : List (Fin V.pieces)} (h : ¬ (V.LiveWord U ∧ V.LiveWord W))
    (f : SiteTensor L' V.liveAlphabet U W) : f ∈ phaseActualLive V j U W :=
  V.diagramSystem.mem_phaseActualLive_of_not j h f

/-- A site tensor of the live alphabet on a word with a dead piece is the only one of its type. -/
theorem liveTensor_eq_of_not {U W : List (Fin V.pieces)} (h : ¬ (V.LiveWord U ∧ V.LiveWord W))
    (f g : SiteTensor L' V.liveAlphabet U W) : f = g :=
  PhaseComp.liveTensor_eq_of_not (C := V.phaseComp) h f g

include hinj hconj htrace hj hfield in
/-- **The actual collection of the phase data** (Section 15), in the live alphabet of the
member. -/
abbrev phaseCollection : ActualCollection L' V.liveAlphabet conj' :=
  V.diagramSystem.phaseCollection conj' j hinj hconj hj hfield

end Collection

end SymPlGH.Evaluation.Odd.Record
