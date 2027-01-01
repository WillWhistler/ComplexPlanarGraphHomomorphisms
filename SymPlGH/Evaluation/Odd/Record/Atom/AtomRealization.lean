module

public import SymPlGH.Evaluation.Odd.Record.PhaseActionAtoms
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeGenData
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeAlgebraicReading
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomReadingLaws

/-!
# The realization at an atom on the span of the diagrams

Lemmas 15.16, 15.17 and 15.24.

At an atom `e`, the diagrams of further generators `Γ` on the pieces (`WholeLifts.GenData`), every generator cut by
`e`, are neutral maps at `e` (`WholeLifts.neutralAt_phys_gens`), so their span lies in the actual maps of the member
at `e` (`WholeLifts.genSpan_le_neutralAtSpan`). A reading `Ω` of the maps between the neutral words over a field `L′`,
semilinear over the record field, which on that span is a faithful even monoidal `*`-functor reading the identities,
the products, the units and the crossings of the pieces as `1`, `siteMul`, `siteUnit` and `siteSwap`, is the
realization of Lemma 15.24 of the member at `e`, with the span of the diagrams as its realized maps
(`WholeLifts.atomRealization`). The algebraic reading of Lemma 15.24, which reads each physical diagram at `e` as
the reading at the transferred values of the generators and is injective on their span, is such a reading
(`WholeLifts.atomRealizationOfReading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit parityOp)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## A member restricted to fewer actual maps -/

namespace PhaseComp

variable {S : VerShared R laws} {A : PhaseAction S}

/-- **A member restricted to fewer actual maps** (Section 15): a family of maps lying in the actual
maps of `C`, containing the cut structure maps and closed under composition, tensor product and adjoint, is the family
of actual maps of a member with the component, the read pieces and the fibre of `C`. -/
def restrict (C : PhaseComp A) (dom : ∀ U V : List (Fin S.pieces), Submodule L.K (R.OMap (A.nw U) (A.nw V)))
    (hle : ∀ U V, dom U V ≤ C.actual U V) (id_mem : ∀ U, ocut R C.comp (A.projWord U) ∈ dom U U)
    (mul_mem : ∀ a, ocut R C.comp (A.mul a) ∈ dom [a, a] [a])
    (unit_mem : ∀ a, ocut R C.comp (A.unit a) ∈ dom [] [a])
    (symm_mem : ∀ a c, ocut R C.comp (A.symm a c) ∈ dom [a, c] [c, a])
    (comp_mem : ∀ {U V X} (f : R.OMap (A.nw U) (A.nw V)) (g : R.OMap (A.nw V) (A.nw X)),
      f ∈ dom U V → g ∈ dom V X → ocomp laws g f ∈ dom U X)
    (tensor_mem : ∀ {U V U' V'} (f : R.OMap (A.nw U) (A.nw V)) (g : R.OMap (A.nw U') (A.nw V')),
      f ∈ dom U V → g ∈ dom U' V' →
        ocast R (A.nw_append U U').symm (A.nw_append V V').symm (otensor laws f g) ∈ dom (U ++ U') (V ++ V'))
    (adj_mem : ∀ {U V} (f : R.OMap (A.nw U) (A.nw V)), f ∈ dom U V → oadj laws f ∈ dom V U) : PhaseComp A where
  comp := C.comp
  comp_central := C.comp_central
  comp_idem := C.comp_idem
  comp_star := C.comp_star
  comp_ne_zero := C.comp_ne_zero
  comp_corner := C.comp_corner
  Live := C.Live
  dead_zero := C.dead_zero
  actual := dom
  omega := C.omega
  actual_cut U V f hf := C.actual_cut U V f (hle U V hf)
  actual_proj U V f hf := C.actual_proj U V f (hle U V hf)
  actual_bimodule f hf := C.actual_bimodule f (hle _ _ hf)
  id_mem := id_mem
  mul_mem := mul_mem
  unit_mem := unit_mem
  symm_mem := symm_mem
  comp_mem := comp_mem
  tensor_mem := tensor_mem
  adj_mem := adj_mem
  omega_comp f g hf hg := C.omega_comp f g (hle _ _ hf) (hle _ _ hg)
  omega_id := C.omega_id
  omega_tensor f g hf hg := C.omega_tensor f g (hle _ _ hf) (hle _ _ hg)
  omega_adj f hf := C.omega_adj f (hle _ _ hf)
  omega_faithful_span s z hs h := C.omega_faithful_span s z (fun f hf => hle _ _ (hs f hf)) h
  omega_even f hf := C.omega_even f (hle _ _ hf)
  omega_mul := C.omega_mul
  omega_unit := C.omega_unit
  omega_symm := C.omega_symm
  unit_scalar g hg := C.unit_scalar g (hle _ _ hg)

end PhaseComp

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws}

variable {S : VerShared R laws} {rd₀ : R.PieceReaders S.base} {Ch : W.LocalCharts rd₀} {c₀ : R.Reg → L.K}

/-- **The span of the diagrams read at an atom lies in the neutral maps at the atom.** -/
theorem genSpan_le_neutralAtSpan (hW : W.Laws) (Γ : GenData Ch) (hΓ : Γ.gens.Laws) (e : W.Atom)
    (U U' : List (Fin S.pieces)) :
    (genSpan Γ.gens e.1 U U' : Submodule L.K (R.OMap (W.wword (U.map Ch.ty)) (W.wword (U'.map Ch.ty)))) ≤
      neutralAtSpan e (U.map Ch.ty) (U'.map Ch.ty) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨d, rfl⟩
  exact neutralAt_phys_gens (e := e) hW hΓ d

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
