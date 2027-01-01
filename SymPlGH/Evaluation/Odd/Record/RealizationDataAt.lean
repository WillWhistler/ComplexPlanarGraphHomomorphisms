module

public import SymPlGH.Evaluation.Odd.Record.RealizationTransfer
public import SymPlGH.Evaluation.Odd.Record.PhaseActionVer
public import SymPlGH.Evaluation.Odd.Record.SiteRingMaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The algebraic realization at a member from an embedding of its field

See Section 15.

At a member `C` of the phase calculation over an abstract action: given a field `L′` of phase data with an injective
embedding `j : L′ → ℂ` over the complex embedding of the record field, intertwining the conjugations, and a
subcategory `dom` of the actual maps of the member, closed under the operations and containing the structure maps,
whose fibre images have all their entries in the image of `j` (`PhaseComp.RealizationData`), the fibre read through
`j⁻¹` is a realization of the member (`PhaseComp.RealizationData.toRealization`): every law of `PhaseComp.Realization`
is the law of the complex fibre of the member, carried back along the injective ring map `j`
(`PhaseComp.RealizationData.map_omega'`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit parityOp sgn)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} (C : PhaseComp A)

/-- **The data of an algebraic realization at the member** (Section 15): an injective embedding `j` of the field
of the phase data over the complex embedding, intertwining the conjugations, and a subcategory `dom` of the actual
maps of the member containing the structure maps and closed under the operations, whose complex fibre images have
their entries in the image of `j`. -/
structure RealizationData (P : PhaseRecipe R laws) where
  j : P.L'.K →+* ℂ
  j_injective : Function.Injective j
  j_ι : ∀ z, j (P.ι z) = L.complexEmbedding z
  j_conj : ∀ z, j (P.conj' z) = star (j z)
  dom : ∀ U W : List (Fin V.pieces), Submodule L.K (R.OMap (A.nw U) (A.nw W))
  dom_le : ∀ U W, dom U W ≤ C.actual U W
  id_mem : ∀ U, ocut R C.comp (A.projWord U) ∈ dom U U
  mul_mem : ∀ a, ocut R C.comp (A.mul a) ∈ dom [a, a] [a]
  unit_mem : ∀ a, ocut R C.comp (A.unit a) ∈ dom [] [a]
  symm_mem : ∀ a c, ocut R C.comp (A.symm a c) ∈ dom [a, c] [c, a]
  comp_mem : ∀ {U W X} (f : R.OMap (A.nw U) (A.nw W)) (g : R.OMap (A.nw W) (A.nw X)),
    f ∈ dom U W → g ∈ dom W X → ocomp laws g f ∈ dom U X
  tensor_mem : ∀ {U W U' W'} (f : R.OMap (A.nw U) (A.nw W)) (g : R.OMap (A.nw U') (A.nw W')),
    f ∈ dom U W → g ∈ dom U' W' →
      ocast R (A.nw_append U U').symm (A.nw_append W W').symm (otensor laws f g) ∈ dom (U ++ U') (W ++ W')
  adj_mem : ∀ {U W} (f : R.OMap (A.nw U) (A.nw W)), f ∈ dom U W → oadj laws f ∈ dom W U
  /-- The fibre images of `dom` have their entries in the image of `j`. -/
  algebraic : ∀ {U W} (f : R.OMap (A.nw U) (A.nw W)), f ∈ dom U W → ∀ y x, ∃ c, j c = C.omega U W (cplx f) y x

namespace RealizationData

variable {C} {P : PhaseRecipe R laws} (D : C.RealizationData P)

/-- **The realized fibre of the realization data**, on the fibre of the member. -/
def toFibre : FibreRealization (R := R) (S := pieceSites V.spin V.parity) (nw := A.nw) C.omega P.ι where
  j := D.j
  j_injective := D.j_injective
  j_ι := D.j_ι
  dom := D.dom
  algebraic := D.algebraic

/-- **The realized fibre**: the fibre on `dom` read through `j⁻¹` after the projection onto `dom` along a complement
(`FibreRealization.omega'`). -/
def omega' (U W : List (Fin V.pieces)) :
    R.OMap (A.nw U) (A.nw W) →ₛₗ[P.ι] SiteMatrix P.L'.K (pieceSites V.spin V.parity) U W :=
  D.toFibre.omega' U W

/-- **The realized fibre read through `j` is the fibre of the member** on `dom`. -/
theorem map_omega' {U W : List (Fin V.pieces)} (f : R.OMap (A.nw U) (A.nw W)) (hf : f ∈ D.dom U W) :
    (D.omega' U W f).map D.j = C.omega U W (cplx f) :=
  D.toFibre.map_omega' f hf

/-- Mapping matrices by the realisation `j` is injective. -/
theorem map_injective {m n : Type} {M N : Matrix m n P.L'.K} (h : M.map D.j = N.map D.j) : M = N :=
  D.toFibre.map_injective h

section Maps

variable {S : Overlap.SiteAlphabet}

/-- Mapping by `j` commutes with the site Kronecker product. -/
theorem map_siteKron {X Y X' Y' : List (Fin S.types)} (M : SiteMatrix P.L'.K S X Y)
    (N : SiteMatrix P.L'.K S X' Y') : (siteKron M N).map D.j = siteKron (M.map D.j) (N.map D.j) :=
  map_siteKron_ringHom D.j M N

/-- Mapping by `j` turns the site adjoint for the recipe's conjugation into the complex site
adjoint. -/
theorem map_siteAdj {X Y : List (Fin S.types)} (M : SiteMatrix P.L'.K S X Y) :
    (siteAdj P.conj' M).map D.j = siteAdj (starRingEnd ℂ) (M.map D.j) :=
  map_siteAdj_ringHom D.j P.conj' (starRingEnd ℂ) (fun z => by rw [starRingEnd_apply]; exact D.j_conj z) M

/-- The image of the sign of `e` is the complex sign of `e`. -/
theorem map_sgn (e : ZMod 2) : D.j (sgn P.L'.K e) = sgn ℂ e := ringHom_sgn D.j e

/-- Mapping by `j` preserves the parity operator. -/
theorem map_parityOp (X : List (Fin S.types)) :
    (parityOp (𝕜 := P.L'.K) (S := S) X).map D.j = parityOp (S := S) X :=
  map_parityOp_ringHom D.j X

/-- Mapping by `j` preserves the site product. -/
theorem map_siteMul (t : Fin S.types) : (siteMul (𝕜 := P.L'.K) (S := S) t).map D.j = siteMul (S := S) t :=
  map_siteMul_ringHom D.j t

/-- Mapping by `j` preserves the site unit. -/
theorem map_siteUnit (t : Fin S.types) :
    (siteUnit (𝕜 := P.L'.K) (S := S) t).map D.j = siteUnit (S := S) t :=
  map_siteUnit_ringHom D.j t

/-- Mapping by `j` preserves the site swap. -/
theorem map_siteSwap (t t' : Fin S.types) :
    (siteSwap (𝕜 := P.L'.K) (S := S) t t').map D.j = siteSwap (S := S) t t' :=
  map_siteSwap_ringHom D.j t t'

end Maps

/-- **The algebraic realization at the member** (Section 15): the laws of the realized fibre are those of the
complex fibre of the member carried back along `j`. -/
def toRealization : C.Realization P where
  dom := D.dom
  dom_le := D.dom_le
  omega' := D.omega'
  id_mem := D.id_mem
  mul_mem := D.mul_mem
  unit_mem := D.unit_mem
  symm_mem := D.symm_mem
  comp_mem := D.comp_mem
  tensor_mem := D.tensor_mem
  adj_mem := D.adj_mem
  omega'_comp f g hf hg := D.map_injective (by
    rw [D.map_omega' _ (D.comp_mem f g hf hg), Matrix.map_mul, D.map_omega' f hf, D.map_omega' g hg]
    exact C.omega_comp f g (D.dom_le _ _ hf) (D.dom_le _ _ hg))
  omega'_id U hU := D.map_injective (by
    rw [D.map_omega' _ (D.id_mem U), C.omega_id U hU, Matrix.map_one D.j (map_zero _) (map_one _)])
  omega'_tensor f g hf hg := D.map_injective (by
    rw [D.map_omega' _ (D.tensor_mem f g hf hg), D.map_siteKron, D.map_omega' f hf, D.map_omega' g hg]
    exact C.omega_tensor f g (D.dom_le _ _ hf) (D.dom_le _ _ hg))
  omega'_adj f hf := D.map_injective (by
    rw [D.map_omega' _ (D.adj_mem f hf), D.map_siteAdj, D.map_omega' f hf]
    exact C.omega_adj f (D.dom_le _ _ hf))
  omega'_faithful f hf h0 := C.omega_faithful f (D.dom_le _ _ hf) (by
    rw [← D.map_omega' f hf, h0]
    ext y x
    simp)
  omega'_even {U W} f hf := by
    have key : ∀ (M : Matrix (Overlap.WordSiteIdx (pieceSites V.spin V.parity) W)
        (Overlap.WordSiteIdx (pieceSites V.spin V.parity) U) P.L'.K)
        (N : Matrix (Overlap.WordSiteIdx (pieceSites V.spin V.parity) U)
          (Overlap.WordSiteIdx (pieceSites V.spin V.parity) U) P.L'.K)
        (Q : Matrix (Overlap.WordSiteIdx (pieceSites V.spin V.parity) W)
          (Overlap.WordSiteIdx (pieceSites V.spin V.parity) W) P.L'.K),
        (M * N).map D.j = (Q * M).map D.j → M * N = Q * M := fun M N Q h => D.map_injective h
    exact key _ _ _ (by
      rw [Matrix.map_mul, Matrix.map_mul, D.map_omega' f hf, D.map_parityOp, D.map_parityOp]
      exact C.omega_even f (D.dom_le _ _ hf))
  omega'_mul a ha := D.map_injective (by
    rw [D.map_omega' _ (D.mul_mem a), C.omega_mul a ha, D.map_siteMul])
  omega'_unit a ha := D.map_injective (by
    rw [D.map_omega' _ (D.unit_mem a), C.omega_unit a ha, D.map_siteUnit])
  omega'_symm a c ha hc := D.map_injective (by
    rw [D.map_omega' _ (D.symm_mem a c), C.omega_symm a c ha hc, D.map_siteSwap])

end RealizationData

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
