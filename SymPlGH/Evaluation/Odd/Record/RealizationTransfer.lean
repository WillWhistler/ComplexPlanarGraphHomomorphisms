module

public import SymPlGH.Evaluation.Odd.Record.PhaseProgramStatement
public import SymPlGH.Evaluation.Odd.Record.SiteRingMaps
public import SymPlGH.Evaluation.Odd.Record.FibreRealization

/-!
# The algebraic realization from an embedding of its field

See Section 15.

Given a field `L′` of phase data with an injective embedding `j : L′ → ℂ` over the complex embedding of
the record field, intertwining the conjugations, and a subcategory `dom` of the actual neutral maps,
closed under the operations and containing the structure maps, whose fibre images have all their entries
in the image of `j` (`RealizationData`), the fibre read through `j⁻¹` (`toFibre`, `FibreRealization.omega'`) is an
algebraic realization (`RealizationData.toPhaseRealization`): every law of `PhaseRealization` is the law of the
complex fibre of the verification data, carried back along the injective ring map `j`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit parityOp sgn)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The data of an algebraic realization** (Section 15). -/
structure RealizationData (V : VerificationData R laws) (P : PhaseRecipe R laws) where
  j : P.L'.K →+* ℂ
  j_injective : Function.Injective j
  j_ι : ∀ z, j (P.ι z) = L.complexEmbedding z
  j_conj : ∀ z, j (P.conj' z) = star (j z)
  dom : ∀ U W : List (Fin V.pieces), Submodule L.K (R.OMap (R.jflat V.base U) (R.jflat V.base W))
  dom_le : ∀ U W, dom U W ≤ V.actual U W
  id_mem : ∀ U, ocut R V.comp (projWord laws V.proj U) ∈ dom U U
  mul_mem : ∀ a, ocut R V.comp (compress laws V.proj (letterMul laws a)) ∈ dom [a, a] [a]
  unit_mem : ∀ a, ocut R V.comp (compress laws V.proj (letterUnit laws a)) ∈ dom [] [a]
  symm_mem : ∀ a c, ocut R V.comp (compress laws V.proj (symm laws V.pass a c)) ∈ dom [a, c] [c, a]
  comp_mem : ∀ {U W X} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W))
    (g : R.OMap (R.jflat V.base W) (R.jflat V.base X)),
    f ∈ dom U W → g ∈ dom W X → ocomp laws g f ∈ dom U X
  tensor_mem : ∀ {U W U' W'} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W))
    (g : R.OMap (R.jflat V.base U') (R.jflat V.base W')),
    f ∈ dom U W → g ∈ dom U' W' →
      ocast R (jflat_append V.base U U').symm (jflat_append V.base W W').symm (otensor laws f g) ∈
        dom (U ++ U') (W ++ W')
  adj_mem : ∀ {U W} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W)),
    f ∈ dom U W → oadj laws f ∈ dom W U
  /-- The fibre images of `dom` have their entries in the image of `j`. -/
  algebraic : ∀ {U W} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W)), f ∈ dom U W →
    ∀ y x, ∃ c, j c = V.omega U W (cplx f) y x

namespace RealizationData

variable {V : VerificationData R laws} {P : PhaseRecipe R laws} (D : RealizationData V P)

/-- **The realized fibre of the realization data**, on the fibre of the verification data. -/
def toFibre : FibreRealization (R := R) (S := pieceSites V.spin V.parity) (nw := R.jflat V.base) V.omega P.ι where
  j := D.j
  j_injective := D.j_injective
  j_ι := D.j_ι
  dom := D.dom
  algebraic := D.algebraic

/-- **The realized fibre**: the fibre on `dom` read through `j⁻¹` after the projection onto `dom` along a complement
(`FibreRealization.omega'`). -/
def omega' (U W : List (Fin V.pieces)) :
    R.OMap (R.jflat V.base U) (R.jflat V.base W) →ₛₗ[P.ι]
      SiteMatrix P.L'.K (pieceSites V.spin V.parity) U W :=
  D.toFibre.omega' U W

/-- **The realized fibre read through `j` is the fibre** on `dom`. -/
theorem map_omega' {U W : List (Fin V.pieces)} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W))
    (hf : f ∈ D.dom U W) : (D.omega' U W f).map D.j = V.omega U W (cplx f) :=
  D.toFibre.map_omega' f hf

/-- Mapping matrices by the realisation `j` is injective. -/
theorem map_injective {m n : Type} {M N : Matrix m n P.L'.K} (h : M.map D.j = N.map D.j) : M = N :=
  D.toFibre.map_injective h

section Maps

variable {S : Overlap.SiteAlphabet}

/-- Mapping by `j` commutes with the site Kronecker product. -/
theorem map_siteKron {X Y X' Y' : List (Fin S.types)} (A : SiteMatrix P.L'.K S X Y)
    (B : SiteMatrix P.L'.K S X' Y') : (siteKron A B).map D.j = siteKron (A.map D.j) (B.map D.j) :=
  map_siteKron_ringHom D.j A B

/-- Mapping by `j` turns the site adjoint for the recipe's conjugation into the complex site
adjoint. -/
theorem map_siteAdj {X Y : List (Fin S.types)} (A : SiteMatrix P.L'.K S X Y) :
    (siteAdj P.conj' A).map D.j = siteAdj (starRingEnd ℂ) (A.map D.j) :=
  map_siteAdj_ringHom D.j P.conj' (starRingEnd ℂ) (fun z => by rw [starRingEnd_apply]; exact D.j_conj z) A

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

/-- **The algebraic realization** (Section 15): the laws of the realized fibre are those of the
complex fibre carried back along `j`. -/
def toPhaseRealization : PhaseRealization V P where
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
    exact V.omega_comp f g (D.dom_le _ _ hf) (D.dom_le _ _ hg))
  omega'_id U hU := D.map_injective (by
    rw [D.map_omega' _ (D.id_mem U), V.omega_id U hU, Matrix.map_one D.j (map_zero _) (map_one _)])
  omega'_tensor f g hf hg := D.map_injective (by
    rw [D.map_omega' _ (D.tensor_mem f g hf hg), D.map_siteKron, D.map_omega' f hf, D.map_omega' g hg]
    exact V.omega_tensor f g (D.dom_le _ _ hf) (D.dom_le _ _ hg))
  omega'_adj f hf := D.map_injective (by
    rw [D.map_omega' _ (D.adj_mem f hf), D.map_siteAdj, D.map_omega' f hf]
    exact V.omega_adj f (D.dom_le _ _ hf))
  omega'_faithful f hf h0 := V.omega_faithful f (D.dom_le _ _ hf) (by
    rw [← D.map_omega' f hf, h0]
    ext y x
    simp)
  omega'_even {U W} f hf := by
    have key : ∀ (A : Matrix (Overlap.WordSiteIdx (pieceSites V.spin V.parity) W)
        (Overlap.WordSiteIdx (pieceSites V.spin V.parity) U) P.L'.K)
        (B : Matrix (Overlap.WordSiteIdx (pieceSites V.spin V.parity) U)
          (Overlap.WordSiteIdx (pieceSites V.spin V.parity) U) P.L'.K)
        (C : Matrix (Overlap.WordSiteIdx (pieceSites V.spin V.parity) W)
          (Overlap.WordSiteIdx (pieceSites V.spin V.parity) W) P.L'.K),
        (A * B).map D.j = (C * A).map D.j → A * B = C * A := fun A B C h => D.map_injective h
    exact key _ _ _ (by
      rw [Matrix.map_mul, Matrix.map_mul, D.map_omega' f hf, D.map_parityOp, D.map_parityOp]
      exact V.omega_even f (D.dom_le _ _ hf))
  omega'_mul a ha := D.map_injective (by
    rw [D.map_omega' _ (D.mul_mem a), V.omega_mul a ha, D.map_siteMul])
  omega'_unit a ha := D.map_injective (by
    rw [D.map_omega' _ (D.unit_mem a), V.omega_unit a ha, D.map_siteUnit])
  omega'_symm a c ha hc := D.map_injective (by
    rw [D.map_omega' _ (D.symm_mem a c), V.omega_symm a c ha hc, D.map_siteSwap])

end RealizationData

end SymPlGH.Evaluation.Odd.Record
