module

public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax

/-!
# The realized fibre on maps with algebraic fibre entries

Lemma 15.24 (the realization over `L′` and its reading in `ℂ`).

Let `ω` read the complex readings of the opened maps between the words `nw U`, `nw W` as complex site matrices, let `j`
embed a field `K′` over `L` (along `ι`) into `ℂ` over the complex embedding, and let `dom` be submodules of opened maps
whose complex fibre images have their entries in the image of `j` (`FibreRealization`). The fibre on `dom` read through
`j⁻¹` (`onDom`), after the projection onto `dom` along a complement (`compl`), is a semilinear map to the site
matrices over `K′` (`omega'`) whose image through `j` is the fibre on `dom` (`map_omega'`). The realization of the
verification data and that of a member read their realized fibres here.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SiteMatrix)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {S : SiteAlphabet}
  {nw : List (Fin S.types) → List (Fin R.letters)}

/-- **The data of a realized fibre**: an injective embedding `j` of a field over `L` into `ℂ` along the complex
embedding, and submodules `dom` of opened maps whose complex fibre images have their entries in the image of `j`. -/
structure FibreRealization (ω : ∀ U W : List (Fin S.types), R.OMapC (nw U) (nw W) →ₗ[ℂ] SiteMatrix ℂ S U W)
    {K' : Type} [Field K'] (ι : L.K →+* K') where
  j : K' →+* ℂ
  j_injective : Function.Injective j
  j_ι : ∀ z, j (ι z) = L.complexEmbedding z
  dom : ∀ U W : List (Fin S.types), Submodule L.K (R.OMap (nw U) (nw W))
  algebraic : ∀ {U W} (f : R.OMap (nw U) (nw W)), f ∈ dom U W → ∀ y x, ∃ c, j c = ω U W (cplx f) y x

namespace FibreRealization

variable {ω : ∀ U W : List (Fin S.types), R.OMapC (nw U) (nw W) →ₗ[ℂ] SiteMatrix ℂ S U W}
  {K' : Type} [Field K'] {ι : L.K →+* K'} (F : FibreRealization ω ι)

/-- The embedding `j` sends a chosen preimage of a value in its image to the value. -/
theorem j_invFun {c : ℂ} (h : ∃ a, F.j a = c) : F.j (Function.invFun F.j c) = c :=
  Function.invFun_eq h

/-- The chosen preimage of `j a` is `a`. -/
theorem invFun_j (a : K') : Function.invFun F.j (F.j a) = a :=
  Function.leftInverse_invFun F.j_injective a

/-- The fibre on `dom` read through `j⁻¹`. -/
def onDom (U W : List (Fin S.types)) : F.dom U W →ₛₗ[ι] SiteMatrix K' S U W where
  toFun f := Matrix.of fun y x => Function.invFun F.j (ω U W (cplx f.1) y x)
  map_add' f g := by
    ext y x
    obtain ⟨a, ha⟩ := F.algebraic f.1 f.2 y x
    obtain ⟨b, hb⟩ := F.algebraic g.1 g.2 y x
    simp only [Submodule.coe_add, cplx_add, map_add, Matrix.of_apply, Matrix.add_apply]
    rw [← ha, ← hb, ← map_add, F.invFun_j, F.invFun_j, F.invFun_j]
  map_smul' c f := by
    ext y x
    obtain ⟨a, ha⟩ := F.algebraic f.1 f.2 y x
    simp only [Submodule.coe_smul, cplx_smul, map_smul, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← ha, ← F.j_ι, ← map_mul, F.invFun_j, F.invFun_j]

/-- A complement of `dom`. -/
def compl (U W : List (Fin S.types)) : Submodule L.K (R.OMap (nw U) (nw W)) :=
  Classical.choose (Submodule.exists_isCompl (F.dom U W))

/-- The chosen complement is a complement of the domain. -/
theorem isCompl (U W : List (Fin S.types)) : IsCompl (F.dom U W) (F.compl U W) :=
  Classical.choose_spec (Submodule.exists_isCompl (F.dom U W))

/-- **The realized fibre**: `onDom` after the projection onto `dom` along a complement. -/
def omega' (U W : List (Fin S.types)) : R.OMap (nw U) (nw W) →ₛₗ[ι] SiteMatrix K' S U W :=
  (F.onDom U W).comp (Submodule.projectionOnto (F.dom U W) (F.compl U W) (F.isCompl U W))

/-- **The realized fibre read through `j` is the fibre** on `dom`. -/
theorem map_omega' {U W : List (Fin S.types)} (f : R.OMap (nw U) (nw W)) (hf : f ∈ F.dom U W) :
    (F.omega' U W f).map F.j = ω U W (cplx f) := by
  have hp : Submodule.projectionOnto (F.dom U W) (F.compl U W) (F.isCompl U W) f = ⟨f, hf⟩ :=
    Submodule.projectionOnto_apply_left (F.isCompl U W) ⟨f, hf⟩
  simp only [omega', LinearMap.coe_comp, Function.comp_apply, hp]
  ext y x
  exact F.j_invFun (F.algebraic f hf y x)

/-- Two matrices with the same image under `j` are equal. -/
theorem map_injective {m n : Type} {M N : Matrix m n K'} (h : M.map F.j = N.map F.j) : M = N := by
  ext y x
  exact F.j_injective (congrFun (congrFun h y) x)

end FibreRealization

end SymPlGH.Evaluation.Odd.Record
