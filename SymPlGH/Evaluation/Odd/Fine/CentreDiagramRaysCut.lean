module

public import SymPlGH.Evaluation.Odd.Fine.CentreDiagramRays

/-!
# The powers of the diagram of Lemma 15.17 from an actual reading cut by a projection (Lemma 15.17)

Lemma 15.17 (the super fibre on a
simple component of the endomorphisms of the unit), Lemma 17.24.

At a simple component `o` of the unit the reading of an arrow is cut by the projection of the component, which need not
be actual. If the reading of the diagram `G` of a Frobenius algebra is a multiple of `P ≫ W`, for an actual diagram of
Lemma 15.17 `W = centreW d m η c` and an idempotent `P` commuting with `W`, the powers of the
reading are the cuts by `P` of
the powers of a multiple of `W` (`pow_cut_asHom`), and a fixed linear image of finitely many rays is finitely many rays:
the reading of `G` in a super fibre has finite power rays (`finitePowerRays_centreDiagram_of_cut_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Symmetric (sepMorW UnitarySuperFibre)

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- **The powers of a multiple of a cut by a commuting idempotent are the cuts of the powers.** -/
theorem pow_cut_asHom {H : C} (P W : H ⟶ H) (hPP : P ≫ P = P) (hPW : W ≫ P = P ≫ W) (k : ℂ) (n : ℕ) :
    (End.of (k • (P ≫ W)) ^ (n + 1)).asHom = P ≫ (End.of (k • W) ^ (n + 1)).asHom := by
  induction n with
  | zero => simp only [zero_add, pow_one, Linear.comp_smul]
  | succ n ih =>
    rw [pow_succ (End.of (k • (P ≫ W))) (n + 1), pow_succ (End.of (k • W)) (n + 1), End.mul_asHom,
      End.mul_asHom, ih]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
    rw [← Category.assoc W P, hPW, Category.assoc, ← Category.assoc P P, hPP]

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  (act : ActualClass d)

variable {S : Type u'} [Category.{v'} S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] {e : MonoidalDagger S}

/-- **The powers of the diagram of Lemma 15.17 are actual, up to a cut** (Lemma 15.17): if an injective
multiplicative reading of the endomorphisms of a Frobenius algebra carries its diagram `G` to a multiple of `P ≫ W`,
with `W` the diagram of Lemma 15.17 of actual maps of an ambient with finitely many actual rays and `P` an idempotent
commuting with `W`, the reading of `G` in a super fibre has finite power rays. -/
theorem finitePowerRays_centreDiagram_of_cut_reading (ω : UnitarySuperFibre S e) (A : FrobeniusAlgebra e) {H : C}
    (Φ : (A.obj ⟶ A.obj) →ₗ[ℂ] (H ⟶ H)) (hΦ : Function.Injective Φ)
    (hmul : ∀ f g : A.obj ⟶ A.obj, Φ (f ≫ g) = Φ f ≫ Φ g)
    (finite : ActualFiniteRays act) {m : H ⊗ H ⟶ H} {η : 𝟙_ C ⟶ H} {c : H ⊗ H ⟶ H ⊗ H} (hm : m ∈ act.actual)
    (hη : η ∈ act.actual) (hc : c ∈ act.actual) (P : H ⟶ H) (hPP : P ≫ P = P)
    (hPW : centreW d m η c ≫ P = P ≫ centreW d m η c) (k : ℂ)
    (hread : Φ (centreDiagram A) = k • (P ≫ centreW d m η c)) :
    FinitePowerRays (ω.map (centreDiagram A)) := by
  have hW := finitePowerRays_smul_actual finite (centreW_mem act hm hη hc) k
  have himg := finite_rays_image (Linear.leftComp ℂ H P) hW
  refine finitePowerRays_of_reading ω Φ hΦ hmul (centreDiagram A) (himg.subset ?_)
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  refine ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, ?_⟩
  show projectiveRay ℂ (P ≫ (End.of (k • centreW d m η c) ^ (n + 1)).asHom) =
    projectiveRay ℂ (End.of (Φ (centreDiagram A)) ^ (n + 1)).asHom
  rw [hread, pow_cut_asHom P _ hPP hPW k n]

end SymPlGH.Evaluation.Odd.Fine
