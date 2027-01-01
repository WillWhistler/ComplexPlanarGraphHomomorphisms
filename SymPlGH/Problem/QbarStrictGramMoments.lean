module

public import SymPlGH.Problem.StrictGramMoments
public import SymPlGH.Problem.ImaginaryUnitField
public import SymPlGH.Problem.CrossGeneratorFieldMap

/-!
# Strict Gram moments in the original algebraic closure

A single exact extension retains the paid coefficients, the
coordinate moduli and the physical torsion phases. Its conjugation
and imaginary unit supply the coherent disc machinery.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement
open PlanarHom.Boolean (Cube character)
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Classical BigOperators

variable {q k d : ℕ}

private theorem lift_exists_unit (F : ExactFieldPresentation) (u : Qbarˣ)
    (read : ∃ a : F.K, F.intoQbar a = (u : Qbar)) :
    ∃ a : F.Kˣ, F.intoQbar (a : F.K) = (u : Qbar) := by
  obtain ⟨a, same⟩ := read
  have live : a ≠ 0 := fun zero => u.ne_zero (by rw [← same,zero,map_zero])
  exact ⟨Units.mk0 a live,same⟩

set_option backward.isDefEq.respectTransparency false in
/-- The sign-character law is returned in the selected complex
embedding of the original algebraic phases. Its scalar is the
original moment at the zero cube point. -/
theorem qbarStrictGramMoments_character_of_notHard [Nonempty (Fin k)]
    (P : Presentation q q) (coord : Fin q ≃ Fin k × Cube d)
    (γ : Fin q → Qbarˣ) (ρ : Fin d → Qbarˣ) (scale : Qbarˣ)
    (torsion : ∀ x, IsOfFinOrder (γ x))
    (contracts : ∀ j, ‖qbarComplexEmbedding (ρ j : Qbar)‖ < 1)
    (read : ∀ x y, P.field.intoQbar (P.block x y) =
      ((γ x / γ y * scale * cubeCoordinateProduct ρ (coord x).2 (coord y).2 : Qbarˣ) : Qbar))
    (notHard : ¬ IsTuringHard P.symmetricBlockPresentation) (n : ℕ) :
    ∃ bits : Cube d, ∀ s : Cube d,
      qbarComplexEmbedding (gramCubeMoment coord (fun x => (γ x : Qbar)) n s) =
      qbarComplexEmbedding (gramCubeMoment coord (fun x => (γ x : Qbar)) n (fun _ => false)) *
        (character bits s : ℂ) := by
  let γSet : Finset Qbar := Finset.univ.image (fun x => (γ x : Qbar))
  let ρSet : Finset Qbar := Finset.univ.image (fun j => (ρ j : Qbar))
  let extra := insert (scale : Qbar) (γSet ∪ ρSet)
  obtain ⟨F,φ,conj,imaginary,φRead,conjugates,iRead,contains⟩ :=
    P.field.exists_conjugateFieldWithImaginaryUnit extra
  obtain ⟨c,cRead⟩ := lift_exists_unit F scale (contains _ (Finset.mem_insert_self _ _))
  have liftsGamma (x : Fin q) : ∃ a : F.Kˣ, F.intoQbar (a : F.K) = (γ x : Qbar) :=
    lift_exists_unit F (γ x) (contains _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩))))
  have liftsRho (j : Fin d) : ∃ a : F.Kˣ, F.intoQbar (a : F.K) = (ρ j : Qbar) :=
    lift_exists_unit F (ρ j) (contains _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))))
  choose a aRead using liftsGamma
  choose r rRead using liftsRho
  let Q := mapBlockField P F φ
  obtain ⟨p,pPositive,common⟩ := exists_rootOrder_of_zero_or_torsion
    (fun x => (γ x : Qbar)) (fun x =>
      Or.inr ((Units.coeHom Qbar).isOfFinOrder (torsion x)))
  have aRoot (x) : a x ^ p = 1 := by
    apply Units.ext
    apply F.intoQbar.injective
    rw [Units.val_pow_eq_pow_val,Units.val_one,map_pow,aRead,map_one]
    exact (common x).resolve_left (γ x).ne_zero
  have strict (j) : ‖F.complexEmbedding (r j : F.K)‖ < 1 := by
    change ‖qbarComplexEmbedding (F.intoQbar (r j : F.K))‖ < 1
    rw [rRead]
    exact contracts j
  have lifted (x y : Fin q) : Q.block x y =
      ((a x / a y * c * cubeCoordinateProduct r (coord x).2 (coord y).2 : F.Kˣ) : F.K) := by
    apply F.intoQbar.injective
    change F.intoQbar (φ (P.block x y)) = _
    rw [φRead,read]
    simp only [Units.val_mul,Units.val_div_eq_div_val,map_mul,map_div₀,aRead,cRead]
    congr 1
    unfold cubeCoordinateProduct
    simp only [Units.coe_prod,map_prod]
    apply Finset.prod_congr rfl
    intro j _
    by_cases equal : (coord x).2 j = (coord y).2 j
    · simp [equal]
    · simp [equal,rRead]
  have notHardQ : ¬ IsTuringHard Q.symmetricBlockPresentation := by
    intro hard
    change IsTuringHard (mapBlockField P F φ).symmetricBlockPresentation at hard
    rw [symmetricBlockPresentation_mapBlockField] at hard
    exact notHard (P.symmetricBlockPresentation.isTuringHard_of_mapField F φ hard)
  obtain ⟨bits, law⟩ := strictGramMoments_character_of_notHard Q coord a r c p pPositive
    aRoot strict lifted conj conjugates imaginary iRead notHardQ n
  have moment (s : Cube d) : F.intoQbar (gramCubeMoment coord (fun x => (a x : F.K)) n s) =
      gramCubeMoment coord (fun x => (γ x : Qbar)) n s := by
    simp only [gramCubeMoment,map_sum,map_pow,aRead]
  refine ⟨bits, fun s => ?_⟩
  have shape := law s
  change qbarComplexEmbedding (F.intoQbar (gramCubeMoment coord (fun x => (a x : F.K)) n s)) =
    qbarComplexEmbedding (F.intoQbar (gramCubeMoment coord (fun x => (a x : F.K)) n (fun _ => false))) *
        (character bits s : ℂ) at shape
  simpa only [moment] using shape

end SymPlGH.TwoSorted
