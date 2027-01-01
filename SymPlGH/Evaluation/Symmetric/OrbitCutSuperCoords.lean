module

public import SymPlGH.Evaluation.Symmetric.OrbitCutFermion
public import SymPlGH.Evaluation.Symmetric.FermionNeutralComponents
public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupSuperCoords
public import SymPlGH.Evaluation.Ordinary.Palette.CutRosterCount

/-!
# Unitary super cup coordinates at a fermion of the pointed cut category

See Lemmas 17.16 and 17.19 and Section 17: the counit is a trace by the unitarity of the coordinates of the cup and
the standardness of the cup at the cut.

Let `f` be a fermion of the pointed cut category of a selected orbit acting on the roster cuts from the left, and let
`U i : 1 → W`, `V j : f → W` be orthonormal even and odd points of the object of a word resolving a projection `Π`,
whose products under `μ` are combinations of the even points with the coefficients `M` and with the unit `η` a
combination of the even points with the coefficients `e`. If the read cup `η μ^*` of the word is standard in the
regular fibre over the roster and graded by `Π`, the cup coordinates `C(a, b) = Σ_i e_i M̄(a, b, i)` on the even
and on the odd points are unitary (`fermionCut_cupCoord_unitary`). At the two roster cuts `l = (b, 0)`, `m = (b, 1)`
of a pair, the even points are bent at `l` and the odd points between `m` and `l`, with the moves of the cuts by the
fermion from the left, which contract through the square `ε` (`coord_unitary_of_superGraded`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents Matrix
open scoped InnerProductSpace
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary (flipLabel)

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal

local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

variable {L : Type} {A : Alphabet L}
  {squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g}

/-- The entries of `Cᴴ C = 1` in the order of the cup coordinates. -/
theorem sum_mul_star_of_conjTranspose_mul {k : Type} [Fintype k] [DecidableEq k] (Cm : Matrix k k ℂ)
    (h : Cmᴴ * Cm = 1) (n b : k) : ∑ a, Cm a b * star (Cm a n) = if n = b then 1 else 0 := by
  have e := congrFun (congrFun h n) b
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  simp only [conjTranspose_apply] at e
  rw [← e]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- **The cup coordinates of even and odd points at a fermion of the pointed cut category are
unitary** (Lemmas 17.16 and 17.19): if the read cup `η μ^*` of a word is standard in the regular
fibre over the roster and graded by a projection
`Π` resolved by orthonormal even points `U` and odd points `V` on the fermion, whose products are the combinations of
the even points with the coefficients `M` and whose unit has the coefficients `e` on the even points, then `C(a, b) =
Σ_i e_i M̄(a, b, i)` is unitary on the even and on the odd points. -/
theorem fermionCut_cupCoord_unitary (cf : CutFermion S squares) (Lf : LeftFermion cf.move)
    (R : GeneratedReading (DOC) A) {X : Word L} (ω : A.homSpan .empty (.tensor X X))
    (hstd : Ordinary.CupStandard (orbitCutRegularFibre S squares R) ω)
    {m m' : ℕ} {Pr : R.w X ⟶ R.w X} {U : Fin m → (𝟙_ (OC) ⟶ R.w X)} {V : Fin m' → (cf.obj ⟶ R.w X)}
    {μ : R.w X ⊗ R.w X ⟶ R.w X} {η : 𝟙_ (OC) ⟶ R.w X}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
    (orthU : ∀ i i', U i' ≫ (DOC).adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (orthV : ∀ j j', V j' ≫ (DOC).adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
    (total : Pr = ∑ i, (DOC).adjoint (U i) ≫ U i + ∑ j, (DOC).adjoint (V j) ≫ V j)
    (ee : ∀ i j, (λ_ (𝟙_ (OC))).inv ≫ (U i ⊗ₘ U j) ≫ μ = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
    (oo : ∀ i j, cf.square.inv ≫ (V i ⊗ₘ V j) ≫ μ = ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
    (unit : η = ∑ k, e (.inl k) • U k)
    (hread : Ordinary.Palette.readCup R ω = η ≫ (DOC).adjoint μ)
    (hgr : Ordinary.Palette.readCup R ω ≫ (Pr ▷ R.w X) = Ordinary.Palette.readCup R ω ≫ (R.w X ◁ Pr)) :
    (∀ n b : Fin m, ∑ a, (∑ i, e (.inl i) * star (M (.inl a) (.inl b) (.inl i))) *
        star (∑ i, e (.inl i) * star (M (.inl a) (.inl n) (.inl i))) = if n = b then 1 else 0) ∧
    (∀ n b : Fin m', ∑ a, (∑ i, e (.inl i) * star (M (.inr a) (.inr b) (.inl i))) *
        star (∑ i, e (.inl i) * star (M (.inr a) (.inr n) (.inl i))) = if n = b then 1 else 0) := by
  let := S.finiteLabels
  have : ∀ X Y : OC, FiniteDimensional ℂ (X ⟶ Y) :=
    (orbitCut_pointedLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso S.point squares).1
  obtain ⟨r, -⟩ := Ordinary.Palette.exists_rosterLeftPoint_base S
  let sp := (orbitRosterPointed S squares).fermionSplit cf.square cf.free
  let b := (sp.symm r).1
  have hne : ((b, false) : cf.Pairs × Bool) ≠ (b, true) := by simp
  have hβ : ∀ s s' : Bool, ∀ x y, ⟪Ordinary.Palette.bendAnti₂ cf.labels R ω (b, s) (b, s') x,
      Ordinary.Palette.bendAnti₂ cf.labels R ω (b, s) (b, s') y⟫_ℂ = ⟪y, x⟫_ℂ := fun s s' =>
    Ordinary.Palette.bendAnti₂_inner (orbitRosterPointed S squares) R ω hstd (sp (b, s)) (sp (b, s'))
  have hlu : ∀ Y : OC, (DOC).adjoint (λ_ Y).inv = (λ_ Y).hom := fun Y => by
    rw [← (DOC).adjoint_leftUnitor, (DOC).adjoint_adjoint]
  have hLf : ∀ ℓ, (DOC).adjoint (Lf.l ℓ).inv = (Lf.l ℓ).hom := fun ℓ => by
    rw [← Lf.unitary ℓ, (DOC).adjoint_adjoint]
  refine ⟨fun n c => ?_, fun n c => ?_⟩
  · refine sum_mul_star_of_conjTranspose_mul
      (Matrix.of fun a c => ∑ i, e (.inl i) * star (M (.inl a) (.inl c) (.inl i))) ?_ n c
    refine Ordinary.Palette.coord_unitary_of_superGraded cf.labels R ω (hβ false false) U V Pr total orthU hgr
      (λ_ (𝟙_ (OC))) ((DOC).adjoint_leftUnitor _)
      (λ_ (cf.labels.obj (b, false))).symm (hlu _) (λ_ (cf.labels.obj (b, false))).symm (hlu _)
      (by simp only [Iso.symm_hom]; monoidal)
      (fun h => Ordinary.Palette.eq_zero_of_iso_label cf.labels (c := (b, true)) (Lf.l (b, false)) hne h)
      (fun h => Ordinary.Palette.eq_zero_of_iso_label cf.labels (c := (b, true)) (Lf.l (b, false)) hne h)
      _ fun a c => ?_
    rw [hread, Ordinary.Palette.unit_adjoint_coeff U orthU (fun i => e (.inl i)) η unit μ _
      (fun i => M (.inl a) (.inl c) (.inl i)) ((Category.assoc _ _ _).trans (ee a c))]
    rfl
  · refine sum_mul_star_of_conjTranspose_mul
      (Matrix.of fun a c => ∑ i, e (.inl i) * star (M (.inr a) (.inr c) (.inl i))) ?_ n c
    have hcoh : (Lf.l (b, true)).inv ≫ (cf.obj ◁ (Lf.l (b, false)).inv) =
        (λ_ (cf.labels.obj (b, false))).inv ≫ (cf.square.inv ▷ cf.labels.obj (b, false)) ≫
          (α_ cf.obj cf.obj (cf.labels.obj (b, false))).hom := by
      rw [← cancel_mono ((cf.obj ◁ (Lf.l (b, false)).hom) ≫ (Lf.l (b, true)).hom)]
      conv_rhs => rw [Lf.square b]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
        id_whiskerRight]
    refine Ordinary.Palette.coord_unitary_of_superGraded cf.labels R ω (hβ false true) V U Pr
      (total.trans (add_comm _ _)) orthV hgr cf.square cf.unitary
      (Lf.l (b, false)).symm (hLf (b, false)) (Lf.l (b, true)).symm (hLf (b, true)) hcoh
      (fun h => Ordinary.Palette.eq_zero_of_iso_label cf.labels (λ_ _) hne.symm h)
      (fun h => Ordinary.Palette.eq_zero_of_iso_label cf.labels (λ_ _) hne h)
      _ fun a c => ?_
    rw [hread, Ordinary.Palette.unit_adjoint_coeff U orthU (fun i => e (.inl i)) η unit μ _
      (fun i => M (.inr a) (.inr c) (.inl i)) ((Category.assoc _ _ _).trans (oo a c))]
    rfl

end SymPlGH.Evaluation.Symmetric
