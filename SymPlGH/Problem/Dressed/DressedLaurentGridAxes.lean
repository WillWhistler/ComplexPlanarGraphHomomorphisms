module

public import SymPlGH.Problem.PureGridLaurentExponents
public import SymPlGH.Problem.Dressed.DressedLaurentActiveSample
public import SymPlGH.Problem.Projected.ProjectedGramGridTransversal
public import SymPlGH.Problem.GridSignNormalization

/-!
# Active axes of the projected cross family

A sample activating every nontrivial Laurent character also has
a live projected entry. Projectivity gives a live full projection
at that sample. The component cap then bounds its active axes by
the number already visible at the base.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r

/-- Read a Laurent point on the original physical grid. -/
theorem laurentDresser_pureGrid_val {g m n d : ℕ}
    (left : Fin l ≃ Fin m × Cube d) (right : Fin r ≃ Fin n × Cube d)
    (base : Fin g → Multiplicative ℤ) (parameter : Fin d → Fin g → Multiplicative ℤ)
    (z : Fin g → Qbarˣ) (x : Dom 0) (y : Dom 1) :
    (laurentDresser (pureGridLaurentExponent left right base parameter) z (x,y) : Qbar) =
      (evalLaurentExponents z base : Qbar) *
        cubeCoordinateProduct (fun h => (evalLaurentExponents z (parameter h) : Qbar))
          (left ((leftDomainEquiv l r).symm x)).2 (right ((rightDomainEquiv l r).symm y)).2 := by
  obtain ⟨i,rfl⟩ := (leftDomainEquiv l r).surjective x
  obtain ⟨j,rfl⟩ := (rightDomainEquiv l r).surjective y
  rw [laurentDresser_pureGrid_read]
  simp only [Units.val_mul, Equiv.symm_apply_apply, cubeCoordinateProduct]
  congr 1
  let factor (h : Fin d) :=
    if (left i).2 h = (right j).2 h then (1 : Qbarˣ) else evalLaurentExponents z (parameter h)
  change ((∏ h, factor h : Qbarˣ) : Qbar) = _
  calc
    _ = ∏ h, (factor h : Qbar) := map_prod (Units.coeHom Qbar) factor _
    _ = _ := Finset.prod_congr rfl (fun h _ => by
      by_cases equal : (left i).2 h = (right j).2 h <;> simp only [factor,equal,ite_true,ite_false,Units.val_one])


set_option backward.isDefEq.respectTransparency false in
/-- Every axis in the Laurent family already occurs in the base
quotient. The bound uses the physical component cap at one
sample and the numbering of the base proportional classes. -/
theorem activeLaurentAxes_iff_baseProjectedGrid
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    {g m n d : ℕ} {I : Type}
    (left : Fin l ≃ Fin m × Cube d) (right : Fin r ≃ Fin n × Cube d)
    (base : Fin g → Multiplicative ℤ) (parameter : Fin d → Fin g → Multiplicative ℤ)
    (H : Matrix (Dom 0) (Dom 0) Qbar) (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I)
    (z₀ : Fin g → Qbarˣ)
    (legal : ∀ z : Fin g → Qbarˣ, D.RespectsActualCrossRelations
      (laurentDresser (pureGridLaurentExponent left right base parameter) z))
    (baseLive : ∀ x y, (qbarGramTopProjection H * D.dressedCrossTable 1) x y ≠ 0)
    (atBase : ∀ x y, D.dressedCrossTable 1 x y / (qbarGramTopProjection H * D.dressedCrossTable 1) x y =
      (laurentDresser (pureGridLaurentExponent left right base parameter) z₀ (x,y) : Qbar))
    (projective : ∀ z : Fin g → Qbarˣ, ∃ a : Qbar,
      qbarGramTopProjection H * D.dressedCrossTable
        (laurentDresser (pureGridLaurentExponent left right base parameter) z) =
          a • (qbarGramTopProjection H * D.dressedCrossTable 1))
    (reduced : D.HasReducedCore)
    (grid : Fin q ≃ I × Cube (Fintype.card
      (ActiveIsingAxes (fun h => (evalLaurentExponents z₀ (parameter h) : Qbar)))))
    (readsComponent : ∀ x : Dom 0, (grid (D.quotientClass x.val)).1 = C.component x) :
    ∀ h, parameter h ≠ 1 ↔ (evalLaurentExponents z₀ (parameter h) : Qbar) ≠ 1 := by
  let κ (h : Fin d) := (evalLaurentExponents z₀ (parameter h) : Qbar)
  let exponent := pureGridLaurentExponent left right base parameter
  let P := qbarGramTopProjection H
  let N (z : Fin g → Qbarˣ) := laurentDresser exponent z
  let character (h : {i // parameter i ≠ 1}) (t : Fin g) := Multiplicative.toAdd (parameter h.val t)
  have nonconstant (h : {i // parameter i ≠ 1}) : character h ≠ 0 := by
    intro trivial
    apply h.property
    funext t
    exact congrFun trivial t
  let x₀ := Classical.choice (inferInstance : Nonempty (Dom 0))
  let y₀ := Classical.choice (inferInstance : Nonempty (Dom 1))
  obtain ⟨z,live,avoids⟩ := D.exists_dressedLiveProjection_activeLaurentSample P exponent x₀ y₀
    (baseLive x₀ y₀) (fun h => κ h.val) character nonconstant
  obtain ⟨a,projection⟩ := projective z
  have aLive : a ≠ 0 := by
    intro dead
    apply live
    change (P * D.dressedCrossTable (N z)) x₀ y₀ = _
    rw [projection,dead,zero_smul,Matrix.zero_apply]
  let κ' (h : Fin d) := κ h * (evalLaurentExponents z (parameter h) : Qbar)
  have βActive (h : {i // parameter i ≠ 1}) : κ' h.val ≠ 1 := by
    have read : (evalLaurentExponents z (parameter h.val) : Qbar) =
        ∏ t, (z t : Qbar) ^ character h t := by
      change ((∏ t, z t ^ character h t : Qbarˣ) : Qbar) = _
      have coeProduct : ((∏ t, z t ^ character h t : Qbarˣ) : Qbar) =
          ∏ t, ((z t ^ character h t : Qbarˣ) : Qbar) :=
        map_prod (Units.coeHom Qbar) (fun t => z t ^ character h t) _
      rw [coeProduct]
      simp only [Units.val_zpow_eq_zpow_val]
    simpa only [κ',read] using avoids h
  have baseActive (h : ActiveIsingAxes κ) : parameter h.val ≠ 1 := by
    intro trivial
    apply h.property
    change (evalLaurentExponents z₀ (parameter h.val) : Qbar) = 1
    rw [trivial,map_one,Units.val_one]
  suffices axes : ∀ h, parameter h ≠ 1 → κ h ≠ 1 from
    fun h => ⟨axes h, fun active => baseActive ⟨h,active⟩⟩
  have sampleLive (x : Dom 0) (y : Dom 1) : (P * D.dressedCrossTable (N z)) x y ≠ 0 := by
    rw [projection, Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero aLive (baseLive x y)
  have changePoint (x : Dom 0) (y : Dom 1) :
      D.dressedCrossTable (N z) x y / (P * D.dressedCrossTable (N z)) x y =
        a⁻¹ * ((N z₀ (x,y) : Qbar) * (N z (x,y) : Qbar)) := by
    have dress : D.dressedCrossTable (N z) x y =
        D.dressedCrossTable 1 x y * (N z (x,y) : Qbar) := by simp [dressedCrossTable]
    rw [dress,projection,Matrix.smul_apply,smul_eq_mul,← atBase x y]
    have oldLive : (P * D.dressedCrossTable 1) x y ≠ 0 := baseLive x y
    field_simp
  let rowSite (x : Dom 0) := (left ((leftDomainEquiv l r).symm x)).2
  let colSite (y : Dom 1) := (right ((rightDomainEquiv l r).symm y)).2
  have colOnto : Function.Surjective colSite := by
    intro site
    let i := (right ((rightDomainEquiv l r).symm y₀)).1
    exact ⟨rightDomainEquiv l r (right.symm (i,site)),by simp [colSite]⟩
  let scale : Qbar := a⁻¹ * ((evalLaurentExponents z₀ base : Qbar) * (evalLaurentExponents z base : Qbar))
  have sampleShape (x : Dom 0) (y : Dom 1) :
      D.dressedCrossTable (N z) x y / (P * D.dressedCrossTable (N z)) x y =
        scale * cubeCoordinateProduct κ' (rowSite x) (colSite y) := by
    rw [changePoint x y,show N = _ from rfl,laurentDresser_pureGrid_val,laurentDresser_pureGrid_val]
    rw [show κ' = _ from rfl, cubeCoordinateProduct_mul]
    dsimp only [scale,rowSite,colSite,κ]
    ac_rfl
  have neutral (x y : Dom 0) (same : D.quotientClass x.val = D.quotientClass y.val) (t : Dom 1) :
      D.dressedCrossTable (N z) x t / (P * D.dressedCrossTable (N z)) x t =
        D.dressedCrossTable (N z) y t / (P * D.dressedCrossTable (N z)) y t := by
    have twins := (D.nativeTwins_iff_quotientClass 0 x y).mpr same
    have reads (w : Fin g → Qbarˣ) : N w (x,t) = N w (y,t) :=
      (legal w).twin_constant D twins rfl
    rw [changePoint x t,changePoint y t,reads z₀,reads z]
  have count := activeAxes_le_baseGrid_of_projectedGram H C _
    sampleLive (fun x => D.quotientClass x.val) (D.quotientClass_surjective reduced 0)
    grid readsComponent neutral rowSite colSite colOnto scale
    (mul_ne_zero (inv_ne_zero aLive) (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))) κ' sampleShape
  let injectBase (h : ActiveIsingAxes κ) : {i // parameter i ≠ 1} := ⟨h.val,baseActive h⟩
  have injective : Function.Injective injectBase := fun _ _ eq =>
    Subtype.ext (congrArg (fun h : {i // parameter i ≠ 1} => h.val) eq)
  let injectSample (h : {i // parameter i ≠ 1}) : ActiveIsingAxes κ' := ⟨h.val,βActive h⟩
  have back : Fintype.card {i // parameter i ≠ 1} ≤ Fintype.card (ActiveIsingAxes κ) :=
    (Fintype.card_le_of_injective injectSample (fun _ _ eq => Subtype.ext
      (congrArg (fun h : ActiveIsingAxes κ' => h.val) eq))).trans count
  have onto := ((Fintype.bijective_iff_injective_and_card injectBase).mpr
    ⟨injective,le_antisymm (Fintype.card_le_of_injective injectBase injective) back⟩).2
  intro h live
  obtain ⟨j,hj⟩ := onto ⟨h,live⟩
  have reads : j.val = h := congrArg (fun h : {i // parameter i ≠ 1} => h.val) hj
  exact reads ▸ j.property

end SymPlGH.TwoSorted.TwinPhaseCompletionData
