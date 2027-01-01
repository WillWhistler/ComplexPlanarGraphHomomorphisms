module

public import SymPlGH.Problem.Ising.IsingComponentTransversal
public import SymPlGH.Problem.QbarGramComponentCaps

/-!
# Active grid sites of an exact projected Gram quotient

The normalized cap gives coverage of every active grid site in
each physical component. Rows at the same active site within a
component are proportional in the original block. Passing to
its proportional classes therefore gives one class at each site.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open SymPlGH.Core SymPlGH.Bridge
open SymPlGH.Statement (Qbar)
open scoped Classical Matrix BigOperators

/-- A nonsingular Ising tensor has distinct rows. -/
theorem cubeCoordinateProduct_rows_injective {d : ℕ}
    (a : Fin d → Qbar) (strict : ∀ j, a j ^ 2 ≠ 1) :
    Function.Injective (fun s : Cube d => cubeCoordinateProduct a s) := by
  let M := Matrix.of (cubeCoordinateProduct a)
  have mulInjective := Matrix.vecMul_injective_iff_isUnit.mpr (cubeCoordinateProduct_matrix_isUnit a strict)
  intro x y equal
  have rows : M x = M y := equal
  have vectors : (Pi.single x (1 : Qbar)) ᵥ* M = (Pi.single y (1 : Qbar)) ᵥ* M := by
    rw [Matrix.single_one_vecMul, Matrix.single_one_vecMul]
    exact rows
  have coordinate := congrFun (mulInjective vectors) x
  by_contra different
  simp only [Pi.single_eq_same,Pi.single_eq_of_ne different,one_ne_zero] at coordinate

private theorem activeSite_eq_of_identicalGridRows {d : ℕ}
    (parameter : Fin d → Qbar) (notMinusOne : ∀ j, parameter j ≠ -1)
    (x y : Cube d) (same : ∀ t, cubeCoordinateProduct parameter x t = cubeCoordinateProduct parameter y t) :
    isingActiveSite parameter x = isingActiveSite parameter y := by
  apply cubeCoordinateProduct_rows_injective (isingActiveParameter parameter)
    (fun j => sq_ne_one_iff.mpr ⟨(activeIsingAxis parameter j).property,notMinusOne _⟩)
  funext s
  obtain ⟨t,rfl⟩ := isingActiveSite_surjective parameter s
  exact (cubeCoordinateProduct_eq_active parameter x t).symm.trans
    ((same t).trans (cubeCoordinateProduct_eq_active parameter y t))

set_option backward.isDefEq.respectTransparency false in
/-- The cap of a projected quotient hits every active site on
each component and excludes a parameter equal to minus one. -/
theorem projectedGramGrid_component_surjective
    {X Y I : Type} [Fintype X] [Fintype Y] [Nonempty X] {d : ℕ}
    (H : Matrix X X Qbar) (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I)
    (A : Matrix X Y Qbar) (nonzero : ∀ x y, (qbarGramTopProjection H * A) x y ≠ 0)
    (rowSite : X → Cube d) (columnSite : Y → Cube d) (columnOnto : Function.Surjective columnSite)
    (scale : Qbar) (parameter : Fin d → Qbar)
    (shape : ∀ x y, A x y / (qbarGramTopProjection H * A) x y =
      scale * cubeCoordinateProduct parameter (rowSite x) (columnSite y)) :
    (∀ j, parameter j ≠ -1) ∧
      ∀ i : I, Function.Surjective (fun x : {x // C.component x = i} =>
        isingActiveSite parameter (rowSite x.val)) := by
  let S (a : I) := {x // C.component x = a}
  have sums (a : I) (t : Cube d) :
      (∑ x : S a, scale * cubeCoordinateProduct parameter (rowSite x.val) t) =
        (Fintype.card (S a) : Qbar) := by
    obtain ⟨y,rfl⟩ := columnOnto t
    simpa only [shape] using qbarGramTopProjection_component_cap H C A nonzero a y
  have sizeLive (a : I) : (Fintype.card (S a) : Qbar) ≠ 0 := by
    obtain ⟨x,hx⟩ := C.onto a
    let _ : Nonempty (S a) := ⟨⟨x,hx⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let i₀ := C.component (Classical.choice inferInstance)
  exact ⟨isingParameter_ne_neg_one_of_constant_columns parameter (rowSite ∘ Subtype.val)
    (Fintype.card (S i₀) : Qbar) (sizeLive i₀) (fun _ => scale) (sums i₀),
    fun i => isingActiveSite_surjective_of_uniformColumnSums parameter (rowSite ∘ Subtype.val)
      (fun _ => scale) (Fintype.card (S i) : Qbar) (sizeLive i) (sums i)⟩

private theorem same_site_of_twinRows {X Y : Type} {d : ℕ}
    (rowSite : X → Cube d) (columnSite : Y → Cube d) (columnOnto : Function.Surjective columnSite)
    (parameter : Fin d → Qbar) (notMinusOne : ∀ j, parameter j ≠ -1) (scale : Qbar)
    (scaleLive : scale ≠ 0) (x y : X)
    (equal : ∀ z, scale * cubeCoordinateProduct parameter (rowSite x) (columnSite z) =
      scale * cubeCoordinateProduct parameter (rowSite y) (columnSite z)) :
    isingActiveSite parameter (rowSite x) = isingActiveSite parameter (rowSite y) := by
  apply activeSite_eq_of_identicalGridRows parameter notMinusOne
  intro u
  obtain ⟨z,rfl⟩ := columnOnto u
  exact mul_left_cancel₀ scaleLive (equal z)

set_option backward.isDefEq.respectTransparency false in
/-- Number the original classes independently by their Gram component
and the active sites of the zero-free projected quotient. -/
theorem exists_projectedGramGridClassEquiv
    {X Y I J : Type} [Fintype X] [Fintype Y] [Nonempty X] {d : ℕ}
    (H : Matrix X X Qbar) (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I)
    (A : Matrix X Y Qbar) (nonzero : ∀ x y, (qbarGramTopProjection H * A) x y ≠ 0)
    (cls : X → J) (onto : Function.Surjective cls)
    (component : ∀ x y, cls x = cls y → C.component x = C.component y)
    (reduced : ∀ x y (scale : Qbarˣ), (∀ t, A x t = (scale : Qbar) * A y t) → cls x = cls y)
    (neutral : ∀ x y, cls x = cls y → ∀ z,
      A x z / (qbarGramTopProjection H * A) x z = A y z / (qbarGramTopProjection H * A) y z)
    (rowSite : X → Cube d) (columnSite : Y → Cube d) (columnOnto : Function.Surjective columnSite)
    (scale : Qbar) (scaleLive : scale ≠ 0) (parameter : Fin d → Qbar)
    (shape : ∀ x y, A x y / (qbarGramTopProjection H * A) x y =
      scale * cubeCoordinateProduct parameter (rowSite x) (columnSite y)) :
    (∀ j, parameter j ≠ -1) ∧
      ∃ e : J ≃ I × Cube (Fintype.card (ActiveIsingAxes parameter)),
        ∀ x, e (cls x) = (C.component x, isingActiveSite parameter (rowSite x)) := by
  let P := qbarGramTopProjection H
  let S (a : I) := {x // C.component x = a}
  let site (x : X) := isingActiveSite parameter (rowSite x)
  obtain ⟨notMinusOne,ontoComponent⟩ :=
    projectedGramGrid_component_surjective H C A nonzero rowSite columnSite columnOnto scale parameter shape
  have neutralSite (x y : X) (same : cls x = cls y) : site x = site y := by
    apply same_site_of_twinRows rowSite columnSite columnOnto parameter notMinusOne scale scaleLive x y
    intro z
    exact (shape x z).symm.trans ((neutral x y same z).trans (shape y z))
  have reflect (x y : X) (same : C.component x = C.component y) (siteEq : site x = site y) :
      cls x = cls y := by
    let i := C.component x
    let a : S i := ⟨x,rfl⟩
    let b : S i := ⟨y,same.symm⟩
    obtain ⟨phase,values,read⟩ := exists_qbarGramTopProjection_componentRows H C A i
    have crossRead (w : X) (t : Y) :
        A w t = (scale * cubeCoordinateProduct parameter (rowSite w) (columnSite t)) * (P * A) w t :=
      (div_eq_iff (nonzero w t)).mp (shape w t)
    refine reduced x y (phase a / phase b) (fun t => ?_)
    have gridEq : cubeCoordinateProduct parameter (rowSite x) (columnSite t) =
        cubeCoordinateProduct parameter (rowSite y) (columnSite t) := by
      rw [cubeCoordinateProduct_eq_active parameter (rowSite x) (columnSite t),
        cubeCoordinateProduct_eq_active parameter (rowSite y) (columnSite t)]
      exact congrArg (fun w => cubeCoordinateProduct (isingActiveParameter parameter) w
        (isingActiveSite parameter (columnSite t))) siteEq
    have fromA : (P * A) x t = (phase a : Qbar) * values t := read a t
    have fromB : (P * A) y t = (phase b : Qbar) * values t := read b t
    rw [crossRead x t,crossRead y t,gridEq,fromA,fromB,Units.val_div_eq_div_val]
    have live : (phase b : Qbar) ≠ 0 := (phase b).ne_zero
    field_simp
  choose representative keeps using onto
  let locate (j : J) := (C.component (representative j),site (representative j))
  have exact (x : X) : locate (cls x) = (C.component x,site x) :=
    Prod.ext (component _ _ (keeps _)) (neutralSite _ _ (keeps _))
  have bijective : Function.Bijective locate := by
    constructor
    · intro x y equal
      have h := reflect (representative x) (representative y)
        (congrArg Prod.fst equal) (congrArg Prod.snd equal)
      exact (keeps x).symm.trans (h.trans (keeps y))
    · rintro ⟨i,t⟩
      obtain ⟨x,reads⟩ := ontoComponent i t
      exact ⟨cls x.val, (exact x.val).trans (Prod.ext x.property reads)⟩
  exact ⟨notMinusOne,Equiv.ofBijective locate bijective,exact⟩

set_option backward.isDefEq.respectTransparency false in
/-- Once the base classes have been numbered by a component and
a site, any other quotient read using the same projector has at
most that many active coordinates. -/
theorem activeAxes_le_baseGrid_of_projectedGram
    {X Y I J : Type} [Fintype X] [Fintype Y] [Nonempty X] {d n : ℕ}
    (H : Matrix X X Qbar) (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I)
    (A : Matrix X Y Qbar) (nonzero : ∀ x y, (qbarGramTopProjection H * A) x y ≠ 0)
    (cls : X → J) (onto : Function.Surjective cls)
    (grid : J ≃ I × Cube n) (readsComponent : ∀ x, (grid (cls x)).1 = C.component x)
    (neutral : ∀ x y, cls x = cls y → ∀ z,
      A x z / (qbarGramTopProjection H * A) x z = A y z / (qbarGramTopProjection H * A) y z)
    (rowSite : X → Cube d) (columnSite : Y → Cube d) (columnOnto : Function.Surjective columnSite)
    (scale : Qbar) (scaleLive : scale ≠ 0) (parameter : Fin d → Qbar)
    (shape : ∀ x y, A x y / (qbarGramTopProjection H * A) x y =
      scale * cubeCoordinateProduct parameter (rowSite x) (columnSite y)) :
    Fintype.card (ActiveIsingAxes parameter) ≤ n := by
  obtain ⟨notMinusOne,ontoComponent⟩ :=
    projectedGramGrid_component_surjective H C A nonzero rowSite columnSite columnOnto scale parameter shape
  let i := C.component (Classical.choice inferInstance)
  let target (x : X) := isingActiveSite parameter (rowSite x)
  have same (x y : X) (eq : cls x = cls y) : target x = target y := by
    apply same_site_of_twinRows rowSite columnSite columnOnto parameter notMinusOne scale scaleLive x y
    intro z
    exact (shape x z).symm.trans ((neutral x y eq z).trans (shape y z))
  choose representative keep using onto
  let send (t : Cube n) := target (representative (grid.symm (i,t)))
  have surjective : Function.Surjective send := by
    intro z
    obtain ⟨x,hx⟩ := ontoComponent i z
    let t := (grid (cls x.val)).2
    have point : grid (cls x.val) = (i,t) := Prod.ext ((readsComponent x.val).trans x.property) rfl
    have classEq : cls (representative (grid.symm (i,t))) = cls x.val := by
      rw [keep, ← point, Equiv.symm_apply_apply]
    exact ⟨t,(same _ _ classEq).trans hx⟩
  have card := Fintype.card_le_of_surjective send surjective
  simp only [Cube,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at card
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp card

end SymPlGH.TwoSorted
