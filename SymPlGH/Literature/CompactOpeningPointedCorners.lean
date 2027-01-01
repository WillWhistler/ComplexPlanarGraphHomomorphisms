module

public import SymPlGH.Literature.CompactOpeningOrbitMonoidalQuotient

/-!
# Point cuts of invertible labels

In finite function coordinates, the unit point idempotents give
orthogonal cuts of each object. Tensor invertibility identifies the
endomorphisms of the object with the unit algebra, so every nonzero
point cut has a scalar endomorphism corner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open scoped Classical

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
variable {P : Type*}

/-- Function coordinates on the unit algebra, with its composition and identity. -/
structure UnitPointChart (P : Type*) where
  read : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[ℂ] (P → ℂ)
  read_comp : ∀ u v, read (u ≫ v) = read u * read v
  read_id : read (𝟙 (𝟙_ C)) = 1

namespace UnitPointChart

variable (chart : UnitPointChart (C := C) P)

/-- The minimal unit projection associated to a coordinate point. -/
def point (x : P) : 𝟙_ C ⟶ 𝟙_ C :=
  chart.read.symm (fun y => if y = x then 1 else 0)

/-- The unit point at `x` reads as the indicator of `x`. -/
@[simp] theorem read_point (x y : P) : chart.read (chart.point x) y = if y = x then 1 else 0 := by
  simp only [point, LinearEquiv.apply_symm_apply]

/-- Point idempotents are orthogonal. -/
theorem point_comp (x y : P) :
    chart.point x ≫ chart.point y = if x = y then chart.point x else 0 := by
  apply chart.read.injective
  funext z
  by_cases xy : x = y
  · subst y
    by_cases zx : z = x <;> simp [chart.read_comp, zx]
  · by_cases zx : z = x
    · subst z
      simp [chart.read_comp, xy]
    · simp [chart.read_comp, xy, zx]

/-- Each point idempotent is idempotent. -/
@[simp] theorem point_idempotent (x : P) : chart.point x ≫ chart.point x = chart.point x := by
  rw [chart.point_comp, ite_eq_left rfl]

/-- A point idempotent compresses unit endomorphisms to scalars. -/
theorem point_corner (x : P) (u : 𝟙_ C ⟶ 𝟙_ C) :
    chart.point x ≫ u ≫ chart.point x = chart.read u x • chart.point x := by
  apply chart.read.injective
  funext z
  by_cases zx : z = x
  · subst z
    simp [chart.read_comp]
  · simp [chart.read_comp, zx]

/-- Each point idempotent is nonzero. -/
theorem point_ne_zero (x : P) : chart.point x ≠ 0 := by
  intro zero
  have eq := congrArg (fun u => chart.read u x) zero
  simp at eq

/-- The point idempotents sum to the identity. -/
theorem point_sum [Fintype P] : ∑ x, chart.point x = 𝟙 (𝟙_ C) := by
  apply chart.read.injective
  funext y
  simp only [map_sum, Finset.sum_apply, read_point, chart.read_id, Pi.one_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The point idempotents are self-adjoint. -/
theorem point_adjoint (D : MonoidalDagger C)
    (starRead : ∀ u x, chart.read (D.adjoint u) x = star (chart.read u x)) (x : P) :
    D.adjoint (chart.point x) = chart.point x := by
  apply chart.read.injective
  funext y
  by_cases same : y = x <;> simp [starRead, same]

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

private def rightUnitLinear (W : C) : (𝟙_ C ⟶ 𝟙_ C) →ₗ[ℂ] (W ⟶ W) :=
  (End.linearEquiv (R := ℂ)).toLinearMap.comp
    ((rightUnitEndAlgHom W).toLinearMap.comp (End.linearEquiv (R := ℂ)).symm.toLinearMap)

private theorem rightUnitLinear_apply (W : C) (u : 𝟙_ C ⟶ 𝟙_ C) :
    rightUnitLinear W u = rightUnitEnd W u := rfl

private theorem rightUnitLinear_comp (W : C) (u v : 𝟙_ C ⟶ 𝟙_ C) :
    rightUnitLinear W (u ≫ v) = rightUnitLinear W u ≫ rightUnitLinear W v :=
  congrArg End.asHom (map_mul (rightUnitEndAlgHom W) (End.of v) (End.of u))

private theorem rightUnitLinear_id (W : C) : rightUnitLinear W (𝟙 (𝟙_ C)) = 𝟙 W :=
  congrArg End.asHom (map_one (rightUnitEndAlgHom W))

/-- The right-unit cut of an object at a point. -/
def cut (W : C) (x : P) : W ⟶ W := rightUnitEnd W (chart.point x)

/-- Point cuts at distinct points are orthogonal, and each is idempotent. -/
theorem cut_comp (W : C) (x y : P) :
    chart.cut W x ≫ chart.cut W y = if x = y then chart.cut W x else 0 := by
  change rightUnitLinear W (chart.point x) ≫ rightUnitLinear W (chart.point y) = _
  rw [← rightUnitLinear_comp, chart.point_comp]
  by_cases same : x = y <;>
    simp only [same, ite_true, ite_false, rightUnitLinear_apply, cut, map_zero]

/-- Each point cut is idempotent. -/
@[simp] theorem cut_idempotent (W : C) (x : P) :
    chart.cut W x ≫ chart.cut W x = chart.cut W x := by
  rw [chart.cut_comp, ite_eq_left rfl]

/-- The point cuts of an object sum to its identity. -/
theorem cut_sum [Fintype P] (W : C) : ∑ x, chart.cut W x = 𝟙 W := by
  change (∑ x, rightUnitLinear W (chart.point x)) = 𝟙 W
  rw [← map_sum, chart.point_sum, rightUnitLinear_id]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- If the chart reads adjoints as conjugates, each point cut is self-adjoint. -/
theorem cut_adjoint (D : MonoidalDagger C)
    (starRead : ∀ u x, chart.read (D.adjoint u) x = star (chart.read u x)) (W : C) (x : P) :
    D.adjoint (chart.cut W x) = chart.cut W x := by
  first | rw [cut, rightUnitEnd_adjoint D, chart.point_adjoint D starRead] | (rw [cut]; dsimp only; rw [rightUnitEnd_adjoint D, chart.point_adjoint D starRead])

/-- The point cuts of a tensor-invertible object are nonzero. -/
theorem cut_ne_zero {W : C} (h : TensorInverse W) (x : P) : chart.cut W x ≠ 0 := by
  intro zero
  apply chart.point_ne_zero x
  apply (rightUnitEnd_bijective h).injective
  change rightUnitLinear W (chart.point x) = rightUnitLinear W 0
  rw [map_zero]
  exact zero

/-- Each endomorphism compressed to a point cut of an invertible
object is a unique scalar multiple of the cut. -/
theorem cut_corner {W : C} (h : TensorInverse W) (x : P) (f : W ⟶ W) :
    ∃! c : ℂ, chart.cut W x ≫ f ≫ chart.cut W x = c • chart.cut W x := by
  obtain ⟨u, rfl⟩ := (rightUnitEnd_bijective h).surjective f
  have eq : chart.cut W x ≫ rightUnitEnd W u ≫ chart.cut W x =
      chart.read u x • chart.cut W x := by
    change rightUnitLinear W (chart.point x) ≫ rightUnitLinear W u ≫ rightUnitLinear W (chart.point x) =
      chart.read u x • rightUnitLinear W (chart.point x)
    rw [← rightUnitLinear_comp, ← rightUnitLinear_comp, chart.point_corner, map_smul]
  refine ⟨chart.read u x, eq, fun c hc => ?_⟩
  exact smul_left_injective ℂ (chart.cut_ne_zero h x) (hc.symm.trans eq)


/-- Tensoring two matching cuts gives the right cut of the tensor product. -/
theorem cut_tensor (W Z : C) (x y : P)
    (passes : leftUnitEnd Z (chart.point x) = rightUnitEnd Z (chart.point y)) :
    chart.cut W x ⊗ₘ chart.cut Z y = chart.cut (W ⊗ Z) y := by
  rw [tensorHom_def]
  change (rightUnitEnd W (chart.point x) ▷ Z) ≫ W ◁ rightUnitEnd Z (chart.point y) = _
  rw [rightUnitEnd_rightWhisker, passes, ← whiskerLeft_comp]
  change W ◁ (chart.cut Z y ≫ chart.cut Z y) = chart.cut (W ⊗ Z) y
  rw [chart.cut_idempotent]
  exact leftWhisker_rightUnitEnd W Z (chart.point y)

end UnitPointChart

/-- An isomorphism between two explicit idempotent corners. The
maps act through the source and target cuts, with the cuts as identities. -/
structure IdempotentCornerIso {X Y : C} (p : X ⟶ X) (q : Y ⟶ Y) where
  hom : X ⟶ Y
  inv : Y ⟶ X
  hom_corner : p ≫ hom ≫ q = hom
  inv_corner : q ≫ inv ≫ p = inv
  hom_inv_id : hom ≫ inv = p
  inv_hom_id : inv ≫ hom = q

namespace IdempotentCornerIso

variable {X Y : C} {p : X ⟶ X} {q : Y ⟶ Y}

/-- Restrict an ambient isomorphism that carries one idempotent to the other. -/
def ofIso (i : X ≅ Y) (qIdempotent : q ≫ q = q)
    (intertwines : p ≫ i.hom = i.hom ≫ q) : IdempotentCornerIso p q := by
  have reverse : q ≫ i.inv = i.inv ≫ p := by
    apply (cancel_epi i.hom).mp
    rw [← Category.assoc i.hom q i.inv, ← intertwines, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  refine ⟨i.hom ≫ q, q ≫ i.inv, ?_, ?_, ?_, ?_⟩
  · simp only [Category.assoc]
    rw [qIdempotent, ← Category.assoc p i.hom, intertwines, Category.assoc, qIdempotent]
  · simp only [Category.assoc, ← reverse]
    rw [← Category.assoc q q, qIdempotent, ← Category.assoc q q, qIdempotent]
  · simp only [Category.assoc]
    rw [← Category.assoc q q, qIdempotent, ← Category.assoc i.hom q, ← intertwines,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp only [Category.assoc, Iso.inv_hom_id_assoc, qIdempotent]

end IdempotentCornerIso

namespace UnitPointChart

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (chart : UnitPointChart (C := C) P)

private theorem transport_comp {W : C} (h : TensorInverse W) (u v : 𝟙_ C ⟶ 𝟙_ C) :
    unitTransportLinear h (u ≫ v) = unitTransportLinear h u ≫ unitTransportLinear h v :=
  congrArg End.asHom (map_mul (unitTransport h) (End.of v) (End.of u))

private theorem transport_id {W : C} (h : TensorInverse W) :
    unitTransportLinear h (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) :=
  congrArg End.asHom (map_one (unitTransport h))

/-- The unit transport permutes the minimal idempotents. Each right
point has a unique matching point for the left unit action. -/
theorem exists_matching_point [Fintype P] {W : C} (h : TensorInverse W) (x : P) :
    ∃! y, unitTransportLinear h (chart.point y) = chart.point x := by
  let e := unitTransportLinear h
  have total : ∑ y, e (chart.point y) = 𝟙 (𝟙_ C) := by
    rw [← map_sum, chart.point_sum]
    exact transport_id h
  have totalAt : (∑ y, chart.read (e (chart.point y)) x) = 1 := by
    have ev := congrArg (fun u => chart.read u x) total
    simpa only [map_sum, Finset.sum_apply, chart.read_id, Pi.one_apply] using ev
  obtain ⟨y, nonzero⟩ : ∃ y, chart.read (e (chart.point y)) x ≠ 0 := by
    by_contra! zero
    simp only [zero, Finset.sum_const_zero, zero_ne_one] at totalAt
  let p := e (chart.point y)
  have pp : p ≫ p = p := by
    change e (chart.point y) ≫ e (chart.point y) = e (chart.point y)
    rw [← transport_comp h, chart.point_idempotent]
  have atX : chart.read p x = 1 := by
    have eq := congrArg (fun u => chart.read u x) pp
    rw [chart.read_comp, Pi.mul_apply] at eq
    exact mul_left_cancel₀ nonzero (eq.trans (mul_one _).symm)
  have compress : p ≫ chart.point x ≫ p = chart.point x := by
    apply chart.read.injective
    funext z
    by_cases same : z = x
    · subst z
      simp [chart.read_comp, atX]
    · simp [chart.read_comp, same]
  have scalar : p ≫ chart.point x ≫ p = chart.read (e.symm (chart.point x)) y • p := by
    have eq := congrArg e (chart.point_corner y (e.symm (chart.point x)))
    change unitTransportLinear h (chart.point y ≫ e.symm (chart.point x) ≫ chart.point y) =
      unitTransportLinear h (chart.read (e.symm (chart.point x)) y • chart.point y) at eq
    simp only [transport_comp h, map_smul] at eq
    change p ≫ e (e.symm (chart.point x)) ≫ p = chart.read (e.symm (chart.point x)) y • p at eq
    rw [e.apply_symm_apply] at eq
    exact eq
  have eq : chart.point x = chart.read (e.symm (chart.point x)) y • p := compress.symm.trans scalar
  have coefficient : chart.read (e.symm (chart.point x)) y = 1 := by
    have ev := congrArg (fun u => chart.read u x) eq
    simpa only [read_point, ite_eq_left rfl, ite_true, map_smul, Pi.smul_apply, smul_eq_mul,
      atX, mul_one] using ev.symm
  first | rw [coefficient, one_smul] at eq | (rw [coefficient] at eq; dsimp only at eq; rw [one_smul] at eq)
  have matched : e (chart.point y) = chart.point x := eq.symm
  refine ⟨y, matched, fun z hz => ?_⟩
  have equal := e.injective (hz.trans matched.symm)
  have ev := congrArg (fun u => chart.read u z) equal
  by_contra different
  simp [different] at ev

/-- A nonzero corner arrow with a nondegenerate adjoint square is an
isomorphism of the cuts and spans their entire Hom corner. -/
theorem cut_nonzero_arrow
    (D : MonoidalDagger C)
    (starRead : ∀ u x, chart.read (D.adjoint u) x = star (chart.read u x))
    {X Y : C} (hX : TensorInverse X) (hY : TensorInverse Y) (x y : P) (f : X ⟶ Y)
    (support : chart.cut X x ≫ f ≫ chart.cut Y y = f) (nonzero : f ≠ 0)
    (nondegenerate : f ≫ D.adjoint f = 0 → f = 0) :
    (∃ i : IdempotentCornerIso (chart.cut X x) (chart.cut Y y), i.hom = f) ∧
      ∀ g : X ⟶ Y, chart.cut X x ≫ g ≫ chart.cut Y y = g → ∃! c : ℂ, g = c • f := by
  let p := chart.cut X x
  let q := chart.cut Y y
  have pp : p ≫ p = p := chart.cut_idempotent X x
  have qq : q ≫ q = q := chart.cut_idempotent Y y
  have fixed (g : X ⟶ Y) (hg : p ≫ g ≫ q = g) : p ≫ g = g ∧ g ≫ q = g := by
    constructor
    · calc
        p ≫ g = p ≫ (p ≫ g ≫ q) := congrArg (fun a => p ≫ a) hg.symm
        _ = g := by rw [← Category.assoc p p, pp, hg]
    · calc
        g ≫ q = (p ≫ g ≫ q) ≫ q := congrArg (fun a => a ≫ q) hg.symm
        _ = g := by rw [Category.assoc p (g ≫ q) q, Category.assoc g q q, qq, hg]
  obtain ⟨leftFixed, rightFixed⟩ := fixed f support
  have starP : D.adjoint p = p := chart.cut_adjoint D starRead X x
  have starQ : D.adjoint q = q := chart.cut_adjoint D starRead Y y
  have adjointLeft : q ≫ D.adjoint f = D.adjoint f := by
    simpa only [D.adjoint_comp, starQ] using congrArg D.adjoint rightFixed
  have adjointRight : D.adjoint f ≫ p = D.adjoint f := by
    simpa only [D.adjoint_comp, starP] using congrArg D.adjoint leftFixed
  obtain ⟨a, ha, _⟩ := chart.cut_corner hX x (f ≫ D.adjoint f)
  obtain ⟨b, hb, _⟩ := chart.cut_corner hY y (D.adjoint f ≫ f)
  have scaleX : f ≫ D.adjoint f = a • p := by
    calc
      f ≫ D.adjoint f = p ≫ (f ≫ D.adjoint f) ≫ p := by
        simp only [Category.assoc, adjointRight]
        rw [← Category.assoc p f, leftFixed]
      _ = a • p := ha
  have scaleY : D.adjoint f ≫ f = b • q := by
    calc
      D.adjoint f ≫ f = q ≫ (D.adjoint f ≫ f) ≫ q := by
        simp only [Category.assoc, rightFixed]
        rw [← Category.assoc q (D.adjoint f), adjointLeft]
      _ = b • q := hb
  have same : a = b := smul_left_injective ℂ nonzero (by
    calc
      a • f = (a • p) ≫ f := by rw [Linear.smul_comp, leftFixed]
      _ = f ≫ (b • q) := by rw [← scaleX, ← scaleY, Category.assoc]
      _ = b • f := by rw [Linear.comp_smul, rightFixed])
  have aLive : a ≠ 0 := fun zero => nonzero (nondegenerate (by simpa only [zero, zero_smul] using scaleX))
  let k := a⁻¹ • D.adjoint f
  have kLeft : q ≫ k = k := by
    change q ≫ (a⁻¹ • D.adjoint f) = a⁻¹ • D.adjoint f
    rw [Linear.comp_smul, adjointLeft]
  have kRight : k ≫ p = k := by
    change (a⁻¹ • D.adjoint f) ≫ p = a⁻¹ • D.adjoint f
    rw [Linear.smul_comp, adjointRight]
  have fk : f ≫ k = p := by
    change f ≫ (a⁻¹ • D.adjoint f) = p
    rw [Linear.comp_smul, scaleX, inv_smul_smul₀ aLive]
  have kf : k ≫ f = q := by
    change (a⁻¹ • D.adjoint f) ≫ f = q
    rw [Linear.smul_comp, scaleY, ← same, inv_smul_smul₀ aLive]
  refine ⟨⟨⟨f, k, support, by rw [kRight, kLeft], fk, kf⟩, rfl⟩, ?_⟩
  intro g hg
  obtain ⟨gLeft, gRight⟩ := fixed g hg
  obtain ⟨c, hc, _⟩ := chart.cut_corner hX x (g ≫ k)
  have gk : g ≫ k = c • p := by
    calc
      g ≫ k = p ≫ (g ≫ k) ≫ p := by
        simp only [Category.assoc, kRight]
        rw [← Category.assoc p g, gLeft]
      _ = c • p := hc
  have gEq : g = c • f := by
    calc
      g = (g ≫ k) ≫ f := by rw [Category.assoc, kf, gRight]
      _ = c • f := by rw [gk, Linear.smul_comp, leftFixed]
  exact ⟨c, gEq, fun c' eq => smul_left_injective ℂ nonzero (eq.symm.trans gEq)⟩

end UnitPointChart


section ClosedOrbit

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C, ContinuousAdd (X ⟶ Y)]
  [∀ X Y : C, ContinuousConstSMul ℂ (X ⟶ Y)]
variable {A Spectrum : Type*} [Group A] [Finite A] [TopologicalSpace Spectrum]
  [T1Space Spectrum] [NormalSpace Spectrum] [MulAction A Spectrum]
variable (chart : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[ℂ] C(Spectrum, ℂ)) (y : Spectrum)

local notation "J" => orbitScalarIdeal (A := A) chart y
local notation "Q" => CategoryTheory.Quotient (closedOrbitRel J)
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel J)

variable [Congruence (closedOrbitRel (orbitScalarIdeal (A := A) chart y))]
  [CategoryTheory.Quotient.WhiskerStable (closedOrbitRel (orbitScalarIdeal (A := A) chart y))]
variable (multiplicative : ∀ u v, chart (u ≫ v) = chart u * chart v)
  (continuousChart : Continuous chart) (unit : chart (𝟙 (𝟙_ C)) = 1)

local instance : MonoidalCategory Q := closedOrbitMonoidal J

/-- The checked closed-orbit unit read supplies the point chart of the
actual monoidal quotient. -/
def closedOrbitUnitPointChart : UnitPointChart (C := Q) (MulAction.orbit A y) where
  read := closedOrbitUnitRead chart y multiplicative continuousChart
  read_comp := closedOrbitUnitRead_comp chart y multiplicative continuousChart
  read_id := by
    funext x
    change closedOrbitUnitRead chart y multiplicative continuousChart ((q).map (𝟙 (𝟙_ C))) x = 1
    rw [closedOrbitUnitRead_map, unit, _root_.one_apply]

/-- The points of the unit point chart are the orbit points. -/
@[simp]
theorem closedOrbitUnitPointChart_point (x : MulAction.orbit A y) :
    (closedOrbitUnitPointChart chart y multiplicative continuousChart unit).point x =
      closedOrbitPoint chart y multiplicative continuousChart x := by
  apply (closedOrbitUnitRead chart y multiplicative continuousChart).injective
  funext z
  simp [UnitPointChart.point, closedOrbitUnitPointChart, closedOrbitPoint]

/-- A star-preserving spectrum chart gives the same star on the
finite orbit coordinates for a dagger preserved by the projection. -/
theorem closedOrbitUnitPointChart_adjoint (D : MonoidalDagger C) (DQ : ComplexDagger Q)
    (preserves : ∀ {X Y : C} (f : X ⟶ Y), DQ.adjoint ((q).map f) = (q).map (D.adjoint f))
    (starRead : ∀ u x, chart (D.adjoint u) x = star (chart u x))
    (f : 𝟙_ Q ⟶ 𝟙_ Q) (x : MulAction.orbit A y) :
    (closedOrbitUnitPointChart chart y multiplicative continuousChart unit).read (DQ.adjoint f) x =
      star ((closedOrbitUnitPointChart chart y multiplicative continuousChart unit).read f x) := by
  obtain ⟨u, rfl⟩ := (q).map_surjective f
  change closedOrbitUnitRead chart y multiplicative continuousChart (DQ.adjoint ((q).map u)) x =
    star (closedOrbitUnitRead chart y multiplicative continuousChart ((q).map u) x)
  rw [preserves, closedOrbitUnitRead_map, closedOrbitUnitRead_map]
  exact starRead u x

end ClosedOrbit

end SymPlGH.CompactOpening
