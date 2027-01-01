module

public import SymPlGH.Core.GramComponentWeightedProjector

/-!
# A nonzero anchor from the restricted opposite Gram

Restriction to one left component retains its top eigenvalue.
The corresponding right Gram has one component, so the
transferred weighted gauge is nonzero in every coordinate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core.GramComponentRowSumChart

open scoped Classical Matrix

variable {X I Y : Type} [Fintype X] [Fintype Y]

/-- Restriction to a component retains the phase chart and its positive cap. -/
def restrictComponent {H : Matrix X X ℂ} (C : GramComponentRowSumChart H I) (i : I) :
    GramComponentRowSumChart
      (H.submatrix (Subtype.val : {x // C.component x = i} → X) Subtype.val) Unit where
  component := fun _ => ()
  onto := by
    intro j
    obtain ⟨x,hx⟩ := C.onto i
    exact ⟨⟨x,hx⟩, Subsingleton.elim _ _⟩
  gauge x := C.gauge x.val
  gaugeLive x := C.gaugeLive x.val
  kernel x y := C.kernel x.val y.val
  nonnegative x y := C.nonnegative x.val y.val
  support x y := by
    rw [C.support, x.property, y.property]
    simp
  read x y := C.read x.val y.val
  cap := C.cap
  positiveCap := C.positiveCap
  rowCap x := by
    change (∑ y : {y // C.component y = i}, C.kernel x.val y.val) = C.cap
    rw [← C.rowCap x.val, ← Fintype.sum_subtype_add_sum_subtype (fun y => C.component y = i)]
    have outside (y : {y // C.component y ≠ i}) : C.kernel x.val y.val = 0 := by
      have nonpositive : ¬ 0 < C.kernel x.val y.val :=
        fun h => y.property (((C.support x.val y.val).mp h).symm.trans x.property)
      exact le_antisymm (le_of_not_gt nonpositive) (C.nonnegative _ _)
    simp only [outside,Finset.sum_const_zero,add_zero]

/-- When there is a single component, a nonzero eigenvector at the cap has no zero entry. -/
theorem atCap_nonzero_everywhere {H : Matrix X X ℂ} (C : GramComponentRowSumChart H I)
    [Subsingleton I] {v : X → ℂ} (live : v ≠ 0) (eigen : H.mulVec v = (C.cap : ℂ) • v)
    (x : X) : v x ≠ 0 := by
  intro zero
  apply live
  funext y
  have eq := (C.atCap_iff v).mp eigen y x (Subsingleton.elim _ _)
  rw [zero,mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (inv_ne_zero (C.gaugeLive y))

variable (D : Matrix X Y ℂ) (left : GramComponentRowSumChart (D * Dᴴ) I)

/-- Keep precisely the original rows in one component. -/
def componentCross (i : I) : Matrix {x // left.component x = i} Y ℂ :=
  D.submatrix Subtype.val id

/-- The Gram matrix of a component cross is the restricted Gram matrix. -/
theorem componentCross_gram (i : I) :
    componentCross D left i * (componentCross D left i)ᴴ =
      (D * Dᴴ).submatrix Subtype.val Subtype.val := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,componentCross,Matrix.submatrix_apply,id_eq]

private theorem projected_entry (x : X) (y : Y) :
    (left.weightedTopProjection * D) x y =
      left.gauge x *
        (star (((componentCross D left (left.component x))ᴴ).mulVec (fun a => left.gauge a.val) y) /
          (left.energy (left.component x) : ℂ)) := by
  change left.weightedTopProjection.mulVec (fun a => D a y) x = _
  rw [left.weightedTopProjection_apply_vec]
  have sumRead : (∑ a ∈ left.fibre (left.component x), star (left.gauge a) * D a y) =
      ∑ a : {a // left.component a = left.component x}, star (left.gauge a.val) * D a.val y :=
    Finset.sum_subtype _ (fun a => by simp [fibre]) _
  rw [sumRead]
  congr 1
  congr 1
  change (∑ a : {a // left.component a = left.component x}, star (left.gauge a.val) * D a.val y) =
    star (∑ a : {a // left.component a = left.component x}, star (D a.val y) * left.gauge a.val)
  change _ = (starRingEnd ℂ)
    (∑ a : {a // left.component a = left.component x}, star (D a.val y) * left.gauge a.val)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul, starRingEnd_apply, starRingEnd_apply, star_star, mul_comm]

/-- For every row of the top projection, a weighted chart of the
opposite Gram of its restricted block gives full column support. -/
theorem componentAnchor_row_nonzero [Nonempty Y] {J : Type} [Fintype J] (x : X)
    (right : GramComponentRowSumChart
      ((componentCross D left (left.component x))ᴴ * componentCross D left (left.component x)) J)
    (y : Y) : (left.weightedTopProjection * D) x y ≠ 0 := by
  let i := left.component x
  let W := componentCross D left i
  let : Nonempty {a // left.component a = i} := ⟨⟨x,rfl⟩⟩
  let leftComponent : GramComponentRowSumChart (W * Wᴴ) Unit :=
    (componentCross_gram D left i).symm ▸ left.restrictComponent i
  have cap : leftComponent.cap = right.cap := gramSimilarityCaps_eq W leftComponent right
  have count := gramSimilarityComponentCount_eq W leftComponent right
  let : Subsingleton J := (Fintype.card_le_one_iff_subsingleton).mp (by simpa using count.ge)
  let v : {a // left.component a = i} → ℂ := fun a => left.gauge a.val
  have live : v ≠ 0 := fun dead => left.gaugeLive x (congrFun dead ⟨x,rfl⟩)
  have eig : (W * Wᴴ).mulVec v = (leftComponent.cap : ℂ) • v := by
    apply (leftComponent.atCap_iff v).mpr
    intro a b _
    change (left.gauge a.val)⁻¹ * left.gauge a.val = (left.gauge b.val)⁻¹ * left.gauge b.val
    rw [inv_mul_cancel₀ (left.gaugeLive _),inv_mul_cancel₀ (left.gaugeLive _)]
  let z := Wᴴ.mulVec v
  have zLive : z ≠ 0 := by
    intro zero
    rw [← Matrix.mulVec_mulVec, show Wᴴ.mulVec v = 0 from zero, Matrix.mulVec_zero] at eig
    exact (smul_ne_zero (Complex.ofReal_ne_zero.mpr leftComponent.positiveCap.ne') live) eig.symm
  have zEig : (Wᴴ * W).mulVec z = (right.cap : ℂ) • z := by
    change (Wᴴ * W).mulVec (Wᴴ.mulVec v) = _
    rw [← Matrix.mulVec_mulVec (Wᴴ.mulVec v) Wᴴ W, Matrix.mulVec_mulVec v W Wᴴ, eig, Matrix.mulVec_smul, cap]
  have coord := right.atCap_nonzero_everywhere zLive zEig y
  have sizeLive : (left.energy (left.component x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (left.energy_pos _).ne'
  rw [projected_entry]
  exact mul_ne_zero (left.gaugeLive x) (div_ne_zero (star_ne_zero.mpr coord) sizeLive)

end SymPlGH.Core.GramComponentRowSumChart
