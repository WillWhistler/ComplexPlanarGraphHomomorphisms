module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CodeGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelLoopBar
public import SymPlGH.Evaluation.Ordinary.Palette.StandardCups

@[expose] public section

attribute [local simp] Function.swap

/-!
# Readings at the points, weights of the inner labels and standard cups in a gauge

The frames are chosen separately at each pair of labels, with the loops of the reading
(Lemmas 17.19 and 17.27). A gauge of a
regular fibre (`FibreGauge`) changes the coordinates of every word at every pair of labels by a unitary and leaves the
empty word alone. Hence:

* the readings of a map of code legs at the gauged opened points are its readings at the opened points
  (`rval_gauge`);
* the cup vector of a cup at an outer label is the gauged cup vector (`cupVec_gauge`): its block at an inner label is
  changed by the Kronecker product of the gauges of the two factors, a unitary, so the weights of the inner labels
  are unchanged (`loopWeight_gauge`);
* the components of a cup are conjugated by the gauges of its two factors (`cupComp_gauge`), so a standard cup stays
  standard (`CupStandard.gauge`, `cupStandard_gauge_iff`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

/-- **A unitary keeps the squared norm of a vector.** -/
theorem sum_star_mul_mulVec_unitary {κ : Type*} [Fintype κ] [DecidableEq κ] (K : Matrix κ κ ℂ) (hK : Kᴴ * K = 1)
    (w : κ → ℂ) : ∑ p, star ((K *ᵥ w) p) * (K *ᵥ w) p = ∑ p, star (w p) * w p := by
  have e : star (K *ᵥ w) ⬝ᵥ (K *ᵥ w) = star w ⬝ᵥ w := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hK, Matrix.one_mulVec]
  simpa only [dotProduct, Pi.star_apply] using e

section Regular

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  (g : FibreGauge R)

/-- **The cup vector in a gauge** is the gauged cup vector. -/
theorem cupVec_gauge {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (l : Lab) :
    cupVec (R.gauge g) ω l = g.sum X Y l l *ᵥ cupVec R ω l := by
  change ((g.U (.tensor X Y) l l * R.J X Y l l * (g.sum X Y l l)ᴴ)ᴴ *ᵥ
      ((g.U (.tensor X Y) l l * R.map ω l l * (g.U .empty l l)ᴴ) *ᵥ Pi.single (R.unitPt l) 1)) =
    g.sum X Y l l *ᵥ ((R.J X Y l l)ᴴ *ᵥ (R.map ω l l *ᵥ Pi.single (R.unitPt l) 1))
  rw [g.U_empty, conjTranspose_one, Matrix.mul_one, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [← Matrix.mulVec_mulVec]
  rw [g.U_inv_mulVec]

/-- **The components of a cup in a gauge** are its components conjugated by the gauges of its two factors. -/
theorem cupComp_gauge {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (l m : Lab) :
    cupComp (R.gauge g) ω l m = g.U X l m * cupComp R ω l m * (g.U Y m l)ᵀ := by
  ext i j
  rw [cupComp_apply, cupVec_gauge, FibreGauge.sum, blockDiagonal'_mulVec_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, cupComp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i' _ => ?_
  ring

variable {R}

/-- **A standard cup stays standard in a gauge.** -/
theorem CupStandard.gauge {X Y : Word L} {ω : F.homSpan .empty (.tensor X Y)} (h : CupStandard R ω) :
    CupStandard (R.gauge g) ω := by
  intro l m
  rw [cupComp_gauge]
  obtain ⟨h1, h2⟩ := h l m
  have hU := g.U_unitary X l m
  have hV := g.U_unitary Y m l
  have hT1 : (g.U Y m l)ᵀ * ((g.U Y m l)ᵀ)ᴴ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul, hV.1, Matrix.transpose_one]
  have hT2 : ((g.U Y m l)ᵀ)ᴴ * (g.U Y m l)ᵀ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul, hV.2, Matrix.transpose_one]
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul]
    calc g.U X l m * cupComp R ω l m * (g.U Y m l)ᵀ * (((g.U Y m l)ᵀ)ᴴ * ((cupComp R ω l m)ᴴ * (g.U X l m)ᴴ))
        = g.U X l m * (cupComp R ω l m * ((g.U Y m l)ᵀ * ((g.U Y m l)ᵀ)ᴴ) * (cupComp R ω l m)ᴴ) *
            (g.U X l m)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hT1, Matrix.mul_one, h1, Matrix.mul_one, hU.2]
  · rw [conjTranspose_mul, conjTranspose_mul]
    calc ((g.U Y m l)ᵀ)ᴴ * ((cupComp R ω l m)ᴴ * (g.U X l m)ᴴ) * (g.U X l m * cupComp R ω l m * (g.U Y m l)ᵀ)
        = ((g.U Y m l)ᵀ)ᴴ * ((cupComp R ω l m)ᴴ * ((g.U X l m)ᴴ * g.U X l m) * cupComp R ω l m) *
            (g.U Y m l)ᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU.1, Matrix.mul_one, h2, Matrix.mul_one, hT2]

end Regular

namespace TypedRecord.CodeLegs

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (g : FibreGauge R) {D : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The readings of a map of code legs at the gauged opened points are its readings at the opened points.** -/
theorem rval_gauge (C : CodeFibre P.fibre D) (x : J₀) {X : Word (Option ι)} (M : Mat F.dim X .empty)
    (hM : M ∈ F.homSpan X .empty) (w : PIdx D X) :
    rval (CodeFibre.gauge P g C) x M hM w = rval C x M hM w := by
  unfold rval
  rw [ptW_gauge]
  change star (((R.gauge g).map ⟨M, hM⟩ x x *ᵥ (g.U X x x *ᵥ ptW C X x w)) (R.unitPt x)) =
    star ((R.map ⟨M, hM⟩ x x *ᵥ ptW C X x w) (R.unitPt x))
  rw [RegularFibre.gauge_map_mulVec, g.U_inv_mulVec, g.U_empty, Matrix.one_mulVec]

/-- **The cup vector of the palette data in a gauge** is the gauged cup vector. -/
theorem cupVecL_gauge {Ab A : Word (Option ι)} (ω : Mat F.dim .empty (.tensor Ab A)) (hω : ω ∈ F.homSpan _ _)
    (x : J₀) : cupVecL (P.gauge g).fibre ω hω x = g.sum Ab A x x *ᵥ cupVecL P.fibre ω hω x :=
  cupVec_gauge R g ⟨ω, hω⟩ x

/-- **The weights of the inner labels of a cup are unchanged in a gauge**: the block of the cup vector at an inner
label is changed by the Kronecker product of the gauges of the two factors, a unitary. -/
theorem loopWeight_gauge {Ab A : Word (Option ι)} (ω : Mat F.dim .empty (.tensor Ab A)) (hω : ω ∈ F.homSpan _ _)
    (x b : J₀) : loopWeight (P.gauge g).fibre ω hω x b = loopWeight P.fibre ω hω x b := by
  unfold loopWeight
  rw [cupVecL_gauge, FibreGauge.sum]
  simp only [blockDiagonal'_mulVec_apply]
  have hK : (g.U Ab x b ⊗ₖ g.U A b x)ᴴ * (g.U Ab x b ⊗ₖ g.U A b x) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, (g.U_unitary _ _ _).1, (g.U_unitary _ _ _).1,
      one_kronecker_one]
  exact sum_star_mul_mulVec_unitary _ hK (fun q => cupVecL P.fibre ω hω x ⟨b, q⟩)

end TypedRecord.CodeLegs

end SymPlGH.Evaluation.Ordinary
