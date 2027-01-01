module

public import PlanarHom.PlaneDrawingAffineBall
public import PlanarHom.PlanarNeighborhoods

/-!
# Disjoint strips for a finite family of bounded plane sets

Scale every set inside the unit ball and center the indexed copies three
units apart on the horizontal axis. Points from different copies cannot
coincide, including curve interiors and isolated graph vertices.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.MultiGraph

variable {I : Type*} [Fintype I]

def finiteStripCenter (i : I) : Plane :=
  (3 * ((Fintype.equivFin I i).val : ℝ), 0)

def finiteStripPlace (R : ℝ) (i : I) (p : Plane) : Plane :=
  placeInBall (finiteStripCenter i) R⁻¹ p

theorem finiteStripPlace_injective (R : ℝ) (hR : 0 < R) (i : I) :
    Function.Injective (finiteStripPlace R i) :=
  placeInBall_injective (finiteStripCenter i) (inv_ne_zero hR.ne')

theorem finiteStripPlace_continuous (R : ℝ) (i : I) :
    Continuous (finiteStripPlace R i) :=
  placeInBall_continuous (finiteStripCenter i) R⁻¹

theorem finiteStripPlace_separated (R : ℝ) (hR : 0 < R)
    (i j : I) (p q : Plane)
    (hp : dist p 0 < R) (hq : dist q 0 < R)
    (heq : finiteStripPlace R i p = finiteStripPlace R j q) :
    i = j := by
  let label := Fintype.equivFin I
  have hxP : |p.1| < R := by
    have hle : dist p.1 (0 : ℝ) ≤ dist p 0 := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    simpa only [Real.dist_eq, sub_zero] using lt_of_le_of_lt hle hp
  have hxQ : |q.1| < R := by
    have hle : dist q.1 (0 : ℝ) ≤ dist q 0 := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    simpa only [Real.dist_eq, sub_zero] using lt_of_le_of_lt hle hq
  have hs : 0 < R⁻¹ := inv_pos.mpr hR
  have hmul : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
  have hxp : |R⁻¹ * p.1| < 1 := by
    calc
      |R⁻¹ * p.1| = R⁻¹ * |p.1| := by rw [abs_mul, abs_of_pos hs]
      _ < R⁻¹ * R := mul_lt_mul_of_pos_left hxP hs
      _ = 1 := hmul
  have hxq : |R⁻¹ * q.1| < 1 := by
    calc
      |R⁻¹ * q.1| = R⁻¹ * |q.1| := by rw [abs_mul, abs_of_pos hs]
      _ < R⁻¹ * R := mul_lt_mul_of_pos_left hxQ hs
      _ = 1 := hmul
  have hindex : (label i).val = (label j).val := by
    have hx := congrArg Prod.fst heq
    change 3 * ((label i).val : ℝ) + R⁻¹ * p.1 =
      3 * ((label j).val : ℝ) + R⁻¹ * q.1 at hx
    rcases lt_trichotomy (label i).val (label j).val with hij | he | hji
    · have hgap : 3 * ((label i).val : ℝ) + 3 ≤
          3 * ((label j).val : ℝ) := by
        exact_mod_cast (show 3 * (label i).val + 3 ≤
          3 * (label j).val by omega)
      have hp' := (abs_lt.mp hxp)
      have hq' := (abs_lt.mp hxq)
      linarith
    · exact he
    · have hgap : 3 * ((label j).val : ℝ) + 3 ≤
          3 * ((label i).val : ℝ) := by
        exact_mod_cast (show 3 * (label j).val + 3 ≤
          3 * (label i).val by omega)
      have hp' := (abs_lt.mp hxp)
      have hq' := (abs_lt.mp hxq)
      linarith
  exact label.injective (Fin.ext hindex)

end PlanarHom.MultiGraph
