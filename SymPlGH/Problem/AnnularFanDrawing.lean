module

public import SymPlGH.Problem.AnnularFanGraph

/-!
# Drawing the circular rails and radial spokes

Each open spoke lies between adjacent integral radii. An open rail
arc lies strictly between consecutive column angles. These two
coordinates certify the drawing even at the wraparound arc.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes.AnnularFan

open PlanarHom PlanarHom.MultiGraph PlanarHom.FinitePermutationCycles unitInterval
open scoped «Real»

variable {n h : ℕ}

def edgeColumn : Edge n h → Column n
  | .arm j => legColumn j
  | .spoke _ j => j
  | .rail _ j _ => j

def AnnularFanDrawing.edgeBand : Edge n h → ℕ
  | .arm _ => 1
  | .spoke r _ => r.val + 2
  | .rail r _ _ => r.val + 2
open AnnularFanDrawing

def isRail : Edge n h → Bool
  | .rail .. => true
  | _ => false

theorem AnnularFanDrawing.edge_eq {e f : Edge n h} (kind : isRail e = isRail f)
    (band : edgeBand e = edgeBand f) (column : edgeColumn e = edgeColumn f) : e = f := by
  cases e <;> cases f <;> simp_all [isRail,edgeBand,edgeColumn,legColumn,Fin.ext_iff]

def AnnularFanDrawing.onRail (xs : Fin n → ℝ) (j : Column n) (t : I) : ℝ :=
  angle xs j + (railEnd xs j - angle xs j) * (t : ℝ)

def curveRadius (e : Edge n h) (t : I) : ℝ :=
  (edgeBand e : ℝ) + if isRail e then 0 else (t : ℝ)

def curveAngle (xs : Fin n → ℝ) (e : Edge n h) (t : I) : ℝ :=
  if isRail e then onRail xs (edgeColumn e) t else angle xs (edgeColumn e)

def pointRadius : Fin n ⊕ Site n h → ℕ
  | .inl _ => 1
  | .inr (r, _) => r.val + 2

def AnnularFanDrawing.pointColumn : Fin n ⊕ Site n h → Column n
  | .inl j => legColumn j
  | .inr (_, j) => j

theorem vertex_eq {v w : Fin n ⊕ Site n h} (hr : pointRadius v = pointRadius w)
    (hj : pointColumn v = pointColumn w) : v = w := by
  rcases v with j | ⟨r,j⟩ <;> rcases w with k | ⟨s,k⟩
  · congr 1
    change j.castSucc.succ = k.castSucc.succ at hj
    exact Fin.castSucc_injective _ (Fin.succ_inj.mp hj)
  · change 1 = s.val + 2 at hr
    omega
  · change r.val + 2 = 1 at hr
    omega
  · change r.val + 2 = s.val + 2 at hr
    change j = k at hj
    have rows : r = s := Fin.ext (Nat.add_right_cancel hr)
    rw [rows,hj]

/-- The host legs lie on the unit circle. All other vertices occupy
their numbered radius and column. -/
def drawingPoint (xs : Fin n → ℝ) (v : Fin n ⊕ Site n h) : Plane :=
  polarPoint (pointRadius v) (angle xs (pointColumn v))

def drawingCurve (xs : Fin n → ℝ) (e : Edge n h) : C(I,Plane) where
  toFun t := polarPoint (curveRadius e t) (curveAngle xs e t)
  continuous_toFun := by
    cases e <;> simp only [polarPoint,curveRadius,curveAngle,edgeBand,edgeColumn,isRail,
      onRail,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem drawingCurve_zero (xs : Fin n → ℝ) (e : Edge n h) :
    drawingCurve xs e 0 = drawingPoint xs ((graph n h).src e) := by
  cases e <;> simp [drawingCurve,drawingPoint,curveRadius,curveAngle,edgeBand,edgeColumn,isRail,
    onRail,pointRadius,pointColumn,graph]

theorem drawingCurve_one (xs : Fin n → ℝ) (e : Edge n h) :
    drawingCurve xs e 1 = drawingPoint xs ((graph n h).dst e) := by
  have e_one : ((1 : I) : ℝ) = 1 := rfl
  cases e with
  | arm j =>
      norm_num [drawingCurve,drawingPoint,curveRadius,curveAngle,edgeBand,edgeColumn,isRail,
        pointRadius,pointColumn,graph]
  | spoke r j =>
      simp only [drawingCurve,drawingPoint,curveRadius,curveAngle,edgeBand,edgeColumn,isRail,
        pointRadius,pointColumn,graph,ContinuousMap.coe_mk,Bool.false_eq_true,ite_false,
        e_one,Fin.val_succ,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
      congr 1
      ring
  | rail r j available =>
      simp only [drawingCurve,drawingPoint,curveRadius,curveAngle,edgeBand,edgeColumn,isRail,
        pointRadius,pointColumn,graph,ContinuousMap.coe_mk,ite_true,onRail,
        e_one,add_zero,mul_one]
      have formula : angle xs j + (railEnd xs j - angle xs j) = railEnd xs j := by abel
      rw [formula,polarPoint_railEnd]

theorem radius_band (e : Edge n h) {t : I} (interior : Inside t)
    (radial : isRail e = false) :
    (edgeBand e : ℝ) < curveRadius e t ∧ curveRadius e t < (edgeBand e : ℝ) + 1 := by
  simp only [curveRadius,radial,Bool.false_eq_true,ite_false]
  constructor <;> linarith [interior.1,interior.2]

theorem rail_radius (e : Edge n h) (t : I) (rail : isRail e = true) :
    curveRadius e t = edgeBand e := by simp [curveRadius,rail]

theorem no_integer_in_band {i j : ℕ} {x : ℝ}
    (small : (i : ℝ) < x) (large : x < (i : ℝ) + 1) : x ≠ j := by
  intro eq
  rw [eq] at small large
  have before : i < j := by exact_mod_cast small
  have step : (i : ℝ) + 1 ≤ j := by exact_mod_cast before
  linarith

theorem band_eq {i j : ℕ} {x : ℝ}
    (first : (i : ℝ) < x ∧ x < (i : ℝ) + 1)
    (second : (j : ℝ) < x ∧ x < (j : ℝ) + 1) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have step : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [first.2,second.1]
  · exact h
  · have step : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith [second.2,first.1]

theorem between_angles (xs : Fin n → ℝ) (sorted : StrictMono xs)
    (j : Column n) (t : I) (ht : Inside t) :
    angle xs j < onRail xs j t ∧ onRail xs j t < railEnd xs j := by
  have gap : 0 < railEnd xs j - angle xs j := sub_pos.mpr (angle_lt_railEnd xs sorted j)
  refine ⟨?_,?_⟩
  · unfold onRail
    linarith [mul_pos gap ht.1]
  · unfold onRail
    have mul := mul_lt_mul_of_pos_left ht.2 gap
    linarith

theorem not_on_column (xs : Fin n → ℝ) (sorted : StrictMono xs) (i j : Column n)
    {a : ℝ} (hr : angle xs i < a ∧ a < railEnd xs i) : a ≠ angle xs j := by
  intro same
  rw [same] at hr
  rcases lt_or_ge i j with before | after
  · exact not_lt_of_ge (railEnd_le_angle xs sorted before) hr.2
  · exact not_lt_of_ge ((angle_ordered xs sorted).monotone after) hr.1

theorem rail_column_eq (xs : Fin n → ℝ) (sorted : StrictMono xs) {i j : Column n}
    {a : ℝ} (first : angle xs i < a ∧ a < railEnd xs i)
    (second : angle xs j < a ∧ a < railEnd xs j) : i = j := by
  rcases lt_trichotomy i j with before | same | after
  · exact (lt_irrefl a (first.2.trans ((railEnd_le_angle xs sorted before).trans_lt second.1))).elim
  · exact same
  · exact (lt_irrefl a (second.2.trans ((railEnd_le_angle xs sorted after).trans_lt first.1))).elim

theorem curveAngle_bounds (xs : Fin n → ℝ) (sorted : StrictMono xs)
    (e : Edge n h) {t : I} (interior : Inside t) :
    -(π/2) ≤ curveAngle xs e t ∧ curveAngle xs e t < -(π/2) + 2*π := by
  unfold curveAngle
  split
  · have location := between_angles xs sorted (edgeColumn e) t interior
    exact ⟨(angle_bounds xs _).1.trans location.1.le,
      location.2.trans_le (railEnd_lt_or_eq xs _)⟩
  · exact ⟨(angle_bounds xs _).1,by linarith [(angle_bounds xs (edgeColumn e)).2,Real.pi_pos]⟩

private theorem edgeBand_positive (e : Edge n h) : 0 < edgeBand e := by
  cases e <;> simp [edgeBand]

theorem curveRadius_positive (e : Edge n h) (t : I) : 0 < curveRadius e t := by
  unfold curveRadius
  have band : 0 < (edgeBand e : ℝ) := by exact_mod_cast edgeBand_positive e
  split <;> linarith [t.2.1]

theorem pointRadius_positive (v : Fin n ⊕ Site n h) : 0 < (pointRadius v : ℝ) := by
  cases v <;> simp only [pointRadius,Nat.cast_add,Nat.cast_ofNat] <;> positivity

theorem curveRadius_inj (e : Edge n h) {s t : I} (radial : isRail e = false)
    (same : curveRadius e s = curveRadius e t) : s = t := by
  apply Subtype.ext
  simpa [curveRadius,radial] using same

theorem curveAngle_inj (xs : Fin n → ℝ) (sorted : StrictMono xs) (e : Edge n h)
    {s t : I} (rail : isRail e = true) (same : curveAngle xs e s = curveAngle xs e t) : s = t := by
  apply Subtype.ext
  simp only [curveAngle,rail,ite_true,onRail,add_right_inj] at same
  exact mul_left_cancel₀ (sub_ne_zero.mpr (angle_lt_railEnd xs sorted _).ne') same

/-- The numbered annular graph with its prescribed initial port
positions. The drawing has no intersections other than incidences. -/
def drawing (xs : Fin n → ℝ) (sorted : StrictMono xs) : PlaneDrawing (graph n h) where
  point := drawingPoint xs
  curve := drawingCurve xs
  curve_zero := drawingCurve_zero xs
  curve_one := drawingCurve_one xs
  point_injective := by
    intro v w same
    have radius := polarPoint_radius (pointRadius_positive v) (pointRadius_positive w) same
    have same' : polarPoint (pointRadius v) (angle xs (pointColumn v)) =
        polarPoint (pointRadius v) (angle xs (pointColumn w)) := by
      change polarPoint (pointRadius v) (angle xs (pointColumn v)) =
        polarPoint (pointRadius w) (angle xs (pointColumn w)) at same
      exact same.trans (congrArg (fun r => polarPoint r (angle xs (pointColumn w))) radius.symm)
    have eq := polarPoint_angle (pointRadius_positive v)
      (angle_bounds xs _).1 (by linarith [(angle_bounds xs (pointColumn v)).2,Real.pi_pos])
      (angle_bounds xs _).1 (by linarith [(angle_bounds xs (pointColumn w)).2,Real.pi_pos]) same'
    exact vertex_eq (by exact_mod_cast radius) ((angle_ordered xs sorted).injective eq)
  interior_injective := by
    intro e f s t hs ht same
    change polarPoint (curveRadius e s) (curveAngle xs e s) =
      polarPoint (curveRadius f t) (curveAngle xs f t) at same
    have radius := polarPoint_radius (curveRadius_positive e s) (curveRadius_positive f t) same
    have same' := same
    rw [← radius] at same'
    have a := curveAngle_bounds xs sorted e hs
    have b := curveAngle_bounds xs sorted f ht
    have angles := polarPoint_angle (curveRadius_positive e s) a.1 a.2 b.1 b.2 same'
    cases he : isRail e <;> cases hf : isRail f
    · have fe := radius_band f ht hf
      rw [← radius] at fe
      have rows := band_eq (radius_band e hs he) fe
      have cols : edgeColumn e = edgeColumn f := (angle_ordered xs sorted).injective
        (by simpa [curveAngle,he,hf] using angles)
      have ef : e = f := edge_eq (he.trans hf.symm) rows cols
      subst f
      exact ⟨rfl,curveRadius_inj e he radius⟩
    · rw [rail_radius f t hf] at radius
      exact (no_integer_in_band (radius_band e hs he).1 (radius_band e hs he).2 radius).elim
    · rw [rail_radius e s he] at radius
      exact (no_integer_in_band (radius_band f ht hf).1 (radius_band f ht hf).2 radius.symm).elim
    · rw [rail_radius e s he,rail_radius f t hf] at radius
      have second := between_angles xs sorted (edgeColumn f) t ht
      have angleEq : onRail xs (edgeColumn e) s = onRail xs (edgeColumn f) t := by
        simpa [curveAngle,he,hf] using angles
      rw [← angleEq] at second
      have cols := rail_column_eq xs sorted (between_angles xs sorted _ _ hs) second
      have ef : e = f := edge_eq (he.trans hf.symm) (by exact_mod_cast radius) cols
      subst f
      exact ⟨rfl,curveAngle_inj xs sorted e he angles⟩
  interior_avoids := by
    intro e t ht v same
    change polarPoint (curveRadius e t) (curveAngle xs e t) =
      polarPoint (pointRadius v) (angle xs (pointColumn v)) at same
    have radius := polarPoint_radius (curveRadius_positive e t) (pointRadius_positive v) same
    cases he : isRail e
    · exact no_integer_in_band (radius_band e ht he).1 (radius_band e ht he).2 radius
    · rw [← radius] at same
      have a := curveAngle_bounds xs sorted e ht
      have angles := polarPoint_angle (curveRadius_positive e t) a.1 a.2
        (angle_bounds xs _).1 (by linarith [(angle_bounds xs (pointColumn v)).2,Real.pi_pos]) same
      exact not_on_column xs sorted _ (pointColumn v) (between_angles xs sorted _ _ ht)
        (by simpa [curveAngle,he] using angles)


/-- The two output pins use the outer row. -/
def terminalSite (n h : ℕ) (right : Bool) : Site n h :=
  (Fin.last h, if right then rightColumn n else leftColumn n)

end SymPlGH.IsingProbes.AnnularFan
