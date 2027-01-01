module

public import SymPlGH.Problem.BoundaryGramDrawing
public import PlanarHom.PlanarTransport
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Rotating an ordered graph boundary

Inversion across a pole between the last two terminals moves the
last terminal to the first position. Reindexing keeps every labelled
edge occurrence, with the same cyclic order at the new cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval

def turnDenominator (c : ℝ) (p : Plane) : ℝ :=
  (p.1 - c)^2 + p.2^2

def OrderedBoundaryCutRotate.turn (c : ℝ) (p : Plane) : Plane :=
  ((c - p.1) / turnDenominator c p, p.2 / turnDenominator c p)
open OrderedBoundaryCutRotate

private theorem denominator_ne_zero_of_private (c : ℝ) {p : Plane} (positive : 0 < p.2) :
    turnDenominator c p ≠ 0 :=
  (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos positive)).ne'

theorem turn_continuousOn (c : ℝ) :
    ContinuousOn (turn c) {p | turnDenominator c p ≠ 0} := by
  have cont : Continuous (turnDenominator c) := by
    unfold turnDenominator
    fun_prop
  apply ContinuousOn.prodMk
  · exact (continuous_const.sub continuous_fst).continuousOn.div cont.continuousOn (fun _ h => h)
  · exact continuous_snd.continuousOn.div cont.continuousOn (fun _ h => h)

theorem turn_pos (c : ℝ) {p : Plane} (positive : 0 < p.2) :
    0 < (turn c p).2 := by
  exact div_pos positive (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos positive))

theorem OrderedBoundaryCutRotate.turn_injective (c : ℝ) {p q : Plane}
    (hp : turnDenominator c p ≠ 0) (hq : turnDenominator c q ≠ 0)
    (eq : turn c p = turn c q) : p = q := by
  have recover (x : Plane) (hx : turnDenominator c x ≠ 0) :
      let u := turn c x
      (c - u.1 / (u.1 ^ 2 + u.2 ^ 2), u.2 / (u.1 ^ 2 + u.2 ^ 2)) = x := by
    let D := turnDenominator c x
    have denom : (turn c x).1 ^ 2 + (turn c x).2 ^ 2 = D⁻¹ := by
      change ((c - x.1) / D)^2 + (x.2 / D)^2 = D⁻¹
      have hD : D ≠ 0 := hx
      field_simp
      dsimp [D, turnDenominator]
      ring
    dsimp only
    rw [denom]
    change (c - ((c - x.1) / D) / D⁻¹, (x.2 / D) / D⁻¹) = x
    have hD : D ≠ 0 := hx
    apply Prod.ext
    · change c - ((c - x.1) / D) / D⁻¹ = x.1
      rw [div_inv_eq_mul, div_mul_cancel₀ _ hD]
      ring
    · change (x.2 / D) / D⁻¹ = x.2
      rw [div_inv_eq_mul, div_mul_cancel₀ _ hD]
  calc
    p = _ := (recover p hp).symm
    _ = _ := congrArg (fun u : Plane =>
      (c - u.1 / (u.1 ^ 2 + u.2 ^ 2), u.2 / (u.1 ^ 2 + u.2 ^ 2))) eq
    _ = q := recover q hq

theorem turn_axis (c : ℝ) {p : Plane} (axis : p.2 = 0) (different : p.1 ≠ c) :
    turn c p = ((c - p.1)⁻¹,0) := by
  unfold turn turnDenominator
  rw [axis]
  simp only [zero_pow two_ne_zero, add_zero, zero_div, Prod.mk.injEq, and_true]
  have h₁ : p.1 - c ≠ 0 := sub_ne_zero.mpr different
  have h₂ : c - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm different)
  field_simp
  ring

def turnDrawing {V E : Type} {G : MultiGraph V E}
    (D : PlaneDrawing G) (c : ℝ) (nonzero : ∀ p ∈ D.support, turnDenominator c p ≠ 0) :
    PlaneDrawing G where
  point u := turn c (D.point u)
  point_injective := by
    intro u v eq
    exact D.point_injective (turn_injective c
      (nonzero _ (Or.inl ⟨u,rfl⟩)) (nonzero _ (Or.inl ⟨v,rfl⟩)) eq)
  curve e :=
    ⟨fun t => turn c (D.curve e t), (turn_continuousOn c).comp_continuous
      (D.curve e).continuous (fun t => nonzero _ (Or.inr (Set.mem_iUnion_of_mem e ⟨t,rfl⟩)))⟩
  curve_zero e := congrArg (turn c) (D.curve_zero e)
  curve_one e := congrArg (turn c) (D.curve_one e)
  interior_injective e f s t hs ht eq := D.interior_injective e f s t hs ht
    (turn_injective c (nonzero _ (Or.inr (Set.mem_iUnion_of_mem e ⟨s,rfl⟩)))
      (nonzero _ (Or.inr (Set.mem_iUnion_of_mem f ⟨t,rfl⟩))) eq)
  interior_avoids e t ht v eq := D.interior_avoids e t ht v
    (turn_injective c (nonzero _ (Or.inr (Set.mem_iUnion_of_mem e ⟨t,rfl⟩)))
      (nonzero _ (Or.inl ⟨v,rfl⟩)) eq)

variable {V E : Type}

theorem turn_safe_of_ordered {n : ℕ} {G : MultiGraph (Fin n ⊕ V) E}
    (D : OrderedBoundaryDrawing G) (c : ℝ)
    (different : ∀ i, (D.drawing.point (.inl i)).1 ≠ c) :
    ∀ p ∈ D.drawing.support, turnDenominator c p ≠ 0 := by
  have vertexSafe (v : Fin n ⊕ V) : turnDenominator c (D.drawing.point v) ≠ 0 := by
    rcases v with i | v
    · unfold turnDenominator
      rw [D.boundaryAxis]
      simp only [zero_pow two_ne_zero, add_zero]
      exact pow_ne_zero _ (sub_ne_zero.mpr (different i))
    · exact denominator_ne_zero_of_private c (D.privateVertices v)
  intro p mem
  rcases mem with ⟨v,rfl⟩ | he
  · exact vertexSafe v
  simp only [Set.mem_iUnion, Set.mem_range] at he
  obtain ⟨e,t,rfl⟩ := he
  rcases eq_or_ne t 0 with rfl | h0
  · rw [D.drawing.curve_zero]
    exact vertexSafe _
  rcases eq_or_ne t 1 with rfl | h1
  · rw [D.drawing.curve_one]
    exact vertexSafe _
  exact denominator_ne_zero_of_private c
    (D.privateCurves e t (PlaneDrawing.inside_of_ne_endpoints h0 h1))

def newBoundaryVertex (n : ℕ) : Fin (n+2) ⊕ V ≃ Fin (n+2) ⊕ V :=
  (finRotate (n+2)).sumCongr (Equiv.refl V)

/-- Change the linear boundary order by one cyclic step. -/
def cyclicBoundaryGraph {n : ℕ} (G : MultiGraph (Fin (n+2) ⊕ V) E) :
    MultiGraph (Fin (n+2) ⊕ V) E :=
  G.reindex (newBoundaryVertex n) (Equiv.refl E)

/-- Move the last exposed vertex to the beginning of the ordered
boundary while preserving its witness drawing. -/
def OrderedBoundaryDrawing.rotateCut {n : ℕ} {G : MultiGraph (Fin (n+2) ⊕ V) E}
    (D : OrderedBoundaryDrawing G) : OrderedBoundaryDrawing (cyclicBoundaryGraph G) := by
  let previous := (finRotate (n+2)).symm
  let x (i : Fin (n+2)) := (D.drawing.point (.inl i)).1
  let before := (Fin.last n).castSucc
  let last := Fin.last (n+1)
  let c := (x before + x last) / 2
  have gap : x before < x last := D.boundaryOrder (by
    simp only [before, last, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
    omega)
  have below : x before < c := by dsimp [c]; linarith
  have above : c < x last := by dsimp [c]; linarith
  have lower (i : Fin (n+2)) (h : i ≠ last) : x i < c :=
    (D.boundaryOrder.monotone (by
      have lt := Fin.val_lt_last h
      change i.val ≤ before.val
      dsimp [before]
      omega)).trans_lt below
  have different (i : Fin (n+2)) : x i ≠ c := by
    rcases eq_or_ne i last with rfl | h
    · exact above.ne'
    · exact (lower i h).ne
  let drawing := (turnDrawing D.drawing c (turn_safe_of_ordered D c different)).transport
    (G.reindexEquiv (newBoundaryVertex n) (Equiv.refl _))
  have axis (i : Fin (n+2)) : drawing.point (.inl i) = ((c - x (previous i))⁻¹,0) := by
    change turn c (D.drawing.point (.inl (previous i))) = _
    exact turn_axis c (D.boundaryAxis _) (different _)
  have previousZero : previous 0 = last :=
    (finRotate (n+2)).symm_apply_eq.mpr (finRotate_last (n := n+1)).symm
  have previousNotLast (i : Fin (n+2)) (nonzero : i ≠ 0) : previous i ≠ last :=
    fun eq => nonzero (previous.injective (eq.trans previousZero.symm))
  refine ⟨drawing, fun i => congrArg Prod.snd (axis i), ?_, ?_, ?_⟩
  · intro i j hij
    change (drawing.point (.inl i)).1 < (drawing.point (.inl j)).1
    rw [axis i, axis j]
    change (c - x (previous i))⁻¹ < (c - x (previous j))⁻¹
    have jNe := (lt_of_le_of_lt (Fin.zero_le i) hij).ne'
    have hj := lower _ (previousNotLast j jNe)
    rcases eq_or_ne i 0 with rfl | hi
    · rw [previousZero]
      exact (inv_lt_zero.mpr (sub_neg.mpr above)).trans (inv_pos.mpr (sub_pos.mpr hj))
    · have ord : previous i < previous j := by
        change ((finRotate (n+2)).symm i).val < ((finRotate (n+2)).symm j).val
        rw [coe_finRotate_symm_of_ne_zero hi, coe_finRotate_symm_of_ne_zero jNe]
        have hval : i.val < j.val := hij
        have ipos : 0 < i.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hi)
        omega
      have hp := lower _ (previousNotLast i hi)
      exact (inv_lt_inv₀ (sub_pos.mpr hp) (sub_pos.mpr hj)).mpr
        (sub_lt_sub_left (D.boundaryOrder ord) _)
  · intro v
    change 0 < (turn c (D.drawing.point (.inr v))).2
    exact turn_pos c (D.privateVertices v)
  · intro e t ht
    change 0 < (turn c (D.drawing.curve e t)).2
    exact turn_pos c (D.privateCurves e t ht)

/-- Change the cut to the gap between the two indicated port blocks. -/
def cyclicBlockBoundaryGraph {a b : ℕ} (G : MultiGraph (Fin (a+b) ⊕ V) E) :
    MultiGraph (Fin (b+a) ⊕ V) E :=
  G.reindex ((finAddFlip : Fin (a+b) ≃ Fin (b+a)).sumCongr (Equiv.refl V)) (Equiv.refl E)

/-- Move the final block in front, preserving both internal orders. -/
def OrderedBoundaryDrawing.rotateBlocks {a b : ℕ} {G : MultiGraph (Fin (a+b) ⊕ V) E}
    (D : OrderedBoundaryDrawing G) : OrderedBoundaryDrawing (cyclicBlockBoundaryGraph G) := by
  let split := SplitBoundaryDrawing.ofOrdered (a := a) (b := b) D
  let c := split.cut
  let x (i : Fin (a+b)) := (D.drawing.point (.inl i)).1
  have before (i : Fin a) : x (Fin.castAdd b i) < c := split.keptBefore i
  have after (j : Fin b) : c < x (Fin.natAdd a j) := split.sharedAfter j
  have different (p : Fin (a+b)) : x p ≠ c :=
    Fin.addCases (fun i => (before i).ne) (fun j => (after j).ne') p
  let index : Fin (a+b) ≃ Fin (b+a) := finAddFlip
  let drawing := (turnDrawing D.drawing c (turn_safe_of_ordered D c different)).transport
    (G.reindexEquiv (index.sumCongr (Equiv.refl V)) (Equiv.refl E))
  have axis (p : Fin (b+a)) : drawing.point (.inl p) = ((c-x (index.symm p))⁻¹,0) :=
    turn_axis c (D.boundaryAxis _) (different _)
  have front (j : Fin b) :
      drawing.point (.inl (Fin.castAdd a j)) = ((c-x (Fin.natAdd a j))⁻¹,0) := by
    rw [axis,show index.symm (Fin.castAdd a j) = Fin.natAdd a j from
      index.symm_apply_eq.mpr (finAddFlip_apply_natAdd j a).symm]
  have back (i : Fin a) :
      drawing.point (.inl (Fin.natAdd b i)) = ((c-x (Fin.castAdd b i))⁻¹,0) := by
    rw [axis,show index.symm (Fin.natAdd b i) = Fin.castAdd b i from
      index.symm_apply_eq.mpr (finAddFlip_apply_castAdd i b).symm]
  refine ⟨drawing,fun p => congrArg Prod.snd (axis p),?_,
    fun v => turn_pos c (D.privateVertices v),fun e t ht => turn_pos c (D.privateCurves e t ht)⟩
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro lt <;> dsimp only
  · rw [front,front]
    apply (inv_lt_inv_of_neg (sub_neg.mpr (after i)) (sub_neg.mpr (after j))).mpr
    exact sub_lt_sub_left (D.boundaryOrder (by
      simpa only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd,Nat.add_lt_add_iff_left] using lt)) _
  · rw [front,back]
    exact (inv_lt_zero.mpr (sub_neg.mpr (after i))).trans (inv_pos.mpr (sub_pos.mpr (before j)))
  · exfalso
    simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd] at lt
    omega
  · rw [back,back]
    apply (inv_lt_inv₀ (sub_pos.mpr (before i)) (sub_pos.mpr (before j))).mpr
    exact sub_lt_sub_left (D.boundaryOrder (by
      simpa only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd,Nat.add_lt_add_iff_left] using lt)) _

end SymPlGH
