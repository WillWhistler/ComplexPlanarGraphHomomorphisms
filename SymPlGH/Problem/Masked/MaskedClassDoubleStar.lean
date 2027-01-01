module

public import SymPlGH.Problem.TwoSorted.TwoSortedPeriodicBundle
public import SymPlGH.Problem.Marked.MarkedBoundaryCurrent
public import SymPlGH.Problem.Odd.OddDerivativeCubeTensor
public import PlanarHom.IntegerStraightDrawing

/-!
# The actual two-star class projection

The two row vertices share four column neighbours. Two of
these are the ordered exposed ports, and the other two carry
the mask. Opposite signs on each length-two path close its
column charge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MaskedClassDoubleStar

open PlanarHom.MultiGraph PlanarHom.IntegerStraightDrawing
open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

abbrev MaskedMaskedClassDoubleStar.code : GraphCode :=
  ⟨2,4,[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)]⟩
open MaskedMaskedClassDoubleStar

theorem MaskedMaskedClassDoubleStar.valid : code.Valid := by
  intro e
  fin_cases e <;> decide

def MaskedMaskedClassDoubleStar.point : Fin 2 ⊕ Fin 4 → Point
  | .inl row => ![(0,2),(0,6)] row
  | .inr col => ![(-4,0),(4,0),(-2,2),(2,2)] col

theorem MaskedMaskedClassDoubleStar.certificate : Certificate (toPlanarHomGraph (code.toGraph valid)) point where
  injective := by
    change ∀ x y, point x = point y → x = y
    decide
  nondegenerate := by
    intro e
    fin_cases e <;> decide
  separated := by
    intro e f different
    revert different
    fin_cases e <;> fin_cases f <;> decide
  avoids := by
    intro e v
    fin_cases e <;> fin_cases v <;> decide

def drawing_maskedClassDoubleStar := PlanarHom.IntegerStraightDrawing.drawing certificate

abbrev MaskedMaskedClassDoubleStar.frame : PlaneInput := ⟨MaskedMaskedClassDoubleStar.code,valid,fromPlanarHomGraph_isPlane ⟨drawing_maskedClassDoubleStar⟩⟩

def MaskedMaskedClassDoubleStar.framePorts : Fin 2 ↪ ShoreVertices MaskedMaskedClassDoubleStar.code := ⟨Sum.inr ∘ Fin.castAdd 2,by decide⟩

theorem MaskedMaskedClassDoubleStar.frame_ordered : frame.HasOrderedBoundary framePorts := by
  refine ⟨drawing_maskedClassDoubleStar,?_,?_,?_,?_⟩
  · intro v
    change (0 : ℝ) ≤ ((point v).2 : ℝ)
    have h : 0 ≤ (point v).2 := by fin_cases v <;> decide
    exact_mod_cast h
  · intro e t inside
    change 0 < (1 - (t : ℝ)) *
        ((point ((toPlanarHomGraph (code.toGraph valid)).src e)).2 : ℝ) +
      (t : ℝ) * ((point ((toPlanarHomGraph (code.toGraph valid)).dst e)).2 : ℝ)
    have pos : 0 < (point ((toPlanarHomGraph (code.toGraph valid)).src e)).2 := by
      fin_cases e <;> decide
    have nonneg : 0 ≤ (point ((toPlanarHomGraph (code.toGraph valid)).dst e)).2 := by
      fin_cases e <;> decide
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr inside.2) (by exact_mod_cast pos))
      (mul_nonneg inside.1.le (by exact_mod_cast nonneg))
  · intro i
    change ((point (framePorts i)).2 : ℝ) = 0
    have h : (point (framePorts i)).2 = 0 := by fin_cases i <;> decide
    exact_mod_cast h
  · intro i j less
    change ((point (framePorts i)).1 : ℝ) < ((point (framePorts j)).1 : ℝ)
    have h : (point (framePorts i)).1 < (point (framePorts j)).1 := by
      revert less
      fin_cases i <;> fin_cases j <;> decide
    exact_mod_cast h

def MaskedMaskedClassDoubleStar.copies (period : ℕ) (e : Fin code.edges.length) : ℕ :=
  ![1,period-1,1,period-1,period-1,1,period-1,1] e

abbrev MaskedMaskedClassDoubleStar.plane (period : ℕ) : PlaneInput := frame.replicateEdgeOccurrences (copies period)

theorem rowDegree (period : ℕ) (positive : 0 < period) (v : Fin 2) :
    (plane period).val.leftDegree v = 2 * period := by
  change (code.replicateEdgeOccurrences (copies period)).leftDegree v = _
  rw [GraphCode.leftDegree_replicateEdgeOccurrences]
  fin_cases v <;> simp [Finset.sum_filter,Fin.sum_univ_succ,MaskedMaskedClassDoubleStar.code,copies] <;> omega

theorem column_degree (period : ℕ) (positive : 0 < period) (v : Fin 4) :
    (plane period).val.rightDegree v = period := by
  change (code.replicateEdgeOccurrences (copies period)).rightDegree v = _
  rw [GraphCode.rightDegree_replicateEdgeOccurrences]
  fin_cases v <;> simp [Finset.sum_filter,Fin.sum_univ_succ,MaskedMaskedClassDoubleStar.code,copies] <;> omega

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

def columnMarks (mask : Fin P.rightFields.length) (v : Fin 4) : List (Fin P.rightFields.length) :=
  if v.val < 2 then [] else [mask]

/-- The literal two-star mask uses only original block bundles and
the indicated grade-zero field on its two inner column sites. -/
def gadget (mask : Fin P.rightFields.length) (common : R.rightOrder = R.leftOrder)
    (neutralMask : R.right_grade mask = 0) : ResidueBoundaryGadget R (fun _ : Fin 2 => true) where
  input := ⟨plane R.leftOrder,fun _ => [],columnMarks mask⟩
  ports := framePorts
  typed := fun _ => rfl
  ordered := frame_ordered.replicateEdgeOccurrences frame (copies R.leftOrder)
  legal := by
    constructor
    · intro i _
      change Fin 2 at i
      change 0 ≡ (plane R.leftOrder).val.leftDegree i [MOD R.leftOrder]
      rw [rowDegree _ R.leftPositive]
      exact (Nat.modEq_zero_iff_dvd.mpr ⟨2,Nat.mul_comm _ _⟩).symm
    · intro j _
      change Fin 4 at j
      change ((columnMarks mask j).map R.right_grade).sum ≡
        (plane R.leftOrder).val.rightDegree j [MOD R.rightOrder]
      rw [column_degree _ R.leftPositive,common]
      have closing : 0 ≡ R.leftOrder [MOD R.leftOrder] :=
        (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
      by_cases boundary : j.val < 2 <;> simpa [columnMarks,boundary,neutralMask] using closing

/-- Exposed columns also have neutral current. -/
theorem neutral_ports (mask : Fin P.rightFields.length) (common : R.rightOrder = R.leftOrder)
    (neutralMask : R.right_grade mask = 0) (i : Fin 2) :
    ((gadget R mask common neutralMask).portCurrent i).2 = 0 := by
  change ((plane R.leftOrder).val.rightDegree (Fin.castAdd 2 i) : ZMod R.rightOrder) -
    ((columnMarks mask (Fin.castAdd 2 i)).map R.right_grade).sum = 0
  rw [column_degree _ R.leftPositive]
  have boundary : (Fin.castAdd 2 i).val < 2 := i.isLt
  simp only [columnMarks,boundary,ite_true,List.map_nil,List.sum_nil,Nat.cast_zero,sub_zero,← common,
    ZMod.natCast_self]

private def fourColours {C : Type} : (Fin 4 → C) ≃ C × C × C × C where
  toFun b := (b 0,b 1,b 2,b 3)
  invFun x := ![x.1,x.2.1,x.2.2.1,x.2.2.2]
  left_inv b := by funext v; fin_cases v <;> rfl
  right_inv x := rfl

private def twoColours {C : Type} : (Fin 2 → C) ≃ C × C where
  toFun a := (a 0,a 1)
  invFun x := ![x.1,x.2]
  left_inv b := by funext v; fin_cases v <;> rfl
  right_inv x := rfl

/-- One signed four-star contribution at its row colour. -/
def firstStar (period : ℕ) (a i j s t : Fin q) : P.field.K :=
  P.block a i * P.block a s * (P.block a j ^ (period-1) * P.block a t ^ (period-1))

/-- The second row vertex uses the opposite edge signs. -/
def secondStar (period : ℕ) (a i j s t : Fin q) : P.field.K :=
  P.block a j * P.block a t * (P.block a i ^ (period-1) * P.block a s ^ (period-1))

private theorem expanded_edges (period : ℕ) (a : Fin 2 → Fin q) (b : Fin 4 → Fin q) :
    (∏ e : Fin code.edges.length,
      P.block (a ⟨(code.edges.get e).1, (valid e).1⟩) (b ⟨(code.edges.get e).2,(valid e).2⟩) ^ copies period e) =
      firstStar period (a 0) (b 0) (b 1) (b 2) (b 3) *
        secondStar period (a 1) (b 0) (b 1) (b 2) (b 3) := by
  have read : (fun e : Fin code.edges.length => P.block (a ⟨(code.edges.get e).1,(valid e).1⟩)
        (b ⟨(code.edges.get e).2,(valid e).2⟩) ^ copies period e) =
      ![P.block (a 0) (b 0),P.block (a 0) (b 1) ^ (period-1),
        P.block (a 0) (b 2),P.block (a 0) (b 3) ^ (period-1),
        P.block (a 1) (b 0) ^ (period-1),P.block (a 1) (b 1),
        P.block (a 1) (b 2) ^ (period-1),P.block (a 1) (b 3)] := by
    funext e
    fin_cases e <;> simp [MaskedMaskedClassDoubleStar.code,copies]
  rw [read]
  change (Finset.univ : Finset (Fin 8)).prod _ = _
  simp [Fin.prod_univ_succ,firstStar,secondStar]
  ring

/-- The two-star tensor keeps the two pins and sums the shared
marked colours in the original field. -/
theorem tensor_eq_twoStars (mask : Fin P.rightFields.length) (common : R.rightOrder = R.leftOrder)
    (neutralMask : R.right_grade mask = 0) (i j : Fin q) :
    (gadget R mask common neutralMask).tensor (fun v => .inr ((![i,j] : Fin 2 → Fin q) v)) =
      ∑ s : Fin q, ∑ t : Fin q, P.rightFields.get mask s * P.rightFields.get mask t *
        (∑ a : Fin q, firstStar R.leftOrder a i j s t) *
        (∑ b : Fin q, secondStar R.leftOrder b i j s t) := by
  let G := gadget R mask common neutralMask
  let pins : Fin 4 → Option (Fin q) := ![some i,some j,none,none]
  have pin_at (v : Fin 2) (u : Fin 4) (same : framePorts v = (Sum.inr u : ShoreVertices MaskedMaskedClassDoubleStar.code)) :
      pins u = some ((![i,j] : Fin 2 → Fin q) v) := by
    have which : Fin.castAdd 2 v = u := Sum.inr.inj same
    rw [← which]
    fin_cases v <;> rfl
  have pin_off (u : Fin 4) (off : Sum.inr u ∉ Set.range framePorts) : pins u = none := by
    fin_cases u
    · exact (off ⟨0,rfl⟩).elim
    · exact (off ⟨1,rfl⟩).elim
    · rfl
    · rfl
  rw [G.tensor_inr_eq_of_rightPins _ pins pin_at pin_off]
  unfold FieldedInput.pinnedValue
  let weight (v : Fin 4) (x : Fin q) := pinnedMarkWeight P.rightFields.get (columnMarks mask v) (pins v) x
  change weightedEdgeTableValue (plane R.leftOrder).val (Classical.choose (plane R.leftOrder).property)
      (fun _ => P.block) (fun _ _ => 1) weight = _
  refine (weightedEdgeTableValue_replicateEdgeOccurrences frame (copies R.leftOrder)
    P.block (fun _ _ => 1) weight).trans ?_
  have weights (b : Fin 4 → Fin q) : (∏ v, weight v (b v)) =
      (if b 0 = i then (1 : P.field.K) else 0) * (if b 1 = j then 1 else 0) *
        P.rightFields.get mask (b 2) * P.rightFields.get mask (b 3) := by
    rw [Fin.prod_univ_four]
    simp [weight,columnMarks,pins,pinnedMarkWeight]
  unfold weightedEdgeTableValue
  simp only [Finset.prod_const_one,mul_one,weights]
  let term (a : Fin 2 → Fin q) (u v s t : Fin q) :=
    (firstStar R.leftOrder (a 0) u v s t * secondStar R.leftOrder (a 1) u v s t) *
      ((if u = i then (1 : P.field.K) else 0) * (if v = j then 1 else 0) *
        P.rightFields.get mask s * P.rightFields.get mask t)
  suffices expanded : (∑ a : Fin 2 → Fin q, ∑ b : Fin 4 → Fin q, term a (b 0) (b 1) (b 2) (b 3)) = _ by
    refine Eq.trans ?_ expanded
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (· * _) (expanded_edges R.leftOrder a b)
  have inner (a : Fin 2 → Fin q) :
      (∑ b : Fin 4 → Fin q, term a (b 0) (b 1) (b 2) (b 3)) =
        ∑ s : Fin q, ∑ t : Fin q, (firstStar R.leftOrder (a 0) i j s t *
          secondStar R.leftOrder (a 1) i j s t) * (P.rightFields.get mask s * P.rightFields.get mask t) := by
    calc
      _ = ∑ p : Fin q × Fin q × Fin q × Fin q, term a p.1 p.2.1 p.2.2.1 p.2.2.2 :=
        Fintype.sum_equiv fourColours _ _ fun _ => rfl
      _ = _ := by
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [term,mul_assoc]
          · intro v _ off
            simp [term,off]
          · simp
        · intro u _ off
          simp [term,off]
        · simp
  rw [show (∑ a : Fin 2 → Fin q, ∑ b : Fin 4 → Fin q, term a (b 0) (b 1) (b 2) (b 3)) = _ from
    Finset.sum_congr rfl (fun a _ => inner a)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  calc
    _ = ∑ p : Fin q × Fin q, (firstStar R.leftOrder p.1 i j s t *
        secondStar R.leftOrder p.2 i j s t) * (P.rightFields.get mask s * P.rightFields.get mask t) :=
      Fintype.sum_equiv twoColours _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      ring

end SymPlGH.TwoSorted.MaskedClassDoubleStar
