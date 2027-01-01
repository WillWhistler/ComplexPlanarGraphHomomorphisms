module

public import SymPlGH.Problem.Qrim.QrimPaidReturnValue

/-!
# Sum the four actual row cuts of every active return

The paid coupon is read at its literal incoming and outgoing Q pins.
The outer normalized row carriers absorb into the original R entry.
Summing the independently named four-cut blocks leaves one charge
for each directed return.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.HomogeneousSourceOrientation SymPlGH.TypedPendant
open PlanarHom.FiniteLanguageAliases PlanarHom.MultiGraph.Kasteleyn
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag)
open scoped Classical BigOperators Matrix

variable {K E : Type} [Field K] {l r count : ℕ}
local notation "Domain" => crossDomains l r
local notation "Colour" => Fin (l+r)

private def rowCutCoordinates (X : Type) : (Fin 4 → X) ≃ X × (X × (X × X)) where
  toFun f := (f 0,f 3,f 1,f 2)
  invFun x := ![x.1,x.2.2.1,x.2.2.2,x.2.1]
  left_inv f := funext fun i => by fin_cases i <;> rfl
  right_inv _ := rfl

/-- The cut variables follow the four old subdivision positions.
Each contour meets its actual Q pins in the measured direction. -/
def qrimCutReturnEntry (M : Fin count → Matrix Colour Colour K)
    (cross row column oldReturn : Fin count) (tag : Fin 2) (h : ℕ) (width : K)
    (a b : Domain tag) (qLowFirst qHighFirst qLowSecond qHighSecond : Domain (1-tag))
    (cut : Fin 4 → Domain tag) : K :=
  (M row a.val (cut 0).val / width) *
    qrimReturnCrossingEntry M cross row column tag h false (cut 0) (cut 1) qLowFirst qHighFirst *
    M oldReturn (cut 1).val (cut 2).val *
    qrimReturnCrossingEntry M cross row column tag h true (cut 2) (cut 3) qHighSecond qLowSecond *
    (M row (cut 3).val b.val / width)

/-- Sum all actual row-cut blocks, keeping the old vertex colours,
the paid Q pins and the genuine R label fixed. Each old return is
counted once, with its two distinct directed crossing factors. -/
theorem qrimAllCutReturns_sum (M : Fin count → Matrix Colour Colour K)
    (cross row column oldReturn : Fin count) (tag : Fin 2) (h : ℕ) (price width : K)
    (widthNonzero : width ≠ 0)
    (rowSymmetric : ∀ a b : Domain tag, M row a.val b.val = M row b.val a.val)
    (columnSymmetric : ∀ i j : Domain (1-tag), M column i.val j.val = M column j.val i.val)
    (paid : ∀ (a : Domain tag) (i : Domain (1-tag)) (b : Domain tag) (j : Domain (1-tag)),
      typedBoundaryGraphValue (qrimCrossingGraph h) (M ∘ qrimCrossingLabels cross row column h)
        nativeColourTag (qrimCrossingSort tag) ![i.val,a.val,j.val,b.val] =
        price * M row a.val b.val * M column i.val j.val)
    (left :
      let P : Matrix (Domain tag) (Domain tag) K := fun a b => M row a.val b.val / width
      let R : Matrix (Domain tag) (Domain tag) K := fun a b => M oldReturn a.val b.val
      P * R = R)
    (right :
      let P : Matrix (Domain tag) (Domain tag) K := fun a b => M row a.val b.val / width
      let R : Matrix (Domain tag) (Domain tag) K := fun a b => M oldReturn a.val b.val
      R * P = R)
    (active : Finset E) (oldLeft oldRight : active → Domain tag)
    (qPin : QrimReturnDart active → Bool → Domain (1-tag)) :
    let low (e : active) (direction : Bool) := qPin ⟨(e.val,direction),e.property⟩ false
    let high (e : active) (direction : Bool) := qPin ⟨(e.val,direction),e.property⟩ true
    (∑ cuts : active → Fin 4 → Domain tag, ∏ e : active,
      qrimCutReturnEntry M cross row column oldReturn tag h width (oldLeft e) (oldRight e)
        (low e true) (high e true) (low e false) (high e false) (cuts e)) =
      (price * width)^(2 * active.card) *
        ∏ e : active, M oldReturn (oldLeft e).val (oldRight e).val *
          M column (low e true).val (high e true).val * M column (high e false).val (low e false).val := by
  intro low high
  let term (e : active) := qrimCutReturnEntry M cross row column oldReturn tag h width
    (oldLeft e) (oldRight e) (low e true) (high e true) (low e false) (high e false)
  have one (e : active) :
      (∑ cut : Fin 4 → Domain tag, term e cut) =
        (price * width)^2 * M oldReturn (oldLeft e).val (oldRight e).val *
          M column (low e true).val (high e true).val * M column (high e false).val (low e false).val := by
    let a := oldLeft e
    let b := oldRight e
    let A (p : Domain tag) := M row a.val p.val / width
    let B (s : Domain tag) := M row s.val b.val / width
    let R (u v : Domain tag) := M oldReturn u.val v.val
    let W (p u : Domain tag) := qrimReturnCrossingEntry M cross row column tag h false p u (low e true) (high e true)
    let Z (v s : Domain tag) := qrimReturnCrossingEntry M cross row column tag h true v s (high e false) (low e false)
    calc
      _ = ∑ x : Domain tag × (Domain tag × (Domain tag × Domain tag)),
          A x.1 * W x.1 x.2.2.1 * R x.2.2.1 x.2.2.2 * Z x.2.2.2 x.2.1 * B x.2.1 :=
        Fintype.sum_equiv (rowCutCoordinates (Domain tag)) _ _ (fun _ => rfl)
      _ = ∑ p : Domain tag, ∑ s : Domain tag, A p *
          (∑ u : Domain tag, ∑ v : Domain tag, W p u * R u v * Z v s) * B s := by
        simp only [Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        ring
      _ = _ := qrimPaidReturnBody_atEntry M cross row column oldReturn tag h price width widthNonzero
        rowSymmetric columnSymmetric paid left right false true a b
        (low e true) (high e true) (high e false) (low e false)
  change (∑ cuts : active → Fin 4 → Domain tag, ∏ e : active, term e (cuts e)) = _
  rw [← Fintype.prod_sum]
  simp_rw [one, mul_assoc]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,← pow_mul]

end SymPlGH.TwoSorted
