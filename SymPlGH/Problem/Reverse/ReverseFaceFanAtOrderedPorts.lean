module

public import SymPlGH.Problem.Reverse.ReverseFaceFanValue
public import SymPlGH.Problem.Reverse.ReverseFaceFanDrawing

/-!
# Exact payment at the ordered ports of the drawn face fan

Keep all triangle columns and only the correcting squares with matching
adjacent edge signs. The finite index of each paid arm is that of the
actual drawn fan. The two opposite factors on an internal radial
diagonal cancel on the same unchanged boundary assignment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open Matrix
open scoped Classical BigOperators

variable {k q : ℕ}

/-- Visit the next original boundary slot, wrapping at the final one. -/
def reverseFaceAdvance (i : Fin (k+1)) : Fin (k+1) := Fin.lastCases 0 Fin.succ i

/-- The cyclic advance sends the last index to 0. -/
@[simp] theorem reverseFaceAdvance_last : reverseFaceAdvance (Fin.last k) = 0 :=
  Fin.lastCases_last ..

/-- The cyclic advance sends each other index to its successor. -/
@[simp] theorem reverseFaceAdvance_castSucc (i : Fin k) :
    reverseFaceAdvance i.castSucc = i.succ := Fin.lastCases_castSucc ..

/-- Whether a fan column is kept: a repair column is kept when the signs at its two ends are equal,
    and a triangle column is always kept. -/
def ReverseFaceKeepsColumn (negative : Fin (k+1) → Bool) : ReverseFanColumn k → Prop
  | .inl i => negative i.castSucc ≠ !negative i.succ
  | .inr _ => True

/-- The fan columns kept by the sign pattern. -/
abbrev ReverseFacePaidColumn (negative : Fin (k+1) → Bool) :=
  {c : ReverseFanColumn k // ReverseFaceKeepsColumn negative c}

/-- The signed star of a fan column under the sign pattern. -/
def reverseFaceColumnStar (negative : Fin (k+1) → Bool) (c : ReverseFanColumn k) :
    ReverseFaceStar (Fin (k+1)) where
  corner := c.corner
  flipped := match c with
    | .inl i => !negative i.castSucc
    | .inr _ => negative c.cell.succ

private theorem reverseFaceColumnStar_side (negative : Fin (k+1) → Bool) (i : Fin k) :
    reverseFaceColumnStar negative (.inl i) = ⟨!negative i.castSucc,![0,i.succ,i.succ]⟩ := by
  unfold reverseFaceColumnStar
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem reverseFaceColumnStar_triangle (negative : Fin (k+2) → Bool) (i : Fin k) :
    reverseFaceColumnStar negative (.inr i : ReverseFanColumn (k+1)) =
      ⟨negative i.castSucc.succ,![0,i.castSucc.succ,i.succ.succ]⟩ := by
  unfold reverseFaceColumnStar
  congr 1
  funext j
  fin_cases j <;> rfl

variable (P : ProjectingHalf q) (G : Matrix (Fin q) (Fin q) ℂ)

private def normalizedColumn (negative : Fin (k+1) → Bool) (pin : Fin (k+1) → Fin q)
    (c : ReverseFanColumn k) : ℂ :=
  if ReverseFaceKeepsColumn negative c then
    P.scale⁻¹ * (reverseFaceColumnStar negative c).signedValue (P.scale • G) pin else 1

variable (triangle : TriangleLaw P.H G)

include triangle in
private theorem normalizedColumn_side (negative : Fin (k+1) → Bool) (pin : Fin (k+1) → Fin q)
    (i : Fin k) : normalizedColumn P G negative pin (.inl i) =
      faceEdgeSign (negative i.castSucc) (P.H (pin 0) (pin i.succ)) *
      faceEdgeSign (negative i.succ) (P.H (pin 0) (pin i.succ)) := by
  unfold normalizedColumn ReverseFaceKeepsColumn
  rw [reverseFaceColumnStar_side]
  by_cases keep : negative i.castSucc ≠ !negative i.succ
  · rw [ite_eq_left keep,reverse_face_signed_square P G triangle pin 0 i.succ (negative i.castSucc),pow_two]
    have same : negative i.castSucc = negative i.succ := by
      cases a : negative i.castSucc <;> cases b : negative i.succ <;> simp_all
    rw [← same]
  · have opposite : negative i.castSucc = !negative i.succ := of_not_not keep
    rw [ite_eq_right keep,opposite,signed_face_edge_mul P]

include triangle in
private theorem normalizedColumn_triangle (negative : Fin (k+2) → Bool) (pin : Fin (k+2) → Fin q)
    (i : Fin k) : normalizedColumn P G negative pin (.inr i : ReverseFanColumn (k+1)) =
      faceEdgeSign (!negative i.castSucc.succ) (P.H (pin 0) (pin i.castSucc.succ)) *
      faceEdgeSign (!negative i.castSucc.succ) (P.H (pin 0) (pin i.succ.succ)) *
      faceEdgeSign (negative i.castSucc.succ) (P.H (pin i.castSucc.succ) (pin i.succ.succ)) := by
  unfold normalizedColumn ReverseFaceKeepsColumn
  rw [ite_eq_left trivial,reverseFaceColumnStar_triangle,reverse_face_signed_triangle P G triangle]

include triangle in
/-- Exactly the original ordered signed edge product, after eliminating
each actual kept column on these same drawn rim slots. -/
theorem reverseFace_unnormalizedWord_eq_columns (negative : Fin (k+1) → Bool)
    (pin : Fin (k+1) → Fin q) : (∏ i, faceEdgeSign (negative i) (P.H (pin i) (pin (reverseFaceAdvance i)))) =
      ∏ c : ReverseFacePaidColumn negative,
        P.scale⁻¹ * (reverseFaceColumnStar negative c.val).signedValue (P.scale • G) pin := by
  have filterRead := Finset.prod_subtype_eq_prod_filter
    (s := (Finset.univ : Finset (ReverseFanColumn k))) (p := ReverseFaceKeepsColumn negative)
    (fun c => P.scale⁻¹ * (reverseFaceColumnStar negative c).signedValue (P.scale • G) pin)
  rw [Finset.subtype_univ,Finset.prod_filter] at filterRead
  rw [filterRead]
  change (∏ i, faceEdgeSign (negative i) (P.H (pin i) (pin (reverseFaceAdvance i)))) =
    ∏ c : ReverseFanColumn k, normalizedColumn P G negative pin c
  cases k with
  | zero =>
    have only : reverseFaceAdvance (0 : Fin 1) = 0 := reverseFaceAdvance_last (k := 0)
    simp [ReverseFanColumn,only,P.diagonal_one,faceEdgeSign]
  | succ k =>
    let left (i : Fin (k+1)) := faceEdgeSign (negative i.castSucc) (P.H (pin 0) (pin i.succ))
    let right (i : Fin (k+1)) := faceEdgeSign (negative i.succ) (P.H (pin 0) (pin i.succ))
    let inDual (i : Fin k) := faceEdgeSign (!negative i.castSucc.succ)
      (P.H (pin 0) (pin i.castSucc.succ))
    let outDual (i : Fin k) := faceEdgeSign (!negative i.castSucc.succ)
      (P.H (pin 0) (pin i.succ.succ))
    let edge (i : Fin k) := faceEdgeSign (negative i.castSucc.succ)
      (P.H (pin i.castSucc.succ) (pin i.succ.succ))
    have signedColumns :
        (∏ c : ReverseFanColumn (k+1), normalizedColumn P G negative pin c) =
        (∏ i, left i*right i) * (∏ i, (inDual i*outDual i)*edge i) := by
      rw [Fintype.prod_sum_type]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => normalizedColumn_side P G triangle negative pin i
      · refine Finset.prod_congr rfl fun i _ => ?_
        exact normalizedColumn_triangle P G triangle negative pin i
    have cancelIn : (∏ i : Fin k, right i.castSucc) * (∏ i, inDual i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by
        dsimp only [right,inDual]
        rw [mul_comm,signed_face_edge_mul P]
    have cancelOut : (∏ i : Fin k, left i.succ) * (∏ i, outDual i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by
        dsimp only [left,outDual]
        rw [Fin.castSucc_succ,mul_comm,signed_face_edge_mul P]
    have oldEdges :
        (∏ i, faceEdgeSign (negative i) (P.H (pin i) (pin (reverseFaceAdvance i)))) =
          (left 0 * ∏ i, edge i) * right (Fin.last k) := by
      rw [Fin.prod_univ_castSucc]
      simp only [reverseFaceAdvance_castSucc,reverseFaceAdvance_last]
      rw [Fin.prod_univ_succ]
      congr 1
      dsimp only [right]
      rw [Fin.succ_last,P.symmetric]
    rw [oldEdges,signedColumns]
    simp only [Finset.prod_mul_distrib]
    rw [Fin.prod_univ_succ left,Fin.prod_univ_castSucc right]
    calc
      _ = (left 0 * (∏ i, edge i)) * right (Fin.last k) *
          (((∏ i : Fin k, right i.castSucc) * (∏ i, inDual i)) *
            ((∏ i : Fin k, left i.succ) * (∏ i, outDual i))) := by
        simp only [cancelIn,cancelOut,mul_one]
      _ = _ := by ring

include triangle in
/-- The actual selected triangle and correcting square columns have the
literal bundled arm constants and the exact count of charges. -/
theorem reverseFace_originalWord_eq_paidColumns (negative : Fin (k+1) → Bool)
    (pin : Fin (k+1) → Fin q) (period : ℕ) (payment : ℂ)
    (bundle : ∀ i j, star ((P.scale • G) i j) = payment * ((P.scale • G) i j) ^ (period-1)) :
    (∏ i, faceEdgeSign (negative i) (P.H (pin i) (pin (reverseFaceAdvance i)))) =
      P.scale⁻¹ ^ Fintype.card (ReverseFacePaidColumn negative) *
        payment ^ (∑ c : ReverseFacePaidColumn negative, (reverseFaceColumnStar negative c.val).conjugateCount) *
        ∏ c : ReverseFacePaidColumn negative,
          (reverseFaceColumnStar negative c.val).bundledValue (P.scale • G) period pin := by
  rw [reverseFace_unnormalizedWord_eq_columns P G triangle negative pin]
  simp_rw [ReverseFaceStar.signedValue_eq_bundle _ period payment bundle]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum,mul_assoc]

end SymPlGH.ProjectingSpider
