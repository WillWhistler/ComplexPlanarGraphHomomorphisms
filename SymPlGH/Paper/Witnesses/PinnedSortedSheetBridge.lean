module

public import SymPlGH.Paper.Witnesses.PinnedOrientation
public import SymPlGH.Paper.Witnesses.PinnedSheetBridge

/-!
# The sorted zero sheet as a value with shores

The zero sheet of a presentation of a sorted edge `B` is the block of the
entries of `B` at the rows and columns of word zero (`zeroRowsSorted`,
`zeroColsSorted`). Its value with shores on a pinned input whose pins are
recoloured into rows and columns of word zero (`sortedPinColour`) is the sum
over the colourings of the two shores by rows and columns of word zero
agreeing with the pins, of the product of the entries of the sorted edge at
the ends of the edge occurrences: the form in which the zero sheet appears in
`pinned_sorted_formula_of_transport`
(`complex_shorePinnedValue_sortedZeroSheet`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly
open scoped BigOperators

variable {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
  (G : GridPresentation (EdgeProblem.entry (.sorted F B)))

/-- The rows of word zero of a presentation of a sorted edge, enumerated. -/
def zeroRowsSorted : Fin (EdgeProblem.zeroRowCount (S := .sorted F B) G) ≃
    {i : Fin (EdgeProblem.sorted F B).rows // G.leftWord i = fun _ => false} :=
  (Fintype.equivFin _).symm

/-- The columns of word zero of a presentation of a sorted edge, enumerated. -/
def zeroColsSorted : Fin (EdgeProblem.zeroColCount (S := .sorted F B) G) ≃
    {j : Fin (EdgeProblem.sorted F B).cols // G.rightWord j = fun _ => false} :=
  (Fintype.equivFin _).symm

theorem zeroRowsSorted_val (i : Fin (EdgeProblem.zeroRowCount (S := .sorted F B) G)) :
    (zeroRowsSorted F B G i).1 = EdgeProblem.zeroRow (S := .sorted F B) G i := rfl

theorem zeroColsSorted_val (j : Fin (EdgeProblem.zeroColCount (S := .sorted F B) G)) :
    (zeroColsSorted F B G j).1 = EdgeProblem.zeroCol (S := .sorted F B) G j := rfl

variable {l' r' : ℕ}

/-- The colours of the bipartite double on `l' + r'` colours sent to the
colours of the bipartite double of the zero sheet: a left colour `x` to the
row `pL x` of word zero, a right colour `y` to the column `pR y`. -/
def sortedPinColour
    (pL : Fin l' → {i : Fin (EdgeProblem.sorted F B).rows // G.leftWord i = fun _ => false})
    (pR : Fin r' → {j : Fin (EdgeProblem.sorted F B).cols // G.rightWord j = fun _ => false}) :
    Fin (l' + r') → Fin (EdgeProblem.zeroRowCount (S := .sorted F B) G +
      EdgeProblem.zeroColCount (S := .sorted F B) G) :=
  Fin.addCases (fun x => Fin.castAdd _ ((zeroRowsSorted F B G).symm (pL x)))
    (fun y => Fin.natAdd _ ((zeroColsSorted F B G).symm (pR y)))

variable (pL : Fin l' → {i : Fin (EdgeProblem.sorted F B).rows // G.leftWord i = fun _ => false})
  (pR : Fin r' → {j : Fin (EdgeProblem.sorted F B).cols // G.rightWord j = fun _ => false})

@[simp] theorem sortedPinColour_castAdd (x : Fin l') :
    sortedPinColour F B G pL pR (Fin.castAdd r' x) =
      Fin.castAdd _ ((zeroRowsSorted F B G).symm (pL x)) := by
  simp [sortedPinColour]

@[simp] theorem sortedPinColour_natAdd (y : Fin r') :
    sortedPinColour F B G pL pR (Fin.natAdd l' y) =
      Fin.natAdd _ ((zeroColsSorted F B G).symm (pR y)) := by
  simp [sortedPinColour]

theorem isLeftColour_sortedPinColour (c : Fin (l' + r')) :
    isLeftColour (sortedPinColour F B G pL pR c) = isLeftColour c := by
  obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective c
  cases z with
  | inl x => simp
  | inr y => simp

/-- The left pins of the recoloured pins are the left pins recoloured. -/
theorem pinsLeft_map_sortedPinColour {n : ℕ} (s : Fin n → Bool)
    (pins : List (Fin n × Fin (l' + r'))) :
    pinsLeft s (pins.map fun p => (p.1, sortedPinColour F B G pL pR p.2)) =
      (pinsLeft s pins).map fun p => (p.1, (zeroRowsSorted F B G).symm (pL p.2)) := by
  induction pins with
  | nil => rfl
  | cons p pins ih =>
    simp only [List.map_cons, pinsLeft, List.filterMap_cons] at ih ⊢
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective p.2
    by_cases h : s p.1 = true
    · rw [dite_eq_left h, dite_eq_left h, ← hz]
      cases z with
      | inl x => simp [ih]
      | inr y => simp [ih]
    · rw [dite_eq_right h, dite_eq_right h]
      exact ih

/-- The right pins of the recoloured pins are the right pins recoloured. -/
theorem pinsRight_map_sortedPinColour {n : ℕ} (s : Fin n → Bool)
    (pins : List (Fin n × Fin (l' + r'))) :
    pinsRight s (pins.map fun p => (p.1, sortedPinColour F B G pL pR p.2)) =
      (pinsRight s pins).map fun p => (p.1, (zeroColsSorted F B G).symm (pR p.2)) := by
  induction pins with
  | nil => rfl
  | cons p pins ih =>
    simp only [List.map_cons, pinsRight, List.filterMap_cons] at ih ⊢
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective p.2
    by_cases h : s p.1 = false
    · rw [dite_eq_left h, dite_eq_left h, ← hz]
      cases z with
      | inl x => simp [ih]
      | inr y => simp [ih]
    · rw [dite_eq_right h, dite_eq_right h]
      exact ih

/-- Agreement with recoloured consistent pins, read through an equivalence,
as agreement with the first pin at each vertex. -/
theorem agrees_map_equiv_iff {V X Y Z : Type} [DecidableEq V] {pins : List (V × X)}
    (consistent : PinsConsistent pins) (e : Z ≃ Y) (p : X → Y) (σ : V → Z) :
    (∀ q ∈ pins.map (fun q => (q.1, e.symm (p q.2))), σ q.1 = q.2) ↔
      ∀ v x, pinOfList pins v = some x → e (σ v) = p x := by
  rw [← agrees_map_iff_pinOfList consistent p (fun v => e (σ v)), List.forall_mem_map]
  exact forall₂_congr fun q _ => Equiv.eq_symm_apply e

/-- **The pinned sorted zero sheet with shores.** Let `B₀` be the zero sheet
of a presentation of the sorted edge `B`: its entries are those of `B` at the
rows and columns of word zero. On a pinned input with a proper shore whose
pins name colours of the shores of their vertices, with consistent left and
right pins, recolour each left pin `x` to the row `pL x` and each right pin
`y` to the column `pR y`. The complex value of `B₀` with shores is then the
sum over the colourings of the left vertices by rows of word zero and of the
right vertices by columns of word zero agreeing with the pins `pL x_v`,
`pR y_v`, of the product over the edge occurrences of the entry of the
sorted edge at the left and the right end. -/
theorem complex_shorePinnedValue_sortedZeroSheet (si : PinnedShoreInput l' r')
    (hs : IsProperShore (codeGraph si.input.graph si.input.valid) si.shore)
    (compat : ∀ p ∈ si.input.pins, isLeftColour p.2 = si.shore p.1)
    (cL : PinsConsistent (pinsLeft si.shore si.input.pins))
    (cR : PinsConsistent (pinsRight si.shore si.input.pins)) :
    F.complexEmbedding (shorePinnedValue
        (fun i j => B (EdgeProblem.zeroRow (S := .sorted F B) G i)
          (EdgeProblem.zeroCol (S := .sorted F B) G j))
        ⟨si.input.mapPins (sortedPinColour F B G pL pR), si.shore⟩) =
      ∑ σL : {v // si.shore v = true} → {i // G.leftWord i = fun _ => false},
        ∑ σR : {v // si.shore v = false} → {j // G.rightWord j = fun _ => false},
          if (∀ a x, pinOfList (pinsLeft si.shore si.input.pins) a = some x → σL a = pL x) ∧
              (∀ b y, pinOfList (pinsRight si.shore si.input.pins) b = some y → σR b = pR y) then
            ∏ e, EdgeProblem.entry (.sorted F B)
              (σL (leftEnd (codeGraph si.input.graph si.input.valid) si.shore hs e)).1
              (σR (rightEnd (codeGraph si.input.graph si.input.valid) si.shore hs e)).1
          else 0 := by
  classical
  let rows := zeroRowsSorted F B G
  let cols := zeroColsSorted F B G
  have compat' : ∀ p ∈ (si.input.mapPins (sortedPinColour F B G pL pR)).pins,
      isLeftColour p.2 = si.shore p.1 := by
    intro p hp
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    exact (isLeftColour_sortedPinColour F B G pL pR p₀.2).trans (compat p₀ hp₀)
  rw [shorePinnedValue_eq_sideSum _ ⟨si.input.mapPins (sortedPinColour F B G pL pR), si.shore⟩
    hs compat', map_sum]
  refine Fintype.sum_equiv ((Equiv.refl _).arrowCongr rows) _ _ fun σL => ?_
  rw [map_sum]
  refine Fintype.sum_equiv ((Equiv.refl _).arrowCongr cols) _ _ fun σR => ?_
  have hL : (∀ p ∈ pinsLeft si.shore (si.input.mapPins (sortedPinColour F B G pL pR)).pins,
      σL p.1 = p.2) ↔
      ∀ a x, pinOfList (pinsLeft si.shore si.input.pins) a = some x → rows (σL a) = pL x := by
    change (∀ p ∈ pinsLeft si.shore
      (si.input.pins.map fun p => (p.1, sortedPinColour F B G pL pR p.2)), σL p.1 = p.2) ↔ _
    rw [pinsLeft_map_sortedPinColour]
    exact agrees_map_equiv_iff cL rows pL σL
  have hR : (∀ p ∈ pinsRight si.shore (si.input.mapPins (sortedPinColour F B G pL pR)).pins,
      σR p.1 = p.2) ↔
      ∀ b y, pinOfList (pinsRight si.shore si.input.pins) b = some y → cols (σR b) = pR y := by
    change (∀ p ∈ pinsRight si.shore
      (si.input.pins.map fun p => (p.1, sortedPinColour F B G pL pR p.2)), σR p.1 = p.2) ↔ _
    rw [pinsRight_map_sortedPinColour]
    exact agrees_map_equiv_iff cR cols pR σR
  split_ifs with h₁ h₂ h₂
  · rw [map_prod]
    rfl
  · exact absurd ⟨hL.mp h₁.1, hR.mp h₁.2⟩ h₂
  · exact absurd ⟨hL.mpr h₂.1, hR.mpr h₂.2⟩ h₁
  · exact map_zero _

end SymPlGH.Paper.Witnesses
