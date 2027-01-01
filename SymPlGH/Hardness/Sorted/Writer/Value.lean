module

public import SymPlGH.Hardness.Sorted.Writer.Code
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The Holant value of the graph writer

Lemma 21.5: the Holant value of the written code is the value
of the graph. The right identity rows give every dart one colour on its
four edges; the equality rows make it constant along the rotation, and the
label rows read the labels between the colours of the two darts of every
edge (`holant_writerCode`).
-/

@[expose] public section

namespace SymPlGH.Hardness.Sorted.Writer

open SymPlGH.Statement
open scoped Classical

variable {m : ℕ} {K : Type} [CommSemiring K] {q : ℕ}

/-- The colouring of the Holant edges read from a colouring of the darts. -/
def extend (ρ : Fin (2 * m) → Fin q) (x : Fin (4 * (2 * m))) : Fin q :=
  ρ ⟨x.val % (2 * m), Nat.mod_lt _ (by have := x.isLt; omega)⟩

/-- The extended colouring at a tail edge is the colour of its dart. -/
@[simp] theorem extend_tailE (ρ : Fin (2 * m) → Fin q) (d : Fin (2 * m)) :
    extend ρ (tailE d) = ρ d := by
  simp only [extend, tailE]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt d.isLt)
/-- The extended colouring at a head edge is the colour of its dart. -/
@[simp] theorem extend_headE (ρ : Fin (2 * m) → Fin q) (d : Fin (2 * m)) :
    extend ρ (headE d) = ρ d := by
  simp only [extend, headE]; congr 1
  exact Fin.ext (by simp only; rw [Nat.add_mod_left, Nat.mod_eq_of_lt d.isLt])
/-- The extended colouring at an inner edge is the colour of its dart. -/
@[simp] theorem extend_interE (ρ : Fin (2 * m) → Fin q) (d : Fin (2 * m)) :
    extend ρ (interE d) = ρ d := by
  simp only [extend, interE]; congr 1
  exact Fin.ext (by simp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.isLt])
/-- The extended colouring at a side edge is the colour of its dart. -/
@[simp] theorem extend_sideE (ρ : Fin (2 * m) → Fin q) (d : Fin (2 * m)) :
    extend ρ (sideE d) = ρ d := by
  simp only [extend, sideE]; congr 1
  exact Fin.ext (by simp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.isLt])

/-- The extension of dart colourings to edge colourings is injective. -/
theorem extend_injective : Function.Injective (extend (m := m) (q := q)) := by
  intro ρ σ h
  funext d
  have := congrFun h (tailE d)
  simpa using this

/-- Every Holant edge is the tail, head, interaction or label edge of a dart. -/
theorem edge_cases (x : Fin (4 * (2 * m))) :
    ∃ d : Fin (2 * m), x = tailE d ∨ x = headE d ∨ x = interE d ∨ x = sideE d := by
  have := x.isLt
  by_cases h1 : x.val < 2 * m
  · exact ⟨⟨x.val, h1⟩, Or.inl (Fin.ext rfl)⟩
  by_cases h2 : x.val < 4 * m
  · exact ⟨⟨x.val - 2 * m, by omega⟩, Or.inr (Or.inl (Fin.ext (by simp [headE]; omega)))⟩
  by_cases h3 : x.val < 6 * m
  · exact ⟨⟨x.val - 4 * m, by omega⟩, Or.inr (Or.inr (Or.inl (Fin.ext (by simp [interE]; omega))))⟩
  · exact ⟨⟨x.val - 6 * m, by omega⟩, Or.inr (Or.inr (Or.inr (Fin.ext (by simp [sideE]; omega))))⟩

variable (pal : Palette K q) (eqL idL : ℕ) (rot : Equiv.Perm (Fin (2 * m))) (lab : Fin m → ℕ)
  (W : Fin m → Matrix (Fin q) (Fin q) K)

/-- The tables of the three kinds of rows. -/
structure RowTables : Prop where
  eq : ∀ {E : ℕ} (a : Fin E → Fin q) (p r s : Fin E),
    rowValue pal.left a ⟨eqL, [p, r, s]⟩ = if a p = a r ∧ a r = a s then 1 else 0
  lab : ∀ {E : ℕ} (e : Fin m) (a : Fin E → Fin q) (p r : Fin E),
    rowValue pal.left a ⟨lab e, [p, r]⟩ = W e (a p) (a r)
  id : ∀ {E : ℕ} (a : Fin E → Fin q) (p r : Fin E),
    rowValue pal.right a ⟨idL, [p, r]⟩ = if a p = a r then 1 else 0

variable {pal eqL idL lab W}

/-- Each summand of the Holant value of the written code is the product over darts of the indicator
    that the tail, inner and previous head edges agree, times the label entries `W e` at the two
    side edges of each edge, times the indicators that tail and head edges, and inner and side
    edges, agree. -/
theorem holant_writerCode_summand (T : RowTables pal eqL idL lab W)
    (a : Fin (4 * (2 * m)) → Fin q) :
    ((writerCode eqL idL rot lab).left.map (rowValue pal.left a)).prod *
        ((writerCode eqL idL rot lab).right.map (rowValue pal.right a)).prod =
      (∏ d, if a (tailE d) = a (interE d) ∧ a (interE d) = a (headE (rot.symm d)) then 1 else 0) *
        (∏ e, W e (a (sideE (srcDart e))) (a (sideE (dstDart e)))) *
        ((∏ d, if a (tailE d) = a (headE d) then (1 : K) else 0) *
          ∏ d, if a (interE d) = a (sideE d) then (1 : K) else 0) := by
  change ((List.ofFn (eqRow eqL rot) ++ List.ofFn (labRow lab)).map (rowValue pal.left a)).prod *
    ((List.ofFn (rotRow (m := m) idL) ++ List.ofFn (intRow idL)).map (rowValue pal.right a)).prod = _
  simp only [List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn, Function.comp_apply,
    eqRow, labRow, rotRow, intRow, T.eq, T.lab, T.id]

/-- **The Holant value of the written code** (Lemma 21.5): the sum over
colourings of the darts constant along the rotation of the product of the
labels of the edges between the colours of their two darts. -/
theorem holant_writerCode (T : RowTables pal eqL idL lab W) :
    holant pal (writerCode eqL idL rot lab) =
      ∑ ρ : Fin (2 * m) → Fin q,
        if ∀ d, ρ (rot d) = ρ d then ∏ e, W e (ρ (srcDart e)) (ρ (dstDart e)) else 0 := by
  have hs : holant pal (writerCode eqL idL rot lab) = ∑ a : Fin (4 * (2 * m)) → Fin q,
      (∏ d, if a (tailE d) = a (interE d) ∧ a (interE d) = a (headE (rot.symm d)) then (1 : K) else 0) *
        (∏ e, W e (a (sideE (srcDart e))) (a (sideE (dstDart e)))) *
        ((∏ d, if a (tailE d) = a (headE d) then (1 : K) else 0) *
          ∏ d, if a (interE d) = a (sideE d) then (1 : K) else 0) :=
    Finset.sum_congr rfl (fun a _ => holant_writerCode_summand rot T a)
  rw [hs]
  have hzero : ∀ a : Fin (4 * (2 * m)) → Fin q, a ∉ Set.range (extend (m := m)) →
      (∏ d, if a (tailE d) = a (interE d) ∧ a (interE d) = a (headE (rot.symm d)) then (1 : K) else 0) *
        (∏ e, W e (a (sideE (srcDart e))) (a (sideE (dstDart e)))) *
        ((∏ d, if a (tailE d) = a (headE d) then (1 : K) else 0) *
          ∏ d, if a (interE d) = a (sideE d) then (1 : K) else 0) = 0 := by
    intro a ha
    by_contra hne
    apply ha
    refine ⟨fun d => a (tailE d), funext fun x => ?_⟩
    have h1 : ∀ d, a (tailE d) = a (interE d) := by
      intro d; by_contra h
      exact hne (by
        rw [Finset.prod_eq_zero (f := fun d => if a (tailE d) = a (interE d) ∧
          a (interE d) = a (headE (rot.symm d)) then (1 : K) else 0) (Finset.mem_univ d) (by simp [h])]
        simp)
    have h2 : ∀ d, a (tailE d) = a (headE d) := by
      intro d; by_contra h
      exact hne (by
        rw [Finset.prod_eq_zero (f := fun d => if a (tailE d) = a (headE d) then (1 : K) else 0)
          (Finset.mem_univ d) (by simp [h])]
        simp)
    have h3 : ∀ d, a (interE d) = a (sideE d) := by
      intro d; by_contra h
      exact hne (by
        rw [Finset.prod_eq_zero (f := fun d => if a (interE d) = a (sideE d) then (1 : K) else 0)
          (Finset.mem_univ d) (by simp [h])]
        simp)
    obtain ⟨d, rfl | rfl | rfl | rfl⟩ := edge_cases x
    · simp
    · simp [h2]
    · simp [h1]
    · simp [h1, h3]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (extend (m := m))))
    (fun a _ ha => hzero a (by simpa using ha))]
  rw [Finset.sum_image (fun x _ y _ h => extend_injective h)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [extend_tailE, extend_headE, extend_interE, extend_sideE, true_and, ite_true,
    Finset.prod_const_one, mul_one]
  have hinv : (∀ d, ρ d = ρ (rot.symm d)) ↔ ∀ d, ρ (rot d) = ρ d :=
    ⟨fun h d => by simpa using (h (rot d)), fun h d => by simpa using (h (rot.symm d))⟩
  split_ifs with hρ
  · rw [Finset.prod_eq_one (fun d _ => by simp [(hinv.mpr hρ) d]), one_mul]
  · obtain ⟨d, hd⟩ := not_forall.mp (fun h => hρ (hinv.mp h))
    rw [Finset.prod_eq_zero (Finset.mem_univ d) (by simp [hd]), zero_mul]

end SymPlGH.Hardness.Sorted.Writer
