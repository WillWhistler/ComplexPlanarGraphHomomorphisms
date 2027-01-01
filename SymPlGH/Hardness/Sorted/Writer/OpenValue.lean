module

public import SymPlGH.Hardness.Sorted.Writer.OpenMap
public import SymPlGH.Hardness.Sorted.Writer.OpenTerm

/-!
# The boundary value of the subdivided map

Lemma 21.5 for open graphs: with the labels on the new
vertices of the edges and the all-equal tensor on the vertex rows, the
boundary value of the subdivided map (`SymPlGH.Geometry.bval`) is the sum,
over colourings of the darts constant along the rotation, of the product
of the labels, with the two terminal colours read at the boundary
(`bval_subCode`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Writer

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.Rows
open SymPlGH.Hardness.Sorted.Cycles
open PlanarHom.Boolean (Cube)
open scoped Classical

variable {m e : ℕ}

/-- On a row of the rotation a colouring constant along the rotation is constant. -/
theorem row_const {rot : Equiv.Perm (Fin (2 * (m + 1)))} {r : List (Fin (2 * (m + 1)))}
    (hnd : r.Nodup) (hf : ∀ d ∈ r, r.formPerm d = rot d) {α : Type} {ρ : Fin (2 * (m + 1)) → α}
    (hρ : ∀ d, ρ (rot d) = ρ d) : ∀ x ∈ r, ∀ y ∈ r, ρ x = ρ y := by
  have key : ∀ i (hi : i < r.length), ρ r[i] = ρ r[0] := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have h : r[i + 1] = r.formPerm r[i] := by
        rw [List.formPerm_apply_getElem r hnd i (by omega)]
        simp only [Nat.mod_eq_of_lt hi]
      rw [h, hf _ (List.getElem_mem _), hρ, ih]
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  rw [key i hi, key j hj]

/-- The product of the all-equal tensors on the rows is the indicator of
invariance under the rotation. -/
theorem prod_allEq_rows {rot : Equiv.Perm (Fin (2 * (m + 1)))} {rows : List (List (Fin (2 * (m + 1))))}
    (hrows : VertexRows rot rows) (ρ : Fin (2 * (m + 1)) → Cube e) :
    (rows.map fun r => allEq (r.map ρ)).prod = if ∀ d, ρ (rot d) = ρ d then 1 else 0 := by
  split_ifs with hρ
  · apply List.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have hnd : r.Nodup := (List.nodup_flatten.mp hrows.nodup).1 r hr
    have hc := row_const hnd (hrows.follows r hr) hρ
    unfold allEq
    split_ifs with H
    · rfl
    · exfalso
      apply H
      intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      exact hc a ha b hb
  · obtain ⟨d, hd⟩ := not_forall.mp hρ
    obtain ⟨r, hr, hdr⟩ := List.mem_flatten.mp (hrows.covers d)
    apply List.prod_eq_zero
    refine List.mem_map.mpr ⟨r, hr, ?_⟩
    unfold allEq
    split_ifs with h
    swap
    · rfl
    exfalso
    have hrot : rot d ∈ r := by
      rw [← hrows.follows r hr d hdr]
      exact List.formPerm_apply_mem_of_mem hdr
    exact hd (h _ (List.mem_map_of_mem hrot) _ (List.mem_map_of_mem hdr))

variable (rot : Equiv.Perm (Fin (2 * (m + 1))))

/-- The colouring of the darts of the subdivided map read from a colouring of the old darts. -/
def extC (ρ : Fin (2 * (m + 1)) → Cube e) (y : Fin (subCode rot).dartCount) : Cube e :=
  match (dn rot).symm y with
  | .inl d => ρ d
  | .inr d => ρ d.val

/-- The extended colouring at an old dart is its colour. -/
@[simp] theorem extC_old (ρ : Fin (2 * (m + 1)) → Cube e) (d : Fin (2 * (m + 1))) :
    extC rot ρ (dn rot (oldD d)) = ρ d := by
  simp [extC, oldD]

/-- The extended colouring at a new dart is the colour of its dart. -/
@[simp] theorem extC_new (ρ : Fin (2 * (m + 1)) → Cube e) (d : Fin (2 * (m + 1))) :
    extC rot ρ (dn rot (newD d)) = ρ d := by
  simp [extC, newD]

/-- The extension of colourings is injective. -/
theorem extC_injective : Function.Injective (extC (e := e) rot) := by
  intro ρ σ h
  funext d
  have := congrFun h (dn rot (oldD d))
  simpa using this

/-- The interior rows with their tensors: the labels on the new vertices, the
all-equal tensor on the vertex rows. -/
def subInterior (rows : List (List (Fin (2 * (m + 1))))) (W : Fin m → Matrix (Cube e) (Cube e) ℂ) :
    List (List (Fin (subCode rot).dartCount) × (List (Cube e) → ℂ)) :=
  List.ofFn (fun i => (eRow rot i, ofBinary (W i))) ++ rows.map fun r => (vRow rot r, allEq)

/-- **The boundary value of the subdivided map.** -/
theorem bval_subCode {rows : List (List (Fin (2 * (m + 1))))} (hrows : VertexRows rot rows)
    (W : Fin m → Matrix (Cube e) (Cube e) ℂ) (x : List (Cube e)) :
    SymPlGH.Geometry.bval (subCode rot) (bRow rot) (subInterior rot rows W) x =
      ∑ ρ : Fin (2 * (m + 1)) → Cube e,
        if (∀ d, ρ (rot d) = ρ d) ∧ [ρ (dstDart ((0 : Fin (m + 1)))), ρ (srcDart ((0 : Fin (m + 1))))] = x then
          ∏ i, W i (ρ (srcDart i.succ)) (ρ (dstDart i.succ)) else 0 := by
  unfold SymPlGH.Geometry.bval
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (extC rot))) ?_]
  swap
  · intro c _ hc'
    have hc : c ∉ Set.range (extC rot) := by simpa using hc'
    split_ifs with hcond
    swap
    · rfl
    exfalso
    obtain ⟨hp, -⟩ := hcond
    apply hc
    refine ⟨fun d => c (dn rot (oldD d)), funext fun y => ?_⟩
    obtain ⟨z, rfl⟩ := (dn rot).surjective y
    rcases z with d | ⟨d, hd⟩
    · exact extC_old rot _ d
    · change extC rot _ (dn rot (newD d)) = c (dn rot (newD d))
      rw [extC_new]
      have := hp (dn rot (oldD d))
      rw [subCode_pairing, sPair_old] at this
      exact this.symm
  rw [Finset.sum_image (fun ρ _ σ _ h => extC_injective rot h)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hpair : ∀ a, extC rot ρ ((subCode rot).pairing a) = extC rot ρ a := by
    intro a
    obtain ⟨z, rfl⟩ := (dn rot).surjective a
    rcases z with d | ⟨d, hd⟩
    · rw [subCode_pairing]
      exact (extC_new rot ρ d).trans (extC_old rot ρ d).symm
    · change extC rot ρ ((subCode rot).pairing (dn rot (newD d))) = extC rot ρ (dn rot (newD d))
      rw [subCode_pairing, sPair_new, extC_old, extC_new]
  have hb : ((bRow rot).map (extC rot ρ)).reverse = [ρ (dstDart ((0 : Fin (m + 1)))), ρ (srcDart ((0 : Fin (m + 1))))] := by
    simp [bRow]
  have hint : ((subInterior rot rows W).map fun p => p.2 (p.1.map (extC rot ρ))).prod =
      (∏ i, W i (ρ (srcDart i.succ)) (ρ (dstDart i.succ))) *
        (rows.map fun r => allEq (r.map ρ)).prod := by
    simp only [subInterior, List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn,
      List.map_map, Function.comp_def]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [eRow, ofBinary]
    · congr 1
      apply List.map_congr_left
      intro r _
      simp [vRow, Function.comp_def]
  simp only [hpair, implies_true, true_and, hb, hint, prod_allEq_rows hrows]
  by_cases hρ : ∀ d, ρ (rot d) = ρ d
  · simp only [hρ, implies_true, true_and, ↓reduceIte, mul_one]
  · simp only [hρ, false_and, ↓reduceIte, mul_zero, ite_self]

end SymPlGH.Hardness.Sorted.Writer
