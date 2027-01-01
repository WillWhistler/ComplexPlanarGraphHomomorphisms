module

public import SymPlGH.Problem.Field.FieldReaderCycleTags
public import SymPlGH.Problem.WeightedFieldCurrent

/-!
# Exact read of the placed mixed field cycle

The pins fix the left outputs and the right control. The only
summation is over the private right colour, which carries the
literal field index.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open scoped Classical Matrix BigOperators

variable {q period : ℕ} {P : Presentation q q} (R : ResiduePalette P)

/-- The pins of the reader cycle. -/
def pins (y x z : Fin q) : Fin 3 → Fin q ⊕ Fin q := ![.inl x,.inr y,.inl z]

private theorem twoPins_iff {A : Type*} (s : Fin 2 → A) (a b : A) :
    s 0 = a ∧ s 1 = b ↔ s = ![a,b] := by
  constructor
  · rintro ⟨first,last⟩
    funext i
    fin_cases i
    · exact first
    · exact last
  · rintro rfl
    exact ⟨rfl,rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The charged reader in the original coefficient field. Each of
the four exponents is the actual number of edge occurrences. -/
theorem taggedGadget_tensor (a b : Fin period) (positive : 0 < period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (mark : Fin P.rightFields.length)
    (grade : fieldDegree a b % period ≡ R.right_grade mark [MOD R.rightOrder])
    (y x z : Fin q) :
    let G := (taggedGadget R a b positive mark grade).toLocal leftDivides rightDivides
    G.tensor (pins y x z) =
      fieldCycleTable
        (fun i j => P.block i j ^ (period + a.val))
        (fun i j => P.block i j ^ (period + b.val))
        (fun i j => P.block i j ^ (period - a.val))
        (fun i j => P.block i j ^ (period - b.val))
        (P.rightFields.get mark) y x z := by
  let G := (taggedGadget R a b positive mark grade).toLocal leftDivides rightDivides
  have typed (i : Fin 3) : shoreSide (pins y x z i) = word i := by fin_cases i <;> rfl
  have matchType (i : Fin 3) : shoreSide (pins y x z i) = shoreSide (G.ports i) := by
    rw [typed,G.typed]
  have leftPin : boundaryLeftPin G.ports (pins y x z) = ![some x,some z] := by
    funext v
    change Fin 2 at v
    fin_cases v
    · change (portState G.ports (pins y x z) (G.ports 0)).bind leftState = some x
      rw [portState_atPort]
      rfl
    · change (portState G.ports (pins y x z) (G.ports 2)).bind leftState = some z
      rw [portState_atPort]
      rfl
  have rightPin : boundaryRightPin G.ports (pins y x z) = ![none,some y] := by
    funext v
    change Fin 2 at v
    fin_cases v
    · apply (boundaryRightPin_eq_none_iff _ _ matchType _).2
      rintro ⟨i,h⟩
      fin_cases i
      · exact Sum.inl_ne_inr h
      · exact (by decide : (1 : Fin 2) ≠ 0) (Sum.inr.inj h)
      · exact Sum.inl_ne_inr h
    · change (portState G.ports (pins y x z) (G.ports 1)).bind rightState = some y
      rw [portState_atPort]
      rfl
  have rightMarks (v : Fin 2) : G.input.rightMarks v = if v = 0 then [mark] else [] :=
    taggedGadget_rightMarks R a b positive mark grade v
  let L (v : Fin 2) := pinnedMarkWeight P.leftFields.get [] ((![some x,some z] :
    Fin 2 → Option (Fin q)) v)
  let W (v : Fin 2) := pinnedMarkWeight P.rightFields.get (if v = 0 then [mark] else [])
    ((![none,some y] : Fin 2 → Option (Fin q)) v)
  change G.tensor (pins y x z) = _
  rw [G.tensor_eq_boundaryPins _ typed, leftPin, rightPin]
  unfold FieldedInput.pinnedValue
  have leftWeight :
      (fun v => pinnedMarkWeight P.leftFields.get (G.input.leftMarks v)
        ((![some x,some z] : Fin 2 → Option (Fin q)) v)) = L := rfl
  have rightWeight :
      (fun v => pinnedMarkWeight P.rightFields.get (G.input.rightMarks v)
        ((![none,some y] : Fin 2 → Option (Fin q)) v)) = W := by
    funext v
    rw [rightMarks v]
  rw [leftWeight, rightWeight]
  change weightedEdgeTableValue (bundlePlane a b).val (Classical.choose (bundlePlane a b).property)
    (fun _ => P.block) L W = _
  refine (weightedEdgeTableValue_replicateEdgeOccurrences frame (bundleCopies a b) P.block L W).trans ?_
  have leftProduct (s : Fin 2 → Fin q) : (∏ v, L v (s v)) =
      if s = ![x,z] then (1 : P.field.K) else 0 := by
    rw [Fin.prod_univ_two]
    by_cases ha : s 0 = x <;> by_cases hb : s 1 = z <;>
      simp [L,pinnedMarkWeight,← twoPins_iff,ha,hb]
  have rightProduct (t : Fin 2 → Fin q) : (∏ v, W v (t v)) =
      if t 1 = y then P.rightFields.get mark (t 0) else (0 : P.field.K) := by
    rw [Fin.prod_univ_two]
    by_cases h : t 1 = y <;> simp [W,pinnedMarkWeight,h]
  let edge (s t : Fin 2 → Fin q) :=
    ∏ e : Fin code.edges.length,
      P.block (s ⟨(code.edges.get e).1,(code_valid e).1⟩)
        (t ⟨(code.edges.get e).2,(code_valid e).2⟩) ^ bundleCopies a b e
  change (∑ s : Fin 2 → Fin q, ∑ t : Fin 2 → Fin q,
    edge s t * (∏ v, L v (s v)) * (∏ v, W v (t v))) = _
  simp_rw [leftProduct,rightProduct]
  rw [Finset.sum_eq_single (![x,z] : Fin 2 → Fin q)]
  · simp only [ite_true,mul_one,mul_ite,mul_zero]
    rw [← (piFinTwoEquiv (fun _ : Fin 2 => Fin q)).symm.sum_comp,Fintype.sum_prod_type]
    have equivalent (p : Fin q × Fin q) : (piFinTwoEquiv (fun _ : Fin 2 => Fin q)).symm p =
        ![p.1,p.2] := rfl
    simp_rw [equivalent]
    change (∑ k : Fin q, ∑ w : Fin q, if w = y then edge ![x,z] ![k,w] *
      P.rightFields.get mark k else 0) = _
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [fieldCycleTable, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp [edge,code,bundleCopies,Fin.prod_univ_succ]
    ring
  · intro s _ different
    simp [different]
  · simp

end SymPlGH.TwoSorted.FieldReaderCycle
