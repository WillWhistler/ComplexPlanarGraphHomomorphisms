module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryInducedPalette
public import SymPlGH.Problem.PackedRootedPendants
public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroGauge

/-!
# One source attachment for a packed projected word

Each nonempty slot carries one source label. A blank slot uses a
grade-zero two-path attachment with empty marks. Its known scalar
keeps the private vertex and edge numberings uniform across a menu.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open PlanarHom SymPlGH.TwoSorted.ProductPendant
open scoped BigOperators Classical

noncomputable section

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- The grade of an optional mark slot, zero when empty. -/
def slotGrade (side : Bool) (slot : Option (ShoreMark P side)) : ℕ :=
  (slot.map (R.shoreGrade side)).getD 0

/-- A blank slot has full-period degree on all four vertices. -/
def slotCode (side : Bool) (slot : Option (ShoreMark P side)) :
    RootedBipartiteMacro 1 2 (2 * D.period.twoPeriod * D.period.power) :=
  (TwoPrimaryPendant.markCode D.period (slotGrade (R := R) side slot)).repeatEdges D.period.power

/-- The marked rooted macro of an optional mark slot. -/
def slotMacro (side : Bool) (slot : Option (ShoreMark P side)) : MarkedRootedMacro R side 1 2 where
  code := ⟨_,D.slotCode side slot⟩
  rootMarks := []
  sameMarks _ := (slot.map (List.replicate D.period.power)).getD []
  oppositeMarks _ := []
  plane := RootedBipartiteMacro.repeatEdges_plane _ _ _
    (TwoPrimaryPendant.markCode_plane D.period (slotGrade (R := R) side slot) side)
  sameLegal i := by
    cases slot with
    | some mark => exact (D.markedPendant side mark).sameLegal i
    | none =>
      have number : i = 0 := Subsingleton.elim _ _
      subst i
      unfold slotCode
      rw [RootedBipartiteMacro.repeatEdges_degree]
      have degree :=
        (TwoPrimaryPendant.markClone_fullPeriod D.period 0 side).of_dvd (D.orderDivides side)
      simpa only [slotGrade,Option.map_none,Option.getD_none,Nat.mul_zero,
        EffectiveProduct.markGrade,List.map_nil,List.sum_nil,Nat.ModEq] using degree.symm
  oppositeLegal i := by
    change 0 = (VariableRootedBipartiteMacro.oriented ⟨_,D.slotCode side slot⟩ side).degree
      (.inr (.inr i)) % R.shoreOrder (!side)
    unfold slotCode
    rw [RootedBipartiteMacro.repeatEdges_degree]
    exact (Nat.mod_eq_zero_of_dvd ((D.orderDivides (!side)).trans
      (TwoPrimaryPendant.midpoint_fullPeriod D.period (slotGrade (R := R) side slot) side i))).symm

private theorem slot_degree (side : Bool) (slot : Option (ShoreMark P side)) :
    ((D.slotMacro side slot).code.oriented side).degree (.inl PUnit.unit) =
      D.period.power * (1 + TwoPrimaryPendant.front D.period.twoPeriod (slotGrade (R := R) side slot)) := by
  change (VariableRootedBipartiteMacro.oriented ⟨_,D.slotCode side slot⟩ side).degree
    (.inl PUnit.unit) = _
  unfold slotCode
  rw [RootedBipartiteMacro.repeatEdges_degree, TwoPrimaryPendant.markCode_degree]
  rfl

/-- The numbered weight of a marked rooted macro is its private weight. -/
theorem numberedWeight_eq {side : Bool} {same opposite : ℕ} (M : MarkedRootedMacro R side same opposite) :
    numberedMacroWeight M = M.privateWeight := by
  funext site colour
  obtain ⟨state,rfl⟩ := finSumFinEquiv.surjective colour
  have read : (numberedColour q side).symm (finSumFinEquiv state) =
      if side then state.swap else state := by
    cases side
    · exact finSumFinEquiv.symm_apply_apply state
    · change (Equiv.sumComm _ _).symm
        (finSumFinEquiv.symm (finSumFinEquiv state)) = state.swap
      rw [Equiv.symm_apply_apply]
      rfl
  unfold numberedMacroWeight MarkedRootedMacro.privateWeight
  rw [read]
  rcases side <;> rcases site <;> rcases state <;>
    simp only [supportedShoreWord,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] <;> rfl

variable {width : ℕ}

/-- Place the same-shore clone and the two junctions of every slot. -/
def packedMacro (side : Bool) (slots : Fin width → Option (ShoreMark P side)) :
    MarkedRootedMacro R side width (width*2) where
  code := ⟨_,packed (fun i => D.slotCode side (slots i))⟩
  rootMarks := []
  sameMarks i := (D.slotMacro side (slots i)).sameMarks 0
  oppositeMarks _ := []
  plane := packed_planar _ side (fun i => (D.slotMacro side (slots i)).plane)
  sameLegal i := by
    change _ = (packedGraph (fun j => D.slotCode side (slots j)) side).degree
      (.inr (privateNumbering ⟨i,.inl 0⟩)) % R.shoreOrder side
    rw [packed_degree_private]
    exact (D.slotMacro side (slots i)).sameLegal 0
  oppositeLegal i := by
    obtain ⟨⟨j,a⟩,rfl⟩ := finProdFinEquiv.surjective i
    change _ = (packedGraph (fun j => D.slotCode side (slots j)) side).degree
      (.inr (privateNumbering ⟨j,.inr a⟩)) % R.shoreOrder (!side)
    rw [packed_degree_private]
    exact (D.slotMacro side (slots j)).oppositeLegal a

/-- If the slot grades sum to the degree modulo the projected order, the packed macro is legal at
    the period power times the degree. -/
theorem packedMacro_legalAt (side : Bool) (slots : Fin width → Option (ShoreMark P side)) (degree : ℕ)
    (legal : (∑ i, slotGrade (R := R) side (slots i)) ≡ degree [MOD D.projectedOrder side]) :
    (D.packedMacro side slots).LegalAt (D.period.power * degree) := by
  unfold MarkedRootedMacro.LegalAt
  change 0 = (D.period.power * degree +
    (packedGraph (fun i => D.slotCode side (slots i)) side).degree (.inl PUnit.unit)) % R.shoreOrder side
  rw [packed_degree_root]
  change 0 = (D.period.power * degree + ∑ i,
    ((D.slotMacro side (slots i)).code.oriented side).degree (.inl PUnit.unit)) % R.shoreOrder side
  simp only [D.slot_degree, ← Finset.mul_sum, ← Nat.mul_add]
  let grades := List.ofFn (fun i => slotGrade (R := R) side (slots i))
  have corrected := TwoPrimaryPendant.neutralRoot_after_lift D.period grades (D.orderDivides side)
    (by simpa only [grades,List.sum_ofFn] using legal)
  apply Eq.symm
  apply Nat.mod_eq_zero_of_dvd
  simpa only [grades,List.map_ofFn,List.sum_ofFn,Function.comp_def] using corrected

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift
