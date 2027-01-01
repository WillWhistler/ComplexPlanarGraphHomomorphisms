module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteAdvance

/-!
# Exact original-palette site roster

The executable template roster reads each original coupon at its
specified index. In particular it reads the splitting resources
in decreasing remaining-arm order and retains their mark words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator NativeRailPiece
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

private theorem sumRows {X : Type} {m n : ℕ} (f : Fin m ⊕ Fin n → X) :
    List.ofFn (f ∘ finSumFinEquiv.symm) =
      List.ofFn (fun i => f (.inl i)) ++ List.ofFn (fun i => f (.inr i)) := by
  rw [List.ofFn_add]
  have first (i : Fin m) : finSumFinEquiv.symm (Fin.castLE (Nat.le_add_right m n) i) = Sum.inl i :=
    finSumFinEquiv_symm_apply_castAdd i
  simp only [Function.comp_apply,first,finSumFinEquiv_symm_apply_natAdd]

private theorem pair_rows {X : Type} {n : ℕ} (f : Fin n × Bool → X) :
    List.ofFn (f ∘ ((finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).symm.trans
      ((Equiv.refl (Fin n)).prodCongr finTwoEquiv))) =
      (List.ofFn fun i => [f (i,false),f (i,true)]).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  have read (j : Fin 2) :
      (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).symm
        (⟨i.val*2+j.val,(Nat.add_lt_add_left j.isLt _).trans_eq
          (by omega) |>.trans_le (Nat.mul_le_mul_right _ i.isLt)⟩) = (i,j) := by
    apply (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).symm_apply_eq.mpr
    apply Fin.ext
    rw [finProdFinEquiv_apply_val]
    change i.val*2+j.val = j.val+2*i.val
    omega
  simp only [Function.comp_apply,Equiv.trans_apply,read,Equiv.prodCongr_apply]
  rfl

private theorem ordered_rows {X : Type} {n : ℕ} (f : CheckerboardSiteCoupon n → X) :
    List.ofFn (f ∘ order n) =
      f (.inl 0) :: (List.ofFn fun i => [f (.inr (.inl (i,false))),f (.inr (.inl (i,true)))]).flatten ++
        [f (.inr (.inr 0))] := by
  let pair : Fin (n*2) ≃ Fin n × Bool := finProdFinEquiv.symm.trans
    ((Equiv.refl (Fin n)).prodCongr finTwoEquiv)
  let back : Fin (n*2+1) ≃ (Fin n × Bool) ⊕ Fin 1 := finSumFinEquiv.symm.trans
    (pair.sumCongr (Equiv.refl (Fin 1)))
  have start := sumRows (f ∘ ((Equiv.refl (Fin 1)).sumCongr back))
  change List.ofFn (f ∘ order n) =
    List.ofFn (fun i => f (.inl i)) ++ List.ofFn (fun i => f (.inr (back i))) at start
  have finish := sumRows ((fun x => f (.inr x)) ∘ (pair.sumCongr (Equiv.refl (Fin 1))))
  change List.ofFn (fun i => f (.inr (back i))) =
    List.ofFn (((fun x => f (.inr (.inl x))) : Fin n × Bool → X) ∘ pair) ++
      List.ofFn (fun i => f (.inr (.inr i))) at finish
  rw [start,finish,pair_rows]
  rfl

/-- After the root, the next split and head precede the shifted old tail.
This order also applies when each row contributes its full mark list. -/
theorem orderedSuffix_succ {X : Type} {n : ℕ} (f : CheckerboardSiteCoupon (n+1) → X) :
    (List.ofFn (f ∘ order (n+1))).tail =
      [f (.inr (.inl (0,false))),f (.inr (.inl (0,true)))] ++
        (List.ofFn ((Sum.elim (fun _ => f (.inl 0))
          (fun c => f (.inr (advanceCoupon c)))) ∘ order n)).tail := by
  rw [ordered_rows,ordered_rows]
  simp only [List.ofFn_succ,List.flatten_cons,Sum.elim_inr,advanceCoupon]
  rfl

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

private theorem step_roster (n : ℕ) :
    (D.siteCouponSchedule n).2.1.mapIdx (fun i pieces =>
      [checkerboardSiteCouponAt P pieces.1 (checkerboardLocalSplitAddresses side n i),
       checkerboardSiteCouponAt P pieces.2 (checkerboardLocalHeadAddresses side false n i)]) =
    List.ofFn fun i : Fin n =>
      [checkerboardSiteCouponAt P (readCoupon (D.splitAt (n-1-i.val)).gadget)
        (checkerboardLocalSplitAddresses side n i.val),
       checkerboardSiteCouponAt P (readCoupon D.head.gadget)
        (checkerboardLocalHeadAddresses side false n i.val)] := by
  rw [List.mapIdx_eq_ofFn]
  apply List.ext_getElem
  · simp [siteCouponSchedule]
  · intro i hi hj
    have bound : i < (D.siteCouponSchedule n).2.1.length := by
      simpa only [List.length_ofFn] using hi
    have valid : i < n := by simpa only [List.length_ofFn] using hj
    have read : (D.siteCouponSchedule n).2.1[i] =
        (readCoupon (D.splitAt (n-1-i)).gadget,readCoupon D.head.gadget) := by
      have raw : ((List.range n).reverse.map (fun k =>
          (readCoupon (D.splitAt k).gadget,readCoupon D.head.gadget)))[i]'
            (by simpa only [List.length_map,List.length_reverse,List.length_range] using valid) =
          (readCoupon (D.splitAt (n-1-i)).gadget,readCoupon D.head.gadget) := by
        rw [List.getElem_map,List.getElem_reverse,List.getElem_range,List.length_range]
      exact raw
    simp only [List.getElem_ofFn,List.get_eq_getElem,read]

/-- The actual placed atom names read the complete executable roster,
including every physical port row and mark word in writer order. -/
theorem rows_exact (n : ℕ) :
    (names D n).rows = checkerboardLocalSiteRoster P side n (D.siteCouponSchedule n) := by
  rw [NativeSeamRosterNames.rows]
  change List.ofFn ((names D n).literalTemplate ∘ order n) = _
  rw [ordered_rows,root_template,last_head_template,checkerboardLocalSiteRoster,step_roster D]
  simp only [siteCouponSchedule]
  simp_rw [split_template,head_template]
  rfl

/-- The deterministic numbered layout uses exactly the original
atoms of this marked checkerboard site. -/
theorem layout_exact (n : ℕ) :
    (names D n).layout = (checkerboardLocalSiteLayoutProgram D).run n := by
  rw [NativeSeamRosterNames.layout,templateRosterProgram_run,checkerboardLocalSiteLayoutProgram_run,
    rows_exact]
  rfl

end SymPlGH.Record.CheckerboardSiteCoupon
