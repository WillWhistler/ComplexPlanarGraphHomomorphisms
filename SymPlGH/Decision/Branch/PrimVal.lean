module

public import SymPlGH.Decision.Branch.PrimCode
public import SymPlGH.Decision.Branch.Tests

/-!
# Values of the numbers of a certificate

Lemma 45.1. At described numbers `L` of a code `c` whose entries are the
numbers `Bv` of a zero-free `l × r` table (`EntryVals`), the fractions of
`PrimCode` have the values of the dephased data of `PrimDerived` at the finite choices
`toIn h` of a certificate passing the combinatorial check (`val_coreN`, `val_oddTabN`,
`val_momN`, …), and they have nonzero denominators. The exact tests read these values
(`zB_iff`, `eqB_iff`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest

variable {c : SheetCode} {w : PrimCert} {l r : ℕ} {L : List ℝ}

/-- The entries of `c` at `L` are the numbers `Bv`, all nonzero. -/
structure EntryVals (c : SheetCode) (L : List ℝ) (Bv : Fin l → Fin r → ℂ) : Prop where
  rows : c.rows = l
  cols : c.cols = r
  good : ∀ x : Fin l, ∀ y : Fin r, NumC.Good (envOf L) (c.entry x y)
  val : ∀ x : Fin l, ∀ y : Fin r, NumC.val (envOf L) (c.entry x y) = Bv x y
  nz : ∀ x y, Bv x y ≠ 0

/-- For a well-defined described number, the zero test passes exactly when its value is zero. -/
theorem zB_iff (hL : List.Forall₂ Describes c.vars L) {a : NumC} (ha : NumC.Good (envOf L) a) :
    zB c a = true ↔ NumC.val (envOf L) a = 0 := by
  rw [zB, Spec.decideAt_iff hL, holds_zeroAtoms_val _ ha]

/-- For two well-defined described numbers, the equality test passes exactly when their values are
    equal. -/
theorem eqB_iff (hL : List.Forall₂ Describes c.vars L) {a b : NumC} (ha : NumC.Good (envOf L) a)
    (hb : NumC.Good (envOf L) b) : eqB c a b = true ↔ NumC.val (envOf L) a = NumC.val (envOf L) b := by
  rw [eqB, Spec.decideAt_iff hL, holds_eqAtoms _ ha hb]

variable {Bv : Fin l → Fin r → ℂ} (E : EntryVals c L Bv) (h : ShapeOK w l r)
include E h

omit E h in
/-- The inverse of a well-defined described number of nonzero value is well defined. -/
theorem good_inv_of {a : NumC} (_ga : NumC.Good (envOf L) a) (hv : NumC.val (envOf L) a ≠ 0) :
    NumC.Good (envOf L) (NumC.inv a) := NumC.good_inv _ hv

omit h in
/-- Every entry of the code is well defined and has the value of the corresponding entry of the
    table. -/
theorem good_val_entry (x : Fin l) (y : Fin r) :
    NumC.Good (envOf L) (c.entry x y) ∧ NumC.val (envOf L) (c.entry x y) = Bv x y :=
  ⟨E.good x y, E.val x y⟩

/-- The number `kapN c` is well defined at the described numbers and its value is the scalar `kap`
    of the certificate. -/
theorem val_kapN : NumC.Good (envOf L) (kapN c) ∧ NumC.val (envOf L) (kapN c) = (toIn h).kap Bv :=
  good_val_entry E ⟨0, h.hl⟩ ⟨0, h.hr⟩

/-- The described row multiplier is well defined and has the value of the row multiplier of the
    dephased data. -/
theorem val_xiN (x : Fin l) :
    NumC.Good (envOf L) (xiN c x) ∧ NumC.val (envOf L) (xiN c x) = (toIn h).xi Bv x := by
  obtain ⟨g0, v0⟩ := val_kapN E h
  obtain ⟨g1, v1⟩ := good_val_entry E x ⟨0, h.hr⟩
  have hk : NumC.val (envOf L) (kapN c) ≠ 0 := by rw [v0]; exact E.nz _ _
  refine ⟨NumC.good_mul _ g1 (NumC.good_inv _ hk), ?_⟩
  rw [xiN, NumC.val_mul, NumC.val_inv, v1, v0, PrimIn.xi, div_eq_mul_inv]
  rfl

/-- The described column multiplier is well defined and has the value of the column multiplier of
    the dephased data. -/
theorem val_etaN (y : Fin r) :
    NumC.Good (envOf L) (etaN c y) ∧ NumC.val (envOf L) (etaN c y) = (toIn h).eta Bv y := by
  obtain ⟨g0, v0⟩ := val_kapN E h
  obtain ⟨g1, v1⟩ := good_val_entry E ⟨0, h.hl⟩ y
  have hk : NumC.val (envOf L) (kapN c) ≠ 0 := by rw [v0]; exact E.nz _ _
  refine ⟨NumC.good_mul _ g1 (NumC.good_inv _ hk), ?_⟩
  rw [etaN, NumC.val_mul, NumC.val_inv, v1, v0, PrimIn.eta, div_eq_mul_inv]
  rfl

/-- The described core entry is well defined and has the value of the core entry of the dephased
    data. -/
theorem val_coreN (i j : Fin (toIn h).q) :
    NumC.Good (envOf L) (coreN c w i j) ∧ NumC.val (envOf L) (coreN c w i j) = (toIn h).core Bv i j := by
  obtain ⟨g0, v0⟩ := val_kapN E h
  obtain ⟨g1, v1⟩ := good_val_entry E ((toIn h).lrep i) ((toIn h).rrep j)
  obtain ⟨g2, v2⟩ := good_val_entry E ((toIn h).lrep i) ⟨0, h.hr⟩
  obtain ⟨g3, v3⟩ := good_val_entry E ⟨0, h.hl⟩ ((toIn h).rrep j)
  have hd : NumC.val (envOf L) (NumC.mul (c.entry (w.leftRep.getD i 0) 0)
      (c.entry 0 (w.rightRep.getD j 0))) ≠ 0 := by
    rw [NumC.val_mul]
    exact mul_ne_zero (by exact v2 ▸ E.nz _ _) (by exact v3 ▸ E.nz _ _)
  refine ⟨NumC.good_mul _ (NumC.good_mul _ g1 g0) (NumC.good_inv _ hd), ?_⟩
  rw [coreN, NumC.val_mul, NumC.val_mul, NumC.val_inv, NumC.val_mul]
  change NumC.val (envOf L) (c.entry ((toIn h).lrep i) ((toIn h).rrep j)) * _ *
    (NumC.val (envOf L) (c.entry ((toIn h).lrep i) (⟨0, h.hr⟩ : Fin r)) *
      NumC.val (envOf L) (c.entry (⟨0, h.hl⟩ : Fin l) ((toIn h).rrep j)))⁻¹ = _
  rw [v1, v2, v3, v0, PrimIn.core, div_eq_mul_inv]
  rfl

/-- The described odd table entry is well defined and has the value of the odd table entry of the
    dephased data. -/
theorem val_oddTabN (a b : Fin (toIn h).m) :
    NumC.Good (envOf L) (oddTabN c w a b) ∧ NumC.val (envOf L) (oddTabN c w a b) = (toIn h).oddTab Bv a b := by
  have e1 : spN w false a 0 = ((toIn h).row.symm (a, (toIn h).u₀)).val := by
    show w.rowSplit.idxOf (a.val, ((toIn h).u₀).val) = _
    exact (toIn_row_symm h a (toIn h).u₀).symm
  have e2 : spN w true b 0 = ((toIn h).col.symm (b, (toIn h).u₀)).val := by
    show w.colSplit.idxOf (b.val, ((toIn h).u₀).val) = _
    exact (toIn_col_symm h b (toIn h).u₀).symm
  obtain ⟨g, v⟩ := val_coreN E h ((toIn h).row.symm (a, (toIn h).u₀)) ((toIn h).col.symm (b, (toIn h).u₀))
  have ho : oddTabN c w a b = NumC.npow (coreN c w ((toIn h).row.symm (a, (toIn h).u₀)).val
      ((toIn h).col.symm (b, (toIn h).u₀)).val) (eoN w) := by
    rw [oddTabN, e1, e2]
  rw [ho]
  refine ⟨NumC.good_npow _ g _, ?_⟩
  rw [NumC.val_npow, v]
  rfl

/-- The described two-power table entry is well defined and has the value of the two-power table
    entry of the dephased data. -/
theorem val_twoTabN (u v : Fin (toIn h).n) :
    NumC.Good (envOf L) (twoTabN c w u v) ∧ NumC.val (envOf L) (twoTabN c w u v) = (toIn h).twoTab Bv u v := by
  have e1 : spN w false 0 u = ((toIn h).row.symm ((toIn h).a₀, u)).val := by
    show w.rowSplit.idxOf (((toIn h).a₀).val, u.val) = _
    exact (toIn_row_symm h (toIn h).a₀ u).symm
  have e2 : spN w true 0 v = ((toIn h).col.symm ((toIn h).a₀, v)).val := by
    show w.colSplit.idxOf (((toIn h).a₀).val, v.val) = _
    exact (toIn_col_symm h (toIn h).a₀ v).symm
  obtain ⟨g, v'⟩ := val_coreN E h ((toIn h).row.symm ((toIn h).a₀, u)) ((toIn h).col.symm ((toIn h).a₀, v))
  have ho : twoTabN c w u v = NumC.npow (coreN c w ((toIn h).row.symm ((toIn h).a₀, u)).val
      ((toIn h).col.symm ((toIn h).a₀, v)).val) (e2N w) := by
    rw [twoTabN, e1, e2]
  rw [ho]
  refine ⟨NumC.good_npow _ g _, ?_⟩
  rw [NumC.val_npow, v']
  rfl

/-- The described moment is well defined and has the value of the moment of the dephased data. -/
theorem val_momN (side : Bool) (s : ℕ) (i : Fin (toIn h).q) :
    NumC.Good (envOf L) (momN c w side s i) ∧ NumC.val (envOf L) (momN c w side s i) =
      (toIn h).mom Bv side s i := by
  cases side
  · have hg : ∀ a ∈ ((List.range c.rows).filter fun x => w.leftClass.getD x 0 == i).map
        (fun x => NumC.npow (xiN c x) s), NumC.Good (envOf L) a := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      have hx' := List.mem_range.1 (List.mem_filter.1 hx).1
      rw [E.rows] at hx'
      exact NumC.good_npow _ (val_xiN E h ⟨x, hx'⟩).1 _
    obtain ⟨g, v⟩ := sumC_spec (envOf L) _ hg
    refine ⟨g, ?_⟩
    simp only [momN, Bool.false_eq_true, ↓reduceIte] at v ⊢
    rw [v, List.map_map, sum_filter_range, E.rows, PrimIn.mom]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Function.comp_apply, NumC.val_npow, (val_xiN E h x).2, beq_iff_eq]
    congr 1
    exact propext ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
  · have hg : ∀ a ∈ ((List.range c.cols).filter fun y => w.rightClass.getD y 0 == i).map
        (fun y => NumC.npow (etaN c y) s), NumC.Good (envOf L) a := by
      intro a ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      have hy' := List.mem_range.1 (List.mem_filter.1 hy).1
      rw [E.cols] at hy'
      exact NumC.good_npow _ (val_etaN E h ⟨y, hy'⟩).1 _
    obtain ⟨g, v⟩ := sumC_spec (envOf L) _ hg
    refine ⟨g, ?_⟩
    simp only [momN, ↓reduceIte] at v ⊢
    rw [v, List.map_map, sum_filter_range, E.cols, PrimIn.mom]
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Function.comp_apply, NumC.val_npow, (val_etaN E h y).2, beq_iff_eq]
    congr 1
    exact propext ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩

end SymPlGH.Decision.Branch
