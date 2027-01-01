module

public import SymPlGH.Decision.Branch.PrimDerived
public import SymPlGH.Decision.Branch.PrimCert
public import Mathlib.Data.List.GetD

/-!
# The finite choices of a certificate of Lemma 45.1

Lemma 45.1. `ShapeOK w l r` is the combinatorial part of the check of a
certificate `w` (`PrimCert`) at a sorted code with `l` rows and `r` columns: the class
lists and representatives are in range and consistent, the colour `0` of each shore lies
in the class `0` and represents it, the split lists are injective lists of label pairs
with `q = m n`, and the periods are as required. It is decided by `shapeB`
(`shapeB_iff`). Under it `toIn w h` is the record `PrimIn l r` of the choices, with base
colours `0`, whose class maps, representatives and split read the lists of `w`
(`toIn_lcl`, `toIn_row_symm`, …).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

/-- `∀ i < n, p i`. -/
def allLt (n : ℕ) (p : ℕ → Bool) : Bool := (List.range n).all p

/-- The bounded test `allLt n p` passes exactly when `p i` holds for every `i < n`. -/
theorem allLt_iff {n : ℕ} {p : ℕ → Bool} : allLt n p = true ↔ ∀ i < n, p i = true := by
  simp [allLt]

variable (w : PrimCert) (l r : ℕ)

/-- **The combinatorial part of the check.** -/
structure ShapeOK : Prop where
  hq : 0 < w.q
  hl : 0 < l
  hr : 0 < r
  lcLt : ∀ x < l, w.leftClass.getD x 0 < w.q
  rcLt : ∀ y < r, w.rightClass.getD y 0 < w.q
  lrLt : ∀ i < w.q, w.leftRep.getD i 0 < l
  rrLt : ∀ j < w.q, w.rightRep.getD j 0 < r
  lrCls : ∀ i < w.q, w.leftClass.getD (w.leftRep.getD i 0) 0 = i
  rrCls : ∀ j < w.q, w.rightClass.getD (w.rightRep.getD j 0) 0 = j
  l0 : w.leftClass.getD 0 0 = 0
  r0 : w.rightClass.getD 0 0 = 0
  lr0 : w.leftRep.getD 0 0 = 0
  rr0 : w.rightRep.getD 0 0 = 0
  rsLen : w.rowSplit.length = w.q
  csLen : w.colSplit.length = w.q
  rsLt : ∀ i < w.q, (w.rowSplit.getD i (0, 0)).1 < w.m ∧ (w.rowSplit.getD i (0, 0)).2 < w.n
  csLt : ∀ j < w.q, (w.colSplit.getD j (0, 0)).1 < w.m ∧ (w.colSplit.getD j (0, 0)).2 < w.n
  rsInj : ∀ i < w.q, ∀ i' < w.q, w.rowSplit.getD i (0, 0) = w.rowSplit.getD i' (0, 0) → i = i'
  csInj : ∀ j < w.q, ∀ j' < w.q, w.colSplit.getD j (0, 0) = w.colSplit.getD j' (0, 0) → j = j'
  qmn : w.q = w.m * w.n
  oddm : w.m % 2 = 1
  oddP : w.oddPeriod % 2 = 1
  wide : 1 < w.oddPeriod
  perPos : 0 < w.period
  perDvd : w.period ∣ w.oddPeriod * 2 ^ w.t

/-- **The combinatorial check.** -/
def shapeB : Bool :=
  decide (0 < w.q) && decide (0 < l) && decide (0 < r) &&
  allLt l (fun x => decide (w.leftClass.getD x 0 < w.q)) &&
  allLt r (fun y => decide (w.rightClass.getD y 0 < w.q)) &&
  allLt w.q (fun i => decide (w.leftRep.getD i 0 < l)) &&
  allLt w.q (fun j => decide (w.rightRep.getD j 0 < r)) &&
  allLt w.q (fun i => decide (w.leftClass.getD (w.leftRep.getD i 0) 0 = i)) &&
  allLt w.q (fun j => decide (w.rightClass.getD (w.rightRep.getD j 0) 0 = j)) &&
  decide (w.leftClass.getD 0 0 = 0) && decide (w.rightClass.getD 0 0 = 0) &&
  decide (w.leftRep.getD 0 0 = 0) && decide (w.rightRep.getD 0 0 = 0) &&
  decide (w.rowSplit.length = w.q) && decide (w.colSplit.length = w.q) &&
  allLt w.q (fun i => decide ((w.rowSplit.getD i (0, 0)).1 < w.m) &&
    decide ((w.rowSplit.getD i (0, 0)).2 < w.n)) &&
  allLt w.q (fun j => decide ((w.colSplit.getD j (0, 0)).1 < w.m) &&
    decide ((w.colSplit.getD j (0, 0)).2 < w.n)) &&
  allLt w.q (fun i => allLt w.q (fun i' =>
    !decide (w.rowSplit.getD i (0, 0) = w.rowSplit.getD i' (0, 0)) || decide (i = i'))) &&
  allLt w.q (fun j => allLt w.q (fun j' =>
    !decide (w.colSplit.getD j (0, 0) = w.colSplit.getD j' (0, 0)) || decide (j = j'))) &&
  decide (w.q = w.m * w.n) && decide (w.m % 2 = 1) && decide (w.oddPeriod % 2 = 1) &&
  decide (1 < w.oddPeriod) && decide (0 < w.period) &&
  decide (w.period ∣ w.oddPeriod * 2 ^ w.t)

/-- The Boolean shape check of a certificate passes exactly when its finite choices are consistent
    (`ShapeOK`). -/
theorem shapeB_iff : shapeB w l r = true ↔ ShapeOK w l r := by
  simp only [shapeB, Bool.and_eq_true, decide_eq_true_eq, allLt_iff, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
      h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      fun i hi => h16 i hi, fun j hj => h17 j hj,
      fun i hi i' hi' e => (h18 i hi i' hi').resolve_left (not_not.2 e),
      fun j hj j' hj' e => (h19 j hj j' hj').resolve_left (not_not.2 e), h20, h21, h22, h23, h24, h25⟩
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.hq, h.hl⟩, h.hr⟩, h.lcLt⟩, h.rcLt⟩, h.lrLt⟩, h.rrLt⟩, h.lrCls⟩,
      h.rrCls⟩, h.l0⟩, h.r0⟩, h.lr0⟩, h.rr0⟩, h.rsLen⟩, h.csLen⟩, h.rsLt⟩, h.csLt⟩, ?_⟩, ?_⟩,
      h.qmn⟩, h.oddm⟩, h.oddP⟩, h.wide⟩, h.perPos⟩, h.perDvd⟩
    · intro i hi i' hi'
      by_cases e : w.rowSplit.getD i (0, 0) = w.rowSplit.getD i' (0, 0)
      · exact .inr (h.rsInj i hi i' hi' e)
      · exact .inl e
    · intro j hj j' hj'
      by_cases e : w.colSplit.getD j (0, 0) = w.colSplit.getD j' (0, 0)
      · exact .inr (h.csInj j hj j' hj' e)
      · exact .inl e

variable {w l r}

/-- The split read from a list of label pairs. -/
noncomputable def splitEquiv (L : List (ℕ × ℕ)) (q m n : ℕ) (hlt : ∀ i < q, (L.getD i (0, 0)).1 < m ∧ (L.getD i (0, 0)).2 < n)
    (hinj : ∀ i < q, ∀ i' < q, L.getD i (0, 0) = L.getD i' (0, 0) → i = i') (hqmn : q = m * n) :
    Fin q ≃ Fin m × Fin n :=
  Equiv.ofBijective (fun i => (⟨(L.getD i (0, 0)).1, (hlt i i.isLt).1⟩, ⟨(L.getD i (0, 0)).2, (hlt i i.isLt).2⟩))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i i' e => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at e
      exact Fin.ext (hinj i i.isLt i' i'.isLt (Prod.ext e.1 e.2)), by simp [hqmn]⟩)

/-- The inverse of the split equivalence sends a pair `(a, u)` to the index of `(a, u)` in the list
    `L`. -/
theorem splitEquiv_symm_val (L : List (ℕ × ℕ)) (q m n : ℕ) hlt hinj hqmn (hlen : L.length = q)
    (a : Fin m) (u : Fin n) :
    ((splitEquiv L q m n hlt hinj hqmn).symm (a, u)).val = L.idxOf (a.val, u.val) := by
  set i := (splitEquiv L q m n hlt hinj hqmn).symm (a, u)
  have hi : splitEquiv L q m n hlt hinj hqmn i = (a, u) := Equiv.apply_symm_apply _ _
  have hget : L.getD i (0, 0) = (a.val, u.val) := by
    simp only [splitEquiv, Equiv.ofBijective_apply, Prod.mk.injEq] at hi
    exact Prod.ext (congrArg Fin.val hi.1) (congrArg Fin.val hi.2)
  have hmem : (a.val, u.val) ∈ L := by
    rw [← hget, List.getD_eq_getElem _ _ (by rw [hlen]; exact i.isLt)]
    exact List.getElem_mem _
  have hlt' : L.idxOf (a.val, u.val) < L.length := List.idxOf_lt_length_of_mem hmem
  have hget' : L.getD (L.idxOf (a.val, u.val)) (0, 0) = (a.val, u.val) := by
    rw [List.getD_eq_getElem _ _ hlt']
    exact List.getElem_idxOf hlt'
  exact (hinj _ (hlen ▸ hlt') _ i.isLt (hget'.trans hget.symm)).symm

/-- **The finite choices of a certificate.** -/
noncomputable def toIn (h : ShapeOK w l r) : PrimIn l r where
  q := w.q
  m := w.m
  n := w.n
  q_pos := h.hq
  lcl x := ⟨w.leftClass.getD x 0, h.lcLt x x.isLt⟩
  rcl y := ⟨w.rightClass.getD y 0, h.rcLt y y.isLt⟩
  lrep i := ⟨w.leftRep.getD i 0, h.lrLt i i.isLt⟩
  rrep j := ⟨w.rightRep.getD j 0, h.rrLt j j.isLt⟩
  x₀ := ⟨0, h.hl⟩
  y₀ := ⟨0, h.hr⟩
  row := splitEquiv w.rowSplit w.q w.m w.n h.rsLt h.rsInj h.qmn
  col := splitEquiv w.colSplit w.q w.m w.n h.csLt h.csInj h.qmn
  oddPeriod := w.oddPeriod
  t := w.t
  period := w.period
  coupon := w.couponExponent

/-- The row with odd index `a` and two-power index `u` is the position of `(a, u)` in the row split
    of the certificate. -/
theorem toIn_row_symm (h : ShapeOK w l r) (a : Fin (toIn h).m) (u : Fin (toIn h).n) :
    ((toIn h).row.symm (a, u)).val = w.rowSplit.idxOf (a.val, u.val) :=
  splitEquiv_symm_val _ _ _ _ h.rsLt h.rsInj h.qmn h.rsLen a u

/-- The column with odd index `a` and two-power index `u` is the position of `(a, u)` in the column
    split of the certificate. -/
theorem toIn_col_symm (h : ShapeOK w l r) (a : Fin (toIn h).m) (u : Fin (toIn h).n) :
    ((toIn h).col.symm (a, u)).val = w.colSplit.idxOf (a.val, u.val) :=
  splitEquiv_symm_val _ _ _ _ h.csLt h.csInj h.qmn h.csLen a u

end SymPlGH.Decision.Branch
