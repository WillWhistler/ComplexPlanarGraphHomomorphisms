module

public import SymPlGH.Decision.Branch.PrimCands
public import SymPlGH.Decision.Branch.PrimComplete

/-!
# The certificate of Lemma 45.1 read from finite choices

Lemma 45.1 with the bounds of Theorem 45.2. The period of the certificate is
`N = Spec.tExp c`, split as `N = 2^ν o` with `o` odd (`nuN`, `oddN`); its odd period is `3 o`
and its two-power exponent is `ν`. From classes, representatives and a split of the classes,
`primWitT` is the certificate, with given tables describing the outcome (`primWit` with empty
tables); it passes the combinatorial check (`shapeOK_primWitT`), its choices are the given ones
(`toIn_primWitT`), and it is a candidate (`primWitT_mem`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run

/-! ### The period -/

/-- The exponent of two in `N = Spec.tExp c`. -/
def nuN (c : SheetCode) : ℕ := (Spec.tExp c).factorization 2

/-- The odd part of `N = Spec.tExp c`. -/
def oddN (c : SheetCode) : ℕ := Spec.tExp c / 2 ^ nuN c

/-- The bounded period of a code is positive. -/
theorem tExp_pos (c : SheetCode) : 0 < Spec.tExp c := SymPlGH.Decision.Arithmetic.torsionExp_pos _

/-- The bounded period of a code is the product of its two-power part `2^(nuN c)` and its odd part
    `oddN c`. -/
theorem two_pow_mul_oddN (c : SheetCode) : 2 ^ nuN c * oddN c = Spec.tExp c :=
  Nat.ordProj_mul_ordCompl_eq_self _ _

/-- The odd part of the bounded period of a code is odd. -/
theorem odd_oddN (c : SheetCode) : Odd (oddN c) := by
  have h := Nat.coprime_ordCompl Nat.prime_two (tExp_pos c).ne'
  exact Nat.coprime_two_left.1 h

/-- The odd part of the bounded period of a code is positive. -/
theorem oddN_pos (c : SheetCode) : 0 < oddN c := (odd_oddN c).pos

/-- The odd part of the period read from a code is at most the period bound `tExp c`. -/
theorem oddN_le (c : SheetCode) : oddN c ≤ Spec.tExp c := Nat.div_le_self _ _

/-- The exponent `nuN c` is at most the period bound `tExp c`. -/
theorem nuN_le (c : SheetCode) : nuN c ≤ Spec.tExp c := by
  have h1 : nuN c < 2 ^ nuN c := Nat.lt_two_pow_self
  have h2 : 2 ^ nuN c ≤ Spec.tExp c := by
    rw [← two_pow_mul_oddN c]; exact Nat.le_mul_of_pos_right _ (oddN_pos c)
  omega

/-! ### The certificate -/

variable {l r q m n : ℕ}

/-- **The certificate of finite choices**, with given tables describing the outcome. -/
noncomputable def primWitT (c : SheetCode) (lcl : Fin l → Fin q) (rcl : Fin r → Fin q)
    (lrep : Fin q → Fin l) (rrep : Fin q → Fin r) (row col : Fin q ≃ Fin m × Fin n)
    (cx : List (List ℕ)) (mo : List (List (Option (List (Option ℕ))))) (bl : List (List (Option ℕ))) :
    PrimCert :=
  ((q, List.ofFn (fun x => (lcl x).val), List.ofFn (fun y => (rcl y).val),
      List.ofFn (fun i => (lrep i).val), List.ofFn (fun j => (rrep j).val)),
    (m, n, List.ofFn (fun i => ((row i).1.val, (row i).2.val)),
      List.ofFn (fun j => ((col j).1.val, (col j).2.val))),
    (3 * oddN c, nuN c, Spec.tExp c, Spec.tExp c, cx, mo, bl))

/-- Reading a list built by `List.ofFn f` at an index in range gives the value of `f`. -/
theorem getD_ofFn' {α : Type*} {k : ℕ} (f : Fin k → α) (d : α) (i : Fin k) :
    (List.ofFn f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

variable {c : SheetCode} {lcl : Fin l → Fin q} {rcl : Fin r → Fin q}
  {lrep : Fin q → Fin l} {rrep : Fin q → Fin r} {row col : Fin q ≃ Fin m × Fin n}
  {cx : List (List ℕ)} {mo : List (List (Option (List (Option ℕ))))} {bl : List (List (Option ℕ))}

/-- **The certificate of finite choices passes the combinatorial check.** -/
theorem shapeOK_primWitT (hl : 0 < l) (hr : 0 < r) (hq : 0 < q)
    (repL : ∀ i, lcl (lrep i) = i) (repR : ∀ j, rcl (rrep j) = j)
    (l0 : (lcl ⟨0, hl⟩).val = 0) (r0 : (rcl ⟨0, hr⟩).val = 0)
    (lr0 : (lrep ⟨0, hq⟩).val = 0) (rr0 : (rrep ⟨0, hq⟩).val = 0) (oddm : Odd m) :
    ShapeOK (primWitT c lcl rcl lrep rrep row col cx mo bl) l r := by
  have rowg : ∀ i (hi : i < q), (List.ofFn (fun i : Fin q => ((row i).1.val, (row i).2.val))).getD i (0, 0) =
      ((row ⟨i, hi⟩).1.val, (row ⟨i, hi⟩).2.val) := fun i hi =>
    getD_ofFn' (fun i : Fin q => ((row i).1.val, (row i).2.val)) _ ⟨i, hi⟩
  have colg : ∀ j (hj : j < q), (List.ofFn (fun j : Fin q => ((col j).1.val, (col j).2.val))).getD j (0, 0) =
      ((col ⟨j, hj⟩).1.val, (col ⟨j, hj⟩).2.val) := fun j hj =>
    getD_ofFn' (fun j : Fin q => ((col j).1.val, (col j).2.val)) _ ⟨j, hj⟩
  have lg : ∀ x (hx : x < l), (List.ofFn fun x : Fin l => (lcl x).val).getD x 0 = (lcl ⟨x, hx⟩).val :=
    fun x hx => getD_ofFn' (fun x : Fin l => (lcl x).val) _ ⟨x, hx⟩
  have rg : ∀ y (hy : y < r), (List.ofFn fun y : Fin r => (rcl y).val).getD y 0 = (rcl ⟨y, hy⟩).val :=
    fun y hy => getD_ofFn' (fun y : Fin r => (rcl y).val) _ ⟨y, hy⟩
  have lrg : ∀ i (hi : i < q), (List.ofFn fun i : Fin q => (lrep i).val).getD i 0 = (lrep ⟨i, hi⟩).val :=
    fun i hi => getD_ofFn' (fun i : Fin q => (lrep i).val) _ ⟨i, hi⟩
  have rrg : ∀ j (hj : j < q), (List.ofFn fun j : Fin q => (rrep j).val).getD j 0 = (rrep ⟨j, hj⟩).val :=
    fun j hj => getD_ofFn' (fun j : Fin q => (rrep j).val) _ ⟨j, hj⟩
  have hqmn : q = m * n := by
    have := Fintype.card_congr row
    simpa using this
  have ho := odd_oddN c
  refine
    { hq := hq, hl := hl, hr := hr
      lcLt := fun x hx => by
        show (List.ofFn fun x : Fin l => (lcl x).val).getD x 0 < q
        rw [lg x hx]; exact (lcl _).isLt
      rcLt := fun y hy => by
        show (List.ofFn fun y : Fin r => (rcl y).val).getD y 0 < q
        rw [rg y hy]; exact (rcl _).isLt
      lrLt := fun i hi => by
        show (List.ofFn fun i : Fin q => (lrep i).val).getD i 0 < l
        rw [lrg i hi]; exact (lrep _).isLt
      rrLt := fun j hj => by
        show (List.ofFn fun j : Fin q => (rrep j).val).getD j 0 < r
        rw [rrg j hj]; exact (rrep _).isLt
      lrCls := fun i hi => by
        show (List.ofFn fun x : Fin l => (lcl x).val).getD
          ((List.ofFn fun i : Fin q => (lrep i).val).getD i 0) 0 = i
        rw [lrg i hi, lg _ (lrep _).isLt]
        simp [repL]
      rrCls := fun j hj => by
        show (List.ofFn fun y : Fin r => (rcl y).val).getD
          ((List.ofFn fun j : Fin q => (rrep j).val).getD j 0) 0 = j
        rw [rrg j hj, rg _ (rrep _).isLt]
        simp [repR]
      l0 := by
        show (List.ofFn fun x : Fin l => (lcl x).val).getD 0 0 = 0
        rw [lg 0 hl]; exact l0
      r0 := by
        show (List.ofFn fun y : Fin r => (rcl y).val).getD 0 0 = 0
        rw [rg 0 hr]; exact r0
      lr0 := by
        show (List.ofFn fun i : Fin q => (lrep i).val).getD 0 0 = 0
        rw [lrg 0 hq]; exact lr0
      rr0 := by
        show (List.ofFn fun j : Fin q => (rrep j).val).getD 0 0 = 0
        rw [rrg 0 hq]; exact rr0
      rsLen := by simp [primWitT, PrimCert.rowSplit, PrimCert.q]
      csLen := by simp [primWitT, PrimCert.colSplit, PrimCert.q]
      rsLt := fun i hi => by
        show ((List.ofFn _).getD i (0, 0)).1 < m ∧ ((List.ofFn _).getD i (0, 0)).2 < n
        rw [rowg i hi]; exact ⟨(row _).1.isLt, (row _).2.isLt⟩
      csLt := fun j hj => by
        show ((List.ofFn _).getD j (0, 0)).1 < m ∧ ((List.ofFn _).getD j (0, 0)).2 < n
        rw [colg j hj]; exact ⟨(col _).1.isLt, (col _).2.isLt⟩
      rsInj := fun i hi i' hi' e => by
        change (List.ofFn _).getD i (0, 0) = (List.ofFn _).getD i' (0, 0) at e
        rw [rowg i hi, rowg i' hi'] at e
        have : row ⟨i, hi⟩ = row ⟨i', hi'⟩ := Prod.ext (Fin.ext (Prod.ext_iff.1 e).1) (Fin.ext (Prod.ext_iff.1 e).2)
        exact congrArg Fin.val (row.injective this)
      csInj := fun j hj j' hj' e => by
        change (List.ofFn _).getD j (0, 0) = (List.ofFn _).getD j' (0, 0) at e
        rw [colg j hj, colg j' hj'] at e
        have : col ⟨j, hj⟩ = col ⟨j', hj'⟩ := Prod.ext (Fin.ext (Prod.ext_iff.1 e).1) (Fin.ext (Prod.ext_iff.1 e).2)
        exact congrArg Fin.val (col.injective this)
      qmn := hqmn
      oddm := Nat.odd_iff.1 oddm
      oddP := Nat.odd_iff.1 ((show Odd 3 by decide).mul ho)
      wide := by have := oddN_pos c; show 1 < 3 * oddN c; omega
      perPos := tExp_pos c
      perDvd := by
        show Spec.tExp c ∣ 3 * oddN c * 2 ^ nuN c
        rw [← two_pow_mul_oddN c]
        exact ⟨3, by ring⟩ }

/-- The choices of the certificate. -/
noncomputable abbrev witIn (c : SheetCode) (hl : 0 < l) (hr : 0 < r) (hq : 0 < q) (lcl : Fin l → Fin q)
    (rcl : Fin r → Fin q) (lrep : Fin q → Fin l) (rrep : Fin q → Fin r) (row col : Fin q ≃ Fin m × Fin n) :
    PrimIn l r where
  q := q
  m := m
  n := n
  q_pos := hq
  lcl := lcl
  rcl := rcl
  lrep := lrep
  rrep := rrep
  x₀ := ⟨0, hl⟩
  y₀ := ⟨0, hr⟩
  row := row
  col := col
  oddPeriod := 3 * oddN c
  t := nuN c
  period := Spec.tExp c
  coupon := Spec.tExp c

/-- **The choices read from the certificate are the given ones.** -/
theorem toIn_primWitT (hl : 0 < l) (hr : 0 < r) (hq : 0 < q)
    (h : ShapeOK (primWitT c lcl rcl lrep rrep row col cx mo bl) l r) :
    toIn h = witIn c hl hr hq lcl rcl lrep rrep row col := by
  have e1 : (fun x : Fin l => (⟨(List.ofFn fun x : Fin l => (lcl x).val).getD x 0, h.lcLt x x.isLt⟩ : Fin q)) =
      lcl := funext fun x => Fin.ext (getD_ofFn' _ _ x)
  have e2 : (fun y : Fin r => (⟨(List.ofFn fun y : Fin r => (rcl y).val).getD y 0, h.rcLt y y.isLt⟩ : Fin q)) =
      rcl := funext fun y => Fin.ext (getD_ofFn' _ _ y)
  have e3 : (fun i : Fin q => (⟨(List.ofFn fun i : Fin q => (lrep i).val).getD i 0, h.lrLt i i.isLt⟩ : Fin l)) =
      lrep := funext fun i => Fin.ext (getD_ofFn' _ _ i)
  have e4 : (fun j : Fin q => (⟨(List.ofFn fun j : Fin q => (rrep j).val).getD j 0, h.rrLt j j.isLt⟩ : Fin r)) =
      rrep := funext fun j => Fin.ext (getD_ofFn' _ _ j)
  have e5 : splitEquiv (primWitT c lcl rcl lrep rrep row col cx mo bl).rowSplit q m n h.rsLt h.rsInj h.qmn = row := by
    ext i
    · simp only [splitEquiv, Equiv.ofBijective_apply]
      exact congrArg Prod.fst (getD_ofFn' (fun i : Fin q => ((row i).1.val, (row i).2.val)) _ i)
    · simp only [splitEquiv, Equiv.ofBijective_apply]
      exact congrArg Prod.snd (getD_ofFn' (fun i : Fin q => ((row i).1.val, (row i).2.val)) _ i)
  have e6 : splitEquiv (primWitT c lcl rcl lrep rrep row col cx mo bl).colSplit q m n h.csLt h.csInj h.qmn = col := by
    ext i
    · simp only [splitEquiv, Equiv.ofBijective_apply]
      exact congrArg Prod.fst (getD_ofFn' (fun i : Fin q => ((col i).1.val, (col i).2.val)) _ i)
    · simp only [splitEquiv, Equiv.ofBijective_apply]
      exact congrArg Prod.snd (getD_ofFn' (fun i : Fin q => ((col i).1.val, (col i).2.val)) _ i)
  unfold toIn witIn
  congr

/-- **The certificate of finite choices is a candidate.** -/
theorem primWitT_mem (hrows : c.rows = l) (hcols : c.cols = r) (hql : q ≤ l)
    (hm : 0 < m) (hn : 0 < n) (hqmn : q = m * n)
    (hcx : cx.length ≤ primBound c ∧ ∀ u ∈ cx, u.length ≤ primBound c ∧ ∀ y ∈ u, y ≤ primBound c)
    (hmo : mo.length ≤ primBound c ∧ ∀ u ∈ mo, u.length ≤ primBound c ∧
      ∀ o ∈ u, ∀ f, o = some f → f.length ≤ primBound c ∧ ∀ o' ∈ f, ∀ e, o' = some e → e ≤ primBound c)
    (hbl : bl.length ≤ primBound c ∧ ∀ u ∈ bl, u.length ≤ primBound c ∧
      ∀ o ∈ u, ∀ i, o = some i → i ≤ primBound c) :
    primWitT c lcl rcl lrep rrep row col cx mo bl ∈ primCands c := by
  have hb : l + r + Spec.tExp c ≤ primBound c := by
    unfold primBound; rw [hrows, hcols]; omega
  have hmq : m ≤ q := by rw [hqmn]; exact Nat.le_mul_of_pos_right _ hn
  have hnq : n ≤ q := by rw [hqmn]; exact Nat.le_mul_of_pos_left _ hm
  have hN := oddN_le c
  have hν := nuN_le c
  apply mem_primCands
  · show q ≤ primBound c; omega
  · refine ⟨by simp [primWitT, PrimCert.leftClass]; omega, fun y hy => ?_⟩
    simp only [primWitT, PrimCert.leftClass, List.mem_ofFn] at hy
    obtain ⟨x, rfl⟩ := hy; have := (lcl x).isLt; omega
  · refine ⟨by simp [primWitT, PrimCert.rightClass]; omega, fun y hy => ?_⟩
    simp only [primWitT, PrimCert.rightClass, List.mem_ofFn] at hy
    obtain ⟨x, rfl⟩ := hy; have := (rcl x).isLt; omega
  · refine ⟨by simp [primWitT, PrimCert.leftRep]; omega, fun y hy => ?_⟩
    simp only [primWitT, PrimCert.leftRep, List.mem_ofFn] at hy
    obtain ⟨x, rfl⟩ := hy; have := (lrep x).isLt; omega
  · refine ⟨by simp [primWitT, PrimCert.rightRep]; omega, fun y hy => ?_⟩
    simp only [primWitT, PrimCert.rightRep, List.mem_ofFn] at hy
    obtain ⟨x, rfl⟩ := hy; have := (rrep x).isLt; omega
  · show m ≤ primBound c; omega
  · show n ≤ primBound c; omega
  · refine ⟨by simp [primWitT, PrimCert.rowSplit]; omega, fun y hy => ?_⟩
    simp only [primWitT, PrimCert.rowSplit, List.mem_ofFn] at hy
    obtain ⟨x, rfl⟩ := hy
    have := (row x).1.isLt; have := (row x).2.isLt
    exact ⟨by simp only; omega, by simp only; omega⟩
  · refine ⟨by simp [primWitT, PrimCert.colSplit]; omega, fun y hy => ?_⟩
    simp only [primWitT, PrimCert.colSplit, List.mem_ofFn] at hy
    obtain ⟨x, rfl⟩ := hy
    have := (col x).1.isLt; have := (col x).2.isLt
    exact ⟨by simp only; omega, by simp only; omega⟩
  · show 3 * oddN c ≤ primBound c; unfold primBound; omega
  · show nuN c ≤ primBound c; omega
  · show Spec.tExp c ≤ primBound c; omega
  · show Spec.tExp c ≤ primBound c; omega
  · exact hcx
  · exact hmo
  · exact hbl

end SymPlGH.Decision.Branch
