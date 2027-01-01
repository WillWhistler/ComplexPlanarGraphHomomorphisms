module

public import SymPlGH.Decision.Run.SheetComplete
public import SymPlGH.Structure.Sheet.ZeroSheet

/-!
# Periodic lifts from the shape equations and the zero restriction

Section 40, Stage 3.

* `liftOf`: a solution of the equations of a shape without axes, whose core
  classes have one size on each shore (`Uni`), is a periodic lift; in
  ordinary mode an ordinary one (`ordinaryLiftOf`).
* `zeroShape`, `zeroVals`, `sem_zero`: restricting a solution to the rows and
  columns of word zero (`zeroList`, in increasing order) solves the
  equations of the shape without axes on the restricted table.
-/

@[expose] public section

namespace SymPlGH.Decision.Run.Sheet

open SymPlGH.Structure SymPlGH.Assembly
open scoped ComplexConjugate Matrix

/-! ### Counting -/

/-- The number of `x < n` with `f x = a`. -/
def cntL (n : ℕ) (f : ℕ → ℕ) (a : ℕ) : ℕ := ((List.range n).map fun x => if f x = a then 1 else 0).sum

/-- The size of every fibre of `F` is the count `cntL` of its value. -/
theorem card_eq_cntL {n m : ℕ} (F : Fin n → Fin m) (f : ℕ → ℕ) (hF : ∀ x : Fin n, (F x : ℕ) = f x)
    (a : Fin m) : Fintype.card {x : Fin n // F x = a} = cntL n f a := by
  classical
  rw [cntL, M1.list_sum_range, ← Fin.sum_univ_eq_sum_range (fun x => if f x = a then 1 else 0),
    Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : F x = a ↔ f x = a := by rw [Fin.ext_iff, hF]
  by_cases h : f x = a
  · rw [M1.iteT (this.2 h), M1.iteT h]
  · rw [M1.iteF (fun h' => h (this.1 h')), M1.iteF h]

/-- The core classes of a shape have one size on each shore. -/
def Uni (l r : ℕ) (g : Shape) : Prop :=
  (∀ a < g.m, cntL l g.lc a = cntL l g.lc 0) ∧ ∀ b < g.m, cntL r g.rc b = cntL r g.rc 0

/-- A value taken by `f` below `n` has a positive count. -/
theorem cntL_pos {n : ℕ} {f : ℕ → ℕ} {a x : ℕ} (hx : x < n) (h : f x = a) : 0 < cntL n f a := by
  rw [cntL, M1.list_sum_range]
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨x, Finset.mem_range.2 hx, by simp [h]⟩

/-! ### Periodic lifts -/

variable {l r N : ℕ} {D : Fin l → Fin r → ℂ} {A' : ℕ → ℕ → ℂ} {ord : Bool} {g : Shape}
  {u : ℕ → ℂ}

/-- **The periodic lift of a solution without axes.** -/
noncomputable def liftOf (hN : 0 < N) (hD : ∀ (x : Fin l) (y : Fin r), D x y = A' x y)
    (hd : Disc l r ord g) (he : g.e = 0) (hu : Uni l r g) (hs : Sem A' l r N ord g u) :
    PeriodicLift D where
  order := g.m
  order_pos := hd.1
  rowClass x := ⟨g.lc x, dig_lt hd.1 _ _⟩
  colClass y := ⟨g.rc y, dig_lt hd.1 _ _⟩
  rowSize := cntL l g.lc 0
  colSize := cntL r g.rc 0
  rowSize_pos := by
    obtain ⟨x, hx, h1, -⟩ := hd.2.1 0 hd.1 0 (Nat.two_pow_pos _)
    exact cntL_pos hx h1
  colSize_pos := by
    obtain ⟨y, hy, h1, -⟩ := hd.2.2.1 0 hd.1 0 (Nat.two_pow_pos _)
    exact cntL_pos hy h1
  row_card a := by
    rw [card_eq_cntL _ g.lc (fun _ => rfl), hu.1 a a.2]
  col_card b := by
    rw [card_eq_cntL _ g.rc (fun _ => rfl), hu.2 b b.2]
  scale := u 0
  scale_ne_zero := hs.scale
  rowPhase x := u (iT x)
  colPhase y := u (iT' y)
  core := Matrix.of fun a b => u (iH a b)
  rowPhase_torsion x := ⟨N, hN, hs.left x x.2⟩
  colPhase_torsion y := ⟨N, hN, hs.right y y.2⟩
  core_torsion a b := ⟨N, hN, hs.core a a.2 b b.2⟩
  hadamard := by
    have h := (gridOf hN hD hd hs).hadamard
    rw [show Fintype.card (gridOf hN hD hd hs).Core = g.m from Fintype.card_fin _] at h
    exact h
  entry x y := by
    rw [hD, hs.entry x x.2 y y.2]
    simp [wfC, he]

/-- In ordinary mode, the ordinary lift. -/
noncomputable def ordinaryLiftOf {q : ℕ} {D : Fin q → Fin q → ℂ} (hN : 0 < N)
    (hD : ∀ x y : Fin q, D x y = A' x y) (hd : Disc q q true g) (he : g.e = 0) (hu : Uni q q g)
    (hs : Sem A' q q N true g u) : OrdinaryLift D :=
  { liftOf hN hD hd he hu hs with
    class_eq := by
      funext x
      apply Fin.ext
      change dig g.m g.n1 x = dig g.m g.n3 x
      rw [(hd.2.2.2 rfl).1]
    phase_eq := by
      funext y
      exact ((hs.ord rfl).1 y y.2).symm
    core_symmetric := by
      ext a b
      exact (hs.ord rfl).2 b b.2 a a.2 }

/-! ### Enumerations by filters -/

/-- The `x < n` with `p x`, in increasing order. -/
def fl (n : ℕ) (p : ℕ → Bool) : List ℕ := (List.range n).filter p

/-- The filtered range contains exactly the numbers below `n` passing the filter. -/
theorem fl_mem {n : ℕ} {p : ℕ → Bool} {x : ℕ} : x ∈ fl n p ↔ x < n ∧ p x = true := by
  simp [fl]

/-- Every entry of the filtered range is below `n` and passes the filter. -/
theorem fl_get {n : ℕ} {p : ℕ → Bool} {i : ℕ} (hi : i < (fl n p).length) :
    (fl n p).getD i 0 < n ∧ p ((fl n p).getD i 0) = true := by
  rw [List.getD_eq_getElem _ _ hi]
  exact fl_mem.1 (List.getElem_mem hi)

/-- The entries of the filtered range are distinct. -/
theorem fl_inj {n : ℕ} {p : ℕ → Bool} {i j : ℕ} (hi : i < (fl n p).length) (hj : j < (fl n p).length)
    (h : (fl n p).getD i 0 = (fl n p).getD j 0) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact ((List.nodup_range.filter p).getElem_inj_iff).1 h

/-- Every `x < n` satisfying `p` occurs in the filtered list. -/
theorem fl_onto {n : ℕ} {p : ℕ → Bool} {x : ℕ} (hx : x < n) (h : p x = true) :
    ∃ i < (fl n p).length, (fl n p).getD i 0 = x := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 (fl_mem.2 ⟨hx, h⟩)
  exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi, e]⟩

/-- The enumeration as a map of `Fin`. -/
def flE (n : ℕ) (p : ℕ → Bool) (i : Fin (fl n p).length) : Fin n :=
  ⟨(fl n p).getD i 0, (fl_get i.2).1⟩

/-- The filtered numbering is injective. -/
theorem flE_injective (n : ℕ) (p : ℕ → Bool) : Function.Injective (flE n p) :=
  fun i j h => Fin.ext (fl_inj i.2 j.2 (congrArg Fin.val h))

/-! ### Encoding labels -/

/-- The number with digits `f 0, …, f (n-1)` in base `m`. -/
def enc (m : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, f i * m ^ i

/-- The encoding of a digit function is the number of its digit tuple. -/
theorem enc_eq {m n : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < m) :
    enc m f n = (finFunctionFinEquiv (fun i : Fin n => (⟨f i, hf i i.2⟩ : Fin m)) : ℕ) := by
  rw [finFunctionFinEquiv_apply, enc, ← Fin.sum_univ_eq_sum_range (fun i => f i * m ^ i)]

/-- The digits of the encoding of a digit function are its values. -/
theorem dig_enc {m n : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < m) {i : ℕ} (hi : i < n) :
    dig m (enc m f n) i = f i := by
  rw [enc_eq f hf]
  exact dig_finFunction _ ⟨i, hi⟩

/-- The base-`m` code of `n` digits below `m` is below `m^n`. -/
theorem enc_lt {m n : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < m) : enc m f n < m ^ n := by
  rw [enc_eq f hf]; exact Fin.is_lt _

/-! ### The zero restriction -/

/-- The rows of word zero of a shape. -/
def zRows (l : ℕ) (g : Shape) : List ℕ := fl l fun x => decide (g.lw x = 0)
/-- The columns of word zero of a shape. -/
def zCols (r : ℕ) (g : Shape) : List ℕ := fl r fun y => decide (g.rw y = 0)

/-- The shape without axes of the rows and columns of word zero. -/
def zeroShape (l r : ℕ) (g : Shape) : Shape :=
  (g.m, 0, enc g.m (fun i => g.lc ((zRows l g).getD i 0)) (zRows l g).length, 0,
    enc g.m (fun j => g.rc ((zCols r g).getD j 0)) (zCols r g).length, 0)

/-- The values on the rows and columns of word zero. -/
noncomputable def zeroVals (l r : ℕ) (g : Shape) (u : ℕ → ℂ) : Vals where
  s := u 0
  κ _ := 0
  θ i := u (iT ((zRows l g).getD i 0))
  θ' j := u (iT' ((zCols r g).getD j 0))
  H a b := u (iH a b)
  t _ _ := 0
  t' _ _ := 0

/-- The left classes of the zero shape are the classes of the zero rows. -/
theorem zeroShape_lc (hm : 0 < g.m) {i : ℕ} (hi : i < (zRows l g).length) :
    (zeroShape l r g).lc i = g.lc ((zRows l g).getD i 0) :=
  dig_enc _ (fun _ _ => dig_lt hm _ _) hi

/-- The right classes of the zero shape are the classes of the zero columns. -/
theorem zeroShape_rc (hm : 0 < g.m) {j : ℕ} (hj : j < (zCols r g).length) :
    (zeroShape l r g).rc j = g.rc ((zCols r g).getD j 0) :=
  dig_enc _ (fun _ _ => dig_lt hm _ _) hj

/-- The zero shape has zero left words. -/
theorem zeroShape_lw (i : ℕ) : (zeroShape l r g).lw i = 0 := by
  simp [zeroShape, Shape.lw, Shape.e, Shape.n2, dig]

/-- The zero shape has zero right words. -/
theorem zeroShape_rw (j : ℕ) : (zeroShape l r g).rw j = 0 := by
  simp [zeroShape, Shape.rw, Shape.e, Shape.n4, dig]

/-- In ordinary mode, the zero columns are the zero rows. -/
theorem zCols_eq_zRows (hd : Disc l r true g) : zCols r g = zRows l g := by
  obtain ⟨-, h4, hrl⟩ := hd.2.2.2 rfl
  subst hrl
  simp only [zCols, zRows, Shape.rw, Shape.lw, h4]
  rfl

/-- Every zero row is a row with zero word. -/
theorem zRows_get {i : ℕ} (hi : i < (zRows l g).length) :
    (zRows l g).getD i 0 < l ∧ g.lw ((zRows l g).getD i 0) = 0 :=
  ⟨(fl_get hi).1, of_decide_eq_true (fl_get hi).2⟩

/-- Every zero column is a column with zero word. -/
theorem zCols_get {j : ℕ} (hj : j < (zCols r g).length) :
    (zCols r g).getD j 0 < r ∧ g.rw ((zCols r g).getD j 0) = 0 :=
  ⟨(fl_get hj).1, of_decide_eq_true (fl_get hj).2⟩

/-- The restricted table. -/
noncomputable def zTable (l r : ℕ) (g : Shape) (A' : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  A' ((zRows l g).getD i 0) ((zCols r g).getD j 0)

/-- The word factor at two zero words is one. -/
theorem wfC_zero_zero (e : ℕ) (κ : ℕ → ℂ) : wfC e κ 0 0 = 1 := by
  simp [wfC]

/-- **The zero restriction solves the equations without axes.** -/
theorem sem_zero (hd : Disc l r ord g) (hs : Sem A' l r N ord g u) (u' : ℕ → ℂ)
    (hu : Agree (zRows l g).length (zCols r g).length N (zeroShape l r g) (zeroVals l r g u) u') :
    Sem (zTable l r g A') (zRows l g).length (zCols r g).length N ord (zeroShape l r g) u' := by
  have hm := hd.1
  have eH : ∀ a < g.m, ∀ b < g.m, u' (iH a b) = u (iH a b) := fun a ha b hb => hu.H a ha b hb
  refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_, fun j hj => ?_,
    fun a ha b hb => ?_, fun d _ j hj => absurd hj (Nat.not_lt_zero _),
    fun d _ j hj => absurd hj (Nat.not_lt_zero _), fun a ha a' ha' => ?_, fun i hi j hj => ?_,
    fun d _ a _ w hw => ?_, fun d _ a _ w hw => ?_, fun ho => ?_⟩
  · rw [hu.s]; exact hs.scale
  · rw [hu.θ i hi]; exact hs.left _ (zRows_get hi).1
  · rw [hu.θ' j hj]; exact hs.right _ (zCols_get hj).1
  · rw [eH a ha b hb]; exact hs.core a ha b hb
  · change ∑ b ∈ Finset.range g.m, u' (iH a b) * conj (u' (iH a' b)) = if a = a' then (g.m : ℂ) else 0
    rw [Finset.sum_congr rfl fun b hb => by
      rw [eH a ha b (Finset.mem_range.1 hb), eH a' ha' b (Finset.mem_range.1 hb)]]
    exact hs.had a ha a' ha'
  · have hx := zRows_get hi
    have hy := zCols_get hj
    rw [zTable, hs.entry _ hx.1 _ hy.1, hu.s, hu.θ i hi, hu.θ' j hj, zeroShape_lc hm hi,
      zeroShape_rc hm hj, eH (g.lc _) (dig_lt hm _ _) (g.rc _) (dig_lt hm _ _), zeroShape_lw,
      zeroShape_rw,
      hx.2, hy.2, wfC_zero_zero, wfC_zero_zero]
    rfl
  · have : w = 0 := by simpa [zeroShape, Shape.e] using hw
    subst this
    simp [sgnC, zeroShape, Shape.e]
  · have : w = 0 := by simpa [zeroShape, Shape.e] using hw
    subst this
    simp [sgnC, zeroShape, Shape.e]
  · subst ho
    obtain ⟨hθ, hH⟩ := hs.ord rfl
    have hzc := zCols_eq_zRows hd
    refine ⟨fun j hj => ?_, fun a ha b hb => ?_⟩
    · have hj' : j < (zRows l g).length := hzc ▸ hj
      rw [hu.θ' j hj, hu.θ j hj']
      change u (iT' ((zCols r g).getD j 0)) = u (iT ((zRows l g).getD j 0))
      rw [hθ _ (zCols_get hj).1, hzc]
    · rw [eH a ha b hb, eH b hb a ha, hH a ha b hb]

end SymPlGH.Decision.Run.Sheet
