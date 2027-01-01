module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Lift
public import SymPlGH.Decision.Compile.Bal.OrdPal.Pullback
public import SymPlGH.Decision.Diagram.TwoMarkGenerated

/-!
# The drawn tables of the ordinary branch on classes and in the replica

Section 43 (every two-mark class table at degrees divisible by `l`
occurs, and the result pulls back to the physical table up to a common scalar, since both powers of the
vertex phases are one) and Lemma 41.2 (the replica table on assignments `(x_1, …, x_d)` is
`∏_i f(x_i)`).

* `gval_map`: a ring map carries the two-mark value to the two-mark value of the mapped edge and weights.
* `gval_repBy`, `gval_rep`: the two-mark value of the digit product of edges and weights at replicated colours is
  the product over the positions of the two-mark values at the digit data.
* `fiber_momN`: summing the phases of the rows of one class of the code gives its class moment.
* `exact_table_classes`: at a code of a sheet, a two-mark table of degree `h ≡ 0 (mod l)` at both
  marks is `c₀^{|E|}` times the class table with edge `H'` and the class moments `W_C(deg v)` at the
  inner vertices, at the classes of the marks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest SymPlGH.Assembly
open PlanarHom SymPlGH
open scoped BigOperators Classical

/-! ### The replica of a two-mark value -/

/-- **A ring map carries the two-mark value** to the two-mark value of the mapped edge and weights. -/
theorem gval_map {V E C K L : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K] [CommSemiring L]
    (ι : K →+* L) (H : MultiGraph (Fin 2 ⊕ V) E) (W : Matrix C C K) (wt : V → C → K) (x : Fin 2 → C) :
    ι (Negative.gval H W wt x) = Negative.gval H (W.map ι) (fun v c => ι (wt v c)) x := by
  simp [Negative.gval, map_sum, map_prod]

/-- **The two-mark value of the digit product** is the product over the positions of the two-mark values at the
digit data. -/
theorem gval_repBy {V E0 : Type} [Fintype V] [Fintype E0] (G : MultiGraph (Fin 2 ⊕ V) E0) {d k : ℕ}
    (W : Fin d → Fin k → Fin k → ℂ) (wt : Fin d → V → Fin k → ℂ) (a b : Fin d → Fin k) :
    Negative.gval G (Matrix.of fun a b : Fin d → Fin k => ∏ t, W t (a t) (b t)) (fun v c => ∏ t, wt t v (c t))
        ![a, b] = ∏ t, Negative.gval G (Matrix.of (W t)) (wt t) ![a t, b t] := by
  unfold Negative.gval
  rw [Finset.prod_univ_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun (_ : V) (_ : Fin d) => Fin k) _ _ fun f => ?_
  simp only [Matrix.of_apply, Equiv.piComm_apply]
  rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ) (f := fun v t => wt t v (f v t)),
    Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun e t => W t (Sum.elim ![a, b] f (G.src e) t) (Sum.elim ![a, b] f (G.dst e) t)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  have h : ∀ u, Sum.elim ![a, b] f u t = Sum.elim ![a t, b t] (fun v => f v t) u := by
    rintro (i | v)
    · fin_cases i <;> rfl
    · rfl
  rw [h, h]
  rfl

/-! ### Class moments and exact tables at a lift -/

/-- The sum over a filtered range is the sum over `Fin q` of the values where the filter holds. -/
theorem sum_filter_range_fin (q : ℕ) (p : ℕ → Bool) (f : ℕ → ℂ) :
    (((List.range q).filter p).map f).sum = ∑ z : Fin q, if p z = true then f z else 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    congr 1
    by_cases h : p q = true <;> simp [h]

section Lift

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase)

/-- The class of a row as an element of `Fin (nCls c)`. -/
def clsOf (hr : c.rows = q) (hc : c.cols = q) (hL : List.Forall₂ Describes c.vars L)
    (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
    (x : Fin q) : Fin (nCls c) :=
  ⟨clsN c x, (clsN_spec Lf hL hr hc he x).1⟩

include Lf hL hr hc he in
/-- Row `z` is a twin of the representative of class `C` exactly when `z` lies in class `C`. -/
theorem twin_rep_iff (z : Fin q) (C : Fin (nCls c)) :
    twinB c z (rep c C) = true ↔ clsN c z = C := by
  obtain ⟨hz, htz⟩ := clsN_spec Lf hL hr hc he z
  constructor
  · intro h
    have h1 := rep_lt C.isLt; have h2 := rep_lt hz
    rw [hr] at h1 h2
    refine (rep_inj Lf hL hr hc he hz C.isLt ?_)
    rw [twin_iff Lf hL hc he ⟨_, h2⟩ ⟨_, h1⟩]
    have a1 := (twin_iff Lf hL hc he z ⟨_, h2⟩).mp htz
    have a2 := (twin_iff Lf hL hc he z ⟨_, h1⟩).mp h
    exact a1.symm.trans a2
  · intro h
    rw [← h]; exact htz

include Lf hL hr hc he in
/-- **The class moment computed from the code** at the exponent `a` is the sum of the powers of the `a`-th powers
of the phases over the rows of the class. -/
theorem fiber_momN (a n : ℕ) (C : Fin (nCls c)) :
    (∑ z : Fin q, if clsOf Lf hr hc hL he z = C then (NumC.val (envOf L) (alphaN c z) ^ a) ^ n else 0) =
      NumC.val (envOf L) (momN c a n C) := by
  rw [(momN_val Lf hL hr hc he a n C).2, filt, hr, sum_filter_range_fin]
  refine Finset.sum_congr rfl fun z _ => ?_
  have : (clsOf Lf hr hc hL he z = C) ↔ twinB c z (rep c C) = true := by
    rw [twin_rep_iff Lf hL hr hc he z C, clsOf, Fin.ext_iff]
  by_cases h : clsOf Lf hr hc hL he z = C
  · have h2 := this.mp h
    simp only [h, h2, ↓reduceIte]
  · have h2 : ¬ (twinB c z (rep c C) = true) := fun h' => h (this.mpr h')
    rw [Bool.not_eq_true] at h2
    simp only [h, h2, ↓reduceIte, Bool.false_eq_true]

include Lf hL hr hc he hcl hph in
/-- **An exact two-mark table on classes** (for Theorem 43.4): at marks of degree `h ≡ 0 (mod l)` the table is
`c₀^{|E|}` times the class table with edge `H'` and the class moments of the inner degrees (at the exponent one). -/
theorem exact_table_classesAt {K : Type} [Field K] (ι : K →+* ℂ) (M : Matrix (Fin q) (Fin q) K)
    (hM : ∀ x y, D x y = ι (M x y)) {h : ℕ} (hh : h % ordLAt pf c = 0) {t : Matrix (Fin q) (Fin q) K}
    (ht : t ∈ SymPlGH.FiniteType.ordinaryExactTables M h) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
      Nonempty (OrderedBoundaryDrawing G) ∧ (∀ i, G.degree (.inl i) = h) ∧
      ∀ x y : Fin q, ι (t x y) = NumC.val (envOf L) (c0N c) ^ Fintype.card E *
        Negative.gval G (Matrix.of fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C'))
          (fun v C => NumC.val (envOf L) (momN c 1 (G.degree (.inr v)) C))
          ![clsOf Lf hr hc hL he x, clsOf Lf hr hc hL he y] := by
  obtain ⟨V, E, hV, hE, G, hD, -, hdeg, rfl⟩ := ht
  refine ⟨V, E, hV, hE, G, hD, hdeg, fun x y => ?_⟩
  have hfac : ∀ a b, ι (M a b) = NumC.val (envOf L) (c0N c) * NumC.val (envOf L) (alphaN c a) *
      NumC.val (envOf L) (alphaN c b) *
      (fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C'))
        (clsOf Lf hr hc hL he a) (clsOf Lf hr hc hL he b) := fun a b => by
    rw [← hM]; exact entry_factor Lf hL hr hc he hcl hph a b
  rw [Matrix.of_apply, twoMark_factor ι M (NumC.val (envOf L) (c0N c))
    (fun z : Fin q => NumC.val (envOf L) (alphaN c z)) (clsOf Lf hr hc hL he)
    (fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C')) hfac G x y, hdeg, hdeg]
  have hpow : ∀ z : Fin q, NumC.val (envOf L) (alphaN c z) ^ h = 1 := by
    intro z
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hh
    rw [hu, pow_mul, alpha_pow_ordLAt pf Lf hL hr hc he hcl hph z, one_pow]
  rw [hpow x, hpow y, one_mul, mul_one]
  congr 1
  unfold Negative.gval
  refine Finset.sum_congr rfl fun g _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  have h1 := fiber_momN Lf hL hr hc he 1 (G.degree (.inr v)) (g v)
  simp only [pow_one] at h1
  exact h1

/-- `exact_table_classesAt` at the period of the procedure. -/
theorem exact_table_classes {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q) (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y)) (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase) {K : Type} [Field K] (ι : K →+* ℂ) (M : Matrix (Fin q) (Fin q) K)
    (hM : ∀ x y, D x y = ι (M x y)) {h : ℕ} (hh : h % ordL c = 0) {t : Matrix (Fin q) (Fin q) K}
    (ht : t ∈ SymPlGH.FiniteType.ordinaryExactTables M h) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
      Nonempty (OrderedBoundaryDrawing G) ∧ (∀ i, G.degree (.inl i) = h) ∧
      ∀ x y : Fin q, ι (t x y) = NumC.val (envOf L) (c0N c) ^ Fintype.card E *
        Negative.gval G (Matrix.of fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C'))
          (fun v C => NumC.val (envOf L) (momN c 1 (G.degree (.inr v)) C))
          ![clsOf Lf hr hc hL he x, clsOf Lf hr hc hL he y] :=
  exact_table_classesAt codePeriod (q := q) (D := D) (Lf := Lf) (c := c) (L := L) (hL := hL) (hr := hr) (hc := hc) (he := he) (hcl := hcl) (hph := hph) (K := K) (ι := ι) (M := M) (hM := hM) (h := h) (hh := hh) (t := t) (ht := ht)

end Lift

end SymPlGH.Decision.Compile.Bal.OrdPal
