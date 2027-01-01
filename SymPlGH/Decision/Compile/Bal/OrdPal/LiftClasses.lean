module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Lift
public import SymPlGH.Decision.Compile.Bal.OrdPal.PalGauge
public import SymPlGH.Evaluation.Parity.Moments
public import SymPlGH.Decision.Branch.RelMath

@[expose] public section

attribute [local simp] Function.swap

/-!
# The palette data of a code at an ordinary lift of the denoted sheet

Section 43 (all entries of this palette and of the normalized lift belong to `ℚ(ζ_l)`, since
the weights are sums of products of powers of the phases and fields) and Section 6 (the twin lift and its
moments). A lift of a nonzero multiple of the matrix gives a lift of the matrix with the same classes, phases
and core (`ordinaryLiftSmul`), so a normal-form lift of a sheet gives one of the matrix of its code. At a code
whose rows `x < q` carry the entries of an ordinary lift `Lf` with core diagonal one:

* the class of the representative of a code class is a bijection from the code classes onto the classes of the
  lift (`codeClassEquiv`), and it carries the code class of every row to the class of the row
  (`codeClassEquiv_clsN`); so the code has as many classes as the lift (`nCls_eq_order`);
* the palette data read from the code at the exponent `a` (the digit reading of Lemma 41.2) are those of the
  lift at the exponent `a` in the gauge `β_C^a`, `β_C = ξ_{r_C} / ξ_{r_0}` of the representatives `r_C`
  (`codeGauge`): the edge is `H(C, D) = β_C β_D K(C, D)` with the core `K` of the lift (`val_hN`), the factor of
  `X X → A` is `conj H(C, C)^a = β_C^(-2a)` (`val_mN`), the phases are `α_x = ξ_x / ξ_{r_C(x)}` (`val_alphaN`), and the
  weights are `w n C = (β_C^a)^(n mod 2) ξ_{r_0}^(-an) W_C(an)` with the moment `W_C(n) = Σ_{x ∈ C} ξ_x^n` of the lift
  (`val_momN`, `val_wN`);
* hence the palette data read from the code at the exponent `a` are the palette data of the lift at the exponent `a`
  on the code classes (the core `K^a`, the factor one and the moments `ξ_{r_0}^(-an) W_C(an)`, `liftPalData`) in the
  unimodular gauge `β^a` of the odd sort (`valData_eq_gauge`), and so are their digit products at digit exponents in
  the product gauge `repGauge` (`repData_valData_eq_gauge`); so every literal slot of the palette is the flat
  primitive state of the digit product of the palette data of the lift times the product gauge at the colours of the
  odd sort of its word (`palState_gauge`);
* at a lift whose rows, classes and phases are the tuples of rows, the tuples of classes and the products of the
  powers `ξ^{e_t}` of the phases of `Lf`, the moments are the products of the moments of `Lf` (`liftMoment_tuple`;
  Section 43:
  summing the resulting monomials over a tuple class gives the displayed weight by distributing the sums) if
  its core is also the product of the powers of the core of `Lf`, the digit product of the palette data of the lift at
  a tuple of code classes is its core, the factor one and its moments over a power of the phase of the first
  representative (`repData_liftPalData_tuple`; Section 43: the parity palette of this lift is exactly the synchronized
  replica), that is, the palette data of the tuple lift on its own classes (`PalData.ofLift`) read at the tuple
  classes (`tupleClass`, `repData_liftPalData_eq`); so every literal slot of the palette is the flat primitive state
  of the palette of the tuple lift at the tuple classes of its colours, times the product gauge
  (`palState_tupleLift`). At core diagonal one the cups of that palette are one, so its primitive states are its class
  tensors (`tuple_core_diag`, `cwL_ofLift`, `sigmaA_ofLift`).
-/

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Arithmetic SymPlGH.Decision.RealTest
open SymPlGH.Assembly SymPlGH.Evaluation.Parity
open scoped BigOperators

/-- **An ordinary lift of a nonzero multiple of the matrix**: the same classes, phases and core, the scale
multiplied by `μ`. -/
def ordinaryLiftSmul {q : ℕ} {D D' : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D) (μ : ℂ) (hμ : μ ≠ 0)
    (hD : ∀ x y, D' x y = μ * D x y) : OrdinaryLift D' :=
  { Lf with
    scale := μ * Lf.scale
    scale_ne_zero := mul_ne_zero hμ Lf.scale_ne_zero
    entry := fun x y => by rw [hD, Lf.entry]; ring }

section Classes

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))

/-- The class of the lift of a code class: the class of its representative row. -/
def liftClassOf (C : Fin (nCls c)) : Fin Lf.order := Lf.rowClass (repF hr C.isLt)

include hL hc he in
/-- The class map of the lift is injective. -/
theorem liftClassOf_injective : Function.Injective (liftClassOf Lf hr) := by
  intro C C' h
  exact Fin.ext (rep_inj Lf.toPeriodicLift hL hr hc he C.isLt C'.isLt
    ((twin_iff Lf.toPeriodicLift hL hc he (repF hr C.isLt) (repF hr C'.isLt)).mpr h))

include hL hc he in
/-- The class of the lift of the code class of a row is the class of the row. -/
theorem liftClassOf_clsN (x : Fin q) :
    liftClassOf Lf hr ⟨clsN c x, (clsN_spec Lf.toPeriodicLift hL hr hc he x).1⟩ = Lf.rowClass x := by
  obtain ⟨hx, htx⟩ := clsN_spec Lf.toPeriodicLift hL hr hc he x
  exact ((twin_iff Lf.toPeriodicLift hL hc he x (repF hr hx)).mp htx).symm

include hL hc he in
/-- The class map of the lift is surjective. -/
theorem liftClassOf_surjective : Function.Surjective (liftClassOf Lf hr) := by
  intro a
  have hpos : 0 < Fintype.card {x // Lf.rowClass x = a} := by
    rw [Lf.row_card a]
    exact Lf.rowSize_pos
  obtain ⟨⟨x, hxa⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨_, (liftClassOf_clsN Lf hL hr hc he x).trans hxa⟩

/-- **The classes of the code are the classes of the lift**: the class of the representative. -/
def codeClassEquiv : Fin (nCls c) ≃ Fin Lf.order :=
  Equiv.ofBijective (liftClassOf Lf hr)
    ⟨liftClassOf_injective Lf hL hr hc he, liftClassOf_surjective Lf hL hr hc he⟩

/-- The class equivalence sends the code class `C` to the row class of its representative. -/
theorem codeClassEquiv_apply (C : Fin (nCls c)) :
    codeClassEquiv Lf hL hr hc he C = Lf.rowClass (repF hr C.isLt) := rfl

/-- **The code class of a row is carried to the class of the row.** -/
theorem codeClassEquiv_clsN (x : Fin q) :
    codeClassEquiv Lf hL hr hc he ⟨clsN c x, (clsN_spec Lf.toPeriodicLift hL hr hc he x).1⟩ = Lf.rowClass x :=
  liftClassOf_clsN Lf hL hr hc he x

include hL hr hc he in
/-- **The code has as many classes as the lift.** -/
theorem nCls_eq_order : nCls c = Lf.order := by
  simpa using Fintype.card_congr (codeClassEquiv Lf hL hr hc he)

end Classes

section Values

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  (hdiag : ∀ a, Lf.core a a = 1)

/-- **The gauge of a code class**: the phase of its representative over the phase of the first
representative. -/
def codeGauge (C : Fin (nCls c)) : ℂ :=
  Lf.rowPhase (repF hr C.isLt) / Lf.rowPhase (repF hr (Nat.zero_lt_of_lt C.isLt))

/-- Every entry of the sheet is the scale times the two row phases times the core entry at the
    classes. -/
alias entry_lift := SymPlGH.Decision.Branch.ord_entry

include he hdiag in
/-- **The edge read from the code** is the core of the lift in the gauge of the representatives. -/
theorem val_hN (C C' : Fin (nCls c)) :
    NumC.val (envOf L) (hN c C C') = codeGauge Lf hr C * codeGauge Lf hr C' *
      Lf.core (Lf.rowClass (repF hr C.isLt)) (Lf.rowClass (repF hr C'.isLt)) := by
  have h0 : 0 < nCls c := Nat.zero_lt_of_lt C.isLt
  have v : NumC.val (envOf L) (hN c C C') =
      D (repF hr C.isLt) (repF hr C'.isLt) / D (repF hr h0) (repF hr h0) := by
    simp only [hN, NumC.val_mul, NumC.val_inv, c0N]
    rw [div_eq_mul_inv, ← entry_val he (repF hr C.isLt) (repF hr C'.isLt), ← entry_val he (repF hr h0) (repF hr h0)]
    rfl
  rw [v, entry_lift Lf, entry_lift Lf, hdiag, codeGauge, codeGauge]
  have s0 := Lf.scale_ne_zero
  have p0 := rowPhase_ne Lf.toPeriodicLift (repF hr h0)
  field_simp

include he hdiag in
/-- The factor of the product `X X → A` read from the code at the exponent `a` is `conj H(C, C)^a`. -/
theorem val_mN (a : ℕ) (C : Fin (nCls c)) :
    NumC.val (envOf L) (mN c a C) = star ((codeGauge Lf hr C * codeGauge Lf hr C) ^ a) := by
  rw [mN, NumC.val_conj, NumC.val_npow, val_hN Lf hr he hdiag C C, hdiag, mul_one]
  rfl

include hL hc he in
/-- **The phases read from the code** are the phases of the lift over those of the representatives. -/
theorem val_alphaN (x : Fin q) :
    NumC.val (envOf L) (alphaN c x) =
      Lf.rowPhase x / Lf.rowPhase (repF hr (clsN_spec Lf.toPeriodicLift hL hr hc he x).1) := by
  obtain ⟨hx, htx⟩ := clsN_spec Lf.toPeriodicLift hL hr hc he x
  have h0 : 0 < nCls c := Nat.zero_lt_of_lt hx
  have cx : Lf.rowClass (repF hr hx) = Lf.rowClass x :=
    ((twin_iff Lf.toPeriodicLift hL hc he x (repF hr hx)).mp htx).symm
  have v : NumC.val (envOf L) (alphaN c x) = D x (repF hr h0) / D (repF hr hx) (repF hr h0) := by
    simp only [alphaN, NumC.val_mul, NumC.val_inv]
    rw [div_eq_mul_inv, ← entry_val he x (repF hr h0), ← entry_val he (repF hr hx) (repF hr h0)]
    rfl
  rw [v, entry_lift Lf, entry_lift Lf, cx]
  have s0 := Lf.scale_ne_zero
  have p0 := rowPhase_ne Lf.toPeriodicLift (repF hr h0)
  have p1 := rowPhase_ne Lf.toPeriodicLift (repF hr hx)
  have k0 := core_ne Lf.toPeriodicLift (Lf.rowClass x) (Lf.rowClass (repF hr h0))
  field_simp

include hL hc he in
/-- **The class moment read from the code** at the exponent `a` is the moment of the lift at the degree `a n` over
the power of the phase of the representative. -/
theorem val_momN (a n : ℕ) (C : Fin (nCls c)) :
    NumC.val (envOf L) (momN c a n C) =
      (Lf.rowPhase (repF hr C.isLt))⁻¹ ^ (a * n) * liftMoment Lf (codeClassEquiv Lf hL hr hc he C) (a * n) := by
  rw [(momN_val Lf.toPeriodicLift hL hr hc he a n C).2, filt, hr, sum_filter_range, liftMoment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [codeClassEquiv_apply]
  by_cases ht : twinB c x (rep c C) = true
  · have hcl : Lf.rowClass x = Lf.rowClass (repF hr C.isLt) :=
      (twin_iff Lf.toPeriodicLift hL hc he x (repF hr C.isLt)).mp ht
    have hC : clsN c x = C := by
      obtain ⟨hx, htx⟩ := clsN_spec Lf.toPeriodicLift hL hr hc he x
      refine rep_inj Lf.toPeriodicLift hL hr hc he hx C.isLt ?_
      exact (twin_iff Lf.toPeriodicLift hL hc he (repF hr hx) (repF hr C.isLt)).mpr
        (((twin_iff Lf.toPeriodicLift hL hc he x (repF hr hx)).mp htx).symm.trans hcl)
    simp only [ht, hcl, ↓reduceIte]
    rw [val_alphaN Lf hL hr hc he x]
    have e : repF hr (clsN_spec Lf.toPeriodicLift hL hr hc he x).1 = repF hr C.isLt := by
      simp only [repF, hC]
    rw [e, ← pow_mul, div_pow, inv_pow, div_eq_mul_inv, mul_comm]
  · have hcl : ¬ Lf.rowClass x = Lf.rowClass (repF hr C.isLt) := fun h =>
      ht ((twin_iff Lf.toPeriodicLift hL hc he x (repF hr C.isLt)).mpr h)
    simp [ht, hcl]

/-- Twice the halved successor of `n` is `n` plus its parity. -/
theorem two_mul_half_succ (n : ℕ) : 2 * ((n + 1) / 2) = n + n % 2 := by omega

include hL hc he hdiag in
/-- **The weights read from the code** at the exponent `a` are the moments of the lift in the gauge:
`w n C = (β_C^a)^(n mod 2) ξ_{r_0}^(-an) W_C(an)`. -/
theorem val_wN (a n : ℕ) (C : Fin (nCls c)) :
    NumC.val (envOf L) (wN c a n C) = (codeGauge Lf hr C ^ a) ^ (n % 2) *
      (Lf.rowPhase (repF hr (Nat.zero_lt_of_lt C.isLt)))⁻¹ ^ (a * n) *
        liftMoment Lf (codeClassEquiv Lf hL hr hc he C) (a * n) := by
  rw [wN, NumC.val_mul, NumC.val_npow, NumC.val_npow, val_hN Lf hr he hdiag C C, hdiag, mul_one,
    val_momN Lf hL hr hc he a n C]
  have p0 := rowPhase_ne Lf.toPeriodicLift (repF hr (Nat.zero_lt_of_lt C.isLt))
  have p1 := rowPhase_ne Lf.toPeriodicLift (repF hr C.isLt)
  have hgξ : codeGauge Lf hr C * (Lf.rowPhase (repF hr C.isLt))⁻¹ =
      (Lf.rowPhase (repF hr (Nat.zero_lt_of_lt C.isLt)))⁻¹ := by
    rw [codeGauge]
    field_simp
  rw [← pow_two, ← pow_mul, ← pow_mul, show 2 * (a * ((n + 1) / 2)) = a * n + a * (n % 2) by
    rw [mul_left_comm, two_mul_half_succ, mul_add], pow_add, pow_mul (codeGauge Lf hr C) a (n % 2), ← hgξ,
    mul_pow]
  ring

/-- The gauge of a code class is a root of unity. -/
theorem codeGauge_tor (C : Fin (nCls c)) : Tor (codeGauge Lf hr C) :=
  (show Tor _ from Lf.rowPhase_torsion _).div (show Tor _ from Lf.rowPhase_torsion _)

/-- The gauge of every code class is unimodular: its conjugate is its inverse. -/
theorem codeGauge_star (C : Fin (nCls c)) : star (codeGauge Lf hr C) = (codeGauge Lf hr C)⁻¹ :=
  (codeGauge_tor Lf hr C).star_eq_inv

/-- The gauge of every code class is nonzero. -/
theorem codeGauge_ne_zero (C : Fin (nCls c)) : codeGauge Lf hr C ≠ 0 := by
  intro h
  have := (codeGauge_tor Lf hr C).star_mul_self
  rw [h, mul_zero] at this
  exact zero_ne_one this

/-- **The palette data of the lift on the code classes at the exponent `a`**, without gauge: the power `K^a` of the
core of the lift, the factor one, and the moments at the degrees `a n` over the power of the phase of the first
representative. -/
def liftPalData (a : ℕ) : PalData (Fin (nCls c)) where
  H C C' := Lf.core (codeClassEquiv Lf hL hr hc he C) (codeClassEquiv Lf hL hr hc he C') ^ a
  m _ := 1
  w n C := (Lf.rowPhase (repF hr (Nat.zero_lt_of_lt C.isLt)))⁻¹ ^ (a * n) *
    liftMoment Lf (codeClassEquiv Lf hL hr hc he C) (a * n)

include hdiag in
/-- **The palette data read from the code at the exponent `a` are those of the lift at the exponent `a` in the gauge
`β^a` of the representatives.** -/
theorem valData_eq_gauge (a : ℕ) :
    valData c (envOf L) a = (liftPalData Lf hL hr hc he a).gauge fun C => codeGauge Lf hr C ^ a := by
  have hH : ∀ C C' : Fin (nCls c), NumC.val (envOf L) (NumC.npow (hN c C C') a) =
      codeGauge Lf hr C ^ a * codeGauge Lf hr C' ^ a * (liftPalData Lf hL hr hc he a).H C C' := fun C C' => by
    rw [NumC.val_npow, val_hN Lf hr he hdiag C C', mul_pow, mul_pow]
    rfl
  have hm : ∀ C : Fin (nCls c), NumC.val (envOf L) (mN c a C) =
      (codeGauge Lf hr C ^ a)⁻¹ ^ 2 * (liftPalData Lf hL hr hc he a).m C := fun C => by
    rw [val_mN Lf hr he hdiag a C, star_pow, star_mul', codeGauge_star]
    simp only [liftPalData, mul_one, ← inv_pow, ← mul_pow, pow_two]
  have hw : ∀ (n : ℕ) (C : Fin (nCls c)), NumC.val (envOf L) (wN c a n C) =
      (codeGauge Lf hr C ^ a) ^ (n % 2) * (liftPalData Lf hL hr hc he a).w n C := fun n C => by
    rw [val_wN Lf hL hr hc he hdiag a n C, mul_assoc]
    rfl
  simp only [valData, PalData.gauge]
  congr 1
  · funext C C'
    exact hH C C'
  · funext C
    exact hm C
  · funext n C
    exact hw n C

include hdiag in
/-- **The digit product of the palette data read from the code at digit exponents** is the digit product of the
palette data of the lift at the same exponents in the product gauge. -/
theorem repData_valData_eq_gauge {d : ℕ} (e : Fin d → ℕ) :
    (repData fun t => valData c (envOf L) (e t)) =
      (repData fun t => liftPalData Lf hL hr hc he (e t)).gauge fun b => ∏ t, codeGauge Lf hr (b t) ^ e t := by
  simp only [valData_eq_gauge Lf hL hr hc he hdiag]
  rw [repData_gauge]

/-- The product gauge of a replicated colour at digit exponents. -/
def repGauge {d : ℕ} (e : Fin d → ℕ) (b : Fin d → Fin (nCls c)) : ℂ := ∏ t, codeGauge Lf hr (b t) ^ e t

/-- Every representative gauge is unimodular: its conjugate is its inverse. -/
theorem repGauge_star {d : ℕ} (e : Fin d → ℕ) (b : Fin d → Fin (nCls c)) :
    star (repGauge Lf hr e b) = (repGauge Lf hr e b)⁻¹ := by
  simp only [repGauge, star_prod, star_pow, codeGauge_star, inv_pow, Finset.prod_inv_distrib]

/-- Every representative gauge is nonzero. -/
theorem repGauge_ne_zero {d : ℕ} (e : Fin d → ℕ) (b : Fin d → Fin (nCls c)) : repGauge Lf hr e b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ (codeGauge_ne_zero Lf hr (b t))

include hdiag in
/-- **The literal palette in the gauge of the representatives** (Section 43): every literal slot of the palette
is the flat matrix of the primitive state of the replicated palette data of the lift, multiplied by the product
gauge at the colours of the odd sort of its word. -/
theorem palState_gaugeAt [NeZero (nCls c)] (i idx j : ℕ) (hidx : idx < (palStateAt pf c i).1)
    (hj : j < (palStateAt pf c i).2.1) :
    NumC.val (envOf L) (Shape.lnum (palStateAt pf c i).2.2 idx j) =
      SymPlGH.Decision.Diagram.flat (C := Fin (ordDegAt pf c) → Fin (nCls c)) (lenI i) 0
        (fun ys _ => gaugeL (repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)
            (((genOf (i / 2)).srcA (decide (i % 2 = 1))).reverse ++ (genOf (i / 2)).tgtA (decide (i % 2 = 1))) ys *
          sigmaA (repData fun t : Fin (ordDegAt pf c) => liftPalData Lf hL hr hc he (ordExpAt pf c t)) (genOf (i / 2))
            (decide (i % 2 = 1)) ys [])
        idx j := by
  rw [palState_litAt pf c (envOf L) i idx j hidx hj]
  show _ = SymPlGH.Decision.Diagram.flat (C := Fin (ordDegAt pf c) → Fin (nCls c)) (lenI i) 0 _ idx j
  rw [show ordRepAt pf c (envOf L) = _ from
    repData_valData_eq_gauge Lf hL hr hc he hdiag fun t : Fin (ordDegAt pf c) => ordExpAt pf c t]
  refine congrFun (congrFun (SymPlGH.Decision.Diagram.flat_congr fun ys _ hys _ => ?_) idx) j
  exact sigmaA_gauge (repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t) _ (repGauge_star Lf hr _)
    (repGauge_ne_zero Lf hr _) _ _ ys (by rw [hys, lenI_eq])

end Values

section Tuple

/-- **The moments of a tuple lift factor** (Section 43: summing the resulting monomials over a tuple class gives the
displayed weight by distributing the sums, with the **same** `n,j` at every digit): if the rows of `L'` are the
tuples of rows of `Lf`, its classes the tuples of classes and its phases the products of the powers `ξ^{e_t}` of the
phases, every moment of `L'` at the degree `n` is the product of the moments of `Lf` at the degrees `e_t n`. -/
theorem liftMoment_tuple {q q' : ℕ} {D : Fin q → Fin q → ℂ} {D' : Fin q' → Fin q' → ℂ} (Lf : OrdinaryLift D)
    (L' : OrdinaryLift D') {d : ℕ} (e : Fin d → ℕ) (dq : Fin q' ≃ (Fin d → Fin q))
    (dc : Fin L'.order ≃ (Fin d → Fin Lf.order)) (hcls : ∀ x, dc (L'.rowClass x) = fun t => Lf.rowClass (dq x t))
    (hph : ∀ x, L'.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ e t) (a : Fin L'.order) (n : ℕ) :
    liftMoment L' a n = ∏ t, liftMoment Lf (dc a t) (e t * n) := by
  unfold liftMoment
  rw [Fintype.prod_sum, ← dq.symm.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hc : L'.rowClass (dq.symm f) = a ↔ ∀ t, Lf.rowClass (f t) = dc a t := by
    rw [← dc.injective.eq_iff, hcls, Equiv.apply_symm_apply, funext_iff]
  by_cases h : ∀ t, Lf.rowClass (f t) = dc a t
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hc.mpr h)), hph, Equiv.apply_symm_apply, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [ite_eq_left_of_eq_true _ _ (eq_true (h t)), pow_mul]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hc.mp h))]
    obtain ⟨t, ht⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right_of_eq_false _ _ (eq_false ht))).symm

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  (hdiag : ∀ a, Lf.core a a = 1)

/-- **The digit product of the palette data of the lift is the palette data of a tuple lift** (Section 43:
`S_λ` is again symmetric Hadamard with diagonal one by the embedded identities, and the diagonal roots in the
construction of `S` may likewise be taken in product form): at a lift `Lr` whose rows, classes, phases and
core are the tuples of rows, the tuples of classes, the products of the powers `ξ^{e_t}` of the phases and the
products of the powers `K^{e_t}` of the core of `Lf`, the digit product of `liftPalData` at the exponents `e`
at a tuple of code classes is the core of `Lr`, the factor one, and the moment of `Lr` over the power
`ξ_{r_0}^{-(Σ e) n}`, at the class of the tuple. -/
theorem repData_liftPalData_tuple {d : ℕ} (e : Fin d → ℕ) {q' : ℕ} {D' : Fin q' → Fin q' → ℂ}
    (Lr : OrdinaryLift D') (dq : Fin q' ≃ (Fin d → Fin q)) (dc : Fin Lr.order ≃ (Fin d → Fin Lf.order))
    (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t))
    (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ e t)
    (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ e t) (h0 : 0 < nCls c)
    (a b : Fin d → Fin (nCls c)) (n : ℕ) :
    (repData fun t => liftPalData Lf hL hr hc he (e t)).H a b =
        Lr.core (dc.symm fun t => codeClassEquiv Lf hL hr hc he (a t))
          (dc.symm fun t => codeClassEquiv Lf hL hr hc he (b t)) ∧
      (repData fun t => liftPalData Lf hL hr hc he (e t)).m a = 1 ∧
      (repData fun t => liftPalData Lf hL hr hc he (e t)).w n a =
        (Lf.rowPhase (repF hr h0))⁻¹ ^ ((∑ t, e t) * n) *
          liftMoment Lr (dc.symm fun t => codeClassEquiv Lf hL hr hc he (a t)) n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hcore, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  · simp [repData, liftPalData]
  · rw [liftMoment_tuple Lf Lr e dq dc hcls hph, Equiv.apply_symm_apply]
    have e' : ∀ t, (liftPalData Lf hL hr hc he (e t)).w n (a t) =
        (Lf.rowPhase (repF hr h0))⁻¹ ^ (e t * n) * liftMoment Lf (codeClassEquiv Lf hL hr hc he (a t)) (e t * n) :=
      fun _ => rfl
    show ∏ t, (liftPalData Lf hL hr hc he (e t)).w n (a t) = _
    rw [Finset.prod_congr rfl fun t _ => e' t, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_mul]

/-- **The palette data of a lift on its own classes**: the core, the factor one, and the moments times the
powers of `κ`. -/
def PalData.ofLift {q' : ℕ} {D' : Fin q' → Fin q' → ℂ} (Lr : OrdinaryLift D') (κ : ℂ) : PalData (Fin Lr.order) where
  H := Lr.core
  m _ := 1
  w n a := κ ^ n * liftMoment Lr a n

/-- The class of a tuple lift of a tuple of code classes. -/
def tupleClass {d q' : ℕ} {D' : Fin q' → Fin q' → ℂ} (Lr : OrdinaryLift D')
    (dc : Fin Lr.order ≃ (Fin d → Fin Lf.order)) (a : Fin d → Fin (nCls c)) : Fin Lr.order :=
  dc.symm fun t => codeClassEquiv Lf hL hr hc he (a t)

/-- The tuple class map of the lift is injective. -/
theorem tupleClass_injective {d q' : ℕ} {D' : Fin q' → Fin q' → ℂ} (Lr : OrdinaryLift D')
    (dc : Fin Lr.order ≃ (Fin d → Fin Lf.order)) : Function.Injective (tupleClass Lf hL hr hc he Lr dc) := by
  intro a b h
  funext t
  exact (codeClassEquiv Lf hL hr hc he).injective (congrFun (dc.symm.injective h) t)

/-- **The digit product of the palette data of the lift is the palette data of the tuple lift on the tuple
classes** (Section 43). -/
theorem repData_liftPalData_eq {d : ℕ} (e : Fin d → ℕ) {q' : ℕ} {D' : Fin q' → Fin q' → ℂ} (Lr : OrdinaryLift D')
    (dq : Fin q' ≃ (Fin d → Fin q)) (dc : Fin Lr.order ≃ (Fin d → Fin Lf.order))
    (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t))
    (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ e t)
    (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ e t) (h0 : 0 < nCls c) :
    (repData fun t => liftPalData Lf hL hr hc he (e t)) =
      (PalData.ofLift Lr ((Lf.rowPhase (repF hr h0))⁻¹ ^ ∑ t, e t)).comap (tupleClass Lf hL hr hc he Lr dc) := by
  have h := fun a b n => repData_liftPalData_tuple Lf hL hr hc he e Lr dq dc hcls hph hcore h0 a b n
  refine PalData.ext' (fun a b => (h a b 0).1) (fun a => (h a a 0).2.1) fun n a => ?_
  rw [(h a a n).2.2]
  simp only [PalData.comap, PalData.ofLift, tupleClass]
  rw [← pow_mul]

include hdiag in
/-- **The literal palette as the palette of the tuple lift** (Section 43: the parity palette of this lift is
exactly the synchronized replica): every literal slot of the palette is the flat matrix of the primitive state
of the palette of the tuple lift `Lr` at the tuple classes of its colours, times the product gauge at the
colours of the odd sort of its word. -/
theorem palState_tupleLiftAt [NeZero (nCls c)] {q' : ℕ} {D' : Fin q' → Fin q' → ℂ} (Lr : OrdinaryLift D')
    (dq : Fin q' ≃ (Fin (ordDegAt pf c) → Fin q)) (dc : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin Lf.order))
    (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t))
    (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ ordExpAt pf c t)
    (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ ordExpAt pf c t)
    (i idx j : ℕ) (hidx : idx < (palStateAt pf c i).1) (hj : j < (palStateAt pf c i).2.1) :
    NumC.val (envOf L) (Shape.lnum (palStateAt pf c i).2.2 idx j) =
      SymPlGH.Decision.Diagram.flat (C := Fin (ordDegAt pf c) → Fin (nCls c)) (lenI i) 0
        (fun ys _ => gaugeL (repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)
            (((genOf (i / 2)).srcA (decide (i % 2 = 1))).reverse ++ (genOf (i / 2)).tgtA (decide (i % 2 = 1))) ys *
          sigmaA (PalData.ofLift Lr ((Lf.rowPhase (repF hr (Nat.pos_of_neZero (nCls c))))⁻¹ ^
              ∑ t : Fin (ordDegAt pf c), ordExpAt pf c t))
            (genOf (i / 2)) (decide (i % 2 = 1)) (ys.map (tupleClass Lf hL hr hc he Lr dc)) [])
        idx j := by
  rw [palState_gaugeAt pf Lf hL hr hc he hdiag i idx j hidx hj,
    repData_liftPalData_eq Lf hL hr hc he (fun t : Fin (ordDegAt pf c) => ordExpAt pf c t) Lr dq dc hcls hph hcore
      (Nat.pos_of_neZero (nCls c))]
  refine congrFun (congrFun (SymPlGH.Decision.Diagram.flat_congr fun ys _ hys _ => ?_) idx) j
  rw [sigmaA_comap _ (tupleClass_injective Lf hL hr hc he Lr dc) _ _ ys (by rw [hys, lenI_eq])]

end Tuple

end SymPlGH.Decision.Compile.Bal.OrdPal
