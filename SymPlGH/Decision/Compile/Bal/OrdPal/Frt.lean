module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Tables
public import SymPlGH.Decision.Compile.Bal.Checks
public import SymPlGH.Decision.ReplicaFlat
public import SymPlGH.Decision.Mixed.Pass
public import SymPlGH.FiniteType.ExactPowers
public import SymPlGH.FiniteType.SortedCriterion
public import SymPlGH.Decision.Compile.Bal.RowsSpec
public import SymPlGH.Decision.Mixed.Pairs
public import SymPlGH.Decision.Arithmetic.MixedDigits
public import SymPlGH.Decision.ReplicaDatum.OrdinaryMixed

/-!
# FRT from the tested span of the ordinary branch

See Sections 41 and 43. A set `T` of flat matrices on the tested word
`A A` of the replica with `p + 1 = ordDeg c` digits passes the linear tests at the coordinate pairs
`mixedPairs k p` of the code (`htest`, `k` classes), and the drawn table of every two-mark graph whose
marks have degree `(l/2) h_S` — the conjugate of the digit product of the class tables at the digit
exponents `λ_t` (edge `H'^{λ_t}` and the class moments of the `λ_t`-th powers of the phases), as a state
on `A A` — lies in the span of `T` (`hcont`). Then the sheet has FRT (`ordOdd_frt_of_drawn`), by
`ordinary_frt_of_replica_span_star` with the class tables of `exact_table_classes`, their representatives
over `ℚ(ζ_l)` (`classTable_field`: the digit-`t` class table reads the twist `σ_{λ_t}` of the
representative) and the digit factorization `gval_repBy`.

The literal coordinates of the replicated colours are their digits (`replicaNum_val`); by `idx_two` the
positions of the replica tuples (`posRep`) are the coordinate pairs of the tests (`posRep_mixedPairs_mem`,
and `posRep_mem` for identical copies), and every coordinate pair of the mixed tests is the pair of positions of a
head and a tail tuple (`mixedPairs_posRep`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest SymPlGH.Assembly
open SymPlGH.Decision.Diagram SymPlGH.Decision.Replica SymPlGH.Decision.Compile
open PlanarHom SymPlGH
open scoped BigOperators Classical

/-! ### Digits -/

/-- Appending `z` to a digit list multiplies its index by `a` and adds `z`. -/
theorem tupleIdx_snoc (a : ℕ) (l : List ℕ) (z : ℕ) : tupleIdx a (l ++ [z]) = tupleIdx a l * a + z := by
  rw [tupleIdx_append_eq]; simp [tupleIdx]

/-- The index of a tuple of `d` digits below `k` is below `k^d`. -/
theorem tupleIdx_ofFn_lt {k : ℕ} (hk : 0 < k) : ∀ {d : ℕ} (f : Fin d → Fin k),
    tupleIdx k (List.ofFn fun t => (f t : ℕ)) < k ^ d
  | 0, _ => by simp [tupleIdx]
  | d + 1, f => by
    rw [List.ofFn_succ', List.concat_eq_append, tupleIdx_snoc]
    have ih := tupleIdx_ofFn_lt hk (fun t => f t.castSucc)
    have hl := (f (Fin.last d)).isLt
    have h2 : (tupleIdx k (List.ofFn fun t : Fin d => (f t.castSucc : ℕ)) + 1) * k ≤ k ^ d * k :=
      Nat.mul_le_mul_right _ ih
    rw [pow_succ]
    nlinarith

/-- The digits of the index of a tuple recover the tuple. -/
theorem digit_tupleIdx {k : ℕ} (hk : 0 < k) : ∀ {d : ℕ} (f : Fin d → Fin k) (t : Fin d),
    tupleIdx k (List.ofFn fun t => (f t : ℕ)) / k ^ (d - 1 - t) % k = f t
  | 0, _, t => t.elim0
  | d + 1, f, t => by
    rw [List.ofFn_succ', List.concat_eq_append, tupleIdx_snoc]
    set T := tupleIdx k (List.ofFn fun t : Fin d => (f t.castSucc : ℕ))
    have hl := (f (Fin.last d)).isLt
    by_cases ht : (t : ℕ) = d
    · have : t = Fin.last d := Fin.ext ht
      subst this
      simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
    · have htd : (t : ℕ) < d := by omega
      have e : d + 1 - 1 - t = (d - 1 - t) + 1 := by omega
      rw [e, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_comm T k, Nat.mul_add_div hk,
        Nat.div_eq_of_lt hl, Nat.add_zero]
      exact digit_tupleIdx hk (fun s : Fin d => f s.castSucc) ⟨t, htd⟩

/-- **The number of a replicated colour** is the number of its digits. -/
theorem replicaNum_val {d k : ℕ} (hk : 0 < k) (f : Fin d → Fin k) :
    ((ColNum.num (C := Fin d → Fin k)) f : ℕ) = tupleIdx k (List.ofFn fun t => (f t : ℕ)) := by
  have hlt : tupleIdx k (List.ofFn fun t => (f t : ℕ)) < Fintype.card (Fin d → Fin k) := by
    rw [card_rep]; exact tupleIdx_ofFn_lt hk f
  have : (ColNum.num (C := Fin d → Fin k)).symm ⟨_, hlt⟩ = f := by
    funext t
    apply Fin.ext
    rw [replicaNum_symm_apply' d k _ hlt t]
    exact digit_tupleIdx hk f t
  have h2 := (Equiv.symm_apply_eq _).mp this
  rw [← h2]

/-- The flat number of a pair of replicated colours. -/
theorem idx_two {d k : ℕ} [NeZero k] (a b : Fin d → Fin k) :
    idx (C := Fin d → Fin k) [a, b] =
      tupleIdx k ((List.ofFn fun t => (a t : ℕ)) ++ List.ofFn fun t => (b t : ℕ)) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  simp only [idx, List.length_cons, List.length_nil, pow_zero, mul_one, add_zero]
  rw [tupleIdx_append_eq, replicaNum_val hk, replicaNum_val hk, card_rep]
  simp

/-! ### Positions of the replica tuples -/

/-- The literal position of a replica tuple of pairs of classes on `A A`. -/
def posRep (d k : ℕ) [NeZero k] (w : Fin d → Fin k × Fin k) : ℕ × ℕ :=
  (idx (C := Fin d → Fin k) [fun t => (w t).1, fun t => (w t).2], 0)

/-- The code `x₁ k + x₂` of a pair in `Fin k × Fin k` is below `k²` and gives back `x₁` and `x₂` by
    division and remainder. -/
theorem pair_code {k : ℕ} (hk : 0 < k) (x : Fin k × Fin k) :
    ((x.1 : ℕ) * k + x.2) / k = x.1 ∧ ((x.1 : ℕ) * k + x.2) % k = x.2 ∧ (x.1 : ℕ) * k + x.2 < k * k := by
  have h1 := x.1.isLt; have h2 := x.2.isLt
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt h2, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
  · nlinarith

/-- **The position of the mixed head tuple** `(x, …, x, y)` of `p + 1` digits at pairs of classes is the balanced
code of its two marks. -/
theorem posRep_replicaHead {k p : ℕ} [NeZero k] (x y : Fin k × Fin k) :
    posRep (p + 1) k (replicaHead p x y) =
      (mixedHeadIdx k p ((x.1 : ℕ) * k + x.2) ((y.1 : ℕ) * k + y.2), 0) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨ax, bx, -⟩ := pair_code hk x
  obtain ⟨ay, by', -⟩ := pair_code hk y
  have h1 : (List.ofFn fun t : Fin (p + 1) => ((replicaHead p x y t).1 : ℕ)) =
      mixedHeadList p (x.1 : ℕ) (y.1 : ℕ) := ofFn_replicaHead p (fun z : Fin k × Fin k => (z.1 : ℕ)) x y
  have h2 : (List.ofFn fun t : Fin (p + 1) => ((replicaHead p x y t).2 : ℕ)) =
      mixedHeadList p (x.2 : ℕ) (y.2 : ℕ) := ofFn_replicaHead p (fun z : Fin k × Fin k => (z.2 : ℕ)) x y
  simp only [posRep, idx_two, h1, h2, mixedHeadIdx, ax, bx, ay, by']

/-- **The positions of the mixed replica tuples are the coordinate pairs of the mixed tests**: the head tuple
`(x, …, x, y)` and the tail tuple `(y, …, y, x)` of `p + 1` digits sit at a pair of `mixedPairs k p`. -/
theorem posRep_mixedPairs_mem {k p : ℕ} [NeZero k] (x y : Fin k × Fin k) :
    (posRep (p + 1) k (replicaHead p x y), posRep (p + 1) k (replicaTail p x y)) ∈ mixedPairs k p := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [replicaTail_eq, posRep_replicaHead, posRep_replicaHead]
  exact mem_mixedPairs (pair_code hk x).2.2 (pair_code hk y).2.2

/-- **Every coordinate pair of the mixed tests is the pair of positions of a head and a tail tuple.** -/
theorem mixedPairs_posRep {k p : ℕ} [NeZero k] {w : (ℕ × ℕ) × (ℕ × ℕ)} (hw : w ∈ mixedPairs k p) :
    ∃ x y : Fin k × Fin k, w = (posRep (p + 1) k (replicaHead p x y), posRep (p + 1) k (replicaTail p x y)) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨x, hx, y, hy, rfl⟩ := mixedPairs_mem hw
  have hxd : x / k < k := Nat.div_lt_of_lt_mul hx
  have hyd : y / k < k := Nat.div_lt_of_lt_mul hy
  refine ⟨(⟨x / k, hxd⟩, ⟨x % k, Nat.mod_lt x hk⟩), (⟨y / k, hyd⟩, ⟨y % k, Nat.mod_lt y hk⟩), ?_⟩
  rw [replicaTail_eq, posRep_replicaHead, posRep_replicaHead]
  simp only [Nat.div_add_mod']

/-! ### FRT -/

/-- **Soundness from the tested span with conjugate readings**: as `ordinary_frt_of_replica_span`, with
the mixed replica of a representative over `ℚ(ζ_N)` of the conjugate class table read in the span. -/
theorem ordinary_frt_of_replica_span_star {q : ℕ} (P : SymPlGH.GHStatement.Presentation q)
    (hS : (EdgeProblem.ordinary P).IsSheet) {N p : ℕ} {lam : Fin (p + 1) → ℕ}
    (hlam : SymPlGH.Decision.Arithmetic.DetectsTorsion N lam) {α : Type}
    (pos : (Fin (p + 1) → α × α) → ℕ × ℕ) (T : Set FM)
    (htest : ∀ v ∈ T, ∀ x y : α × α,
      v (pos (replicaHead p x y)).1 (pos (replicaHead p x y)).2 =
        v (pos (replicaTail p x y)).1 (pos (replicaTail p x y)).2)
    (m : ℕ)
    (hdiag : ∀ t ∈ SymPlGH.FiniteType.ordinaryExactTables (Matrix.of P.interaction.table)
        ((m + 1) * (EdgeProblem.ordinary P).sheetPeriod hS),
      ∃ F ∈ Submodule.span ℂ T, ∃ (τ : α × α → ℂ) (φ : α × α → SymPlGH.Decision.Arithmetic.cycField N)
        (π : Fin q → α) (κ c c' : ℂ), κ ≠ 0 ∧ c ≠ 0 ∧ c' ≠ 0 ∧ (∀ z, star (τ z) = κ * (φ z : ℂ)) ∧
        (∀ w, F (pos w).1 (pos w).2 = c * mixedReplica N lam φ w) ∧
        ∀ x y, P.field.complexEmbedding (t x y) = c' * τ (π x, π y)) :
    (EdgeProblem.ordinary P).FRT := by
  rw [EdgeProblem.frt_iff_exactFlat_isSheet _ hS]
  show SymPlGH.FiniteType.OrdinaryExactFlat (Matrix.of P.interaction.table) _
  refine SymPlGH.FiniteType.OrdinaryExactFlat.of_mul m fun t ht => ?_
  have h1 := hdiag t ht
  obtain ⟨F, hF, τ, φ, π, κ, c, c', hκ, hc, hc', hτ, hread, hpull⟩ := h1
  refine hasTorsionRatios_of_pullback P.field.complexEmbedding t τ π hc' hpull ?_
  have hst := hasTorsionRatios_of_mixedSpan_scaled hlam (posReadAt pos) (fun v hv x y => htest v hv x y) hF φ hc
    (funext fun w => by rw [posReadAt_apply, hread, Pi.smul_apply, smul_eq_mul]) hκ hτ
  intro i j hi hj
  have h := hst i j (by simpa using hi) (by simpa using hj)
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
  have := congrArg (starRingEnd ℂ) hpow
  simpa [map_div₀, map_pow] using this

/-- The sheet period of an ordinary sheet is even. -/
theorem sheetPeriod_even {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet) :
    2 ∣ (EdgeProblem.ordinary P).sheetPeriod hS := by
  show 2 ∣ (Classical.choice hS).period
  exact (Classical.choice hS).toPeriodicLift.period_even.two_dvd

/-- Half the period `ordL c` is positive. -/
theorem ordL_half_posAt (c : SheetCode) : 0 < ordLAt pf c / 2 := by have := (ordLAt_even_one_lt pf c).2; omega

/-- `ordL_half_posAt` at the period of the procedure. -/
theorem ordL_half_pos (c : SheetCode) : 0 < ordL c / 2 :=
  ordL_half_posAt codePeriod (c := c)

/-! ### The class table over `ℚ(ζ_l)` -/

section Field

open SymPlGH.Decision.Arithmetic SymPlGH.Decision.ReplicaDatum

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase)

include hL in
/-- A value of the code of finite order is an `l`-th root of unity. -/
theorem val_pow_ordL (a : NumC) (ht : Tor (NumC.val (envOf L) a)) : NumC.val (envOf L) a ^ ordL c = 1 := by
  rw [ordL_eq c, pow_mul', val_pow_half hL a ht, one_pow]

include Lf hL hr hc he hcl hph in
/-- **The class table over `ℚ(ζ_l)`** (Section 43: all entries of this palette and of the normalized lift belong to
`ℚ(ζ_l)`; Lemma 41.2): the two-mark class table with edge `H'` and the class moments is the reading of a
table `g` over `ℚ(ζ_l)`, and at every exponent `a` coprime to `l` the twist `σ_a` of `g` reads the two-mark class
table at the `a`-th powers of the edge and of the phases. -/
theorem classTable_fieldAt {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E) :
    ∃ g : (Fin 2 → Fin (nCls c)) → cycField (ordLAt pf c),
      (∀ x, (g x : ℂ) = Negative.gval G (Matrix.of fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C'))
          (fun v C => NumC.val (envOf L) (momN c 1 (G.degree (.inr v)) C)) x) ∧
      ∀ a : ℕ, a.Coprime (ordLAt pf c) → ∀ x, ((cycTwist (ordLAt pf c) a (g x) : cycField (ordLAt pf c)) : ℂ) =
        Negative.gval G (Matrix.of fun C C' : Fin (nCls c) => NumC.val (envOf L) (NumC.npow (hN c C C') a))
          (fun v C => NumC.val (envOf L) (momN c a (G.degree (.inr v)) C)) x := by
  have hl : 0 < ordLAt pf c := by have := (ordLAt_even_one_lt pf c).2; omega
  have hH : ∀ C C' : Fin (nCls c), NumC.val (envOf L) (hN c C C') ^ ordLAt pf c = 1 := fun C C' =>
    hN_pow_ordLAt pf Lf hL hr he hcl hph C.isLt C'.isLt
  have hα : ∀ z : Fin q, NumC.val (envOf L) (alphaN c z) ^ ordLAt pf c = 1 := fun z =>
    alpha_pow_ordLAt pf Lf hL hr hc he hcl hph z
  obtain ⟨HF, hHF⟩ : ∃ HF : Matrix (Fin (nCls c)) (Fin (nCls c)) (cycField (ordLAt pf c)),
      ∀ C C', (HF C C' : ℂ) = NumC.val (envOf L) (hN c C C') :=
    ⟨Matrix.of fun C C' => ⟨_, mem_cycField hl (hH C C')⟩, fun _ _ => rfl⟩
  obtain ⟨αF, hαF⟩ : ∃ αF : Fin q → cycField (ordLAt pf c), ∀ z, (αF z : ℂ) = NumC.val (envOf L) (alphaN c z) :=
    ⟨fun z => ⟨_, mem_cycField hl (hα z)⟩, fun _ => rfl⟩
  have hHF1 : ∀ C C', HF C C' ^ ordLAt pf c = 1 := fun C C' => Subtype.ext (by
    rw [IntermediateField.coe_pow, hHF, IntermediateField.coe_one]; exact hH C C')
  have hαF1 : ∀ z, αF z ^ ordLAt pf c = 1 := fun z => Subtype.ext (by
    rw [IntermediateField.coe_pow, hαF, IntermediateField.coe_one]; exact hα z)
  obtain ⟨wF, hwF⟩ : ∃ wF : V → Fin (nCls c) → cycField (ordLAt pf c), ∀ v C,
      wF v C = ∑ z, if clsOf Lf hr hc hL he z = C then αF z ^ G.degree (.inr v) else 0 := ⟨_, fun _ _ => rfl⟩
  have hw1 : ∀ v C, ((wF v C : cycField (ordLAt pf c)) : ℂ) =
      NumC.val (envOf L) (momN c 1 (G.degree (.inr v)) C) := by
    intro v C
    rw [← fiber_momN Lf hL hr hc he 1 (G.degree (.inr v)) C, hwF, IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : clsOf Lf hr hc hL he z = C
    · simp only [h, ↓reduceIte, IntermediateField.coe_pow, hαF, pow_one]
    · simp only [h, ↓reduceIte, IntermediateField.coe_zero]
  have hwa : ∀ a, a.Coprime (ordLAt pf c) → ∀ v C, ((cycTwist (ordLAt pf c) a (wF v C) : cycField (ordLAt pf c)) : ℂ) =
      NumC.val (envOf L) (momN c a (G.degree (.inr v)) C) := by
    intro a ha v C
    rw [← fiber_momN Lf hL hr hc he a (G.degree (.inr v)) C, hwF, map_sum, IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : clsOf Lf hr hc hL he z = C
    · simp only [h, ↓reduceIte, map_pow, cycTwist_root hl ha (hαF1 z), IntermediateField.coe_pow, hαF]
    · simp only [h, ↓reduceIte, map_zero, IntermediateField.coe_zero]
  refine ⟨fun x => Negative.gval G HF wF x, fun x => ?_, fun a ha x => ?_⟩
  · rw [show ((Negative.gval G HF wF x : cycField (ordLAt pf c)) : ℂ) =
      (cycField (ordLAt pf c)).val.toRingHom (Negative.gval G HF wF x) from rfl, gval_map]
    congr 1
    · refine Matrix.ext fun C C' => ?_
      simp only [Matrix.map_apply, Matrix.of_apply]
      exact hHF C C'
    · funext v C
      exact hw1 v C
  · rw [← gval_pow_twist hl ha G HF hHF1 wF x, show ((Negative.gval G (HF.map (· ^ a))
      (fun v C => cycTwist (ordLAt pf c) a (wF v C)) x : cycField (ordLAt pf c)) : ℂ) =
      (cycField (ordLAt pf c)).val.toRingHom (Negative.gval G (HF.map (· ^ a))
        (fun v C => cycTwist (ordLAt pf c) a (wF v C)) x) from rfl, gval_map]
    congr 1
    · refine Matrix.ext fun C C' => ?_
      simp only [Matrix.map_apply, Matrix.of_apply, NumC.val_npow, ← hHF C C']
      exact map_pow _ _ _
    · funext v C
      exact hwa a ha v C

/-- `classTable_fieldAt` at the period of the procedure. -/
theorem classTable_field {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q) (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y)) (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase) {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E) :
    ∃ g : (Fin 2 → Fin (nCls c)) → cycField (ordL c),
      (∀ x, (g x : ℂ) = Negative.gval G (Matrix.of fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C'))
          (fun v C => NumC.val (envOf L) (momN c 1 (G.degree (.inr v)) C)) x) ∧
      ∀ a : ℕ, a.Coprime (ordL c) → ∀ x, ((cycTwist (ordL c) a (g x) : cycField (ordL c)) : ℂ) =
        Negative.gval G (Matrix.of fun C C' : Fin (nCls c) => NumC.val (envOf L) (NumC.npow (hN c C C') a))
          (fun v C => NumC.val (envOf L) (momN c a (G.degree (.inr v)) C)) x :=
  classTable_fieldAt codePeriod (q := q) (D := D) (Lf := Lf) (c := c) (L := L) (hL := hL) (hr := hr) (hc := hc) (he := he) (hcl := hcl) (hph := hph) (V := V) (E := E) (G := G)

end Field

/-- **FRT from the tested span** (for Theorem 43.4): if the linear tests at the coordinate
pairs of the mixed tests of the code hold on `T` and the drawn digit product of the class tables at the
digit exponents of every two-mark graph with marks of degree `(l/2) h_S` lies in the span of `T`, the sheet
has FRT. -/
theorem ordOdd_frt_of_drawnAt {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet)
    (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
    (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L) (c.entry x y))
    [NeZero (nCls c)] (T : Set FM)
    (htest : ∀ v ∈ T, ∀ p ∈ mixedPairs (nCls c) (SymPlGH.Decision.Arithmetic.mixedPrefix (ordLAt pf c)),
      v p.1.1 p.1.2 = v p.2.1 p.2.2)
    (hcont : ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E),
      Nonempty (OrderedBoundaryDrawing G) →
      (∀ i, G.degree (.inl i) = ordLAt pf c / 2 * (EdgeProblem.ordinary P).sheetPeriod hS) →
      flat (C := Fin (ordDegAt pf c) → Fin (nCls c)) 2 0
        (fun y _ => star (twoMarkTab G (Matrix.of fun a b : Fin (ordDegAt pf c) → Fin (nCls c) =>
            ∏ t : Fin (ordDegAt pf c), NumC.val (envOf L) (NumC.npow (hN c (a t) (b t)) (ordExpAt pf c t)))
          (fun v col => ∏ t : Fin (ordDegAt pf c), NumC.val (envOf L) (momN c (ordExpAt pf c t) (G.degree (.inr v)) (col t)))
          y)) ∈
        Submodule.span ℂ T) :
    (EdgeProblem.ordinary P).FRT := by
  have hl : 0 < ordLAt pf c := by have := (ordLAt_even_one_lt pf c).2; omega
  have hl1 : 1 < ordLAt pf c := by have := ordL_half_posAt pf c; have := ordL_eqAt pf c; omega
  have hev : Even (ordLAt pf c) := even_iff_two_dvd.mpr ⟨_, ordL_eqAt pf c⟩
  have hcop : ∀ i, (SymPlGH.Decision.Arithmetic.mixedExp (ordLAt pf c) i).Coprime (ordLAt pf c) :=
    SymPlGH.Decision.Arithmetic.mixedExp_coprime hl1
  have hm : ordLAt pf c / 2 - 1 + 1 = ordLAt pf c / 2 := Nat.sub_add_cancel (ordL_half_posAt pf c)
  refine ordinary_frt_of_replica_span_star P hS (SymPlGH.Decision.Arithmetic.detectsTorsion_mixedExp hl hev)
    (posRep (SymPlGH.Decision.Arithmetic.mixedPrefix (ordLAt pf c) + 1) (nCls c)) T
    (fun v hv x y => htest v hv _ (posRep_mixedPairs_mem x y)) (ordLAt pf c / 2 - 1) fun t ht => ?_
  rw [hm] at ht
  have hh : ordLAt pf c / 2 * (EdgeProblem.ordinary P).sheetPeriod hS % ordLAt pf c = 0 := by
    obtain ⟨u, hu⟩ := sheetPeriod_even P hS
    rw [hu, ordL_eqAt pf c]
    simp [Nat.mul_mod_right, show ordLAt pf c / 2 * (2 * u) = 2 * (ordLAt pf c / 2) * u by ring]
  have hcl : Lf.colClass = Lf.rowClass := Lf.class_eq.symm
  have hph : Lf.colPhase = Lf.rowPhase := Lf.phase_eq.symm
  have h1 := exact_table_classesAt pf Lf.toPeriodicLift hL hr hc he hcl hph
    P.field.complexEmbedding (Matrix.of P.interaction.table) (fun _ _ => rfl) hh ht
  obtain ⟨V, E, hV, hE, G, hD, hdeg, htab⟩ := h1
  have h2 := classTable_fieldAt pf Lf.toPeriodicLift hL hr hc he hcl hph G
  obtain ⟨g, hg1, hgt⟩ := h2
  refine ⟨_, hcont V E G hD hdeg,
    fun p => Negative.gval G (Matrix.of fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C'))
      (fun v C => NumC.val (envOf L) (momN c 1 (G.degree (.inr v)) C)) ![p.1, p.2],
    fun p => SymPlGH.Decision.Arithmetic.cycConj (ordLAt pf c) (g ![p.1, p.2]),
    clsOf Lf.toPeriodicLift hr hc hL he, 1, 1, NumC.val (envOf L) (c0N c) ^ Fintype.card E, one_ne_zero,
    one_ne_zero, ?_, fun z => ?_, fun w => ?_, fun x y => htab x y⟩
  · have h0 : 0 < nCls c := Nat.pos_of_ne_zero (NeZero.ne _)
    refine pow_ne_zero _ ?_
    rw [show c0N c = c.entry (repF hr h0) (repF hr h0) from rfl, entry_val he]
    exact D_ne Lf.toPeriodicLift _ _
  · rw [one_mul, SymPlGH.Decision.Arithmetic.coe_cycConj hl, hg1]
  · simp only [posRep, one_mul]
    refine (flat_apply_idx (C := Fin (ordDegAt pf c) → Fin (nCls c)) (m := 2) (n := 0) _
      [fun t => (w t).1, fun t => (w t).2] [] rfl rfl).trans ?_
    simp only [twoMarkTab]
    rw [gval_repBy G (fun t C C' => NumC.val (envOf L) (NumC.npow (hN c C C') (ordExpAt pf c t)))
      (fun t v C => NumC.val (envOf L) (momN c (ordExpAt pf c t) (G.degree (.inr v)) C)), star_prod,
      mixedReplica_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [SymPlGH.Decision.Arithmetic.cycTwist_cycConj hl (hcop i), SymPlGH.Decision.Arithmetic.coe_cycConj hl,
      hgt _ (hcop i)]
    rfl

/-- `ordOdd_frt_of_drawnAt` at the period of the procedure. -/
theorem ordOdd_frt_of_drawn {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet)
    (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
    (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L) (c.entry x y))
    [NeZero (nCls c)] (T : Set FM)
    (htest : ∀ v ∈ T, ∀ p ∈ mixedPairs (nCls c) (SymPlGH.Decision.Arithmetic.mixedPrefix (ordL c)),
      v p.1.1 p.1.2 = v p.2.1 p.2.2)
    (hcont : ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E),
      Nonempty (OrderedBoundaryDrawing G) →
      (∀ i, G.degree (.inl i) = ordL c / 2 * (EdgeProblem.ordinary P).sheetPeriod hS) →
      flat (C := Fin (ordDeg c) → Fin (nCls c)) 2 0
        (fun y _ => star (twoMarkTab G (Matrix.of fun a b : Fin (ordDeg c) → Fin (nCls c) =>
            ∏ t : Fin (ordDeg c), NumC.val (envOf L) (NumC.npow (hN c (a t) (b t)) (ordExp c t)))
          (fun v col => ∏ t : Fin (ordDeg c), NumC.val (envOf L) (momN c (ordExp c t) (G.degree (.inr v)) (col t)))
          y)) ∈
        Submodule.span ℂ T) :
    (EdgeProblem.ordinary P).FRT :=
  ordOdd_frt_of_drawnAt codePeriod (q := q) (P := P) (hS := hS) (Lf := Lf) (c := c) (L := L) (hL := hL) (hr := hr) (hc := hc) (he := he) (T := T) (htest := htest) (hcont := hcont)

end SymPlGH.Decision.Compile.Bal.OrdPal
