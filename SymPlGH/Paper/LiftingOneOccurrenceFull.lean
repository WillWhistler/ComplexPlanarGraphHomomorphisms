module

public import SymPlGH.Paper.LiftingGadgetsValue
public import SymPlGH.Paper.PrintedFirstA2S11

/-!
# Lemma 11.5 (lifting one occurrence at a time) at the printed objects

In the standing hypothesis of Section 11 (`sec/11-gauss.tex`, the subsection *The standing
hypothesis, and the two parts of `D`*: the numbers `c_d`, `c'_d` are not zero, the functions `g_d`,
`g'_d` are of the form (Q) with the values `0` and `N_odd`th roots of unity, and the functions `f_d`,
`f'_d` take the values `0` and `2^t`th roots of unity), every gadget `Γ` of the two-power part `𝒲` is
realised in `Ψ`: there are a gadget `Γ↑` of `Ψ` with the same terminals and a number `s ≠ 0` with

  `Ψ(Γ↑)(ξ₁, …, ξ_k) = s ∏ θ(ξᵢ)^{j_two dᵢ} 𝒲(Γ)(x₁, …, x_k)`

at all colours `ξᵢ` of the terminals, `xᵢ` the coordinate in `[n]` of the class of `ξᵢ` and `dᵢ` the
degree of the `i`th terminal in `Γ` (`SymPlGH.Paper.lemma_11_5_printed_full`).

`Γ↑` is built as in the proof of the lemma: every edge of `Γ` becomes a bundle of `j_two` edges, and
for each entry `f_d` (`d ≢ 0`) of the list of an inner vertex `v` a piece is attached at `v`
(`exists_occurrencePiece`): a hub joined to `v` by a link and a second path, carrying `j_two` new
vertices of degree `d`, each joined to the hub by `d` equality paths.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH SymPlGH.TwoSorted SymPlGH.Paper.QuadraticPhase
open scoped BigOperators Classical

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

/-- The entries of the odd factor are `N_odd`th roots of unity. -/
theorem chi_pow_oddPeriod {N : ℕ} (hN : T.IsPeriod N) {oddPeriod t : ℕ}
    (period : N = oddPeriod * 2 ^ t) {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar)
    (Cm : Matrix (Fin n) (Fin n) Qbar) (row column : Fin T.order ≃ Fin m × Fin n) {G : Type}
    [CommGroup G] [Fintype G] (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (a b : Fin m) : χ a b ^ oddPeriod = 1 := by
  have n0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact (row ⟨0, T.order_pos⟩).2.elim0
    · exact h
  let x₀ : Fin n := ⟨0, n0⟩
  have hc := tensor (row.symm (a, x₀)) (column.symm (b, x₀))
  simp only [Equiv.apply_symm_apply] at hc
  have cN : Cm x₀ x₀ ^ N = 1 := by rw [period, mul_comm, pow_mul, innerRoots, one_pow]
  have χN : χ a b ^ N = 1 := by
    have h := hN.core_pow (row.symm (a, x₀)) (column.symm (b, x₀))
    rw [hc, mul_pow, cN, mul_one] at h
    exact h
  have χG : χ a b ^ Fintype.card G = 1 := by
    apply SymPlGH.Bridge.qbarComplexEmbedding.injective
    rw [map_pow, read, map_one, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one,
      Units.val_one]
  have oddCard : Odd (Fintype.card G) := by rwa [← Nat.card_eq_fintype_card]
  have cop : Nat.Coprime (2 ^ t) (Fintype.card G) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr oddCard)
  have hg : χ a b ^ (N.gcd (Fintype.card G)) = 1 := pow_gcd_eq_one.mpr ⟨χN, χG⟩
  rw [period, Nat.Coprime.gcd_mul_right_cancel oddPeriod cop] at hg
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left oddPeriod (Fintype.card G)
  rw [hk, pow_mul, hg, one_pow]

/-- A bundle of `J` edges reads the two-power factor at the two-power coordinates, when the odd
factor is killed by `J` and the two-power factor fixed by it. -/
theorem readSides_pow_bundle {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar)
    (Cm : Matrix (Fin n) (Fin n) Qbar) (row column : Fin T.order ≃ Fin m × Fin n)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    {J : ℕ} (J1 : 1 ≤ J) (χJ : ∀ a b, χ a b ^ J = 1) (cJ : ∀ x y, Cm x y ^ J = Cm x y)
    (s s' : Fin 2) (u w : Fin T.order) :
    readSides T.core s s' u w ^ J =
      readSides Cm s s' ((idxOf row column s) u).2 ((idxOf row column s') w).2 := by
  unfold readSides idxOf
  rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨s', rfl⟩ with rfl | rfl <;>
    simp [tensor, mul_pow, χJ, cJ, zero_pow (by omega : J ≠ 0)]

/-- A sum over the indices of the inner vertices of a function of their two-power coordinates. -/
theorem sum_twoCoords {m n : ℕ} (row column : Fin T.order ≃ Fin m × Fin n) {V : Type} [Fintype V]
    (side : V → Fin 2) (F : (V → Fin n) → Qbar) :
    ∑ β : V → Fin T.order, F (fun v => ((idxOf row column (side v)) (β v)).2) =
      (m : Qbar) ^ Fintype.card V * ∑ y : V → Fin n, F y := by
  let e : (V → Fin T.order) ≃ (V → Fin m) × (V → Fin n) :=
    (Equiv.piCongrRight fun v => idxOf row column (side v)).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have h : ∀ (α : V → Fin m) (y : V → Fin n),
      (fun v => ((idxOf row column (side v)) (e.symm (α, y) v)).2) = y := fun α y => by
    funext v
    show ((idxOf row column (side v)) ((idxOf row column (side v)).symm (α v, y v))).2 = y v
    rw [Equiv.apply_symm_apply]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end TwinnedHadamardBlock

/-- The entries of all inner vertices, with a nonzero degree, as one list. -/
def jobList {V : Type} [Fintype V] (ds : V → List ℕ) : List (V × ℕ) :=
  (Finset.univ.toList).flatMap fun v => ((ds v).filter (· ≠ 0)).map fun d => (v, d)

theorem filter_flatMap_entries {V : Type} [DecidableEq V] (ds : V → List ℕ) (L : List V)
    (nd : L.Nodup) (v : V) :
    (L.flatMap fun v => ((ds v).filter (· ≠ 0)).map fun d => (v, d)).filter (fun p => p.1 = v) =
      if v ∈ L then ((ds v).filter (· ≠ 0)).map (fun d => (v, d)) else [] := by
  induction L with
  | nil => simp
  | cons w L ih =>
    rw [List.flatMap_cons, List.filter_append, ih (List.nodup_cons.mp nd).2]
    obtain ⟨wL, -⟩ := List.nodup_cons.mp nd
    by_cases hw : w = v
    · subst hw
      rw [ite_eq_right wL, List.filter_eq_self.mpr (by simp), ite_eq_left (List.mem_cons_self), List.append_nil]
    · rw [List.filter_eq_nil_iff.mpr (by simp [hw])]
      simp [Ne.symm hw]

theorem filter_jobList {V : Type} [Fintype V] [DecidableEq V] (ds : V → List ℕ) (v : V) :
    (jobList ds).filter (fun p => p.1 = v) = ((ds v).filter (· ≠ 0)).map (fun d => (v, d)) := by
  unfold jobList
  rw [filter_flatMap_entries ds _ (Finset.nodup_toList _) v, ite_eq_left (Finset.mem_toList.mpr (Finset.mem_univ v))]

theorem list_prod_filter_ne_zero {M : Type} [CommMonoid M] (u : ℕ → M) (L : List ℕ) :
    (L.map u).prod = u 0 ^ L.count 0 * ((L.filter (· ≠ 0)).map u).prod := by
  induction L with
  | nil => simp
  | cons d L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.filter_cons, List.count_cons]
    by_cases hd : d = 0
    · subst hd
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, beq_self_eq_true,
        ite_true, pow_succ]
      ac_rfl
    · simp only [ne_eq, hd, not_false_eq_true, decide_true, ite_true, List.map_cons, List.prod_cons]
      simp only [beq_iff_eq, hd, ite_false, add_zero]
      ac_rfl

theorem list_sum_filter_ne_zero (L : List ℕ) : (L.filter (· ≠ 0)).sum = L.sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    rw [List.filter_cons, List.sum_cons]
    by_cases hd : d = 0
    · subst hd; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ih,
        zero_add]
    · simp only [ne_eq, hd, not_false_eq_true, decide_true, ite_true, List.sum_cons, ih]

/-- The degree of an old inner vertex of the lift is divisible by the period. -/
theorem dvd_lift_degree {N oddPeriod t J D : ℕ} (period : N = oddPeriod * 2 ^ t) (Npos : 0 < N)
    (hJo : oddPeriod ∣ J) (L : List ℕ) (hpos : ∀ d ∈ L, 1 ≤ d)
    (hmod : ((L.sum : ℕ) : ZMod (2 ^ t)) = (D : ZMod (2 ^ t))) :
    N ∣ J * D + (L.map fun d => (N - 1) * J + (N - 1) * (J * (d + N - 1))).sum := by
  have key : ∀ L : List ℕ, (∀ d ∈ L, 1 ≤ d) → ∃ Q : ℕ,
      (L.map fun d => (N - 1) * J + (N - 1) * (J * (d + N - 1))).sum + J * L.sum = N * Q := by
    intro L hL
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons d L ih =>
      obtain ⟨Q, hQ⟩ := ih fun d' hd' => hL d' (List.mem_cons_of_mem _ hd')
      have hd := hL d List.mem_cons_self
      refine ⟨Q + J * (d + N - 1), ?_⟩
      have pt : (N - 1) * J + (N - 1) * (J * (d + N - 1)) + J * d = N * (J * (d + N - 1)) := by
        obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have e1 : d' + 1 + (N' + 1) - 1 = d' + 1 + N' := by omega
        have e2 : N' + 1 - 1 = N' := by omega
        rw [e1, e2]; ring
      simp only [List.map_cons, List.sum_cons]
      calc (N - 1) * J + (N - 1) * (J * (d + N - 1)) +
            (L.map fun d => (N - 1) * J + (N - 1) * (J * (d + N - 1))).sum + J * (d + L.sum)
          = ((N - 1) * J + (N - 1) * (J * (d + N - 1)) + J * d) +
            ((L.map fun d => (N - 1) * J + (N - 1) * (J * (d + N - 1))).sum + J * L.sum) := by ring
        _ = N * (Q + J * (d + N - 1)) := by rw [pt, hQ]; ring
  obtain ⟨Q, hQ⟩ := key L hpos
  generalize hA : (L.map fun d => (N - 1) * J + (N - 1) * (J * (d + N - 1))).sum = A at hQ ⊢
  have h2 : ((2 ^ t : ℕ) : ℤ) ∣ (D : ℤ) - (L.sum : ℤ) := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (L.sum : ℤ) (D : ℤ) (2 ^ t)).mp (by
      simpa only [Int.cast_natCast] using hmod)
    exact this
  obtain ⟨w, hw⟩ := h2
  obtain ⟨q, hq⟩ := hJo
  have : ((N : ℕ) : ℤ) ∣ ((J * D + A : ℕ) : ℤ) := by
    refine ⟨q * w + Q, ?_⟩
    have hQ' : (A : ℤ) = (N : ℤ) * Q - J * L.sum := by
      have := congrArg (fun z : ℕ => (z : ℤ)) hQ
      push_cast at this ⊢
      linarith
    push_cast
    rw [hQ']
    have hD : (D : ℤ) = (L.sum : ℤ) + ((2 ^ t : ℕ) : ℤ) * w := by linarith [hw]
    rw [hD, period, hq]
    push_cast
    ring
  exact Int.natCast_dvd_natCast.mp this

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

set_option linter.unusedVariables false in
/-- **Lemma 11.5 (lifting one occurrence at a time).** In the standing hypothesis of Section 11 (`Ψ`
with scalar `1` and an even period `N = N_odd 2^t`, `N_odd` odd; the Hadamard factor `χ ⊗ C` with `χ`
the character table of an abelian group `Ξ` of odd order and `C` a Hadamard matrix with `2^t`th roots
of unity as entries; the moments `μ_{(α,x)}(d) = c_d g_d(α) f_d(x)`, `μ'_{(β,y)}(d) = c'_d g'_d(β) f'_d(y)`
with `c_d, c'_d ≠ 0`, `g_d`, `g'_d` of the form (Q) with the values `0` and `N_odd`th roots of unity,
`f_d`, `f'_d` with the values `0` and `2^t`th roots of unity, and `f_d = 0` (`f'_d = 0`) when the
moment is the zero function), let `J = j_two` be congruent to `1` modulo `2^t` and to `0` modulo
`N_odd`. Every gadget `Γ` of `𝒲` is realised in `Ψ`: there are a gadget `Γ↑` of `Ψ` (plane, with sides,
its edges joining the two sides) with the same terminals and a number `s ≠ 0` such that at all
colours `ξ` of the terminals
`Ψ(Γ↑)(ξ) = s ∏ᵢ θ(ξᵢ)^{J dᵢ} 𝒲(Γ)(x)`, where `xᵢ` is the coordinate in `[n]` of the class of `ξᵢ` and
`dᵢ` the degree of the `i`th terminal in `Γ` (its degree in `Γ↑` is `J dᵢ`). -/
theorem _root_.SymPlGH.Paper.lemma_11_5_printed_full (scaleOne : T.scale = 1) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (c c' : ℕ → Qbar) (g g' : ℕ → Fin m → Qbar) (f : Fin 2 → ℕ → Fin n → Qbar)
    (left : ∀ d a b, T.sideMoment 0 (row.symm (a, b)) d = c d * g d a * f 0 d b)
    (right : ∀ d a b, T.sideMoment 1 (column.symm (a, b)) d = c' d * g' d a * f 1 d b)
    (cNe : ∀ d, c d ≠ 0) (c'Ne : ∀ d, c' d ≠ 0)
    (gq : ∀ d, IsQuadraticMark (fun a : Additive G =>
      SymPlGH.Bridge.qbarComplexEmbedding (g d (oddRows.symm a.toMul))))
    (gq' : ∀ d, IsQuadraticMark (fun b : Additive (G →* ℂˣ) =>
      SymPlGH.Bridge.qbarComplexEmbedding (g' d (oddColumns.symm b.toMul))))
    (gRoot : ∀ d a, g d a = 0 ∨ g d a ^ oddPeriod = 1)
    (g'Root : ∀ d a, g' d a = 0 ∨ g' d a ^ oddPeriod = 1)
    (froot : ∀ s d x, f s d x = 0 ∨ f s d x ^ (2 ^ t : ℕ) = 1)
    (zeroL : ∀ d, (∀ i, T.sideMoment 0 i d = 0) → ∀ x, f 0 d x = 0)
    (zeroR : ∀ d, (∀ i, T.sideMoment 1 i d = 0) → ∀ x, f 1 d x = 0)
    (J : ℕ) (hJ2 : J % 2 ^ t = 1) (hJo : oddPeriod ∣ J) {k : ℕ}
    (Γ : WeightedGadget (twoPart Cm (T.twoExp_pos hN oddPeriodOdd period) hadC innerRoots f froot) k)
    (bip : ∀ e, Γ.side (Γ.graph.src e) ≠ Γ.side (Γ.graph.dst e)) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (Gu : MultiGraph (Fin k ⊕ V) E)
      (sort : Fin k ⊕ V → Fin 2) (s : Qbar),
      Nonempty (TerminalDrawing Gu) ∧ (∀ e, sort (Gu.src e) ≠ sort (Gu.dst e)) ∧
      (∀ i, sort (.inl i) = Γ.side (.inl i)) ∧ s ≠ 0 ∧
      (∀ i, vertexDegree Gu (.inl i) = J * vertexDegree Γ.graph (.inl i)) ∧
      ∀ ξ : Fin k → Fin l ⊕ Fin r, (∀ i, SymPlGH.FiniteType.shoreOf (ξ i) = Γ.side (.inl i)) →
        SymPlGH.Bridge.qbarComplexEmbedding (blockGadgetValue (Matrix.of Ψ) Gu sort ξ) =
          SymPlGH.Bridge.qbarComplexEmbedding
              (s * ∏ i, T.colourPhase (ξ i) ^ (J * vertexDegree Γ.graph (.inl i))) *
            Γ.value (fun i => ((idxOf row column (Γ.side (.inl i))) (T.colourClass (ξ i))).2) := by
  classical
  have tpos := T.twoExp_pos hN oddPeriodOdd period
  have Npos := hN.pos
  have J1 : 1 ≤ J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · subst h; rw [Nat.zero_mod] at hJ2; exact absurd hJ2 (by omega)
    · exact h
  have χroot := T.chi_pow_oddPeriod hN period χ Cm row column oddRows oddColumns oddG read innerRoots
    tensor
  have χJ : ∀ a b, χ a b ^ J = 1 := fun a b => by
    obtain ⟨q, hq⟩ := hJo; rw [hq, pow_mul, χroot, one_pow]
  have cJ : ∀ x y, Cm x y ^ J = Cm x y := fun x y => by
    rw [_root_.pow_eq_pow_mod J (innerRoots x y), hJ2, pow_one]
  let cs : Fin 2 → ℕ → Qbar := fun s => if s = 0 then c else c'
  let gs : Fin 2 → ℕ → Fin m → Qbar := fun s => if s = 0 then g else g'
  have prod : ∀ s d a x, T.sideMoment s ((idxOf row column s).symm (a, x)) d =
      cs s d * gs s d a * f s d x := by
    intro s d a x
    rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · simp only [cs, gs, idxOf, ite_true]; exact left d a x
    · simp only [cs, gs, idxOf, show (1 : Fin 2) ≠ 0 by decide, ite_false]; exact right d a x
  have groot : ∀ s d a, gs s d a = 0 ∨ gs s d a ^ oddPeriod = 1 := by
    intro s d a
    rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · exact gRoot d a
    · exact g'Root d a
  have csNe : ∀ s d, cs s d ≠ 0 := by
    intro s d; rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · exact cNe d
    · exact c'Ne d
  have zeroF : ∀ s d, (∀ i, T.sideMoment s i d = 0) → ∀ x, f s d x = 0 := by
    intro s d; rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · exact zeroL d
    · exact zeroR d
  have n0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact (row ⟨0, T.order_pos⟩).2.elim0
    · exact h
  have m0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact (row ⟨0, T.order_pos⟩).1.elim0
    · exact h
  have sizeNe : ∀ s, (T.sideSize s : Qbar) ≠ 0 := fun s => by
    unfold sideSize; split_ifs
    · exact Nat.cast_ne_zero.mpr T.rowSize_pos.ne'
    · exact Nat.cast_ne_zero.mpr T.colSize_pos.ne'
  -- the functions of degree zero are constant and nonzero
  let x₀ : Fin n := ⟨0, n0⟩
  let a₀ : Fin m := ⟨0, m0⟩
  have f0 : ∀ s x, f s 0 x = f s 0 x₀ ∧ f s 0 x ≠ 0 := by
    intro s x
    have hx := prod s 0 a₀ x
    have hx₀ := prod s 0 a₀ x₀
    rw [T.sideMoment_of_period_dvd hN s _ (dvd_zero N)] at hx hx₀
    have hne : cs s 0 * gs s 0 a₀ ≠ 0 := fun h => by
      rw [h, zero_mul] at hx; exact sizeNe s hx
    refine ⟨mul_left_cancel₀ hne (hx.symm.trans hx₀), fun h => ?_⟩
    rw [h, mul_zero] at hx; exact sizeNe s hx
  -- the pieces
  let piece : ∀ s : Fin 2, ℕ → RootedPiece s := fun s d =>
    Classical.choose (T.exists_occurrencePiece hN s (le_max_right d 1) J)
  have pieceSpec : ∀ s d, (piece s d).rootDegree =
      (N - 1) * J + (N - 1) * (J * (max d 1 + N - 1)) ∧ ∀ b, (piece s d).occurrenceValue T b =
        (T.sideSize s : Qbar) * ∑ c : Fin T.order,
          ((∑ w, (T.sideSize (swapSide s) : Qbar) * readSides T.core s (swapSide s) c w ^ J *
              readSides T.core s (swapSide s) b w ^ ((N - 1) * J)) *
            ∑ w, (T.sideSize (swapSide s) : Qbar) *
              readSides T.core s (swapSide s) c w ^ (J * (max d 1 + N - 1)) *
              readSides T.core s (swapSide s) b w ^ ((N - 1) * (J * (max d 1 + N - 1)))) *
            (((T.sideSize (swapSide s) : Qbar) * T.order) ^ (max d 1) * T.sideMoment s c (max d 1)) ^ J :=
    fun s d => Classical.choose_spec (T.exists_occurrencePiece hN s (le_max_right d 1) J)
  let K : Fin 2 → ℕ → Qbar := fun s d => (T.sideSize s : Qbar) * ((T.sideSize (swapSide s) : Qbar) * m * n) *
      ((T.sideSize (swapSide s) : Qbar) * T.order) *
      (((T.sideSize (swapSide s) : Qbar) * T.order) ^ d) ^ J * cs s d ^ J *
      ((Finset.univ.filter fun a => gs s d a ≠ 0).card : Qbar)
  let K' : Fin 2 → ℕ → Qbar := fun s d =>
    if (Finset.univ.filter fun a => gs s d a ≠ 0).card = 0 then 1 else K s d
  have pieceVal : ∀ s d, d ≠ 0 → ∀ b, (piece s d).occurrenceValue T b = K' s d * f s d ((idxOf row column s) b).2 := by
    intro s d hd b
    have md : max d 1 = d := max_eq_left (Nat.one_le_iff_ne_zero.mpr hd)
    have spec := (pieceSpec s d).2
    rw [md] at spec
    have v := T.occurrencePiece_value hN period χ Cm row column tensor χroot hadC innerRoots cs gs f prod
      groot froot hJ2 hJo s (Nat.one_le_iff_ne_zero.mpr hd) (piece s d) spec b
    rw [v]
    simp only [K', K]
    split_ifs with h0
    · have gz : ∀ a, gs s d a = 0 := fun a => by
        by_contra ha
        have : a ∈ Finset.univ.filter fun a => gs s d a ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
        rw [Finset.card_eq_zero.mp h0] at this; exact absurd this (Finset.notMem_empty _)
      have mz : ∀ i, T.sideMoment s i d = 0 := fun i => by
        have hi : i = (idxOf row column s).symm ((idxOf row column s) i) := by simp
        rw [hi, prod, gz, mul_zero, zero_mul]
      rw [zeroF s d mz]; simp
    · rfl
  have K'ne : ∀ s d, K' s d ≠ 0 := by
    intro s d
    simp only [K', K]
    split_ifs with h0
    · exact one_ne_zero
    · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sizeNe s) ?_) ?_)
        (pow_ne_zero _ (pow_ne_zero _ ?_))) (pow_ne_zero _ (csNe s d))) (Nat.cast_ne_zero.mpr h0)
      · exact mul_ne_zero (mul_ne_zero (sizeNe _) (Nat.cast_ne_zero.mpr m0.ne')) (Nat.cast_ne_zero.mpr n0.ne')
      · exact mul_ne_zero (sizeNe _) (Nat.cast_ne_zero.mpr T.order_pos.ne')
      · exact mul_ne_zero (sizeNe _) (Nat.cast_ne_zero.mpr T.order_pos.ne')
  -- the lists of the inner vertices of `Γ`
  have hds : ∀ v, ∃ ds : List ℕ, ((ds.sum : ℕ) : ZMod (2 ^ t)) =
      ((vertexDegree Γ.graph (.inr v) : ℕ) : ZMod (2 ^ t)) ∧
      Γ.weight v = wordWeight f (Γ.side (.inr v)) ds := fun v => Γ.weight_mem v
  choose ds hdsum hdw using hds
  let side : Γ.V → Fin 2 := fun v => Γ.side (.inr v)
  -- the bundles and the pieces
  let G0 := conjEdges Γ.graph (J + 1)
  have bip0 : ∀ e, Γ.side (G0.src e) ≠ Γ.side (G0.dst e) := fun p => bip p.1
  obtain ⟨Vc, Ec, iVc, iEc, Gc, sortc, ι, ν, drawc, inj, sideT, sideV, bipc, degT, degV, newW, val⟩ :=
    T.exists_attachPieces G0 Γ.side (conjEdges_drawing Γ.graph Γ.drawing (J + 1)) bip0 piece (jobList ds)
  have eF : ∀ v b, T.entryFactor piece (fun v => Γ.side (Sum.inr v)) (jobList ds) v b =
      (((ds v).filter (· ≠ 0)).map fun d => K' (side v) d * f (side v) d
        ((idxOf row column (side v)) b).2).prod := by
    intro v b
    unfold entryFactor
    rw [filter_jobList, List.map_map]
    congr 1
    refine List.map_congr_left fun d hd => ?_
    have hd0 : d ≠ 0 := by simpa using (List.of_mem_filter hd)
    exact pieceVal _ _ hd0 b
  have eD : ∀ v, entryDegree piece side (jobList ds) v =
      (((ds v).filter (· ≠ 0)).map fun d => (N - 1) * J + (N - 1) * (J * (d + N - 1))).sum := by
    intro v
    unfold entryDegree
    rw [filter_jobList, List.map_map]
    congr 1
    refine List.map_congr_left fun d hd => ?_
    have hd0 : d ≠ 0 := by simpa using (List.of_mem_filter hd)
    have md : max d 1 = d := max_eq_left (Nat.one_le_iff_ne_zero.mpr hd0)
    have := (pieceSpec (side v) d).1
    rw [md] at this
    exact this
  -- the old inner vertices are neutral
  have neutral : ∀ v, N ∣ vertexDegree Gc (.inr (ι v)) := by
    intro v
    rw [degV v, eD v, vertexDegree_conjEdges, show J + 1 - 1 = J by omega]
    refine dvd_lift_degree period Npos hJo _ (fun d hd => ?_) ?_
    · have : d ≠ 0 := by simpa using (List.of_mem_filter hd)
      omega
    · rw [list_sum_filter_ne_zero]; exact hdsum v
  let h : Γ.V → Fin T.order → Qbar := fun v i =>
    T.sideMoment (sortc (.inr (ι v))) i (vertexDegree Gc (.inr (ι v)))
  have hconst : ∀ v i, h v i = T.sideSize (side v) := fun v i => by
    show T.sideMoment _ i _ = _
    rw [T.sideMoment_of_period_dvd hN _ i (neutral v), sideV v]
  have scv : ∀ αT, T.sidedClassValue Gc sortc αT =
      gadgetInstanceValue T.core Gc sortc (T.hostWeights ι h ν) αT := by
    intro αT
    rw [sidedClassValue_eq_gadgetInstanceValue]
    congr 1
    funext x i
    by_cases hx : ∃ v, ι v = x
    · obtain ⟨v, rfl⟩ := hx
      rw [T.hostWeights_image inj]
    · rw [T.hostWeights_not_image _ _ _ hx, newW x hx]
  -- the number `s`
  let s0 : Qbar := T.scale ^ Fintype.card Ec * ((m : Qbar) ^ Fintype.card Γ.V *
    ∏ v, (T.sideSize (side v) : Qbar) * (((ds v).filter (· ≠ 0)).map (K' (side v))).prod /
      f (side v) 0 x₀ ^ ((ds v).count 0))
  have s0ne : s0 ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ T.scale_ne_zero) (mul_ne_zero
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr m0.ne')) (Finset.prod_ne_zero_iff.mpr fun v _ => ?_))
    refine div_ne_zero (mul_ne_zero (sizeNe _) (List.prod_ne_zero ?_)) (pow_ne_zero _ (f0 _ x₀).2)
    intro hz
    obtain ⟨d, -, hd⟩ := List.mem_map.mp hz
    exact K'ne _ d hd
  refine ⟨Vc, Ec, iVc, iEc, Gc, sortc, s0, drawc, bipc, sideT, s0ne, fun i => ?_, fun ξ fits => ?_⟩
  · rw [degT i, vertexDegree_conjEdges, show J + 1 - 1 = J by omega]
  have fits' : ∀ i, SymPlGH.FiniteType.shoreOf (ξ i) = sortc (.inl i) := fun i => (fits i).trans (sideT i).symm
  let xT : Fin k → Fin n := fun i => ((idxOf row column (Γ.side (.inl i))) (T.colourClass (ξ i))).2
  let two : (Γ.V → Fin T.order) → Γ.V → Fin n := fun β v => ((idxOf row column (side v)) (β v)).2
  have coords : ∀ (β : Γ.V → Fin T.order) (u : Fin k ⊕ Γ.V),
      ((idxOf row column (Γ.side u)) (Sum.elim (T.colourClass ∘ ξ) β u)).2 = Sum.elim xT (two β) u := by
    intro β u; rcases u with i | v <;> rfl
  have edges : ∀ β : Γ.V → Fin T.order,
      (∏ p, readSides T.core (Γ.side (G0.src p)) (Γ.side (G0.dst p)) (Sum.elim (T.colourClass ∘ ξ) β (G0.src p))
        (Sum.elim (T.colourClass ∘ ξ) β (G0.dst p))) =
      ∏ e, readSides Cm (Γ.side (Γ.graph.src e)) (Γ.side (Γ.graph.dst e)) (Sum.elim xT (two β) (Γ.graph.src e))
        (Sum.elim xT (two β) (Γ.graph.dst e)) := by
    intro β
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun e _ => ?_
    change ∏ _k : Fin (J + 1 - 1), readSides T.core (Γ.side (Γ.graph.src e)) (Γ.side (Γ.graph.dst e))
      (Sum.elim (T.colourClass ∘ ξ) β (Γ.graph.src e)) (Sum.elim (T.colourClass ∘ ξ) β (Γ.graph.dst e)) = _
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, show J + 1 - 1 = J by omega,
      T.readSides_pow_bundle χ Cm row column tensor J1 χJ cJ, coords, coords]
  let F : (Γ.V → Fin n) → Qbar := fun y =>
    (∏ v, (T.sideSize (side v) : Qbar) *
      (((ds v).filter (· ≠ 0)).map fun d => K' (side v) d * f (side v) d (y v)).prod) *
    ∏ e, readSides Cm (Γ.side (Γ.graph.src e)) (Γ.side (Γ.graph.dst e)) (Sum.elim xT y (Γ.graph.src e))
      (Sum.elim xT y (Γ.graph.dst e))
  have summand : ∀ β : Γ.V → Fin T.order,
      (∏ v, h v (β v) * T.entryFactor piece (fun v => Γ.side (Sum.inr v)) (jobList ds) v (β v)) *
        (∏ p, readSides T.core (Γ.side (G0.src p)) (Γ.side (G0.dst p))
          (Sum.elim (T.colourClass ∘ ξ) β (G0.src p)) (Sum.elim (T.colourClass ∘ ξ) β (G0.dst p))) =
      F (two β) := by
    intro β
    rw [edges]
    simp only [F, hconst, eF]
    rfl
  let C0 : Qbar := ∏ v, (T.sideSize (side v) : Qbar) * (((ds v).filter (· ≠ 0)).map (K' (side v))).prod /
      f (side v) 0 x₀ ^ ((ds v).count 0)
  let Wsum : Qbar := ∑ y : Γ.V → Fin n, (∏ v, ((ds v).map fun d => f (side v) d (y v)).prod) *
    ∏ e, readSides Cm (Γ.side (Γ.graph.src e)) (Γ.side (Γ.graph.dst e)) (Sum.elim xT y (Γ.graph.src e))
      (Sum.elim xT y (Γ.graph.dst e))
  have Fsum : ∑ y, F y = C0 * Wsum := by
    simp only [Wsum, C0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [F, ← mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have key : ((ds v).map fun d => f (side v) d (y v)).prod = f (side v) 0 x₀ ^ (ds v).count 0 *
        (((ds v).filter (· ≠ 0)).map fun d => f (side v) d (y v)).prod := by
      rw [list_prod_filter_ne_zero (fun d => f (side v) d (y v)), (f0 (side v) (y v)).1]
    have hz : f (side v) 0 x₀ ^ (ds v).count 0 ≠ 0 := pow_ne_zero _ (f0 _ x₀).2
    rw [key, List.prod_map_mul]
    field_simp
  have Wval : Γ.value xT = SymPlGH.Bridge.qbarComplexEmbedding Wsum := by
    unfold WeightedGadget.value
    simp only [Wsum, map_sum, map_mul, map_prod]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [hdw v]; rfl
    · refine Finset.prod_congr rfl fun e _ => ?_
      have hb := bip e
      generalize Γ.side (Γ.graph.src e) = s₁ at hb ⊢
      generalize Γ.side (Γ.graph.dst e) = s₂ at hb ⊢
      unfold WeightedHadamard.read readSides
      rcases Fin.exists_fin_two.mp ⟨s₁, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨s₂, rfl⟩ with rfl | rfl
      · exact absurd rfl hb
      · simp [twoPart]
      · simp [twoPart]
      · exact absurd rfl hb
  rw [T.blockGadgetValue_eq_sidedClassValue Gc sortc ξ fits', scv, val h]
  have eqn : ∑ β : Γ.V → Fin T.order, F (two β) = (m : Qbar) ^ Fintype.card Γ.V * ∑ y, F y :=
    T.sum_twoCoords row column side F
  rw [Finset.sum_congr rfl fun β _ => summand β, eqn, Fsum, Wval]
  simp only [degT, G0, vertexDegree_conjEdges, show J + 1 - 1 = J by omega]
  simp only [s0, C0, map_mul]
  ring

/-- **Lemma 11.5 (lifting one occurrence at a time).** The printed statement: `SymPlGH.Paper.lemma_11_5_printed_full`. -/
alias _root_.SymPlGH.Paper.lemma_11_5_printed := SymPlGH.Paper.lemma_11_5_printed_full

end TwinnedHadamardBlock

end SymPlGH.Paper
