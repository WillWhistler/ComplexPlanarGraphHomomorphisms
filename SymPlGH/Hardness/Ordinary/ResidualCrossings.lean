module

public import SymPlGH.Hardness.Ordinary.ResidualCodes
public import SymPlGH.Problem.Ordinary.OrdinaryFourCycleGraph

@[expose] public section

attribute [local simp] Function.swap

/-!
# The crossings of the residual calculus Sections 34 and 36

Section 34 (the `O/O` crossing and the
`F/G` crossing of the alternating square) and 3.8 (the fixed maps of `Σ`:
`L L^*`, the `O/O` and `F/O` crossings), read on `F`-labels.

The **square** is the class tensor of the alternating four-cycle
`H, H̄, H, H̄` with its four vertices as marks (`sqTensor`); it is actual:
the ordered four-cycle with the conjugate edges as bundles of
`period - 1` edges (`ordinaryFourCycleTensor_actual`), every vertex even.
Attaching a symmetric approximable binary at every mark keeps
approximability (`ApproxEven.attach`, nested caps). With the indicator of
the code `O` (same outer label) attached at all four marks the square
becomes `h⁴ s³ m³ [o₀ = o₂][o₁ = o₃]`; with the indicator of `F` at marks
`0, 2` and that of `O` at marks `1, 3`, its `F`-reading is a multiple of
`[a = c][b.1 = d.1]`.

* `approxEven_oInd`: `1_O` is approximable (`Δ(1_E) = h s 2^e h² 1_O`, `1_E`
  the limit of the Schur powers of `N / scale`).
* `oProj_mem`: `[a.1 = b.1]` times `(h 2^e)²` is a binary of `Σ` (the map
  `s L L^*`).
* `oCross_mem`: `[a.1 = c.1 ∧ b.1 = d.1]` times an explicit constant is a
  four-slot member of `Σ` (the `O/O` crossing on `F`-wires).
* `oFCross_mem`: `[a = c ∧ b.1 = d.1]` times an explicit constant is a
  four-slot member of `Σ` (the `F/O` crossing; slots `0, 2` are `F`-legs,
  slots `1, 3` are `O`-legs, in cyclic order).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  Filter Topology
open scoped BigOperators ComplexConjugate Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-! ### Attaching binaries at every mark -/

/-- The nest of `n` binaries `Bs i`: slot `n - 1 - i` against slot `n + i`. -/
def nestFamily (Bs : ℕ → Fin L.order → Fin L.order → ℂ) (n : ℕ) (w : List (Fin L.order)) : ℂ :=
  ∏ i : Fin n, Bs i (w.getD (n - 1 - i) (classZero L)) (w.getD (n + i) (classZero L))

/-- The nested family at a reversed list followed by a list is the product of the binaries at the
    pairs. -/
theorem nestFamily_rev_append (Bs : ℕ → Fin L.order → Fin L.order → ℂ) {n : ℕ}
    (s x : Fin n → Fin L.order) :
    nestFamily Bs n ((List.ofFn s).reverse ++ List.ofFn x) = ∏ i : Fin n, Bs (i : ℕ) (s i) (x i) := by
  unfold nestFamily
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := i.isLt
  have hlen : ((List.ofFn s).reverse ++ List.ofFn x).length = n + n := by simp
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega), List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  congr 2 <;> ext <;> simp; omega

/-- A nested family of symmetric even approximable binaries lies in the lift set. -/
theorem LiftSet.nestFamily {Bs : ℕ → Fin L.order → Fin L.order → ℂ}
    (hB : ∀ i, (fun x : Fin 2 → Fin L.order => Bs i (x 0) (x 1)) ∈ ApproxEven P L 2)
    (symm : ∀ i a b, Bs i a b = Bs i b a) : ∀ n : ℕ, nestFamily Bs n ∈ LiftSet P L (n + n)
  | 0 => LiftSet.congr (LiftSet.one 0) fun l _ => by simp [SymPlGH.Hardness.Ordinary.nestFamily]
  | n + 1 => by
    have J := LiftSet.rotate (LiftSet.cast (LiftSet.juxt (LiftSet.nestFamily hB symm n)
      (LiftSet.pair (hB n))) (show n + n + 2 = n + 1 + (n + 1) by omega))
    refine LiftSet.congr J fun l hl => ?_
    simp only [SymPlGH.Hardness.Ordinary.nestFamily]
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hi := i.isLt
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take, List.getElem?_take, ite_eq_left (by omega), ite_eq_left (by omega),
        ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
        getD_rotate_one l (by omega), getD_rotate_one l (by omega), hl]
      simp only [Fin.val_castSucc]
      have e1 : (n - 1 - ↑i + 1) % (n + 1 + (n + 1)) = n + 1 - 1 - ↑i := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have e2 : (n + ↑i + 1) % (n + 1 + (n + 1)) = n + 1 + ↑i := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [e1, e2]
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
        List.getElem?_drop, ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
        getD_rotate_one l (by omega), getD_rotate_one l (by omega), hl]
      simp only [Fin.val_last]
      rw [symm]
      have e3 : (n + n + 1 + 1) % (n + 1 + (n + 1)) = n + 1 - 1 - n := by
        rw [show n + n + 1 + 1 = n + 1 + (n + 1) by omega, Nat.mod_self]; omega
      have e4 : (n + n + 0 + 1) % (n + 1 + (n + 1)) = n + 1 + n := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [e3, e4]

/-- **Attaching symmetric approximable binaries at every mark** keeps a
tensor approximable: a nest of the binaries capped against it. -/
theorem ApproxEven.attach {Bs : ℕ → Fin L.order → Fin L.order → ℂ}
    (hB : ∀ i, (fun x : Fin 2 → Fin L.order => Bs i (x 0) (x 1)) ∈ ApproxEven P L 2)
    (symm : ∀ i a b, Bs i a b = Bs i b a)
    {n : ℕ} {T : (Fin n → Fin L.order) → ℂ} (hT : T ∈ ApproxEven P L n) :
    (fun x : Fin n → Fin L.order => ∑ s : Fin n → Fin L.order, (∏ i : Fin n, Bs (i : ℕ) (s i) (x i)) * T s) ∈
      ApproxEven P L n := by
  set Tl : List (Fin L.order) → ℂ := fun l =>
    if h : l.length = n then T (fun i => l.get (Fin.cast h.symm i)) else 0
  have hTl : Tl ∈ LiftSet P L n := ApproxEven.congr hT fun x => by
    simp only [Tl, List.length_ofFn, dite_true, List.get_eq_getElem, List.getElem_ofFn]
    rfl
  have W := LiftSet.cast (LiftSet.juxt hTl (LiftSet.nestFamily hB symm n))
    (show n + (n + n) = 0 + n + n + n by omega)
  have G := LiftSet.cast (LiftSet.capsMiddle (p := 0) (k := n) n W) (show 0 + n = n by omega)
  refine ApproxEven.congr G fun x => ?_
  simp only [List.take_zero, List.nil_append, List.drop_zero]
  refine Finset.sum_congr rfl fun s _ => ?_
  have htake : (List.ofFn s ++ (List.ofFn s).reverse ++ List.ofFn x).take n = List.ofFn s := by
    rw [List.append_assoc, List.take_left' (by simp)]
  have hdrop : (List.ofFn s ++ (List.ofFn s).reverse ++ List.ofFn x).drop n =
      (List.ofFn s).reverse ++ List.ofFn x := by
    rw [List.append_assoc, List.drop_left' (by simp)]
  rw [htake, hdrop, nestFamily_rev_append]
  simp only [Tl, List.length_ofFn, dite_true, List.get_eq_getElem, List.getElem_ofFn]
  rw [mul_comm]
  rfl

/-! ### The square -/

/-- The alternating square `H(v₁, v₀) H̄(v₃, v₀) H(v₃, v₂) H̄(v₁, v₂)` on classes. -/
def sqTensor (L : OrdLift P) (v : Fin 4 → Fin L.order) : ℂ :=
  L.core (v 1) (v 0) * conj (L.core (v 3) (v 0)) * L.core (v 3) (v 2) * conj (L.core (v 1) (v 2))

/-- **The square is actual**: the ordered four-cycle with its conjugate
edges as bundles of `period - 1` edges; every vertex is even. -/
theorem sqTensor_actual : sqTensor L ∈ ActualClass P L 4 := by
  have hp := L.toPeriodicLift.two_le_period
  refine ⟨ordinaryFourCycleTensor P L.period, ordinaryFourCycleTensor_actual P L.period,
    L.scale ^ (2 * L.period), pow_ne_zero _ L.scale_ne_zero, fun x => ?_⟩
  have fwd : ∀ a b, P.field.complexEmbedding (P.interaction.table a b) =
      L.scale * L.rowPhase a * L.rowPhase b * L.core (L.rowClass a) (L.rowClass b) :=
    fun a b => L.entry' (M := edge P) a b
  have hconj : ∀ z : ℂ, z ^ L.period = 1 → z ^ (L.period - 1) = star z := fun z hz =>
    (finiteOrderPhase_conjugate_eq_power z L.period L.period_pos hz).symm
  have rev : ∀ a b, P.field.complexEmbedding (P.interaction.table a b ^ (L.period - 1)) =
      L.scale ^ (L.period - 1) * conj (L.rowPhase a) * conj (L.rowPhase b) *
        conj (L.core (L.rowClass a) (L.rowClass b)) := fun a b => by
    rw [map_pow, fwd, mul_pow, mul_pow, mul_pow, hconj _ (L.rowPhase_torsion' a),
      hconj _ (L.rowPhase_torsion' b), hconj _ (L.core_torsion' _ _)]
    rfl
  have count : L.scale * L.scale ^ (L.period - 1) * L.scale * L.scale ^ (L.period - 1) =
      L.scale ^ (2 * L.period) := by
    have one : L.scale * L.scale ^ (L.period - 1) = L.scale ^ L.period := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 0 < L.period)]
    rw [mul_assoc _ L.scale _, one, ← pow_add, two_mul]
  have ph : ∀ a, conj (L.rowPhase a) * L.rowPhase a = 1 := fun a => conj_mul_self_phase L a
  unfold ordinaryFourCycleTensor sqTensor
  rw [map_mul, map_mul, map_mul, fwd, rev, fwd, rev]
  calc L.scale * L.rowPhase (x 1) * L.rowPhase (x 0) * L.core (L.rowClass (x 1)) (L.rowClass (x 0)) *
        (L.scale ^ (L.period - 1) * conj (L.rowPhase (x 3)) * conj (L.rowPhase (x 0)) *
          conj (L.core (L.rowClass (x 3)) (L.rowClass (x 0)))) *
        (L.scale * L.rowPhase (x 3) * L.rowPhase (x 2) * L.core (L.rowClass (x 3)) (L.rowClass (x 2))) *
        (L.scale ^ (L.period - 1) * conj (L.rowPhase (x 1)) * conj (L.rowPhase (x 2)) *
          conj (L.core (L.rowClass (x 1)) (L.rowClass (x 2))))
      = (L.scale * L.scale ^ (L.period - 1) * L.scale * L.scale ^ (L.period - 1)) *
          ((conj (L.rowPhase (x 0)) * L.rowPhase (x 0)) * (conj (L.rowPhase (x 1)) * L.rowPhase (x 1)) *
            (conj (L.rowPhase (x 2)) * L.rowPhase (x 2)) * (conj (L.rowPhase (x 3)) * L.rowPhase (x 3))) *
          (L.core (L.rowClass (x 1)) (L.rowClass (x 0)) *
            conj (L.core (L.rowClass (x 3)) (L.rowClass (x 0))) *
            L.core (L.rowClass (x 3)) (L.rowClass (x 2)) *
            conj (L.core (L.rowClass (x 1)) (L.rowClass (x 2)))) := by ring
    _ = _ := by rw [count, ph, ph, ph, ph]; ring

/-- The square tensor is even approximable. -/
theorem approxEven_sq : sqTensor L ∈ ApproxEven P L 4 := by
  rw [approxEven_eq_closure]
  exact subset_closure ⟨1, _, sqTensor_actual, by funext x; simp⟩

/-! ### Correlations over code classes -/

namespace NoPump

/-- The phase of a colour against an outer label `j`: `γ_v α_{i_v j}(x_v) U_{i_v}(a_v, j)`. -/
def psiPhase (C : SeparatedChart P L X) (j : Fin C.h) (v : Fin L.order) : ℂ :=
  C.gauge v * C.α (C.label v).1 j (C.label v).2.2.1 * C.U (C.label v).1 (C.label v).2.2.2 j

/-- The active phase of a term of a correlation. -/
def xTerm (C : SeparatedChart P L X) (x y : Fin L.order) (j : Fin C.h) (x₂ : Cube C.e) : ℂ :=
  C.α j (C.label x).1 x₂ * conj (C.α j (C.label y).1 x₂) *
    ((-1) ^ (permPairing (C.perm j (C.label x).1) x₂ (C.label x).2.2.1).val *
      conj ((-1) ^ (permPairing (C.perm j (C.label y).1) x₂ (C.label y).2.2.1).val))

/-- **One term of a correlation**, factored into its residual, active and
hidden parts. -/
theorem term_factor (C : SeparatedChart P L X) (x y : Fin L.order) (j : Fin C.h) (p₂ : Fin C.s)
    (x₂ : Cube C.e) (a₂ : Fin C.h) :
    L.core (C.label.symm (j, p₂, x₂, a₂)) x * conj (L.core (C.label.symm (j, p₂, x₂, a₂)) y) =
      (psiPhase C j x * conj (psiPhase C j y)) *
        (C.A j (C.label x).1 p₂ (C.label x).2.1 * conj (C.A j (C.label y).1 p₂ (C.label y).2.1)) *
        xTerm C x y j x₂ * (C.U j a₂ (C.label x).1 * conj (C.U j a₂ (C.label y).1)) := by
  rw [core_mul_conj C, sepTerm, sepTerm]
  simp only [Equiv.apply_symm_apply, map_mul, psiPhase, xTerm, gauge_conj]
  ring

/-- `(-1) ^ (a + b) = (-1) ^ a (-1) ^ b` for bits. -/
theorem neg_one_pow_val_add (a b : ZMod 2) :
    ((-1 : ℂ) ^ (a + b).val) = (-1) ^ a.val * (-1) ^ b.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

/-- `(-1)` raised to a sum of bits is the product of the signs. -/
theorem neg_one_pow_val_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    ((-1 : ℂ) ^ (∑ i ∈ s, f i).val) = ∏ i ∈ s, (-1 : ℂ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, neg_one_pow_val_add, ih]

/-- Powers of `-1` are real. -/
theorem conj_neg_one_pow (k : ℕ) : conj ((-1 : ℂ) ^ k) = (-1) ^ k := by simp

/-- The Walsh sum of a character of `F₂^e`. -/
theorem walsh_sum {e : ℕ} (w : Fin e → ZMod 2) :
    ∑ x : Fin e → ZMod 2, ∏ c, ((-1 : ℂ) ^ (x c * w c).val) = if w = 0 then (2 : ℂ) ^ e else 0 := by
  rw [← Fintype.prod_sum (fun c (b : ZMod 2) => ((-1 : ℂ) ^ (b * w c).val))]
  have h1 : ∀ c, ∑ b : ZMod 2, ((-1 : ℂ) ^ (b * w c).val) = if w c = 0 then 2 else 0 := by
    intro c
    have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have v0 : (0 : ZMod 2).val = 0 := rfl
    have v1 : (1 : ZMod 2).val = 1 := rfl
    rw [hu, Finset.sum_pair (by decide)]
    have hc : w c = 0 ∨ w c = 1 := by
      have key : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      exact key _
    rcases hc with h | h
    · simp [h, v0]; norm_num
    · simp [h, v1]
  simp_rw [h1]
  by_cases hw : w = 0
  · simp [hw]
  · rw [ite_eq_right hw]
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hw
    simp only [Pi.zero_apply] at hc
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by rw [ite_eq_right hc])

/-- On the same outer class, the sum of the cube terms is `2 ^ e` on equal cube coordinates and
    zero otherwise. -/
theorem sum_xTerm (C : SeparatedChart P L X) (x y : Fin L.order) (j : Fin C.h)
    (hi : (C.label x).1 = (C.label y).1) :
    ∑ x₂, xTerm C x y j x₂ = if (C.label x).2.2.1 = (C.label y).2.2.1 then (2 : ℂ) ^ C.e else 0 := by
  have hα : ∀ x₂, C.α j (C.label x).1 x₂ * conj (C.α j (C.label y).1 x₂) = 1 := fun x₂ => by
    rw [hi, mul_comm]; exact C.α_unimodular _ _ _
  have hterm : ∀ x₂, xTerm C x y j x₂ = ∏ c, ((-1 : ℂ) ^ (x₂ c *
      ((C.label x).2.2.1 (C.perm j (C.label x).1 c) + (C.label y).2.2.1 (C.perm j (C.label x).1 c))).val) := by
    intro x₂
    rw [xTerm, hα, one_mul, conj_neg_one_pow, ← neg_one_pow_val_add, permPairing, permPairing, hi,
      ← Finset.sum_add_distrib, neg_one_pow_val_sum]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [mul_add]
  simp_rw [hterm]
  rw [walsh_sum]
  congr 1
  apply propext
  constructor
  · intro h
    funext c
    have := congrFun h ((C.perm j (C.label x).1).symm c)
    simp only [Equiv.apply_symm_apply, Pi.zero_apply] at this
    have key : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact key _ _ this
  · intro h
    funext c
    simp only [h, Pi.zero_apply]
    have key : ∀ a : ZMod 2, a + a = 0 := by decide
    exact key _

/-- The columns of each residual factor are orthogonal with squared norm `s`. -/
theorem sum_A_same (C : SeparatedChart P L X) (j i : Fin C.h) (p p' : Fin C.s) :
    ∑ p₂, C.A j i p₂ p * conj (C.A j i p₂ p') = if p = p' then (C.s : ℂ) else 0 := by
  rw [C.A_transpose i j]
  simp only [Matrix.transpose_apply]
  exact a_rowC C i j p p'

/-- The label of a colour summed over an outer class. -/
theorem sum_outer (C : SeparatedChart P L X) (j : Fin C.h) (g : Fin L.order → ℂ) :
    ∑ c, (if (C.label c).1 = j then (1 : ℂ) else 0) * g c =
      ∑ p₂ : Fin C.s, ∑ x₂ : Cube C.e, ∑ a₂ : Fin C.h, g (C.label.symm (j, p₂, x₂, a₂)) := by
  rw [← C.label.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j (fun j' _ hj => by simp [hj]) (by simp)]
  simp

/-- The label of a colour summed over an `F`-class. -/
theorem sum_fClassOf (C : SeparatedChart P L X) (z : Fin C.h × Fin C.s) (g : Fin L.order → ℂ) :
    ∑ c, (if fClass C c = z then (1 : ℂ) else 0) * g c =
      ∑ x₂ : Cube C.e, ∑ a₂ : Fin C.h, g (C.label.symm (z.1, z.2, x₂, a₂)) := by
  rw [← C.label.symm.sum_comp]
  simp only [fClass, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z.1 (fun j' _ hj => by simp [Prod.ext_iff, hj]) (by simp)]
  rw [Finset.sum_eq_single z.2 (fun r _ hr => by simp [Prod.ext_iff, hr]) (by simp)]
  simp

/-- A double sum of `k f(a) g(b)` factors. -/
theorem sum_sum_factor {α β : Type} [Fintype α] [Fintype β] (k : ℂ) (f : α → ℂ) (g : β → ℂ) :
    ∑ a, ∑ b, k * f a * g b = k * (∑ a, f a) * (∑ b, g b) := by
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **The correlation over an outer class** is `h s 2^e [x ∼_E y] ψ_j(x) ψ̄_j(y)`. -/
theorem oCorr_eq (C : SeparatedChart P L X) (j : Fin C.h) (x y : Fin L.order) :
    ∑ c, (if (C.label c).1 = j then (1 : ℂ) else 0) * (L.core c x * conj (L.core c y)) =
      if (C.label x).1 = (C.label y).1 ∧ (C.label x).2.1 = (C.label y).2.1 ∧
        (C.label x).2.2.1 = (C.label y).2.2.1 then
        ((C.h * C.s * 2 ^ C.e : ℕ) : ℂ) * (psiPhase C j x * conj (psiPhase C j y)) else 0 := by
  rw [sum_outer]
  simp_rw [term_factor]
  simp_rw [sum_sum_factor]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, U_col]
  by_cases hi : (C.label x).1 = (C.label y).1
  · rw [sum_xTerm C x y j hi, hi, sum_A_same]
    by_cases hp : (C.label x).2.1 = (C.label y).2.1
    · by_cases hx : (C.label x).2.2.1 = (C.label y).2.2.1
      · simp only [hp, hx, true_and, ite_true]
        push_cast; ring
      · simp [hx]
    · simp [hp]
  · simp [hi]

/-- The phase of a colour against an `F`-class `w`. -/
def chiPhase (C : SeparatedChart P L X) (w : Fin C.h × Fin C.s) (v : Fin L.order) : ℂ :=
  psiPhase C w.1 v * C.A w.1 (C.label v).1 w.2 (C.label v).2.1

/-- **The correlation over an `F`-class** `(j, r)` is
`h 2^e [x ∼_G y] χ(x) χ̄(y)`, `χ(v) = ψ_j(v) A_{j i_v}(r, p_v)`. -/
theorem fCorr_eq (C : SeparatedChart P L X) (z : Fin C.h × Fin C.s) (x y : Fin L.order) :
    ∑ c, (if fClass C c = z then (1 : ℂ) else 0) * (L.core c x * conj (L.core c y)) =
      if (C.label x).1 = (C.label y).1 ∧ (C.label x).2.2.1 = (C.label y).2.2.1 then
        ((C.h * 2 ^ C.e : ℕ) : ℂ) * (chiPhase C z x * conj (chiPhase C z y)) else 0 := by
  rw [sum_fClassOf]
  simp_rw [term_factor]
  rw [sum_sum_factor]
  rw [U_col]
  by_cases hi : (C.label x).1 = (C.label y).1
  · rw [sum_xTerm C x y z.1 hi]
    by_cases hx : (C.label x).2.2.1 = (C.label y).2.2.1
    · rw [ite_eq_left hx, ite_eq_left hi, ite_eq_left ⟨hi, hx⟩]
      simp only [chiPhase, map_mul]
      push_cast; ring
    · simp [hx]
  · simp [hi]

/-- A double sum over pairs with one key, in complex form. -/
theorem sum_key_complex {n β : Type} [Fintype n] [Fintype β] [DecidableEq β] (key : n → β)
    (z : n → ℂ) :
    ∑ c, ∑ d, (if key c = key d then (1 : ℂ) else 0) * (z c * conj (z d)) =
      ∑ b, (∑ c ∈ Finset.univ.filter (fun c => key c = b), z c) *
        conj (∑ c ∈ Finset.univ.filter (fun c => key c = b), z c) := by
  have lhs : ∀ c, ∑ d, (if key c = key d then (1 : ℂ) else 0) * (z c * conj (z d)) =
      ∑ d ∈ Finset.univ.filter (fun d => key d = key c), z c * conj (z d) := by
    intro c
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : key c = key d
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [lhs, map_sum, Finset.sum_mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ key]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c hc => ?_
  rw [(Finset.mem_filter.mp hc).2]

/-- The product of a cube phase and the conjugate of another has unit modulus. -/
theorem normSq_psi_mul (C : SeparatedChart P L X) (j : Fin C.h) (x y : Fin L.order) :
    Complex.normSq (psiPhase C j x * conj (psiPhase C j y)) = 1 := by
  have hg : ∀ u, Complex.normSq (C.gauge u) = 1 := fun u => by
    rcases C.gauge_sign u with h | h <;> rw [h] <;> simp
  simp only [psiPhase, Complex.normSq_mul, Complex.normSq_conj, hg, U_normSq,
    normSq_of_star_mul (C.α_unimodular _ _ _)]
  norm_num

/-- Every cube term of the crossing has unit modulus. -/
theorem normSq_xTerm (C : SeparatedChart P L X) (x y : Fin L.order) (j : Fin C.h) (x₂ : Cube C.e) :
    Complex.normSq (xTerm C x y j x₂) = 1 := by
  have hs : ∀ k : ℕ, Complex.normSq ((-1 : ℂ) ^ k) = 1 := fun k => by rw [map_pow]; simp
  simp only [xTerm, Complex.normSq_mul, Complex.normSq_conj, hs,
    normSq_of_star_mul (C.α_unimodular _ _ _)]
  norm_num

/-- The class of a colour in the code `E`: outer, residual and active label. -/
def eKey (C : SeparatedChart P L X) (u : Fin L.order) : Fin C.h × Fin C.s × Cube C.e :=
  ((C.label u).1, (C.label u).2.1, (C.label u).2.2.1)

/-- The `0/1` indicator of the code `E`. -/
def eInd (C : SeparatedChart P L X) : Matrix (Fin L.order) (Fin L.order) ℝ :=
  fun u v => if eKey C u = eKey C v then 1 else 0

/-- The `0/1` indicator of the code `O` (same outer label), complex. -/
def oInd (C : SeparatedChart P L X) (u v : Fin L.order) : ℂ :=
  if (C.label u).1 = (C.label v).1 then 1 else 0

/-- A sum over the fibre of an `E`-key is a sum over the hidden coordinate. -/
theorem sum_eFibre (C : SeparatedChart P L X) (g : Fin L.order → ℂ) (b : Fin C.h × Fin C.s × Cube C.e) :
    ∑ c ∈ Finset.univ.filter (fun c => eKey C c = b), g c =
      ∑ a₂ : Fin C.h, g (C.label.symm (b.1, b.2.1, b.2.2, a₂)) := by
  rw [Finset.sum_filter, ← C.label.symm.sum_comp]
  simp only [eKey, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b.1 (fun j _ hj => by simp [Prod.ext_iff, hj]) (by simp)]
  rw [Finset.sum_eq_single b.2.1 (fun j _ hj => by simp [Prod.ext_iff, hj]) (by simp)]
  rw [Finset.sum_eq_single b.2.2 (fun j _ hj => by simp [Prod.ext_iff, hj]) (by simp)]
  simp

/-- **`Δ(1_E) = h s 2^e h² 1_O`**. -/
theorem realDiam_eInd (C : SeparatedChart P L X) (x y : Fin L.order) :
    realDiam L.core (eInd C) x y = if (C.label x).1 = (C.label y).1 then
      ((C.h * C.s * 2 ^ C.e : ℕ) : ℝ) * ((C.h : ℕ) : ℝ) ^ 2 else 0 := by
  unfold realDiam
  simp only [eInd]
  rw [sum_key_eq (eKey C) (diamW L.core x y)]
  have hb : ∀ b, Complex.normSq (∑ c ∈ Finset.univ.filter (fun c => eKey C c = b),
      diamW L.core x y c) = if (C.label x).1 = (C.label y).1 then ((C.h : ℕ) : ℝ) ^ 2 else 0 := by
    intro b
    rw [sum_eFibre]
    simp only [diamW]
    simp_rw [term_factor]
    rw [← Finset.mul_sum, U_col, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
      normSq_psi_mul, normSq_xTerm, Complex.normSq_mul, Complex.normSq_conj,
      normSq_of_star_mul (C.A_unimodular _ _ _ _), normSq_of_star_mul (C.A_unimodular _ _ _ _)]
    split_ifs
    · simp; ring
    · simp
  simp_rw [hb]
  rw [Finset.sum_const, Finset.card_univ]
  split_ifs
  · simp only [Fintype.card_prod, Fintype.card_fin, Cube, Fintype.card_fun, ZMod.card,
      nsmul_eq_mul]
    push_cast; ring
  · simp

/-- The selected pump reaches its scale exactly on the code `E`. -/
theorem pump_eq_scale_iff (C : SeparatedChart P L X) (u v : Fin L.order) :
    X u v = C.scale ↔ eKey C u = eKey C v := by
  constructor
  · intro e
    have hne : X u v ≠ 0 := by rw [e]; exact C.scale_pos.ne'
    obtain ⟨h1, h2⟩ := (pump_ne_zero_iff C u v).mp hne
    rw [C.pump_form u v, ite_eq_left ⟨h1, h2⟩] at e
    have hp : (∏ c, (if (C.label u).2.2.1 c = (C.label v).2.2.1 c then 1 else
        C.ρ (C.label u).1 c)) = 1 := by
      have := C.scale_pos
      field_simp at e
      linarith
    have hall := (prod_eq_one_iff_of_mem_Ioc Finset.univ _ (fun c _ => pump_factor_mem C u v c)).mp hp
    have hx : (C.label u).2.2.1 = (C.label v).2.2.1 := by
      funext c
      have := hall c (Finset.mem_univ c)
      by_contra hc
      rw [ite_eq_right hc] at this
      exact (C.ρ_lt_one _ c).ne this
    simp [eKey, h1, h2, hx]
  · intro h
    simp only [eKey, Prod.mk.injEq] at h
    have := congrFun ((pump_row_eq_iff C u v).mpr h) v
    rw [this, pump_diag C v]

/-- Schur powers of a symmetric class actual binary with entries in `[0, 1]`
tend to the indicator of its entries one. -/
theorem schur_approximants {D : Matrix (Fin L.order) (Fin L.order) ℝ} (hD : ClassActual P L D)
    (symm : ∀ a b, D b a = D a b) (nn : ∀ u v, 0 ≤ D u v) (le : ∀ u v, D u v ≤ 1) :
    ∃ A : ℕ → Matrix (Fin L.order) (Fin L.order) ℝ, (∀ k, ClassActual P L (A k)) ∧
      (∀ k a b, A k b a = A k a b) ∧
      ∀ u v, Tendsto (fun k => A k u v) atTop (𝓝 (if D u v = 1 then 1 else 0)) := by
  refine ⟨fun k => Matrix.of fun u v => D u v ^ (k + 1), fun k => ?_, fun k a b => ?_,
    fun u v => ?_⟩
  · show ClassActual P L (Matrix.of fun u v => D u v ^ (k + 1))
    induction k with
    | zero => convert hD using 1; ext; simp
    | succ k ih =>
      have e : (Matrix.of fun u v => D u v ^ (k + 1 + 1)) =
          (Matrix.of fun u v => D u v ^ (k + 1)) ⊙ D := by
        ext u v; simp [Matrix.hadamard_apply, pow_succ]
      rw [e]; exact ClassActual.hadamard ih hD
  · simp only [Matrix.of_apply, symm]
  · simp only [Matrix.of_apply]
    by_cases h : D u v = 1
    · rw [h]; simp only [one_pow, ite_true]; exact tendsto_const_nhds
    · rw [ite_eq_right h]
      exact (tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pow_atTop_nhds_zero_of_lt_one (nn u v) (lt_of_le_of_ne (le u v) h))

end NoPump

open NoPump

/-- **`1_O` is approximable** (Section 36: `P_O`): `Δ(1_E)` scaled, `1_E` the
limit of the Schur powers of `N / scale`. -/
theorem approxEven_oInd (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) :
    (fun x : Fin 2 → Fin L.order => oInd C (x 0) (x 1)) ∈ ApproxEven P L 2 := by
  have hp := hX.1
  have nnX := hp.1.1
  obtain ⟨psdX, -⟩ := hp.1.2
  set D : Matrix (Fin L.order) (Fin L.order) ℝ := C.scale⁻¹ • X with hDdef
  have hD : ClassActual P L D := ClassActual.smul hp.2 (inv_ne_zero C.scale_pos.ne')
  have symm : ∀ a b, D b a = D a b := fun a b => by
    simp only [hDdef, Matrix.smul_apply, smul_eq_mul, psd_symm psdX]
  have nn : ∀ u v, 0 ≤ D u v := fun u v => by
    simp only [hDdef, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr C.scale_pos.le) (nnX u v)
  have le : ∀ u v, D u v ≤ 1 := fun u v => by
    simp only [hDdef, Matrix.smul_apply, smul_eq_mul]
    rw [inv_mul_le_iff₀ C.scale_pos, mul_one]
    exact psd_entry_le psdX C.scale_pos.le (fun a => Or.inr (pump_diag C a)) u v
  have hone : ∀ u v, D u v = 1 ↔ eKey C u = eKey C v := fun u v => by
    simp only [hDdef, Matrix.smul_apply, smul_eq_mul]
    rw [inv_mul_eq_one₀ C.scale_pos.ne', eq_comm, pump_eq_scale_iff]
  obtain ⟨A, hA, hsymm, lim⟩ := schur_approximants hD symm nn le
  have limE : ∀ u v, Tendsto (fun k => A k u v) atTop (𝓝 (eInd C u v)) := fun u v => by
    have := lim u v
    simp only [hone] at this
    exact this
  have hΔ : ∀ k, ClassActual P L (realDiam L.core (A k)) := fun k =>
    classActual_realDiam (hA k) (hsymm k)
  have limΔ : ∀ u v, Tendsto (fun k => realDiam L.core (A k) u v) atTop
      (𝓝 (realDiam L.core (eInd C) u v)) := by
    intro u v
    unfold realDiam
    exact tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun d _ => (limE c d).mul_const _
  have h1 : (fun x : Fin 2 → Fin L.order => ((realDiam L.core (eInd C) (x 0) (x 1) : ℝ) : ℂ)) ∈
      ApproxEven P L 2 :=
    ApproxEven.of_tendsto (fun k => ApproxEven.classActual (hΔ k))
      (fun x => (Complex.continuous_ofReal.tendsto _).comp (limΔ _ _))
  set κ : ℝ := ((C.h * C.s * 2 ^ C.e : ℕ) : ℝ) * ((C.h : ℕ) : ℝ) ^ 2 with hκ
  have hκ0 : κ ≠ 0 := by
    have : 0 < C.h := by have := C.two_le_h; omega
    have : 0 < C.h * C.s * 2 ^ C.e := Nat.mul_pos (Nat.mul_pos this C.s_pos) (Nat.two_pow_pos _)
    rw [hκ]; positivity
  refine ApproxEven.congr (ApproxEven.smul h1 ((κ : ℂ)⁻¹)) fun x => ?_
  rw [realDiam_eInd]
  unfold oInd
  split_ifs
  · rw [← hκ]; exact inv_mul_cancel₀ (by exact_mod_cast hκ0)
  · simp

/-! ### The crossings -/

namespace NoPump

/-- A sum over `Fin 4 → α` is a fourfold sum over the entries. -/
theorem sum_fin4 {α : Type} [Fintype α] (f : (Fin 4 → α) → ℂ) :
    ∑ v, f v = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  let e : (Fin 4 → α) ≃ α × α × α × α :=
    { toFun := fun v => (v 0, v 1, v 2, v 3)
      invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      left_inv := fun v => by funext i; fin_cases i <;> rfl
      right_inv := fun t => rfl }
  rw [Fintype.sum_equiv e f (fun t => f ![t.1, t.2.1, t.2.2.1, t.2.2.2]) (fun v => by
    congr 1; funext i; fin_cases i <;> rfl)]
  simp only [Fintype.sum_prod_type]

/-- Regrouping the square around its marks `1, 3`. -/
theorem square_regroup (B0 B1 B2 B3 : Fin L.order → ℂ) (hB2 : ∀ c, conj (B2 c) = B2 c) :
    ∑ a, ∑ b, ∑ c, ∑ d, B0 a * B1 b * B2 c * B3 d *
        (L.core b a * conj (L.core d a) * L.core d c * conj (L.core b c)) =
      ∑ b, ∑ d, B1 b * B3 d * ((∑ a, B0 a * (L.core a b * conj (L.core a d))) *
        conj (∑ c, B2 c * (L.core c b * conj (L.core c d)))) := by
  have body : ∀ a b c d, B0 a * B1 b * B2 c * B3 d *
      (L.core b a * conj (L.core d a) * L.core d c * conj (L.core b c)) =
      B1 b * B3 d * ((B0 a * (L.core a b * conj (L.core a d))) *
        conj (B2 c * (L.core c b * conj (L.core c d)))) := by
    intro a b c d
    rw [map_mul, map_mul, Complex.conj_conj, hB2 c, core_symm_apply b a, core_symm_apply d a,
      core_symm_apply d c, core_symm_apply b c]
    ring
  have rhs : ∀ b d, B1 b * B3 d * ((∑ a, B0 a * (L.core a b * conj (L.core a d))) *
      conj (∑ c, B2 c * (L.core c b * conj (L.core c d)))) =
      ∑ a, ∑ c, B1 b * B3 d * ((B0 a * (L.core a b * conj (L.core a d))) *
        conj (B2 c * (L.core c b * conj (L.core c d)))) := by
    intro b d
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  simp_rw [body, rhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc ∑ a, ∑ c, ∑ d, B1 b * B3 d * ((B0 a * (L.core a b * conj (L.core a d))) *
          conj (B2 c * (L.core c b * conj (L.core c d))))
      = ∑ a, ∑ d, ∑ c, B1 b * B3 d * ((B0 a * (L.core a b * conj (L.core a d))) *
          conj (B2 c * (L.core c b * conj (L.core c d)))) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- **The `O`-averaged square** (Section 34, `crossing_OO`). -/
theorem oSquare_eq (C : SeparatedChart P L X) (j0 j1 j2 j3 : Fin C.h) :
    ∑ a, ∑ b, ∑ c, ∑ d, (if (C.label a).1 = j0 then (1 : ℂ) else 0) *
        (if (C.label b).1 = j1 then (1 : ℂ) else 0) * (if (C.label c).1 = j2 then (1 : ℂ) else 0) *
        (if (C.label d).1 = j3 then (1 : ℂ) else 0) *
        (L.core b a * conj (L.core d a) * L.core d c * conj (L.core b c)) =
      if j0 = j2 ∧ j1 = j3 then
        (((C.h * C.s * 2 ^ C.e) ^ 2 * (C.h ^ 2 * C.s * 2 ^ C.e) : ℕ) : ℂ) else 0 := by
  rw [square_regroup _ _ _ _ (fun c => by split_ifs <;> simp)]
  simp_rw [oCorr_eq]
  set κ1 : ℂ := ((C.h * C.s * 2 ^ C.e : ℕ) : ℂ)
  set z : Fin L.order → ℂ := fun v => (if (C.label v).1 = j1 then (1 : ℂ) else 0) *
    (psiPhase C j0 v * conj (psiPhase C j2 v))
  have pt : ∀ b d, (if (C.label b).1 = j1 then (1 : ℂ) else 0) *
      (if (C.label d).1 = j3 then (1 : ℂ) else 0) *
      ((if (C.label b).1 = (C.label d).1 ∧ (C.label b).2.1 = (C.label d).2.1 ∧
          (C.label b).2.2.1 = (C.label d).2.2.1 then κ1 * (psiPhase C j0 b * conj (psiPhase C j0 d))
        else 0) *
        conj (if (C.label b).1 = (C.label d).1 ∧ (C.label b).2.1 = (C.label d).2.1 ∧
          (C.label b).2.2.1 = (C.label d).2.2.1 then κ1 * (psiPhase C j2 b * conj (psiPhase C j2 d))
        else 0)) =
      (if j1 = j3 then κ1 * conj κ1 else 0) *
        ((if eKey C b = eKey C d then (1 : ℂ) else 0) * (z b * conj (z d))) := by
    intro b d
    simp only [z, eKey, Prod.mk.injEq]
    by_cases hE : (C.label b).1 = (C.label d).1 ∧ (C.label b).2.1 = (C.label d).2.1 ∧
        (C.label b).2.2.1 = (C.label d).2.2.1
    · rw [ite_eq_left hE, ite_eq_left hE, ite_eq_left hE, ← hE.1]
      by_cases h1 : (C.label b).1 = j1 <;> by_cases h3 : j1 = j3
      · subst h3; simp only [h1, ite_true, map_mul, map_one, Complex.conj_conj, mul_one]; ring
      · simp [h1, h3]
      · simp [h1]
      · simp [h1]
    · rw [ite_eq_right hE, ite_eq_right hE, ite_eq_right hE]
      simp
  simp_rw [pt]
  simp_rw [← Finset.mul_sum]
  rw [sum_key_complex (eKey C) z]
  have fib : ∀ b : Fin C.h × Fin C.s × Cube C.e,
      (∑ c ∈ Finset.univ.filter (fun c => eKey C c = b), z c) *
        conj (∑ c ∈ Finset.univ.filter (fun c => eKey C c = b), z c) =
      if b.1 = j1 ∧ j0 = j2 then ((C.h : ℂ)) ^ 2 else 0 := by
    intro b
    rw [sum_eFibre]
    have e : ∀ a₂ : Fin C.h, z (C.label.symm (b.1, b.2.1, b.2.2, a₂)) =
        (if b.1 = j1 then (1 : ℂ) else 0) * (C.α b.1 j0 b.2.2 * conj (C.α b.1 j2 b.2.2)) *
          (C.U b.1 a₂ j0 * conj (C.U b.1 a₂ j2)) := by
      intro a₂
      simp only [z, psiPhase, Equiv.apply_symm_apply, map_mul]
      have hg := gauge_mul_conj C (C.label.symm (b.1, b.2.1, b.2.2, a₂))
      linear_combination ((if b.1 = j1 then (1 : ℂ) else 0) * (C.α b.1 j0 b.2.2 * conj (C.α b.1 j2 b.2.2)) *
          (C.U b.1 a₂ j0 * conj (C.U b.1 a₂ j2))) * hg
    simp_rw [e]
    rw [← Finset.mul_sum, U_col]
    have hα : ∀ j, C.α b.1 j b.2.2 * conj (C.α b.1 j b.2.2) = 1 := fun j => by
      rw [mul_comm]; exact C.α_unimodular _ _ _
    by_cases h1 : b.1 = j1 <;> by_cases h02 : j0 = j2
    · subst h02
      rw [ite_eq_left h1, hα, ite_eq_left rfl, ite_eq_left ⟨h1, rfl⟩]
      simp only [one_mul, Complex.conj_natCast]
      ring
    · simp [h1, h02]
    · simp [h1]
    · simp [h1]
  simp_rw [fib]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  by_cases h02 : j0 = j2 <;> by_cases h13 : j1 = j3
  · subst h02; subst h13
    rw [Finset.sum_eq_single j1 (fun i _ hi => by simp [hi]) (by simp)]
    simp [κ1, Cube, ZMod.card, map_ofNat]
    ring
  · simp [h13]
  · simp [h02]
  · simp [h02]

/-- **The `F/O`-averaged square** (Section 34, `crossing_FG` with the `G`-legs
averaged over `O`): marks `0, 2` summed over `F`-classes, marks `1, 3` over
outer classes. -/
theorem foSquare_eq (C : SeparatedChart P L X) (z0 z2 : Fin C.h × Fin C.s) (j1 j3 : Fin C.h) :
    ∑ a, ∑ b, ∑ c, ∑ d, (if fClass C a = z0 then (1 : ℂ) else 0) *
        (if (C.label b).1 = j1 then (1 : ℂ) else 0) * (if fClass C c = z2 then (1 : ℂ) else 0) *
        (if (C.label d).1 = j3 then (1 : ℂ) else 0) *
        (L.core b a * conj (L.core d a) * L.core d c * conj (L.core b c)) =
      if z0 = z2 ∧ j1 = j3 then
        (((C.h * 2 ^ C.e) ^ 2 * (2 ^ C.e * C.h ^ 2 * C.s ^ 2) : ℕ) : ℂ) else 0 := by
  rw [square_regroup _ _ _ _ (fun c => by split_ifs <;> simp)]
  simp_rw [fCorr_eq]
  set κ2 : ℂ := ((C.h * 2 ^ C.e : ℕ) : ℂ)
  set z : Fin L.order → ℂ := fun v => (if (C.label v).1 = j1 then (1 : ℂ) else 0) *
    (chiPhase C z0 v * conj (chiPhase C z2 v))
  have pt : ∀ b d, (if (C.label b).1 = j1 then (1 : ℂ) else 0) *
      (if (C.label d).1 = j3 then (1 : ℂ) else 0) *
      ((if (C.label b).1 = (C.label d).1 ∧ (C.label b).2.2.1 = (C.label d).2.2.1 then
          κ2 * (chiPhase C z0 b * conj (chiPhase C z0 d)) else 0) *
        conj (if (C.label b).1 = (C.label d).1 ∧ (C.label b).2.2.1 = (C.label d).2.2.1 then
          κ2 * (chiPhase C z2 b * conj (chiPhase C z2 d)) else 0)) =
      (if j1 = j3 then κ2 * conj κ2 else 0) *
        ((if gKey C b = gKey C d then (1 : ℂ) else 0) * (z b * conj (z d))) := by
    intro b d
    simp only [z, gKey, Prod.mk.injEq]
    by_cases hE : (C.label b).1 = (C.label d).1 ∧ (C.label b).2.2.1 = (C.label d).2.2.1
    · rw [ite_eq_left hE, ite_eq_left hE, ite_eq_left hE, ← hE.1]
      by_cases h1 : (C.label b).1 = j1 <;> by_cases h3 : j1 = j3
      · subst h3; simp only [h1, ite_true, map_mul, map_one, Complex.conj_conj, mul_one]; ring
      · simp [h1, h3]
      · simp [h1]
      · simp [h1]
    · rw [ite_eq_right hE, ite_eq_right hE, ite_eq_right hE]
      simp
  simp_rw [pt]
  simp_rw [← Finset.mul_sum]
  rw [sum_key_complex (gKey C) z]
  have fib : ∀ b : Fin C.h × Cube C.e,
      (∑ c ∈ Finset.univ.filter (fun c => gKey C c = b), z c) *
        conj (∑ c ∈ Finset.univ.filter (fun c => gKey C c = b), z c) =
      if b.1 = j1 ∧ z0 = z2 then ((C.h * C.s : ℕ) : ℂ) ^ 2 else 0 := by
    intro b
    rw [sum_gFibre]
    have e : ∀ (p₂ : Fin C.s) (a₂ : Fin C.h), z (C.label.symm (b.1, p₂, b.2, a₂)) =
        (if b.1 = j1 then (1 : ℂ) else 0) * (C.α b.1 z0.1 b.2 * conj (C.α b.1 z2.1 b.2)) *
          (C.A z0.1 b.1 z0.2 p₂ * conj (C.A z2.1 b.1 z2.2 p₂)) *
          (C.U b.1 a₂ z0.1 * conj (C.U b.1 a₂ z2.1)) := by
      intro p₂ a₂
      simp only [z, chiPhase, psiPhase, Equiv.apply_symm_apply, map_mul]
      have hg := gauge_mul_conj C (C.label.symm (b.1, p₂, b.2, a₂))
      linear_combination ((if b.1 = j1 then (1 : ℂ) else 0) *
          (C.α b.1 z0.1 b.2 * conj (C.α b.1 z2.1 b.2)) *
          (C.A z0.1 b.1 z0.2 p₂ * conj (C.A z2.1 b.1 z2.2 p₂)) *
          (C.U b.1 a₂ z0.1 * conj (C.U b.1 a₂ z2.1))) * hg
    simp_rw [e]
    rw [sum_sum_factor, U_col]
    by_cases hz1 : z0.1 = z2.1
    · rw [ite_eq_left hz1, ← hz1, a_rowC]
      have hα : C.α b.1 z0.1 b.2 * conj (C.α b.1 z0.1 b.2) = 1 := by
        rw [mul_comm]; exact C.α_unimodular _ _ _
      by_cases h1 : b.1 = j1 <;> by_cases hz2 : z0.2 = z2.2
      · have hz : z0 = z2 := Prod.ext hz1 hz2
        rw [ite_eq_left h1, hα, ite_eq_left hz2, ite_eq_left ⟨h1, hz⟩]
        simp only [one_mul, map_mul, Complex.conj_natCast]
        push_cast; ring
      · have hz : z0 ≠ z2 := fun h => hz2 (congrArg Prod.snd h)
        simp [h1, hz2, hz]
      · simp [h1]
      · simp [h1]
    · have hz : z0 ≠ z2 := fun h => hz1 (congrArg Prod.fst h)
      rw [ite_eq_right hz1]
      simp [hz]
  simp_rw [fib]
  rw [Fintype.sum_prod_type]
  by_cases hz : z0 = z2 <;> by_cases h13 : j1 = j3
  · subst hz; subst h13
    rw [Finset.sum_eq_single j1 (fun i _ hi => by simp [hi]) (by simp)]
    simp [κ2, Cube, ZMod.card, map_ofNat]
    ring
  · simp [h13]
  · simp [hz]
  · simp [hz]

/-- `compressF` of a tensor that depends only on the `F`-classes of its
colours. -/
theorem compressF_of_fClass (C : SeparatedChart P L X) {n : ℕ}
    (Φ : (Fin n → Fin C.h × Fin C.s) → ℂ) (T : (Fin n → Fin L.order) → ℂ)
    (hT : ∀ u, T u = Φ (fun j => fClass C (u j))) (l : List (Fin C.h × Fin C.s))
    (hl : l.length = n) :
    SymPlGH.Hardness.Ordinary.compressF C T l =
      ((C.h * 2 ^ C.e : ℕ) : ℂ) ^ n * Φ (fun j => l.get (Fin.cast hl.symm j)) := by
  unfold SymPlGH.Hardness.Ordinary.compressF
  rw [dite_eq_left hl]
  set l' : Fin n → Fin C.h × Fin C.s := fun j => l.get (Fin.cast hl.symm j)
  have e : ∀ u : Fin n → Fin L.order,
      (∏ j, if fClass C (u j) = l.get (Fin.cast hl.symm j) then (1 : ℂ) else 0) * T u =
        Φ l' * ∏ j, (if fClass C (u j) = l' j then (1 : ℂ) else 0) := by
    intro u
    by_cases h : ∀ j, fClass C (u j) = l' j
    · rw [hT, show (fun j => fClass C (u j)) = l' from funext h]
      rw [mul_comm]
    · push Not at h
      obtain ⟨j, hj⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)]
      simp
  simp_rw [e]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun j w => if fClass C w = l' j then (1 : ℂ) else 0)]
  have hc : ∀ j, ∑ w, (if fClass C w = l' j then (1 : ℂ) else 0) = ((C.h * 2 ^ C.e : ℕ) : ℂ) := by
    intro j
    rw [Finset.sum_boole, card_fClass_fibre]
  simp_rw [hc]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end NoPump

open NoPump

/-- The `O/O`-crossing tensor: the square with `1_O` at every mark. -/
def oCrossT (C : SeparatedChart P L X) (x : Fin 4 → Fin L.order) : ℂ :=
  ∑ s : Fin 4 → Fin L.order, (∏ i : Fin 4, oInd C (s i) (x i)) * sqTensor L s

/-- The binaries attached to the square for the `F/O` crossing. -/
def foBin (C : SeparatedChart P L X) (i : ℕ) : Fin L.order → Fin L.order → ℂ :=
  if i % 2 = 0 then fIndicator C else oInd C

/-- The `F/O`-crossing tensor: the square with `1_F` at marks `0, 2` and `1_O`
at marks `1, 3`. -/
def oFCrossT (C : SeparatedChart P L X) (x : Fin 4 → Fin L.order) : ℂ :=
  ∑ s : Fin 4 → Fin L.order, (∏ i : Fin 4, foBin C (i : ℕ) (s i) (x i)) * sqTensor L s

/-- The `O/O` crossing tensor is `(h s 2 ^ e) ^ 2 · (h ^ 2 s 2 ^ e)` when the outer classes of
    ports `0, 2` agree and those of ports `1, 3` agree, and zero otherwise. -/
theorem oCrossT_eq (C : SeparatedChart P L X) (x : Fin 4 → Fin L.order) :
    oCrossT C x = if (C.label (x 0)).1 = (C.label (x 2)).1 ∧ (C.label (x 1)).1 = (C.label (x 3)).1
      then (((C.h * C.s * 2 ^ C.e) ^ 2 * (C.h ^ 2 * C.s * 2 ^ C.e) : ℕ) : ℂ) else 0 := by
  unfold oCrossT
  rw [sum_fin4]
  rw [← oSquare_eq C (C.label (x 0)).1 (C.label (x 1)).1 (C.label (x 2)).1 (C.label (x 3)).1]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [Fin.prod_univ_four, oInd, sqTensor, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  rfl

/-- The `O/F` crossing tensor is `(h 2 ^ e) ^ 2 · (2 ^ e h ^ 2 s ^ 2)` when ports `0, 2` have the
    same `F`-class and ports `1, 3` the same outer class, and zero otherwise. -/
theorem oFCrossT_eq (C : SeparatedChart P L X) (x : Fin 4 → Fin L.order) :
    oFCrossT C x = if fClass C (x 0) = fClass C (x 2) ∧ (C.label (x 1)).1 = (C.label (x 3)).1
      then (((C.h * 2 ^ C.e) ^ 2 * (2 ^ C.e * C.h ^ 2 * C.s ^ 2) : ℕ) : ℂ) else 0 := by
  unfold oFCrossT
  rw [sum_fin4]
  rw [← foSquare_eq C (fClass C (x 0)) (fClass C (x 2)) (C.label (x 1)).1 (C.label (x 3)).1]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have f0 : foBin C ((0 : Fin 4) : ℕ) = fIndicator C := by simp [foBin]
  have f1 : foBin C ((1 : Fin 4) : ℕ) = oInd C := by simp [foBin]
  have f2 : foBin C ((2 : Fin 4) : ℕ) = fIndicator C := by simp [foBin]
  have f3 : foBin C ((3 : Fin 4) : ℕ) = oInd C := by simp [foBin]
  simp only [Fin.prod_univ_four, f0, f1, f2, f3, sqTensor, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  rfl

/-- The O-indicator is symmetric. -/
theorem oInd_symm (C : SeparatedChart P L X) (a b : Fin L.order) : oInd C a b = oInd C b a := by
  unfold oInd; simp only [eq_comm]

/-- The F-indicator is symmetric. -/
theorem fIndicator_symm (C : SeparatedChart P L X) (a b : Fin L.order) :
    fIndicator C a b = fIndicator C b a := by
  unfold fIndicator; simp only [eq_comm]

/-- A conditional natural number lies in the range of every ring homomorphism to `ℂ`. -/
theorem mem_range_natCast_ite {K : Type} [Field K] (ι : K →+* ℂ) (p : Prop) [Decidable p] (k : ℕ) :
    (if p then (k : ℂ) else 0) ∈ Set.range ι :=
  ⟨if p then (k : K) else 0, by split_ifs <;> simp⟩

/-- **The map `s L L^*`** (for Lemma 38.5): the `F`-reading of `1_O` is
`(h 2^e)² [a.1 = b.1]`, a binary of `Σ`. -/
theorem oProj_mem (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) {K : Type} [Field K]
    (ι : K →+* ℂ) :
    compressF C (fun x : Fin 2 → Fin L.order => oInd C (x 0) (x 1)) ∈ (residualCalculus C ι).mem 2 ∧
      ∀ a b, compressF C (fun x : Fin 2 → Fin L.order => oInd C (x 0) (x 1)) [a, b] =
        (((C.h * 2 ^ C.e) ^ 2 : ℕ) : ℂ) * (if a.1 = b.1 then 1 else 0) := by
  refine ⟨Residual.PlaneGen.gen ⟨_, ⟨approxEven_oInd hX C, fun x => ?_⟩, rfl⟩, fun a b => ?_⟩
  · refine ⟨if (C.label (x 0)).1 = (C.label (x 1)).1 then 1 else 0, ?_⟩
    unfold oInd
    split_ifs <;> simp
  · rw [compressF_of_fClass C (fun w => if (w 0).1 = (w 1).1 then 1 else 0)
      (fun x : Fin 2 → Fin L.order => oInd C (x 0) (x 1)) (fun u => rfl) [a, b] rfl]
    simp

/-- **The `O/O` crossing on `F`-wires** (for Lemma 38.5). -/
theorem oCross_mem (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) {K : Type} [Field K]
    (ι : K →+* ℂ) :
    compressF C (oCrossT C) ∈ (residualCalculus C ι).mem 4 ∧
      ∀ a b c d, compressF C (oCrossT C) [a, b, c, d] =
        (((C.h * 2 ^ C.e) ^ 4 * ((C.h * C.s * 2 ^ C.e) ^ 2 * (C.h ^ 2 * C.s * 2 ^ C.e)) : ℕ) : ℂ) *
          (if a.1 = c.1 ∧ b.1 = d.1 then 1 else 0) := by
  have hT : oCrossT C ∈ ApproxEven P L 4 :=
    ApproxEven.attach (Bs := fun _ => oInd C) (fun _ => approxEven_oInd hX C)
      (fun _ a b => oInd_symm C a b) approxEven_sq
  refine ⟨Residual.PlaneGen.gen ⟨_, ⟨hT, fun x => ?_⟩, rfl⟩, fun a b c d => ?_⟩
  · rw [oCrossT_eq]; exact mem_range_natCast_ite ι _ _
  · rw [compressF_of_fClass C (fun w => if (w 0).1 = (w 2).1 ∧ (w 1).1 = (w 3).1 then
        (((C.h * C.s * 2 ^ C.e) ^ 2 * (C.h ^ 2 * C.s * 2 ^ C.e) : ℕ) : ℂ) else 0) (oCrossT C)
        (fun u => by rw [oCrossT_eq]; rfl) [a, b, c, d] rfl]
    simp only [List.get_eq_getElem]
    split_ifs <;> simp_all

/-- **The `F/O` crossing on `F`-wires** (for Lemma 38.5): slots `0, 2` are
`F`-legs and slots `1, 3` are `O`-legs, in cyclic order. -/
theorem oFCross_mem (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) (C : SeparatedChart P L X)
    {K : Type} [Field K] (ι : K →+* ℂ) :
    compressF C (oFCrossT C) ∈ (residualCalculus C ι).mem 4 ∧
      ∀ a b c d, compressF C (oFCrossT C) [a, b, c, d] =
        (((C.h * 2 ^ C.e) ^ 4 * ((C.h * 2 ^ C.e) ^ 2 * (2 ^ C.e * C.h ^ 2 * C.s ^ 2)) : ℕ) : ℂ) *
          (if a = c ∧ b.1 = d.1 then 1 else 0) := by
  have hB : ∀ i, (fun x : Fin 2 → Fin L.order => foBin C i (x 0) (x 1)) ∈ ApproxEven P L 2 := by
    intro i
    unfold foBin
    split_ifs
    · exact approxEven_fIndicator nh hX C
    · exact approxEven_oInd hX C
  have hsymm : ∀ i a b, foBin C i a b = foBin C i b a := by
    intro i a b
    unfold foBin
    split_ifs
    · exact fIndicator_symm C a b
    · exact oInd_symm C a b
  have hT : oFCrossT C ∈ ApproxEven P L 4 := ApproxEven.attach hB hsymm approxEven_sq
  refine ⟨Residual.PlaneGen.gen ⟨_, ⟨hT, fun x => ?_⟩, rfl⟩, fun a b c d => ?_⟩
  · rw [oFCrossT_eq]; exact mem_range_natCast_ite ι _ _
  · rw [compressF_of_fClass C (fun w => if w 0 = w 2 ∧ (w 1).1 = (w 3).1 then
        (((C.h * 2 ^ C.e) ^ 2 * (2 ^ C.e * C.h ^ 2 * C.s ^ 2) : ℕ) : ℂ) else 0) (oFCrossT C)
        (fun u => by rw [oFCrossT_eq]; rfl) [a, b, c, d] rfl]
    simp only [List.get_eq_getElem]
    split_ifs <;> simp_all

end SymPlGH.Hardness.Ordinary
