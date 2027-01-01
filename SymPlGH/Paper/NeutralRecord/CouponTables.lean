module

public import SymPlGH.Hardness.Ordinary.CouponChain
public import SymPlGH.Hardness.Ordinary.MomentSteps
public import SymPlGH.Paper.NeutralRecord.RecordAlgebra
public import SymPlGH.Paper.NeutralRecord.CouponChain

/-!
# The tag tables as cycles of coupons (Section 38)

On compiler data at neutral terminals (`NeutralCompilerData`, Lemma 38.3).

See Section 38. The cycle of `j + k`
tagged coupons with the tags of the `j` oldest coupons summed over all
colours is an approximable even tensor on the remaining `k` tag blocks; its
value at the blocks of a matching tag word `x` is `N^{j t₀}` times the
partial sum `Σ_s Tr(T-word (s, x))` of the tag table, `N` the number of
colours of an outer label (`tableValue_mem_neutral`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open CompilerFactorization Residual
open scoped BigOperators ComplexConjugate Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ}
  (D : NeutralCompilerData C M r) {t₀ : ℕ} (enc : D.F.Tag → Fin t₀ → Fin C.h)

/-- Summing the last slot of a member of the lifted calculus. -/
theorem LiftSet.sumLast_neutral {m : ℕ} {g : List (Fin L.order) → ℂ} (hg : g ∈ LiftSet P L (m + 1)) :
    (fun l => ∑ c, g (l ++ [c])) ∈ LiftSet P L m := by
  have J := LiftSet.juxt hg (LiftSet.one (P := P) (L := L) 1)
  have c := LiftSet.contract (m := m) (k := 0) (LiftSet.cast J (by omega : m + 1 + 1 = m + 2 + 0))
  refine LiftSet.congr c fun l hl => Finset.sum_congr rfl fun z _ => ?_
  have e : l.take m ++ z :: z :: l.drop m = (l ++ [z]) ++ [z] := by
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
    simp
  rw [e, List.take_left' (by simp [hl]), mul_one]

/-- Summing the last `n` slots. -/
theorem LiftSet.sum_last_n_neutral : ∀ (n : ℕ) {m : ℕ} {g : List (Fin L.order) → ℂ}, g ∈ LiftSet P L (m + n) →
    (fun l => lsum n (fun s => g (l ++ s))) ∈ LiftSet P L m
  | 0, m, g, hg => LiftSet.congr hg fun l _ => by simp [lsum_zero]
  | n + 1, m, g, hg => by
    have h1 := LiftSet.sumLast_neutral (m := m + n) (LiftSet.cast hg (by omega))
    have h2 := LiftSet.sum_last_n_neutral n h1
    refine LiftSet.congr h2 fun l _ => ?_
    rw [lsum_append n 1]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [lsum_succ, lsum_zero, List.append_assoc]

/-- The last entry of an appended tuple is the last entry of the second part. -/
theorem append_last_neutral {α : Type} {j k : ℕ} (s : Fin j → α) (x : Fin (k + 1) → α) :
    (Fin.append (m := j) (n := k + 1) s x) (Fin.last (j + k)) = x (Fin.last k) := by
  have e : (Fin.last (j + k) : Fin (j + (k + 1))) = Fin.natAdd j (Fin.last k) := Fin.ext (by simp)
  rw [e, Fin.append_right]

/-- The initial entries of an appended tuple are the appended initial entries. -/
theorem append_castSucc_neutral {α : Type} {j k : ℕ} (s : Fin j → α) (x : Fin (k + 1) → α) :
    (fun i : Fin (j + k) => (Fin.append (m := j) (n := k + 1) s x) (Fin.castSucc i)) =
      Fin.append (m := j) (n := k) s (fun i => x (Fin.castSucc i)) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · have e : (Fin.castSucc (Fin.castAdd k a) : Fin (j + (k + 1))) = Fin.castAdd (k + 1) a := Fin.ext rfl
    rw [e, Fin.append_left, Fin.append_left]
  · have e : (Fin.castSucc (Fin.natAdd j b) : Fin (j + (k + 1))) = Fin.natAdd j (Fin.castSucc b) :=
      Fin.ext rfl
    rw [e, Fin.append_right, Fin.append_right]

/-- **Matching a concatenated word**: the newest blocks match the newest
tags, the remaining blocks the oldest tags. -/
theorem matchBlocks_append_neutral {j : ℕ} (s : Fin j → D.F.Tag) :
    ∀ (k : ℕ) (x : Fin k → D.F.Tag) (Zx Zs : List (Fin L.order)), Zx.length = k * t₀ →
      (MatchBlocks_neutral D enc (j + k) (Fin.append s x) (Zx ++ Zs) ↔
        MatchBlocks_neutral D enc k x Zx ∧ MatchBlocks_neutral D enc j s Zs)
  | 0, x, Zx, Zs, hZ => by
    rw [List.length_eq_zero_iff.mp (by simpa using hZ : Zx.length = 0)]
    have e : Fin.append s x = s := by
      funext i
      exact Fin.append_left s x i
    simp only [List.nil_append, MatchBlocks_neutral, true_and]
    exact Iff.of_eq (congrArg (MatchBlocks_neutral D enc j · Zs) e)
  | k + 1, x, Zx, Zs, hZ => by
    have hk : t₀ ≤ Zx.length := by rw [hZ]; nlinarith
    show MatchBlocks_neutral D enc (j + k + 1) (Fin.append (m := j) (n := k + 1) s x) (Zx ++ Zs) ↔ _
    simp only [MatchBlocks_neutral]
    rw [append_last_neutral, append_castSucc_neutral, List.take_append_of_le_length hk,
      List.drop_append_of_le_length hk,
      matchBlocks_append_neutral s k _ _ _ (by simp [hZ]; ring_nf; omega)]
    (first | (clear * -; tauto) | tauto)

/-- The number of colours of one outer label. -/
def outerCount_neutral (C : SeparatedChart P L X) : ℕ := C.s * 2 ^ C.e * C.h

/-- Summing the outer indicator over colours gives the outer class size. -/
theorem sum_outer_ind_neutral (i : Fin C.h) :
    ∑ c : Fin L.order, (if outerOf_neutral (C := C) c = i then (1 : ℂ) else 0) = (outerCount_neutral C : ℂ) := by
  rw [← C.label.symm.sum_comp]
  simp only [outerOf_neutral, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [outerCount_neutral, Finset.card_univ, Fintype.card_fin, Cube, ZMod.card]
  ring

/-- Summing the block indicator over words gives the product of the outer class sizes. -/
theorem lsum_block_ind_neutral : ∀ (n : ℕ) (e : Fin n → Fin C.h),
    lsum n (fun z : List (Fin L.order) => if List.ofFn e = z.map (outerOf_neutral (C := C)) then (1 : ℂ) else 0) =
      (outerCount_neutral C : ℂ) ^ n
  | 0, e => by simp [lsum_zero]
  | n + 1, e => by
    rw [lsum_succ, pow_succ, mul_comm]
    have h := lsum_block_ind_neutral n (fun i => e i.succ)
    have e1 : ∀ c, lsum n (fun t : List (Fin L.order) =>
        if List.ofFn e = (c :: t).map (outerOf_neutral (C := C)) then (1 : ℂ) else 0) =
        (if outerOf_neutral (C := C) c = e 0 then (1 : ℂ) else 0) * (outerCount_neutral C : ℂ) ^ n := by
      intro c
      rw [← h]
      unfold lsum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [List.ofFn_succ, List.map_cons, List.cons.injEq]
      by_cases hc : e 0 = outerOf_neutral (C := C) c <;> simp [hc, eq_comm]
    simp only [e1, ← Finset.sum_mul, sum_outer_ind_neutral]

/-- **Counting the colourings of tag blocks** matching a tag word. -/
theorem lsum_matchBlocks_neutral : ∀ (j : ℕ) (s : Fin j → D.F.Tag),
    lsum (j * t₀) (fun Zs => if MatchBlocks_neutral D enc j s Zs then (1 : ℂ) else 0) =
      (outerCount_neutral C : ℂ) ^ (j * t₀)
  | 0, s => by simp [lsum_zero, MatchBlocks_neutral]
  | j + 1, s => by
    rw [show (j + 1) * t₀ = t₀ + j * t₀ by ring, lsum_append, pow_add]
    have h := lsum_matchBlocks_neutral j (fun i => s (Fin.castSucc i))
    rw [← lsum_block_ind_neutral t₀ (enc (s (Fin.last j))), ← h]
    unfold lsum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hz : (List.ofFn z).length = t₀ := List.length_ofFn
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [MatchBlocks_neutral, List.take_left' hz, List.drop_left' hz]
    by_cases h1 : List.ofFn (enc (s (Fin.last j))) = (List.ofFn z).map (outerOf_neutral (C := C)) <;>
      by_cases h2 : MatchBlocks_neutral D enc j (fun i => s (Fin.castSucc i)) (List.ofFn w) <;> simp [h1, h2]

/-- The partial sum of the tag table over the `j` oldest tags, times the
colour count, placed on the blocks of the `k` newest tags. -/
def tableValue_neutral (j k : ℕ) (Z : List (Fin L.order)) : ℂ :=
  ∑ x : Fin k → D.F.Tag, (if MatchBlocks_neutral D enc k x Z then (1 : ℂ) else 0) *
    ((outerCount_neutral C : ℂ) ^ (j * t₀) * D.F.φ (∑ s : Fin j → D.F.Tag,
      Matrix.trace (wordProd (couponTagMatrix_neutral D) (j + k) (Fin.append s x))))

variable {coupon : (Fin (2 + t₀) → Fin L.order) → ℂ}

/-- Under the slice form, every chain of `n ≥ 1` coupons lies in the lift set. -/
theorem chainValue_mem'_neutral (approx : coupon ∈ ApproxEven P L (2 + t₀))
    (slice : ∀ u v (z : Fin t₀ → Fin L.order), coupon (Fin.append ![u, v] z) =
      ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (z j)).1),
        D.F.φ (couponTagMatrix_neutral D t u v)) :
    ∀ n, 0 < n → chainValue_neutral D enc n ∈ LiftSet P L (2 + n * t₀)
  | 0, h => absurd h (lt_irrefl 0)
  | k + 1, _ => chainValue_mem_neutral D enc approx slice k

/-- **The partial sums of the tag tables are approximable.** -/
theorem tableValue_mem_neutral (approx : coupon ∈ ApproxEven P L (2 + t₀))
    (slice : ∀ u v (z : Fin t₀ → Fin L.order), coupon (Fin.append ![u, v] z) =
      ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (z j)).1),
        D.F.φ (couponTagMatrix_neutral D t u v))
    (j k : ℕ) (hjk : 0 < j + k) : tableValue_neutral D enc j k ∈ LiftSet P L (k * t₀) := by
  have hch := chainValue_mem'_neutral D enc approx slice (j + k) hjk
  have cyc := LiftSet.cap (LiftSet.cast hch (show 2 + (j + k) * t₀ = 2 + (k * t₀ + j * t₀) by ring))
  have S := LiftSet.sum_last_n_neutral (j * t₀) (m := k * t₀) cyc
  refine LiftSet.congr S fun Z hZ => ?_
  have e1 : ∀ g : (Fin (j + k) → D.F.Tag) → ℂ, ∑ t, g t = ∑ s : Fin j → D.F.Tag, ∑ x : Fin k → D.F.Tag,
      g (Fin.append s x) := fun g => by
    rw [← (Fin.appendEquiv j k).sum_comp, Fintype.sum_prod_type]
    rfl
  simp only [chainValue_neutral, e1, fun s x Zs => matchBlocks_append_neutral D enc s k x Z Zs hZ, ite_and,
    ite_mul, one_mul, zero_mul]
  unfold lsum
  rw [Finset.sum_congr rfl fun Zs _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun Zs _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  unfold tableValue_neutral
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : MatchBlocks_neutral D enc k x Z
  · simp only [hx, ↓reduceIte, one_mul, map_sum, Matrix.trace, Matrix.diag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    have hc := lsum_matchBlocks_neutral D enc j s'
    unfold lsum at hc
    rw [← hc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Zs _ => ?_
    by_cases hs : MatchBlocks_neutral D enc j s' (List.ofFn Zs) <;> simp [hs]
  · simp [hx]

end SymPlGH.Hardness.Ordinary
