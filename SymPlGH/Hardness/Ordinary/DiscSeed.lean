module

public import SymPlGH.Hardness.Ordinary.DiscRead
public import SymPlGH.Problem.GluedTally
public import SymPlGH.Hardness.Ordinary.CrossedProfile
public import SymPlGH.Hardness.Ordinary.OuterCrossedBuilder
public import SymPlGH.Hardness.Ordinary.Chart.ChartNested

@[expose] public section

attribute [local simp] Function.swap

/-!
# The crossed tests of the nested blocks

See Section 32. The disc seed (`discAtom`) is the disc core glued to the three
base/outer squares (`gluedGadget`). Its value is the block factor times
`[o₀ ~E o₃][o₁ ~E o₂] c · N_{b₀}(o₀, o₁)` with `N` the disc value
`Channel.nestedNorm` and `c = (e² a²)³ e⁵` (`discAtom_value`): the junctions
of the squares tie the core's `E`-spokes to the outer pins, the two legs of
the core read `A_{b₀}(u, v)` and `A_{b₂}(v, u) = conj A_{b₀}(u, v)` because
`b₀ ~X b₂`, and `N` is constant on the classes of `E`.

`crossedTestsStatement_of`: the crossed test of width two from drawn atoms
(`rankOne_of_atoms`), with this seed and a crossing atom
(`CrossAtomStatement`), gives the disc values; the test on the outer code
gives the profiles (`nestedProfile_localRankOne_of_oCode`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Crossed

open Matrix SymPlGH.Hardness.Ordinary.Channel SymPlGH.Hardness.Ordinary.Outer SymPlGH.Drawn
open SymPlGH.TwoSorted SymPlGH.Core SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate Classical

/-- Reordering five sums. -/
theorem sum_perm5 {α : Type} [Fintype α] (S : α → α → α → α → α → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, S a b c d e = ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, S a b c d e := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, S a b c d e = ∑ a, ∑ b, ∑ d, ∑ c, ∑ e, S a b c d e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ d, ∑ e, ∑ c, S a b c d e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ e, ∑ c, S a b c d e := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ e, ∑ b, ∑ c, S a b c d e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ e, ∑ b, ∑ c, S a b c d e := Finset.sum_comm
    _ = ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, S a b c d e := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The disc entries depend on the base colour only through its class. -/
theorem nestedEntry_congr_base (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) {y₀ y₁ : ι}
    (h : X.r y₀ y₁) (z z' : ι) : nestedEntry H X T y₀ z z' = nestedEntry H X T y₁ z z' := by
  unfold nestedEntry
  refine Finset.sum_congr rfl fun y _ => ?_
  have hiff : X.r y₀ y ↔ X.r y₁ y := ⟨fun h' => X.trans' (X.symm' h) h', fun h' => X.trans' h h'⟩
  by_cases hy : X.r y₀ y
  · rw [ite_eq_left hy, ite_eq_left (hiff.mp hy)]
  · rw [ite_eq_right hy, ite_eq_right fun h' => hy (hiff.mpr h')]

omit [DecidableEq ι] in
/-- Nested entries are conjugate symmetric in their last two arguments. -/
theorem nestedEntry_swap (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) (y₀ z z' : ι) :
    nestedEntry H X T y₀ z' z = star (nestedEntry H X T y₀ z z') := by
  rw [nestedEntry_eq_gram, nestedEntry_eq_gram, gramOf_swap]

omit [DecidableEq ι] in
/-- The disc values depend on the base point only through its X-class. -/
theorem nestedNorm_congr_base (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) {y₀ y₁ : ι}
    (h : X.r y₀ y₁) (z z' : ι) : nestedNorm H X T y₀ z z' = nestedNorm H X T y₁ z z' := by
  unfold nestedNorm
  rw [nestedEntry_congr_base H X T h]

section Glued

variable {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (X : Setoid ι)

/-- **The glued form of a six-port core**: the block factor times `(e² a²)³`
times the core with its junctions tied to the outer pins. -/
theorem gluedB_eq (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (Q : ι → ι → ι → ι → ι → ι → ℂ) (o b : Fin 4 → ι) :
    gluedB H X (hadamardColumnDual H hH X) Q o b =
      (if X.r (b 0) (b 1) ∧ X.r (b 1) (b 2) ∧ X.r (b 2) (b 3) then
        ((e : ℂ) ^ 2 * a * a) ^ 3 else 0) *
      ∑ w₀, ∑ w₁, ∑ w₂, Q (o 0) (b 0) w₀ w₁ (b 2) w₂ *
        (edgeInd (hadamardColumnDual H hH X) (o 1) w₀ *
          edgeInd (hadamardColumnDual H hH X) (o 2) w₁ *
          edgeInd (hadamardColumnDual H hH X) (o 3) w₂) := by
  unfold gluedB
  simp_rw [baseOuterSquare_eq hH X a e wX wE sat]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w₀ _ => Finset.sum_congr rfl fun w₁ _ =>
    Finset.sum_congr rfl fun w₂ _ => ?_
  unfold edgeInd
  by_cases h0 : X.r (b 0) (b 1) <;> by_cases h1 : X.r (b 1) (b 2) <;> by_cases h2 : X.r (b 2) (b 3) <;>
    by_cases k1 : (hadamardColumnDual H hH X).r (o 1) w₀ <;>
    by_cases k2 : (hadamardColumnDual H hH X).r (o 2) w₁ <;>
    by_cases k3 : (hadamardColumnDual H hH X).r (o 3) w₂ <;>
    first | (simp [h0, h1, h2, k1, k2, k3]; done) | (simp [h0, h1, h2, k1, k2, k3]; ring)

end Glued

section Disc

variable {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i)
variable {X : Setoid ι} (incl : X ≤ hadamardColumnDual H hH X)
variable {T : Matrix ι ι ℝ} (hT : T.IsSymm) (off : ∀ y y', ¬ X.r y y' → T y y' = 0)

omit [DecidableEq ι] in
/-- A junction of the squares. -/
theorem junction (E : Setoid ι) {e : ℕ} (wE : ClassAverageWidth E e) (z v : ι) :
    ∑ w, edgeInd E w v * edgeInd E z w = (e : ℂ) * edgeInd E z v := by
  have h1 : ∀ w, edgeInd E w v * edgeInd E z w = edgeInd E v w * edgeInd E z w := fun w => by
    rw [edgeInd_symm E w v]
  simp_rw [h1]
  rw [sum_edgeInd_pair E e wE v z]
  unfold edgeInd
  by_cases h : E.r v z
  · rw [ite_eq_left h, ite_eq_left (E.symm' h), mul_one]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (E.symm' h'), mul_zero]

include hH hsym incl hT off in
/-- **The disc sum**: the disc core with its junctions tied to the outer pins. -/
theorem discSum_eq (e : ℕ) (wE : ClassAverageWidth (hadamardColumnDual H hH X) e)
    (o b : Fin 4 → ι) (hb : X.r (b 0) (b 2)) :
    ∑ w₀, ∑ w₁, ∑ w₂, discQ H X (hadamardColumnDual H hH X) T (o 0) (b 0) w₀ w₁ (b 2) w₂ *
        (edgeInd (hadamardColumnDual H hH X) (o 1) w₀ *
          edgeInd (hadamardColumnDual H hH X) (o 2) w₁ *
          edgeInd (hadamardColumnDual H hH X) (o 3) w₂) =
      (e : ℂ) ^ 5 * edgeInd (hadamardColumnDual H hH X) (o 0) (o 3) *
        edgeInd (hadamardColumnDual H hH X) (o 1) (o 2) * (nestedNorm H X T (b 0) (o 0) (o 1) : ℂ) := by
  set E := hadamardColumnDual H hH X with hE
  unfold discQ
  simp only [Finset.sum_mul]
  refine (sum_perm5 _).trans ?_
  -- the three junctions
  have step : ∀ u v, (∑ w₀, ∑ w₁, ∑ w₂, nestedEntry H X T (b 0) u v * edgeInd E w₀ v *
      edgeInd E w₁ v * nestedEntry H X T (b 2) v u * edgeInd E w₂ u * edgeInd E u (o 0) *
      (edgeInd E (o 1) w₀ * edgeInd E (o 2) w₁ * edgeInd E (o 3) w₂)) =
      (e : ℂ) ^ 3 * (nestedNorm H X T (b 0) u v : ℂ) * edgeInd E u (o 0) * edgeInd E (o 1) v *
        edgeInd E (o 2) v * edgeInd E (o 3) u := by
    intro u v
    have hN : nestedEntry H X T (b 0) u v * nestedEntry H X T (b 2) v u =
        (nestedNorm H X T (b 0) u v : ℂ) := by
      rw [← nestedEntry_congr_base H X T hb, nestedEntry_swap H X T (b 0) u v, nestedNorm,
        Complex.star_def, Complex.mul_conj]
    have expand : (∑ w₀, ∑ w₁, ∑ w₂, nestedEntry H X T (b 0) u v * edgeInd E w₀ v *
        edgeInd E w₁ v * nestedEntry H X T (b 2) v u * edgeInd E w₂ u * edgeInd E u (o 0) *
        (edgeInd E (o 1) w₀ * edgeInd E (o 2) w₁ * edgeInd E (o 3) w₂)) =
        nestedEntry H X T (b 0) u v * nestedEntry H X T (b 2) v u * edgeInd E u (o 0) *
          ((∑ w₀, edgeInd E w₀ v * edgeInd E (o 1) w₀) * ((∑ w₁, edgeInd E w₁ v * edgeInd E (o 2) w₁) *
          (∑ w₂, edgeInd E w₂ u * edgeInd E (o 3) w₂))) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      ring
    rw [expand, junction E wE, junction E wE, junction E wE, hN]
    ring
  simp_rw [step]
  -- `N` is constant on the classes
  have const : ∀ u v, (nestedNorm H X T (b 0) u v : ℂ) * edgeInd E u (o 0) * edgeInd E (o 1) v =
      (nestedNorm H X T (b 0) (o 0) (o 1) : ℂ) * edgeInd E u (o 0) * edgeInd E (o 1) v := by
    intro u v
    by_cases hu : E.r u (o 0)
    · by_cases hv : E.r (o 1) v
      · rw [nestedNorm_dual_left hH hsym incl hT off (b 0) v (E.symm' hu),
          nestedNorm_dual_right hH hsym incl hT off (b 0) (o 0) hv]
      · simp [edgeInd, hv]
    · simp [edgeInd, hu]
  have hsplit : ∀ u v, (e : ℂ) ^ 3 * (nestedNorm H X T (b 0) u v : ℂ) * edgeInd E u (o 0) *
      edgeInd E (o 1) v * edgeInd E (o 2) v * edgeInd E (o 3) u =
      (e : ℂ) ^ 3 * (nestedNorm H X T (b 0) (o 0) (o 1) : ℂ) *
        (edgeInd E u (o 0) * edgeInd E (o 3) u) * (edgeInd E (o 1) v * edgeInd E (o 2) v) := by
    intro u v
    have := const u v
    linear_combination (e : ℂ) ^ 3 * edgeInd E (o 2) v * edgeInd E (o 3) u * this
  simp_rw [hsplit]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hu : ∑ u, edgeInd E u (o 0) * edgeInd E (o 3) u = (e : ℂ) * edgeInd E (o 0) (o 3) := by
    have h1 : ∀ u, edgeInd E u (o 0) * edgeInd E (o 3) u = edgeInd E u (o 0) * edgeInd E (o 3) u :=
      fun _ => rfl
    rw [junction E wE (o 3) (o 0), edgeInd_symm E (o 3) (o 0)]
  have hv : ∑ v, edgeInd E (o 1) v * edgeInd E (o 2) v = (e : ℂ) * edgeInd E (o 1) (o 2) :=
    sum_edgeInd_pair E e wE (o 1) (o 2) ▸ by unfold edgeInd; split_ifs <;> simp
  rw [hu, hv]
  ring

end Disc

/-- **The disc seed**: the disc core glued to the three base/outer squares. -/
def discAtom {b : ℕ} (k : LabelKit b 1) : Gadget b 8 :=
  gluedGadget (discCore k.hm k.hp (k.lab 0) k.indX k.indE) k.hp k.hp k.hm k.hm k.indX k.indX k.indE k.indE

/-- The disc atom is linked. -/
theorem discAtom_linked {b : ℕ} (k : LabelKit b 1) : Linked (discAtom k) :=
  gluedGadget_linked _ _ _ _ _ _ _ _ _ (discCore_linked _ _ _ _ _)

/-- With charged kit labels, the disc atom has zero tally. -/
theorem discAtom_tallied {b : ℕ} (k : LabelKit b 1) (charge : Fin b → ℤ) (chg : k.Charged charge) :
    Tallied (discAtom k) charge (fun _ => 0) := by
  have core := discCore_tallied k.hm k.hp (k.lab 0) k.indX k.indE charge chg.hm chg.hp (chg.lab 0)
    chg.indX chg.indE
  exact gluedGadget_tallied charge _ k.hp k.hp k.hm k.hm k.indX k.indX k.indE k.indE chg.hp chg.hp chg.hm
    chg.hm chg.indX chg.indX chg.indE chg.indE core

section Value

variable {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i)
variable {X : Setoid ι} (incl : X ≤ hadamardColumnDual H hH X)
variable {T : Matrix ι ι ℝ} (hT : T.IsSymm) (off : ∀ y y', ¬ X.r y y' → T y y' = 0)

include hH hsym incl hT off in
/-- **The value of the disc seed.** -/
theorem discAtom_value {K : Type} [Field K] (ce : K →+* ℂ) (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι) {b : ℕ}
    (M : Fin b → Matrix ι ι K) (k : LabelKit b 1)
    (reads : k.Reads ce H X (hadamardColumnDual H hH X) ![T] M) (y : Fin 8 → ι) :
    ce ((discAtom k).value M y) =
      if X.r (y 1) (y 3) ∧ X.r (y 3) (y 5) ∧ X.r (y 5) (y 7) ∧
        (hadamardColumnDual H hH X).r (y 0) (y 6) ∧ (hadamardColumnDual H hH X).r (y 2) (y 4)
      then ((((e : ℝ) ^ 2 * a * a) ^ 3 * (e : ℝ) ^ 5 * nestedNorm H X T (y 1) (y 0) (y 2) : ℝ) : ℂ)
      else 0 := by
  set E := hadamardColumnDual H hH X with hE
  have rlx : ∀ u v, ce (M k.indX u v) = edgeInd X u v := fun u v => by rw [reads.indX]; rfl
  have rle : ∀ u v, ce (M k.indE u v) = edgeInd E u v := fun u v => by rw [reads.indE]; rfl
  have rt : ∀ u v, ce (M (k.lab 0) u v) = (T u v : ℂ) := fun u v => by rw [reads.lab 0]; rfl
  have hval := gluedGadget_value_map M ce H X E 1 1 (hp := k.hp) (hpT := k.hp) (hmT := k.hm)
    (hmc := k.hm) (lx := k.indX) (lxT := k.indX) (le := k.indE) (leT := k.indE)
    reads.hp (fun u v => by rw [reads.hp, hsym]) (fun u v => by rw [reads.hm, hsym]) reads.hm
    reads.indX (fun u v => by
      rw [reads.indX]
      by_cases h : X.r u v
      · rw [ite_eq_left h, ite_eq_left (X.symm' h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (X.symm' h')])
    reads.indE (fun u v => by
      rw [reads.indE]
      by_cases h : E.r u v
      · rw [ite_eq_left h, ite_eq_left (E.symm' h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (E.symm' h')])
    (discCore k.hm k.hp (k.lab 0) k.indX k.indE) (discQ H X E T)
    (fun k6 => discCore_map hsym X E hT ce M reads.hm reads.hp rt rlx rle k6) y
  unfold discAtom
  rw [hval]
  simp only [one_pow, one_mul]
  rw [gluedB_eq hH X a e wX wE sat]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  by_cases hc : X.r (y 1) (y 3) ∧ X.r (y 3) (y 5) ∧ X.r (y 5) (y 7)
  · rw [ite_eq_left hc]
    have hd := discSum_eq hH hsym incl hT off e wE ![y 0, y 2, y 4, y 6] ![y 1, y 3, y 5, y 7]
      (X.trans' hc.1 hc.2.1)
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hd
    rw [← hE] at hd ⊢
    rw [hd]
    unfold edgeInd
    by_cases h1 : E.r (y 0) (y 6)
    · by_cases h2 : E.r (y 2) (y 4)
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, h1, h2⟩]
        push_cast
        ring
      · rw [ite_eq_right h2, ite_eq_right fun (h : X.r (y 1) (y 3) ∧ X.r (y 3) (y 5) ∧ X.r (y 5) (y 7) ∧
          E.r (y 0) (y 6) ∧ E.r (y 2) (y 4)) => h2 h.2.2.2.2]
        ring
    · rw [ite_eq_right h1, ite_eq_right fun (h : X.r (y 1) (y 3) ∧ X.r (y 3) (y 5) ∧ X.r (y 5) (y 7) ∧
          E.r (y 0) (y 6) ∧ E.r (y 2) (y 4)) => h1 h.2.2.2.1]
      ring
  · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩, zero_mul]

end Value

/-- **The crossing atom** of width two, in the form taken by `rankOne_of_atoms`,
at every level datum. -/
def CrossAtomStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHadamard),
    (∀ i j, H i j = H j i) → ∀ (X : Setoid ι) (a e : ℕ), ClassAverageWidth X a →
      ClassAverageWidth (hadamardColumnDual H hH X) e → a * e = Fintype.card ι →
      X ≤ hadamardColumnDual H hH X → ∀ {nT : ℕ} (Ts : Fin nT → Matrix ι ι ℝ),
      ∃ crossAtom : ∀ {b : ℕ}, LabelKit b nT → Gadget b 8,
        (∀ {b : ℕ} {K : Type} [Field K] (ce : K →+* ℂ) (M : Fin b → Matrix ι ι K)
          (k : LabelKit b nT), k.Reads ce H X (hadamardColumnDual H hH X) Ts M → ∀ y : Fin 8 → ι,
            ce ((crossAtom k).value M y) =
              if X.r (y 1) (y 3) ∧ X.r (y 3) (y 5) ∧ X.r (y 5) (y 7) ∧
                (hadamardColumnDual H hH X).r (y 0) (y 4) ∧ (hadamardColumnDual H hH X).r (y 2) (y 6)
              then 1 else 0) ∧
        (∀ {b : ℕ} (k : LabelKit b nT), Linked (crossAtom k)) ∧
        (∀ {b : ℕ} (k : LabelKit b nT) (charge : Fin b → ℤ), k.Charged charge →
          Tallied (crossAtom k) charge (fun _ => 0))

/-- **The crossed tests of the nested blocks** (for Lemma 32.7), from
the crossing atom and the test on the outer code. -/
theorem crossedTestsStatement_of (ocode : OCodeTestStatement) (cross : CrossAtomStatement) :
    Chart.CrossedTestsStatement := by
  intro h host nonhard ι _ _ H hH hsym Av access smul mul transpose square X a e T avX avE wX wE sat
    incl avT hT psd nn off
  refine ⟨fun y₀ => ?_, nestedProfile_localRankOne_of_oCode ocode host nonhard hH hsym Av access
    smul mul transpose square X a e avX avE wX wE sat incl avT hT off⟩
  set E := hadamardColumnDual H hH X with hE
  obtain ⟨crossAtom, crossValue, crossLinked, crossTallied⟩ := cross H hH hsym X a e wX wE sat incl ![T]
  let c : ℝ := ((e : ℝ) ^ 2 * a * a) ^ 3 * (e : ℝ) ^ 5
  have hc : 0 < c := by
    have ha : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (width_ne_zero X a wX y₀)
    have he : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero (width_ne_zero E e wE y₀)
    positivity
  let NB : Quotient X → Fin (setoidCount E) → Fin (setoidCount E) → ℝ :=
    fun β k₁ k₂ => c * nestedNorm H X T β.out (setoidRep E k₁) (setoidRep E k₂)
  have toRep : ∀ y z z', nestedNorm H X T y z z' =
      nestedNorm H X T (Quotient.mk X y).out (setoidRep E (setoidIndex E z)) (setoidRep E (setoidIndex E z')) := by
    intro y z z'
    rw [nestedNorm_congr_base H X T (X.symm' (Quotient.mk_out (s := X) y)),
      nestedNorm_dual_left hH hsym incl hT off _ _ (setoidRep_rel E z),
      nestedNorm_dual_right hH hsym incl hT off _ _ (setoidRep_rel E z')]
  have key := rankOne_of_atoms hH X host nonhard hsym Av access a e wX wE sat avX avE (smul _ a avX)
    (smul _ e avE) (nT := 1) ![T] (fun i => by fin_cases i; exact avT)
    (fun k => crossAtom k) (fun ce M k reads y => crossValue ce M k reads y)
    (fun k => crossLinked k) (fun k charge chg => crossTallied k charge chg)
    NB (fun k => discAtom k)
    (fun ce M k reads y => by
      rw [discAtom_value hH hsym incl hT off ce a e wX wE sat M k reads y, toRep (y 1) (y 0) (y 2)])
    (fun k => discAtom_linked k) (fun k charge chg => discAtom_tallied k charge chg)
    (fun β k₁ k₂ => by simp only [NB]; rw [nestedNorm_symm])
    (fun β k₁ k₂ => mul_nonneg hc.le (Complex.normSq_nonneg _))
    (fun β k₁ k₂ hk => by
      simp only [NB] at hk ⊢
      exact mul_ne_zero hc.ne' (nestedNorm_diag_ne_zero H X T (right_ne_zero_of_mul hk)))
  refine localRankOne_of_classes (nestedNorm H X T y₀) (setoidIndex E)
    (fun k₁ k₂ => nestedNorm H X T (Quotient.mk X y₀).out (setoidRep E k₁) (setoidRep E k₂))
    (fun z z' => toRep y₀ z z') (fun k₁ k₂ => nestedNorm_symm H X T _ _ _) fun k₁ k₂ hk => ?_
  have hk' : NB (Quotient.mk X y₀) k₁ k₂ ≠ 0 := mul_ne_zero hc.ne' hk
  have := key (Quotient.mk X y₀) k₁ k₂ hk'
  simp only [NB] at this
  have hc2 : c * c ≠ 0 := mul_ne_zero hc.ne' hc.ne'
  apply mul_left_cancel₀ hc2
  linear_combination this

end SymPlGH.Hardness.Ordinary.Crossed
