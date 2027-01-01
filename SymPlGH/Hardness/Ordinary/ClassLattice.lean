module

public import SymPlGH.Hardness.Ordinary.ClassUnaryTest
public import SymPlGH.Problem.HadamardUniformDualSaturation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The lattice of adjoinable uniform equivalences

Theorem 33.4 and Lemmas 31.2 and 31.3: for uniform equivalences `X`,
`Y` on the class alphabet whose indicators are real adjoinable, the meet and
the join are uniform and `|X ∨ Y| · |X ∧ Y| = |X| · |Y|`
(`latticeWidths_of_adjoinable`).

Proof. Put `W = 1_X 1_Y`, so `W(x, z) = |X(x) ∩ Y(z)|`. Its diagonal is the
meet size; it is constant by the unary test on the carried diagonal
(`ClassPalette.diag_eq`). The matrix `S = W ∘ Wᵀ` is adjoinable, symmetric
and nonnegative with positive diagonal, so by the Liu–Meng structure
every component of its support is complete (`supportForm_of_nonnegativeClass`).
`X`- and `Y`-related colours are adjacent in that support, so any two
colours `x`, `z` of one class of the join have `X(x) ∩ Y(z)` nonempty; it
is then a class of the meet, and `W = r · 1_{X ∨ Y}` with `r` the meet
size. Row sums give `r · |X ∨ Y| = |X| · |Y|`. The text counts
side-preserving homomorphisms of plane bipartite graphs through a star
construction; the Lean proof uses only series and parallel composition and
the unary test.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.TwoSorted SymPlGH.Core
open scoped Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- The `0/1` indicator of an equivalence on the class alphabet. -/
def setoidIndicator (L : OrdLift P) (X : Setoid (Fin L.order)) :
    Matrix (Fin L.order) (Fin L.order) ℝ :=
  fun a b => if X.r a b then 1 else 0

namespace RealAdjoinable

/-- A real class matrix whose positive multiple is adjoinable is adjoinable. -/
theorem of_pos_mul {M : Matrix (Fin L.order) (Fin L.order) ℝ} {t : ℝ} (ht : 0 < t)
    (h : RealAdjoinable L (fun a b => t * M a b)) : RealAdjoinable L M := by
  obtain ⟨R, s, hs, hR, read⟩ := h
  refine ⟨R, s * t, mul_pos hs ht, hR, fun a b => ?_⟩
  rw [read]
  push_cast
  ring

/-- The transpose of a real adjoinable class matrix is adjoinable. -/
theorem transpose {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : RealAdjoinable L M) :
    RealAdjoinable L M.transpose := by
  obtain ⟨R, s, hs, hR, read⟩ := h
  exact ⟨R.transpose, s, hs, hR.transpose, fun a b => read b a⟩

end RealAdjoinable

/-- The meet count `|X(x) ∩ Y(z)|`. -/
def meetCount (X Y : Setoid (Fin L.order)) (x z : Fin L.order) : ℕ :=
  (Finset.univ.filter fun w => X.r x w ∧ Y.r w z).card

/-- The product of two relation indicators counts the common neighbours. -/
theorem indicator_mul_apply (X Y : Setoid (Fin L.order)) (x z : Fin L.order) :
    (setoidIndicator L X * setoidIndicator L Y) x z = meetCount X Y x z := by
  simp only [Matrix.mul_apply, setoidIndicator, meetCount, mul_ite, ite_mul, one_mul, zero_mul,
    mul_zero, ← ite_and]
  rw [Finset.sum_boole]
  congr 2
  ext w
  simp [and_comm]

/-- **The lattice of adjoinable uniform equivalences** (Lemma 31.3). -/
theorem latticeWidths_of_adjoinable_core (nh : ¬ IsTuringHard P) (X Y : Setoid (Fin L.order))
    {a b : ℕ} (wa : ClassAverageWidth X a) (wb : ClassAverageWidth Y b)
    (hX : RealAdjoinable L (setoidIndicator L X)) (hY : RealAdjoinable L (setoidIndicator L Y)) :
    ∃ c d, ClassAverageWidth (X ⊓ Y) c ∧ ClassAverageWidth (X ⊔ Y) d ∧ d * c = a * b := by
  let W := setoidIndicator L X * setoidIndicator L Y
  have hW : RealAdjoinable L W := hX.mul hY
  have readW (x z : Fin L.order) : W x z = meetCount X Y x z := indicator_mul_apply X Y x z
  have diagPos (c : Fin L.order) : 0 < meetCount X Y c c :=
    Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, X.refl' c, Y.refl' c⟩⟩
  -- the meet size is constant
  have meetConst (c d : Fin L.order) : meetCount X Y c c = meetCount X Y d d := by
    obtain ⟨R, s, hs, hR, read⟩ := hW
    obtain ⟨Pal, ext, carries⟩ :=
      ClassAdjoinable.exists_palette L hR (initialPalette P) (initialPalette_carries_edge P)
    have hedge : Pal.Carries (edgeQbar P) := ext _ (initialPalette_carries_edge P)
    have pos (e : Fin L.order) : s * W e e ≠ 0 := by
      rw [readW]
      exact mul_ne_zero hs.ne' (by exact_mod_cast (diagPos e).ne')
    have := Pal.diag_eq hedge carries (fun e => s * W e e) (fun e => read e e)
      (fun e => mul_nonneg hs.le (by rw [readW]; positivity)) nh (pos c) (pos d)
    rw [readW, readW] at this
    exact_mod_cast mul_left_cancel₀ hs.ne' this
  let x₀ : Fin L.order := ⟨0, L.order_pos⟩
  let r := meetCount X Y x₀ x₀
  have hr : 0 < r := diagPos x₀
  -- the support of `W ∘ Wᵀ`
  let S : Matrix (Fin L.order) (Fin L.order) ℝ := fun x z => W x z * W z x
  have hS : RealAdjoinable L S := hW.had hW.transpose
  have nnW (x z : Fin L.order) : 0 ≤ W x z := by rw [readW]; positivity
  have classS := nonnegativeClass_of_realAdjoinable nh hS (fun x z => mul_comm _ _)
    (fun x z => mul_nonneg (nnW x z) (nnW z x))
  obtain ⟨t, block, across, comps⟩ := supportForm_of_nonnegativeClass classS
  have Sdiag (x : Fin L.order) : S x x ≠ 0 := by
    change W x x * W x x ≠ 0
    rw [readW]
    have := diagPos x
    positivity
  have complete (x z : Fin L.order) (h : block x = block z) : S x z ≠ 0 := by
    rcases comps (block x) with all | ⟨side, sides⟩
    · exact all x z rfl h.symm
    · exact absurd ((sides x x rfl rfl).mp (Sdiag x)) (by simp)
  have adjacent (x z : Fin L.order) (h : X.r x z ∨ Y.r x z) : block x = block z := by
    by_contra hb
    have h0 := across x z hb
    change W x z * W z x = 0 at h0
    rw [readW, readW] at h0
    have p1 : 0 < meetCount X Y x z := by
      rcases h with h | h
      · exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, Y.refl' z⟩⟩
      · exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, X.refl' x, h⟩⟩
    have p2 : 0 < meetCount X Y z x := by
      rcases h with h | h
      · exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, X.symm' h, Y.refl' x⟩⟩
      · exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, X.refl' z, Y.symm' h⟩⟩
    have : (0 : ℝ) < meetCount X Y x z * meetCount X Y z x := by positivity
    exact this.ne' h0
  have joinBlock (x z : Fin L.order) (h : (X ⊔ Y).r x z) : block x = block z := by
    rw [Setoid.sup_eq_eqvGen] at h
    induction h with
    | rel x z h => exact adjacent x z h
    | refl => rfl
    | symm x z _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  -- the values of `W` on the join
  have joinValue (x z : Fin L.order) (h : (X ⊔ Y).r x z) : meetCount X Y x z = r := by
    have hS0 := complete x z (joinBlock x z h)
    have hW0 : W x z ≠ 0 := fun e => hS0 (by change W x z * W z x = 0; rw [e, zero_mul])
    rw [readW] at hW0
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hW0))
    obtain ⟨-, hxw, hwz⟩ := Finset.mem_filter.mp hw₀
    show meetCount X Y x z = meetCount X Y x₀ x₀
    rw [← meetConst w₀ x₀]
    unfold meetCount
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨X.trans' (X.symm' hxw) h1, Y.trans' h2 (Y.symm' hwz)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨X.trans' hxw h1, Y.trans' h2 hwz⟩
  have joinZero (x z : Fin L.order) (h : ¬ (X ⊔ Y).r x z) : meetCount X Y x z = 0 := by
    unfold meetCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro w - ⟨h1, h2⟩
    apply h
    have hx : (X ⊔ Y).r x w := (le_sup_left : X ≤ X ⊔ Y) h1
    have hy : (X ⊔ Y).r w z := (le_sup_right : Y ≤ X ⊔ Y) h2
    exact (X ⊔ Y).trans' hx hy
  -- row sums
  have rowSum (x : Fin L.order) :
      r * (matrixAverageClass (X ⊔ Y) x).card = a * b := by
    have left : (∑ z, meetCount X Y x z) = r * (matrixAverageClass (X ⊔ Y) x).card := by
      rw [show (∑ z, meetCount X Y x z) = ∑ z, if (X ⊔ Y).r x z then r else 0 from
        Finset.sum_congr rfl fun z _ => by
          split_ifs with h
          · exact joinValue x z h
          · exact joinZero x z h]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        mul_comm]
      congr 2
    have right : (∑ z, meetCount X Y x z) = a * b := by
      unfold meetCount
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      have inner (w : Fin L.order) :
          (∑ z, if X.r x w ∧ Y.r w z then 1 else 0) = if X.r x w then b else 0 := by
        split_ifs with h
        · simp only [h, true_and]
          rw [← Finset.card_filter, ← wb w]
          unfold matrixAverageClass
          congr
        · simp [h]
      simp only [inner]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, ← wa x]
      unfold matrixAverageClass
      congr
    rw [← left, right]
  refine ⟨r, a * b / r, fun x => ?_, fun x => ?_, ?_⟩
  · show (matrixAverageClass (X ⊓ Y) x).card = meetCount X Y x₀ x₀
    rw [← meetConst x x₀]
    unfold meetCount
    unfold matrixAverageClass
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1, Y.symm' h.2⟩, fun h => ⟨h.1, Y.symm' h.2⟩⟩
  · exact (Nat.div_eq_of_eq_mul_left hr (by rw [← rowSum x, mul_comm])).symm
  · exact Nat.div_mul_cancel ⟨_, (rowSum x₀).symm⟩

end SymPlGH.Hardness.Ordinary
