module

public import SymPlGH.Paper.Section31InsertableExtras
public import SymPlGH.Hardness.Ordinary.ClassLattice

@[expose] public section

attribute [local simp] Function.swap

/-!
# The lattice of insertable partitions, in full (Lemma 31.3)

Lemma 31.3 with "insertable" as printed (Section 31): for uniform partitions `X`, `Y` of the
indices whose indicators are insertable (members of an insertable list on indices,
`IndexListInsertable`, or insertable together with a palette carrying the edge), the meet and the
join are uniform and `|X ∨ Y| · |X ∧ Y| = |X| · |Y|`.

The proof is that of `latticeWidths_of_adjoinable`: `W = 1_X 1_Y` counts `|X(x) ∩ Y(z)|`; its
diagonal is constant by the unary test (`InsertableTogether.diag_eq`); the support of `W ∘ Wᵀ` has
complete components by the structure of Liu and Meng (`InsertableTogether.nonnegativeClass`).

* `latticeWidths_together`: Lemma 31.3 for indicators insertable together with a palette.
* `latticeWidths_full`: **Lemma 31.3** as printed.
-/

noncomputable section

namespace SymPlGH.Paper.Together

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.TwoSorted SymPlGH.Core SymPlGH.Hardness.Ordinary SymPlGH.Paper.IndexInsertable
open scoped Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **Lemma 31.3 (the lattice of insertable partitions)** for partitions whose indicators are
insertable together with a palette `Pal₀` that carries the edge. -/
theorem latticeWidths_together (nh : ¬ IsTuringHard P) (Pal₀ : ClassPalette P)
    (hedge : Pal₀.Carries (edgeQbar P)) (X Y : Setoid (Fin L.order))
    {a b : ℕ} (wa : ClassAverageWidth X a) (wb : ClassAverageWidth Y b)
    (hX : InsertableTogether L Pal₀ (setoidIndicator L X))
    (hY : InsertableTogether L Pal₀ (setoidIndicator L Y)) :
    ∃ c d, ClassAverageWidth (X ⊓ Y) c ∧ ClassAverageWidth (X ⊔ Y) d ∧ d * c = a * b := by
  let W := setoidIndicator L X * setoidIndicator L Y
  have hW : InsertableTogether L Pal₀ W := hX.mul hY
  have readW (x z : Fin L.order) : W x z = meetCount X Y x z := indicator_mul_apply X Y x z
  have diagPos (c : Fin L.order) : 0 < meetCount X Y c c :=
    Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, X.refl' c, Y.refl' c⟩⟩
  -- the meet size is constant
  have meetConst (c d : Fin L.order) : meetCount X Y c c = meetCount X Y d d := by
    have := InsertableTogether.diag_eq hedge nh hW (fun e => by rw [readW]; positivity)
      (a := c) (b := d) (by rw [readW]; exact_mod_cast (diagPos c).ne')
      (by rw [readW]; exact_mod_cast (diagPos d).ne')
    rw [readW, readW] at this
    exact_mod_cast this
  let x₀ : Fin L.order := ⟨0, L.order_pos⟩
  let r := meetCount X Y x₀ x₀
  have hr : 0 < r := diagPos x₀
  -- the support of `W ∘ Wᵀ`
  let S : Matrix (Fin L.order) (Fin L.order) ℝ := fun x z => W x z * W z x
  have hS : InsertableTogether L Pal₀ S := hW.had hW.transpose
  have nnW (x z : Fin L.order) : 0 ≤ W x z := by rw [readW]; positivity
  have classS := InsertableTogether.nonnegativeClass nh hS (fun x z => mul_comm _ _)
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

/-- **Lemma 31.3 (the lattice of insertable partitions).** Suppose that the problem of `P` is
not #P-hard. Let `X` and `Y` be partitions of the indices into parts of `a` and of `b` indices
whose indicators are insertable (members of an insertable list `Xs`). Then the parts of `X ∧ Y`
have one size `c`, the parts of `X ∨ Y` have one size `d`, and `d c = a b`. -/
theorem latticeWidths_full (nh : ¬ IsTuringHard P) (X Y : Setoid (Fin L.order))
    {a b : ℕ} (wa : ClassAverageWidth X a) (wb : ClassAverageWidth Y b)
    {k : ℕ} (Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ) (ins : IndexListInsertable L Xs)
    (iX : Fin k) (hiX : ∀ u v, Xs iX u v = (setoidIndicator L X u v : ℂ))
    (iY : Fin k) (hiY : ∀ u v, Xs iY u v = (setoidIndicator L Y u v : ℂ)) :
    ∃ c d, ClassAverageWidth (X ⊓ Y) c ∧ ClassAverageWidth (X ⊔ Y) d ∧ d * c = a * b := by
  obtain ⟨Pal₀, hedge, mem⟩ := exists_palette_of_indexListInsertable ins
  exact latticeWidths_together nh Pal₀ hedge X Y wa wb (mem iX _ hiX) (mem iY _ hiY)

/-- **Lemma 31.3 (partition test).** The printed statement: `SymPlGH.Paper.Together.latticeWidths_full`. -/
alias _root_.SymPlGH.Hardness.Ordinary.latticeWidths_of_adjoinable := SymPlGH.Paper.Together.latticeWidths_full

end SymPlGH.Paper.Together
