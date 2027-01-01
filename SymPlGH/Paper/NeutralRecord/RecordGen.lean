module

public import SymPlGH.Hardness.Ordinary.RecordValue
public import SymPlGH.Paper.NeutralRecord.RecordAlgebra
public import SymPlGH.Paper.NeutralRecord.CouponChain
public import SymPlGH.Paper.NeutralRecord.CouponTables
public import SymPlGH.Paper.NeutralRecord.CouponTorsion
public import SymPlGH.Paper.NeutralRecord.RecordValue

/-!
# The record block on `F`-wires (Lemma 38.5)

On compiler data at neutral terminals (`NeutralCompilerData`, Lemma 38.3).

Lemma 38.5: the block `K` read on `F`-code wires. The
`F`-reading of a class tensor is the sum of the tensor over the lifts of the
`F`-labels by cube and active labels (`compressF_eq_lift_neutral`). The record block
depends on the cube labels of its terminals only through the equalities
`x_{x₁} = x_{x₂}` and `x_{y₁} = x_{y₂}` (`kBlockHF_neutral`), so its `F`-reading is
a fixed positive count times the value `kF_neutral` on `F`-labels (`compressF_kBlock_neutral`),
which depends on the tag slots through their outer labels only.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open CompilerFactorization Residual Moments Chart
open scoped BigOperators ComplexConjugate Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X}

/-- **The `F`-reading as a sum over lifts** of the `F`-labels. -/
theorem compressF_eq_lift_neutral {n : ℕ} (T : (Fin n → Fin L.order) → ℂ) (l : List (Fin C.h × Fin C.s))
    (hl : l.length = n) :
    compressF C T l = ∑ v : Fin n → Cube C.e × Fin C.h,
      T (fun j => C.label.symm ((l.get (Fin.cast hl.symm j)).1, (l.get (Fin.cast hl.symm j)).2,
        (v j).1, (v j).2)) := by
  unfold compressF
  rw [dite_eq_left hl]
  set lf : Fin n → Fin C.h × Fin C.s := fun j => l.get (Fin.cast hl.symm j)
  have e : ∀ u : Fin n → Fin L.order,
      (∏ j, if fClass C (u j) = l.get (Fin.cast hl.symm j) then (1 : ℂ) else 0) * T u =
        if ∀ j, fClass C (u j) = lf j then T u else 0 := by
    intro u
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
    split_ifs <;> simp
  simp only [e]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun v _ => fun j => C.label.symm ((lf j).1, (lf j).2, (v j).1, (v j).2))
    (fun u _ => fun j => ((C.label (u j)).2.2.1, (C.label (u j)).2.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro v _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    simp [fClass, lf]
  · intro u _
    exact Finset.mem_univ _
  · intro v _
    funext j
    simp
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    funext j
    rw [Equiv.symm_apply_eq]
    have := hu j
    simp only [fClass, Prod.ext_iff] at this
    rw [← this.1, ← this.2]
  · intro v _
    rfl

variable {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ} (D : NeutralCompilerData C M r)
variable {t₀ : ℕ} (enc : D.F.Tag → Fin t₀ → Fin C.h)

/-- The coupon at labels without active label, on a tuple of outer labels. -/
def couponHFO_neutral (z : List (Fin C.h)) (α β : Fin C.h × Fin C.s × Cube C.e) : ℂ :=
  ∑ t, (if List.ofFn (enc t) = z then (1 : ℂ) else 0) * D.F.φ (tagEntry_neutral D t α β)

/-- The coupon reading on `F`-labels depends on the tags only through their outer labels. -/
theorem couponHF_eq_neutral (z : List (Fin L.order)) (α β : Fin C.h × Fin C.s × Cube C.e) :
    couponHF_neutral D enc z α β = couponHFO_neutral D enc (z.map (outerOf_neutral (C := C))) α β := rfl

/-- A default `F`-label. -/
def fZero_neutral (C : SeparatedChart P L X) : Fin C.h × Fin C.s :=
  (⟨0, by have := C.two_le_h; omega⟩, ⟨0, C.s_pos⟩)

/-- **The record block on `F`-labels**, at the slots `x₂, x₁, tags, y₁, y₂, reversed tags`. -/
def kF_neutral (l : List (Fin C.h × Fin C.s)) : ℂ :=
  if (l.getD 1 (fZero_neutral C)).1 = (l.getD 0 (fZero_neutral C)).1 ∧
      (l.getD (2 + t₀) (fZero_neutral C)).1 = (l.getD (3 + t₀) (fZero_neutral C)).1 then
    ((2 : ℂ) ^ C.e)⁻¹ ^ 2 * ∑ y', ∑ y,
      couponHFO_neutral D enc (((l.drop 2).take t₀).map Prod.fst)
          ((l.getD (2 + t₀) (fZero_neutral C)).1, (l.getD (2 + t₀) (fZero_neutral C)).2, y)
          ((l.getD 1 (fZero_neutral C)).1, (l.getD 1 (fZero_neutral C)).2, y') *
        conj (couponHFO_neutral D enc (((l.drop (4 + t₀)).take t₀).map Prod.fst).reverse
          ((l.getD (2 + t₀) (fZero_neutral C)).1, (l.getD (3 + t₀) (fZero_neutral C)).2, y)
          ((l.getD 1 (fZero_neutral C)).1, (l.getD 0 (fZero_neutral C)).2, y'))
  else 0

/-- The number of lifts of the four terminals with equal cube labels in each pair. -/
def kCount_neutral (C : SeparatedChart P L X) (t₀ : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin (2 * t₀ + 4) → Cube C.e × Fin C.h =>
    (v ⟨1, by omega⟩).1 = (v ⟨0, by omega⟩).1 ∧ (v ⟨2 + t₀, by omega⟩).1 = (v ⟨3 + t₀, by omega⟩).1).card

/-- The record count constant is nonzero. -/
theorem kCount_ne_zero_neutral : kCount_neutral C t₀ ≠ 0 := by
  have h0 : 0 < C.h := by have := C.two_le_h; omega
  unfold kCount_neutral
  rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
  exact ⟨fun _ => (0, ⟨0, h0⟩), by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩

/-- The record block as a class tensor on its slots. -/
def kBlockT_neutral (B : (Fin 4 → Fin L.order) → ℂ) (cl : List (Fin L.order) → ℂ) :
    (Fin (2 * t₀ + 4) → Fin L.order) → ℂ :=
  fun u => kBlockL (t₀ := t₀) B cl (List.ofFn u)

/-- **The `F`-reading of the record block.** -/
theorem compressF_kBlock_neutral {B : (Fin 4 → Fin L.order) → ℂ}
    (hB : ∀ u w z v, B ![u, w, z, v] = bandKernel4_neutral C u w z v)
    {cl : List (Fin L.order) → ℂ}
    (hcl : ∀ w u (z : List (Fin L.order)), z.length = t₀ →
      cl (w :: u :: z) = ∑ t, tagMatchInd_neutral D enc t z * D.F.φ (couponTagMatrix_neutral D t w u))
    (l : List (Fin C.h × Fin C.s)) (hl : l.length = 2 * t₀ + 4) :
    compressF C (kBlockT_neutral (t₀ := t₀) B cl) l = (kCount_neutral C t₀ : ℂ) * kF_neutral D enc l := by
  rw [compressF_eq_lift_neutral _ l hl]
  set lf : Fin (2 * t₀ + 4) → Fin C.h × Fin C.s := fun j => l.get (Fin.cast hl.symm j)
  have hval : ∀ v : Fin (2 * t₀ + 4) → Cube C.e × Fin C.h,
      kBlockT_neutral (t₀ := t₀) B cl (fun j => C.label.symm ((lf j).1, (lf j).2, (v j).1, (v j).2)) =
        (if (v ⟨1, by omega⟩).1 = (v ⟨0, by omega⟩).1 ∧
          (v ⟨2 + t₀, by omega⟩).1 = (v ⟨3 + t₀, by omega⟩).1 then (1 : ℂ) else 0) * kF_neutral D enc l := by
    intro v
    set Lv := List.ofFn (fun j => C.label.symm ((lf j).1, (lf j).2, (v j).1, (v j).2)) with hLv
    have hLlen : Lv.length = 2 * t₀ + 4 := by simp [hLv]
    have gLv : ∀ (i : ℕ) (hi : i < 2 * t₀ + 4),
        C.label (Lv.getD i (classZero L)) = ((lf ⟨i, hi⟩).1, (lf ⟨i, hi⟩).2, (v ⟨i, hi⟩).1, (v ⟨i, hi⟩).2) := by
      intro i hi
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [hLv, List.getElem_ofFn, Equiv.apply_symm_apply]
    have gl : ∀ (i : ℕ) (hi : i < 2 * t₀ + 4), l.getD i (fZero_neutral C) = lf ⟨i, hi⟩ := by
      intro i hi
      rw [List.getD_eq_getElem _ _ (by omega)]
      rfl
    have hmap : Lv.map (outerOf_neutral (C := C)) = l.map Prod.fst := by
      apply List.ext_get (by simp [hLv, hl])
      intro n h1 h2
      simp only [List.get_eq_getElem, List.getElem_map, hLv, List.getElem_ofFn, outerOf_neutral,
        Equiv.apply_symm_apply, lf]
      rfl
    have hza : ((Lv.drop 2).take t₀).length = t₀ := by simp [hLlen]; omega
    have hzr : ((Lv.drop (4 + t₀)).take t₀).length = t₀ := by simp [hLlen]; omega
    show kBlockL B cl Lv = _
    unfold kBlockL
    rw [kBlockV_eq_neutral D enc hB hcl _ _ _ _ _ _ hza hzr]
    unfold kBlockHF_neutral kF_neutral
    simp only [couponHF_eq_neutral, List.map_reverse, List.map_take, List.map_drop, hmap]
    rw [gLv 0 (by omega), gLv 1 (by omega), gLv (2 + t₀) (by omega), gLv (3 + t₀) (by omega),
      gl 0 (by omega), gl 1 (by omega), gl (2 + t₀) (by omega), gl (3 + t₀) (by omega)]
    simp only
    by_cases hx : (lf ⟨1, by omega⟩).1 = (lf ⟨0, by omega⟩).1 <;>
    by_cases hy : (lf ⟨2 + t₀, by omega⟩).1 = (lf ⟨3 + t₀, by omega⟩).1 <;>
    by_cases cx : (v ⟨1, by omega⟩).1 = (v ⟨0, by omega⟩).1 <;>
    by_cases cy : (v ⟨2 + t₀, by omega⟩).1 = (v ⟨3 + t₀, by omega⟩).1 <;>
    simp only [hx, hy, cx, cy, and_self, and_true, and_false, ↓reduceIte, mul_zero,
      zero_mul, one_mul, Finset.sum_const_zero]
    simp only [Finset.mul_sum, pow_two, mul_assoc]
  refine (Finset.sum_congr rfl fun v _ => hval v).trans ?_
  rw [← Finset.sum_mul, Finset.sum_boole]
  rfl

/-- The field range of the embedding is closed under complex conjugation. -/
theorem conj_mem_fieldRange_neutral {z : ℂ} (hz : z ∈ D.F.φ.fieldRange) : conj z ∈ D.F.φ.fieldRange := by
  obtain ⟨y, rfl⟩ := hz
  exact ⟨D.σ y, D.σ_conj y⟩

/-- Every coupon reading lies in the field range of the embedding. -/
theorem couponHF_mem_neutral (z : List (Fin L.order)) (α β : Fin C.h × Fin C.s × Cube C.e) :
    couponHF_neutral D enc z α β ∈ D.F.φ.fieldRange := by
  unfold couponHF_neutral tagMatchInd_neutral
  refine D.F.φ.fieldRange.sum_mem fun t _ => D.F.φ.fieldRange.mul_mem ?_ ⟨_, rfl⟩
  split_ifs
  · exact D.F.φ.fieldRange.one_mem
  · exact D.F.φ.fieldRange.zero_mem

/-- Every record block reading lies in the field range of the embedding. -/
theorem kBlockHF_mem_neutral (x₂ x₁ : Fin L.order) (za : List (Fin L.order)) (y₁ y₂ : Fin L.order)
    (zr : List (Fin L.order)) : kBlockHF_neutral D enc x₂ x₁ za y₁ y₂ zr ∈ D.F.φ.fieldRange := by
  have h2 : ((2 : ℂ) ^ C.e)⁻¹ ∈ D.F.φ.fieldRange :=
    D.F.φ.fieldRange.inv_mem (D.F.φ.fieldRange.pow_mem (natCast_mem _ 2) _)
  unfold kBlockHF_neutral
  split_ifs
  · exact D.F.φ.fieldRange.mul_mem h2 (D.F.φ.fieldRange.sum_mem fun y' _ =>
      D.F.φ.fieldRange.mul_mem h2 (D.F.φ.fieldRange.sum_mem fun y _ =>
        D.F.φ.fieldRange.mul_mem (couponHF_mem_neutral D enc _ _ _)
          (conj_mem_fieldRange_neutral D (couponHF_mem_neutral D enc _ _ _))))
  · exact D.F.φ.fieldRange.mul_mem h2 (D.F.φ.fieldRange.sum_mem fun _ _ => D.F.φ.fieldRange.zero_mem)
  · exact D.F.φ.fieldRange.zero_mem

/-- **The record block on `F`-wires is a member of `Σ`.** -/
theorem compressF_kBlock_mem_neutral {B : (Fin 4 → Fin L.order) → ℂ} (hBa : B ∈ ApproxEven P L 4)
    (hB : ∀ u w z v, B ![u, w, z, v] = bandKernel4_neutral C u w z v)
    {cl : List (Fin L.order) → ℂ} (hcla : cl ∈ LiftSet P L (2 + t₀))
    (hcl : ∀ w u (z : List (Fin L.order)), z.length = t₀ →
      cl (w :: u :: z) = ∑ t, tagMatchInd_neutral D enc t z * D.F.φ (couponTagMatrix_neutral D t w u)) :
    compressF C (kBlockT_neutral (t₀ := t₀) B cl) ∈ (residualCalculus C D.F.φ).mem (2 * t₀ + 4) := by
  refine PlaneGen.gen ⟨_, ⟨kBlock_mem hBa hcla, fun u => ?_⟩, rfl⟩
  have hL : (List.ofFn u).length = 2 * t₀ + 4 := List.length_ofFn
  show kBlockL B cl (List.ofFn u) ∈ Set.range D.F.φ
  unfold kBlockL
  rw [kBlockV_eq_neutral D enc hB hcl _ _ _ _ _ _ (by simp; omega) (by simp; omega)]
  obtain ⟨y, hy⟩ := kBlockHF_mem_neutral D enc (List.ofFn u |>.getD 0 (classZero L)) (List.ofFn u |>.getD 1 (classZero L))
    (((List.ofFn u).drop 2).take t₀) ((List.ofFn u).getD (2 + t₀) (classZero L))
    ((List.ofFn u).getD (3 + t₀) (classZero L)) (((List.ofFn u).drop (4 + t₀)).take t₀)
  exact ⟨y, hy⟩

end SymPlGH.Hardness.Ordinary
