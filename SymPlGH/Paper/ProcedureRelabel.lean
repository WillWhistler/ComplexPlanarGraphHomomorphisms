module

public import SymPlGH.Paper.ProcedureComplete

@[expose] public section

attribute [local simp] Function.swap

/-!
# From a normal form to the labelling found by the steps

Let `A` have a bipartite normal form `F`, and let a labelling pass the class
tests (Steps 1, 2, 7) and read its words, cube, matching of the axes and
indices from the declared rigidity tests on `K = A/(ρ ρ')` (Steps 4 to 7,
`QuotientSpec`). Then the words of the labelling are those of `F` relabelled
by one bijection of the bits and a translation on each side, and its indices
those of `F` relabelled by a bijection on each side (`exists_relabel`).
Relabelling the presentation of `K` given by `F` (Step 3) accordingly presents
`K` with the words and indices of the labelling (`presentedBy_of_form`); a
translation of one side by `t` and of the other by `t'` replaces `κ_j` by
`κ_j⁻¹` where `t_j ≠ t'_j`. The phases of that presentation are those of `F`
divided by roots of unity depending on the magnitude, so they obey the two
laws with the chosen magnitudes (`colourLaws_of_form`).
-/

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices BipartiteData
open scoped BigOperators ComplexConjugate Matrix

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

/-! ### The transposed form -/

/-- The transpose of a complex Hadamard matrix with root-of-unity entries is one. -/
theorem isRootHadamard_transpose {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (h : IsRootHadamard H) :
    IsRootHadamard H.transpose := by
  refine ⟨fun a b => h.1 b a, fun a b => ?_⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact a.elim0
  set N : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun k b => (H b k)⁻¹
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hHN : H * ((m : ℂ)⁻¹ • N) = 1 := by
    ext i j
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply]
    simp only [N, Matrix.of_apply, smul_eq_mul]
    rw [h.2 i j, Matrix.one_apply]
    split_ifs <;> simp [hmC]
  have hNH := mul_eq_one_comm.mp hHN
  have e := congrFun (congrFun hNH b) a
  rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul] at e
  simp only [N, Matrix.of_apply] at e
  simp only [Matrix.transpose_apply]
  have e' : ∑ k, H k a * (H k b)⁻¹ = (m : ℂ) * (if b = a then 1 else 0) := by
    rw [← e]
    field_simp
  rw [e']
  by_cases hab : a = b
  · rw [ite_eq_left hab.symm, ite_eq_left hab, mul_one]
  · rw [ite_eq_right (Ne.symm hab), ite_eq_right hab, mul_zero]

theorem gridFactor_comm {e : ℕ} (κ : Fin e → ℂ) (s u : Fin e → Fin 2) :
    gridFactor κ s u = gridFactor κ u s := by
  unfold gridFactor
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : s j = u j
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The bipartite normal form of the transposed block. -/
def _root_.SymPlGH.Paper.BipartiteNormalForm.transposeForm (F : BipartiteNormalForm A) :
    BipartiteNormalForm (transposeTable A) where
  bits := F.bits
  order := F.order
  rowTwins := F.colTwins
  colTwins := F.rowTwins
  order_pos := F.order_pos
  rowTwins_pos := F.colTwins_pos
  colTwins_pos := F.rowTwins_pos
  rowColour := F.colColour
  colColour := F.rowColour
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four_ne_one := F.coupling_pow_four_ne_one
  hadamard := F.hadamard.transpose
  hadamard_isRootHadamard := isRootHadamard_transpose F.hadamard_isRootHadamard
  rowMagnitude := F.colMagnitude
  colMagnitude := F.rowMagnitude
  rowMagnitude_reduced := F.colMagnitude_reduced
  colMagnitude_reduced := F.rowMagnitude_reduced
  rowPhase := F.colPhase
  colPhase := F.rowPhase
  rowPhase_root := F.colPhase_root
  colPhase_root := F.rowPhase_root
  entry s a k s' a' k' := by
    change A _ _ = _
    rw [F.entry, gridFactor_comm, Matrix.transpose_apply]
    ring
  rowProfileLaw := F.colProfileLaw
  rowSignLaw := F.colSignLaw
  colProfileLaw := F.rowProfileLaw
  colSignLaw := F.rowSignLaw

/-! ### The specification of Steps 4 to 7 -/

namespace Labelling

variable (L : Labelling A)

/-- **Steps 4 to 7 on `K = A/(ρ ρ')`, Form (QR)**: the words are the classes of
`SameWordRows`, Hamming distance one is `AdjacentRows`, the bits of the two
sides are matched by the pairs of quotients of rows and columns that differ in
one bit, and the indices are the classes of `SameCoreRows`, on both sides. -/
structure QuotientSpec : Prop where
  rowWord_iff : ∀ x x', L.rowWord x = L.rowWord x' ↔ SameWordRows L.K x x'
  rowAdj_iff : ∀ x x', hammingDist (L.rowWord x) (L.rowWord x') = 1 ↔ AdjacentRows L.K x x'
  colWord_iff : ∀ y y', L.colWord y = L.colWord y' ↔ SameWordRows (transposeTable L.K) y y'
  colAdj_iff : ∀ y y', hammingDist (L.colWord y) (L.colWord y') = 1 ↔
    AdjacentRows (transposeTable L.K) y y'
  matching : ∀ x x' y y' j k, L.rowWord x' = flipBit (L.rowWord x) j →
    L.colWord y' = flipBit (L.colWord y) k → (¬ SameRatioClass L.K x x' y y' ↔ j = k)
  rowIndex_iff : ∀ x x', L.rowIndex x = L.rowIndex x' ↔ SameCoreRows L.K L.o' x x'
  colIndex_iff : ∀ y y', L.colIndex y = L.colIndex y' ↔ SameCoreRows (transposeTable L.K) L.o y y'

theorem rowWord_surjective : Function.Surjective L.rowWord := fun s =>
  ⟨L.rowRep L.rowBase s, L.rowRep_word _ _⟩
theorem colWord_surjective : Function.Surjective L.colWord := fun s =>
  ⟨L.colRep L.colBase s, L.colRep_word _ _⟩
theorem rowIndex_surjective : Function.Surjective L.rowIndex := fun a =>
  ⟨L.rowRep a fun _ => false, L.rowRep_index _ _⟩
theorem colIndex_surjective : Function.Surjective L.colIndex := fun a =>
  ⟨L.colRep a fun _ => false, L.colRep_index _ _⟩

end Labelling

/-! ### The relabelling -/

section Relabel

variable (F : BipartiteNormalForm A) (L : Labelling A)

theorem rw_surjective : Function.Surjective (rw F) := fun s =>
  ⟨rowOf F s ⟨0, F.order_pos⟩ ⟨0, F.rowTwins_pos⟩, rw_rowOf F _ _ _⟩
theorem cw_surjective : Function.Surjective (cw F) := fun s =>
  ⟨colOf F s ⟨0, F.order_pos⟩ ⟨0, F.colTwins_pos⟩, cw_colOf F _ _ _⟩
theorem ri_surjective : Function.Surjective (ri F) := fun a =>
  ⟨rowOf F (fun _ => false) a ⟨0, F.rowTwins_pos⟩, ri_rowOf F _ _ _⟩
theorem ci_surjective : Function.Surjective (ci F) := fun a =>
  ⟨colOf F (fun _ => false) a ⟨0, F.colTwins_pos⟩, ci_colOf F _ _ _⟩

/-- **The relation between the labelling and the form**: one bijection of the
bits, a translation on each side, a bijection of the indices on each side. -/
structure Relabel where
  perm : Fin F.bits ≃ Fin L.bits
  rowShift : Fin L.bits → Bool
  colShift : Fin L.bits → Bool
  rowIdx : Fin F.order ≃ Fin L.order
  colIdx : Fin F.order ≃ Fin L.order
  rowWord : ∀ x, L.rowWord x = relabelWord perm rowShift (rw F x)
  colWord : ∀ y, L.colWord y = relabelWord perm colShift (cw F y)
  rowIndex : ∀ x, L.rowIndex x = rowIdx (ri F x)
  colIndex : ∀ y, L.colIndex y = colIdx (ci F y)

variable {F L}

/-- A bijection of word cubes from equal word partitions and equal adjacency. -/
theorem exists_cube_relabel {X : Type} {e e' : ℕ} (f : X → Fin e → Bool) (g : X → Fin e' → Bool)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x x', f x = f x' ↔ g x = g x')
    (adj : ∀ x x', hammingDist (f x) (f x') = 1 ↔ hammingDist (g x) (g x') = 1) :
    ∃ (π : Fin e ≃ Fin e') (t : Fin e' → Bool), ∀ x, g x = relabelWord π t (f x) := by
  set φ := equivOfSamePartition f g hf hg h
  have hφ : ∀ x, φ (f x) = g x := equivOfSamePartition_apply f g hf hg h
  have adjφ : ∀ s s', hammingDist (φ s) (φ s') = 1 ↔ hammingDist s s' = 1 := by
    intro s s'
    obtain ⟨x, rfl⟩ := hf s
    obtain ⟨x', rfl⟩ := hf s'
    rw [hφ, hφ]
    exact (adj x x').symm
  obtain ⟨π, t, ht⟩ := exists_perm_translation_of_adj φ adjφ
  exact ⟨π, t, fun x => by rw [← hφ, ht]; rfl⟩

/-- An index bijection from equal index partitions. -/
theorem exists_index_relabel {X : Type} {m m' : ℕ} (f : X → Fin m) (g : X → Fin m')
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x x', f x = f x' ↔ g x = g x') :
    ∃ α : Fin m ≃ Fin m', ∀ x, g x = α (f x) :=
  ⟨equivOfSamePartition f g hf hg h, fun x => (equivOfSamePartition_apply f g hf hg h x).symm⟩

variable (F L)

/-- The magnitudes chosen on the rows, as a rescaling of those of `F`. -/
def rowScale (hC : L.ClassPass) : MagScale L.rowMag (rm F) := hC.rowAligned.scale F

/-- The magnitudes chosen on the columns, as a rescaling of those of `F`. -/
def colScale (hC : L.ClassPass) : MagScale L.colMag (cm F) := hC.colAligned.scale F.transposeForm

variable {F L}

/-- **Steps 4 to 7 recover the labels of the form**, up to one bijection of the
bits, a translation on each side and bijections of the indices. -/
theorem exists_relabel (hC : L.ClassPass) (hQ : L.QuotientSpec) : Nonempty (Relabel F L) := by
  set R := rowScale F L hC
  set R' := colScale F L hC
  have eK : L.K = quotientTable A L.rowMag L.colMag := rfl
  obtain ⟨πL, tL, hL⟩ := exists_cube_relabel (rw F) L.rowWord (rw_surjective F) L.rowWord_surjective
    (fun x x' => (sameWordRows_quotient_iff F R R' x x').symm.trans (hQ.rowWord_iff x x').symm)
    (fun x x' => (adjacentRows_quotient_iff F R R' x x').symm.trans (hQ.rowAdj_iff x x').symm)
  obtain ⟨πR, tR, hR⟩ := exists_cube_relabel (cw F) L.colWord (cw_surjective F) L.colWord_surjective
    (fun y y' => (sameWordCols_quotient_iff F R R' y y').symm.trans (hQ.colWord_iff y y').symm)
    (fun y y' => (adjacentCols_quotient_iff F R R' y y').symm.trans (hQ.colAdj_iff y y').symm)
  obtain ⟨α, hα⟩ := exists_index_relabel (ri F) L.rowIndex (ri_surjective F) L.rowIndex_surjective
    (fun x x' => (sameCoreRows_quotient_iff F R R' L.o' x x').symm.trans
      (hQ.rowIndex_iff x x').symm)
  obtain ⟨α', hα'⟩ := exists_index_relabel (ci F) L.colIndex (ci_surjective F) L.colIndex_surjective
    (fun y y' => (sameCoreCols_quotient_iff F R R' L.o y y').symm.trans (hQ.colIndex_iff y y').symm)
  have same : πL = πR := by
    refine Equiv.ext fun j => ?_
    set G := quotientPresentation F R R'
    set o : Fin F.bits → Bool := fun _ => false
    set a₀ : Fin F.order := ⟨0, F.order_pos⟩
    set x := rowOf F o a₀ ⟨0, F.rowTwins_pos⟩
    set x' := rowOf F (flipBit o j) a₀ ⟨0, F.rowTwins_pos⟩
    set y := colOf F o a₀ ⟨0, F.colTwins_pos⟩
    set y' := colOf F (flipBit o j) a₀ ⟨0, F.colTwins_pos⟩
    have flipG : G.leftWord x' = Function.update (G.leftWord x) j (!G.leftWord x j) := by
      change rw F x' = Function.update (rw F x) j (!rw F x j)
      rw [rw_rowOf, rw_rowOf]; rfl
    have notSame : ¬ SameRatioClass L.K x x' y y' := by
      rw [G.sameRatioClass_iff_of_flip (quotientPresentation_reduced F R R')
        (uniformClasses_quotient F R R') flipG]
      change ¬ (cw F y j = cw F y' j)
      rw [cw_colOf, cw_colOf, flipBit_self]
      simp [o]
    have wx' : L.rowWord x' = flipBit (L.rowWord x) (πL j) := by
      rw [hL, hL, rw_rowOf, rw_rowOf]
      exact translate_flipBit πL tL o j
    have wy' : L.colWord y' = flipBit (L.colWord y) (πR j) := by
      rw [hR, hR, cw_colOf, cw_colOf]
      exact translate_flipBit πR tR o j
    exact (hQ.matching x x' y y' _ _ wx' wy').mp notSame
  subst same
  exact ⟨⟨πL, tL, tR, α, α', hL, hR, hα, hα'⟩⟩

theorem wordFactor_unrelabel {e e' : ℕ} (κ : Fin e → ℂ) (hκ : ∀ i, κ i ≠ 0) (π : Fin e ≃ Fin e')
    (t t' : Fin e' → Bool) (s u : Fin e' → Bool) :
    wordFactor κ (unrelabelWord π t s) (unrelabelWord π t' u) =
      (∏ j, if t j = t' j then 1 else κ (π.symm j)) *
        wordFactor (fun j => if t j = t' j then κ (π.symm j) else (κ (π.symm j))⁻¹) s u := by
  unfold wordFactor unrelabelWord
  rw [← Fintype.prod_equiv π.symm (fun j => if xor (s (π (π.symm j))) (t (π (π.symm j))) =
      xor (u (π (π.symm j))) (t' (π (π.symm j))) then 1 else κ (π.symm j)) _ (fun j => rfl),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Equiv.apply_symm_apply]
  have h := hκ (π.symm j)
  cases s j <;> cases u j <;> cases t j <;> cases t' j <;> simp [h]

/-- The Hadamard factor with its rows and columns renamed. -/
theorem isRootHadamard_reindex {m m' : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (h : IsRootHadamard H)
    (α β : Fin m ≃ Fin m') : IsRootHadamard (fun a b => H (α.symm a) (β.symm b)) := by
  refine ⟨fun a b => h.1 _ _, fun a b => ?_⟩
  have hm : m = m' := by simpa using Fintype.card_congr α
  calc ∑ k, H (α.symm a) (β.symm k) * (H (α.symm b) (β.symm k))⁻¹
      = ∑ k, H (α.symm a) k * (H (α.symm b) k)⁻¹ := Fintype.sum_equiv β.symm _ _ (fun k => rfl)
    _ = if α.symm a = α.symm b then (m : ℂ) else 0 := h.2 _ _
    _ = if a = b then (m' : ℂ) else 0 := by simp only [α.symm.injective.eq_iff, hm]

variable (F L)

/-- **`K` presented with the words and indices of the labelling**, from the
presentation of Step 3 relabelled. -/
def presentedByOfRelabel (hC : L.ClassPass) (ρel : Relabel F L) : L.PresentedBy where
  scale := F.scale / ((rowScale F L hC).c * (colScale F L hC).c) *
    ∏ j, if ρel.rowShift j = ρel.colShift j then 1 else F.coupling (ρel.perm.symm j)
  scale_ne_zero := mul_ne_zero (div_ne_zero F.scale_ne_zero
      (mul_ne_zero (rowScale F L hC).c_ne_zero (colScale F L hC).c_ne_zero))
    (Finset.prod_ne_zero_iff.mpr fun j _ => by
      split_ifs; exacts [one_ne_zero, F.coupling_ne_zero _])
  coupling j := if ρel.rowShift j = ρel.colShift j then F.coupling (ρel.perm.symm j)
    else (F.coupling (ρel.perm.symm j))⁻¹
  coupling_ne_zero j := by
    split_ifs; exacts [F.coupling_ne_zero _, inv_ne_zero (F.coupling_ne_zero _)]
  coupling_pow_four j := by
    split_ifs
    · exact F.coupling_pow_four_ne_one _
    · rw [inv_pow]; exact fun h => F.coupling_pow_four_ne_one _ (inv_eq_one.mp h)
  hadamard a b := F.hadamard (ρel.rowIdx.symm a) (ρel.colIdx.symm b)
  hadamard_isRootHadamard := isRootHadamard_reindex F.hadamard_isRootHadamard _ _
  rowPhase := (quotientPresentation F (rowScale F L hC) (colScale F L hC)).leftPhase
  colPhase := (quotientPresentation F (rowScale F L hC) (colScale F L hC)).rightPhase
  rowPhase_torsion := (quotientPresentation F (rowScale F L hC) (colScale F L hC)).leftPhase_torsion
  colPhase_torsion := (quotientPresentation F (rowScale F L hC)
    (colScale F L hC)).rightPhase_torsion
  entry x y := by
    set G := quotientPresentation F (rowScale F L hC) (colScale F L hC)
    have ex := G.entry x y
    change L.K x y = _ at ex
    rw [ex]
    have hx : rw F x = unrelabelWord ρel.perm ρel.rowShift (L.rowWord x) :=
      (relabelWord_eq_iff _ _ _ _).mp (ρel.rowWord x).symm
    have hy : cw F y = unrelabelWord ρel.perm ρel.colShift (L.colWord y) :=
      (relabelWord_eq_iff _ _ _ _).mp (ρel.colWord y).symm
    have ix : ri F x = ρel.rowIdx.symm (L.rowIndex x) := by
      rw [ρel.rowIndex, Equiv.symm_apply_apply]
    have iy : ci F y = ρel.colIdx.symm (L.colIndex y) := by
      rw [ρel.colIndex, Equiv.symm_apply_apply]
    change F.scale / _ * G.leftPhase x * G.rightPhase y * F.hadamard (ri F x) (ci F y) *
      wordFactor F.coupling (rw F x) (cw F y) = _
    rw [hx, hy, ix, iy, wordFactor_unrelabel F.coupling F.coupling_ne_zero]
    ring

/-- **The phases of the relabelled presentation obey the two laws** with the
chosen magnitudes and the words and indices of the labelling. -/
theorem colourLaws_of_relabel (hC : L.ClassPass) (ρel : Relabel F L) :
    (ColourProfileLaw L.rowWord L.rowIndex L.rowMag (presentedByOfRelabel F L hC ρel).rowPhase ∧
      ColourSignLaw L.rowWord L.rowIndex L.rowMag (presentedByOfRelabel F L hC ρel).rowPhase) ∧
    (ColourProfileLaw L.colWord L.colIndex L.colMag (presentedByOfRelabel F L hC ρel).colPhase ∧
      ColourSignLaw L.colWord L.colIndex L.colMag
        (presentedByOfRelabel F L hC ρel).colPhase) := by
  set R := rowScale F L hC
  set R' := colScale F L hC
  have injR : ∀ x x', R.c * R.φ (rm F x) * rm F x = R.c * R.φ (rm F x') * rm F x' →
    rm F x = rm F x' := by
    intro x x' e
    apply F.rowMagnitude_reduced.2
    have h1 := (R.φ_torsion (rm F x)).isUnit.ne_zero
    have h2 := (R.φ_torsion (rm F x')).isUnit.ne_zero
    have hc := R.c_ne_zero
    have hm := rm_ne_zero F x'
    have e' : R.φ (rm F x) * rm F x = R.φ (rm F x') * rm F x' :=
      mul_left_cancel₀ hc (by linear_combination e)
    have q : rm F x / rm F x' = R.φ (rm F x') / R.φ (rm F x) := by
      field_simp; linear_combination e'
    change IsOfFinOrder (rm F x / rm F x'); rw [q]
    exact tors_div (R.φ_torsion _) (R.φ_torsion _)
  have injC : ∀ y y', R'.c * R'.φ (cm F y) * cm F y = R'.c * R'.φ (cm F y') * cm F y' →
    cm F y = cm F y' := by
    intro y y' e
    apply F.colMagnitude_reduced.2
    have h1 := (R'.φ_torsion (cm F y)).isUnit.ne_zero
    have h2 := (R'.φ_torsion (cm F y')).isUnit.ne_zero
    have hc := R'.c_ne_zero
    have hm := cm_ne_zero F y'
    have e' : R'.φ (cm F y) * cm F y = R'.φ (cm F y') * cm F y' :=
      mul_left_cancel₀ hc (by linear_combination e)
    have q : cm F y / cm F y' = R'.φ (cm F y') / R'.φ (cm F y) := by
      field_simp; linear_combination e'
    change IsOfFinOrder (cm F y / cm F y'); rw [q]
    exact tors_div (R'.φ_torsion _) (R'.φ_torsion _)
  have Fr := (profileLaw_iff F.rowColour F.rowPhase F.rowMagnitude).mp F.rowProfileLaw
  have Fs := (signLaw_iff F.rowColour F.rowPhase F.rowMagnitude).mp F.rowSignLaw
  have Fr' := (profileLaw_iff F.colColour F.colPhase F.colMagnitude).mp F.colProfileLaw
  have Fs' := (signLaw_iff F.colColour F.colPhase F.colMagnitude).mp F.colSignLaw
  obtain ⟨r1, r2⟩ := colourLaws_rescale (rw F) (ri F) (rm F) (rp F) (fun v => R.c * R.φ v * v)
    (fun v => (R.φ v)⁻¹) (fun x x' e => injR x x' e) (fun _ => 1) (fun _ => IsOfFinOrder.one)
    (fun _ => false) Fr Fs
  obtain ⟨c1, c2⟩ := colourLaws_rescale (cw F) (ci F) (cm F) (cp F) (fun v => R'.c * R'.φ v * v)
    (fun v => (R'.φ v)⁻¹) (fun y y' e => injC y y' e) (fun _ => 1) (fun _ => IsOfFinOrder.one)
    (fun _ => false) Fr' Fs'
  obtain ⟨r3, r4⟩ := colourLaws_relabel (rw F) (ri F) _ _ ρel.perm ρel.rowShift ρel.rowIdx r1 r2
  obtain ⟨c3, c4⟩ := colourLaws_relabel (cw F) (ci F) _ _ ρel.perm ρel.colShift ρel.colIdx c1 c2
  have ew : (fun x => relabelWord ρel.perm ρel.rowShift (rw F x)) = L.rowWord :=
    funext fun x => (ρel.rowWord x).symm
  have ei : (fun x => ρel.rowIdx (ri F x)) = L.rowIndex := funext fun x => (ρel.rowIndex x).symm
  have em : (fun x => R.c * R.φ (rm F x) * rm F x) = L.rowMag := funext fun x => (R.eq x).symm
  have ep : (fun x => (fun _ => (1 : ℂ)) (ri F x) * wordSign (fun _ => false) (rw F x) *
      (fun v => (R.φ v)⁻¹) (rm F x) * rp F x) = (presentedByOfRelabel F L hC ρel).rowPhase := by
    funext x
    change _ = rp F x / R.φ (rm F x)
    simp [wordSign, div_eq_mul_inv, mul_comm]
  have ew' : (fun y => relabelWord ρel.perm ρel.colShift (cw F y)) = L.colWord :=
    funext fun y => (ρel.colWord y).symm
  have ei' : (fun y => ρel.colIdx (ci F y)) = L.colIndex := funext fun y => (ρel.colIndex y).symm
  have em' : (fun y => R'.c * R'.φ (cm F y) * cm F y) = L.colMag := funext fun y => (R'.eq y).symm
  have ep' : (fun y => (fun _ => (1 : ℂ)) (ci F y) * wordSign (fun _ => false) (cw F y) *
      (fun v => (R'.φ v)⁻¹) (cm F y) * cp F y) = (presentedByOfRelabel F L hC ρel).colPhase := by
    funext y
    change _ = cp F y / R'.φ (cm F y)
    simp [wordSign, div_eq_mul_inv, mul_comm]
  rw [ew, ei, em, ep] at r3 r4
  rw [ew', ei', em', ep'] at c3 c4
  exact ⟨⟨r3, r4⟩, ⟨c3, c4⟩⟩
end Relabel

end SymPlGH.Paper.Procedure
