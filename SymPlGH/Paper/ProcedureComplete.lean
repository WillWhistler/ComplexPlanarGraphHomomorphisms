module

public import SymPlGH.Paper.ProcedureSound

/-!
# Completeness of Steps 8 and 9

Suppose the table `K = A/(ρ ρ')` of a labelling is presented with its words and
indices: `K(x, y) = μ ∏_ν κ_ν^{[w_ν(x) ≠ w'_ν(y)]} H(ι(x), ι'(y)) φ(x) φ'(y)`
with `μ ≠ 0`, couplings outside `{0, ±1, ±i}`, a complex Hadamard matrix `H`
with root-of-unity entries and root-of-unity phases (`PresentedBy`). Then the
cross ratio of Step 8 is `κ_ν²` (`crossRatioAt_eq`), so the chosen square root
is `±κ_ν`, and for every such choice Step 8 passes (`step8Pass_of_presented`).
The computed phases are the given ones times a root of unity of the index and
a sign character of the word, the character of the bits where the other
square root was chosen (`rowPhaseOf_eq`, `colPhaseOf_eq`); so Step 9 passes as
soon as the given phases obey the two laws with the chosen magnitudes
(`step9Pass_of_presented`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices
open scoped BigOperators ComplexConjugate Matrix

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

/-- A complex Hadamard matrix stays one when its rows and columns are
multiplied by roots of unity. -/
theorem isRootHadamard_scale {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : IsRootHadamard H)
    (c : ℂ) (g h : Fin m → ℂ) (hc : IsOfFinOrder c) (hg : ∀ a, IsOfFinOrder (g a))
    (hh : ∀ b, IsOfFinOrder (h b)) :
    IsRootHadamard (fun a b => c * g a * h b * H a b) := by
  refine ⟨fun a b => ((hc.mul (hg a)).mul (hh b)).mul (hH.1 a b), fun a b => ?_⟩
  have hc0 := hc.isUnit.ne_zero
  have e : ∀ k, c * g a * h k * H a k * (c * g b * h k * H b k)⁻¹ =
      g a / g b * (H a k * (H b k)⁻¹) := by
    intro k
    have := (hg b).isUnit.ne_zero
    have := (hh k).isUnit.ne_zero
    have := (hH.1 b k).isUnit.ne_zero
    field_simp
  simp_rw [e, ← Finset.mul_sum, hH.2 a b]
  split_ifs with hab
  · rw [hab, div_self ((hg b).isUnit.ne_zero), one_mul]
  · rw [mul_zero]

theorem wordSign_ne_zero' {e : ℕ} (b s : Fin e → Bool) : (wordSign b s : ℂ) ≠ 0 :=
  (isOfFinOrder_wordSign b s).isUnit.ne_zero

theorem wordSign_cases {e : ℕ} (b s : Fin e → Bool) :
    (wordSign b s : ℂ) = 1 ∨ (wordSign b s : ℂ) = -1 := by
  have h := wordSign_sq b s
  have : ((wordSign b s : ℂ) - 1) * (wordSign b s + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with e | e
  · exact Or.inl (sub_eq_zero.mp e)
  · exact Or.inr (eq_neg_of_add_eq_zero_left e)

namespace Labelling

variable (L : Labelling A)

/-- **The table `K` presented with the words and indices of the labelling.** -/
structure PresentedBy where
  scale : ℂ
  scale_ne_zero : scale ≠ 0
  coupling : Fin L.bits → ℂ
  coupling_ne_zero : ∀ ν, coupling ν ≠ 0
  coupling_pow_four : ∀ ν, coupling ν ^ 4 ≠ 1
  hadamard : Matrix (Fin L.order) (Fin L.order) ℂ
  hadamard_isRootHadamard : IsRootHadamard hadamard
  rowPhase : Fin l → ℂ
  colPhase : Fin r → ℂ
  rowPhase_torsion : ∀ x, IsOfFinOrder (rowPhase x)
  colPhase_torsion : ∀ y, IsOfFinOrder (colPhase y)
  entry : ∀ x y, L.K x y = scale * wordFactor coupling (L.rowWord x) (L.colWord y) *
    hadamard (L.rowIndex x) (L.colIndex y) * rowPhase x * colPhase y

variable {L} (P : L.PresentedBy)

namespace PresentedBy

theorem hadamard_ne_zero (a b) : P.hadamard a b ≠ 0 :=
  (P.hadamard_isRootHadamard.1 a b).isUnit.ne_zero
theorem rowPhase_ne_zero (x) : P.rowPhase x ≠ 0 := (P.rowPhase_torsion x).isUnit.ne_zero
theorem colPhase_ne_zero (y) : P.colPhase y ≠ 0 := (P.colPhase_torsion y).isUnit.ne_zero

theorem wordFactor_unit_zero (ν : Fin L.bits) :
    wordFactor P.coupling (L.unitWord ν) (fun _ => false) = P.coupling ν := by
  unfold wordFactor Labelling.unitWord
  rw [Finset.prod_eq_single ν]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem wordFactor_zero_unit (ν : Fin L.bits) :
    wordFactor P.coupling (fun _ => false) (L.unitWord ν) = P.coupling ν := by
  rw [wordFactor_comm]; exact P.wordFactor_unit_zero ν

/-- **The cross ratio of Step 8 is `κ_ν²`.** -/
theorem crossRatioAt_eq (ν : Fin L.bits) : L.crossRatioAt ν = P.coupling ν ^ 2 := by
  unfold crossRatioAt Labelling.o Labelling.o'
  simp only [P.entry, L.rowRep_word, L.rowRep_index, L.colRep_word, L.colRep_index,
    P.wordFactor_unit_zero, P.wordFactor_zero_unit, wordFactor_self]
  have := P.scale_ne_zero
  have := P.hadamard_ne_zero L.rowBase L.colBase
  have := P.rowPhase_ne_zero (L.rowRep L.rowBase (L.unitWord ν))
  have := P.rowPhase_ne_zero (L.rowRep L.rowBase fun _ => false)
  have := P.colPhase_ne_zero (L.colRep L.colBase (L.unitWord ν))
  have := P.colPhase_ne_zero (L.colRep L.colBase fun _ => false)
  field_simp

end PresentedBy

/-- The bits where the chosen square root is the negative one. -/
def signBits (P : L.PresentedBy) : Fin L.bits → Bool := fun ν =>
    decide (L.coupling ν = -P.coupling ν)

variable (hsq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν)
include P hsq

theorem coupling_eq_sign (ν : Fin L.bits) :
    L.coupling ν = (if signBits P ν then -1 else 1) * P.coupling ν := by
  have e := (hsq ν).trans (P.crossRatioAt_eq ν)
  have : (L.coupling ν - P.coupling ν) * (L.coupling ν + P.coupling ν) = 0 := by
    linear_combination e
  unfold signBits
  rcases mul_eq_zero.mp this with h | h
  · have h' : L.coupling ν = P.coupling ν := sub_eq_zero.mp h
    by_cases hn : L.coupling ν = -P.coupling ν
    · have : P.coupling ν = 0 := by linear_combination (hn - h') / 2
      exact absurd this (P.coupling_ne_zero ν)
    · simp [h']
  · have h' : L.coupling ν = -P.coupling ν := eq_neg_of_add_eq_zero_left h
    simp [h']

theorem couplingProd_eq (s : Fin L.bits → Bool) :
    L.couplingProd s = (∏ ν, if s ν then P.coupling ν else 1) * wordSign (signBits P) s := by
  unfold couplingProd wordSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [coupling_eq_sign P hsq ν]
  cases s ν <;> cases signBits P ν <;> simp

omit hsq in
theorem wordFactor_zero_eq (s : Fin L.bits → Bool) :
    wordFactor P.coupling s (fun _ => false) = ∏ ν, if s ν then P.coupling ν else 1 := by
  unfold wordFactor
  refine Finset.prod_congr rfl fun ν _ => ?_
  cases s ν <;> simp

theorem wordFactor_eq_sign (s u : Fin L.bits → Bool) :
    wordFactor L.coupling s u =
      wordFactor P.coupling s u * wordSign (signBits P) s * wordSign (signBits P) u := by
  unfold wordFactor wordSign
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [coupling_eq_sign P hsq ν]
  cases s ν <;> cases u ν <;> cases signBits P ν <;> simp

theorem rowGauge_eq (a : Fin L.order) (s : Fin L.bits → Bool) :
    L.rowGauge a s = P.rowPhase (L.rowRep a s) /
      (P.rowPhase (L.rowRep a fun _ => false) * wordSign (signBits P) s) := by
  unfold rowGauge
  rw [couplingProd_eq P hsq, P.entry, P.entry]
  simp only [L.rowRep_word, L.rowRep_index, Labelling.o', L.colRep_word, L.colRep_index,
    wordFactor_zero_eq P, Bool.false_eq_true, ite_false,
    Finset.prod_const_one, mul_one]
  have := P.scale_ne_zero
  have := P.hadamard_ne_zero a L.colBase
  have := P.rowPhase_ne_zero (L.rowRep a fun _ => false)
  have := P.colPhase_ne_zero (L.colRep L.colBase fun _ => false)
  have := wordSign_ne_zero' (signBits P) s
  have hp : (∏ ν, if s ν then P.coupling ν else (1 : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ν _ => by split_ifs; exacts [P.coupling_ne_zero ν, one_ne_zero]
  field_simp

theorem colGauge_eq (b : Fin L.order) (u : Fin L.bits → Bool) :
    L.colGauge b u = P.colPhase (L.colRep b u) /
      (P.colPhase (L.colRep b fun _ => false) * wordSign (signBits P) u) := by
  unfold colGauge
  rw [couplingProd_eq P hsq, P.entry, P.entry]
  simp only [L.colRep_word, L.colRep_index, Labelling.o, L.rowRep_word, L.rowRep_index]
  rw [wordFactor_comm P.coupling (fun _ => false) u, wordFactor_zero_eq P, wordFactor_self]
  simp only [mul_one]
  have := P.scale_ne_zero
  have := P.hadamard_ne_zero L.rowBase b
  have := P.colPhase_ne_zero (L.colRep b fun _ => false)
  have := P.rowPhase_ne_zero (L.rowRep L.rowBase fun _ => false)
  have := wordSign_ne_zero' (signBits P) u
  have hp : (∏ ν, if u ν then P.coupling ν else (1 : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ν _ => by split_ifs; exacts [P.coupling_ne_zero ν, one_ne_zero]
  field_simp

omit hsq in
theorem rowTwin_eq (x : Fin l) :
    L.rowTwin x = P.rowPhase x / P.rowPhase (L.rowRep (L.rowIndex x) (L.rowWord x)) := by
  unfold rowTwin
  rw [P.entry, P.entry, L.rowRep_word, L.rowRep_index]
  have := P.scale_ne_zero
  have := P.hadamard_ne_zero (L.rowIndex x) (L.colIndex L.o')
  have := P.rowPhase_ne_zero (L.rowRep (L.rowIndex x) (L.rowWord x))
  have := P.colPhase_ne_zero L.o'
  have := wordFactor_ne_zero P.coupling_ne_zero (L.rowWord x) (L.colWord L.o')
  field_simp

omit hsq in
theorem colTwin_eq (y : Fin r) :
    L.colTwin y = P.colPhase y / P.colPhase (L.colRep (L.colIndex y) (L.colWord y)) := by
  unfold colTwin
  rw [P.entry, P.entry, L.colRep_word, L.colRep_index]
  have := P.scale_ne_zero
  have := P.hadamard_ne_zero (L.rowIndex L.o) (L.colIndex y)
  have := P.colPhase_ne_zero (L.colRep (L.colIndex y) (L.colWord y))
  have := P.rowPhase_ne_zero L.o
  have := wordFactor_ne_zero P.coupling_ne_zero (L.rowWord L.o) (L.colWord y)
  field_simp

/-- **The computed phase of a row**: the given phase times a root of unity of
the index and the sign character of the bits with the other square root. -/
theorem rowPhaseOf_eq (x : Fin l) :
    L.rowPhaseOf x = (P.rowPhase (L.rowRep (L.rowIndex x) fun _ => false))⁻¹ *
      wordSign (signBits P) (L.rowWord x) * P.rowPhase x := by
  unfold rowPhaseOf
  rw [rowTwin_eq P, rowGauge_eq P hsq]
  have := P.rowPhase_ne_zero (L.rowRep (L.rowIndex x) (L.rowWord x))
  have := P.rowPhase_ne_zero (L.rowRep (L.rowIndex x) fun _ => false)
  rcases wordSign_cases (signBits P) (L.rowWord x) with h | h <;> rw [h] <;> field_simp

theorem colPhaseOf_eq (y : Fin r) :
    L.colPhaseOf y = (P.colPhase (L.colRep (L.colIndex y) fun _ => false))⁻¹ *
      wordSign (signBits P) (L.colWord y) * P.colPhase y := by
  unfold colPhaseOf
  rw [colTwin_eq P, colGauge_eq P hsq]
  have := P.colPhase_ne_zero (L.colRep (L.colIndex y) (L.colWord y))
  have := P.colPhase_ne_zero (L.colRep (L.colIndex y) fun _ => false)
  rcases wordSign_cases (signBits P) (L.colWord y) with h | h <;> rw [h] <;> field_simp

omit hsq in
theorem scalar_eq : L.scalar = P.scale * P.hadamard L.rowBase L.colBase * P.rowPhase L.o *
    P.colPhase L.o' := by
  unfold scalar
  rw [P.entry]
  simp only [Labelling.o, Labelling.o', L.rowRep_word, L.rowRep_index, L.colRep_word,
    L.colRep_index, wordFactor_self]
  ring

omit hsq in
theorem hadamardOf_eq (a b : Fin L.order) :
    L.hadamardOf a b = (P.hadamard L.rowBase L.colBase * P.rowPhase L.o * P.colPhase L.o')⁻¹ *
      P.rowPhase (L.rowRep a fun _ => false) * P.colPhase (L.colRep b fun _ => false) *
        P.hadamard a b := by
  unfold hadamardOf
  rw [scalar_eq P, P.entry]
  simp only [L.rowRep_word, L.rowRep_index, L.colRep_word, L.colRep_index, wordFactor_self]
  have := P.scale_ne_zero
  have := P.hadamard_ne_zero L.rowBase L.colBase
  have := P.rowPhase_ne_zero L.o
  have := P.colPhase_ne_zero L.o'
  field_simp

/-- **Step 8 passes** for every choice of the square roots of the cross ratios. -/
theorem step8Pass_of_presented : L.Step8Pass where
  coupling_ne_zero ν := by
    rw [coupling_eq_sign P hsq ν]
    exact mul_ne_zero (by split_ifs <;> norm_num) (P.coupling_ne_zero ν)
  coupling_pow_four ν := by
    rw [coupling_eq_sign P hsq ν, mul_pow]
    split_ifs <;> norm_num <;> exact P.coupling_pow_four ν
  coupling_sq := hsq
  hadamard := by
    have e : L.hadamardOf = fun a b =>
        (P.hadamard L.rowBase L.colBase * P.rowPhase L.o * P.colPhase L.o')⁻¹ *
          P.rowPhase (L.rowRep a fun _ => false) * P.colPhase (L.colRep b fun _ => false) *
            P.hadamard a b := funext fun a => funext fun b => hadamardOf_eq P a b
    rw [e]
    exact isRootHadamard_scale P.hadamard_isRootHadamard _ _ _
      (tors_inv (((P.hadamard_isRootHadamard.1 _ _).mul (P.rowPhase_torsion _)).mul
        (P.colPhase_torsion _)))
      (fun a => P.rowPhase_torsion _) (fun b => P.colPhase_torsion _)
  rowGauge_torsion a s := by
    rw [rowGauge_eq P hsq]
    exact tors_div (P.rowPhase_torsion _) ((P.rowPhase_torsion _).mul (isOfFinOrder_wordSign _ _))
  colGauge_torsion b u := by
    rw [colGauge_eq P hsq]
    exact tors_div (P.colPhase_torsion _) ((P.colPhase_torsion _).mul (isOfFinOrder_wordSign _ _))
  rowTwin_torsion x := by
    rw [rowTwin_eq P]; exact tors_div (P.rowPhase_torsion _) (P.rowPhase_torsion _)
  colTwin_torsion y := by
    rw [colTwin_eq P]; exact tors_div (P.colPhase_torsion _) (P.colPhase_torsion _)
  display x y := by
    rw [P.entry, scalar_eq P, wordFactor_eq_sign P hsq, hadamardOf_eq P, rowPhaseOf_eq P hsq,
      colPhaseOf_eq P hsq]
    have := P.hadamard_ne_zero L.rowBase L.colBase
    have := P.rowPhase_ne_zero L.o
    have := P.colPhase_ne_zero L.o'
    have := P.rowPhase_ne_zero (L.rowRep (L.rowIndex x) fun _ => false)
    have := P.colPhase_ne_zero (L.colRep (L.colIndex y) fun _ => false)
    rcases wordSign_cases (signBits P) (L.rowWord x) with h1 | h1 <;>
      rcases wordSign_cases (signBits P) (L.colWord y) with h2 | h2 <;> rw [h1, h2] <;> field_simp

/-- **Step 9 passes** when the given phases obey the two laws with the chosen
magnitudes. -/
theorem step9Pass_of_presented
    (hP : ColourProfileLaw L.rowWord L.rowIndex L.rowMag P.rowPhase)
    (hS : ColourSignLaw L.rowWord L.rowIndex L.rowMag P.rowPhase)
    (hP' : ColourProfileLaw L.colWord L.colIndex L.colMag P.colPhase)
    (hS' : ColourSignLaw L.colWord L.colIndex L.colMag P.colPhase) : L.Step9Pass := by
  have er : L.rowPhaseOf = fun x => (fun a => (P.rowPhase (L.rowRep a fun _ => false))⁻¹)
      (L.rowIndex x) * wordSign (signBits P) (L.rowWord x) * (fun _ => (1 : ℂ)) (L.rowMag x) *
        P.rowPhase x := by
    funext x; rw [rowPhaseOf_eq P hsq]; ring
  have ec : L.colPhaseOf = fun y => (fun b => (P.colPhase (L.colRep b fun _ => false))⁻¹)
      (L.colIndex y) * wordSign (signBits P) (L.colWord y) * (fun _ => (1 : ℂ)) (L.colMag y) *
        P.colPhase y := by
    funext y; rw [colPhaseOf_eq P hsq]; ring
  have rows := colourLaws_rescale L.rowWord L.rowIndex L.rowMag P.rowPhase id (fun _ => 1)
    (fun _ _ h => h) (fun a => (P.rowPhase (L.rowRep a fun _ => false))⁻¹)
    (fun a => tors_inv (P.rowPhase_torsion _)) (signBits P) hP hS
  have cols := colourLaws_rescale L.colWord L.colIndex L.colMag P.colPhase id (fun _ => 1)
    (fun _ _ h => h) (fun b => (P.colPhase (L.colRep b fun _ => false))⁻¹)
    (fun b => tors_inv (P.colPhase_torsion _)) (signBits P) hP' hS'
  simp only [id] at rows cols
  rw [← er] at rows
  rw [← ec] at cols
  exact ⟨rows.1, rows.2, cols.1, cols.2⟩

end Labelling

end SymPlGH.Paper.Procedure
