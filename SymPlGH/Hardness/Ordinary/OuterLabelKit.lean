module

public import SymPlGH.Hardness.Ordinary.LevelAccess
public import SymPlGH.Problem.HadamardUniformDualSaturation

/-!
# The labels of the crossed tests of width two

At a level with access to a host (`LevelAccess`), an equivalence `X` of
uniform width `a` with dual `E = D(X)` of uniform width `e`, the class
averages of `X` and `E` and the indicators `a · avg X`, `e · avg E`
available, and finitely many further available binaries `T`, one binary
palette with access to the host carries all labels of the width-two atoms
(`exists_labelKit`): the identity, `H` (charge one), `H̄` (charge minus one),
the two class averages, the two exact indicators and the binaries `T`, all
other labels of charge zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Outer

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Core
open scoped ComplexConjugate Classical

/-- The labels of the atoms in a binary palette with `b` labels. -/
structure LabelKit (b nT : ℕ) where
  one : Fin b
  hp : Fin b
  hm : Fin b
  avX : Fin b
  avE : Fin b
  indX : Fin b
  indE : Fin b
  lab : Fin nT → Fin b

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b nT : ℕ}

/-- The readings of the labels of a kit. -/
structure LabelKit.Reads {K : Type} [Field K] (k : LabelKit b nT) (ce : K →+* ℂ) (H : Matrix ι ι ℂ)
    (X E : Setoid ι) (Ts : Fin nT → Matrix ι ι ℝ) (M : Fin b → Matrix ι ι K) : Prop where
  one : ∀ u v, M k.one u v = if u = v then 1 else 0
  hp : ∀ u v, ce (M k.hp u v) = H u v
  hm : ∀ u v, ce (M k.hm u v) = conj (H u v)
  avX : ∀ u v, ce (M k.avX u v) = ((matrixClassAverage X u v : ℝ) : ℂ)
  avE : ∀ u v, ce (M k.avE u v) = ((matrixClassAverage E u v : ℝ) : ℂ)
  indX : ∀ u v, ce (M k.indX u v) = if X.r u v then 1 else 0
  indE : ∀ u v, ce (M k.indE u v) = if E.r u v then 1 else 0
  lab : ∀ i u v, ce (M (k.lab i) u v) = ((Ts i u v : ℝ) : ℂ)

/-- The charges of the labels of a kit. -/
structure LabelKit.Charged (k : LabelKit b nT) (charge : Fin b → ℤ) : Prop where
  one : charge k.one = 0
  hp : charge k.hp = 1
  hm : charge k.hm = -1
  avX : charge k.avX = 0
  avE : charge k.avE = 0
  indX : charge k.indX = 0
  indE : charge k.indE = 0
  lab : ∀ i, charge (k.lab i) = 0

omit [DecidableEq ι] in
/-- For a relation of width `w ≠ 0`, `w` times its class average is its indicator. -/
theorem smul_classAverage_apply (S : Setoid ι) (w : ℕ) (wS : ClassAverageWidth S w) (hw : w ≠ 0)
    (u v : ι) : ((w : ℝ) • matrixClassAverage S) u v = if S.r u v then 1 else 0 := by
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold matrixClassAverage
  rw [wS u]
  have : (w : ℝ) ≠ 0 := by exact_mod_cast hw
  split_ifs
  · field_simp
  · simp

/-- **One palette carries all labels of the atoms.** -/
theorem exists_labelKit {h : ℕ} (host : Presentation h) (H : Matrix ι ι ℂ) (hH : H.IsHadamard)
    (Av : Matrix ι ι ℝ → Prop) (access : LevelAccess host H Av) (X : Setoid ι) (a e : ℕ)
    (wX : ClassAverageWidth X a) (wE : ClassAverageWidth (hadamardColumnDual H hH X) e)
    (ha : a ≠ 0) (he : e ≠ 0)
    (avX : Av (matrixClassAverage X)) (avE : Av (matrixClassAverage (hadamardColumnDual H hH X)))
    (avXa : Av ((a : ℝ) • matrixClassAverage X))
    (avEe : Av ((e : ℝ) • matrixClassAverage (hadamardColumnDual H hH X)))
    (Ts : Fin nT → Matrix ι ι ℝ) (avT : ∀ i, Av (Ts i)) :
    ∃ (F : ExactFieldPresentation) (b : ℕ) (M : Fin b → Matrix ι ι F.K) (charge : Fin b → ℤ)
      (k : LabelKit b nT), BinaryPaletteAccessU host F M charge ∧
        k.Reads F.complexEmbedding H X (hadamardColumnDual H hH X) Ts M ∧ k.Charged charge := by
  set E := hadamardColumnDual H hH X with hE
  let fam : Fin (4 + nT) → Matrix ι ι ℝ :=
    Fin.append ![matrixClassAverage X, matrixClassAverage E, (a : ℝ) • matrixClassAverage X,
      (e : ℝ) • matrixClassAverage E] Ts
  have hfam : ∀ i, Av (fam i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [fam, Fin.append_left]
      fin_cases j
      · exact avX
      · exact avE
      · exact avXa
      · exact avEe
    · simp only [fam, Fin.append_right]
      exact avT j
  obtain ⟨F, b, M, charge, one, hp, hm, lab, acc, rOne, cOne, rHp, cHp, rHm, cHm, rLab, cLab⟩ :=
    access (4 + nT) fam hfam
  let k : LabelKit b nT :=
    ⟨one, hp, hm, lab (Fin.castAdd nT 0), lab (Fin.castAdd nT 1), lab (Fin.castAdd nT 2),
      lab (Fin.castAdd nT 3), fun i => lab (Fin.natAdd 4 i)⟩
  refine ⟨F, b, M, charge, k, acc, ⟨rOne, rHp, rHm, fun u v => ?_, fun u v => ?_, fun u v => ?_,
    fun u v => ?_, fun i u v => ?_⟩, ⟨cOne, cHp, cHm, cLab _, cLab _, cLab _, cLab _, fun i => cLab _⟩⟩
  · rw [rLab]; simp [fam]
  · rw [rLab]; simp [fam]
  · rw [rLab]
    simp only [fam, Fin.append_left]
    have := smul_classAverage_apply X a wX ha u v
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this ⊢
    rw [this]; split_ifs <;> simp
  · rw [rLab]
    simp only [fam, Fin.append_left]
    have := smul_classAverage_apply E e wE he u v
    simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at this ⊢
    rw [this]; split_ifs <;> simp
  · rw [rLab]; simp [fam]

end SymPlGH.Hardness.Ordinary.Outer
