module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.LineComm
public import SymPlGH.Evaluation.Odd.Overlap.Labelled.Reduction
public import SymPlGH.Evaluation.Odd.Matching.Positions
public import SymPlGH.Algebra.Super.GoodField

/-!
# Line bases of the factors with lines (Lemma 15.21)

Lemma 15.21 (the line unitaries multiply along a finite abelian group of
positions: exactly one `c` occurs at each `(a,b)`, written `c=ab`; associativity of
multiplication and nonvanishing give a monoid with identity `0`; by Lemma 13.1 the weight is constant, which
gives commutativity).

A factor with a line code (`HasLineCode`) has a line basis (`lineBasisStatement`): the line
generators rescaled to Hilbert–Schmidt norm `n` (`normLine`) are unitaries (`normLine_unitary`),
their products lie on lines (`line_law`), the positions form a group (`Matching.PositionLaw`) and
the group is abelian (`op_comm_lines`). The rescaled family spans the same space, has the same
code projection, and its entries are algebraic.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

/-- The abelian group on a finite set given by an associative commutative law with unit and
inverses. -/
@[reducible]
def posGroup {A : Type} (op : A → A → A) (e : A) (inv : A → A)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (ul : ∀ b, op e b = b)
    (ur : ∀ a, op a e = a) (hinv : ∀ a, op (inv a) a = e) (comm : ∀ a b, op a b = op b a) :
    AddCommGroup A :=
  letI : Zero A := ⟨e⟩
  letI : Add A := ⟨op⟩
  letI : Neg A := ⟨inv⟩
  { add_assoc := assoc
    zero_add := ul
    add_zero := ur
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := hinv
    add_comm := comm }

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The entries of the rescaled lines are algebraic. -/
theorem normLine_algebraic {t : Fin S.types} {d : ℕ} (u : Fin d → SiteMat S t)
    (hne : ∀ a, u a ≠ 0) (horth : ∀ a b, a ≠ b → trace ((u a)ᴴ * u b) = 0)
    (alg : ∀ a i j, IsAlgebraic ℚ (u a i j)) (a : Fin d) (i j : Fin (S.spin t)) :
    IsAlgebraic ℚ (normLine u a i j) := by
  let F := Algebra.Super.GoodField.algebraic
  have hu : ∀ a i j, u a i j ∈ F.K := fun a i j =>
    Algebra.Super.GoodField.mem_algebraic_iff.mpr (alg a i j)
  rw [← Algebra.Super.GoodField.mem_algebraic_iff]
  show cfac u a * u a i j ∈ F.K
  refine mul_mem ?_ (hu a i j)
  rw [cfac]
  refine F.sqrt_mem _ (div_nonneg (nR_pos u hne horth a).le (hsR_pos u (hne a)).le) ?_
  rw [Complex.ofReal_div, ← sq_eq_hsR, nR, Complex.ofReal_natCast]
  refine div_mem (natCast_mem _ _) ?_
  simp only [sq, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  exact sum_mem fun i _ => sum_mem fun j _ =>
    mul_mem (Algebra.Super.GoodField.star_mem F (hu a j i)) (hu a j i)

/-- **(Lemma 15.21)**: a factor with a line code has a line basis spanning it, with the same code. -/
theorem lineBasis_of_code {conj : L.K →+* L.K} (C : ActualCollection L S conj) (t : Fin S.types)
    (X : Algebra.Super.GradedStarSub (sitePar S t)) (h : HasLineCode C t X) :
    ∃ B : FactorBasis X,
      Submodule.span ℂ (Set.range B.u) = Subalgebra.toSubmodule X.carrier ∧
        LineCodeActual C t B.u := by
  obtain ⟨d, u, mem, hne, horth, span, ⟨a₀, hunit⟩, hom, alg, hQ⟩ := h
  choose pd hhom using hom
  have hQ' : codeProj u ∈ CActual C [t, t] [t, t] := hQ
  have ne : Nonempty (Fin (S.spin t)) := by
    have := hne a₀; rw [hunit] at this
    by_contra hn
    apply this; ext i; exact ((not_nonempty_iff.mp hn).false i).elim
  set w := normLine u with hw
  have wne := normLine_ne u hne horth
  have worth := normLine_orth u hne horth
  have wsq := sq_normLine u hne horth
  have wQ : codeProj w ∈ CActual C [t, t] [t, t] := by
    rw [hw, codeProj_normLine u hne horth]; exact hQ'
  have wunit := normLine_one u hne horth hunit
  have wun := normLine_unitary u hne horth C hQ' hunit
  have whom : ∀ a, Algebra.Super.IsHom (sitePar S t) (pd a) (w a) := fun a =>
    (hhom a).smul (cfac u a)
  have wmem : ∀ a, w a ∈ X.carrier := fun a => X.carrier.smul_mem (mem a) (cfac u a)
  have wspan : Submodule.span ℂ (Set.range w) = Submodule.span ℂ (Set.range u) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      have hua : u a = (cfac u a)⁻¹ • w a := by
        rw [hw, normLine, smul_smul, inv_mul_cancel₀ (cfac_ne_zero u hne horth a), one_smul]
      rw [hua]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have closed : ∀ a c, w a * w c ∈ Submodule.span ℂ (Set.range w) := by
    intro a c
    rw [wspan, span]
    exact X.carrier.mul_mem (wmem a) (wmem c)
  choose op c law using line_law w pd wne worth whom C wQ wsq wunit wun closed
  have hc : ∀ a b, c a b ≠ 0 := by
    intro a b h0
    have u1 : (w a * w b)ᴴ * (w a * w b) = 1 := ShiftClock.unitary_mul (wun a) (wun b)
    rw [law, h0, zero_smul, conjTranspose_zero, Matrix.zero_mul] at u1
    exact zero_ne_one u1
  have PL : Matching.PositionLaw w op a₀ c := ⟨wun, worth, wunit, law, hc⟩
  have comm := op_comm_lines w pd wne worth whom C wQ wsq wunit wun op c law
  let inv : Fin d → Fin d := fun a => Classical.choose (PL.exists_inverse a)
  have hinv : ∀ a, op (inv a) a = a₀ := fun a =>
    (comm _ _).trans (Classical.choose_spec (PL.exists_inverse a))
  let G : AddCommGroup (Fin d) := posGroup op a₀ inv PL.op_assoc PL.op_unit_left
    PL.op_unit_right hinv comm
  have indep : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have hb := congrArg (fun M => trace ((w b)ᴴ * M)) hg
    simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul,
      Matrix.mul_zero, trace_zero] at hb
    rw [Finset.sum_eq_single b (fun a _ hab => by rw [worth b a (Ne.symm hab), mul_zero])
      (fun hb' => absurd (Finset.mem_univ b) hb')] at hb
    rw [show trace ((w b)ᴴ * w b) = (nR t : ℂ) from wsq b] at hb
    exact (mul_eq_zero.mp hb).resolve_right
      (Complex.ofReal_ne_zero.mpr (nR_pos u hne horth b).ne')
  let B : FactorBasis X :=
    { D := Fin d
      group := G
      u := w
      deg := pd
      mem := wmem
      unitary := wun
      unit := wunit
      homogeneous := whom
      law := fun a b => ⟨c a b, law a b⟩
      indep := indep
      algebraic := normLine_algebraic u hne horth alg
      cover := Or.inl (wspan.trans span) }
  refine ⟨B, wspan.trans span, ?_⟩
  show codeProj w ∈ CActual C [t, t] [t, t]
  exact wQ

/-- **(Lemma 15.21) on a site factorization**: every factor with lines has a line basis. -/
theorem lineBasisStatement : LineBasisStatement :=
  fun _ C t F i h => lineBasis_of_code C t (F.factor i) h

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
