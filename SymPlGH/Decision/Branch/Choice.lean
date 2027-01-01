module

public import SymPlGH.Decision.Branch.Tests
public import SymPlGH.Evaluation.Parity.Moments

/-!
# The choice of the branch at a sheet code

Lemma 45.1: at core order one accept directly; in the ordinary case use the parity lift,
including duplication when needed. Use the odd-moment tests above. If they all vanish use the two
preliminary checks and the reduction of Lemma 45.1(c) to the sorted problem. Otherwise use Section 43.
In the sorted case run the checks of Lemma 45.1(b), accept order one, choose the
unit-charge field of Lemma 15.5 if there is an odd nonzero tag, and use Section 42 in the even case.

On a code the two decisions are Boolean tests on its numbers:

* `orderOneB c`: the core of the denoted sheet has order one
  (`ordinary_orderOneB_iff`, `sorted_orderOneB_iff`, at every lift);
* `oddB c`: some odd class moment is nonzero, on the sole shore in ordinary
  mode (`ordinary_oddB_iff`: the negation is `OddMomentsVanish` of Lemma 45.1) and on
  either shore in sorted mode (`sorted_oddB_iff`). In sorted mode this is the
  odd nonzero tag of Lemma 45.1: the tags there are the exponents `j` of the
  nonzero moments modulo the two-power part `h₂` of an even period, so a tag
  is odd exactly when `j` is, and a generator `(j, f_j)` is listed exactly
  when the moment at `j` is not identically zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly
open PlanarCounting.Statement SymPlGH.GHStatement

/-- The columns of a code, read as rows. -/
def colEntry (c : SheetCode) (y x : ℕ) : NumC := c.entry x y

/-- **Order one** at a code: every row is a twin of row `0`. -/
def orderOneB (c : SheetCode) : Bool := oneClassB c.vars c.entry c.rows c.cols

/-- **A nonzero odd moment** at a code: on the sole shore in ordinary mode,
on either shore in sorted mode. -/
def oddB (c : SheetCode) : Bool :=
  if c.ordinary then !oddVanishB c.vars c.entry c.rows c.cols
  else !(oddVanishB c.vars c.entry c.rows c.cols && oddVanishB c.vars (colEntry c) c.cols c.rows)

section Ordinary

variable {q : ℕ} {P : Presentation q} {c : SheetCode} (hd : Denotes c (.ordinary P))
include hd

/-- **Order one in ordinary mode**, at any lift. -/
theorem ordinary_orderOneB_iff
    (Lf : PeriodicLift fun x y => P.field.complexEmbedding (P.interaction.table x y)) :
    orderOneB c = true ↔ Lf.order = 1 := by
  obtain ⟨-, hr, hc, L, hL, he⟩ := hd
  change c.rows = q at hr
  change c.cols = q at hc
  rw [orderOneB, hr, hc]
  exact oneClassB_iff Lf hL he

/-- **The parity test in ordinary mode** (Theorem 17.1): `oddB` fails exactly when all
odd moments of the lift vanish, at any ordinary lift. -/
theorem ordinary_oddB_iff
    (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y)) :
    oddB c = false ↔ SymPlGH.Evaluation.Parity.OddMomentsVanish Lf := by
  obtain ⟨ho, hr, hc, L, hL, he⟩ := hd
  change c.ordinary = true at ho
  change c.rows = q at hr
  change c.cols = q at hc
  simp only [oddB, ho, ↓reduceIte, Bool.not_eq_false', hr, hc]
  exact oddVanishB_iff Lf.toPeriodicLift hL he

end Ordinary

section Sorted

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {c : SheetCode}
  (hd : Denotes c (.sorted F B))
include hd

/-- **Order one in sorted mode**, at any lift. -/
theorem sorted_orderOneB_iff (Lf : PeriodicLift fun x y => F.complexEmbedding (B x y)) :
    orderOneB c = true ↔ Lf.order = 1 := by
  obtain ⟨-, hr, hc, L, hL, he⟩ := hd
  change c.rows = l at hr
  change c.cols = r at hc
  rw [orderOneB, hr, hc]
  exact oneClassB_iff Lf hL he

/-- **The odd nonzero tag in sorted mode** (for Lemma 45.1): `oddB` fails
exactly when all odd class moments of both shores vanish, at any lift. -/
theorem sorted_oddB_iff (Lf : PeriodicLift fun x y => F.complexEmbedding (B x y)) :
    oddB c = false ↔ OddRowMomentsVanish Lf ∧ OddRowMomentsVanish Lf.transpose := by
  obtain ⟨ho, hr, hc, L, hL, he⟩ := hd
  change c.ordinary = false at ho
  change c.rows = l at hr
  change c.cols = r at hc
  have he' : ∀ (y : Fin r) (x : Fin l), NumC.Good (envOf L) (colEntry c y x) ∧
      F.complexEmbedding (B x y) = NumC.val (envOf L) (colEntry c y x) := fun y x => he x y
  simp only [oddB, ho, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false', Bool.and_eq_true, hr, hc]
  rw [oddVanishB_iff Lf hL he, oddVanishB_iff Lf.transpose hL he']

end Sorted

end SymPlGH.Decision.Branch
