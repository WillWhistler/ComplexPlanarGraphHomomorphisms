module

public import SymPlGH.Evaluation.Odd.Overlap.Collection

/-!
# The statement of Theorem 15.22 as programs

Theorem 15.22, with Lemma 12.7.

For every record field `L` with a conjugation, every site alphabet, every actual collection of
whole finite type and every spinor list whose densities are actual, the overlap of two block
products (part (a)) and the zero test of the partial overlaps (part (b)) are computed by
polynomial-time programs. The statement is generic in the datum: the even record uses it with
all parities zero.

* `OverlapProgramsExist`: parts (a) and (b) for all data.
* `OverlapPartExists`: part (a) alone for all data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open PlanarCounting.Statement (ExactFieldPresentation)

/-- **(Theorem 15.22), parts (a) and (b), for all data**: for every record field with a conjugation,
every actual collection over a site alphabet and every spinor list with actual densities, the
overlap program and the zero-test program exist. -/
def OverlapProgramsExist : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    Nonempty (OverlapProgram spinors conj) ∧ Nonempty (ZeroTestProgram spinors conj)

/-- **(Theorem 15.22), part (a), for all data.** -/
def OverlapPartExists : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    Nonempty (OverlapProgram spinors conj)

/-- Part (a) is a consequence of the full statement. -/
theorem OverlapProgramsExist.part (h : OverlapProgramsExist) : OverlapPartExists :=
  fun conj C spinors hsp => (h conj C spinors hsp).1

end SymPlGH.Evaluation.Odd.Overlap
