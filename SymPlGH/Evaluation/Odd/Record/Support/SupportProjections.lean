module

public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn

/-!
# The projections of the support letters: a lifted block cut by its support

Lemma 15.17 and its proof (let `^B_i` be the lift of the block `B_i` at `c` on all of the
reference `R`, `h_i` the central support of `S_i` on its right in `R`, and `T_i := h_i ^B_i^o`; since the
output of `r` has right support `h_i` and `S_i` is faithful over `h_i R`, one gets `h_i ^B_i (I - h_i) = 0`,
the other corner vanishes by taking adjoints, and so `T_i` is an ideal).

A support letter is a piece over the wire letter whose grade projection is the lifted block projection `P`
cut by the central support `h` on its left (`Q a = h P`). The laws of a grade projection that the generators
of the verification category need (`VGens.Laws`: bimodule map, idempotent, self-adjoint, closed under the
product of the letter algebra, invariant copairing) pass from `P` to `h P` when the right cut of `P` by `h`
is its left cut (`rcut h P = h P`: the corners vanish, `T` is an ideal).

* `projWord_single_cut`, `projWord_pair_cut`: the projections of the words `[a]` and `[a, a]`.
* `cutProj_bimod`, `cutProj_idem`, `cutProj_adj`, `cutProj_mul`, `cutProj_copair`: the five laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- The letter product is a bimodule map. -/
theorem obimod_letterMul' (a : Fin p) : R.OBimod laws (letterMul laws (base := base) a) :=
  obimod_ocast _ _ (obimod_otensor (obimod_oid laws _)
    (obimod_otensor (obimod_ocap laws _) (obimod_oid laws _)))

variable (Q Q' : R.LetterProjections base) (a : Fin p) {h : R.Reg → L.K}

/-- The right cut commutes with the left cut. -/
theorem rcut_ocut {u v : List (Fin R.letters)} (hc : R.IsCentral h) (k : R.Reg → L.K) (f : R.OMap u v) :
    rcut laws k (ocut R h f) = ocut R h (rcut laws k f) := by
  unfold rcut
  rw [otensor_ocut_left laws hc, ocut_ocast]

/-- **The cut projection is idempotent.** -/
theorem cutProj_idem (hc : R.IsCentral h) (hi : R.prod h h = h) (hb : R.OBimod laws (Q' a))
    (hidem : ocomp laws (Q' a) (Q' a) = Q' a) :
    ocomp laws (ocut R h (Q' a)) (ocut R h (Q' a)) = ocut R h (Q' a) := by
  rw [← ocut_ocomp, ocomp_ocut_right laws hc _ _ hb.1 hb.2.1, ocut_ocut laws, hi, hidem]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
