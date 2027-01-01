module

public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.DensityTensor
public import SymPlGH.Evaluation.Odd.Record.VerificationPieces
public import SymPlGH.Evaluation.Odd.Record.ProjWord

/-!
# The compressed density of a juxtaposition of states

Lemma 15.18 and Theorem 15.20 (a state hangs at the support reached at its left end; the
density of a juxtaposition is the product of the densities, compressed to the selected pieces and cut by
the component), Lemma 15.17 (the transport of the supports through a piece, `h Y = Y k`).

The projection onto the pieces of `U₁ U₂` at the component `z` is the cut projection of `U₁` tensored
with the uncut readers of `U₂` (`pieceProj_append_at`). When the cut readers of `U₁` are the readers
cut on the right by `k` (`z Θ_{U₁} = Θ_{U₁} k`), the compressed density of `X₁ ⊗ X₂` at `z` is the
tensor product of the compressed density of `X₁` at `z` and that of `X₂` at `k`
(`densOn_otensor_split`): the right cut by `k` of the first factor is the left cut of the second
(`otensor_rcut_left`). For a family of components this reads the second factor at the member
transported along `U₁` (`VerificationData.densOn_juxt`). The cut by the component does not distribute
over the two factors: after the physical letters of `U₁` the support is the transported one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **A member of a family of verification components**: the shared data with the data at the member `i`. -/
abbrev memberOf (Fam : VerFamily V.toLetters) (i : Fam.ι) : VerificationData R laws :=
  ⟨V.toLetters.withParity (Fam.par i), Fam.F i⟩

end VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum

/-- **A cut on the second factor of a composite through a right cut**: `((f k) ∘ M) ⊗ N = (f ∘ M) ⊗ (k N)`
for bimodule maps `M`, `N`. -/
theorem otensor_ocomp_rcut {u v w u' v' : List (Fin R.letters)} {k : R.Reg → L.K} (hk : R.IsCentral k)
    (f₀ f : R.OMap v w) (hf : f₀ = rcut laws k f) (M : R.OMap u v) (N : R.OMap u' v') (hM : R.OBimod laws M)
    (hN : R.OBimod laws N) :
    otensor laws (ocomp laws f₀ M) N = otensor laws (ocomp laws f M) (ocut R k N) := by
  subst hf
  have hkN : R.OBimod laws (ocut R k N) := obimod_ocut hk hN
  calc otensor laws (ocomp laws (rcut laws k f) M) N
      = otensor laws (ocomp laws (rcut laws k f) M) (ocomp laws N (oid laws u')) := by rw [ocomp_oid_right]
    _ = ocomp laws (otensor laws (rcut laws k f) N) (otensor laws M (oid laws u')) :=
        (otensor_ocomp_obimod laws _ _ _ _ hM hN).symm
    _ = ocomp laws (otensor laws f (ocut R k N)) (otensor laws M (oid laws u')) := by
        rw [otensor_rcut_left laws hk f N hN.1]
    _ = otensor laws (ocomp laws f M) (ocomp laws (ocut R k N) (oid laws u')) :=
        otensor_ocomp_obimod laws _ _ _ _ hM hkN
    _ = _ := by rw [ocomp_oid_right]

end RecordDatum

namespace VerificationData

variable (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
