module

public import SymPlGH.Evaluation.Ordinary.ProbeOddLines
public import SymPlGH.Evaluation.Ordinary.Palette.OddRangePlace
public import SymPlGH.Evaluation.Ordinary.Palette.LibRays
public import SymPlGH.Evaluation.Ordinary.Palette.LiftReps

/-!
# The closed operator of Lemma 17.7 on the aggregate probe has finite type

See Section 17. On an ordinary sheet at the normal form, the operator `(Σ_(y,x) M_y(x) N_(yx) N_(yx)* M_y(x)) P`
of the aggregate probe is the reading of a plane diagram of the class library: the nested trace of
`Z Z*`, with `Z` the passage of the probe over `pair ⊗ strand` closed by the placed split tilde of
the reference field (`Palette.oddRange_rep`), followed by the placed pinching (`Palette.pinch_rep`).
Finite raw type of the physical table gives finitely many rays of its powers
(`oddRangeRays_lift`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly SymPlGH.Evaluation.Parity
open SymPlGH.Decision.Spaces Word Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The closed operator of Lemma 17.7 has finite type on the aggregate probe** (for Lemma 17.8): its
powers lie on finitely many rays. -/
theorem oddRangeRays_lift (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) : OddRangeRays L hdiag scale frt r₀ := by
  have hS : Palette.LibRep (classLibrary L) (X := .tensor (.letter ()) (.letter ()))
      (Y := .tensor (.tensor (.letter ()) (.letter ())) (.letter ()))
      (splitTilde (triangleDataOfLift L hdiag) (probeRefPhi L r₀)) :=
    Palette.LibRep.gen ⟨splitTildePlace L hdiag hr₀ hrh₀ (probeRefNorm_ne_zero L hW₀)⟩
  have hH := Palette.oddRange_rep (Palette.class_struct_ok L hdiag scale) (probeRefPhi_norm L hW₀) hS
    (probeStrands L hdiag scale frt) (fun _ _ _ _ => rfl)
  have hP := Palette.pinch_rep (Lib := classLibrary L) (liftAtoms L frt)
    (code_pk_place L (liftCodeModel L frt)).some
  exact Palette.finitePowerRays_of_libRep (hP.comp hH)
    (classLibAlphabet_finiteType L scale frt _ _)

end SymPlGH.Evaluation.Ordinary
