module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreePortGeometry

/-!
# One-bit flip versus antipodal support

An antipodal two-point factor changes every port between its two
nonzero assignments. If another factor has two nonzero assignments
that differ at one port but agree at another, the two factors cannot
share any Cai–Fu support pair. This is the local obstruction at the
three-tail-port geometry boundary.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- Two nonzero assignments of the second factor that differ at one
port but agree at another refute common two-point support with an
antipodal anchored first factor. -/
theorem caiFuPairSupport_false_of_oneBitFlip
    {K Port : Type} [Zero K]
    (first second : (Port → Fin 2) → K)
    (hfirstAnchor : CaiFuAntipodalTwoPointAnchor first)
    (gamma delta : Port → Fin 2)
    (hgamma : second gamma ≠ 0)
    (hdelta : second delta ≠ 0)
    (different same : Port)
    (hdifferent : gamma different ≠ delta different)
    (hsame : gamma same = delta same) :
    ¬ CaiFuPairSupport first second := by
  intro hpair
  obtain ⟨alpha, beta, hantipodal,
    _, hsecondSupport⟩ :=
    caiFuPairSupport_antipodalEnvelope_of_anchor
      first second hfirstAnchor hpair
  rcases hsecondSupport gamma hgamma with
    hgammaAlpha | hgammaBeta <;>
    rcases hsecondSupport delta hdelta with
      hdeltaAlpha | hdeltaBeta
  · exact hdifferent
      (by simp [hgammaAlpha, hdeltaAlpha])
  · exact hantipodal same
      (by simpa [hgammaAlpha, hdeltaBeta] using hsame)
  · exact (hantipodal same).symm
      (by simpa [hgammaBeta, hdeltaAlpha] using hsame)
  · exact hdifferent
      (by simp [hgammaBeta, hdeltaBeta])

end SymPlGH.Bridge
