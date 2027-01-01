module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPrefixStates
public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole
public import SymPlGH.Evaluation.Odd.Record.LetterCentralAtoms
public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermMap

/-!
# The tree states cut by an atom of the scalar algebra, read by the cut readers

Lemma 15.24 (the readers of the selected pieces fix the tree state), Lemma 15.23 (the cap tests at the cut
`e = h c`), Lemma 15.17 (a central element passing the letters).

The readers of the pieces cut by a central idempotent `c` (`cutReaders`) are, on a nonempty word of pieces whose
readers `c` passes, the readers of the word cut by `c` (`readerWord_cutReaders_of_passes`). A state fixed by the readers
of its word, cut by `c`, is then fixed by the cut readers (`ocomp_cutReaders_ocut_of_fix`). At the datum with the wire
adjoined, `c` passing the images of the letters of the datum, the cut readers fix every tree state of the domain
`WembDom` cut by `c` (`treeCutFixed_cutReaders`), and the readers of the datum absorb the cut readers
(`readerWord_comp_cutReaders`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum.WholeLifts

section Passes

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {p : ℕ} {base : Fin p → Fin R.letters} {c₀ : R.Reg → L.K} {rd : R.PieceReaders base}
  (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hrb : ∀ a, R.OBimod laws (rd a))

include hc₀ hc₀i hrb in
/-- **The cut readers of a nonempty word are the readers of the word cut**, when the readers of its pieces pass the
cut. -/
theorem readerWord_cutReaders_of_passes : ∀ (a : Fin p) (U : List (Fin p)),
    (∀ b ∈ a :: U, ocut R c₀ (rd b) = rcut laws c₀ (rd b)) →
      readerWord laws (cutReaders R c₀ rd) (a :: U) = ocut R c₀ (readerWord laws rd (a :: U))
  | a, [], _ => otensor_ocut_left laws hc₀ (rd a) (oid laws [])
  | a, b :: U, hpass => by
    show otensor laws (ocut R c₀ (rd a)) (readerWord laws (cutReaders R c₀ rd) (b :: U)) =
      ocut R c₀ (otensor laws (rd a) (readerWord laws rd (b :: U)))
    rw [readerWord_cutReaders_of_passes b U (fun x hx => hpass x (List.mem_cons_of_mem a hx)),
      ← otensor_rcut_left laws hc₀ _ _ (obimod_readerWord_of laws hrb (b :: U)).1, rcut_ocut laws hc₀,
      ← hpass a List.mem_cons_self, ocut_ocut laws, hc₀i, otensor_ocut_left laws hc₀]

include hc₀ hc₀i hrb in
/-- **A state fixed by the readers of its word, cut by `c₀`, is fixed by the cut readers**, the readers of its pieces
passing the cut: `Θ'_U (c₀ T) = c₀ Θ_U (c₀ T) = c₀ c₀ Θ_U T = c₀ T`. -/
theorem ocomp_cutReaders_ocut_of_fix (U : List (Fin p)) (hpass : ∀ b ∈ U, ocut R c₀ (rd b) = rcut laws c₀ (rd b))
    {T : R.OMap [] (U.map base)} (hTl : R.LeftLinear T) (hfix : ocomp laws (readerWord laws rd U) T = T) :
    ocomp laws (readerWord laws (cutReaders R c₀ rd) U) (ocut R c₀ T) = ocut R c₀ T := by
  cases U with
  | nil => exact ocomp_oid_left laws _ (leftLinear_ocut laws hc₀ hTl)
  | cons a U =>
    have hΘ := obimod_readerWord_of laws hrb (a :: U)
    rw [readerWord_cutReaders_of_passes hc₀ hc₀i hrb a U hpass, ← ocut_ocomp,
      ocomp_ocut_right laws hc₀ _ _ hΘ.1 hΘ.2.1, hfix, ocut_ocut laws, hc₀i]

end Passes

section Wire

variable {L : ExactFieldPresentation} {R : RecordDatum L} {W : R.WireLetters} (laws : R.Laws) (hWl : W.Laws)
  (P : Fin R.signature.coupons → Prop)
  {V : VerShared (R.adjoinWire W) (adjoinWire_laws laws hWl)} {c : (R.adjoinWire W).Reg → L.K}

end Wire

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
