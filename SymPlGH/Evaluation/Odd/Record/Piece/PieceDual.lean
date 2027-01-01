module

public import SymPlGH.Evaluation.Odd.Record.VerificationInstance
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCasts
public import SymPlGH.Evaluation.Odd.Record.ProjWord

/-!
# The dual pieces from a duality of the reader slots at each component (Section 15)

See Section 15.

Let the pieces of a record datum be the reader points of the letters (`pieceAt`, bijective onto the
pieces over a letter), every letter having readers. The mate of the reader `Θ_(a, i)` is the reader at the same
slot composed with the duality of the codes; it is the reader of a slot only after the cut by a component. A
duality of the reader slots at the components is a family of bijections
`π e a : Fin (readerCount a) ≃ Fin (readerCount (dual a))` with `e Θ_(dual a, π e a i) = e mate Θ_(a, i)` at every
component `e` (a predicate `C`); at the J sort of the fused datum and the component of the copy `u₀` this is the
permutation `(c, i, j, λ) ↦ (c, j, i, λ^∨)` of the points of the copy, `π = u₀⁻¹ ∘ ∨ ∘ u₀`. If the spin spaces and
parities of the pieces agree along it, the piece of slot `π e a i` is a dual piece of the piece of slot `i` at `e`
(`dualPieceAt`), and `DualPieceData.ofSlotDuality` collects the dual pieces with their letters, spin spaces and
parities and the identity of the cut readers at the components.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The mate letter of a transported reader is the transported mate letter. -/
theorem mateLetter_ocast {b b' : Fin R.letters} (hb : b = b') (Θ : R.OMap [b] [b]) :
    mateLetter laws b' (ocast R (congrArg (fun x => [x]) hb) (congrArg (fun x => [x]) hb) Θ) =
      ocast R (congrArg (fun x => [R.dual x]) hb) (congrArg (fun x => [R.dual x]) hb) (mateLetter laws b Θ) := by
  subst hb
  rfl

/-- **The fields of the dual pieces** of a verification input, the reader identity at the components `C`. -/
structure DualPieceData {pieces : ℕ} (base : Fin pieces → Fin R.letters) (spin : Fin pieces → ℕ)
    (parity : Fin pieces → ℕ → ZMod 2) (reader : R.PieceReaders base) (C : (R.Reg → L.K) → Prop) where
  pieceDual : (R.Reg → L.K) → Fin pieces → Fin pieces
  base_pieceDual : ∀ e p, base (pieceDual e p) = R.dual (base p)
  spin_pieceDual : ∀ e p, spin (pieceDual e p) = spin p
  parity_pieceDual : ∀ e p k, parity (pieceDual e p) k = parity p k
  reader_pieceDual : ∀ e, C e → ∀ p, ocut R e (reader (pieceDual e p)) =
    ocut R e (ocast R (congrArg (fun x => [x]) (base_pieceDual e p)).symm
      (congrArg (fun x => [x]) (base_pieceDual e p)).symm (mateLetter laws (base p) (reader p)))

variable {pieces : ℕ} {base : Fin pieces → Fin R.letters} {spin : Fin pieces → ℕ}
  {parity : Fin pieces → ℕ → ZMod 2} {reader : R.PieceReaders base}
  (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin pieces)
  (base_pieceAt : ∀ a i, base (pieceAt a i) = a)
  (pieceAt_bijective : ∀ a : Fin R.letters, 0 < R.readerCount a → Function.Bijective fun i : Fin (R.readerCount a) =>
    (⟨pieceAt a (some i), base_pieceAt a (some i)⟩ : {p : Fin pieces // base p = a}))
  (reader_pieceAt : ∀ (a : Fin R.letters) (i : Fin (R.readerCount a)),
    reader (pieceAt a (some i)) =
      ocast R (congrArg (fun x => [x]) (base_pieceAt a (some i))).symm
        (congrArg (fun x => [x]) (base_pieceAt a (some i))).symm (oreader laws a i))
  (hpos : ∀ a, 0 < R.readerCount a)
  (C : (R.Reg → L.K) → Prop)
  (π : (R.Reg → L.K) → ∀ a, Fin (R.readerCount a) ≃ Fin (R.readerCount (R.dual a)))
  (hmate : ∀ e, C e → ∀ a i, ocut R e (oreader laws (R.dual a) (π e a i)) =
    ocut R e (mateLetter laws a (oreader laws a i)))
  (hspin : ∀ e a i, spin (pieceAt (R.dual a) (some (π e a i))) = spin (pieceAt a (some i)))
  (hparity : ∀ e a i k, parity (pieceAt (R.dual a) (some (π e a i))) k = parity (pieceAt a (some i)) k)

end SymPlGH.Evaluation.Odd.Record
