module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellPasses

/-!
# The central elements passing a letter pass the vacua of a cell on repetitions of its wire word (Section 15)

Lemmas 15.16 and 15.17 (the fused letters read on the wire words).

When the host word of a cell is the word of wire letters of a letter `c` repeated `n` times, every central element
passing the letters of a set containing `c` passes each vacuum on its projection
(`WireCell.ocut_e_eq_rcut_replicate`); in particular every atom of an algebra of such elements does
(`WireCell.ocut_e_eq_rcut_of_isAtom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {ls : Set (Fin R.letters)}

/-- The word of wire letters of a repeated letter is the repeated word of wire letters. -/
theorem RecordVacua.FusedLetters.flat_replicate {X : RecordVacua laws} (F : X.FusedLetters) (c : Fin R.letters) :
    ∀ n : ℕ, F.flat (List.replicate n c) = (List.replicate n (F.fl c)).flatten
  | 0 => rfl
  | n + 1 => by
    show F.fl c ++ F.flat (List.replicate n c) = F.fl c ++ (List.replicate n (F.fl c)).flatten
    rw [F.flat_replicate c n]

/-- **On a host word repeating the word of wire letters of a letter of a set, every central element passing the
letters of the set passes each vacuum of the cell on its projection** (Section 15). -/
theorem WireCell.ocut_e_eq_rcut_replicate (C : WireCell laws) (F : C.vacua.FusedLetters) {z : R.Reg → L.K}
    (hz : R.LetterCentralOn laws ls z) {c : Fin R.letters} (hc : c ∈ ls) (n : ℕ)
    (hhost : C.host = (List.replicate n (F.fl c)).flatten) (v : C.V) : ocut R z (C.e v) = rcut laws z (C.e v) :=
  C.ocut_e_eq_rcut_of_flat F hz (u := List.replicate n c) (fun _ hd => (List.eq_of_mem_replicate hd) ▸ hc)
    (hhost.trans (F.flat_replicate c n).symm) v

/-- **On a host word repeating the word of wire letters of a letter of a set, every atom of an algebra of central
elements passing the letters of the set passes each vacuum of the cell on its projection** (Section 15). -/
theorem WireCell.ocut_e_eq_rcut_of_isAtom (C : WireCell laws) (F : C.vacua.FusedLetters)
    (P : R.LetterAlgebra laws ls) {c : Fin R.letters} (hc : c ∈ ls) (n : ℕ)
    (hhost : C.host = (List.replicate n (F.fl c)).flatten) {c₀ : R.Reg → L.K} (h₀ : P.IsAtom c₀) (v : C.V) :
    ocut R c₀ (C.e v) = rcut laws c₀ (C.e v) :=
  C.ocut_e_eq_rcut_replicate F (P.letterCentral h₀.1) hc n hhost v

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
