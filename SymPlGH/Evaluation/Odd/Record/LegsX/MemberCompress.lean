module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPassageField
public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameCoherence

/-!
# The compression of a map between words of letters of a member frame

Lemma 13.25 (a coupon read on the physical coordinates of its words), Lemma 15.19.

The opening of a word of letters of a member frame is the identification of the physical coordinates with those of
the word (`MemberFrame.opening_word`), the block of legs being empty. So the compression
`O_tᴴ (T ⊗ no spectators) O_s` of a map `T` between two words of letters is `T` read on the physical coordinates
(`MemberFrame.compression_word_apply`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word PhysicalFrame OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace MemberFrame

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} (MF : MemberFrame R q)

instance typedLegs_nil_subsingleton {S : Type} (legSet : S → Finset (Fin q)) (τ : Fin 0 → S) :
    Subsingleton (TypedLegs legSet τ) :=
  ⟨fun _ _ => Subtype.ext (funext fun i => i.elim0)⟩

/-- The rows of the opening of a word of letters: its coordinates and the empty block of legs. -/
def wordRowEquiv (w : List (Fin R.letters)) :
    Index MF.toPhysical.B.dim (MF.toPhysical.physWord (.word w) ()) ≃
      Shape.Idx R.Reg R.letterDim (.word w) × MF.toPhysical.Typed (Attach.sorts MF.toPhysical (s := .word w) ()) where
  toFun z := (MF.wordIdxEquiv w z, TypedLegs.nil _ _)
  invFun p := (MF.wordIdxEquiv w).symm p.1
  left_inv z := (MF.wordIdxEquiv w).symm_apply_apply z
  right_inv p := Prod.ext (by simp) (Subsingleton.elim _ _)

/-- **The opening of a word of letters is the identification of coordinates.** -/
theorem opening_word (w : List (Fin R.letters)) :
    MF.toPhysical.opening (.word w) () = ofEquiv (MF.wordRowEquiv w) := by
  ext ⟨z₁, z₂⟩ z
  show MF.toPhysical.lettersChart w z₁ z = if (z₁, z₂) = MF.wordRowEquiv w z then 1 else 0
  refine (lettersChart_apply MF w z₁ z).trans ?_
  by_cases h : MF.wordIdxEquiv w z = z₁
  · simp only [h, ite_true]
    exact (ite_eq_left_iff.mpr fun h' => absurd (Prod.ext h.symm (Subsingleton.elim _ _)) h').symm
  · simp only [h, ite_false]
    exact (ite_eq_right_iff.mpr fun h' => absurd (congrArg Prod.fst h').symm h).symm

/-- **The compression of a map between words of letters** is the map read on the physical coordinates. -/
theorem compression_word_apply (u v : List (Fin R.letters)) (T : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) ℂ)
    (y : Index MF.toPhysical.B.dim (MF.toPhysical.physWord (.word v) ()))
    (x : Index MF.toPhysical.B.dim (MF.toPhysical.physWord (.word u) ())) :
    ((MF.toPhysical.opening (.word v) ())ᴴ *
        MF.toPhysical.withSpectators (s := .word u) (t := .word v)
          (P := 0) (σ := Attach.sorts MF.toPhysical (s := .word u) ())
          (σ' := Attach.sorts MF.toPhysical (s := .word v) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm)) (fun _ => T) *
        MF.toPhysical.opening (.word u) ()) y x = T (MF.wordIdxEquiv v y) (MF.wordIdxEquiv u x) := by
  rw [opening_word, opening_word, ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
  simp only [Matrix.submatrix_apply, Equiv.symm_symm, id]
  rw [PhysicalFrame.withSpectators, Matrix.of_apply]
  exact ite_eq_left_iff.mpr fun h => absurd (funext fun i => i.elim0) h

end MemberFrame

end SymPlGH.Evaluation.Odd.Record
