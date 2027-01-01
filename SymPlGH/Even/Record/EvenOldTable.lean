module

public import SymPlGH.Even.Record.EvenOldLetters
public import SymPlGH.Even.Record.ResolvedCups
public import SymPlGH.Evaluation.Frames.CompressedMate

/-!
# The cups and caps of the old letters

Theorem 14.1 (the genuine mate of a passage is the passage
through the dual letter that makes the cups natural), Lemma 14.24, (cups and caps of
the record datum, Section 15).

On the old letters (`EvenLetterFamily.ofOld`), when the carrier of the dual letter is the mate of the
carrier of the letter (blocks transposed, input and output exchanged, read through the identification
of the two coordinate sets), the duals are the mates in the resolved frame of a slot resolution
(`ofOld_resolvedLetters_mates`, from `compPass_mate_entry`), so the genuine cups and caps of the letters
are natural for the passages of the reference (`ofOld_cup_natural_apply`, `ofOld_cap_natural_apply`,
from `ResolvedLetters.cup_natural_apply` and `cap_natural_apply`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  (letters : ℕ) (oldDim : Fin letters → ℕ) (carrier : ∀ x, F.Carrier (Fin (oldDim x)))
  (dual : Fin letters → Fin letters) (hdim : ∀ a, oldDim (dual a) = oldDim a)

/-- **The mate relation of the carriers of the old letters** (Theorem 14.1): the blocks of the passage of
every code through the dual letter are the transposes of those through the letter, input and output
exchanged. -/
def MateCarriers : Prop :=
  ∀ a s j l, passageBlock ((carrier (dual a)).pass s) j l =
    ((passageBlock ((carrier a).pass s) l j)ᵀ).submatrix (finCongr (hdim a)) (finCongr (hdim a))

/-- **On the old letters the duals are the mates** (Theorem 14.1) in the resolved frame of a slot resolution, when the
carriers of the dual letters are the mates of the carriers of the letters (`compPass_mate_entry`). -/
theorem ofOld_resolvedLetters_mates (mate : MateCarriers letters oldDim carrier dual hdim) :
    ((EvenLetterFamily.ofOld letters oldDim carrier dual).resolvedLetters R).Mates dual hdim := by
  intro (a : Fin letters) (y₂ : Fin (oldDim (dual a))) v t (y : Fin (oldDim (dual a)))
  have e := compPass_mate_entry F (finCongr (hdim a)) (carrier a) (carrier (dual a)) (mate a) sort R.ι y₂ v t y
  rw [← ofOld_passage letters oldDim carrier dual sort R.ι (dual a),
    ← ofOld_passage letters oldDim carrier dual sort R.ι a] at e
  exact e

/-- The genuine cups of the old letters. -/
def GenuineCups (J : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k) : Prop :=
  ∀ a (y₁ : Fin (oldDim a)) (y₂ : Fin (oldDim (dual a))),
    J.cup a (y₁, (y₂, ())) () = if finCongr (hdim a) y₂ = y₁ then 1 else 0

/-- **The genuine cups are natural** for the passages of the reference through the old letters, in
coordinates. -/
theorem ofOld_cup_natural_apply (mate : MateCarriers letters oldDim carrier dual hdim)
    (J : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (cups : GenuineCups letters oldDim carrier dual hdim J)
    (a : Fin letters) (u : Fin k) (y₁ : Fin (oldDim a)) (y₂ : Fin (oldDim (dual a))) (v : Fin k) :
    ∑ x : Fin (oldDim a), ∑ x₁ : Fin (oldDim (dual a)),
        wordC (Λ := Fin k) (evenComplexData (EvenLetterFamily.ofOld letters oldDim carrier dual) sort R.ι J).passage
          [a, dual a] ((y₁, (y₂, ())), v) (u, (x, (x₁, ()))) * J.cup a (x, (x₁, ())) () =
      J.cup a (y₁, (y₂, ())) () * (if v = u then 1 else 0) :=
  ((EvenLetterFamily.ofOld letters oldDim carrier dual).resolvedLetters R).cup_natural_apply
    (ofOld_resolvedLetters_mates R letters oldDim carrier dual hdim mate) J.cup cups a u y₁ y₂ v

/-- The genuine caps of the old letters. -/
def GenuineCaps (J : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k) : Prop :=
  ∀ a (z' : Fin (oldDim (dual a))) (z : Fin (oldDim a)),
    J.cap a () (z', (z, ())) = if finCongr (hdim a) z' = z then 1 else 0

/-- **The genuine caps are natural** for the passages of the reference through the old letters, in
coordinates. -/
theorem ofOld_cap_natural_apply (mate : MateCarriers letters oldDim carrier dual hdim)
    (J : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (caps : GenuineCaps letters oldDim carrier dual hdim J)
    (a : Fin letters) (u : Fin k) (z' : Fin (oldDim (dual a))) (z : Fin (oldDim a)) (v : Fin k) :
    (if v = u then 1 else 0) * J.cap a () (z', (z, ())) =
      ∑ w' : Fin (oldDim (dual a)), ∑ w : Fin (oldDim a), J.cap a () (w', (w, ())) *
        wordC (Λ := Fin k) (evenComplexData (EvenLetterFamily.ofOld letters oldDim carrier dual) sort R.ι J).passage
          [dual a, a] ((w', (w, ())), v) (u, (z', (z, ()))) :=
  ((EvenLetterFamily.ofOld letters oldDim carrier dual).resolvedLetters R).cap_natural_apply
    (ofOld_resolvedLetters_mates R letters oldDim carrier dual hdim mate) J.cap caps a u z' z v

end SymPlGH.Even.Record
