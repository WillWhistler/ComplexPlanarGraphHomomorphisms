module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupSize

/-! Bounding the bits used for the lengths of spelled fronts by the fixed word table,
the largest token with its length erased, and the number of tokens. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CoreProg (wordLens)

variable {P : PlusData}

/-- Term tokens all have zero in the length field. -/
theorem term_front_cash (t : STerm P) : frontPeak (Term.stoks (P := P) t) = 0 := by
  induction t with
  | atom | ident => rfl
  | comp f g ihf ihg | tensor f g ihf ihg =>
    rw [Term.stoks, frontPeak_cons, frontPeak_append, ihf, ihg]
    rfl

private theorem front_cash_max (a b : ℕ) : NB.size (max a b) = max (NB.size a) (NB.size b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (cup_nb_le h)]
  · rw [max_eq_left h, max_eq_left (cup_nb_le h)]

variable (Cat : PlusCatalogue P) (ws : WordProgram)

mutual
/-- Each constructor adds at most two carry bits to the largest length field. -/
theorem disc_front_cash : ∀ d : SDisc P,
    let ts := Disc.stoks Cat ws d
    NB.size (frontPeak ts) ≤ LNB.size (wordLens (Cat.plusProgram ws)) + peakTokens ts + 2 * ts.length + 10
  | .local p none b => by
    have ih := body_front_cash_pair b
    simp only [Disc.stoks, frontPeak_cons, front_cash_max, peakTokens_cons, List.length_cons]
    omega
  | .local p (some t) b => by
    have ih := body_front_cash_pair b
    simp only [Disc.stoks, frontPeak_cons, frontPeak_append, term_front_cash, Nat.zero_max,
      front_cash_max, peakTokens_cons, peakTokens_append, List.length_cons, List.length_append]
    omega
  | .wrap p X chi d => by
    have ih := disc_front_cash d
    have hd := cup_nb_le (sFrontLen_le_frontPeak Cat ws d)
    have hw := sWLen_cash_le Cat ws X
    have h₁ := cup_nb_add_max (sFrontLen Cat ws d) (sWLen Cat ws X)
    have h₂ := cup_nb_add_max (sWLen Cat ws X) (sFrontLen Cat ws d + sWLen Cat ws X)
    simp only [Disc.stoks, frontPeak_cons, frontPeak_append, term_front_cash, Nat.zero_max,
      sFrontLen, front_cash_max, peakTokens_cons, peakTokens_append, List.length_cons, List.length_append,
      zeroLen_tag_size, listBitEncoding_size_cons']
    omega
  | .bend X => by
    have hw := sWLen_cash_le Cat ws X
    have h := cup_nb_add_max (sWLen Cat ws X) (sWLen Cat ws X)
    simp only [Disc.stoks, frontPeak_cons, frontPeak_nil, Nat.max_zero, sFrontLen,
      peakTokens_cons, peakTokens_nil, List.length_cons, List.length_nil, zeroLen_tag_size,
      listBitEncoding_size_cons']
    omega
  | .pairing d L Y R a => by
    have ih := disc_front_cash d
    have hl := sWLen_cash_le Cat ws L
    have hr := sWLen_cash_le Cat ws R
    have h := cup_nb_add_max (sWLen Cat ws L) (sWLen Cat ws R)
    simp only [Disc.stoks, frontPeak_cons, front_cash_max, peakTokens_cons, List.length_cons,
      zeroLen_tag_size, listBitEncoding_size_cons']
    omega
  | .bendFront p d X => by
    have ih := disc_front_cash d
    have hd := cup_nb_le (sFrontLen_le_frontPeak Cat ws d)
    have hw := sWLen_cash_le Cat ws X
    have h := cup_nb_add_max (sFrontLen Cat ws d) (sWLen Cat ws X)
    simp only [Disc.stoks, frontPeak_cons, sFrontLen, front_cash_max, peakTokens_cons, List.length_cons,
      zeroLen_tag_size, listBitEncoding_size_cons']
    omega

/-- A body stores no length at its root, so carry its spelled length as a second estimate. -/
theorem body_front_cash_pair : ∀ b : SBody P,
    let ts := Body.stoks Cat ws b
    let B := LNB.size (wordLens (Cat.plusProgram ws)) + peakTokens ts + 2 * ts.length + 10
    NB.size (frontPeak ts) ≤ B ∧ NB.size (sBodyFrontLen Cat ws b) ≤ B
  | .nil => by
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | .disc d r => by
    have hd := disc_front_cash d
    have hr := body_front_cash_pair r
    have hf := cup_nb_le (sFrontLen_le_frontPeak Cat ws d)
    have h := cup_nb_add_max (sFrontLen Cat ws d) (sBodyFrontLen Cat ws r)
    simp only [Body.stoks, sBodyFrontLen, frontPeak_cons, frontPeak_append, Nat.zero_max,
      front_cash_max, peakTokens_cons, peakTokens_append, List.length_cons, List.length_append]
    omega
  | .leg w r => by
    have hr := body_front_cash_pair r
    have hw := sWLen_cash_le Cat ws w
    have h := cup_nb_add_max (sWLen Cat ws w) (sBodyFrontLen Cat ws r)
    simp only [Body.stoks, sBodyFrontLen, frontPeak_cons, Nat.zero_max,
      peakTokens_cons, List.length_cons, zeroLen_tag_size, listBitEncoding_size_cons']
    omega
end

theorem body_front_cash (b : SBody P) :
    let ts := Body.stoks Cat ws b
    NB.size (frontPeak ts) ≤ LNB.size (wordLens (Cat.plusProgram ws)) + peakTokens ts + 2 * ts.length + 10 :=
  (body_front_cash_pair Cat ws b).1


end SymPlGH.Paper.Section14Record
