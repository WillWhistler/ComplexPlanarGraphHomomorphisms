module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlace

/-! Growth of the length fields in a symbolic insertion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

private theorem peak_split_len (w : List SItem) (n : ℕ) :
    sWLen Cat ws (sTakeW Cat ws w n) + sWLen Cat ws (sDropW Cat ws w n) = sWLen Cat ws w := by
  simp only [sWLen, spellW_takeW, spellW_dropW, ← List.length_append, List.take_append_drop]

private theorem peak_splice_len (w X : List SItem) (n : ℕ) :
    sWLen Cat ws (sTakeW Cat ws w n ++ (X ++ sDualW X) ++ sDropW Cat ws w n) =
      sWLen Cat ws w + 2 * sWLen Cat ws X := by
  have h := peak_split_len Cat ws w n
  unfold sWLen at *
  rw [spellW_append, spellW_append, spellW_cupStr, List.length_append, List.length_append,
    List.length_append]
  simp only [dualStr, List.length_map, List.length_reverse]
  omega

mutual
/-- A cup contributes twice the spelled length of its string at every position. -/
theorem sInsertCup_frontLen : ∀ (d : SDisc P) (n : ℕ) (X : List SItem),
    sFrontLen Cat ws (sInsertCup Cat ws d n X) = sFrontLen Cat ws d + 2 * sWLen Cat ws X
  | .local p lam b, n, X => by
    have ih := sBodyInsertCup_frontLen b n X
    rw [sInsertCup]
    split_ifs <;> simp only [sFrontLen, sBodyFrontLen] <;> omega
  | .wrap p Y chi d, n, X => by
    have ih := sInsertCup_frontLen d (n - sWLen Cat ws Y) X
    rw [sInsertCup]
    split_ifs <;> simp only [sFrontLen, sBodyFrontLen] <;> omega
  | .bend Y, n, X => by
    rw [sInsertCup]
    split_ifs <;> simp only [sFrontLen, sBodyFrontLen] <;> omega
  | .pairing d L Y R pp, n, X => by
    rw [sInsertCup]
    split_ifs <;> simp only [sFrontLen, sBodyFrontLen, peak_splice_len] <;> omega
  | .bendFront q d Y, n, X => by
    have ih := sInsertCup_frontLen d n X
    rw [sInsertCup]
    split_ifs <;> simp only [sFrontLen, sBodyFrontLen] <;> omega

/-- The same exact change holds for a symbolic body. -/
theorem sBodyInsertCup_frontLen : ∀ (b : SBody P) (n : ℕ) (X : List SItem),
    sBodyFrontLen Cat ws (sBodyInsertCup Cat ws b n X) = sBodyFrontLen Cat ws b + 2 * sWLen Cat ws X
  | .nil, n, X => by
    simp only [sBodyInsertCup, sBodyFrontLen, sFrontLen]
    omega
  | .disc d r, n, X => by
    have hd := sInsertCup_frontLen d n X
    have hr := sBodyInsertCup_frontLen r (n - sFrontLen Cat ws d) X
    rw [sBodyInsertCup]
    split <;> simp only [sBodyFrontLen] <;> omega
  | .leg w r, n, X => by
    have hl := peak_split_len Cat ws w n
    have hr := sBodyInsertCup_frontLen r (n - sWLen Cat ws w) X
    rw [sBodyInsertCup]
    split <;> simp only [sBodyFrontLen, sFrontLen] <;> omega
end



/-- Largest length field on a token list. -/
def frontPeak (ts : List (DTok P)) : ℕ := (ts.map fun t => t.2.2.2.2).foldr max 0

theorem frontPeak_nil : frontPeak (P := P) [] = 0 := rfl

theorem frontPeak_cons (t : DTok P) (ts : List (DTok P)) :
    frontPeak (t :: ts) = max t.2.2.2.2 (frontPeak ts) := by
  simp only [frontPeak, List.map_cons, List.foldr_cons]

theorem frontPeak_append (ts us : List (DTok P)) :
    frontPeak (ts ++ us) = max (frontPeak ts) (frontPeak us) := by
  induction ts with
  | nil => simp [frontPeak_nil]
  | cons t ts ih => rw [List.cons_append, frontPeak_cons, ih, frontPeak_cons, max_assoc]

theorem sFrontLen_le_frontPeak (d : SDisc P) :
    sFrontLen Cat ws d ≤ frontPeak (Disc.stoks Cat ws d) := by
  cases d with
  | «local» p lam b => cases lam <;> simp only [sFrontLen, Disc.stoks, frontPeak_cons] <;> exact le_max_left _ _
  | wrap | bend | pairing | bendFront =>
    simp only [Disc.stoks, frontPeak_cons, sFrontLen]
    exact le_max_left _ _

private theorem peak_before (p : List SItem) (d : SDisc P) (X : List SItem) :
    frontPeak (Disc.stoks Cat ws (.local p none (.disc (.bend X) (.disc d .nil)))) ≤
      frontPeak (Disc.stoks Cat ws d) + 2 * sWLen Cat ws X := by
  have := sFrontLen_le_frontPeak Cat ws d
  simp only [Disc.stoks, Body.stoks, frontPeak_cons, frontPeak_append, frontPeak_nil,
    sBodyFrontLen, sFrontLen, Nat.max_zero, Nat.zero_max]
  omega

private theorem peak_after (p : List SItem) (d : SDisc P) (X : List SItem) :
    frontPeak (Disc.stoks Cat ws (.local p none (.disc d (.disc (.bend X) .nil)))) ≤
      frontPeak (Disc.stoks Cat ws d) + 2 * sWLen Cat ws X := by
  have := sFrontLen_le_frontPeak Cat ws d
  simp only [Disc.stoks, Body.stoks, frontPeak_cons, frontPeak_append, frontPeak_nil,
    sBodyFrontLen, sFrontLen, Nat.max_zero, Nat.zero_max]
  omega

mutual
/-- A single insertion increases the largest length field by at most its two arms. -/
theorem sInsertCup_frontPeak : ∀ (d : SDisc P) (n : ℕ) (X : List SItem),
    frontPeak (Disc.stoks Cat ws (sInsertCup Cat ws d n X)) ≤
      frontPeak (Disc.stoks Cat ws d) + 2 * sWLen Cat ws X
  | .local p lam b, n, X => by
    rw [sInsertCup]
    split_ifs
    · exact peak_before Cat ws _ _ _
    · exact peak_after Cat ws _ _ _
    · have ih := sBodyInsertCup_frontPeak b n X
      cases lam <;> simp only [Disc.stoks, sBodyInsertCup_frontLen, frontPeak_cons,
        frontPeak_append] <;> omega
  | .wrap p Y chi d, n, X => by
    rw [sInsertCup]
    split_ifs
    · exact peak_before Cat ws _ _ _
    · exact peak_after Cat ws _ _ _
    · have ih := sInsertCup_frontPeak d (n - sWLen Cat ws Y) X
      simp only [Disc.stoks, sFrontLen, sInsertCup_frontLen, frontPeak_cons, frontPeak_append]
      omega
  | .bend Y, n, X => by
    rw [sInsertCup]
    split_ifs
    · exact peak_before Cat ws _ _ _
    · exact peak_after Cat ws _ _ _
    · simp only [Disc.stoks, Term.stoks, sFrontLen, frontPeak_cons, frontPeak_append, frontPeak_nil,
        Nat.max_zero, Nat.zero_max]
      omega
  | .pairing d L Y R pp, n, X => by
    rw [sInsertCup]
    split_ifs
    · exact peak_before Cat ws _ _ _
    · exact peak_after Cat ws _ _ _
    · have ih := sInsertCup_frontPeak d n X
      simp only [Disc.stoks, frontPeak_cons, peak_splice_len]
      omega
    · have ih := sInsertCup_frontPeak d (n + 2 * sWLen Cat ws Y) X
      simp only [Disc.stoks, frontPeak_cons, peak_splice_len]
      omega
  | .bendFront q d Y, n, X => by
    rw [sInsertCup]
    split_ifs
    · exact peak_before Cat ws _ _ _
    · exact peak_after Cat ws _ _ _
    · have ih := sInsertCup_frontPeak d n X
      simp only [Disc.stoks, sFrontLen, sInsertCup_frontLen, frontPeak_cons]
      omega

/-- The body tokens themselves have zero length fields. -/
theorem sBodyInsertCup_frontPeak : ∀ (b : SBody P) (n : ℕ) (X : List SItem),
    frontPeak (Body.stoks Cat ws (sBodyInsertCup Cat ws b n X)) ≤
      frontPeak (Body.stoks Cat ws b) + 2 * sWLen Cat ws X
  | .nil, n, X => by
    simp only [sBodyInsertCup, Body.stoks, Disc.stoks, sFrontLen, frontPeak_cons, frontPeak_append,
      frontPeak_nil, Nat.max_zero, Nat.zero_max]
    omega
  | .disc d r, n, X => by
    have hd := sInsertCup_frontPeak d n X
    have hr := sBodyInsertCup_frontPeak r (n - sFrontLen Cat ws d) X
    rw [sBodyInsertCup]
    split <;> simp only [Body.stoks, frontPeak_cons, frontPeak_append, Nat.zero_max] <;> omega
  | .leg w r, n, X => by
    have hr := sBodyInsertCup_frontPeak r (n - sWLen Cat ws w) X
    rw [sBodyInsertCup]
    split <;> simp only [Body.stoks, Disc.stoks, sFrontLen, frontPeak_cons, frontPeak_append,
      frontPeak_nil, Nat.max_zero, Nat.zero_max] <;> omega
end

/-- The nested cups increase every length field by at most the total added length. -/
theorem sInsertCups_frontPeak (d : SDisc P) (n : ℕ) (Xs : List (List SItem)) :
    frontPeak (Disc.stoks Cat ws (sInsertCups Cat ws d n Xs)) ≤
      frontPeak (Disc.stoks Cat ws d) + 2 * (Xs.map (sWLen Cat ws)).sum := by
  induction Xs generalizing d n with
  | nil => simp [sInsertCups]
  | cons X Xs ih =>
    have h := sInsertCup_frontPeak Cat ws d n X
    have hr := ih (sInsertCup Cat ws d n X) (n + sWLen Cat ws X)
    rw [sInsertCups, List.map_cons, List.sum_cons]
    omega


end SymPlGH.Paper.Section14Record
