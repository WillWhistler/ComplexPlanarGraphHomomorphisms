module

public import SymPlGH.Paper.Section14PlusDiscFamilyPeak
public import SymPlGH.Paper.Section14PlusDiscFamilyInsertCount
public import SymPlGH.Paper.Section14PlusDiscFamilySplitCash
public import SymPlGH.Paper.Section14PlusDiscFamilyPortBudget

/-! Bounds on token sizes for symbolic insertion of a cup in Lemma 14.36. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite
variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)


/-- The cost of descending through one compressed port. -/
def splitAllowance : ℕ :=
  (Cat.plusProgram ws).length * (8 * programBits.size (Cat.plusProgram ws) + 24) + 2

theorem splitAllowance_le (w : List SItem) (n : ℕ) :
    swBits.size (sTakeW Cat ws w n) + swBits.size (sDropW Cat ws w n) ≤
      swBits.size w + splitAllowance Cat ws := by
  unfold splitAllowance sTakeW sDropW
  rw [← Nat.add_assoc]
  exact sSplit_size_sum_le _ _ _

theorem peakCupString (w : List SItem) (n : ℕ) (X : List SItem) :
    swBits.size (sTakeW Cat ws w n ++ (X ++ sDualW X) ++ sDropW Cat ws w n) ≤
      swBits.size w + splitAllowance Cat ws + 2 * swBits.size X := by
  have ha (s t : List SItem) : swBits.size (s ++ t) ≤ swBits.size s + swBits.size t :=
    lsize_append_le sitemBits s t
  apply (ha _ _).trans
  have h := splitAllowance_le Cat ws w n
  have h₁ := ha (sTakeW Cat ws w n) (X ++ sDualW X)
  have h₂ := ha X (sDualW X)
  rw [sDualW_size_port] at h₂
  omega

/-- A common bound across all levels. Taking the maximum charges a change to a
pairing word just once, even when the cup descends through many pairings. -/
def insertAllowance (M : ℕ) : ℕ := 128 * (splitAllowance Cat ws + M + 100)

private theorem peakBoundary (d : SDisc P) (X : List SItem) :
    let A := insertAllowance Cat ws (swBits.size X)
    let T := peakTokens (Disc.stoks Cat ws d)
    peakTokens (Disc.stoks Cat ws (.local d.port none (.disc (.bend X) (.disc d .nil)))) ≤ T + A ∧
    peakTokens (Disc.stoks Cat ws (.local d.port none (.disc d (.disc (.bend X) .nil)))) ≤ T + A := by
  have ha := peakTags
  have hb : 4 * swBits.size d.port ≤ peakTokens (Disc.stoks Cat ws d) := by
    cases d with
    | «local» p lam b =>
      cases lam <;> simp only [Disc.port, Disc.stoks, peakTokens_cons, zeroLen_tag_size,
        listBitEncoding_size_cons', lsize_nil] <;> omega
    | _ => simp only [Disc.port, Disc.stoks, peakTokens_cons, zeroLen_tag_size,
        listBitEncoding_size_cons', lsize_nil, swBits, peakTokens_nil]
           omega
  dsimp only
  simp only [Disc.stoks, Body.stoks, peakTokens_cons, peakTokens_append, peakTokens_nil, zeroLen_tag_size,
    optionBitEncoding_size_none, listBitEncoding_size_cons', lsize_nil, insertAllowance]
  have h0 : swBits.size [] = 2 := lsize_nil _
  constructor <;> omega

set_option maxHeartbeats 1400000 in
mutual
/-- The largest token after inserting one cup. -/
theorem sInsertCup_peak : ∀ (d : SDisc P) (n : ℕ) (X : List SItem),
    peakTokens (Disc.stoks Cat ws (sInsertCup Cat ws d n X)) ≤
      peakTokens (Disc.stoks Cat ws d) + insertAllowance Cat ws (swBits.size X)
  | .local p lam b, n, X => by
    have h := peakBoundary Cat ws (.local p lam b) X
    rw [sInsertCup]
    split_ifs
    · exact h.1
    · exact h.2
    have ih := sBodyInsertCup_peak b n X
    cases lam <;> simp only [Disc.stoks, peakTokens_cons, peakTokens_append, zeroLen_tag_size] <;> omega
  | .wrap p Y chi d, n, X => by
    have h := peakBoundary Cat ws (.wrap p Y chi d) X
    rw [sInsertCup]
    split_ifs
    · exact h.1
    · exact h.2
    have ih := sInsertCup_peak d (n - sWLen Cat ws Y) X
    simp only [Disc.stoks, peakTokens_cons, peakTokens_append, zeroLen_tag_size]
    omega
  | .bend Y, n, X => by
    have h := peakBoundary Cat ws (.bend Y) X
    rw [sInsertCup]
    split_ifs
    · exact h.1
    · exact h.2
    have ha := peakTags
    have h0 : swBits.size [] = 2 := lsize_nil _
    simp only [Disc.stoks, Term.stoks, peakTokens_cons, peakTokens_append, peakTokens_nil,
      zeroLen_tag_size, optionBitEncoding_size_none, listBitEncoding_size_cons', lsize_nil, insertAllowance]
    omega
  | .pairing d L Y R pp, n, X => by
    have h := peakBoundary Cat ws (.pairing d L Y R pp) X
    rw [sInsertCup]
    split_ifs
    · exact h.1
    · exact h.2
    · have ih := sInsertCup_peak d n X
      have hh := peakCupString Cat ws L n X
      simp only [Disc.stoks, peakTokens_cons, sInsertCup_port, zeroLen_tag_size,
        listBitEncoding_size_cons', insertAllowance] at ih ⊢
      omega
    · have ih := sInsertCup_peak d (n + 2 * sWLen Cat ws Y) X
      have hh := peakCupString Cat ws R (n - sWLen Cat ws L) X
      simp only [Disc.stoks, peakTokens_cons, sInsertCup_port, zeroLen_tag_size,
        listBitEncoding_size_cons', insertAllowance] at ih ⊢
      omega
  | .bendFront p d Y, n, X => by
    have h := peakBoundary Cat ws (.bendFront p d Y) X
    rw [sInsertCup]
    split_ifs
    · exact h.1
    · exact h.2
    have ih := sInsertCup_peak d n X
    simp only [Disc.stoks, peakTokens_cons, zeroLen_tag_size]
    omega

theorem sBodyInsertCup_peak : ∀ (b : SBody P) (n : ℕ) (X : List SItem),
    peakTokens (Body.stoks Cat ws (sBodyInsertCup Cat ws b n X)) ≤
      peakTokens (Body.stoks Cat ws b) + insertAllowance Cat ws (swBits.size X)
  | .nil, n, X => by
    have ha := peakTags
    have h0 : swBits.size [] = 2 := lsize_nil _
    simp only [sBodyInsertCup, Disc.stoks, Body.stoks, peakTokens_cons, peakTokens_append, peakTokens_nil,
      zeroLen_tag_size, optionBitEncoding_size_none, listBitEncoding_size_cons', lsize_nil, insertAllowance]
    omega
  | .disc d b, n, X => by
    have ih := sInsertCup_peak d n X
    have ih' := sBodyInsertCup_peak b (n - sFrontLen Cat ws d) X
    rw [sBodyInsertCup]
    split_ifs <;> simp only [Body.stoks, peakTokens_cons, peakTokens_append] <;> omega
  | .leg w b, n, X => by
    rw [sBodyInsertCup]
    split_ifs
    · have ha := peakTags
      have h0 : swBits.size [] = 2 := lsize_nil _
      have hh := splitAllowance_le Cat ws w n
      simp only [Disc.stoks, Body.stoks, peakTokens_cons, peakTokens_append, peakTokens_nil,
        zeroLen_tag_size, optionBitEncoding_size_none, listBitEncoding_size_cons', lsize_nil, insertAllowance]
      omega
    · have ih := sBodyInsertCup_peak b (n - sWLen Cat ws w) X
      simp only [Body.stoks, peakTokens_cons]
      omega
end

/-- A list of nested cups is charged once per block. -/
theorem sInsertCups_peak (d : SDisc P) (n : ℕ) (Xs : List (List SItem)) (M : ℕ)
    (h : ∀ X ∈ Xs, swBits.size X ≤ M) :
    peakTokens (Disc.stoks Cat ws (sInsertCups Cat ws d n Xs)) ≤
      peakTokens (Disc.stoks Cat ws d) + Xs.length * insertAllowance Cat ws M := by
  induction Xs generalizing d n with
  | nil => simp [sInsertCups]
  | cons X Xs ih =>
    rw [sInsertCups, List.length_cons, Nat.succ_mul]
    apply (ih _ _ (fun Y hY => h Y (List.mem_cons_of_mem _ hY))).trans
    have h₁ := sInsertCup_peak Cat ws d n X
    have h₂ : insertAllowance Cat ws (swBits.size X) ≤ insertAllowance Cat ws M := by
      have hX := h X List.mem_cons_self
      unfold insertAllowance
      omega
    omega


end SymPlGH.Paper.Section14Record
