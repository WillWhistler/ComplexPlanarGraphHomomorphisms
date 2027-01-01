module

public import SymPlGH.Paper.Section15KernelBigClasses
public import SymPlGH.Paper.Section15WindowMoveLive
public import SymPlGH.Paper.Section15WindowOrth

/-!
# The second test at a pair of cuts, carried below the corner

Let `e, e'` be cuts and `g` a slot move with `e = α_g a`, `e' = α_g a'`, the cut `a` below the
corner atom `c₀` (so that `a` is in one of the classes of `BigClasses`). The trace of the product
of the window operators of two labellings at `e` and `e'` is the trace for the labellings moved by
`g⁻¹` at `a` and `a'` (`trace_spineWin_slot`). Then:

* if `a'` is not below `c₀`, the trace is zero: `a` and `a'` lie under the orthogonal
  letter-central projections `c₀` and `1 - c₀` (`trace_slotPair_eq_zero_of_not_below`);
* if `a` and `a'` lie in different classes, the trace is zero: the window operators are multiples
  of the actions at atoms below orthogonal class corners (`trace_slotPair_eq_zero_of_classes`);
* if they lie in one class, the trace does not vanish exactly when the two moved prefixes live at
  `a` and `a'`, their left words reach one atom, the pieces on the window agree and the window
  densities pair to a nonzero value (`trace_slotPair_ne_zero_iff_class`): the readings at the cuts
  of one class are made in one system of coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.SupportTest

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open VerificationInput (movedLabels)
open Bend (IsFlatTreeState readAll)

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
variable {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}

set_option hygiene false in
local notation "RW" => I.datum.adjoinWire W

set_option hygiene false in
local notation "LW" => adjoinWire_laws I.laws hWl

/-- An atom of the scalars not below a scalar idempotent `c` is orthogonal to it. -/
theorem prod_eq_zero_of_not_below {Wh : (RW).WholeLifts (LW)} {c : (RW).Reg → I.L.K} (hc : Wh.Scalar c)
    (hcs : (RW).star c = c) (hcc : (RW).prod c c = c) (a : Wh.Atom) (ha : ¬ (RW).prod a.1 c = a.1) :
    (RW).prod c a.1 = 0 := by
  rcases atom_prod_cases a hc hcs hcc with h | h
  · exact absurd h ha
  · rw [prod_comm_of_central hc.1]; exact h

/-- **A pair of moved cuts whose second is not below the corner pairs to zero.** -/
theorem trace_slotPair_eq_zero_of_not_below {Wh : (RW).WholeLifts (LW)} {hW : Wh.Laws} {c₀ : (RW).Reg → I.L.K}
    (hc₀ : (Wh.scalarLetterAlgebra hW (Set.range wemb)).IsAtom c₀)
    {w : List (Fin (I.datum.letters + 2))} (t : Expr (RW).signature [] w) (c : Expr (RW).signature w [])
    (hd : WembDom W I.laws I.datum.IsLetterCap t c)
    (ℓ ℓ' : Expr.Labels (RW).Perms (RW).readerCount (Expr.comp (readAll t) c)) (j : ℕ)
    (htop : (RW).topLabel _ ℓ = 1) (htop' : (RW).topLabel _ ℓ' = 1) (g : (RW).Perms) (a a' : Wh.Atom)
    (ha : (RW).prod a.1 c₀ = a.1) (ha' : ¬ (RW).prod a'.1 c₀ = a'.1) {z z' : (RW).Reg → I.L.K}
    (hz : z = (RW).slotAction g *ᵥ a.1) (hz' : z' = (RW).slotAction g *ᵥ a'.1) :
    Matrix.trace ((RW).spineWin (LW) z (Expr.comp (readAll t) c) ℓ (j + 1) *
      (RW).spineWin (LW) z' (Expr.comp (readAll t) c) ℓ' (j + 1)) = 0 := by
  subst hz hz'
  rw [trace_spineWin_slot (LW)]
  have hcC := hc₀.1.1.1
  refine trace_spineWin_orth (LW) hc₀.1.1 hc₀.2.2.1 (fun b hb => ?_)
    ((prod_comm_of_central hcC a.1).trans ha)
    (prod_eq_zero_of_not_below (hWl := hWl) hc₀.1.2 hc₀.2.1 hc₀.2.2.1 a' ha') _ _ _ (j + 1)
    (spinePrefix_mem_range_wemb I.laws _ hd (j + 1))
    ((topLabel_movedLabels_eq_one_iff _ _ _).mpr htop) ((topLabel_movedLabels_eq_one_iff _ _ _).mpr htop')
  obtain ⟨b₀, rfl⟩ := hb
  exact ⟨I.datum.dual b₀, (adjoinWire_dual_wemb W b₀).symm⟩

variable (F : RNatCapClassFrameInputs I W hWl)

/-- **A pair of moved cuts in different classes pairs to zero.** -/
theorem trace_slotPair_eq_zero_of_classes {w : List (Fin (I.datum.letters + 2))} (t : Expr (RW).signature [] w)
    (c : Expr (RW).signature w []) (hd : WembDom W I.laws I.datum.IsLetterCap t c)
    (ℓ ℓ' : Expr.Labels (RW).Perms (RW).readerCount (Expr.comp (readAll t) c)) (j : ℕ) (hj : j < (RW).capCount c)
    (htop : (RW).topLabel _ ℓ = 1) (htop' : (RW).topLabel _ ℓ' = 1)
    (hl : (RW).lastLab (Expr.comp (readAll t) c) ℓ (j + 1) = 1)
    (hl' : (RW).lastLab (Expr.comp (readAll t) c) ℓ' (j + 1) = 1) (g : (RW).Perms) (K K' : F.κ) (hKK : K ≠ K')
    (a : (F.reading K).Atom) (a' : (F.reading K').Atom) {z z' : (RW).Reg → I.L.K}
    (hz : z = (RW).slotAction g *ᵥ a.1.1) (hz' : z' = (RW).slotAction g *ᵥ a'.1.1) :
    Matrix.trace ((RW).spineWin (LW) z (Expr.comp (readAll t) c) ℓ (j + 1) *
      (RW).spineWin (LW) z' (Expr.comp (readAll t) c) ℓ' (j + 1)) = 0 := by
  subst hz hz'
  rw [trace_spineWin_slot (LW)]
  obtain ⟨ht, hc, hnat, hQc⟩ := shapes_of_wembDom W I.laws hWl F.hPQ hd
  have hm := (topLabel_movedLabels_eq_one_iff g⁻¹ _ ℓ).mpr htop
  have hm' := (topLabel_movedLabels_eq_one_iff g⁻¹ _ ℓ').mpr htop'
  have hml := (lastLab_movedLabels_eq_one_iff g⁻¹ _ ℓ (j + 1)).mpr hl
  have hml' := (lastLab_movedLabels_eq_one_iff g⁻¹ _ ℓ' (j + 1)).mpr hl'
  by_cases hlive : ∃ s, (RW).spineNZ (LW) (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ)
      ((RW).cutStart a.1.1 s) (j + 1)
  · by_cases hlive' : ∃ s, (RW).spineNZ (LW) (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ')
        ((RW).cutStart a'.1.1 s) (j + 1)
    · obtain ⟨k, hY, B, lam, -, -, hB, -, hW, -⟩ := (F.part K).hst a t c hd ht hc hnat hQc _ j hj hm hml hlive
      obtain ⟨k', hY', B', lam', -, -, hB', -, hW', -⟩ :=
        (F.part K').hst a' t c hd ht hc hnat hQc _ j hj hm' hml' hlive'
      have e1 : (F.reading K).cut a = a.1.1 := rfl
      have e2 : (F.reading K').cut a' = a'.1.1 := rfl
      rw [e1] at hW
      rw [e2] at hW'
      rw [hW, hW', Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        F.trace_actM_classes K K' hKK k k' _ _ hY hY' B B' hB hB', smul_zero, smul_zero]
    · rw [(RW).spineWin_eq_zero_of_dead (LW) (readAll t) hc _ j hj hml' hlive', Matrix.mul_zero, Matrix.trace_zero]
  · rw [(RW).spineWin_eq_zero_of_dead (LW) (readAll t) hc _ j hj hml hlive, Matrix.zero_mul, Matrix.trace_zero]

/-- **A pair of moved cuts in one class**: the trace does not vanish exactly when the moved prefixes
live at the two cuts, their left words reach one atom, the window pieces agree and the window
densities pair to a nonzero value. -/
theorem trace_slotPair_ne_zero_iff_class {w : List (Fin (I.datum.letters + 2))} (t : Expr (RW).signature [] w)
    (c : Expr (RW).signature w []) (hd : WembDom W I.laws I.datum.IsLetterCap t c)
    (ℓ ℓ' : Expr.Labels (RW).Perms (RW).readerCount (Expr.comp (readAll t) c)) (j : ℕ) (hj : j < (RW).capCount c)
    (htop : (RW).topLabel _ ℓ = 1) (htop' : (RW).topLabel _ ℓ' = 1)
    (hl : (RW).lastLab (Expr.comp (readAll t) c) ℓ (j + 1) = 1)
    (hl' : (RW).lastLab (Expr.comp (readAll t) c) ℓ' (j + 1) = 1) (g : (RW).Perms) (K : F.κ)
    (a a' : (F.reading K).Atom) {z z' : (RW).Reg → I.L.K}
    (hz : z = (RW).slotAction g *ᵥ a.1.1) (hz' : z' = (RW).slotAction g *ᵥ a'.1.1) :
    Matrix.trace ((RW).spineWin (LW) z (Expr.comp (readAll t) c) ℓ (j + 1) *
      (RW).spineWin (LW) z' (Expr.comp (readAll t) c) ℓ' (j + 1)) ≠ 0 ↔
      (∃ s, (RW).spineNZ (LW) (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ)
        ((RW).cutStart ((F.reading K).cut a) s) (j + 1)) ∧
      (∃ s, (RW).spineNZ (LW) (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ')
        ((RW).cutStart ((F.reading K).cut a') s) (j + 1)) ∧
      ∃ k : (F.reading K).Atom,
        (F.reading K).trm a (leftOfSel (wembSel W (I.datum.pieceOfTable (F.part K).pieceAt))
          (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ) j) = some k ∧
        (F.reading K).trm a' (leftOfSel (wembSel W (I.datum.pieceOfTable (F.part K).pieceAt))
          (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ') j) = some k ∧
        (F.part K).V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable (F.part K).pieceAt) (readAll t)
            (movedLabels g⁻¹ _ ℓ).2.1) (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ) j =
          (F.part K).V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable (F.part K).pieceAt) (readAll t)
            (movedLabels g⁻¹ _ ℓ').2.1) (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ') j ∧
        ∑ s, ∑ s', star (windowDensityC (S := (F.part K).V.pieceAlphabet) (F.part K).V.blockCoeff
            ((F.part K).pairAt a k (leftOfSel (wembSel W (I.datum.pieceOfTable (F.part K).pieceAt))
              (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ) j) (Expr.comp (readAll t) c)
              (movedLabels g⁻¹ _ ℓ) j) (capWindowPos _ (movedLabels g⁻¹ _ ℓ) j)
            ((F.part K).V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable (F.part K).pieceAt) (readAll t)
              (movedLabels g⁻¹ _ ℓ).2.1) (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ) j) s s') *
          windowDensityC (S := (F.part K).V.pieceAlphabet) (F.part K).V.blockCoeff
            ((F.part K).pairAt a' k (leftOfSel (wembSel W (I.datum.pieceOfTable (F.part K).pieceAt))
              (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ') j) (Expr.comp (readAll t) c)
              (movedLabels g⁻¹ _ ℓ') j) (capWindowPos _ (movedLabels g⁻¹ _ ℓ') j)
            ((F.part K).V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable (F.part K).pieceAt) (readAll t)
              (movedLabels g⁻¹ _ ℓ).2.1) (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ) j) s s' ≠ 0 := by
  subst hz hz'
  rw [trace_spineWin_slot (LW)]
  obtain ⟨ht, hc, hnat, hQc⟩ := shapes_of_wembDom W I.laws hWl F.hPQ hd
  have hm := (topLabel_movedLabels_eq_one_iff g⁻¹ _ ℓ).mpr htop
  have hm' := (topLabel_movedLabels_eq_one_iff g⁻¹ _ ℓ').mpr htop'
  have hml := (lastLab_movedLabels_eq_one_iff g⁻¹ _ ℓ (j + 1)).mpr hl
  have hml' := (lastLab_movedLabels_eq_one_iff g⁻¹ _ ℓ' (j + 1)).mpr hl'
  have e1 : (F.reading K).cut a = a.1.1 := rfl
  have e2 : (F.reading K).cut a' = a'.1.1 := rfl
  constructor
  · intro h
    have hlive : ∃ s, (RW).spineNZ (LW) (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ)
        ((RW).cutStart ((F.reading K).cut a) s) (j + 1) := by
      by_contra hd'
      apply h
      rw [← e1, (RW).spineWin_eq_zero_of_dead (LW) (readAll t) hc _ j hj hml hd', Matrix.zero_mul,
        Matrix.trace_zero]
    have hlive' : ∃ s, (RW).spineNZ (LW) (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ')
        ((RW).cutStart ((F.reading K).cut a') s) (j + 1) := by
      by_contra hd'
      apply h
      rw [← e2, (RW).spineWin_eq_zero_of_dead (LW) (readAll t) hc _ j hj hml' hd', Matrix.mul_zero,
        Matrix.trace_zero]
    obtain ⟨k, hY, B, lam, htr, hlk, hB, hlam, hW, hX⟩ := (F.part K).hst a t c hd ht hc hnat hQc _ j hj hm hml hlive
    obtain ⟨k', hY', B', lam', htr', -, hB', hlam', hW', hX'⟩ :=
      (F.part K).hst a' t c hd ht hc hnat hQc _ j hj hm' hml' hlive'
    rw [← e1, ← e2] at h
    obtain ⟨rfl, hM, hpair⟩ := ((F.part K).V.trace_witness_ne_zero_iff (F.reading K) hY hY' hB hB' hlk
      (VerShared.ne_zero_of_emb_pos hlam) (VerShared.ne_zero_of_emb_pos hlam') hW hW' ((RW).adj_spineWin (LW) _ _ _ (j + 1)) _ _ _ _
      hX hX').mp h
    exact ⟨hlive, hlive', k, htr, htr', hM, hpair⟩
  · rintro ⟨hlive, hlive', k, htr, htr', hM, hpair⟩
    obtain ⟨k₁, hY, B, lam, htr₁, hlk, hB, hlam, hW, hX⟩ :=
      (F.part K).hst a t c hd ht hc hnat hQc _ j hj hm hml hlive
    obtain ⟨k₂, hY', B', lam', htr₂, -, hB', hlam', hW', hX'⟩ :=
      (F.part K).hst a' t c hd ht hc hnat hQc _ j hj hm' hml' hlive'
    obtain rfl : k₁ = k := Option.some.inj (htr₁.symm.trans htr)
    obtain rfl : k₂ = k₁ := Option.some.inj (htr₂.symm.trans htr')
    rw [← e1, ← e2]
    exact ((F.part K).V.trace_witness_ne_zero_iff (F.reading K) hY hY' hB hB' hlk
      (VerShared.ne_zero_of_emb_pos hlam) (VerShared.ne_zero_of_emb_pos hlam') hW hW' ((RW).adj_spineWin (LW) _ _ _ (j + 1)) _ _ _ _
      hX hX').mpr ⟨rfl, hM, hpair⟩

end SymPlGH.Paper.SupportTest
