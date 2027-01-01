module

public import SymPlGH.Paper.Section15KernelSlotPairs
public import SymPlGH.Paper.Section15RelabelProgram

/-!
# The liveness of a prefix at every cut below the root

The prefix test of the cap tests is known at the cuts below `h c₀` (`RNatCapClassFrameInputs`,
`exists_atomsPrefixProgram`). Every cut `e ≤ h` is a slot translate `α_g b` of such a cut, and the
prefix of a labelling lives at `α_g b` exactly when the prefix of the labelling moved by `g⁻¹` lives
at `b` (`exists_spineNZ_cutStart_slot`). The program that moves the codes of the labels
(`movedLabelsProgram`) followed by the test at `b` decides the liveness at `e`
(`exists_liveProgram`).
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

local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding

section Moves

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ}

local notation "IE" => prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))
local notation "LE" => listBitEncoding (finBitEncoding d)

/-- **Moving the codes of the labels of the first input** by a slot move. -/
def moveFirst (code : R.Perms ↪ Fin d) (g : R.Perms) :
    Program (ℕ × (List ExprToken × List (Fin d))) (ℕ × (List ExprToken × List (Fin d))) IE IE :=
  (projectFirst NB (prodBitEncoding TKL LE)).fanout
    ((movedLabelsProgram code g).comp (projectSecond NB (prodBitEncoding TKL LE)))

theorem moveFirst_run (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (g : R.Perms) (n : ℕ)
    {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e) :
    (moveFirst code g).run (n, (e.tokens, Expr.encode code hr e ℓ)) =
      (n, (e.tokens, Expr.encode code hr e (movedLabels g e ℓ))) := by
  exact Prod.ext rfl (movedLabelsProgram_run code hr g e ℓ)

/-- **Moving the codes of the labels of both inputs** by a slot move. -/
def movePair (code : R.Perms ↪ Fin d) (g : R.Perms) :
    Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d))
      ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) (prodBitEncoding IE LE) (prodBitEncoding IE LE) :=
  ((moveFirst code g).comp (projectFirst IE LE)).fanout
    ((projectSecond TKL LE).comp ((projectSecond NB (prodBitEncoding TKL LE)).comp
      ((moveFirst code g).comp (VerShared.secondInput (d := d)))))

theorem movePair_run (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (g : R.Perms) (n : ℕ)
    {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e) :
    (movePair code g).run ((n, (e.tokens, Expr.encode code hr e ℓ)), Expr.encode code hr e ℓ') =
      ((n, (e.tokens, Expr.encode code hr e (movedLabels g e ℓ))), Expr.encode code hr e (movedLabels g e ℓ')) := by
  have h1 := moveFirst_run code hr g n e ℓ
  have h2 := moveFirst_run code hr g n e ℓ'
  show ((moveFirst code g).run (n, (e.tokens, Expr.encode code hr e ℓ)),
      ((moveFirst code g).run (n, (e.tokens, Expr.encode code hr e ℓ'))).2.2) = _
  rw [h1, h2]

end Moves

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
variable {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}

set_option hygiene false in
local notation "RW" => I.datum.adjoinWire W

set_option hygiene false in
local notation "LW" => adjoinWire_laws I.laws hWl

variable (F : RNatCapClassFrameInputs I W hWl)

include F in
/-- **The liveness of a prefix at every cut below the root**: when every cut `e ≤ h` is a slot
translate of a cut below `h c₀`, a program decides for every such cut whether the state before a
node survives on a column of `L_e`. -/
theorem exists_liveProgram (hs : I.datum.Snake) (hb : I.datum.StandardBends) (hp : (RW).PivotalBends')
    (hr : ∀ a, (RW).readerCount a ≤ I.d)
    (htr : ∀ e : F.Wh.Atom, (RW).prod e.1 (RW).root = e.1 →
      ∃ (g : (RW).Perms) (b : F.atoms), e.1 = (RW).slotAction g *ᵥ b.1.1.1) :
    ∃ lv : F.Wh.Atom → Program (ℕ × (List ExprToken × List (Fin I.d))) Bool
        (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d)))) BB,
      ∀ e : F.Wh.Atom, (RW).prod e.1 (RW).root = e.1 →
        ∀ {w : List (Fin (I.datum.letters + 2))} (t : Expr (RW).signature [] w) (c : Expr (RW).signature w []),
          WembDom W I.laws I.datum.IsLetterCap t c →
          ∀ (ℓ : Expr.Labels (RW).Perms (RW).readerCount (Expr.comp (readAll t) c)) (j : ℕ),
            j ≤ (RW).capCount c → (RW).topLabel _ ℓ = 1 → (RW).lastLab (Expr.comp (readAll t) c) ℓ (j + 1) = 1 →
            ((lv e).run (j, ((Expr.comp (readAll t) c).tokens, Expr.encode I.code hr _ ℓ)) = true ↔
              ∃ s, (RW).spineNZ (LW) (Expr.comp (readAll t) c) ℓ ((RW).cutStart e.1 s) (j + 1)) := by
  classical
  obtain ⟨pt, hpt⟩ := F.exists_atomsPrefixProgram hs hb hp
  let lv : F.Wh.Atom → Program (ℕ × (List ExprToken × List (Fin I.d))) Bool
      (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d)))) BB := fun e =>
    if he : (RW).prod e.1 (RW).root = e.1 then
      pt.comp ((moveFirst (R := RW) I.code (htr e he).choose⁻¹).fanout
        (constant _ NB (Fintype.equivFin F.atoms (htr e he).choose_spec.choose).val))
    else constant _ BB false
  refine ⟨lv, fun e he w t c hd ℓ j hj htop hl => ?_⟩
  obtain ⟨-, hc, -, -⟩ := shapes_of_wembDom W I.laws hWl F.hPQ hd
  set g := (htr e he).choose with hg
  set b := (htr e he).choose_spec.choose with hbdef
  have heb : e.1 = (RW).slotAction g *ᵥ b.1.1.1 := (htr e he).choose_spec.choose_spec
  have hlv : lv e = pt.comp ((moveFirst (R := RW) I.code g⁻¹).fanout
      (constant _ NB (Fintype.equivFin F.atoms b).val)) := dite_eq_left he
  rw [hlv, Program.comp_run, Program.fanout_run, constant_run, moveFirst_run (R := RW) I.code hr]
  rw [hpt hr t c hd _ j hj ((topLabel_movedLabels_eq_one_iff _ _ _).mpr htop)
    ((lastLab_movedLabels_eq_one_iff _ _ _ _).mpr hl) b, heb,
    exists_spineNZ_cutStart_slot_comp (LW) g b.1.1.1 (readAll t) hc ℓ j hj hl]

end SymPlGH.Paper.SupportTest
