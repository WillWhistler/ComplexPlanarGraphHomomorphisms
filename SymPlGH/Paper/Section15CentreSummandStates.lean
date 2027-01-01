module

public import SymPlGH.Paper.Section15CentreHost

@[expose] public section

attribute [local simp] Function.swap

/-!
# The summand states at the refined corner (Lemma 15.17(b), step 15.p.4)

At the centre wire of a component, a summand column of the centre-refined reference opened by the host that is
natural for the right action of the reference (`FineCut.SummandBalanced`) is, read in numbered coordinates, natural
for the right action of the numbered reference on the opened host (`FineCut.numberedSummand_balanced`). Its
compression to the corner is the summand state of the balanced product of the two strand letters
(`FineCut.summandState`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL}

section General

variable {Xg : Type} [Fintype Xg] [DecidableEq Xg] {k' : ℕ} {ι : Matrix Xg (Fin k') ℂ}
  (iso : ιᴴ * ι = 1) (iso' : ι * ιᴴ = 1) {m : Matrix Xg (Xg × Xg) ℂ} {η : Matrix Xg Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1} {Y : Type} [Fintype Y] [DecidableEq Y]

include iso iso' in
/-- **A column natural for the right action of a reference is natural for the numbered reference** once read in
numbered coordinates. -/
theorem numberedColumn_balanced {cH : Matrix (Y × Xg) (Xg × Y) ℂ} {s : Matrix (Xg × Y) Unit ℂ}
    (hs : ∀ T ∈ regularAlg m laws, openedRight m η cH T * s = (T ⊗ₖ (1 : Matrix Y Y ℂ)) * s)
    {T : Matrix (Fin k') (Fin k') ℂ} (hT : T ∈ regularAlg (numberedMul ι m) (numberedMul_laws iso iso' laws)) :
    openedRight (numberedMul ι m) (numberedUnit ι η) (numberedPass ι cH) T * ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * s) =
      (T ⊗ₖ (1 : Matrix Y Y ℂ)) * ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * s) := by
  have hS := regularAlg_of_numbered (laws := laws) iso iso' hT
  have hT' : T = ιᴴ * (ι * T * ιᴴ) * ι := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, iso, Matrix.one_mul, Matrix.mul_assoc, iso, Matrix.mul_one]
  rw [hT', openedRight_numbered iso iso']
  calc (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η cH (ι * T * ιᴴ) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * s)
      = (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (openedRight m η cH (ι * T * ιᴴ) *
          (((ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) * s)) := by simp only [Matrix.mul_assoc]
    _ = (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (((ι * T * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * s) := by
        rw [← Matrix.mul_kronecker_mul, iso', Matrix.one_mul, one_kronecker_one, Matrix.one_mul, hs _ hS]
    _ = ((ιᴴ * (ι * T * ιᴴ) * ι) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * s) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_assoc (ιᴴ * (ι * T * ιᴴ)) ι ιᴴ, iso', Matrix.mul_one]

end General

variable (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- **The summand columns are natural for the right action of the centre-refined reference** on its opening by
the host. -/
def FineCut.SummandBalanced : Prop :=
  ∀ i, ∀ T ∈ regularAlg (FineCut.centreWire c).centreRef.m (FineCut.centreWire c).centreRef.laws,
    (show Matrix ((FineCut.centreWire c).centreRef.X × (FineCut.centreWire c).host.Y)
        ((FineCut.centreWire c).centreRef.X × (FineCut.centreWire c).host.Y) ℂ from
      openedRight (FineCut.centreWire c).centreRef.m (FineCut.centreWire c).centreRef.η
        ((FineCut.centreWire c).centreRef.c none) T) * (FineCut.centreWire c).summandCol i =
      (T ⊗ₖ (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ)) *
        (FineCut.centreWire c).summandCol i

variable {c} {r' : ℕ} {V' : Matrix (Fin (FineCut.centreWire c).refDim) (Fin r') ℂ}
  (hV' : CornerData (regularAlg (FineCut.centreWire c).refMul (FineCut.centreWire c).centreChain.laws) V')
  (hp' : V' * V'ᴴ ∈ regularAlg (FineCut.centreWire c).refMul (FineCut.centreWire c).centreChain.laws)
  (hpass : ∀ p : Bool, PassesCarrier (FineCut.centreWire c).refMul (FineCut.centreWire c).refUnit
    (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).centreRef.c (some p))) (V' * V'ᴴ))

/-- The summand column of the copy `i` read in numbered coordinates. -/
abbrev FineCut.numberedSummand (i : Fin (FineCut.centreWire c).z) :
    Matrix (Fin (FineCut.centreWire c).refDim × (FineCentreWire.hostOpened (FineCut.centreWire c) hV' hp' hpass).Y)
      Unit ℂ :=
  ((FineCut.centreWire c).refNumberingᴴ ⊗ₖ (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ)) *
    (FineCut.centreWire c).summandCol i

/-- **The numbered summand columns are natural for the right action of the numbered reference on the opened
host.** -/
theorem FineCut.numberedSummand_balanced (hbal : FineCut.SummandBalanced c) (i : Fin (FineCut.centreWire c).z) :
    ∀ T ∈ regularAlg (FineCut.centreWire c).refMul (FineCut.centreWire c).centreChain.laws,
      openedRight (FineCut.centreWire c).refMul (FineCut.centreWire c).refUnit
          (FineCentreWire.hostOpened (FineCut.centreWire c) hV' hp' hpass).c T *
          FineCut.numberedSummand hV' hp' hpass i =
        (T ⊗ₖ (1 : Matrix (FineCentreWire.hostOpened (FineCut.centreWire c) hV' hp' hpass).Y
          (FineCentreWire.hostOpened (FineCut.centreWire c) hV' hp' hpass).Y ℂ)) *
          FineCut.numberedSummand hV' hp' hpass i := by
  intro T hT
  rw [FineCentreWire.hostOpened_c hV' hp' hpass]
  exact numberedColumn_balanced finNumbering_iso finNumbering_iso' (hbal i) hT

/-- **The summand state of the copy `i`**: the state of the balanced product of the two strand letters at the
corner given by the numbered summand column. -/
def FineCut.summandState (hbal : FineCut.SummandBalanced c) (i : Fin (FineCut.centreWire c).z) :
    𝟙_ (BalObj (openedLetters ((FineCut.centreWire c).centreLetters hV' hp' hpass))) ⟶
      letterObj (openedLetters ((FineCut.centreWire c).centreLetters hV' hp' hpass)) true ⊗
        letterObj (openedLetters ((FineCut.centreWire c).centreLetters hV' hp' hpass)) false :=
  FineCentreWire.columnState (FineCut.numberedSummand_balanced hV' hp' hpass hbal i)

end SymPlGH.Paper.Section15
