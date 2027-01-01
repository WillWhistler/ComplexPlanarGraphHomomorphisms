module

public import SymPlGH.Paper.Section15CutsWholeDescent
public import SymPlGH.Paper.Section15CutsRealizationDescent
public import SymPlGH.Paper.Section15CutsTwoLetterTests

/-!
# Section 15.4: the member at a cut of the algebra `𝒞`

A cut `e` (clause (CU): a minimal projection of `𝒞`, the algebra of the central elements agreeing on the lifts of the
objects of grade zero, tested on the hosts and the two-letter parts) is a scalar of the whole lifts, and every central
element passing every letter is a number on it (`printedCut_letterCentral`). So the cuts by `e` of the neutral maps
passed by every letter are a calculus at `e` (`printedCutCalculus`). Below `e` lies an atom `a` of the scalars of the
whole lifts (`exists_atom_le_printedCut`); the member at `a` descends to `e` (`printedCutMember`): its maps are the
calculus at `e`, its matrix of a map is the matrix at `a` of the cut by `a` (`printedCutMember_omega`), and its
component is `e`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {T : LiftTests R laws}

/-- **Every central element passing every letter is a number on a cut**: it is a scalar of the whole lifts and acts
alike on both sides of every test, so it lies in `𝒞`, which the field splits on a cut. -/
theorem printedCut_letterCentral (hW : W.Laws) (hmin : ∀ a, R.IsAtomIdem a → R.MinimalCentral a)
    {e : R.Reg → L.K} (he : IsPrintedCut W T e) {x : R.Reg → L.K} (hx : R.LetterCentral laws x) :
    ∃ k : L.K, R.prod e x = k • e :=
  printedCut_split hW hmin he
    ⟨scalar_of_letterCentral hW hx, fun i => ocut_eq_rcut_of_letterCentral hx (T.proj i) (T.obimod i)⟩

section Member

variable (hW : W.Laws) (hmin : ∀ a, R.IsAtomIdem a → R.MinimalCentral a) (S : VerShared R laws)
  {rd₀ : R.PieceReaders S.base} (Ch : W.LocalCharts rd₀) (c₀ : R.Reg → L.K) {e : R.Reg → L.K}
  (he : IsPrintedCut W T e)

/-- **The calculus at a cut**: the cuts by the cut `e` of the neutral maps passed by every letter. -/
def printedCutCalculus : CutCalculus (phaseAction S Ch c₀) e :=
  wholeCutCalculus hW S Ch c₀ he.1.1 he.2.2.1 he.2.1 fun _ hx => printedCut_letterCentral hW hmin he hx

variable (hec : R.prod e c₀ = e) (hsplit : W.Split) (a : W.Atom) (ha : R.prod a.1 c₀ = a.1)
  (ρ : W.AtomReading Ch.ty S.spin S.parity a) (hρ : ρ.Laws) (hae : R.prod a.1 e = a.1)

include hec hae in
/-- **The member of an atom below a cut descends to the cut.** -/
theorem printedCutDescent :
    CutDescent (atomMember S Ch c₀ hW hsplit a ha ρ hρ) (printedCutCalculus hW hmin S Ch c₀ he) :=
  wholeCutDescent hW S Ch c₀ he.1.1 he.2.2.1 he.2.1 _ hec hsplit a ha ρ hρ hae

/-- **The member at a cut** (the matrices at a cut, step "Cuts and matrices"): its component is the cut, its maps the
calculus at the cut, its matrices those of the member of an atom below it. -/
def printedCutMember : PhaseComp (phaseAction S Ch c₀) :=
  PhaseComp.toCut (atomMember S Ch c₀ hW hsplit a ha ρ hρ) (printedCutCalculus hW hmin S Ch c₀ he)
    (printedCutDescent hW hmin S Ch c₀ he hec hsplit a ha ρ hρ hae)

theorem printedCutMember_comp : (printedCutMember hW hmin S Ch c₀ he hec hsplit a ha ρ hρ hae).comp = e := rfl

/-- **The matrix at a cut of a map of the calculus is the matrix at the atom of its cut by the atom.** -/
theorem printedCutMember_omega (U V : List (Fin S.pieces))
    (f : R.OMap ((phaseAction S Ch c₀).nw U) ((phaseAction S Ch c₀).nw V)) :
    (printedCutMember hW hmin S Ch c₀ he hec hsplit a ha ρ hρ hae).omega U V (cplx f) =
      (atomMember S Ch c₀ hW hsplit a ha ρ hρ).omega U V (cplx (ocut R a.1 f)) :=
  PhaseComp.toCut_omega_cplx _ _ _ U V f

end Member

end SymPlGH.Paper.Section15Steps
