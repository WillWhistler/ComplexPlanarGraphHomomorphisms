module

public import SymPlGH.Even.Direct.EnclosedRoute
public import SymPlGH.Even.Direct.EnclosedRepLetters
public import SymPlGH.Even.Direct.CircleCutsProgram
public import SymPlGH.Even.Direct.TerminalStarts

/-!
# The letters keyed by their own copies and the circle cuts from the enclosed strands

Lemmas 14.23, 14.34 and 14.37 (Lemma 14.34: a segment references a ribbon interval or starts a fresh letter; every
strand has a chosen start, at an end or at a cut of a circle; the program has polynomial size).

At a state whose owners carry the facts of the terminal segments, an owner reads its own addresses and has an empty
source (`srcPos_eq_nil_of_segFacts`), so its letters keyed by their own copies are at most its enclosed strands. When
the enclosed strands of the respelled final states of the replay are polynomially many, so are those letters
(`repLettersPolynomial_of_enclosed`) and, for every rail, the circle cuts (`circleCutsPolynomial_of_enclosed`). A count
polynomial in the size of the input is covered by the unary bound `c · (size + 1)^e` of the input for some `c`, `e`
(`repLetters_le_budget`, `circleCuts_le_budgetProgram`, with `budgetProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted

/-- **An owner of a state with the facts of the terminal segments has an empty source** (Lemma 14.37: an owner recipe
has an empty source). -/
theorem srcPos_eq_nil_of_segFacts {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}
    (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr}
    (hr : v.1 = .inr r) : Expr.srcPos p.1.1 r = [] := by
  obtain ⟨hLT, hSrc, -⟩ := ownerLab_spec hF hv hr
  have h := congrArg List.length hSrc
  rw [Expr.lblSrc_eq p.1.1 listOne tsrc _ r hLT] at h
  simp only [List.length_map, List.length_nil] at h
  exact List.eq_nil_of_length_eq_zero h

/-- **At a state with the facts of the terminal segments the letters keyed by their own copies are at most the
enclosed strands** (Lemma 14.34). -/
theorem length_repLetters_le_of_segFacts {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}
    (hF : SegFacts listOne tsrc p) :
    (KeyRuns.repLetters listOne tsrc p).length ≤ (enclosedStrands listOne tsrc p).length :=
  length_repLetters_le_enclosedStrands listOne tsrc (fun _ hv _ he => owner_nodup hF hv he)
    (fun _ hv _ he => srcPos_eq_nil_of_segFacts hF hv he)

section Replay

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- **The letters keyed by their own copies are polynomially many when the enclosed strands are** (Lemma 14.34), at
final states with the facts of the terminal segments. -/
theorem repLettersPolynomial_of_enclosed {design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits}
    {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (h : EnclosedPolynomial design listOne tsrc)
    (hF : ∀ x, SegFacts listOne tsrc (respellState (design.replay.run x).1)) :
    PolynomiallyBoundedBy (fun x => (KeyRuns.repLetters listOne tsrc (respellState (design.replay.run x).1)).length)
      (InputBits D).size :=
  h.mono_output fun x => length_repLetters_le_of_segFacts (hF x)

/-- **The circle cuts are polynomially many when the enclosed strands are** (Lemmas 14.23 and 14.34), for every rail,
the owner recipes of the final states reading words of their programs. -/
theorem circleCutsPolynomial_of_enclosed {design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits}
    {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (rail : Letter → Bool)
    (h : EnclosedPolynomial design listOne tsrc)
    (hwf : ∀ x, ∀ v ∈ (design.replay.run x).1.1.2.2, ∀ recipe, v.1 = .inr recipe →
      recipe.Within (design.replay.run x).1.1.1.length) :
    CircleCutsPolynomial design listOne tsrc rail :=
  h.mono_output fun x => length_circleCuts_le_enclosedStrands listOne tsrc rail (hwf x)

end Replay

/-- **The unary bound of the input covers the letters keyed by their own copies of the states of a family** (the count
of Lemma 14.23), when their number is bounded by a polynomial in the size of the input. -/
theorem repLetters_le_budget {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {Xi : Type}
    (enc : BitEncoding Xi) (st : Xi → MacroState)
    (hpoly : PolynomiallyBoundedBy (fun x => (KeyRuns.repLetters listOne tsrc (st x)).length) enc.size) :
    ∃ c e : ℕ, ∀ x, (KeyRuns.repLetters listOne tsrc (st x)).length ≤ ((budgetProgram enc c e).run x).length := by
  obtain ⟨c, e, h⟩ := hpoly
  exact ⟨c, e, fun x => by rw [budgetProgram_run, List.length_replicate]; exact h x⟩

/-- **The unary bound of the input covers the circle cuts of the states of a family** (the count of Lemma 14.23),
when their number is bounded by a polynomial in the size of the input. -/
theorem circleCuts_le_budgetProgram {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (rail : Letter → Bool)
    {Xi : Type} (enc : BitEncoding Xi) (st : Xi → MacroState)
    (hpoly : PolynomiallyBoundedBy (fun x => (circleCuts listOne tsrc rail (st x)).length) enc.size) :
    ∃ c e : ℕ, ∀ x, (circleCuts listOne tsrc rail (st x)).length ≤ ((budgetProgram enc c e).run x).length := by
  obtain ⟨c, e, h⟩ := hpoly
  exact ⟨c, e, fun x => by rw [budgetProgram_run, List.length_replicate]; exact h x⟩

end SymPlGH.Record.Direct
