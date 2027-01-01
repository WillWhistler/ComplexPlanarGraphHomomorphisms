module

public import SymPlGH.Evaluation.Ordinary.Palette.StateZCompiled

/-!
# The letter bends of the record palette at refined tags

Theorem 17.23 (the cups of a reversed wire, by the standard pairing of the dual fibre bases),
Lemmas 17.7 and 17.8. Every diagram of the record palette is a
diagram of the enlarged record palette through its generators of the record palette (`liftOld`, `liftOld_read`). The
cup of `A` and of a line in the record palette at refined tags is the generator given by the cup diagram of the record
palette, lifted; the cup of an odd letter, realized on the whole pair `A A`, is the pure bend of the whole pair, the
nested pair of structural cups in reverse-dual order (`recordZLetterBends`). On the compiled letters the record charts
are the identity, so the cups of `A` and the lines are the cups of the record palette (`recordZLetterBends_cupF`) and
the cups of the odd letters are the pure bends read through the permutation charts of the pairs
(`recordZLetterBends_cupF_odd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (RReal)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

/-- **A diagram of the record palette as a diagram of the enlarged record palette**, through its generators of the
record palette. -/
def liftOld : ∀ {X Y : Word (PLetter L.period)}, Diagram (RecordGen L.period words) X Y →
    Diagram (RecordGenX L.period words) X Y
  | _, _, .gen g => .gen (.old g)
  | _, _, .id X => .id X
  | _, _, .assoc X Y Z => .assoc X Y Z
  | _, _, .unitL X => .unitL X
  | _, _, .unitR X => .unitR X
  | _, _, .comp g h => .comp (liftOld g) (liftOld h)
  | _, _, .tensor g h => .tensor (liftOld g) (liftOld h)
  | _, _, .adjoint g => .adjoint (liftOld g)

variable (P words) in
/-- **A lifted diagram reads as the original diagram.** -/
theorem liftOld_read (Pz : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even : PLetter L.period))
      (Word.letter (some CompiledLetter.even : PLetter L.period))) :
    ∀ {X Y : Word (PLetter L.period)} (D : Diagram (RecordGen L.period words) X Y),
      (recordPaletteX P words Pz).read' (liftOld D) = (recordPalette P words).read' D
  | _, _, .gen _ => rfl
  | _, _, .id _ => rfl
  | _, _, .assoc _ _ _ => rfl
  | _, _, .unitL _ => rfl
  | _, _, .unitR _ => rfl
  | _, _, .comp g h => congrArg₂ (fun a b => a * b) (liftOld_read Pz h) (liftOld_read Pz g)
  | _, _, .tensor g h => congrArg₂ (fun a b => a ⊗ₖ b) (liftOld_read Pz g) (liftOld_read Pz h)
  | _, _, .adjoint g => congrArg (fun a => aᴴ) (liftOld_read Pz g)

variable (P words) in
/-- A lifted diagram carried along an equality of its target words reads as the original diagram carried along it. -/
theorem liftOld_read_cast (Pz : (statePalette P words).homSpan
      (Word.letter (some CompiledLetter.even : PLetter L.period))
      (Word.letter (some CompiledLetter.even : PLetter L.period)))
    {X Y Y' : Word (PLetter L.period)} (e : Y = Y') (D : Diagram (RecordGen L.period words) X Y) :
    (recordPaletteX P words Pz).read' (e ▸ liftOld D : Diagram (RecordGenX L.period words) X Y') =
      (recordPalette P words).read' (e ▸ D : Diagram (RecordGen L.period words) X Y') := by
  subst e
  exact liftOld_read P words Pz D

section Bends

variable [NeZero L.period] {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecord.TypedRecordTables Lp} (ρ : TypedRecord.CompiledRoles T L.period W)
  (σ' : Fin T.letters → CompiledLetter L.period) (hσ : ∀ x, σ' (ρ.letter x) = x)

variable (P words) in
/-- **The cup diagram of a letter of the record palette at refined tags**, on the word of the table: on `A` and on a
line the cup diagram of the record palette lifted to the enlarged record palette, on an odd letter the pure bend of the
whole pair. -/
def recordZCupDiag : ∀ x : CompiledLetter L.period,
    Diagram (RecordGenX L.period words) .empty
      (TypedRecord.ofList (TypedRecord.CodeLegs.someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
  | .even => stateLetterCupWord_eq ρ σ' hσ .even ▸ liftOld (recordLetterCupDiagram P words .even)
  | .odd o => stateLetterCupWord_eq ρ σ' hσ (.odd o) ▸ .gen (.pairCup o)
  | .line r d => stateLetterCupWord_eq ρ σ' hσ (.line r d) ▸ liftOld (recordLetterCupDiagram P words (.line r d))

/-- **The letter bends of the record palette at refined tags** (Lemmas 17.27 and 17.9): the cup of each letter is
the generator given by its cup diagram, the lifted cup diagram of the record palette on `A` and the lines and the pure
bend of the whole pair on the odd letters. -/
def recordZLetterBends (Z : ZChart P words) :
    TypedRecord.CodeLegs.LetterBends ρ (recordZPalette P words Z) σ' where
  cupF x := (recordZPalette P words Z).read' (.gen (recordZCupDiag P words ρ σ' hσ x))
  cupF_real _ := RReal.of_diagram _

/-- The cup of a letter whose cup diagram is the lifted cup diagram of the record palette is the cup of the record
palette: on the compiled letters the record charts are the identity. -/
theorem recordZLetterBends_cupF_of_lift (Z : ZChart P words) (x : CompiledLetter L.period)
    (hx : recordZCupDiag P words ρ σ' hσ x =
      stateLetterCupWord_eq ρ σ' hσ x ▸ liftOld (recordLetterCupDiagram P words x)) :
    (recordZLetterBends ρ σ' hσ Z).cupF x = (recordLetterBends P words ρ σ' hσ).cupF x := by
  have h := liftOld_read_cast P words Z.proj (stateLetterCupWord_eq ρ σ' hσ x) (recordLetterCupDiagram P words x)
  have hc := zChartL_compress_compiled Z (X := .empty)
    (Y := TypedRecord.ofList (TypedRecord.CodeLegs.someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
    trivial (codeFree_ofList σ' _)
    ((recordPaletteX P words Z.proj).read' (recordZCupDiag P words ρ σ' hσ x))
  rw [← hx] at h
  ext i j
  exact (congrFun (congrFun hc i) j).trans (congrFun (congrFun h i) j)

/-- **The cups of `A` and of the lines in the record palette at refined tags are the cups of the record palette**: on
the compiled letters the record charts are the identity. -/
theorem recordZLetterBends_cupF (Z : ZChart P words) :
    ∀ x : CompiledLetter L.period, (∀ o, x ≠ .odd o) →
      (recordZLetterBends ρ σ' hσ Z).cupF x = (recordLetterBends P words ρ σ' hσ).cupF x
  | .even, _ => recordZLetterBends_cupF_of_lift ρ σ' hσ Z .even rfl
  | .odd o, hx => absurd rfl (hx o)
  | .line r d, _ => recordZLetterBends_cupF_of_lift ρ σ' hσ Z (.line r d) rfl

variable (P words) in
/-- The pure bend of the whole pair, carried along an equality of its target words, reads as the map of its generator
carried along it. -/
theorem recordPaletteX_read_pairCup_cast (Pz : (statePalette P words).homSpan
      (Word.letter (some CompiledLetter.even : PLetter L.period))
      (Word.letter (some CompiledLetter.even : PLetter L.period))) (o : Bool)
    {Y' : Word (PLetter L.period)} (e : roleWord [CompiledLetter.dualL (.odd o), .odd o] = Y') :
    (recordPaletteX P words Pz).read' (e ▸ (.gen (.pairCup o) : Diagram (RecordGenX L.period words) .empty
        (roleWord [CompiledLetter.dualL (.odd o), .odd o])) : Diagram (RecordGenX L.period words) .empty Y') =
      (e ▸ (statePairCup P words o).1 : Mat (statePalette P words).dim .empty Y') := by
  subst e
  rfl

/-- **The cups of the odd letters of the record palette at refined tags are the pure bends of the whole pairs**
(Lemma 17.27, the cups of a reversed wire; Lemma 17.7): the nested pair of structural cups in reverse-dual order,
read through the permutation charts of the pairs, on the word of the table. -/
theorem recordZLetterBends_cupF_odd (Z : ZChart P words) (o : Bool) :
    (recordZLetterBends ρ σ' hσ Z).cupF (.odd o) =
      (stateLetterCupWord_eq ρ σ' hσ (.odd o) ▸ (statePairCup P words o).1 :
        Mat (statePalette P words).dim .empty
          (TypedRecord.ofList (TypedRecord.CodeLegs.someL σ')
            [ρ.letter (CompiledLetter.dualL (.odd o)), ρ.letter (.odd o)])) := by
  have h := recordPaletteX_read_pairCup_cast P words Z.proj o (stateLetterCupWord_eq ρ σ' hσ (.odd o))
  have hc := zChartL_compress_compiled Z (X := .empty)
    (Y := TypedRecord.ofList (TypedRecord.CodeLegs.someL σ')
      [ρ.letter (CompiledLetter.dualL (.odd o)), ρ.letter (.odd o)])
    trivial (codeFree_ofList σ' _)
    ((recordPaletteX P words Z.proj).read' (recordZCupDiag P words ρ σ' hσ (.odd o)))
  ext i j
  exact (congrFun (congrFun hc i) j).trans (congrFun (congrFun h i) j)

end Bends

end SymPlGH.Evaluation.Ordinary.Palette
