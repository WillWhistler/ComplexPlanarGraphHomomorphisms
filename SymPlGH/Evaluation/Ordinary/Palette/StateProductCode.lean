module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZ
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodeCut
public import SymPlGH.Evaluation.Symmetric.ReadingRangeMaps
public import SymPlGH.Evaluation.Symmetric.CentralPointsTensor

/-!
# The code maps of the record at refined tags

See Lemma 17.19. The hexagon moves the three factors past a letter in
succession; on a point each move is literal, so the composite is literal, and the same argument with the other code
as letter gives the self-exchange. To copy, apply the three coproducts and use these passages to group the first and
second copies in order; the tensor of the three counits reads each point as `1`.
The record code letter is read on `κ ⊗ (A ⊗ A)`, the code of the grades beside two copies of the
strand cut down to the centre code.

* The cabled crossing of two words is a diagram of the enlarged record palette (`crossDiag`, from the crossings of the
  letters, the second factor of a tensor first), and so is the exchange of the middle factors of two tensors
  (`midSwap`).
* The record code maps (`recordZCodeOps`): the passage of the code letter past a letter and past itself are the cabled
  crossings of the realized words; the copy is the coproduct of the code of the grades and the coproducts of the two
  centre codes (the adjoint product of the strand cut down by `Π`), regrouped by `midSwap`; the counit is the counit of
  the code of the grades and the adjoint units of the two strands. Each is a multiple of the reading of a generator of
  the record palette.
* These code maps are literal at the points of the record code letter as soon as the points of its realized word, taken
  in the range of the record chart, pass the expanded maps literally on the range of the other word, are copied by the
  expanded copy and read one by the expanded counit (`recordZ_opsLiteral`, through
  `GeneratedReading.opsLiteral_of_central` and the transfer from the realized word to its range).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (RReal CodeOps OpsLiteral)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "κ" => (Word.letter (none : PLetter L.period))

/-! ## Crossings as diagrams of the enlarged record palette -/

section Diagrams

/-- **The cabled crossing of a letter past a word**, a diagram of the enlarged record palette. -/
def crossDiagL (a : PLetter L.period) :
    ∀ Y : Word (PLetter L.period), Diagram (RecordGenX L.period words) (.tensor (.letter a) Y) (.tensor Y (.letter a))
  | .empty => .comp (.unitR (.letter a)) (.adjoint (.unitL (.letter a)))
  | .letter b => .gen (.cross a b)
  | .tensor Y₁ Y₂ => .comp (.adjoint (.assoc (.letter a) Y₁ Y₂))
      (.comp (.tensor (crossDiagL a Y₁) (.id Y₂))
        (.comp (.assoc Y₁ (.letter a) Y₂)
          (.comp (.tensor (.id Y₁) (crossDiagL a Y₂)) (.adjoint (.assoc Y₁ Y₂ (.letter a))))))

/-- **The cabled crossing of two words**, the second factor of a tensor first (the shape of `cabledPassage`). -/
def crossDiag : ∀ X Y : Word (PLetter L.period), Diagram (RecordGenX L.period words) (.tensor X Y) (.tensor Y X)
  | .empty, Y => .comp (.unitL Y) (.adjoint (.unitR Y))
  | .letter a, Y => crossDiagL a Y
  | .tensor X₁ X₂, Y => .comp (.assoc X₁ X₂ Y)
      (.comp (.tensor (.id X₁) (crossDiag X₂ Y))
        (.comp (.adjoint (.assoc X₁ Y X₂))
          (.comp (.tensor (crossDiag X₁ Y) (.id X₂)) (.assoc Y X₁ X₂))))

/-- **The exchange of the middle factors of two tensors**: `(X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) → (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂)`. -/
def midSwap (X₁ X₂ Y₁ Y₂ : Word (PLetter L.period)) :
    Diagram (RecordGenX L.period words) (.tensor (.tensor X₁ X₂) (.tensor Y₁ Y₂))
      (.tensor (.tensor X₁ Y₁) (.tensor X₂ Y₂)) :=
  .comp (.assoc X₁ X₂ (.tensor Y₁ Y₂))
    (.comp (.tensor (.id X₁) (.adjoint (.assoc X₂ Y₁ Y₂)))
      (.comp (.tensor (.id X₁) (.tensor (crossDiag X₂ Y₁) (.id Y₂)))
        (.comp (.tensor (.id X₁) (.assoc Y₁ X₂ Y₂)) (.adjoint (.assoc X₁ Y₁ (.tensor X₂ Y₂))))))

/-- **The coproduct of the centre code** on the strand: the adjoint product, cut down to the range of `Π` on both
outputs. -/
def centreCopyDiag : Diagram (RecordGenX L.period words) αA (.tensor αA αA) :=
  .comp (.adjoint (.gen .mulA)) (.tensor (.gen .proj) (.gen .proj))

/-- **The copy of the record code letter on its realized word**: the coproduct of the code of the grades and the
coproducts of the two centre codes, regrouped. -/
def copyDiag : Diagram (RecordGenX L.period words) (.tensor κ (.tensor αA αA))
    (.tensor (.tensor κ (.tensor αA αA)) (.tensor κ (.tensor αA αA))) :=
  .comp (.tensor (.gen (.old .copy)) (.tensor centreCopyDiag centreCopyDiag))
    (.comp (.tensor (.id (.tensor κ κ)) (midSwap αA αA αA αA)) (midSwap κ κ (.tensor αA αA) (.tensor αA αA)))

/-- **The counit of the record code letter on its realized word**: the counit of the code of the grades and the
adjoint units of the two strands. -/
def counitDiag : Diagram (RecordGenX L.period words) (.tensor κ (.tensor αA αA)) .empty :=
  .comp (.tensor (.gen (.old .counit)) (.tensor (.adjoint (.gen .unitA)) (.adjoint (.gen .unitA))))
    (.comp (.tensor (.id .empty) (.unitL .empty)) (.unitL .empty))

end Diagrams

/-! ## The code maps of the record -/

variable (P words)

/-- **The code maps of the record at refined tags**, with the normalizations `cCopy` of the copy and
`cCounit` of the counit. -/
def recordZCodeOps (Z : ZChart P words) (cCopy cCounit : ℂ) : CodeOps (recordZPalette P words Z) where
  copy := cCopy • (recordZPalette P words Z).read' (X := κ) (Y := .tensor κ κ) (.gen copyDiag)
  counit := cCounit • (recordZPalette P words Z).read' (X := κ) (Y := .empty) (.gen counitDiag)
  crossKK := (recordZPalette P words Z).read' (.gen (crossDiag (zWord none) (zWord none)))
  crossKY y := (recordZPalette P words Z).read' (.gen (crossDiag (zWord none) (zWord (some y))))
  copy_real := ⟨cCopy, _, rfl⟩
  counit_real := ⟨cCounit, _, rfl⟩
  crossKK_real := RReal.of_diagram _
  crossKY_real _ := RReal.of_diagram _

variable {P words}

/-- A map of the record palette as a map of the palette of the record on its realized words. -/
abbrev zSub (Z : ZChart P words) {X Y : Word (PLetter L.period)} (f : (recordZPalette P words Z).homSpan X Y) :
    (stateZPalette P words Z).homSpan X Y :=
  subMap _ _ _ f

/-! ## The code maps are literal at the points of the record code letter -/

section Literal

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  (Z : ZChart P words) (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words))
  {line neutral evenSort : PLetter L.period → Prop}
  {reader : ∀ W : Word (PLetter L.period), Set (Mat (recordZPalette P words Z).dim W W)}
  (PP : PlainPalette ((recordZReading Z R).regularFibre Pl) line neutral evenSort reader)
  (cCopy cCounit : ℂ) {n : ℕ} (qz : Fin n → (𝟙_ _ ⟶ R.w (zWord none)))
  (hq : ∀ i, qz i ≫ R.readProj (stateZRealization P words Z) (Word.letter (none : PLetter L.period)) = qz i)
  (orth : ∀ i j, qz j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (qz i) = if i = j then 𝟙 _ else 0)
  (sum : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (qz i) ≫ qz i =
    R.readProj (stateZRealization P words Z) (Word.letter (none : PLetter L.period)))

/-- **The points of the record code letter**: points of its realized word in the range of the record chart,
orthonormal and summing to the range projection. -/
abbrev recordZPoints : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((recordZReading Z R).w κ) n :=
  R.rangeOpenedPoints (stateZRealization P words Z) (stateZRealization_expands Z) κ qz hq orth sum

/-- **The code maps of the record are literal at the points of the record code letter** (Theorem 13.16;
Lemma 17.27), when the points of the realized word pass the expanded passages literally on the range of the other
word, are copied by the expanded copy and are read one by the expanded counit. -/
theorem recordZ_opsLiteral
    (hKY : ∀ (y : CompiledLetter L.period) i,
      (qz i ▷ R.w (zWord (some y))) ≫ (R.e (zWord none) (zWord (some y))).inv ≫
        R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
          (zSub Z ((recordZCodeOps P words Z cCopy cCounit).crossKYH y)) ≫ (R.e (zWord (some y)) (zWord none)).hom =
      (λ_ _).hom ≫ R.readProj (stateZRealization P words Z) (Word.letter (some y)) ≫ (ρ_ _).inv ≫
        (R.w (zWord (some y)) ◁ qz i))
    (hKK : ∀ i,
      (qz i ▷ R.w (zWord none)) ≫ (R.e (zWord none) (zWord none)).inv ≫
        R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
          (zSub Z (recordZCodeOps P words Z cCopy cCounit).crossKKH) ≫ (R.e (zWord none) (zWord none)).hom =
      (λ_ _).hom ≫ R.readProj (stateZRealization P words Z) (Word.letter (none : PLetter L.period)) ≫ (ρ_ _).inv ≫
        (R.w (zWord none) ◁ qz i))
    (hcopy : ∀ i,
      qz i ≫ R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
          (zSub Z (recordZCodeOps P words Z cCopy cCounit).copyH) =
        (λ_ _).inv ≫ (qz i ⊗ₘ qz i) ≫ (R.e (zWord none) (zWord none)).inv)
    (hcounit : ∀ i,
      qz i ≫ R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
          (zSub Z (recordZCodeOps P words Z cCopy cCounit).counitH) = R.e₀.inv) :
    OpsLiteral ((recordZReading Z R).openedCodeFibre Pl (recordZPoints Z R qz hq orth sum) PP)
      (recordZCodeOps P words Z cCopy cCounit) := by
  refine (recordZReading Z R).opsLiteral_of_central Pl PP (recordZPoints Z R qz hq orth sum).sumCentral _
    (fun y => ?_) ?_ (fun i => ?_) (fun i => ?_)
  · have hc := (recordZPoints Z R qz hq orth sum).eq_sumHalf
      (((recordZReading Z R).e κ (.letter (some y))).inv ≫
        (recordZReading Z R).G ((recordZCodeOps P words Z cCopy cCounit).crossKYH y) ≫
          ((recordZReading Z R).e (.letter (some y)) κ).hom)
      (fun i => R.rangePoint_pass (stateZRealization P words Z) (stateZRealization_expands Z)
        (Y := .letter (some y)) (hq i) (zSub Z ((recordZCodeOps P words Z cCopy cCounit).crossKYH y)) (hKY y i))
    rw [OpenedPoints.sumCentral_half, ← hc]
    simp
  · have hc := (recordZPoints Z R qz hq orth sum).eq_sumHalf
      (((recordZReading Z R).e κ κ).inv ≫
        (recordZReading Z R).G (recordZCodeOps P words Z cCopy cCounit).crossKKH ≫
          ((recordZReading Z R).e κ κ).hom)
      (fun i => R.rangePoint_pass (stateZRealization P words Z) (stateZRealization_expands Z)
        (Y := .letter none) (hq i) (zSub Z (recordZCodeOps P words Z cCopy cCounit).crossKKH) (hKK i))
    rw [OpenedPoints.sumCentral_half, ← hc]
    simp
  · exact R.rangePoint_copy (stateZRealization P words Z) (stateZRealization_expands Z) (hq i) _ (hcopy i)
  · exact R.rangePoint_counit (stateZRealization P words Z) (stateZRealization_expands Z) (hq i) _ (hcounit i)

end Literal

end SymPlGH.Evaluation.Ordinary.Palette
