module

public import SymPlGH.Decision.Compile.Bal.OddPal.TypedTwoPort
public import SymPlGH.Evaluation.Odd.BankTypedSpan
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Decision.Diagram.ColStar

/-!
# The native decoding of the odd branch from the fibres of the record

Section 44 (the test only at `V_{L,0} V_{L,0}`, both letters pulled back before the scalar
test; each column is a restricted actual map up to scale evaluated at the unit of its line, and the unit and
its adjoint, the free presentations and the decoding are native on the ambient legs), Theorem 15.22
(an actual tensor is a member up to a nonzero scalar; the diagrams are words in a fixed finite list of tensors),
Lemma 15.17 (the fibre `ω` is a functor).

The odd realization reads the maps of the realized category as fibres of actual maps of the record at the reading
member (`OddFibreChart`): the reading of a map from the word of a leaf to the tested word is the flat fibre of an
actual map between their piece words and commutes with the flat actions of the reference basis on the first letters
(`lactW`); every leaf column is a combination of these actions applied to the flat fibre of an actual state of the
piece word of the leaf (the leaf field); and at the tested word `V_ℓ V_ℓ'`, the realized word of a word `Y` of an
alphabet placed on the typed palette, the flat fibre of every diagram state is the encoding `J` applied to the
row-major chart of a generated state of `Y`.

Then the fibre of every actual state of the tested word is `J` applied to a typed state of the generated span of the
typed alphabet (`exists_typed_fibre`): the actual states are spanned by the diagrams (`VerComp.diagrams_span`), the
fibre is linear, and the chart of a generated state of `Y` is a generated typed state when the specified maps of the
alphabet are bank members at the charts (`BankLetters.chart_mul_mem_typed`, from `BankLetters.realizes_of_bank`).
The actions of the reference basis pass across the reading of the map, the fibre is a functor
(`VerComp.omega_comp`), and the decoding slot reads the action `j` on the encoding as the scalar `τ j`: so the decoded
value of every leaf is the flat matrix of a typed state (`typedDecoded_of_chart`), and the native decoding of the odd
branch follows (`oddNativeDec_of_fibreChart`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Replica SymPlGH.Decision.ReplicaDatum SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open SymPlGH.TwoSorted (Presentation ResiduePalette FramedProductData)
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **A typed state on a word equal to `V_ℓ V_ℓ'`** is a typed state on `V_ℓ V_ℓ'` with the same flat matrix. -/
theorem exists_typed_of_eq {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
    {ℓ ℓ' : Letter R} {Z : Word (Letter R)} (hZ : Z = .tensor (.letter ℓ) (.letter ℓ'))
    {ψ : Mat (fun _ => q) .empty Z} (hψ : ψ ∈ (typedAlphabet R emb).homSpan .empty Z) :
    ∃ ψ' ∈ (typedAlphabet R emb).homSpan .empty (.tensor (.letter ℓ) (.letter ℓ')), matFM ψ' = matFM ψ := by
  subst hZ
  exact ⟨ψ, hψ, rfl⟩

/-! ### Flat matrices -/

/-- The flat product is additive in its second factor over finite sums. -/
theorem fmul_sum_right (r n c : ℕ) (A : FM) {ι : Type*} (t : Finset ι) (B : ι → FM) :
    fmul r n c A (∑ j ∈ t, B j) = ∑ j ∈ t, fmul r n c A (B j) :=
  SymPlGH.Decision.Diagram.fmul_sum_right r n c A t B

/-- **The flat action of the reference basis on the first letter of a word**: at a word `c :: l`, the action slot of
the letter `c` at the basis element `j`, with the identity on `l`. -/
def lactW (s : Shape) (A : ℕ → FM) : List ℕ → ℕ → FM
  | [], _ => fid 1
  | c :: l, j => fkron (s.cdim c) (s.cdim c) (s.csz l) (s.csz l) (s.mat A (s.actLIdx c j)) (fid (s.csz l))

section Fibres

open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D' : Bool → C) {z : C} (hz : 𝟙 z = 0)

variable {Lf : ExactFieldPresentation} {Rd : RecordDatum Lf} {laws : Rd.Laws} {S : VerLetters Rd laws}
  {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {Λ : Type} {Al : Alphabet Λ}

/-- **The odd realization at the leaves and at the tested word** (Section 44; Lemma 15.17 and Theorem 15.22), at the
reading member `base` of a family of verification components: the flat reading of the fibres, multiplicative; the
readings of the maps from the word of a leaf to the tested word as flat fibres of actual maps between their piece
words, commuting with the flat actions of the reference basis on the first letters; every leaf column a combination of
these actions applied to the flat fibre of an actual state of the piece word of the leaf (the leaf field); the tested
word `V_ℓ V_ℓ'` the realized word of the word `Y` of the alphabet `Al` placed by `Bk`; and the flat fibre of every
diagram state of the tested word the encoding `J` applied to the row-major chart of a generated state of `Y`. -/
structure OddFibreChart (Fam : VerFamily S) (base : Fam.ι) (D : FramedProductData P₀ R₀)
    (Bk : BankLetters Al D.residuePalette) (Y : Word Λ) (ℓ ℓ' : Letter D.residuePalette) (J : FM) (s : Shape)
    (A : ℕ → FM) (lay : RowsLayout) where
  /-- The piece word of the word of a leaf. -/
  leafWord : ℕ × ℕ × List ℕ → List (Fin S.pieces)
  /-- The piece word of the tested word. -/
  testedWord : List (Fin S.pieces)
  /-- The number of flat coordinates of the fibres at a piece word. -/
  size : List (Fin S.pieces) → ℕ
  /-- The flat reading of the fibres. -/
  flat : ∀ U W : List (Fin S.pieces), SiteMatrix ℂ (pieceSites S.spin S.parity) U W →ₗ[ℂ] FM
  /-- The flat reading of a product of fibres is the product of the flat readings. -/
  flat_mul : ∀ (U V W : List (Fin S.pieces)) (g : SiteMatrix ℂ (pieceSites S.spin S.parity) V W)
    (f : SiteMatrix ℂ (pieceSites S.spin S.parity) U V),
    flat U W (g * f) = fmul (size W) (size V) (size U) (flat V W g) (flat U V f)
  size_empty : size [] = 1
  size_tested : s.csz (s.gl' (s.canonG lay.2.2.1)) = size testedWord
  size_leaf : ∀ y ∈ lay.2.1, s.csz (s.gl' (s.canonG y.2.2)) = size (leafWord y)
  /-- The readings of the maps from the word of a leaf to the tested word are flat fibres of actual maps. -/
  corner : ∀ y ∈ lay.2.1, ∀ M, CornerRd G R D' hz (s.gl' (s.canonG y.2.2)) (s.gl' (s.canonG lay.2.2.1)) M →
    ∃ f ∈ (Fam.F base).actual (leafWord y) testedWord,
      M = flat (leafWord y) testedWord ((Fam.F base).omega _ _ (cplx f))
  /-- The readings of the maps commute with the flat actions of the reference basis on the first letters. -/
  lact_comm : ∀ y ∈ lay.2.1, ∀ M, CornerRd G R D' hz (s.gl' (s.canonG y.2.2)) (s.gl' (s.canonG lay.2.2.1)) M →
    ∀ j < s.kdim, fmul (s.csz (s.gl' (s.canonG lay.2.2.1))) (s.csz (s.gl' (s.canonG y.2.2)))
        (s.csz (s.gl' (s.canonG y.2.2))) M (lactW s A (s.gl' (s.canonG y.2.2)) j) =
      fmul (s.csz (s.gl' (s.canonG lay.2.2.1))) (s.csz (s.gl' (s.canonG lay.2.2.1)))
        (s.csz (s.gl' (s.canonG y.2.2))) (lactW s A (s.gl' (s.canonG lay.2.2.1)) j) M
  /-- **The leaf field**: every leaf column is a combination of the flat actions of the reference basis applied to
  the flat fibre of an actual state of the piece word of the leaf. -/
  leaf : ∀ y ∈ lay.2.1, ∃ (a : ℕ → ℂ) (u : Rd.OMap (Rd.jflat S.base []) (Rd.jflat S.base (leafWord y))),
    u ∈ (Fam.F base).actual [] (leafWord y) ∧
    s.mat A y.2.1 = ∑ j ∈ Finset.range s.kdim, a j • fmul (s.csz (s.gl' (s.canonG y.2.2)))
      (s.csz (s.gl' (s.canonG y.2.2))) 1 (lactW s A (s.gl' (s.canonG y.2.2)) j)
      (flat [] (leafWord y) ((Fam.F base).omega [] (leafWord y) (cplx u)))
  /-- The tested word is the realized word `V_ℓ V_ℓ'` of `Y`. -/
  word : Bk.realization.realize Y = .tensor (.letter ℓ) (.letter ℓ')
  /-- **The chart of the tested word**: the flat fibre of every diagram state of the tested word is `J` applied to the
  row-major chart of a generated state of `Y`. -/
  chart : ∀ e ∈ (Fam.F base).diagrams [] testedWord, ∃ φ ∈ Al.homSpan .empty Y,
    flat [] testedWord ((Fam.F base).omega [] testedWord (cplx e)) =
      fmul (size testedWord) (q * q) 1 J
        (matFM (dim := fun _ => q) (X := .empty) (Y := Bk.realization.realize Y) (Bk.realization.chart Y * φ))

variable {G R D' hz}

end Fibres

end SymPlGH.Decision.Compile.Bal.OddPal
