module

public import SymPlGH.Decision.Compile.Bal.OrdPal.AggDetector
public import SymPlGH.Decision.Compile.Bal.OrdPal.FrameLeaves
public import SymPlGH.Decision.Spaces.Pair.ColumnTable

/-!
# The line data of the ordinary table on the scalar line

Section 43 (the expressions of the existence lemma: leaves, joins and bends on lines; in the scalar initial
opening all row expressions are actual states on `A` words up to scale, since joins are
tensor products and the last row inserts a state between the outputs of a coordinate cup).

* **The line data** (`leafLineData`): on the scalar line (the balanced word category over the complex numbers with the
  one letter `A`), one line, the unit; words in `A`; the leaves the unit state and the palette states below a bound;
  the join of two states their tensor product after the left unitor (`lineJoin`); the bend of a state its insertion
  between the outputs of a cup after the right unitor (`lineBend`).
* **The bridge to leaf expressions** (`toLeaf`): every expression of the line is a leaf expression on the same word
  (`wd_toLeaf`) whose value is the flat reading of the expression (`sflat_ev_heq`), so its flat value in the row-major
  numbers of the letter is the literal value of the leaf expression (`matE_lineEval`, from `matE_leafEval`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat OrderedCoordinateMatrix SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run
open scoped Kronecker

/-! ### The line data of the ordinary table -/

section Line

variable (n : ℕ)

/-- The alphabet of the scalar line: one letter of dimension `n`, no specified maps. -/
abbrev scalarAlphabet : Alphabet Unit where
  dim _ := n
  Gen _ _ := Empty
  read g := g.elim

variable {n} (N : ℕ) (pw : ℕ → Word Unit) (pv : ∀ k, Word.Mat (scalarAlphabet n).dim .empty (pw k))
  (cup : Word.Mat (scalarAlphabet n).dim .empty (.tensor (.letter ()) (.letter ())))

/-- The leaf expressions of the line: the unit and the palette entries below `N`. -/
def lineLeaf (i : Fin (N + 1)) : LeafExpr := if (i : ℕ) = 0 then .unit else .pal ((i : ℕ) - 1)

/-- The join of two states of the scalar line. -/
def lineJoin {a b : Word Unit} (u : 𝟙_ (BalObj (scalarLetter n)) ⟶ ⟨a⟩) (u' : 𝟙_ (BalObj (scalarLetter n)) ⟶ ⟨b⟩) :
    𝟙_ (BalObj (scalarLetter n)) ⟶ ⟨.tensor a b⟩ :=
  (λ_ (𝟙_ (BalObj (scalarLetter n)))).inv ≫ (u ⊗ₘ u')

/-- The bend of a state of the scalar line: the state inserted between the outputs of the cup. -/
def lineBend {a : Word Unit} (u : 𝟙_ (BalObj (scalarLetter n)) ⟶ ⟨a⟩) :
    𝟙_ (BalObj (scalarLetter n)) ⟶ ⟨.tensor (.tensor (.letter ()) a) (.letter ())⟩ :=
  ofSflat cup ≫ (ρ_ (⟨.letter ()⟩ : BalObj (scalarLetter n))).inv ▷ (⟨.letter ()⟩ : BalObj (scalarLetter n)) ≫
    ((⟨.letter ()⟩ : BalObj (scalarLetter n)) ◁ u) ▷ (⟨.letter ()⟩ : BalObj (scalarLetter n))

/-- **The line data of the ordinary table** (for Theorem 43.9) on the scalar line: one line, the unit; words in `A`; the
leaves the unit state and the palette states; joins the tensor product; bends the insertion between the outputs of the
cup. -/
def leafLineData : LineData (BalObj (scalarLetter n)) where
  Gl := Unit
  Lo _ := 𝟙_ _
  W := Word Unit
  ob w := ⟨w⟩
  m := N + 1
  Y := Unit
  ll _ := ()
  lw i := (lineLeaf N i).word pw
  lst i := ofSflat ((lineLeaf N i).eval pw pv cup)
  jl _ _ := ()
  jw a b := .tensor a b
  jst u u' := lineJoin u u'
  bw _ a := .tensor (.tensor (.letter ()) a) (.letter ())
  bst _ _ _ u := lineBend cup u

/-- The leaf expression of an expression of the line. -/
def toLeaf : ∀ {g : Unit}, LineExpr (leafLineData N pw pv cup) g → LeafExpr
  | _, .leaf i => lineLeaf N i
  | _, .join a b => .join (toLeaf a) (toLeaf b)
  | _, .bend _ a => .bend (toLeaf a)

/-- The word of a line expression is the word of its leaf form. -/
theorem wd_toLeaf : ∀ {g : Unit} (e : LineExpr (leafLineData N pw pv cup) g),
    e.wd = (toLeaf N pw pv cup e).word pw
  | _, .leaf _ => rfl
  | _, .join a b => congrArg₂ Word.tensor (wd_toLeaf a) (wd_toLeaf b)
  | _, .bend _ a => congrArg (fun w => Word.tensor (.tensor (.letter ()) w) (.letter ())) (wd_toLeaf a)

/-- The flat matrix of a line join is the Kronecker product of the two flat matrices followed by
    the unit identification. -/
theorem sflat_lineJoin {a b : Word Unit} (u : 𝟙_ (BalObj (scalarLetter n)) ⟶ ⟨a⟩)
    (u' : 𝟙_ (BalObj (scalarLetter n)) ⟶ ⟨b⟩) :
    sflat (lineJoin u u') = (sflat u ⊗ₖ sflat u') * (ofEquiv (Equiv.uniqueProd Unit Unit))ᴴ := by
  rw [lineJoin, sflat_comp, sflat_tensor, sflat_leftUnitor_inv]
  rfl

/-- The flat matrix of a line bend is the identity tensor the flat matrix tensor the identity,
    applied after the cup. -/
theorem sflat_lineBend {a : Word Unit} (u : 𝟙_ (BalObj (scalarLetter n)) ⟶ ⟨a⟩) :
    sflat (lineBend cup u) = (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sflat u) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (((ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * cup) := by
  rw [lineBend, sflat_comp, sflat_comp, sflat_whiskerRight, sflat_whiskerRight, sflat_whiskerLeft,
    sflat_rightUnitor_inv, sflat_ofSflat]
  exact Matrix.mul_assoc _ _ _

/-- A join of states on equal words is the join of the carried states. -/
theorem join_heq {W₁ W₁' W₂ W₂' : Word Unit} (h₁ : W₁ = W₁') (h₂ : W₂ = W₂')
    {M₁ : Word.Mat (scalarAlphabet n).dim .empty W₁} {M₁' : Word.Mat (scalarAlphabet n).dim .empty W₁'}
    {M₂ : Word.Mat (scalarAlphabet n).dim .empty W₂} {M₂' : Word.Mat (scalarAlphabet n).dim .empty W₂'}
    (e₁ : HEq M₁ M₁') (e₂ : HEq M₂ M₂') :
    HEq ((M₁ ⊗ₖ M₂) * (ofEquiv (Equiv.uniqueProd Unit Unit))ᴴ)
      ((M₁' ⊗ₖ M₂') * (ofEquiv (Equiv.uniqueProd Unit Unit))ᴴ) := by
  subst h₁ h₂
  rw [eq_of_heq e₁, eq_of_heq e₂]

/-- A bend of a state on equal words is the bend of the carried state. -/
theorem bend_heq {W W' : Word Unit} (h : W = W') {M : Word.Mat (scalarAlphabet n).dim .empty W}
    {M' : Word.Mat (scalarAlphabet n).dim .empty W'} (e : HEq M M') :
    HEq ((((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ M) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (((ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * cup))
      ((((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ M') ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (((ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * cup)) := by
  subst h
  rw [eq_of_heq e]

/-- **The flat reading of an expression of the line is the value of its leaf expression.** -/
theorem sflat_ev_heq : ∀ {g : Unit} (e : LineExpr (leafLineData N pw pv cup) g),
    HEq (sflat e.ev) ((toLeaf N pw pv cup e).eval pw pv cup)
  | _, .leaf i => heq_of_eq (sflat_ofSflat _)
  | _, .join a b => by
    have h := join_heq (wd_toLeaf N pw pv cup a) (wd_toLeaf N pw pv cup b) (sflat_ev_heq a) (sflat_ev_heq b)
    exact (heq_of_eq (sflat_lineJoin a.ev b.ev)).trans h
  | _, .bend _ a => by
    have h := bend_heq cup (wd_toLeaf N pw pv cup a) (sflat_ev_heq a)
    exact (heq_of_eq (sflat_lineBend cup a.ev)).trans h

/-- Flat matrices of states on equal words with heterogeneously equal entries are equal. -/
theorem matE_heq {qA : ℕ} (ev : Fin ((scalarAlphabet n).dim ()) ≃ Fin qA) {W W' : Word Unit} (h : W = W')
    {M : Word.Mat (scalarAlphabet n).dim .empty W} {M' : Word.Mat (scalarAlphabet n).dim .empty W'} (e : HEq M M') :
    matE (treeNum ev W) finOneEquiv.symm M = matE (treeNum ev W') finOneEquiv.symm M' := by
  subst h
  rw [eq_of_heq e]

/-- The word of a line expression has the length of the word of its leaf form. -/
theorem wlen_wd_toLeaf {g : Unit} (e : LineExpr (leafLineData N pw pv cup) g) :
    wlen e.wd = wlen ((toLeaf N pw pv cup e).word pw) :=
  congrArg wlen (wd_toLeaf N pw pv cup e)

variable (c : SheetCode) (Lv : List ℝ) (J : FM)

/-- **The flat value of an expression of the line is the literal value of its leaf expression** (`matE_leafEval`),
when the palette states and the cup have the literal values of the palette in the row-major numbers of the letter. -/
theorem matE_lineEvalAt (ev : Fin ((scalarAlphabet n).dim ()) ≃ Fin (qOfAt pf c))
    (hpv : ∀ k, matE (treeNum ev (pw k)) finOneEquiv.symm (pv k) = leafPrimAt pf c Lv J k)
    (hcup : matE (treeNum ev (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12)
    {g : Unit} (e : LineExpr (leafLineData N pw pv cup) g) :
    matE (treeNum ev e.wd) finOneEquiv.symm (sflat e.ev) = ordLeafValAt pf c Lv J pw (toLeaf N pw pv cup e) :=
  (matE_heq ev (wd_toLeaf N pw pv cup e) (sflat_ev_heq N pw pv cup e)).trans
    (matE_leafEvalAt pf c Lv J pw ev hpv hcup (toLeaf N pw pv cup e))

end Line

end SymPlGH.Decision.Compile.Bal.OrdPal
