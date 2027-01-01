module

public import SymPlGH.Paper.Section15StepsLiftsLaws
public import SymPlGH.Paper.Section15StepsLiftsBalance

/-!
# Section 15.12, clause (CU) and step 15.p.9.cuts: the algebra `𝒞` of the cuts, and the finite test

At the matrices `M` of the shores, with a fine code datum `d` and lists of sorts `sort`, let the places be
given by central projections `p_c` (`pcOf c`) with the passages `FP c` of the fine classes through the padded
strings at each place. The objects of grade zero at the place `c` are `GradeZeroRange M d sort (pcOf c) (FP c)`
and their lifts are `Lifted X`.

* `ActsAlike B z`: the two actions of `z` on a bimodule wire agree, `l(z) = r(z)`.
* `actsAlike_of_isometry`: an isometric map of bimodules carries the agreement back to its source.
* `actsAlike_of_product`: for a central `z`, agreement on two bimodule wires gives agreement on their
  product over `𝒩`, `z` being moved across the balanced factors.
* `PrintedCuts`: **the algebra `𝒞`** of the definition of the cuts (Section 15.8): the central elements of `𝒩`
  whose two actions agree on the lift, at every place, of every object of grade zero.
* `IsTwoLetterPart`: the part of grade zero of the string `F_L F_L` or `F_R F_R`; `TwoLetterGenerated`: the
  juxtapositions of such parts.
* `printedCuts_of_twoLetterParts`: **the finite test** (clause (CU); step 15.p.9.cuts): a central element
  lies in `𝒞` as soon as its two actions agree on the lift, at every place, of the parts of grade zero of
  the two strings `F_L F_L` and `F_R F_R`. Its inputs are stated as hypotheses in the printed forms: lifts
  exist (Lemma 15.43), the rules (L2) for maps and for products (`rule_L2`, `rule_L2_product`), and the
  embedding of every object of grade zero, by an isometric map of `𝔉₀`, into a juxtaposition of the parts
  of grade zero of the two-letter strings (Lemma 15.44, proof of (iii), with the reduction of step
  15.p.9.cuts).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Agreement of the two actions -/

section Agree

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}
  {X X' X'' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']

/-- **The two actions of `z` agree** on a bimodule wire: `l(z) = r(z)`. -/
def ActsAlike (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X) (z : F.Tup sort → ℂ) : Prop :=
  B.l z = B.r z

/-- **An isometric map of bimodules carries the agreement back**: if `f^* f = 1`, `f` commutes with the two
actions and the actions of `z` agree on the target, they agree on the source. -/
theorem actsAlike_of_isometry {B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X}
    {B' : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X'} {f : Matrix X' X ℂ}
    (hf : ∀ η, f * B.l η = B'.l η * f ∧ f * B.r η = B'.r η * f) (hiso : fᴴ * f = 1) {z : F.Tup sort → ℂ}
    (h : ActsAlike B' z) : ActsAlike B z := by
  have e : f * B.l z = f * B.r z := by rw [(hf z).1, (hf z).2, h]
  unfold ActsAlike
  rw [← Matrix.one_mul (B.l z), ← Matrix.one_mul (B.r z), ← hiso, Matrix.mul_assoc, Matrix.mul_assoc, e]

/-- A central element commutes with every element under a right action. -/
theorem rightAct_comm_of_central (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X)
    {z : F.Tup sort → ℂ} (hz : ∀ η, F.frameProd sort z η = F.frameProd sort η z) (η : F.Tup sort → ℂ) :
    B.r z * B.r η = B.r η * B.r z := by
  rw [← B.isRightActionOf.mul, ← B.isRightActionOf.mul, hz]

/-- A central element commutes with every element under a left action. -/
theorem leftAct_comm_of_central (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X)
    {z : F.Tup sort → ℂ} (hz : ∀ η, F.frameProd sort z η = F.frameProd sort η z) (η : F.Tup sort → ℂ) :
    B.l z * B.l η = B.l η * B.l z := by
  rw [← B.isLeftActionOf.mul, ← B.isLeftActionOf.mul, hz]

/-- **Agreement passes to a product over `𝒩`**: let `U : X'' → X ⊗ X'` be an isometry onto the product over
`𝒩` (`U U^* = balanceWith r l`) carrying the left action of `X''` to that of `X` and the right action of
`X''` to that of `X'`. For a central `z` whose two actions agree on `X` and on `X'`, they agree on `X''`. -/
theorem actsAlike_of_product {B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X}
    {B' : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X'}
    {B'' : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X''} {U : Matrix (X × X') X'' ℂ}
    (hUU : Uᴴ * U = 1) (hUUs : U * Uᴴ = balanceWith sort B.r B'.l)
    (hl : ∀ η, U * B''.l η = (B.l η ⊗ₖ (1 : Matrix X' X' ℂ)) * U)
    (hr : ∀ η, U * B''.r η = ((1 : Matrix X X ℂ) ⊗ₖ B'.r η) * U) {z : F.Tup sort → ℂ}
    (hz : ∀ η, F.frameProd sort z η = F.frameProd sort η z) (h : ActsAlike B z) (h' : ActsAlike B' z) :
    ActsAlike B'' z := by
  have hB : balanceWith sort B.r B'.l * U = U := by
    rw [← hUUs, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have e : U * B''.l z = U * B''.r z := by
    rw [hl, hr, h, ← hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      balanceWith_commute_left (fun η => rightAct_comm_of_central B hz η),
      balanceWith_balance B.isRightActionOf B'.isLeftActionOf,
      ← balanceWith_commute_right (fun η => leftAct_comm_of_central B' hz η), h']
  unfold ActsAlike
  rw [← Matrix.one_mul (B''.l z), ← Matrix.one_mul (B''.r z), ← hUU, Matrix.mul_assoc, Matrix.mul_assoc, e]

end Agree

/-! ### The algebra `𝒞` and the finite test -/

section Cuts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

section OnePlace

variable {M d sort} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The identity of an object of grade zero is a map of `𝔉₀`.** -/
theorem f0Map_one (X : GradeZeroRange M d sort pc FP) : F0Map X X 1 :=
  ⟨1, FineMap.id _, by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.mul_one, X.iso]⟩

/-- **The identity lifts to the identity.** -/
theorem isLiftOf_one {X : GradeZeroRange M d sort pc FP} (Y : Lifted X) : IsLiftOf Y Y 1 1 := by
  refine ⟨fun η => ⟨by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.one_mul, Matrix.mul_one]⟩, ?_, ?_⟩ <;>
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- **Lifts compose**: the composite of lifts is a lift of the composite. -/
theorem isLiftOf_comp {X X' X'' : GradeZeroRange M d sort pc FP} {Y : Lifted X} {Y' : Lifted X'}
    {Y'' : Lifted X''} {f : Matrix X'.Xo X.Xo ℂ} {g : Matrix X''.Xo X'.Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    {gl : Matrix Y''.Λ.L Y'.Λ.L ℂ} (hf : IsLiftOf Y Y' f fl) (hg : IsLiftOf Y' Y'' g gl) :
    IsLiftOf Y Y'' (g * f) (gl * fl) := by
  refine ⟨fun η => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.mul_assoc, (hf.1 η).1, ← Matrix.mul_assoc, (hg.1 η).1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, (hf.1 η).2, ← Matrix.mul_assoc, (hg.1 η).2, Matrix.mul_assoc]
  · have e1 : (g * f) ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) =
        (g ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
          (f ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have e2 : (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (gl * fl) =
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ gl) *
          ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ fl) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [e1, e2, ← Matrix.mul_assoc, hg.2.1, Matrix.mul_assoc, hf.2.1, Matrix.mul_assoc]
  · rw [← Matrix.mul_one (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ), Matrix.mul_kronecker_mul,
      Matrix.mul_one, ← Matrix.mul_assoc, hg.2.2, Matrix.mul_assoc, hf.2.2, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **The lift of an isometric map of `𝔉₀` is an isometry** (L2): the adjoint of the lift is the lift of the
adjoint, the composite is a lift of `f^* f = 1`, and the lift of the identity is unique. -/
theorem lift_isometry {X X' : GradeZeroRange M d sort pc FP} {Y : Lifted X} {Y' : Lifted X'}
    (hL2 : rule_L2 Y Y') (hL2s : rule_L2 Y Y) {f : Matrix X'.Xo X.Xo ℂ} (hf : F0Map X X' f) (hiso : fᴴ * f = 1)
    {fl : Matrix Y'.Λ.L Y.Λ.L ℂ} (hfl : IsLiftOf Y Y' f fl) : flᴴ * fl = 1 := by
  have h1 : IsLiftOf Y Y (fᴴ * f) (flᴴ * fl) := isLiftOf_comp hfl (hL2.2.1 f fl hf hfl)
  rw [hiso] at h1
  obtain ⟨u, -, hu⟩ := hL2s.1 1 (f0Map_one X)
  exact (hu _ h1).trans (hu _ (isLiftOf_one Y)).symm

/-- **The part of grade zero of a two-letter string of one side**, `(F_L F_L)₀` or `(F_R F_R)₀`. -/
def IsTwoLetterPart (X : GradeZeroRange M d sort pc FP) : Prop :=
  ∃ b : Bool, X.word = [(b, false), (b, false)] ∧ X.incl * X.inclᴴ = X.part.P

/-- **The juxtapositions of the parts of grade zero of the two-letter strings.** -/
inductive TwoLetterGenerated : GradeZeroRange M d sort pc FP → Prop
  | two {X : GradeZeroRange M d sort pc FP} : IsTwoLetterPart X → TwoLetterGenerated X
  | juxt {X X' X'' : GradeZeroRange M d sort pc FP} (j : Matrix (X.Xo × X'.Xo) X''.Xo ℂ) :
      IsJuxt X X' X'' j → TwoLetterGenerated X → TwoLetterGenerated X' → TwoLetterGenerated X''

/-- **Agreement on the generated objects**: a central element whose two actions agree on the lifts of the
parts of grade zero of the two-letter strings agrees on the lift of every juxtaposition of them (L2). -/
theorem actsAlike_of_generated (hex : ∀ X : GradeZeroRange M d sort pc FP, Nonempty (Lifted X))
    (hprod : ∀ (X X' X'' : GradeZeroRange M d sort pc FP) (Y : Lifted X) (Y' : Lifted X') (Y'' : Lifted X''),
      rule_L2_product Y Y' Y'')
    {z : G → ℂ} (hz : ListCentral M sort z)
    (h2 : ∀ X : GradeZeroRange M d sort pc FP, IsTwoLetterPart X → ∀ Y : Lifted X, ActsAlike Y.Λ.bim z) :
    ∀ Z : GradeZeroRange M d sort pc FP, TwoLetterGenerated Z → ∀ Y : Lifted Z, ActsAlike Y.Λ.bim z := by
  intro Z hZ
  induction hZ with
  | two h => exact h2 _ h
  | @juxt X X' X'' j hj _ _ ih ih' =>
    intro Y''
    obtain ⟨Y⟩ := hex X
    obtain ⟨Y'⟩ := hex X'
    obtain ⟨U, hUU, hUUs, hl, hr, -⟩ := hprod X X' X'' Y Y' Y'' j hj
    exact actsAlike_of_product hUU hUUs hl hr hz (ih Y) (ih' Y')

end OnePlace

variable {ι : Type} (pcOf : ι → CodeFamily.Tup (shoreFamily M) sort → ℂ)
  (FP : ∀ (c : ι) (T : List Bool), FinePasses (shoreKindCharts M) sort (shoreFineWires M d) (pcOf c) (padded T))

/-- **The algebra `𝒞` of the cuts** (Section 15.8, the definition of the cuts; clause (CU)): the central
elements of `𝒩` whose two actions agree on the lift, at every place, of every object of grade zero. A cut
under a minimal realisable central projection is a minimal projection of `𝒞` below it. -/
def PrintedCuts (z : G → ℂ) : Prop :=
  ListCentral M sort z ∧ ∀ (c : ι) (X : GradeZeroRange M d sort (pcOf c) (FP c)) (Y : Lifted X),
    ActsAlike Y.Λ.bim z

/-- **The finite test** (clause (CU); step 15.p.9.cuts): a central element of `𝒩` lies in `𝒞` as soon as its
two actions agree on the lift, at every place, of the parts of grade zero of the two strings `F_L F_L` and
`F_R F_R`. The inputs: lifts exist at every place (Lemma 15.43); the rules (L2) for maps and for products;
every object of grade zero is carried into a juxtaposition of the parts of grade zero of the two-letter
strings by an isometric map of `𝔉₀` (Lemma 15.44, proof of (iii), and step 15.p.9.cuts). -/
theorem printedCuts_of_twoLetterParts
    (hex : ∀ (c : ι) (X : GradeZeroRange M d sort (pcOf c) (FP c)), Nonempty (Lifted X))
    (hL2 : ∀ (c : ι) (X X' : GradeZeroRange M d sort (pcOf c) (FP c)) (Y : Lifted X) (Y' : Lifted X'),
      rule_L2 Y Y')
    (hprod : ∀ (c : ι) (X X' X'' : GradeZeroRange M d sort (pcOf c) (FP c)) (Y : Lifted X) (Y' : Lifted X')
      (Y'' : Lifted X''), rule_L2_product Y Y' Y'')
    (hemb : ∀ (c : ι) (X : GradeZeroRange M d sort (pcOf c) (FP c)),
      ∃ Z : GradeZeroRange M d sort (pcOf c) (FP c), TwoLetterGenerated Z ∧
        ∃ f : Matrix Z.Xo X.Xo ℂ, F0Map X Z f ∧ fᴴ * f = 1)
    {z : G → ℂ} (hz : ListCentral M sort z)
    (h2 : ∀ (c : ι) (X : GradeZeroRange M d sort (pcOf c) (FP c)), IsTwoLetterPart X →
      ∀ Y : Lifted X, ActsAlike Y.Λ.bim z) :
    PrintedCuts M d sort pcOf FP z := by
  refine ⟨hz, fun c X Y => ?_⟩
  obtain ⟨Z, hZ, f, hf, hiso⟩ := hemb c X
  obtain ⟨YZ⟩ := hex c Z
  obtain ⟨fl, hfl, -⟩ := (hL2 c X Z Y YZ).1 f hf
  have hfl1 := lift_isometry (hL2 c X Z Y YZ) (hL2 c X X Y Y) hf hiso hfl
  exact actsAlike_of_isometry hfl.1 hfl1
    (actsAlike_of_generated (hex c) (hprod c) hz (h2 c) Z hZ YZ)

end Cuts

end SymPlGH.Paper.Section15Steps
