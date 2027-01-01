module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TableTransfer

@[expose] public section

attribute [local simp] Function.swap

/-!
# Readings of points, loops, positions and cups on transferred tables

See Lemma 17.26. On the tables of the word gauge of a regular fibre and on transferred tables with the same Gram
values, with jointly polynomial opened points of the code letter: the opened points of words (`jvec_ptW`), the
readings of algebraic maps of code legs (`jnum_rval`), the cup vectors and the weights of an algebraic cup
(`jvec_cupVecL`, `jnum_loopWeight`), the operators at the positions of words (`jmat_shapeAt`), the components of an
algebraic cup (`jmat_cupComp`), the identification of a one-letter word with its letter (`jmat_oneIso`) and the blocks
of algebraic cups and caps of letters (`jmat_cupKB`, `jnum_capKB`) are jointly polynomial.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Odd.Record.AlgebraicReading
open scoped Matrix Kronecker

section Cups

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (R₀ : RegularFibre F Lab) (B : FiniteGens F) {σ : Type} (za : σ → ℂ)
  (t : TabVar (R₀.gauge R₀.wordGauge) B → ℂ) (wa : σ → ℂ) (ht : SameGram (R₀.gauge R₀.wordGauge) B t)

/-- **The components of an algebraic cup at the two points are jointly polynomial.** -/
theorem jmat_cupComp {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (hω : ∀ i j, IsAlgebraic ℚ (ω.1 i j))
    (l m : Lab) :
    JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa)
      (cupComp (R₀.gauge R₀.wordGauge) ω l m) (cupComp (tableFibre (R₀.gauge R₀.wordGauge) B t ht) ω l m) :=
  JMat.of fun i j => ((jmat_J R₀ B za t wa ht X Y l l).conjTranspose.mulVec
    ((jmat_map R₀ B za t wa ht ω hω l l).mulVec (JVec.single _))).entry ⟨m, (i, j)⟩

end Cups

namespace TypedRecord

namespace CodeLegs

variable {ι : Type} {F : Alphabet (Option ι)} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (R₀ : RegularFibre F Lab) (B : FiniteGens F) {σ : Type} (za : σ → ℂ)
  (t : TabVar (R₀.gauge R₀.wordGauge) B → ℂ) (wa : σ → ℂ) (ht : SameGram (R₀.gauge R₀.wordGauge) B t)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {line' neutral' evenSort' : Option ι → Prop} {reader' : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (P₁ : PlainPalette (R₀.gauge R₀.wordGauge) line neutral evenSort reader)
  (P₂ : PlainPalette (tableFibre (R₀.gauge R₀.wordGauge) B t ht) line' neutral' evenSort' reader')
  {D : ℕ} {C₁ : CodeFibre P₁.fibre D} {C₂ : CodeFibre P₂.fibre D}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {R₀ B za t wa ht P₁ P₂} in
/-- **The opened points of a word at the two points are jointly polynomial.** -/
theorem jvec_ptW (hpv : ∀ (a : Lab) (i : Fin D),
      JVec (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (C₁.pv a i) (C₂.pv a i)) :
    ∀ (W : Word (Option ι)) (x : Lab) (i : PIdx D W),
      JVec (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (ptW C₁ W x i) (ptW C₂ W x i)
  | .empty, _, _ => JVec.single _
  | .letter none, x, i => hpv x i
  | .letter (some _), _, _ => JVec.const fun _ => isAlgebraic_zero
  | .tensor X Y, x, i => (jmat_J R₀ B za t wa ht X Y x x).mulVec
      (JVec.relTensor x (jvec_ptW hpv X x i.1) (jvec_ptW hpv Y x i.2))

variable {R₀ B za t wa ht P₁ P₂} in
/-- **The readings of an algebraic map of code legs at the two points are jointly polynomial.** -/
theorem jnum_rval (hpv : ∀ (a : Lab) (i : Fin D),
      JVec (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (C₁.pv a i) (C₂.pv a i))
    (x : Lab) {X : Word (Option ι)} (M : Mat F.dim X .empty) (hM : M ∈ F.homSpan X .empty)
    (hMalg : ∀ i j, IsAlgebraic ℚ (M i j)) (p : PIdx D X) :
    JNum (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (rval C₁ x M hM p)
      (rval C₂ x M hM p) :=
  (((jmat_map R₀ B za t wa ht ⟨M, hM⟩ hMalg x x).mulVec (jvec_ptW hpv X x p)).entry
    ((R₀.gauge R₀.wordGauge).unitPt x)).star

/-- **The cup vectors of an algebraic cup at the two points are jointly polynomial.** -/
theorem jvec_cupVecL {Ab A : Word (Option ι)} (ω : Mat F.dim .empty (.tensor Ab A)) (hω : ω ∈ F.homSpan _ _)
    (hωalg : ∀ i j, IsAlgebraic ℚ (ω i j)) (x : Lab) :
    JVec (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (cupVecL P₁.fibre ω hω x)
      (cupVecL P₂.fibre ω hω x) :=
  (jmat_J R₀ B za t wa ht Ab A x x).conjTranspose.mulVec
    ((jmat_map R₀ B za t wa ht ⟨ω, hω⟩ hωalg x x).mulVec (JVec.single _))

/-- **The weights of the inner labels of an algebraic cup at the two points are jointly polynomial.** -/
theorem jnum_loopWeight {Ab A : Word (Option ι)} (ω : Mat F.dim .empty (.tensor Ab A)) (hω : ω ∈ F.homSpan _ _)
    (hωalg : ∀ i j, IsAlgebraic ℚ (ω i j)) (x b : Lab) :
    JNum (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (loopWeight P₁.fibre ω hω x b)
      (loopWeight P₂.fibre ω hω x b) :=
  JNum.sum _ fun q _ => ((jvec_cupVecL R₀ B za t wa ht P₁ P₂ ω hω hωalg x).entry ⟨b, q⟩).star.mul
    ((jvec_cupVecL R₀ B za t wa ht P₁ P₂ ω hω hωalg x).entry ⟨b, q⟩)

end CodeLegs

section Shapes

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (R₀ : RegularFibre F Lab) (B : FiniteGens F) {σ : Type} (za : σ → ℂ)
  (t : TabVar (R₀.gauge R₀.wordGauge) B → ℂ) (wa : σ → ℂ) (ht : SameGram (R₀.gauge R₀.wordGauge) B t)
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {line' neutral' evenSort' : L → Prop} {reader' : ∀ W : Word L, Set (Mat F.dim W W)}
  (P₁ : PlainPalette (R₀.gauge R₀.wordGauge) line neutral evenSort reader)
  (P₂ : PlainPalette (tableFibre (R₀.gauge R₀.wordGauge) B t ht) line' neutral' evenSort' reader')

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Relative Kronecker products of jointly polynomial blocks are jointly polynomial.** -/
theorem jmat_relKron {X Y X' Y' : Word L}
    {A₁ : ∀ a b, Matrix ((R₀.gauge R₀.wordGauge).Idx X' a b) ((R₀.gauge R₀.wordGauge).Idx X a b) ℂ}
    {A₂ : ∀ a b, Matrix ((R₀.gauge R₀.wordGauge).Idx X' a b) ((R₀.gauge R₀.wordGauge).Idx X a b) ℂ}
    {B₁ : ∀ a b, Matrix ((R₀.gauge R₀.wordGauge).Idx Y' a b) ((R₀.gauge R₀.wordGauge).Idx Y a b) ℂ}
    {B₂ : ∀ a b, Matrix ((R₀.gauge R₀.wordGauge).Idx Y' a b) ((R₀.gauge R₀.wordGauge).Idx Y a b) ℂ}
    (hA : ∀ a b, JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (A₁ a b) (A₂ a b))
    (hB : ∀ a b, JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (B₁ a b) (B₂ a b))
    (a c : Lab) :
    JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (relKron P₁.fibre A₁ B₁ a c)
      (relKron P₂.fibre A₂ B₂ a c) :=
  JMat.blockDiagonal' fun b => (hA a b).kron (hB b c)

/-- **The operators at the positions of a word with jointly polynomial blocks are jointly polynomial.** -/
theorem jmat_shapeAt {n : ℕ} (τ : Fin n → L)
    (H₁ H₂ : ∀ x : Fin n, ∀ a b : Lab,
      Matrix ((R₀.gauge R₀.wordGauge).Idx (.letter (τ x)) a b) ((R₀.gauge R₀.wordGauge).Idx (.letter (τ x)) a b) ℂ)
    (hH : ∀ x a b, JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (H₁ x a b) (H₂ x a b)) :
    ∀ (u : List (Fin n)) (m : ℕ) (a c : Lab),
      JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (shapeAt P₁.fibre τ H₁ u m a c)
        (shapeAt P₂.fibre τ H₂ u m a c)
  | [], _, _, _ => JMat.one
  | x :: _, 0, a, c => ((jmat_J R₀ B za t wa ht _ _ a c).mul
      (jmat_relKron R₀ B za t wa ht P₁ P₂ (hH x) (fun _ _ => JMat.one) a c)).mul
        (jmat_J R₀ B za t wa ht _ _ a c).conjTranspose
  | _ :: u, m + 1, a, c => ((jmat_J R₀ B za t wa ht _ _ a c).mul
      (jmat_relKron R₀ B za t wa ht P₁ P₂ (fun _ _ => JMat.one)
        (fun a c => jmat_shapeAt τ H₁ H₂ hH u m a c) a c)).mul (jmat_J R₀ B za t wa ht _ _ a c).conjTranspose

/-- The relative columns of a one-letter word on its letter have the entries `0` and `1`. -/
theorem oneRel_algebraic {n : ℕ} (τ : Fin n → L) (x : Fin n) (a c : Lab) (i j) :
    IsAlgebraic ℚ (LabelProp.oneRel P₁.fibre τ x a c i j) := by
  obtain ⟨b, i₀, e⟩ := i
  rw [LabelProp.oneRel_apply]
  split_ifs
  · exact isAlgebraic_one
  · exact isAlgebraic_zero
  · exact isAlgebraic_zero

/-- **The identification of a one-letter word with its letter at the two points is the same algebraic matrix.** -/
theorem jmat_oneIso {n : ℕ} (τ : Fin n → L) (x : Fin n) (a c : Lab) :
    JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (LabelProp.oneIso P₁.fibre τ x a c)
      (LabelProp.oneIso P₂.fibre τ x a c) :=
  (jmat_J R₀ B za t wa ht _ _ a c).mul (JMat.const (oneRel_algebraic R₀ P₁ τ x a c))

end Shapes

namespace Ribbon

section CupBlocks

open LabelProp CodeLegs

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (R₀ : RegularFibre F Lab) (B : FiniteGens F) {σ : Type} (za : σ → ℂ)
  (t : TabVar (R₀.gauge R₀.wordGauge) B → ℂ) (wa : σ → ℂ) (ht : SameGram (R₀.gauge R₀.wordGauge) B t)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {line' neutral' evenSort' : Option ι → Prop} {reader' : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (P₁ : PlainPalette (R₀.gauge R₀.wordGauge) line neutral evenSort reader)
  (P₂ : PlainPalette (tableFibre (R₀.gauge R₀.wordGauge) B t ht) line' neutral' evenSort' reader')
  {σ' : Fin T.letters → ι} (LB : LetterBends ρ F σ')

/-- **The blocks of an algebraic cup of a letter at the two points are jointly polynomial.** -/
theorem jmat_cupKB (x : CompiledLetter N) (hx : ∀ i j, IsAlgebraic ℚ (LB.cupF x i j)) (l m : Lab) :
    JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (cupKB ρ P₁.fibre σ' LB x l m)
      (cupKB ρ P₂.fibre σ' LB x l m) := by
  rw [cupKB_eq_cupComp ρ P₁ LB, cupKB_eq_cupComp ρ P₂ LB]
  have e : ∀ {α β : Type} (A : Matrix α β ℂ), A.map star = (Aᴴ)ᵀ := fun A => by
    ext i j
    simp
  rw [e, e]
  have h1 := jmat_cupComp R₀ B za t wa ht ⟨LB.cupF x, (LB.cupF_real x).mem⟩ hx l m
  have h2 := (jmat_oneIso R₀ B za t wa ht P₁ P₂ (someL σ') (ρ.letter x) m l).conjTranspose.transpose
  exact h1.mul h2

/-- **The entries of the blocks of the caps of letters with algebraic cups at the two points are jointly
polynomial.** -/
theorem jnum_capKB [NeZero N] (x : CompiledLetter N)
    (hx : ∀ i j, IsAlgebraic ℚ (LB.cupF (CompiledLetter.dualL x) i j)) (b a : Lab) (i) (i') :
    JNum (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (capKB ρ P₁.fibre σ' LB x b a i i')
      (capKB ρ P₂.fibre σ' LB x b a i i') := by
  rw [capKB_eq_star_cupKB ρ P₁.fibre σ' LB x b a i i', capKB_eq_star_cupKB ρ P₂.fibre σ' LB x b a i i']
  exact ((jmat_cupKB ρ R₀ B za t wa ht P₁ P₂ LB (CompiledLetter.dualL x) hx b a).entry _ _).star

end CupBlocks

end Ribbon

end TypedRecord

end SymPlGH.Evaluation.Ordinary
