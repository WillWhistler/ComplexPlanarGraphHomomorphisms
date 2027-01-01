module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.JointPoly
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterTrivialGauge

/-!
# Readings of the fibre on transferred tables

See Lemma 17.29 and Theorem 13.32: a computed contraction of any fixed size is a polynomial in the real and imaginary
parts of the entries, and algebraic coefficients satisfying the equations
exist. Take the tables of the word gauge of a regular fibre and further entries at one point, and values of
the tables with the same Gram values and further entries at another point. The fibre maps of an algebraic generated
map at the two points (the gauged fibre and the fibre on the new tables, `tableFibre`) are jointly polynomial
(`jmat_map`), and the tensor maps and unit points are the same algebraic matrices. Every reading the inputs at the cut
are stated in is built from these by the matrix operations, so it is jointly polynomial at the two points when the
opened points of the code letter are: the components of the controlled projectors (`jmat_codeCompOf`), the opened
points of words (`jvec_ptW`) and the readings of maps of code legs (`jnum_rval`), the cup vectors and weights of the
loop average (`jvec_cupVecL`, `jnum_loopWeight`), the operators at the positions of words (`jmat_shapeAt`), the
components of cups (`jmat_cupComp`) and the blocks of the cups and caps of the letters (`jmat_cupKB`, `jnum_capKB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Odd.Record.AlgebraicReading
open scoped Matrix Kronecker

section Regular

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (R₀ : RegularFibre F Lab) (B : FiniteGens F) {σ : Type} (za : σ → ℂ)
  (t : TabVar (R₀.gauge R₀.wordGauge) B → ℂ) (wa : σ → ℂ) (ht : SameGram (R₀.gauge R₀.wordGauge) B t)

/-- **The fibre maps of an algebraic generated map at the two points are jointly polynomial.** -/
theorem jmat_map {X Y : Word L} (f : F.homSpan X Y) (hf : ∀ i j, IsAlgebraic ℚ (f.1 i j)) (a b : Lab) :
    JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa)
      ((R₀.gauge R₀.wordGauge).map f a b) ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).map f a b) := by
  obtain ⟨S, hS, hz, hw⟩ := exists_symbMap R₀ B f hf
  exact ⟨fun x => S (fun v => x (Sum.inl v)) a b, hS Sum.inl a b, hz a b, hw t ht a b⟩

/-- **The tensor maps at the two points are the same algebraic matrices.** -/
theorem jmat_J (X Y : Word L) (a c : Lab) :
    JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa)
      ((R₀.gauge R₀.wordGauge).J X Y a c) ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).J X Y a c) :=
  JMat.const ((wordGauge_algCoherent R₀).J X Y a c)

end Regular

namespace TypedRecord

namespace CodeLegs

variable {ι : Type} {F : Alphabet (Option ι)} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  {R₀ : RegularFibre F Lab} {B : FiniteGens F} {σ : Type} {za : σ → ℂ}
  {t : TabVar (R₀.gauge R₀.wordGauge) B → ℂ} {wa : σ → ℂ} {ht : SameGram (R₀.gauge R₀.wordGauge) B t}
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {line' neutral' evenSort' : Option ι → Prop} {reader' : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {P₁ : PlainPalette (R₀.gauge R₀.wordGauge) line neutral evenSort reader}
  {P₂ : PlainPalette (tableFibre (R₀.gauge R₀.wordGauge) B t ht) line' neutral' evenSort' reader'}
  {D : ℕ} {C₁ : CodeFibre P₁.fibre D} {C₂ : CodeFibre P₂.fibre D}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (hpv : ∀ (a : Lab) (i : Fin D),
  JVec (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (C₁.pv a i) (C₂.pv a i))

include hpv in
/-- **The components of an algebraic map with a code leg at the two points are jointly polynomial.** -/
theorem jmat_codeCompOf {X Y : Word (Option ι)} (f : F.homSpan X (.tensor codeLetter Y))
    (hf : ∀ i j, IsAlgebraic ℚ (f.1 i j)) (a c : Lab) (i : Fin D) :
    JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (codeCompOf C₁ f a c i)
      (codeCompOf C₂ f a c i) := by
  have e : ∀ {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
      (Φ : LabelledSuperFibre F Lab line neutral evenSort reader) (C : CodeFibre Φ D),
      codeCompOf C f a c i = codeCompMat C a c i * Φ.map f a c := fun Φ C => by
    ext k x
    rfl
  rw [e, e]
  refine JMat.mul (JMat.of fun k v => ?_) (jmat_map R₀ B za t wa ht f hf a c)
  simp only [codeCompMat, Matrix.of_apply]
  exact JNum.sum _ fun k₁ _ => ((hpv a i).entry k₁).star.mul
    ((jmat_J R₀ B za t wa ht codeLetter Y a c).conjTranspose.entry ⟨a, (k₁, k)⟩ v)

end CodeLegs

end TypedRecord

end SymPlGH.Evaluation.Ordinary
