module

public import SymPlGH.Evaluation.Odd.Fine.FineStrandAssembly
public import SymPlGH.Evaluation.Odd.Fine.FineVacuumSlot
public import SymPlGH.Evaluation.Odd.Fine.StrandLibrary
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnit
public import SymPlGH.Evaluation.Odd.Fine.NaturalLibrary
public import SymPlGH.Evaluation.Odd.Fine.PassingScalar
public import SymPlGH.Evaluation.Odd.Fine.OpenedPositions
public import SymPlGH.Evaluation.Odd.Fine.BalDetector

/-!
# The opened fine strands with their opened codes at a component (Lemma 15.16)

Lemma 15.16 (the merges `γ_(i,k)` into the `k`-th factors give
`K`-bimodule isomorphisms from `F_R(K_i)` to the sum of `s_i` copies of `R`; `F(K)` is the sum of `s`
copies of the reference algebra, every passage of `K` is trivial on the copies; the closed values are
central and pass every word, and every passing central element is scalar on each such component).

The letters at a component of a slot resolution of the fine code family are the two opened fine
strands and the two opened codes in the coordinates of the merges, the copies of the reference
(`FineCodeData.codeLetters`). In their balanced word category the opened code of a strand carries
the positions `δ_a`, orthonormal and complete (`codePos_orth`, `codePos_complete`). The opened strand,
its readers and the read of closed arrows agree with those of the balanced word category of the
strands alone, so a library of the opened strand in the larger category gives the strand component
(`strandComponentOfCodeLibrary`).

**The passages of the strands.** The opened passage of a strand `D_p'` through every word is cabled
from its passages through the letters: through a strand, an opened exchange (`CodeExchange`), and
through an opened code, the identity of the copies, `∑_a (1 ⊗ δ_aᴴ)(δ_a ⊗ 1)`. These are unitary
(`CodeExchange.detector`). The positions are natural for them (`codePos_natural`). A closed arrow
natural for the passages of both strands acts equally on both sides of both strand letters, so it is
a scalar on a passing component (`codeScalar`, by `bal_scalar_of_passes`). With a class of actual
arrows containing the product, unit, reader, COPY, counit, passages and unit sum of the positions,
with finitely many rays at closed boundaries, and the product, unit and readers natural for the
exchanges, the strand component follows (`strandComponentOfCode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains
open SymPlGH.TwoSorted

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))
  (hk : 0 < (cornerRefFrobenius hV).k) (p : Bool)

/-- **The letters at a component**: the opened fine strands and the opened codes in the coordinates
of the merges. -/
abbrev codeLetters : Bool ⊕ Bool → OpenedLetterData R.specialDaggerFrobenius R.unitValue_eq_leftTrace hV hp
  | .inl b => d.strandLetterData R hV hp b (pass b)
  | .inr b => copiesLetterData R hV hp (Fin (d.codeFamily.slotCount sort b))

/-- The balanced word category of the strands and codes at the component. -/
abbrev codeDagger := BalObj.monoidalDagger (openedLetters (d.codeLetters R hV hp pass))

/-- The normalized trace of the closed arrows. -/
abbrev codeRead : PositiveRead (d.codeDagger R hV hp pass) :=
  balPositiveRead (openedLetters (d.codeLetters R hV hp pass)) hk

/-- The opened fine strand. -/
abbrev codeAlgebra : FrobeniusAlgebra (d.codeDagger R hV hp pass) :=
  openedFrobeniusAlgebra (d.codeLetters R hV hp pass) (.inl p)

/-- The opened readers of the strand. -/
def codeProj (i : Fin (d.codeFamily.slotCount sort p)) :
    (d.codeAlgebra R hV hp pass p).obj ⟶ (d.codeAlgebra R hV hp pass p).obj :=
  OpenedLetterData.compressEnd (Dl := d.codeLetters R hV hp pass) (a := .inl p)
    ⟨(d.openedReader_commutes R hV hp pass p i).left, (d.openedReader_commutes R hV hp pass p i).right⟩

/-- The slot projections of the opened code are self-adjoint. -/
theorem codeProj_adjoint (i : Fin (d.codeFamily.slotCount sort p)) :
    (d.codeDagger R hV hp pass).adjoint (d.codeProj R hV hp pass p i) = d.codeProj R hV hp pass p i :=
  compressEnd_adjoint _ (d.openedReader_herm R p i)

/-- With all slots present, the slot projections of the opened code are orthogonal idempotents. -/
theorem codeProj_mul (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (i j : Fin (d.codeFamily.slotCount sort p)) :
    d.codeProj R hV hp pass p i ≫ d.codeProj R hV hp pass p j =
      if i = j then d.codeProj R hV hp pass p i else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have e := d.openedReader_mul R full p i i
    simp only [↓reduceIte] at e
    exact compressEnd_comp _ _ _ e
  · simp only [hij, ↓reduceIte]
    have e := d.openedReader_mul R full p j i
    simp only [Ne.symm hij, ↓reduceIte] at e
    exact compressEnd_comp_zero _ _ e

/-- **The strand component from a library of the opened strand with its opened code.** -/
def strandComponentOfCodeLibrary
    (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (vac : Fin (d.codeFamily.slotCount sort p))
    (hz : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R p vac (d.root p)) = Vᴴ)
    (L : StrandLibrary (d.codeRead R hV hp pass hk) (d.codeAlgebra R hV hp pass p)
      (Fin (d.codeFamily.slotCount sort p)) (d.codeProj R hV hp pass p)) :
    StrandComponent (d.fineRead R hV hp pass hk) :=
  d.strandComponentAt R hV hp pass hk p full vac hz L.powersU
    (L.powersG (d.codeProj_adjoint R hV hp pass p) (d.codeProj_mul R hV hp pass p full))
    (L.powersZ (d.codeProj_adjoint R hV hp pass p) (d.codeProj_mul R hV hp pass p full))

/-- The opened code of the strand `p`. -/
abbrev codeLine : BalObj (openedLetters (d.codeLetters R hV hp pass)) :=
  letterObj (openedLetters (d.codeLetters R hV hp pass)) (.inr p)

/-- The opened strand `p` as a letter. -/
abbrev strandLine : BalObj (openedLetters (d.codeLetters R hV hp pass)) :=
  letterObj (openedLetters (d.codeLetters R hV hp pass)) (.inl p)

/-- **The positions `δ_a` of the opened code.** -/
def codePos (a : Fin (d.codeFamily.slotCount sort p)) :
    𝟙_ (BalObj (openedLetters (d.codeLetters R hV hp pass))) ⟶ d.codeLine R hV hp pass p :=
  position R hV hp (Fin (d.codeFamily.slotCount sort p)) a

/-- The slot positions of the opened code are orthonormal. -/
theorem codePos_orth (a b : Fin (d.codeFamily.slotCount sort p)) :
    d.codePos R hV hp pass p b ≫ (d.codeDagger R hV hp pass).adjoint (d.codePos R hV hp pass p a) =
      if a = b then 𝟙 _ else 0 :=
  position_orth R hV hp _ a b

/-- The slot positions of the opened code are complete. -/
theorem codePos_complete :
    ∑ a, (d.codeDagger R hV hp pass).adjoint (d.codePos R hV hp pass p a) ≫ d.codePos R hV hp pass p a =
      𝟙 _ :=
  position_complete R hV hp _

/-- **The opened exchanges of the strands**: unitary maps `F(D_p') ⊗ F(D_p) → F(D_p) ⊗ F(D_p')`
(Lemma 15.16, the passages of a strand through a strand, opened). -/
structure CodeExchange where
  ex : ∀ p' p : Bool, d.strandLine R hV hp pass p' ⊗ d.strandLine R hV hp pass p ⟶
    d.strandLine R hV hp pass p ⊗ d.strandLine R hV hp pass p'
  unitary : ∀ p' p, (d.codeDagger R hV hp pass).adjoint (ex p' p) ≫ ex p' p = 𝟙 _
  unitary' : ∀ p' p, ex p' p ≫ (d.codeDagger R hV hp pass).adjoint (ex p' p) = 𝟙 _

variable {d R hV hp pass}

namespace CodeExchange

variable (E : d.CodeExchange R hV hp pass)

/-- The passage of the strand `p'` through a letter: the exchange through a strand, the identity of
the copies through a code. -/
def letterPass (p' : Bool) : ∀ l : Bool ⊕ Bool,
    d.strandLine R hV hp pass p' ⊗ letterObj (openedLetters (d.codeLetters R hV hp pass)) l ⟶
      letterObj (openedLetters (d.codeLetters R hV hp pass)) l ⊗ d.strandLine R hV hp pass p'
  | .inl p => E.ex p' p
  | .inr p => copiesPassBack (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p) _

/-- The letter passages of the opened exchange are coisometries. -/
theorem letterPass_unitary (p' : Bool) : ∀ l, (d.codeDagger R hV hp pass).adjoint (E.letterPass p' l) ≫
    E.letterPass p' l = 𝟙 _
  | .inl p => E.unitary p' p
  | .inr p => copiesPassBack_unitary (d.codePos_orth R hV hp pass p) (d.codePos_complete R hV hp pass p) _

/-- The letter passages of the opened exchange are isometries. -/
theorem letterPass_unitary' (p' : Bool) : ∀ l, E.letterPass p' l ≫
    (d.codeDagger R hV hp pass).adjoint (E.letterPass p' l) = 𝟙 _
  | .inl p => E.unitary' p' p
  | .inr p => copiesPassBack_unitary' (d.codePos_orth R hV hp pass p) (d.codePos_complete R hV hp pass p) _

/-- **The passages of the opened strand `p'` through every word.** -/
def detector (p' : Bool) : DetectorPassage (d.codeDagger R hV hp pass) :=
  wordDetector (d.strandLine R hV hp pass p') (E.letterPass p') (E.letterPass_unitary p')
    (E.letterPass_unitary' p')

/-- **The positions are natural for the passages of the strands** (Lemma 15.16: the passages are the
identity of the copies). -/
theorem codePos_natural (p' p : Bool) (a : Fin (d.codeFamily.slotCount sort p)) :
    (E.detector p').Natural (d.codePos R hV hp pass p a) :=
  copiesPassBack_point (d.codePos_orth R hV hp pass p) _ a

/-- A closed arrow natural for a detector acts equally on both sides of it. -/
theorem natural_unit_passes {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} (Xd : DetectorPassage D)
    {z : 𝟙_ C ⟶ 𝟙_ C} (h : Xd.Natural z) :
    (λ_ Xd.obj).inv ≫ (z ▷ Xd.obj) ≫ (λ_ Xd.obj).hom = (ρ_ Xd.obj).inv ≫ (Xd.obj ◁ z) ≫ (ρ_ Xd.obj).hom := by
  unfold DetectorPassage.Natural at h
  rw [Xd.unit] at h
  calc (λ_ Xd.obj).inv ≫ (z ▷ Xd.obj) ≫ (λ_ Xd.obj).hom
      = (ρ_ Xd.obj).inv ≫ (((ρ_ Xd.obj).hom ≫ (λ_ Xd.obj).inv) ≫ z ▷ Xd.obj) ≫ (λ_ Xd.obj).hom := by
        simp
    _ = _ := by rw [← h]; simp

/-- **A closed arrow natural for the passages of both strands is a scalar** on a passing component
(Lemma 15.16). -/
theorem codeScalar
    (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)
    (z : 𝟙_ (BalObj (openedLetters (d.codeLetters R hV hp pass))) ⟶ 𝟙_ _)
    (hz : ∀ p', (E.detector p').Natural z) :
    z = (d.codeRead R hV hp pass hk).read z • 𝟙 _ :=
  bal_scalar_of_passes (d.codeLetters R hV hp pass) Sum.inl hk hmin z fun p' =>
    natural_unit_passes (E.detector p') (hz p')

end CodeExchange

/-- **The actual arrows** at the component: a class closed under the operations and adjoints,
containing the product and unit of the opened strand, the whole reader, the COPY, counit and unit sum
of the positions and the passages of the copies, with finitely many rays at every closed boundary
(Lemma 13.19). -/
structure CodeActual where
  act : PointClass (d.codeLine R hV hp pass p) (Fin (d.codeFamily.slotCount sort p)) (d.codePos R hV hp pass p)
  act_adjoint : ∀ {X Y : BalObj (openedLetters (d.codeLetters R hV hp pass))} {f : X ⟶ Y}, act.mem f →
    act.mem ((d.codeDagger R hV hp pass).adjoint f)
  unit_act : act.mem (d.codeAlgebra R hV hp pass p).unit
  mul_act : act.mem (d.codeAlgebra R hV hp pass p).mul
  reader_act : act.mem (copiesReader (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p)
    (d.codeAlgebra R hV hp pass p).obj (d.codeProj R hV hp pass p))
  copy_act : act.mem (copiesCopy (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p))
  counit_act : act.mem (copiesCounit (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p))
  passStrand_act : act.mem (copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p)
    (d.codeAlgebra R hV hp pass p).obj)
  passCode_act : act.mem (copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p)
    (d.codeLine R hV hp pass p))
  unitSum_act : act.mem (∑ a, d.codePos R hV hp pass p a)
  finite : ∀ Y : BalObj (openedLetters (d.codeLetters R hV hp pass)),
    (projectiveRay ℂ '' {f : Y ⟶ 𝟙_ _ | act.mem f}).Finite

variable (d R hV hp pass)

/-- **The opened fine strand at a component is a strand component** (Lemma 15.16), given the
opened exchanges of the strands, for which the product, unit and readers of the strand are natural,
and the class of actual arrows. -/
def strandComponentOfCode
    (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (vac : Fin (d.codeFamily.slotCount sort p))
    (hz : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R p vac (d.root p)) = Vᴴ)
    (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)
    (E : d.CodeExchange R hV hp pass)
    (unit_nat : ∀ p', (E.detector p').Natural (d.codeAlgebra R hV hp pass p).unit)
    (mul_nat : ∀ p', (E.detector p').Natural (d.codeAlgebra R hV hp pass p).mul)
    (proj_nat : ∀ p' a, (E.detector p').Natural (d.codeProj R hV hp pass p a))
    (Act : CodeActual (d := d) (R := R) (hV := hV) (hp := hp) (pass := pass) p) :
    StrandComponent (d.fineRead R hV hp pass hk) :=
  d.strandComponentOfCodeLibrary R hV hp pass hk p full vac hz
    (NaturalLibraryData.library
      { K := d.codeLine R hV hp pass p
        δ := d.codePos R hV hp pass p
        orth := d.codePos_orth R hV hp pass p
        act := Act.act
        act_adjoint := Act.act_adjoint
        unit_act := Act.unit_act
        mul_act := Act.mul_act
        reader_act := Act.reader_act
        copy_act := Act.copy_act
        counit_act := Act.counit_act
        passStrand_act := Act.passStrand_act
        passCode_act := Act.passCode_act
        unitSum_act := Act.unitSum_act
        finite := Act.finite
        J := Bool
        Xs := E.detector
        unit_nat := unit_nat
        mul_nat := mul_nat
        proj_nat := proj_nat
        point_nat := fun p' a => E.codePos_natural p' p a
        scalar := E.codeScalar hk hmin })

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
