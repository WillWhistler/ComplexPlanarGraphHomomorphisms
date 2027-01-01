module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealizeNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# The naturality of the lifts realised from the chains at the corner: the four laws

See Section 33.

The chain laws of the lifts (`ChainLaws`): the cuts by the support of the record cup of each base letter and of the
product of each letter algebra are the readings of a chain cup and a chain product; the chain cup passes the cabled
passages of every lift literally; the passages of the lifts are natural (`Detectors.ObjNatural`) for the compressed
chain product (`liftMul`), the compressed chain cup (`liftUnit`) and the symmetry of two lifts (`liftSymm`: the passage
of one lift through the pair word of another, restricted to the other lift).

The cup, product, unit and symmetry laws of the readings (`hat_cup`, `hat_mul`, `hat_unit`, `hat_symm`) are the
readings of chain identities (`cup_chain`, `mul_chain`, `unit_chain`, `symm_chain`), each obtained from the chain laws by
the naturality of the readings through the inclusions of the lifts. So the readings satisfy the passage laws
(`hatPassageLaws_realize`) and the realised lifts are natural (`natural_ofRealize`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P) (hπ : Function.Surjective π) (hpp : P.p * P.p = P.p)

/-- The letter word of the empty chain is empty. -/
theorem letterWord_nil : Wf.letterWord ([] : List Wf.ι) = [] := rfl

section Laws

variable {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι) (hic : ∀ c, Wf.letter (ic c) = c)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hιc : ∀ a, ιc a ≫ BimCat.adj (ιc a) = 𝟙 (Xc a))
  (pc : ∀ (a : Fin p) (c : Fin R.letters), Structure.Passage bimMonoidalDagger (Xc a) (Wf.chainWord [ic c]))
  (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))])
  (μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
    Wf.chainWord [ic (base a), ic (R.dual (base a))])

/-- **The chain cup of the pair of a piece**, on the chain word of the pair. -/
def chainCup (c : Fin p) : Wf.chainWord [] ⟶ Wf.chainWord [ic (base c), ic (R.dual (base c))] :=
  κ c ≫ (Wf.chainWordAppend [ic (base c)] [ic (R.dual (base c))]).inv

/-- **The product of a chain lift**: the chain product of the pair compressed to the lift. -/
def liftMul (a : Fin p) : Xc a ⊗ Xc a ⟶ Xc a :=
  (ιc a ⊗ₘ ιc a) ≫ (Wf.chainWordAppend _ _).inv ≫ μc a ≫ BimCat.adj (ιc a)

/-- **The unit of a chain lift**: the chain cup of the pair compressed to the lift. -/
def liftUnit (a : Fin p) : 𝟙_ (BimCat Fo) ⟶ Xc a :=
  Wf.chainCup ic κ a ≫ BimCat.adj (ιc a)

/-- **The symmetry of two chain lifts**: the passage of the lift of `a` through the pair word of `c`, restricted to
the lift of `c`. -/
def liftSymm (a c : Fin p) : Xc a ⊗ Xc c ⟶ Xc c ⊗ Xc a :=
  (Xc a ◁ (ιc c ≫ (Wf.chainWordAppend [ic (base c)] [ic (R.dual (base c))]).hom)) ≫
    ((pc a (base c)).cable (pc a (R.dual (base c)))).map ≫
    (((Wf.chainWordAppend [ic (base c)] [ic (R.dual (base c))]).inv ≫ BimCat.adj (ιc c)) ▷ Xc a)

/-- **The chain laws of the lifts at the corner** (Lemmas 15.16 and 15.17): the support cuts of the
record cups and of the products of the letter algebras are the readings of chain cups and chain products; the chain
cups pass every lift literally; the passages of the lifts are natural for their products, units and symmetries. -/
structure ChainLaws : Prop where
  cup_read : ∀ c : Fin p, unitLeft (supportUnit laws P) (R.openedObj laws []) ≫
      R.openedHom laws (ocup laws (base c)) (obimod_ocup laws _) =
    Wf.creal hπ Wf.letterWord_nil (Wf.letterWord_ic_pair ic hic _ _) (Wf.chainCup ic κ c)
  mul_read : ∀ a : Fin p, unitLeft (supportUnit laws P) (R.openedObj laws (R.jflat base [a, a])) ≫
      R.openedHom laws (letterMul laws a) (obimod_letterMul' laws a) =
    Wf.creal hπ (Wf.letterWord_jflat_two ic hic a a) (Wf.letterWord_jflat_one ic hic a) (μc a)
  cup_pass : ∀ a c : Fin p, ((pc a (base c)).cable (pc a (R.dual (base c)))).Transparent (κ c)
  mul_pass : ∀ (a : Fin p) (b : Fin R.letters),
    Detectors.ObjNatural ((pc a b).tensorLeft (pc a b)) (pc a b) (Wf.liftMul ic Xc ιc μc a)
  unit_pass : ∀ (a : Fin p) (b : Fin R.letters),
    Detectors.ObjNatural (Structure.Passage.ofUnit (Wf.chainWord [ic b])) (pc a b) (Wf.liftUnit ic Xc ιc κ a)
  symm_pass : ∀ (a c : Fin p) (b : Fin R.letters),
    Detectors.ObjNatural ((pc a b).tensorLeft (pc c b)) ((pc c b).tensorLeft (pc a b)) (Wf.liftSymm ic Xc ιc pc a c)

end Laws

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
