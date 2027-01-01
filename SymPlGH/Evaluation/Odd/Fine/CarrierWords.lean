module

public import SymPlGH.Evaluation.Odd.Fine.OpenedHom
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorNat
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnit
public import SymPlGH.Evaluation.Odd.Chains.ReadWords
public import SymPlGH.Evaluation.Frames.CarrierRightUnit

/-!
# Words in carriers, their openings and the actual class of a bank (Lemma 15.16, Lemma 13.19)

Lemma 15.16 (an opened map is actual when it is a composite of openings of
actual maps of the palette that are natural for the passages of the reference (Lemma 13.19), and of
their adjoints; a word is a tensor word kept with its `K`-cuts), Lemma 13.19
(`F` is a strong monoidal dagger functor), Lemmas 13.19, 13.25 and 17.24.

Fix letters `a : L` with carriers `P a : F.Carrier (Y a)` of a code family, opened at a component
`V` of a slot resolution `R` passing every word carrier.

* `wordTy`, `wordCar`: the type and the carrier of a bracketed word (the tensor carriers, the unit
  carrier on the empty word);
* `wordIso`: the reading of a word in the bimodules is isomorphic to the opening of its carrier, by
  the iterated comparison `carrierTensorIso` and `unitCarrierIso`; it is unitary (`adj_wordIso`);
* `CarrierBank`: a set of natural maps between word carriers with identities, products, adjoints,
  tensor products, the reassociation and the unit maps, on finitely many lines at every pair of
  words (the palette's actual maps at the physical boundary of the words);
* `WordCoherence`: the comparison `carrierTensorIso` is associative and unital up to the openings of
  the reassociation and unit maps (Lemma 13.19);
* `bankAct`: the maps of words whose transport by `wordIso` is the opening of a bank member, an
  actual class of the word category; `bankAct_finite`: it has whole finite type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair.BimWordRealization (adj_comp adj_adj adj_tensorHom)
open scoped Kronecker

section Types

variable {L : Type} (Y : L → Type) [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]

/-- **The type of a word**: the product of the types of its letters. -/
def wordTy : Word L → Type
  | .empty => Unit
  | .letter a => Y a
  | .tensor u v => wordTy u × wordTy v

/-- The finite structure of the type of a word. -/
@[reducible] def wordFintype : ∀ w : Word L, Fintype (wordTy Y w)
  | .empty => inferInstanceAs (Fintype Unit)
  | .letter a => inferInstanceAs (Fintype (Y a))
  | .tensor u v => @instFintypeProd _ _ (wordFintype u) (wordFintype v)

/-- The decidable equality of the type of a word. -/
@[reducible] def wordDecEq : ∀ w : Word L, DecidableEq (wordTy Y w)
  | .empty => inferInstanceAs (DecidableEq Unit)
  | .letter a => inferInstanceAs (DecidableEq (Y a))
  | .tensor u v => @instDecidableEqProd _ _ (wordDecEq u) (wordDecEq v)

instance (w : Word L) : Fintype (wordTy Y w) := wordFintype Y w
instance (w : Word L) : DecidableEq (wordTy Y w) := wordDecEq Y w

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y} (P : ∀ a, F.Carrier (Y a))

/-- **The carrier of a word**: the tensor carrier of its letters, the unit carrier when empty. -/
def wordCar : ∀ w : Word L, F.Carrier (wordTy Y w)
  | .empty => CodeFamily.Carrier.unitC F
  | .letter a => P a
  | .tensor u v => (wordCar u).tensor (wordCar v)

end Types

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

/-- The opened letters. -/
abbrev letterRead (a : L) : BimCat (cornerRefFrobenius hV) :=
  (carrierData R (P a) hV hp (pass (.letter a))).letter

/-- The opening of the carrier of a word. -/
abbrev wordOpen (w : Word L) : BimCat (cornerRefFrobenius hV) :=
  (carrierData R (wordCar P w) hV hp (pass w)).letter

/-- The comparison of the openings of the two halves of a product word. -/
abbrev wordTensorIso (u v : Word L) :
    wordOpen R hV hp P pass u ⊗ wordOpen R hV hp P pass v ≅ wordOpen R hV hp P pass (.tensor u v) :=
  carrierTensorIso R (wordCar P u) (wordCar P v) hV hp (pass u) (pass v) (pass (.tensor u v))

/-- **The reading of a word is the opening of its carrier** (Lemma 13.19). -/
def wordIso : ∀ w : Word L,
    Words.real (letterRead R hV hp P pass) w ≅ wordOpen R hV hp P pass w
  | .empty => unitCarrierIso R hV hp (pass .empty)
  | .letter _ => Iso.refl _
  | .tensor u v => MonoidalCategory.tensorIso (wordIso u) (wordIso v) ≪≫ wordTensorIso R hV hp P pass u v

/-- The adjoint of the word isomorphism of every word is its inverse. -/
theorem adj_wordIso : ∀ w : Word L,
    BimCat.adj (wordIso R hV hp P pass w).hom = (wordIso R hV hp P pass w).inv
  | .empty => rfl
  | .letter _ => BimHom.ext Matrix.conjTranspose_one
  | .tensor u v => by
      change BimCat.adj (((wordIso R hV hp P pass u).hom ⊗ₘ (wordIso R hV hp P pass v).hom) ≫
        (wordTensorIso R hV hp P pass u v).hom) = (wordTensorIso R hV hp P pass u v).inv ≫
        ((wordIso R hV hp P pass u).inv ⊗ₘ (wordIso R hV hp P pass v).inv)
      rw [adj_comp, adj_tensorHom, adj_wordIso u, adj_wordIso v]
      rfl

/-- The opening of a natural map between word carriers. -/
abbrev wordHom {u v : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g) :
    wordOpen R hV hp P pass u ⟶ wordOpen R hV hp P pass v :=
  carrierHom R hV hp hg (pass u) (pass v)

/-- **A bank of natural maps between word carriers**: closed under the operations of a monoidal
dagger category, with finitely many lines at every pair of words. -/
structure CarrierBank where
  mem : ∀ u v : Word L, Set (Matrix (wordTy Y v) (wordTy Y u) ℂ)
  nat : ∀ {u v : Word L} {g}, g ∈ mem u v → CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g
  id_mem : ∀ u, (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ) ∈ mem u u
  comp_mem : ∀ {u v w : Word L} {g h}, g ∈ mem u v → h ∈ mem v w → h * g ∈ mem u w
  adjoint_mem : ∀ {u v : Word L} {g}, g ∈ mem u v → gᴴ ∈ mem v u
  kron_mem : ∀ {u v u' v' : Word L} {g h}, g ∈ mem u v → h ∈ mem u' v' →
    (g ⊗ₖ h : Matrix (wordTy Y (.tensor v v')) (wordTy Y (.tensor u u')) ℂ) ∈
      mem (.tensor u u') (.tensor v v')
  assoc_mem : ∀ u v w : Word L,
    (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w) :
      Matrix (wordTy Y (.tensor (.tensor u v) w)) (wordTy Y (.tensor u (.tensor v w))) ℂ) ∈
      mem (.tensor u (.tensor v w)) (.tensor (.tensor u v) w)
  leftUnitor_mem : ∀ u : Word L,
    (CodeFamily.Carrier.leftUnitorMat (wordTy Y u) :
      Matrix (wordTy Y u) (wordTy Y (.tensor .empty u)) ℂ) ∈ mem (.tensor .empty u) u
  rightUnitor_mem : ∀ u : Word L,
    (CodeFamily.Carrier.rightUnitorMat (wordTy Y u) :
      Matrix (wordTy Y u) (wordTy Y (.tensor u .empty)) ℂ) ∈ mem (.tensor u .empty) u
  finite : ∀ u v : Word L,
    {l : Submodule ℂ (Matrix (wordTy Y v) (wordTy Y u) ℂ) | ∃ g ∈ mem u v, g ≠ 0 ∧ l = ℂ ∙ g}.Finite

/-- **The comparison of the openings is associative and unital** (for Lemma 21.5): up to the openings of
the reassociation and the unit maps of the carriers. -/
structure WordCoherence : Prop where
  assoc : ∀ u v w : Word L,
    ((wordTensorIso R hV hp P pass u v).hom ▷ wordOpen R hV hp P pass w) ≫
        (wordTensorIso R hV hp P pass (.tensor u v) w).hom ≫
        wordHom R hV hp P pass (u := .tensor (.tensor u v) w) (v := .tensor u (.tensor v w))
          (CodeFamily.Carrier.Hom.assoc (wordCar P u) (wordCar P v)
          (wordCar P w)).adjoint =
      (α_ _ _ _).hom ≫ (wordOpen R hV hp P pass u ◁ (wordTensorIso R hV hp P pass v w).hom) ≫
        (wordTensorIso R hV hp P pass u (.tensor v w)).hom
  leftUnit : ∀ u : Word L,
    ((unitCarrierIso R hV hp (pass .empty)).hom ▷ wordOpen R hV hp P pass u) ≫
        (wordTensorIso R hV hp P pass .empty u).hom ≫
        wordHom R hV hp P pass (u := .tensor .empty u) (v := u) (CodeFamily.Carrier.hom_unitor (wordCar P u)) =
      (λ_ _).hom
  rightUnit : ∀ u : Word L,
    (wordOpen R hV hp P pass u ◁ (unitCarrierIso R hV hp (pass .empty)).hom) ≫
        (wordTensorIso R hV hp P pass u .empty).hom ≫
        wordHom R hV hp P pass (u := .tensor u .empty) (v := u)
          (CodeFamily.Carrier.hom_rightUnitor (wordCar P u)) =
      (ρ_ _).hom

end SymPlGH.Evaluation.Odd.Fine
