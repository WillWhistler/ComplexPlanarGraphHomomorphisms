module

public import SymPlGH.Decision.Compile.Bal.BimChart
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLeafStates

/-!
# The vectors of the words of a chain keep their inner products in the coordinates of the record

Lemma 15.16 (a supported actual map is the restriction of an actual map to the ranges of actual
orthogonal projections: a range letter is an isometry into the reading of a word in the base letters),
Lemma 13.19 (the opening is a strong monoidal dagger functor).

A vector of a word of a chain is read in the coordinates of the record (`recVec`) through the isometry of the word into
the word of letters of its record word (`Qw`), the unitary identification of that reading with the opening of its
carrier (`Fine.wordIso`, `Fine.adj_wordIso`) and the isometric coordinates `W` of the opening, then relabelled.

* `mul_iso_of_iso`, `star_mulVec_dotProduct_of_iso`: a product of isometries is an isometry; an isometry keeps inner
  products;
* `Qw_iso`, `wordIso_mat_iso`: the matrices of `Qw` and of `Fine.wordIso` are isometries;
* `recVec_inner`: **the vectors of a word of a chain keep their inner products in the coordinates of the record**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Odd.Typed

section Iso

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **A product of isometries is an isometry.** -/
theorem mul_iso_of_iso {A : Matrix m n ℂ} {B : Matrix l m ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (B * A)ᴴ * (B * A) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hB, Matrix.one_mul, hA]

/-- **An isometry keeps inner products.** -/
theorem star_mulVec_dotProduct_of_iso {A : Matrix m n ℂ} (hA : Aᴴ * A = 1) (a b : n → ℂ) :
    star (A *ᵥ a) ⬝ᵥ (A *ᵥ b) = star a ⬝ᵥ b := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

end Iso

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  {sort : Fin (n + 2) → D.sorts} {R : F.SlotResolution sort D.rdim} {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} {S : SlotPlacementData D F (Rp := Rp)}
  {r : ℕ} {V : Matrix (Fin D.rdim) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word Lt, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}

/-- **The identification of the reading of a word with the opening of its carrier is unitary.** -/
theorem wordIso_mat_iso (x : Word Lt) :
    (BimCat.mat (Fine.wordIso R hV hp P pass x).hom)ᴴ * BimCat.mat (Fine.wordIso R hV hp P pass x).hom = 1 := by
  rw [← BimCat.mat_adj, Fine.adj_wordIso, ← BimCat.mat_comp, Iso.hom_inv_id, BimCat.mat_id]

variable {B : Fine.FrameBank (sort := sort) (Y := Y) P} (m : PlacementMatch S B)
  {σ : Type} {act'' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))}
  {Sh : ReadWords.Shores act'' σ}
  {rl : ∀ a, ReadWords.RangeLetterData (Fine.frameAct R hV hp P pass B) (Sh.read a)}
  {h₀ : ActualFiniteRays (Fine.frameAct R hV hp P pass B)}
  {Dc : ChainData (ReadWords.dagger Sh.read BimCat.bimMonoidalDagger)
    (Sh.rangeAct (Fine.frameAct R hV hp P pass B) rl)}
  (recLetter : Bool → Fin D.letters)
  (hletter : ∀ b, ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b) = .letter (m.letter (recLetter b)))

/-- **The reading of a word of the chain on the word of letters of its record word is an isometry**: the isometry of
the word into its base word, then an identification of equal words. -/
theorem Qw_iso (w : List Bool) :
    (BimCat.mat (Qw m recLetter hletter (h₀ := h₀) w))ᴴ * BimCat.mat (Qw m recLetter hletter (h₀ := h₀) w) = 1 := by
  have e : (BimCat.mat (ReadWords.extJ (fun a => (rl a).j) ((Dc.ext rl h₀).wordObj w)))ᴴ *
      BimCat.mat (ReadWords.extJ (fun a => (rl a).j) ((Dc.ext rl h₀).wordObj w)) = 1 :=
    congrArg BimCat.mat (ReadWords.extJ_iso (fun a => (rl a).iso) ((Dc.ext rl h₀).wordObj w))
  unfold Qw
  rw [BimCat.mat_comp]
  exact mul_iso_of_iso e (Decision.Compile.Bal.mat_eqToHom_iso _)

/-- **The vectors of a word of a chain keep their inner products in the coordinates of the record.** -/
theorem recVec_inner (w : List Bool)
    (v v' : ((ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)).obj
      ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ) :
    ∑ p, star (recVec m recLetter hletter w v p ()) * recVec m recLetter hletter w v' p () = star v ⬝ᵥ v' := by
  have hM : (BimCat.mat (Qw m recLetter hletter (h₀ := h₀) w ≫
      (Fine.wordIso R hV hp P pass (m.word (recWord recLetter w))).hom))ᴴ *
      BimCat.mat (Qw m recLetter hletter (h₀ := h₀) w ≫
        (Fine.wordIso R hV hp P pass (m.word (recWord recLetter w))).hom) = 1 := by
    rw [BimCat.mat_comp]
    exact mul_iso_of_iso (Qw_iso m recLetter hletter w) (wordIso_mat_iso _)
  calc ∑ p, star (recVec m recLetter hletter w v p ()) * recVec m recLetter hletter w v' p ()
      = star ((Fine.wordData R hV hp P pass (m.word (recWord recLetter w))).W *ᵥ
            openedChainVec m recLetter hletter w v) ⬝ᵥ
          ((Fine.wordData R hV hp P pass (m.word (recWord recLetter w))).W *ᵥ
            openedChainVec m recLetter hletter w v') :=
        Fintype.sum_equiv ((Equiv.refl _).prodCongr (lettersEquiv m.letter m.coord (recWord recLetter w))) _ _
          fun _ => by rfl
    _ = star v ⬝ᵥ v' := by
        rw [star_mulVec_dotProduct_of_iso (Fine.wordData R hV hp P pass (m.word (recWord recLetter w))).W_iso]
        exact star_mulVec_dotProduct_of_iso hM v v'

end SymPlGH.Evaluation.Odd.Record
