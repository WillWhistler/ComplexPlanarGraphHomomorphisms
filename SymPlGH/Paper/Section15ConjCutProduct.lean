module

public import SymPlGH.Paper.Section15ConjExch
public import SymPlGH.Paper.Section15LoopsEntryConj
public import SymPlGH.Evaluation.Odd.Record.FineCutCarriers

/-!
# Lemma 15.66: the conjugate product of pairs at the fine cut is a natural map of carriers

The product of pairs at the fine cut is composed of the COPY products of the fine strands, of the exchanges of two fine
strands (the passages of Step 1) and of the structure maps of the carriers (associators, unitors), whose matrices are
real. Its entrywise conjugate is the same composite with the exchanges replaced by their conjugates `ū`, and these are
natural maps of carriers (the application of Lemma 13.9 to the code wires: "how large `𝔉′` may be taken"). So the
conjugate of the product of pairs is a natural map of carriers.

* `ConjNatural`: a map of passed carriers whose entrywise conjugate is natural for the codes;
* `ConjNatural.comp`, `ConjNatural.tensorHom`, `ConjNatural.whiskerLeft`, `ConjNatural.whiskerRight`,
  `ConjNatural.of_real`, `conjNatural_associator_hom`, …: closure under the monoidal operations;
* `conjNatural_cablePass'`, `conjNatural_cWordPass`, `conjNatural_twist`: the cabled passages and the middle exchange;
* `FineCut.conjNatural_cPairMulRaw`, `FineCut.cPairMulConj`, `FineCut.mat_cPairMulConj`: **the conjugate of the product
  of pairs at the fine cut as a map of carriers**, with matrix `entryConj (mat c.cPairMulRaw)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces
open scoped Kronecker

section Closure

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}

/-- **A map of passed carriers whose entrywise conjugate is natural for the codes.** -/
def ConjNatural {P Q : PassedCarrier R hV hp} (f : P ⟶ Q) : Prop :=
  CodeFamily.Carrier.Hom P.car Q.car (entryConj (PassedCarrier.mat f))

theorem ConjNatural.comp {P Q S : PassedCarrier R hV hp} {f : P ⟶ Q} {g : Q ⟶ S} (hf : ConjNatural f)
    (hg : ConjNatural g) : ConjNatural (f ≫ g) := by
  unfold ConjNatural
  rw [PassedCarrier.mat_comp, entryConj_mul]
  exact CodeFamily.Carrier.Hom.comp hf hg

theorem ConjNatural.tensorHom {P₁ Q₁ P₂ Q₂ : PassedCarrier R hV hp} {f : P₁ ⟶ Q₁} {g : P₂ ⟶ Q₂}
    (hf : ConjNatural f) (hg : ConjNatural g) : ConjNatural (f ⊗ₘ g) := by
  unfold ConjNatural
  rw [PassedCarrier.mat_tensorHom, entryConj_kronecker]
  exact CodeFamily.Carrier.Hom.kron hf hg

theorem ConjNatural.of_real {P Q : PassedCarrier R hV hp} {f : P ⟶ Q}
    (h : entryConj (PassedCarrier.mat f) = PassedCarrier.mat f) : ConjNatural f := by
  unfold ConjNatural
  rw [h]
  exact PassedCarrier.nat f

theorem conjNatural_id (P : PassedCarrier R hV hp) : ConjNatural (𝟙 P) :=
  ConjNatural.of_real (by rw [PassedCarrier.mat_id, entryConj_one])

theorem ConjNatural.whiskerLeft (P : PassedCarrier R hV hp) {Q S : PassedCarrier R hV hp} {f : Q ⟶ S}
    (hf : ConjNatural f) : ConjNatural (P ◁ f) := by
  unfold ConjNatural
  rw [PassedCarrier.mat_whiskerLeft, entryConj_kronecker, entryConj_one]
  exact (CodeFamily.Carrier.Hom.id P.car).kron hf

theorem ConjNatural.whiskerRight {P Q : PassedCarrier R hV hp} {f : P ⟶ Q} (hf : ConjNatural f)
    (S : PassedCarrier R hV hp) : ConjNatural (f ▷ S) := by
  unfold ConjNatural
  rw [PassedCarrier.mat_whiskerRight, entryConj_kronecker, entryConj_one]
  exact CodeFamily.Carrier.Hom.kron hf (CodeFamily.Carrier.Hom.id S.car)

/-- A permutation matrix is real. -/
theorem entryConj_permMatrix {α β : Type} [DecidableEq β] (e : α ≃ β) :
    entryConj (Coord.permMatrix e) = Coord.permMatrix e := by
  ext b a
  simp only [entryConj, Matrix.map_apply, Coord.permMatrix]
  split_ifs <;> simp

theorem conjNatural_associator_hom (P Q S : PassedCarrier R hV hp) : ConjNatural (α_ P Q S).hom :=
  ConjNatural.of_real (by rw [PassedCarrier.mat_associator_hom, entryConj_permMatrix])

theorem conjNatural_associator_inv (P Q S : PassedCarrier R hV hp) : ConjNatural (α_ P Q S).inv :=
  ConjNatural.of_real (by rw [PassedCarrier.mat_associator_inv, entryConj_permMatrix])

theorem conjNatural_leftUnitor_hom (P : PassedCarrier R hV hp) : ConjNatural (λ_ P).hom :=
  ConjNatural.of_real (by rw [PassedCarrier.mat_leftUnitor_hom, entryConj_permMatrix])

theorem conjNatural_leftUnitor_inv (P : PassedCarrier R hV hp) : ConjNatural (λ_ P).inv :=
  ConjNatural.of_real (by rw [PassedCarrier.mat_leftUnitor_inv, entryConj_permMatrix])

theorem conjNatural_rightUnitor_hom (P : PassedCarrier R hV hp) : ConjNatural (ρ_ P).hom :=
  ConjNatural.of_real (by rw [PassedCarrier.mat_rightUnitor_hom, entryConj_permMatrix])

theorem conjNatural_rightUnitor_inv (P : PassedCarrier R hV hp) : ConjNatural (ρ_ P).inv :=
  ConjNatural.of_real (by rw [PassedCarrier.mat_rightUnitor_inv, entryConj_permMatrix])

/-- The cable of two passages whose conjugates are natural. -/
theorem conjNatural_cablePass' {Z U W : PassedCarrier R hV hp} {a : Z ⊗ U ⟶ U ⊗ Z} {b : Z ⊗ W ⟶ W ⊗ Z}
    (ha : ConjNatural a) (hb : ConjNatural b) : ConjNatural (cablePass' a b) := by
  unfold cablePass'
  exact (conjNatural_associator_inv _ _ _).comp ((ha.whiskerRight _).comp ((conjNatural_associator_hom _ _ _).comp
    ((hb.whiskerLeft _).comp (conjNatural_associator_inv _ _ _))))

/-- The middle exchange through a map whose conjugate is natural. -/
theorem conjNatural_twist (A B : PassedCarrier R hV hp) {X Y Y' X' : PassedCarrier R hV hp} {φ : X ⊗ Y ⟶ Y' ⊗ X'}
    (h : ConjNatural φ) : ConjNatural (SymPlGH.Evaluation.Odd.Fine.twist A B φ) := by
  unfold SymPlGH.Evaluation.Odd.Fine.twist
  exact (conjNatural_associator_hom _ _ _).comp (((conjNatural_id A).tensorHom ((conjNatural_associator_inv _ _ _).comp
    ((h.tensorHom (conjNatural_id B)).comp (conjNatural_associator_hom _ _ _)))).comp
      (conjNatural_associator_inv _ _ _))

variable {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ a, CPass R V (P a)}

/-- The cabled passage of an object through every word, when its passages through the letters have natural
conjugates. -/
theorem conjNatural_cWordPass (z : Word L)
    (clp : ∀ l, wordPassed R hV hp P pass z ⊗ wordPassed R hV hp P pass (.letter l) ⟶
      wordPassed R hV hp P pass (.letter l) ⊗ wordPassed R hV hp P pass z)
    (h : ∀ l, ConjNatural (clp l)) : ∀ w : Word L, ConjNatural (cWordPass P pass z clp w)
  | .empty => (conjNatural_rightUnitor_hom _).comp (conjNatural_leftUnitor_inv _)
  | .letter l => h l
  | .tensor U W => conjNatural_cablePass' (conjNatural_cWordPass z clp h U) (conjNatural_cWordPass z clp h W)

end Closure

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces SymPlGH.Paper.Section15Steps
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- The COPY product of a fine strand is real. -/
theorem conjNatural_cMul (p : Bool) : ConjNatural (c.cMul p) := by
  refine ConjNatural.of_real ?_
  show entryConj (coordinateCopy (C := FineProbeLabel S T p))ᴴ = (coordinateCopy (C := FineProbeLabel S T p))ᴴ
  ext x y
  simp only [entryConj, Matrix.map_apply, Matrix.conjTranspose_apply, coordinateCopy]
  split_ifs <;> simp

/-- **The conjugate exchange of two fine strands is natural** (Lemma 13.9). -/
theorem conjNatural_cExch (p' p : Bool) : ConjNatural (c.cExch p' p) :=
  d.exchConj_hom p' p

/-- The passage of a fine strand through a word has a natural conjugate. -/
theorem conjNatural_cPass (p : Bool) (w : Word Bool) : ConjNatural (c.cPass p w) :=
  conjNatural_cWordPass (.letter p) (fun l => c.cExch p l) (fun l => c.conjNatural_cExch p l) w

theorem conjNatural_cHostCable : ConjNatural c.cHostCable := by
  unfold FineCut.cHostCable
  exact (conjNatural_associator_hom _ _ _).comp (((c.conjNatural_cPass false _).whiskerLeft _).comp
    ((conjNatural_associator_inv _ _ _).comp (((c.conjNatural_cPass true _).whiskerRight _).comp
      (conjNatural_associator_hom _ _ _))))

theorem conjNatural_cHostCable3 : ConjNatural c.cHostCable3 := by
  unfold FineCut.cHostCable3
  exact (conjNatural_associator_hom _ _ _).comp ((c.conjNatural_cHostCable.whiskerLeft _).comp
    ((conjNatural_associator_inv _ _ _).comp ((c.conjNatural_cHostCable.whiskerRight _).comp
      (conjNatural_associator_hom _ _ _))))

theorem conjNatural_cHostMul : ConjNatural c.cHostMul := by
  unfold FineCut.cHostMul FineCut.cTwist
  exact (conjNatural_twist _ _ (c.conjNatural_cExch false true)).comp
    ((c.conjNatural_cMul true).tensorHom (c.conjNatural_cMul false))

/-- **The conjugate of the product of pairs at the fine cut is natural for the codes.** -/
theorem conjNatural_cPairMulRaw : ConjNatural c.cPairMulRaw := by
  unfold FineCut.cPairMulRaw
  exact (conjNatural_associator_inv _ _ _).comp ((c.conjNatural_cHostCable3.whiskerRight _).comp
    ((conjNatural_associator_hom _ _ _).comp (((conjNatural_associator_hom _ _ _).whiskerLeft _).comp
      ((conjNatural_associator_inv _ _ _).comp (c.conjNatural_cHostMul.tensorHom c.conjNatural_cHostMul)))))

/-- **The conjugate product of pairs at the fine cut** as a map of carriers (Lemma 15.66). -/
def cPairMulConj : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ c.cHost ⊗ c.cHost :=
  PassedCarrier.ofMat (entryConj (PassedCarrier.mat c.cPairMulRaw)) c.conjNatural_cPairMulRaw

/-- The matrix of the conjugate product of pairs is the conjugate of the matrix of the product of pairs. -/
theorem mat_cPairMulConj :
    PassedCarrier.mat c.cPairMulConj = entryConj (PassedCarrier.mat c.cPairMulRaw) := rfl

end FineCut

end SymPlGH.Evaluation.Odd.Fine
