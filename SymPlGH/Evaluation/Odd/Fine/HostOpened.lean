module

public import SymPlGH.Evaluation.Odd.Fine.OpenedUnitCoherence
public import SymPlGH.Evaluation.Odd.Chains.HostInverse

/-!
# Squares of an opened passage from squares of matrices (Lemma 13.19; the proof of Lemma 15.16)

Lemma 13.19 (`F` is a strong monoidal dagger functor; the opening
of a map natural for the codes), Lemma 15.16 and its proof (`c^S` is an actual
unitary natural for the product, unit and adjoints of `Z_R`, with both unit flips, and `F(c^S) = I_K ⊗ c^S`
is a morphism of the opening).

On a slot resolution at a passing component, write `F(P)` for the opening of a carrier `P`,
`Φ_(P,Q) : F(P) ⊗ F(Q) ≅ F(P ⊗ Q)` for the tensor comparison (`carrierTensorIso`) and `F(f)` for the
opening of a natural map (`carrierHom`). A natural map `g : P ⊗ Q → Q ⊗ P` opens to
`Φ g Φ⁻¹ : F(P) ⊗ F(Q) → F(Q) ⊗ F(P)` (`tensorOpened`). The comparison is natural for opened maps
(`carrierTensorIso_natural`) and associative (`carrierTensorIso_assoc'`); so every product square
of `g` for the product `μ` of a carrier is the same square of `tensorOpened g` with the opened
product `Φ F(μ)`, and, when the comparison is unital for a unit comparison `U : 1 ≅ F(ℂ)`
(`carrierTensorIso_leftUnit'`, `carrierTensorIso_rightUnit'`, with `U` the unit comparison
`unitCarrierIso`), every unit square of `g` for a unit `u` is the same
square with the opened unit `U F(u)`:

* `tensorOpened_mulNatural`, `tensorOpened_unitFlip`: the squares for the passing carrier `P`;
* `tensorOpened_throughMul`, `tensorOpened_throughUnit`: the squares for the carrier `Q` passed
  through;
* `tensorOpenedPassage`: a unitary `g` opens to a unitary passage.

The proof moves the comparisons through each side: both sides become
`Ψ F(m) Φ⁻¹` with `Ψ` the comparison of a word of three letters and `m` a product of matrices, and
the matrix square identifies the two `m`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

/-- The component `V Vᴴ` passes the compressed passage of a carrier. -/
abbrev CPass (V : Matrix (Fin k) (Fin r) ℂ) {X : Type} [Fintype X] [DecidableEq X]
    (P : F.Carrier X) : Prop :=
  PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ)

/-- The opening `F(P)` of a carrier at a passing component. -/
abbrev FO {X : Type} [Fintype X] [DecidableEq X] (P : F.Carrier X) (pP : CPass R V P) :
    BimCat (cornerRefFrobenius hV) :=
  (carrierData R P hV hp pP).letter

variable {X Y X' Y' W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] [Fintype W] [DecidableEq W]

/-- The opening of the identity carrier map is the identity. -/
theorem carrierHom_id (P : F.Carrier X) (pP : CPass R V P) :
    carrierHom R hV hp (Carrier.Hom.id P) pP pP = 𝟙 _ :=
  OpenedCarrierData.openedHom_id _

/-- Openings of carrier maps compose. -/
theorem carrierHom_comp {P : F.Carrier X} {Q : F.Carrier Y} {S : F.Carrier W} {f : Matrix Y X ℂ}
    {g : Matrix W Y ℂ} (hf : Carrier.Hom P Q f) (hg : Carrier.Hom Q S g) (pP : CPass R V P)
    (pQ : CPass R V Q) (pS : CPass R V S) :
    carrierHom R hV hp hf pP pQ ≫ carrierHom R hV hp hg pQ pS =
      carrierHom R hV hp (hf.comp hg) pP pS :=
  OpenedCarrierData.openedHom_comp _ _

/-- The opening of a carrier map depends only on its matrix. -/
theorem carrierHom_congr {P : F.Carrier X} {Q : F.Carrier Y} {f f' : Matrix Y X ℂ}
    (hf : Carrier.Hom P Q f) (hf' : Carrier.Hom P Q f') (e : f = f') (pP : CPass R V P)
    (pQ : CPass R V Q) : carrierHom R hV hp hf pP pQ = carrierHom R hV hp hf' pP pQ := by
  subst e; rfl

/-- The comparison of a right-bracketed word of three letters. -/
def tripleR {Z : Type} [Fintype Z] [DecidableEq Z] (P : F.Carrier X) (Q : F.Carrier Y)
    (S : F.Carrier Z) (pP : CPass R V P) (pQ : CPass R V Q) (pS : CPass R V S)
    (pQS : CPass R V (Q.tensor S)) (pP_QS : CPass R V (P.tensor (Q.tensor S))) :
    FO R hV hp P pP ⊗ (FO R hV hp Q pQ ⊗ FO R hV hp S pS) ⟶ FO R hV hp (P.tensor (Q.tensor S)) pP_QS :=
  (FO R hV hp P pP ◁ (carrierTensorIso R Q S hV hp pQ pS pQS).hom) ≫
    (carrierTensorIso R P (Q.tensor S) hV hp pP pQS pP_QS).hom

/-- The comparison of a left-bracketed word of three letters. -/
def tripleL {Z : Type} [Fintype Z] [DecidableEq Z] (P : F.Carrier X) (Q : F.Carrier Y)
    (S : F.Carrier Z) (pP : CPass R V P) (pQ : CPass R V Q) (pS : CPass R V S)
    (pPQ : CPass R V (P.tensor Q)) (pPQ_S : CPass R V ((P.tensor Q).tensor S)) :
    (FO R hV hp P pP ⊗ FO R hV hp Q pQ) ⊗ FO R hV hp S pS ⟶ FO R hV hp ((P.tensor Q).tensor S) pPQ_S :=
  ((carrierTensorIso R P Q hV hp pP pQ pPQ).hom ▷ FO R hV hp S pS) ≫
    (carrierTensorIso R (P.tensor Q) S hV hp pPQ pS pPQ_S).hom

/-- **The opening of a natural map between tensor carriers**, read on the tensor products of the
openings: `Φ F(g) Φ⁻¹`. -/
def tensorOpened {P : F.Carrier X} {Q : F.Carrier Y} {P' : F.Carrier X'} {Q' : F.Carrier Y'}
    {g : Matrix (X' × Y') (X × Y) ℂ} (hg : Carrier.Hom (P.tensor Q) (P'.tensor Q') g)
    (pP : CPass R V P) (pQ : CPass R V Q) (pPQ : CPass R V (P.tensor Q)) (pP' : CPass R V P')
    (pQ' : CPass R V Q') (pP'Q' : CPass R V (P'.tensor Q')) :
    FO R hV hp P pP ⊗ FO R hV hp Q pQ ⟶ FO R hV hp P' pP' ⊗ FO R hV hp Q' pQ' :=
  (carrierTensorIso R P Q hV hp pP pQ pPQ).hom ≫ carrierHom R hV hp hg pPQ pP'Q' ≫
    (carrierTensorIso R P' Q' hV hp pP' pQ' pP'Q').inv

section Push

variable {R hV hp}


/-- Naturality on the right factor. -/
theorem nat_right (P : F.Carrier X) {Q : F.Carrier Y} {Q' : F.Carrier Y'} {g : Matrix Y' Y ℂ}
    (hg : Carrier.Hom Q Q' g) (pP : CPass R V P) (pQ : CPass R V Q) (pQ' : CPass R V Q')
    (pPQ : CPass R V (P.tensor Q)) (pPQ' : CPass R V (P.tensor Q')) :
    (FO R hV hp P pP ◁ carrierHom R hV hp hg pQ pQ') ≫ (carrierTensorIso R P Q' hV hp pP pQ' pPQ').hom =
      (carrierTensorIso R P Q hV hp pP pQ pPQ).hom ≫
        carrierHom R hV hp ((Carrier.Hom.id P).kron hg) pPQ pPQ' := by
  rw [carrierTensorIso_natural R hV hp (Carrier.Hom.id P) hg pP pQ pPQ pP pQ' pPQ', carrierHom_id,
    MonoidalCategory.id_tensorHom]

/-- Naturality on the left factor. -/
theorem nat_left {P : F.Carrier X} {P' : F.Carrier X'} (Q : F.Carrier Y) {f : Matrix X' X ℂ}
    (hf : Carrier.Hom P P' f) (pP : CPass R V P) (pP' : CPass R V P') (pQ : CPass R V Q)
    (pPQ : CPass R V (P.tensor Q)) (pP'Q : CPass R V (P'.tensor Q)) :
    (carrierHom R hV hp hf pP pP' ▷ FO R hV hp Q pQ) ≫ (carrierTensorIso R P' Q hV hp pP' pQ pP'Q).hom =
      (carrierTensorIso R P Q hV hp pP pQ pPQ).hom ≫
        carrierHom R hV hp (hf.kron (Carrier.Hom.id Q)) pPQ pP'Q := by
  rw [carrierTensorIso_natural R hV hp hf (Carrier.Hom.id Q) pP pQ pPQ pP' pQ pP'Q, carrierHom_id,
    MonoidalCategory.tensorHom_id]

/-- Pushing an opened map on the right two letters through the comparison of three letters. -/
theorem push_whiskerLeft (P : F.Carrier X) {Q : F.Carrier Y} {S : F.Carrier W} {Q' : F.Carrier X'}
    {S' : F.Carrier Y'} {g : Matrix (X' × Y') (Y × W) ℂ}
    (hg : Carrier.Hom (Q.tensor S) (Q'.tensor S') g) (pP : CPass R V P) (pQ : CPass R V Q)
    (pS : CPass R V S) (pQS : CPass R V (Q.tensor S)) (pQ' : CPass R V Q') (pS' : CPass R V S')
    (pQS' : CPass R V (Q'.tensor S')) (pP_QS : CPass R V (P.tensor (Q.tensor S)))
    (pP_QS' : CPass R V (P.tensor (Q'.tensor S'))) :
    (FO R hV hp P pP ◁ tensorOpened R hV hp hg pQ pS pQS pQ' pS' pQS') ≫
        tripleR R hV hp P Q' S' pP pQ' pS' pQS' pP_QS' =
      tripleR R hV hp P Q S pP pQ pS pQS pP_QS ≫
        carrierHom R hV hp ((Carrier.Hom.id P).kron hg) pP_QS pP_QS' := by
  unfold tensorOpened tripleR
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc _ (carrierTensorIso R Q' S' hV hp pQ' pS' pQS').inv,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    nat_right P hg pP pQS pQS' pP_QS pP_QS']

/-- Pushing an opened map on the left two letters through the comparison of three letters. -/
theorem push_whiskerRight {P : F.Carrier X} {Q : F.Carrier Y} (S : F.Carrier W) {P' : F.Carrier X'}
    {Q' : F.Carrier Y'} {g : Matrix (X' × Y') (X × Y) ℂ}
    (hg : Carrier.Hom (P.tensor Q) (P'.tensor Q') g) (pP : CPass R V P) (pQ : CPass R V Q)
    (pPQ : CPass R V (P.tensor Q)) (pP' : CPass R V P') (pQ' : CPass R V Q')
    (pPQ' : CPass R V (P'.tensor Q')) (pS : CPass R V S) (pPQ_S : CPass R V ((P.tensor Q).tensor S))
    (pPQ_S' : CPass R V ((P'.tensor Q').tensor S)) :
    (tensorOpened R hV hp hg pP pQ pPQ pP' pQ' pPQ' ▷ FO R hV hp S pS) ≫
        tripleL R hV hp P' Q' S pP' pQ' pS pPQ' pPQ_S' =
      tripleL R hV hp P Q S pP pQ pS pPQ pPQ_S ≫
        carrierHom R hV hp (hg.kron (Carrier.Hom.id S)) pPQ_S pPQ_S' := by
  unfold tensorOpened tripleL
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc (carrierTensorIso R P' Q' hV hp pP' pQ' pPQ').inv,
    Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
    nat_left S hg pPQ pPQ' pS pPQ_S pPQ_S']

/-- An opened product on the right two letters, pushed through the comparisons. -/
theorem push_mulRight (P : F.Carrier X) {Q : F.Carrier Y} {S : F.Carrier W} {T : F.Carrier X'}
    {μ : Matrix X' (Y × W) ℂ} (hμ : Carrier.Hom (Q.tensor S) T μ) (pP : CPass R V P)
    (pQ : CPass R V Q) (pS : CPass R V S) (pQS : CPass R V (Q.tensor S)) (pT : CPass R V T)
    (pP_QS : CPass R V (P.tensor (Q.tensor S))) (pPT : CPass R V (P.tensor T)) :
    (FO R hV hp P pP ◁ ((carrierTensorIso R Q S hV hp pQ pS pQS).hom ≫
        carrierHom R hV hp hμ pQS pT)) ≫ (carrierTensorIso R P T hV hp pP pT pPT).hom =
      tripleR R hV hp P Q S pP pQ pS pQS pP_QS ≫
        carrierHom R hV hp ((Carrier.Hom.id P).kron hμ) pP_QS pPT := by
  unfold tripleR
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, nat_right P hμ pP pQS pT pP_QS pPT,
    Category.assoc]

/-- An opened product on the left two letters, pushed through the comparisons. -/
theorem push_mulLeft {P : F.Carrier X} {Q : F.Carrier Y} (S : F.Carrier W) {T : F.Carrier X'}
    {μ : Matrix X' (X × Y) ℂ} (hμ : Carrier.Hom (P.tensor Q) T μ) (pP : CPass R V P)
    (pQ : CPass R V Q) (pPQ : CPass R V (P.tensor Q)) (pT : CPass R V T) (pS : CPass R V S)
    (pPQ_S : CPass R V ((P.tensor Q).tensor S)) (pTS : CPass R V (T.tensor S)) :
    (((carrierTensorIso R P Q hV hp pP pQ pPQ).hom ≫ carrierHom R hV hp hμ pPQ pT) ▷
        FO R hV hp S pS) ≫ (carrierTensorIso R T S hV hp pT pS pTS).hom =
      tripleL R hV hp P Q S pP pQ pS pPQ pPQ_S ≫
        carrierHom R hV hp (hμ.kron (Carrier.Hom.id S)) pPQ_S pTS := by
  unfold tripleL
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, nat_left S hμ pPQ pT pS pPQ_S pTS,
    Category.assoc]

end Push

section Assoc

variable {R hV hp}


/-- The inverse associator carries the left comparison to the right one. -/
theorem push_assocInv (P : F.Carrier X) (Q : F.Carrier Y) (S : F.Carrier W) (pP : CPass R V P)
    (pQ : CPass R V Q) (pS : CPass R V S) (pPQ : CPass R V (P.tensor Q))
    (pQS : CPass R V (Q.tensor S)) (pPQ_S : CPass R V ((P.tensor Q).tensor S))
    (pP_QS : CPass R V (P.tensor (Q.tensor S))) :
    (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp S pS)).inv ≫
        tripleL R hV hp P Q S pP pQ pS pPQ pPQ_S =
      tripleR R hV hp P Q S pP pQ pS pQS pP_QS ≫
        carrierHom R hV hp (Carrier.Hom.assoc P Q S) pP_QS pPQ_S := by
  unfold tripleL tripleR
  rw [← carrierTensorIso_assoc' R hV hp P Q S pP pQ pS pPQ pQS pPQ_S pP_QS]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The associator carries the right comparison to the left one. -/
theorem push_assoc (P : F.Carrier X) (Q : F.Carrier Y) (S : F.Carrier W) (pP : CPass R V P)
    (pQ : CPass R V Q) (pS : CPass R V S) (pPQ : CPass R V (P.tensor Q))
    (pQS : CPass R V (Q.tensor S)) (pPQ_S : CPass R V ((P.tensor Q).tensor S))
    (pP_QS : CPass R V (P.tensor (Q.tensor S))) :
    (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp S pS)).hom ≫
        tripleR R hV hp P Q S pP pQ pS pQS pP_QS =
      tripleL R hV hp P Q S pP pQ pS pPQ pPQ_S ≫
        carrierHom R hV hp (Carrier.Hom.assoc P Q S).adjoint pPQ_S pP_QS := by
  have e : carrierHom R hV hp (Carrier.Hom.assoc P Q S) pP_QS pPQ_S ≫
      carrierHom R hV hp (Carrier.Hom.assoc P Q S).adjoint pPQ_S pP_QS = 𝟙 _ := by
    rw [carrierHom_comp, carrierHom_congr R hV hp _ (Carrier.Hom.id _) assocMat_conjTranspose_mul,
      carrierHom_id]
  calc (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp S pS)).hom ≫
        tripleR R hV hp P Q S pP pQ pS pQS pP_QS
      = (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp S pS)).hom ≫
          (tripleR R hV hp P Q S pP pQ pS pQS pP_QS ≫
            carrierHom R hV hp (Carrier.Hom.assoc P Q S) pP_QS pPQ_S) ≫
          carrierHom R hV hp (Carrier.Hom.assoc P Q S).adjoint pPQ_S pP_QS := by
        rw [Category.assoc, e, Category.comp_id]
    _ = _ := by
        rw [← push_assocInv P Q S pP pQ pS pPQ pQS pPQ_S pP_QS, Category.assoc,
          Iso.hom_inv_id_assoc]

end Assoc


/-- Openings of carrier maps compose, in composite form. -/
theorem carrierHom_comp_assoc {P : F.Carrier X} {Q : F.Carrier Y} {S : F.Carrier W}
    {f : Matrix Y X ℂ} {g : Matrix W Y ℂ} (hf : Carrier.Hom P Q f) (hg : Carrier.Hom Q S g)
    (pP : CPass R V P) (pQ : CPass R V Q) (pS : CPass R V S) {Z : BimCat (cornerRefFrobenius hV)}
    (h : FO R hV hp S pS ⟶ Z) :
    carrierHom R hV hp hf pP pQ ≫ carrierHom R hV hp hg pQ pS ≫ h =
      carrierHom R hV hp (hf.comp hg) pP pS ≫ h := by
  rw [← Category.assoc, carrierHom_comp]

section Squares

variable {R hV hp}


/-- **The product square of the passing carrier** (Lemma 13.19): if `g : P ⊗ Q → Q ⊗ P` is
natural for the product `μ` of `P` at the matrix level, its opening is natural for the opened
product `Φ F(μ)`. -/
theorem tensorOpened_mulNatural {P : F.Carrier X} {Q : F.Carrier Y} {μ : Matrix X (X × X) ℂ}
    {g : Matrix (Y × X) (X × Y) ℂ} (hμ : Carrier.Hom (P.tensor P) P μ)
    (hg : Carrier.Hom (P.tensor Q) (Q.tensor P) g) (pP : CPass R V P) (pQ : CPass R V Q)
    (pPQ : CPass R V (P.tensor Q)) (pQP : CPass R V (Q.tensor P)) (pPP : CPass R V (P.tensor P))
    (pP_PQ : CPass R V (P.tensor (P.tensor Q))) (pPP_Q : CPass R V ((P.tensor P).tensor Q))
    (pP_QP : CPass R V (P.tensor (Q.tensor P))) (pPQ_P : CPass R V ((P.tensor Q).tensor P))
    (pQ_PP : CPass R V (Q.tensor (P.tensor P))) (pQP_P : CPass R V ((Q.tensor P).tensor P))
    (hmat : g * (μ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ μ) * (Carrier.assocMat Y X X)ᴴ * (g ⊗ₖ (1 : Matrix X X ℂ)) *
        Carrier.assocMat X Y X * ((1 : Matrix X X ℂ) ⊗ₖ g) * (Carrier.assocMat X X Y)ᴴ) :
    (((carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP) ▷
        FO R hV hp Q pQ) ≫ tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP =
      (α_ (FO R hV hp P pP) (FO R hV hp P pP) (FO R hV hp Q pQ)).hom ≫
        (FO R hV hp P pP ◁ tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP) ≫
        (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp P pP)).inv ≫
        (tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP ▷ FO R hV hp P pP) ≫
        (α_ (FO R hV hp Q pQ) (FO R hV hp P pP) (FO R hV hp P pP)).hom ≫
        (FO R hV hp Q pQ ◁ ((carrierTensorIso R P P hV hp pP pP pPP).hom ≫
          carrierHom R hV hp hμ pPP pP)) := by
  apply (cancel_mono (carrierTensorIso R Q P hV hp pQ pP pQP).hom).mp
  have lhs : ((((carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP) ▷
      FO R hV hp Q pQ) ≫ tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP) ≫
      (carrierTensorIso R Q P hV hp pQ pP pQP).hom =
      tripleL R hV hp P P Q pP pP pQ pPP pPP_Q ≫
        carrierHom R hV hp ((hμ.kron (Carrier.Hom.id Q)).comp hg) pPP_Q pQP := by
    unfold tensorOpened
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% (push_mulLeft Q hμ pP pP pPP pP pQ pPP_Q pPQ), carrierHom_comp]
  rw [lhs]
  simp only [Category.assoc]
  rw [push_mulRight Q hμ pQ pP pP pPP pP pQ_PP pQP,
    reassoc_of% (push_assoc Q P P pQ pP pP pQP pPP pQP_P pQ_PP),
    reassoc_of% (push_whiskerRight P hg pP pQ pPQ pQ pP pQP pP pPQ_P pQP_P),
    reassoc_of% (push_assocInv P Q P pP pQ pP pPQ pQP pPQ_P pP_QP),
    reassoc_of% (push_whiskerLeft P hg pP pP pQ pPQ pQ pP pQP pP_PQ pP_QP),
    reassoc_of% (push_assoc P P Q pP pP pQ pPP pPQ pPP_Q pP_PQ)]
  simp only [carrierHom_comp]
  congr 1
  apply carrierHom_congr
  rw [hmat]


/-- **The square of the carrier passed through, for its product** (Lemma 13.19). -/
theorem tensorOpened_throughMul {P : F.Carrier X} {Q : F.Carrier Y} {ν : Matrix Y (Y × Y) ℂ}
    {g : Matrix (Y × X) (X × Y) ℂ} (hν : Carrier.Hom (Q.tensor Q) Q ν)
    (hg : Carrier.Hom (P.tensor Q) (Q.tensor P) g) (pP : CPass R V P) (pQ : CPass R V Q)
    (pPQ : CPass R V (P.tensor Q)) (pQP : CPass R V (Q.tensor P)) (pQQ : CPass R V (Q.tensor Q))
    (pP_QQ : CPass R V (P.tensor (Q.tensor Q))) (pPQ_Q : CPass R V ((P.tensor Q).tensor Q))
    (pQ_PQ : CPass R V (Q.tensor (P.tensor Q))) (pQP_Q : CPass R V ((Q.tensor P).tensor Q))
    (pQ_QP : CPass R V (Q.tensor (Q.tensor P))) (pQQ_P : CPass R V ((Q.tensor Q).tensor P))
    (hmat : g * ((1 : Matrix X X ℂ) ⊗ₖ ν) =
      (ν ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat Y Y X * ((1 : Matrix Y Y ℂ) ⊗ₖ g) *
        (Carrier.assocMat Y X Y)ᴴ * (g ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat X Y Y) :
    (FO R hV hp P pP ◁ ((carrierTensorIso R Q Q hV hp pQ pQ pQQ).hom ≫
        carrierHom R hV hp hν pQQ pQ)) ≫ tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP =
      (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp Q pQ)).inv ≫
        (tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP ▷ FO R hV hp Q pQ) ≫
        (α_ (FO R hV hp Q pQ) (FO R hV hp P pP) (FO R hV hp Q pQ)).hom ≫
        (FO R hV hp Q pQ ◁ tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP) ≫
        (α_ (FO R hV hp Q pQ) (FO R hV hp Q pQ) (FO R hV hp P pP)).inv ≫
        (((carrierTensorIso R Q Q hV hp pQ pQ pQQ).hom ≫ carrierHom R hV hp hν pQQ pQ) ▷
          FO R hV hp P pP) := by
  apply (cancel_mono (carrierTensorIso R Q P hV hp pQ pP pQP).hom).mp
  have lhs : ((FO R hV hp P pP ◁ ((carrierTensorIso R Q Q hV hp pQ pQ pQQ).hom ≫
      carrierHom R hV hp hν pQQ pQ)) ≫ tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP) ≫
      (carrierTensorIso R Q P hV hp pQ pP pQP).hom =
      tripleR R hV hp P Q Q pP pQ pQ pQQ pP_QQ ≫
        carrierHom R hV hp (((Carrier.Hom.id P).kron hν).comp hg) pP_QQ pQP := by
    unfold tensorOpened
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% (push_mulRight P hν pP pQ pQ pQQ pQ pP_QQ pPQ), carrierHom_comp]
  rw [lhs]
  simp only [Category.assoc]
  rw [push_mulLeft P hν pQ pQ pQQ pQ pP pQQ_P pQP,
    reassoc_of% (push_assocInv Q Q P pQ pQ pP pQQ pQP pQQ_P pQ_QP),
    reassoc_of% (push_whiskerLeft Q hg pQ pP pQ pPQ pQ pP pQP pQ_PQ pQ_QP),
    reassoc_of% (push_assoc Q P Q pQ pP pQ pQP pPQ pQP_Q pQ_PQ),
    reassoc_of% (push_whiskerRight Q hg pP pQ pPQ pQ pP pQP pQ pPQ_Q pQP_Q),
    reassoc_of% (push_assocInv P Q Q pP pQ pQ pPQ pQQ pPQ_Q pP_QQ)]
  simp only [carrierHom_comp]
  congr 1
  apply carrierHom_congr
  rw [hmat]

end Squares

section Braid

variable {R hV hp}

/-- `tripleR R hV hp P Q S pP pQ pS pQS pP_QS` is an isomorphism. -/
instance tripleR_isIso {Z : Type} [Fintype Z] [DecidableEq Z] (P : F.Carrier X) (Q : F.Carrier Y)
    (S : F.Carrier Z) (pP : CPass R V P) (pQ : CPass R V Q) (pS : CPass R V S)
    (pQS : CPass R V (Q.tensor S)) (pP_QS : CPass R V (P.tensor (Q.tensor S))) :
    IsIso (tripleR R hV hp P Q S pP pQ pS pQS pP_QS) := by
  unfold tripleR; infer_instance

/-- **The braid of three opened passages from the braid of the matrices** (Lemma 13.19). -/
theorem tensorOpened_braid {P : F.Carrier X} {Q : F.Carrier Y} {r : Matrix (X × X) (X × X) ℂ}
    {s : Matrix (Y × X) (X × Y) ℂ} {u : Matrix (X × Y) (Y × X) ℂ}
    (hr : Carrier.Hom (P.tensor P) (P.tensor P) r) (hs : Carrier.Hom (P.tensor Q) (Q.tensor P) s)
    (hu : Carrier.Hom (Q.tensor P) (P.tensor Q) u) (pP : CPass R V P) (pQ : CPass R V Q)
    (pPQ : CPass R V (P.tensor Q)) (pQP : CPass R V (Q.tensor P)) (pPP : CPass R V (P.tensor P))
    (pP_PQ : CPass R V (P.tensor (P.tensor Q))) (pPP_Q : CPass R V ((P.tensor P).tensor Q))
    (pP_QP : CPass R V (P.tensor (Q.tensor P))) (pPQ_P : CPass R V ((P.tensor Q).tensor P))
    (pQ_PP : CPass R V (Q.tensor (P.tensor P))) (pQP_P : CPass R V ((Q.tensor P).tensor P))
    (hmat : ((1 : Matrix X X ℂ) ⊗ₖ s) * (Carrier.assocMat X X Y)ᴴ * (r ⊗ₖ (1 : Matrix Y Y ℂ)) *
        Carrier.assocMat X X Y * ((1 : Matrix X X ℂ) ⊗ₖ u) =
      (Carrier.assocMat X Y X)ᴴ * (u ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat Y X X *
        ((1 : Matrix Y Y ℂ) ⊗ₖ r) * (Carrier.assocMat Y X X)ᴴ * (s ⊗ₖ (1 : Matrix X X ℂ)) *
        Carrier.assocMat X Y X) :
    (FO R hV hp P pP ◁ tensorOpened R hV hp hu pQ pP pQP pP pQ pPQ) ≫
        (α_ (FO R hV hp P pP) (FO R hV hp P pP) (FO R hV hp Q pQ)).inv ≫
        (tensorOpened R hV hp hr pP pP pPP pP pP pPP ▷ FO R hV hp Q pQ) ≫
        (α_ (FO R hV hp P pP) (FO R hV hp P pP) (FO R hV hp Q pQ)).hom ≫
        (FO R hV hp P pP ◁ tensorOpened R hV hp hs pP pQ pPQ pQ pP pQP) =
      (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp P pP)).inv ≫
        (tensorOpened R hV hp hs pP pQ pPQ pQ pP pQP ▷ FO R hV hp P pP) ≫
        (α_ (FO R hV hp Q pQ) (FO R hV hp P pP) (FO R hV hp P pP)).hom ≫
        (FO R hV hp Q pQ ◁ tensorOpened R hV hp hr pP pP pPP pP pP pPP) ≫
        (α_ (FO R hV hp Q pQ) (FO R hV hp P pP) (FO R hV hp P pP)).inv ≫
        (tensorOpened R hV hp hu pQ pP pQP pP pQ pPQ ▷ FO R hV hp P pP) ≫
        (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp P pP)).hom := by
  apply (cancel_mono (tripleR R hV hp P Q P pP pQ pP pQP pP_QP)).mp
  simp only [Category.assoc]
  rw [push_whiskerLeft P hs pP pP pQ pPQ pQ pP pQP pP_PQ pP_QP,
    reassoc_of% (push_assoc P P Q pP pP pQ pPP pPQ pPP_Q pP_PQ),
    reassoc_of% (push_whiskerRight Q hr pP pP pPP pP pP pPP pQ pPP_Q pPP_Q),
    reassoc_of% (push_assocInv P P Q pP pP pQ pPP pPQ pPP_Q pP_PQ),
    reassoc_of% (push_whiskerLeft P hu pP pQ pP pQP pP pQ pPQ pP_QP pP_PQ),
    push_assoc P Q P pP pQ pP pPQ pQP pPQ_P pP_QP,
    reassoc_of% (push_whiskerRight P hu pQ pP pQP pP pQ pPQ pP pQP_P pPQ_P),
    reassoc_of% (push_assocInv Q P P pQ pP pP pQP pPP pQP_P pQ_PP),
    reassoc_of% (push_whiskerLeft Q hr pQ pP pP pPP pP pP pPP pQ_PP pQ_PP),
    reassoc_of% (push_assoc Q P P pQ pP pP pQP pPP pQP_P pQ_PP),
    reassoc_of% (push_whiskerRight P hs pP pQ pPQ pQ pP pQP pP pPQ_P pQP_P),
    reassoc_of% (push_assocInv P Q P pP pQ pP pPQ pQP pPQ_P pP_QP)]
  simp only [carrierHom_comp]
  congr 1
  apply carrierHom_congr
  simp only [Matrix.mul_assoc] at hmat ⊢
  exact hmat

end Braid

section Units

variable {R hV hp}

variable (pU : CPass R V (Carrier.unitC F))

/-- **The unit flip of the passing carrier** (Lemma 13.19). -/
theorem tensorOpened_unitFlip {P : F.Carrier X} {Q : F.Carrier Y} {u : Matrix X Unit ℂ}
    {g : Matrix (Y × X) (X × Y) ℂ} (hu : Carrier.Hom (Carrier.unitC F) P u)
    (hg : Carrier.Hom (P.tensor Q) (Q.tensor P) g) (pP : CPass R V P) (pQ : CPass R V Q)
    (pPQ : CPass R V (P.tensor Q)) (pQP : CPass R V (Q.tensor P))
    (pUQ : CPass R V ((Carrier.unitC F).tensor Q)) (pQU : CPass R V (Q.tensor (Carrier.unitC F)))
    (hmat : g * ((u ⊗ₖ (1 : Matrix Y Y ℂ)) * (Carrier.leftUnitorMat Y)ᴴ) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ u) * (Carrier.rightUnitorMat Y)ᴴ) :
    (λ_ (FO R hV hp Q pQ)).inv ≫ (((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hu pU pP) ▷ FO R hV hp Q pQ) ≫
        tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP =
      (ρ_ (FO R hV hp Q pQ)).inv ≫ (FO R hV hp Q pQ ◁ ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hu pU pP)) := by
  apply (cancel_mono (carrierTensorIso R Q P hV hp pQ pP pQP).hom).mp
  unfold tensorOpened
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% (nat_left Q hu pU pP pQ pUQ pPQ), reassoc_of% (carrierTensorIso_leftUnit' R hV hp Q pU pQ pUQ),
    nat_right Q hu pQ pU pP pQU pQP, reassoc_of% (carrierTensorIso_rightUnit' R hV hp Q pU pQ pQU), carrierHom_comp_assoc,
    carrierHom_comp, carrierHom_comp]
  apply carrierHom_congr
  rw [← hmat]

/-- **The unit square of the carrier passed through** (Lemma 13.19). -/
theorem tensorOpened_throughUnit {P : F.Carrier X} {Q : F.Carrier Y} {v : Matrix Y Unit ℂ}
    {g : Matrix (Y × X) (X × Y) ℂ} (hv : Carrier.Hom (Carrier.unitC F) Q v)
    (hg : Carrier.Hom (P.tensor Q) (Q.tensor P) g) (pP : CPass R V P) (pQ : CPass R V Q)
    (pPQ : CPass R V (P.tensor Q)) (pQP : CPass R V (Q.tensor P))
    (pUP : CPass R V ((Carrier.unitC F).tensor P)) (pPU : CPass R V (P.tensor (Carrier.unitC F)))
    (hmat : g * (((1 : Matrix X X ℂ) ⊗ₖ v) * (Carrier.rightUnitorMat X)ᴴ) =
      (v ⊗ₖ (1 : Matrix X X ℂ)) * (Carrier.leftUnitorMat X)ᴴ) :
    (ρ_ (FO R hV hp P pP)).inv ≫ (FO R hV hp P pP ◁ ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hv pU pQ)) ≫
        tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP =
      (λ_ (FO R hV hp P pP)).inv ≫ (((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hv pU pQ) ▷ FO R hV hp P pP) := by
  apply (cancel_mono (carrierTensorIso R Q P hV hp pQ pP pQP).hom).mp
  unfold tensorOpened
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% (nat_right P hv pP pU pQ pPU pPQ), reassoc_of% (carrierTensorIso_rightUnit' R hV hp P pU pP pPU),
    nat_left P hv pU pQ pP pUP pQP, reassoc_of% (carrierTensorIso_leftUnit' R hV hp P pU pP pUP), carrierHom_comp_assoc,
    carrierHom_comp, carrierHom_comp]
  apply carrierHom_congr
  rw [← hmat]

end Units

/-- The adjoint of the opening of a carrier map is the opening of its adjoint. -/
theorem adj_carrierHom {P : F.Carrier X} {Q : F.Carrier Y} {f : Matrix Y X ℂ}
    (hf : Carrier.Hom P Q f) (pP : CPass R V P) (pQ : CPass R V Q) :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (carrierHom R hV hp hf pP pQ) =
      carrierHom R hV hp hf.adjoint pQ pP :=
  OpenedCarrierData.adj_openedHom _

/-- **A unitary natural map opens to a unitary passage.** -/
def tensorOpenedPassage {P : F.Carrier X} {Q : F.Carrier Y} {g : Matrix (Y × X) (X × Y) ℂ}
    (hg : Carrier.Hom (P.tensor Q) (Q.tensor P) g) (hu₁ : gᴴ * g = 1) (hu₂ : g * gᴴ = 1)
    (pP : CPass R V P) (pQ : CPass R V Q) (pPQ : CPass R V (P.tensor Q))
    (pQP : CPass R V (Q.tensor P)) :
    Passage (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (FO R hV hp P pP)
      (FO R hV hp Q pQ) where
  map := tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP
  unitary_left := by
    have a : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        (tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP) =
        (carrierTensorIso R Q P hV hp pQ pP pQP).hom ≫ carrierHom R hV hp hg.adjoint pQP pPQ ≫
          (carrierTensorIso R P Q hV hp pP pQ pPQ).inv := by
      unfold tensorOpened
      simp only [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp,
        Category.assoc]
      erw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_adjoint,
        adj_carrierHom]
      rfl
    rw [a]
    unfold tensorOpened
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [carrierHom_comp_assoc, carrierHom_congr R hV hp _ (Carrier.Hom.id _) hu₁, carrierHom_id,
      Category.id_comp, Iso.hom_inv_id]
  unitary_right := by
    have a : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        (tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP) =
        (carrierTensorIso R Q P hV hp pQ pP pQP).hom ≫ carrierHom R hV hp hg.adjoint pQP pPQ ≫
          (carrierTensorIso R P Q hV hp pP pQ pPQ).inv := by
      unfold tensorOpened
      simp only [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp,
        Category.assoc]
      erw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_adjoint,
        adj_carrierHom]
      rfl
    rw [a]
    unfold tensorOpened
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [carrierHom_comp_assoc, carrierHom_congr R hV hp _ (Carrier.Hom.id _) hu₂, carrierHom_id,
      Category.id_comp, Iso.hom_inv_id]

end SymPlGH.Evaluation.Odd.Fine
