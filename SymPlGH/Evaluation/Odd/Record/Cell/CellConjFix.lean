module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSquareConj
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireSeed
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTransportTensor
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCupCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The conjugation-fixed transports at the cell (Section 15)

Lemma 15.16 (the realized unit is the coevaluation with the unit inserted, cut at the
positions), Lemma 15.17 (the base change: the transport `F_B(f) = 1_B ⊗ f`), Lemma 13.27
(the slot action `α_g`).

At the cell of a support pair, for the transport `cellTransportE` of the maps of the words with projection letters:

* `TFix`: a matrix fixed by the conjugation by every slot action; the fixed matrices are closed under products,
  adjoints and the two tensor rules, and contain the openings `1 ⊗ G`;
* `cellTransportE_of_read`: an actual map reading as an opening `1 ⊗ G` at the cell transports to `1 ⊗ G`;
* the transports of composites, tensor products and whiskerings of maps with fixed transports, and of the identities,
  unitors and associators of words with unitary isometries into their base words, are fixed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Decision.Spaces

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.ExtCY_2 Notation.AlphY Notation.CRY_2 Notation.RngY
  Notation.JCY_2 Notation.BWY Notation.YB Notation.PBY Notation.TUPY Notation.EWY Notation.FRY Notation.WTY
  Notation.CRcomp Notation.CRadj Notation.CRtens_CRid_etc Notation.CRwl Notation.CPmagic Notation.CLcoiso
  Notation.CWcoiso Notation.CTY Notation.CBaseY Notation.BBY Notation.JRY Notation.PUY Notation.CRluw
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
















/-! The readings at the cell used below, with the data of the cell. -/


























/-! ### The matrices fixed by the slot actions -/

/-- **A matrix fixed by the conjugation by every slot action.** -/
def TFix {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    (X : Matrix (Fin Y.O.k × Yb) (Fin Y.O.k × Ya) ℂ) : Prop :=
  ∀ g : SlotPerm (S.outer.slotCount Y.O.sort), kronConj (Y.O.res.α g) X = X

variable {Y}

section TFixLaws

variable {Ya Yb Yc : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype Yc]
  [DecidableEq Yc]

/-- Conjugation-fixed transports are closed under products. -/
theorem TFix.mul {A : Matrix (Fin Y.O.k × Yc) (Fin Y.O.k × Yb) ℂ} {B : Matrix (Fin Y.O.k × Yb) (Fin Y.O.k × Ya) ℂ}
    (hA : TFix Y A) (hB : TFix Y B) : TFix Y (A * B) := fun g => by
  rw [kronConj_mul (Fine.slotAct_adj_mul Y.O.res g), hA g, hB g]

/-- An opening `1 ⊗ G` is conjugation-fixed. -/
theorem TFix.opening (G : Matrix Yb Ya ℂ) : TFix Y ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ G) := fun g =>
  kronConj_opening (Y.O.res.α_unitary g) G

/-- The identity is conjugation-fixed. -/
theorem TFix.one : TFix Y (1 : Matrix (Fin Y.O.k × Ya) (Fin Y.O.k × Ya) ℂ) := fun g =>
  kronConj_one (Y.O.res.α_unitary g)

/-- Conjugation-fixed transports are closed under adjoints. -/
theorem TFix.adjoint {A : Matrix (Fin Y.O.k × Yb) (Fin Y.O.k × Ya) ℂ} (hA : TFix Y A) : TFix Y Aᴴ := fun g => by
  rw [← kronConj_adjoint, hA g]

/-- Conjugation-fixed transports are closed under scalar multiplication. -/
theorem TFix.smul {A : Matrix (Fin Y.O.k × Yb) (Fin Y.O.k × Ya) ℂ} (hA : TFix Y A) (c : ℂ) : TFix Y (c • A) :=
  fun g => by
    have h := hA g
    unfold kronConj at h ⊢
    rw [Matrix.mul_smul, Matrix.smul_mul, h]

/-- The conjugation by a member of the class of the frame readings fixes a fixed matrix. -/
theorem TFix.conj_class {A : Matrix (Fin Y.O.k × Yb) (Fin Y.O.k × Ya) ℂ} (hA : TFix Y A)
    {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} (hα : SlotConjClass Y α) : kronConj α A = A := by
  rcases hα with rfl | ⟨g, rfl⟩ | ⟨g₀, g₁, rfl⟩
  · exact kronConj_by_one A
  · exact hA g
  · rw [← kronConj_kronConj, hA g₁, hA g₀]

end TFixLaws

/-- Conjugation-fixed transports are closed under left tensoring with a word. -/
theorem TFix.ltensor {u v : Word (ShoreCharged ⊕ Bool)} (w : Word (ShoreCharged ⊕ Bool))
    {X : Matrix (Fin Y.O.k × Fine.wordTy (YB) v) (Fin Y.O.k × Fine.wordTy (YB) u) ℂ} (hX : TFix Y X) :
    TFix Y (Fine.ltensor Y.O.res (PBY) w X) := fun g => by
  rw [Fine.kronConj_ltensor_slot (R := Y.O.res) (P := PBY) g w X, hX g]

/-- Conjugation-fixed transports are closed under right tensoring with a word. -/
theorem TFix.rtensor {u v : Word (ShoreCharged ⊕ Bool)} (w : Word (ShoreCharged ⊕ Bool))
    {X : Matrix (Fin Y.O.k × Fine.wordTy (YB) v) (Fin Y.O.k × Fine.wordTy (YB) u) ℂ} (hX : TFix Y X) :
    TFix Y (Fine.rtensor w X) := fun g => by
  rw [Fine.kronConj_rtensor_slot (R := Y.O.res) g w X, hX g]

/-! ### The transports with fixed matrices -/

open scoped Notation.TEY

/-- **The transport takes adjoints to adjoints.** -/
theorem cellTransportE_adjoint' {u v : EWY} (φ : u ⟶ v) : (TEY) ((EDagY).adjoint φ) = ((TEY) φ)ᴴ := by
  unfold cellTransportE
  rw [← ReadWords.extHom_adjoint]
  exact (congrArg BimCat.mat (Fine.wordTransport_adj _)).trans (BimCat.mat_adj _)

/-- **An actual map reading as an opening at the cell transports to that opening.** -/
theorem cellTransportE_of_read {u v : EWY} {φ : u ⟶ v} (hφ : φ ∈ (EActY).actual)
    {G : Matrix (WTY v) (WTY u) ℂ} (hG : (CRY) φ = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ G) :
    (TEY) φ = (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ G := by
  have hφ' := ReadWords.extHom_actual (fun a => ((RngY) a).iso) (fun a => ((RngY) a).proj) _ hφ
  obtain ⟨Mb, -, hpo, -, g', hb, hgM, e⟩ := Fine.pairReads_pairRead hφ'
  have m := congrArg BimCat.mat e
  rw [Fine.mat_cmpHom_V] at m
  simp only [conjTranspose_one, one_kronecker_one, Matrix.mul_one] at m
  exact (m.trans (Matrix.one_mul _)).trans (hgM.trans (cmp_of_pairOpened hpo hG))

variable {u v w x : EWY}

/-- Maps with conjugation-fixed transports are closed under composition. -/
theorem tfix_comp {φ : u ⟶ v} {ψ : v ⟶ w} (hφ : TFix Y ((TEY) φ)) (hψ : TFix Y ((TEY) ψ)) :
    TFix Y ((TEY) (φ ≫ ψ)) := by
  rw [cellTransportE_comp]
  exact hψ.mul hφ

/-- Maps with conjugation-fixed transports are closed under tensor products. -/
theorem tfix_tensorHom {u' v' : EWY} {φ : u ⟶ v} {ψ : u' ⟶ v'} (hφ : TFix Y ((TEY) φ))
    (hψ : TFix Y ((TEY) ψ)) : TFix Y ((TEY) (φ ⊗ₘ ψ)) := by
  rw [cellTransportE_tensorHom]
  exact (hψ.ltensor _).mul (hφ.rtensor _)

/-- Identities of coisometric words have conjugation-fixed transports. -/
theorem tfix_id (hu : (JCY) u) : TFix Y ((TEY) (𝟙 u)) := by
  rw [cellTransportE_id_of_coiso Y hu]
  exact TFix.one

/-- Left whiskering keeps conjugation-fixed transports. -/
theorem tfix_whiskerLeft (hX : (JCY) x) {φ : u ⟶ v} (hφ : TFix Y ((TEY) φ)) : TFix Y ((TEY) (x ◁ φ)) := by
  rw [← MonoidalCategory.id_tensorHom]
  exact tfix_tensorHom (tfix_id hX) hφ

/-- Right whiskering keeps conjugation-fixed transports. -/
theorem tfix_whiskerRight (hX : (JCY) x) {φ : u ⟶ v} (hφ : TFix Y ((TEY) φ)) : TFix Y ((TEY) (φ ▷ x)) := by
  rw [← MonoidalCategory.tensorHom_id]
  exact tfix_tensorHom hφ (tfix_id hX)

/-- Adjoints keep conjugation-fixed transports. -/
theorem tfix_adjoint {φ : u ⟶ v} (hφ : TFix Y ((TEY) φ)) : TFix Y ((TEY) ((EDagY).adjoint φ)) := by
  rw [cellTransportE_adjoint']
  exact hφ.adjoint

/-- The inverse left unitor has a conjugation-fixed transport. -/
theorem tfix_leftUnitor_inv (hu : (JCY) u) : TFix Y ((TEY) (λ_ u).inv) := by
  rw [cellTransportE_leftUnitor_inv Y hu]
  exact (TFix.opening _).adjoint

/-- The inverse associator has a conjugation-fixed transport. -/
theorem tfix_associator_inv (hu : (JCY) u) (hv : (JCY) v) (hx : (JCY) x) : TFix Y ((TEY) (α_ u v x).inv) := by
  rw [cellTransportE_associator_inv Y hu hv hx]
  exact (TFix.opening _).adjoint

/-- The associator has a conjugation-fixed transport. -/
theorem tfix_associator_hom (hu : (JCY) u) (hv : (JCY) v) (hx : (JCY) x) : TFix Y ((TEY) (α_ u v x).hom) := by
  have h := tfix_adjoint (tfix_associator_inv hu hv hx)
  rwa [LiftDagger.adjoint_associator_inv (d := EDagY)] at h

/-- The inverse right unitor has a conjugation-fixed transport. -/
theorem tfix_rightUnitor_inv (hu : (JCY) u) : TFix Y ((TEY) (ρ_ u).inv) := by
  have ha : (ρ_ u).inv ∈ (EActY).actual := by
    have h := (EActY).adjoint_mem ((EActY).rightUnitor_mem u)
    rwa [LiftDagger.adjoint_rightUnitor_hom (d := EDagY)] at h
  rw [cellTransportE_of_read ha ((cellRead_rightUnitor_inv_wire Y hu).trans (conjTranspose_one_kron _))]
  exact TFix.opening _

/-- Identifications of objects have conjugation-fixed transports. -/
theorem tfix_eqToHom {u' : EWY} (e : u = u') (hu : (JCY) u) : TFix Y ((TEY) (eqToHom e)) := by
  subst e
  rw [eqToHom_refl]
  exact tfix_id hu

/-- An actual map read as an opening has a conjugation-fixed transport. -/
theorem tfix_of_read {φ : u ⟶ v} (hφ : φ ∈ (EActY).actual) {G : Matrix (WTY v) (WTY u) ℂ}
    (hG : (CRY) φ = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ G) : TFix Y ((TEY) φ) := by
  rw [cellTransportE_of_read hφ hG]
  exact TFix.opening _

end RNatCell

end SymPlGH.Evaluation.Odd.Record
