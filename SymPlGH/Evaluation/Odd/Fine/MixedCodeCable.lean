module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCodeCables
public import SymPlGH.Evaluation.Odd.Fine.PairCableProjection
public import SymPlGH.Evaluation.Odd.Fine.SHostExchange
public import SymPlGH.Evaluation.Odd.Structure.ShoreTwist
public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuumProducers
public import SymPlGH.Evaluation.Odd.Chains.CrossCutWord
public import SymPlGH.Evaluation.Odd.Chains.ProbeFineDescendTwo

/-!
# The code projections pass the mixed exchange cabled over their pairs (Section 15)

Section 13 (an actual projection fixing a vector passed literally commutes with the actual
unitary passages flipping it), Lemma 15.16.

For a unitary passage `g` of a strand `A` through a strand `B` passing the COPY coproduct and the unit of `A`, the cable
of `g` over the pair `A A` passes the vectorized identity `vec 1` of the pair (`cable_identity_of_cop`), so Lemma 13.3
anchored at `vec 1` makes every actual orthogonal projection of the pair fixing `vec 1` commute with the cable
(`pairCableMat_comm_of_cop`). The hypotheses on `g` are those of a placed exchange (the COPY law of the passing strand
by unitarity) and, for `gᴴ`, the COPY law of the passed strand (`throughCopy_of_second`).

* `ShoreMatrices.codeProj_cableMixed`: **the code projection of `D_L` passes the cable over the pair `D_L D_L` of the
  mixed exchange `τ : D_L ⊗ D_R → D_R ⊗ D_L`**;
* `ShoreMatrices.rightCodeProj_cableMixed`: **the conjugate code projection of `D_R` passes the cable over the pair
  `D_R D_R` of `τᴴ`**;
* `ShoreMatrices.shoreTwist_codeLeft`, `ShoreMatrices.shoreTwist_codeRight`: the openings (Lemma 13.19): the opened code
  projections pass the cable of the opened mixed exchange `shoreTwist` and of its adjoint;
* `cutTwist_passPair`, `ShoreMatrices.shoreCutTwist_codeLeft`, `ShoreMatrices.shoreCutTwist_codeRight`: the cuts: for
  central splits of `calA` and `calD` onto the action of a central `e` commuting with both, the cut of each opened code
  projection on both letters passes the cable of the cut of `shoreTwist` (of its adjoint for the mirror shore).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Kronecker

section CopyCable

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private theorem kron_mulVec_pair {I I' J J' : Type} [Fintype I] [Fintype J] (M₁ : Matrix I' I ℂ)
    (M₂ : Matrix J' J ℂ) (u : I → ℂ) (v : J → ℂ) :
    (M₁ ⊗ₖ M₂) *ᵥ (fun p : I × J => u p.1 * v p.2) = fun p => (M₁ *ᵥ u) p.1 * (M₂ *ᵥ v) p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The COPY coproduct of the unit vector is the vectorized identity. -/
theorem copy_mulVec_ones : coordinateCopy (C := A) *ᵥ (fun _ => (1 : ℂ)) = entries (1 : Matrix A A ℂ) := by
  funext ⟨a, a'⟩
  simp only [Matrix.mulVec, dotProduct, coordinateCopy, mul_one, entries, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : a = a'
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun c _ => by
      by_cases hc : a = c
      · subst hc
        simp [Ne.symm h]
      · simp [hc]

/-- **The cable over a pair of a passage passing the COPY coproduct and the unit of its passing strand passes the
vectorized identity of the pair.** -/
theorem cable_identity_of_cop (g : Matrix (B × A) (A × B) ℂ)
    (cop : successiveCablePassage g g * (coordinateCopy (C := A) ⊗ₖ (1 : Matrix B B ℂ)) =
      ((1 : Matrix B B ℂ) ⊗ₖ coordinateCopy (C := A)) * g)
    (uni : ∀ y : B → ℂ, g *ᵥ (fun p => (fun _ => (1 : ℂ)) p.1 * y p.2) = fun p => y p.1 * (fun _ => (1 : ℂ)) p.2)
    (x : B → ℂ) :
    successiveCablePassage g g *ᵥ (fun q => entries (1 : Matrix A A ℂ) q.1 * x q.2) =
      fun q => x q.1 * entries (1 : Matrix A A ℂ) q.2 := by
  have h1 : (coordinateCopy (C := A) ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ (fun p : A × B => (fun _ => (1 : ℂ)) p.1 * x p.2) =
      fun q => entries (1 : Matrix A A ℂ) q.1 * x q.2 := by
    rw [kron_mulVec_pair (coordinateCopy (C := A)) (1 : Matrix B B ℂ) (fun _ => (1 : ℂ)) x, copy_mulVec_ones,
      Matrix.one_mulVec]
  have h2 : ((1 : Matrix B B ℂ) ⊗ₖ coordinateCopy (C := A)) *ᵥ (fun p : B × A => x p.1 * (fun _ => (1 : ℂ)) p.2) =
      fun q => x q.1 * entries (1 : Matrix A A ℂ) q.2 := by
    rw [kron_mulVec_pair (1 : Matrix B B ℂ) (coordinateCopy (C := A)) x (fun _ => (1 : ℂ)), copy_mulVec_ones,
      Matrix.one_mulVec]
  rw [← h1, Matrix.mulVec_mulVec, cop, ← Matrix.mulVec_mulVec, uni x, h2]

/-- The blocks of the reversed passage sum to the identity: `∑_i gᴴ_(j,i) = 1`. -/
theorem adj_block_rowSum_of (g : Matrix (B × A) (A × B) ℂ) (iso : gᴴ * g = 1)
    (hostFlip : ∀ x : A → ℂ, g *ᵥ (fun p => x p.1 * (fun _ => (1 : ℂ)) p.2) =
      fun p => (fun _ => (1 : ℂ)) p.1 * x p.2) (j : B) :
    ∑ i, passageBlock gᴴ j i = 1 := by
  have h : ∀ x : A → ℂ, gᴴ *ᵥ (fun p => (fun _ => (1 : ℂ)) p.1 * x p.2) =
      fun p => x p.1 * (fun _ => (1 : ℂ)) p.2 := fun x => by
    rw [← hostFlip x, Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]
  ext c c'
  have e := congrFun (h (fun d => if d = c' then 1 else 0)) (c, j)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
  simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply]
  rw [e]

/-- The cable of the reversed passage over the pair passes every vector of the pair, fixing the unit of the passing
strand. -/
theorem adjCable_probeFlip_of (g : Matrix (B × A) (A × B) ℂ) (iso : gᴴ * g = 1)
    (hostFlip : ∀ x : A → ℂ, g *ᵥ (fun p => x p.1 * (fun _ => (1 : ℂ)) p.2) =
      fun p => (fun _ => (1 : ℂ)) p.1 * x p.2) (y : A × A → ℂ) :
    successiveCarrierPassage gᴴ gᴴ *ᵥ (fun p => (fun _ => (1 : ℂ)) p.1 * y p.2) =
      fun p => y p.1 * (fun _ => (1 : ℂ)) p.2 := by
  have rowE : ∀ (h : B) (c c' : A), ∑ i, passageBlock gᴴ h i c c' = (1 : Matrix A A ℂ) c c' :=
    fun h c c' => by
      have e := congrFun₂ (adj_block_rowSum_of g iso hostFlip h) c c'
      rwa [Matrix.sum_apply] at e
  have rowT : ∀ j, ∑ i, passageBlock (successiveCarrierPassage gᴴ gᴴ) j i = 1 := by
    intro j
    ext ⟨c₁, c₂⟩ ⟨c₁', c₂'⟩
    simp only [Matrix.sum_apply, passageBlock_successiveCarrierPassage, kroneckerMap_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, rowE, ← Finset.mul_sum]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have := probePassage_flip_uniformUnit _ rowT y
  simpa only [one_mul, mul_one] using this

/-- **The cable of the reversed passage over the pair passes the vectorized identity of the pair.** -/
theorem adjCable_identityFlip_of (g : Matrix (B × A) (A × B) ℂ) (iso : gᴴ * g = 1) (coiso : g * gᴴ = 1)
    (cop : successiveCablePassage g g * (coordinateCopy (C := A) ⊗ₖ (1 : Matrix B B ℂ)) =
      ((1 : Matrix B B ℂ) ⊗ₖ coordinateCopy (C := A)) * g)
    (uni : ∀ y : B → ℂ, g *ᵥ (fun p => (fun _ => (1 : ℂ)) p.1 * y p.2) = fun p => y p.1 * (fun _ => (1 : ℂ)) p.2)
    (x : B → ℂ) :
    successiveCarrierPassage gᴴ gᴴ *ᵥ (fun p => x p.1 * entries (1 : Matrix A A ℂ) p.2) =
      fun p => entries (1 : Matrix A A ℂ) p.1 * x p.2 := by
  have un := successiveCablePassage_unitary g g iso coiso iso coiso
  simp only at un
  have hT : successiveCarrierPassage gᴴ gᴴ = (successiveCablePassage g g)ᴴ := by
    simp only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose]
  rw [hT, ← cable_identity_of_cop g cop uni x, Matrix.mulVec_mulVec, un.1, Matrix.one_mulVec]

/-- The COPY law of the passing strand of a placed exchange, in the coproduct form. -/
theorem cop_of_copyLeft (g : Matrix (B × A) (A × B) ℂ) (iso : gᴴ * g = 1) (coiso : g * gᴴ = 1)
    (copyLeft : MatrixPassNatural (successiveCablePassage g g) g (coordinateCopy (C := A))ᴴ) :
    successiveCablePassage g g * (coordinateCopy (C := A) ⊗ₖ (1 : Matrix B B ℂ)) =
      ((1 : Matrix B B ℂ) ⊗ₖ coordinateCopy (C := A)) * g := by
  have un := successiveCablePassage_unitary g g iso coiso iso coiso
  simp only at un
  have h := congrArg Matrix.conjTranspose copyLeft
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at h
  calc successiveCablePassage g g * (coordinateCopy (C := A) ⊗ₖ (1 : Matrix B B ℂ))
      = successiveCablePassage g g * ((coordinateCopy (C := A) ⊗ₖ (1 : Matrix B B ℂ)) * gᴴ) * g := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, iso, Matrix.mul_one]
    _ = successiveCablePassage g g * ((successiveCablePassage g g)ᴴ *
          ((1 : Matrix B B ℂ) ⊗ₖ coordinateCopy (C := A))) * g := by rw [h]
    _ = ((1 : Matrix B B ℂ) ⊗ₖ coordinateCopy (C := A)) * g := by
        rw [← Matrix.mul_assoc, un.2, Matrix.one_mul]

/-- The COPY law of the passed strand of a placed exchange, as the coproduct law of the reversed passage. -/
theorem cop_adj_of_copyRight (g : Matrix (B × A) (A × B) ℂ)
    (copyRight : MatrixPassNatural (successiveCablePassage (secondProbeExchange g) (secondProbeExchange g))
      (secondProbeExchange g) (coordinateCopy (C := B))ᴴ) :
    successiveCablePassage gᴴ gᴴ * (coordinateCopy (C := B) ⊗ₖ (1 : Matrix A A ℂ)) =
      ((1 : Matrix A A ℂ) ⊗ₖ coordinateCopy (C := B)) * gᴴ := by
  have h := congrArg Matrix.conjTranspose (throughCopy_of_second g copyRight)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, successiveCarrierPassage] at h
  exact h.symm

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {u : Fin a → Bool} {v : Fin b → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ} [Nonempty A] [Nonempty B]

/-- **Lemma 13.3 anchored at the identity for the cable over a pair of a passage passing the COPY of
its passing strand**:
an actual orthogonal projection of the pair fixing the vectorized identity commutes with the cable,
`cable (Q ⊗ 1) = (1 ⊗ Q) cable`. -/
theorem pairCableMat_comm_of_cop (g : Matrix (B × A) (A × B) ℂ) (iso : gᴴ * g = 1) (coiso : g * gᴴ = 1)
    (cop : successiveCablePassage g g * (coordinateCopy (C := A) ⊗ₖ (1 : Matrix B B ℂ)) =
      ((1 : Matrix B B ℂ) ⊗ₖ coordinateCopy (C := A)) * g)
    (uni : ∀ y : B → ℂ, g *ᵥ (fun p => (fun _ => (1 : ℂ)) p.1 * y p.2) = fun p => y p.1 * (fun _ => (1 : ℂ)) p.2)
    (hostFlip : ∀ x : A → ℂ, g *ᵥ (fun p => x p.1 * (fun _ => (1 : ℂ)) p.2) =
      fun p => (fun _ => (1 : ℂ)) p.1 * x p.2)
    (adjAct : gᴴ ∈ R.currentCodeMapBank (Fin.append v u) (Fin.append u v) 0 0 (orderedProductChart K J)
      (orderedProductChart J K))
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (wireA : (1 : Matrix A A ℂ) ∈ R.currentCodeMapBank u u 0 0 J J)
    (wireB : (1 : Matrix B B ℂ) ∈ R.currentCodeMapBank v v 0 0 K K)
    (Q : Matrix (A × A) (A × A) ℂ) (herm : Q.IsHermitian) (idem : IsIdempotentElem Q)
    (fix : Q *ᵥ entries (1 : Matrix A A ℂ) = entries (1 : Matrix A A ℂ))
    (actual : Q ∈ R.currentCodeMapBank (Fin.append u u) (Fin.append u u) 0 0 (orderedProductChart J J)
      (orderedProductChart J J))
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (edge : ∀ x y, P.field.complexEmbedding (P.block x y ^ (M.period - 1)) =
      star (P.field.complexEmbedding (P.block x y)))
    (left : ∀ m x, P.field.complexEmbedding (P.leftFields.get (M.leftLabel m) x) =
      star (P.field.complexEmbedding (P.leftFields.get m x)))
    (right : ∀ m x, P.field.complexEmbedding (P.rightFields.get (M.rightLabel m) x) =
      star (P.field.complexEmbedding (P.rightFields.get m x)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append u u) (Fin.append u u))).Finite) :
    pairCableMat g * (Q ⊗ₖ (1 : Matrix B B ℂ)) = ((1 : Matrix B B ℂ) ⊗ₖ Q) * pairCableMat g := by
  rw [pairCableMat_eq]
  have un := successiveCablePassage_unitary g g iso coiso iso coiso
  simp only at un
  have hT : successiveCarrierPassage gᴴ gᴴ = (successiveCablePassage g g)ᴴ := by
    simp only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose]
  have Tact := R.currentCodeMapBank_successiveCarrierPassage kIso jIso jIso (bank_appendZero adjAct)
    (bank_appendZero adjAct) wireA wireA
  rw [zeroAppend_currents a a, zeroAppend_currents b (a + a), zeroAppend_currents (a + a) b] at Tact
  have ηne : entries (1 : Matrix A A ℂ) ≠ 0 := by
    intro h
    have e := congrFun h (Classical.arbitrary A, Classical.arbitrary A)
    simp [entries] at e
  have εne : (fun _ => (1 : ℂ) : B → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary _))
  have h := R.commutes_projection_of_placedAnchoredRange (orderedProductChart J J) K
    (orderedProductChart_isometry J J jIso jIso) kIso Q herm idem
    (successiveCarrierPassage gᴴ gᴴ) (by rw [hT, Matrix.conjTranspose_conjTranspose]; exact un.2)
    (entries (1 : Matrix A A ℂ)) (fun _ => 1) ηne εne fix (adjCable_identityFlip_of g iso coiso cop uni)
    (adjCable_probeFlip_of g iso hostFlip) actual wireB Tact M conj keep edge left right finite
  rw [hT] at h
  have h' := FineCodeData.adjoint_comm_of_comm _ _ _ (by rw [Matrix.conjTranspose_conjTranspose]; exact un.2)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact un.1) h
  rwa [Matrix.conjTranspose_conjTranspose] at h'

end CopyCable

/-! ### The cut of a pair map passing the cable of a twist -/

section CutPair

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}
  {AR AL : FrobeniusAlgebra D} {SR : CentralSplit AR} {SL : CentralSplit AL}
  {τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj}

private theorem cancel_split' {X Y Z : C} {r : X ⟶ Y} {s : Y ⟶ X} (hs : s ≫ r = 𝟙 Y) {f g : Y ⟶ Z}
    (h : r ≫ f = r ≫ g) : f = g := by
  rw [← Category.id_comp f, ← hs, Category.assoc, h, ← Category.assoc, hs, Category.id_comp]

/-- **A map of the pair of `A_L` passing the cable of `τ` passes the cable of the cut** (the two-letter form of
`cutTwist_passL`), cut by the split it keeps on both letters. -/
theorem cutTwist_passPair
    (hcov : ((D.adjoint SL.j ≫ SL.j) ⊗ₘ (D.adjoint SR.j ≫ SR.j)) ≫ τ =
      τ ≫ ((D.adjoint SR.j ≫ SR.j) ⊗ₘ (D.adjoint SL.j ≫ SL.j)))
    {f : AL.obj ⊗ AL.obj ⟶ AL.obj ⊗ AL.obj}
    (hf : f ≫ ((D.adjoint SL.j ≫ SL.j) ⊗ₘ (D.adjoint SL.j ≫ SL.j)) =
      ((D.adjoint SL.j ≫ SL.j) ⊗ₘ (D.adjoint SL.j ≫ SL.j)) ≫ f)
    (hτf : (f ▷ AR.obj) ≫ passCable τ τ = passCable τ τ ≫ (AR.obj ◁ f)) :
    (((SL.j ⊗ₘ SL.j) ≫ f ≫ (D.adjoint SL.j ⊗ₘ D.adjoint SL.j)) ▷ SR.E) ≫
        passCable (cutTwist SR SL τ) (cutTwist SR SL τ) =
      passCable (cutTwist SR SL τ) (cutTwist SR SL τ) ≫
        (SR.E ◁ ((SL.j ⊗ₘ SL.j) ≫ f ≫ (D.adjoint SL.j ⊗ₘ D.adjoint SL.j))) := by
  have hint := cutTwist_intertwine hcov
  have hcab := CrossCut.passCable_corner (D.adjoint SL.j) (D.adjoint SR.j) (cutTwist SR SL τ) τ hint
  have hrf : (D.adjoint SL.j ⊗ₘ D.adjoint SL.j) ≫ (SL.j ⊗ₘ SL.j) ≫ f ≫ (D.adjoint SL.j ⊗ₘ D.adjoint SL.j) =
      f ≫ (D.adjoint SL.j ⊗ₘ D.adjoint SL.j) := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, ← Category.assoc, ← hf, Category.assoc,
      tensorHom_comp_tensorHom, SL.π_adj]
  have hs : ((SL.j ⊗ₘ SL.j) ⊗ₘ SR.j) ≫ ((D.adjoint SL.j ⊗ₘ D.adjoint SL.j) ⊗ₘ D.adjoint SR.j) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, SL.iso, SR.iso, MonoidalCategory.id_tensorHom_id,
      MonoidalCategory.id_tensorHom_id]
  refine cancel_split' hs ?_
  calc ((D.adjoint SL.j ⊗ₘ D.adjoint SL.j) ⊗ₘ D.adjoint SR.j) ≫
        (((SL.j ⊗ₘ SL.j) ≫ f ≫ (D.adjoint SL.j ⊗ₘ D.adjoint SL.j)) ▷ SR.E) ≫
          passCable (cutTwist SR SL τ) (cutTwist SR SL τ)
      = (f ▷ AR.obj) ≫ ((D.adjoint SL.j ⊗ₘ D.adjoint SL.j) ⊗ₘ D.adjoint SR.j) ≫
          passCable (cutTwist SR SL τ) (cutTwist SR SL τ) := by
        rw [← Category.assoc, MonoidalCategory.tensorHom_comp_whiskerRight, hrf,
          ← MonoidalCategory.whiskerRight_comp_tensorHom, Category.assoc]
    _ = passCable τ τ ≫ (D.adjoint SR.j ⊗ₘ (f ≫ (D.adjoint SL.j ⊗ₘ D.adjoint SL.j))) := by
        rw [hcab, ← Category.assoc, hτf, Category.assoc, MonoidalCategory.whiskerLeft_comp_tensorHom]
    _ = ((D.adjoint SL.j ⊗ₘ D.adjoint SL.j) ⊗ₘ D.adjoint SR.j) ≫
          passCable (cutTwist SR SL τ) (cutTwist SR SL τ) ≫
            (SR.E ◁ ((SL.j ⊗ₘ SL.j) ≫ f ≫ (D.adjoint SL.j ⊗ₘ D.adjoint SL.j))) := by
        rw [← Category.assoc, hcab, Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft, hrf]

/-- **A map of the pair of `A_R` passing the cable of `τ^*` passes the cable of the adjoint of the cut**
(`cutTwist_passPair` for `τ^*`, the adjoint of the cut being the cut of the adjoint). -/
theorem cutTwist_passPair_adjoint
    (hcov : ((D.adjoint SR.j ≫ SR.j) ⊗ₘ (D.adjoint SL.j ≫ SL.j)) ≫ D.adjoint τ =
      D.adjoint τ ≫ ((D.adjoint SL.j ≫ SL.j) ⊗ₘ (D.adjoint SR.j ≫ SR.j)))
    {f : AR.obj ⊗ AR.obj ⟶ AR.obj ⊗ AR.obj}
    (hf : f ≫ ((D.adjoint SR.j ≫ SR.j) ⊗ₘ (D.adjoint SR.j ≫ SR.j)) =
      ((D.adjoint SR.j ≫ SR.j) ⊗ₘ (D.adjoint SR.j ≫ SR.j)) ≫ f)
    (hτf : (f ▷ AL.obj) ≫ passCable (D.adjoint τ) (D.adjoint τ) =
      passCable (D.adjoint τ) (D.adjoint τ) ≫ (AL.obj ◁ f)) :
    (((SR.j ⊗ₘ SR.j) ≫ f ≫ (D.adjoint SR.j ⊗ₘ D.adjoint SR.j)) ▷ SL.E) ≫
        passCable (D.adjoint (cutTwist SR SL τ)) (D.adjoint (cutTwist SR SL τ)) =
      passCable (D.adjoint (cutTwist SR SL τ)) (D.adjoint (cutTwist SR SL τ)) ≫
        (SL.E ◁ ((SR.j ⊗ₘ SR.j) ≫ f ≫ (D.adjoint SR.j ⊗ₘ D.adjoint SR.j))) := by
  rw [adjoint_cutTwist]
  exact cutTwist_passPair (SR := SL) (SL := SR) (τ := D.adjoint τ) hcov hf hτf

end CutPair

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Kronecker

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (d : FineCodeData M.X charts.right charts.left)

/-- The mixed exchange is actual at the charts of the fine family. -/
theorem mixed_actual :
    (M.family.exchange false true).exchange ∈ M.X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => M.family.shore false) (fun _ : Fin 1 => M.family.shore true))
      (Fin.append (fun _ : Fin 1 => M.family.shore true) (fun _ : Fin 1 => M.family.shore false)) 0 0
      (orderedProductChart (M.family.chart false) (M.family.chart true))
      (orderedProductChart (M.family.chart true) (M.family.chart false)) :=
  ⟨(M.family.exchange false true).placement, (M.family.exchange false true).scale,
    (M.family.exchange false true).scaleLive, (M.family.exchange false true).read⟩

/-- **The code projection of `D_L` passes the cable over the pair `D_L D_L` of the mixed exchange**
(Lemma 13.3 anchored at
the identity; Lemma 15.16). -/
theorem codeProj_cableMixed :
    pairCableMat (M.family.exchange false true).exchange *
        ((d.D false).commutantChannel ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) =
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (d.D false).commutantChannel) *
        pairCableMat (M.family.exchange false true).exchange := by
  have act := d.code false
  have hshore : d.F.shore false = M.family.shore false := by
    rw [d.shore, M.family_shore]
  have hchart : d.F.chart false = M.family.chart false := (M.family_chart_eq d false).symm
  rw [hshore, hchart] at act
  exact pairCableMat_comm_of_cop (M.family.exchange false true).exchange (M.family.exchange false true).iso
    (M.family.exchange false true).coiso
    (cop_of_copyLeft _ (M.family.exchange false true).iso (M.family.exchange false true).coiso
      (M.family.exchange false true).copyLeft)
    (exchange_probeFlip (M.family.exchange false true)) (exchange_hostFlip (M.family.exchange false true))
    (M.X.palette.currentCodeMapBank_adjoint M.X.mirror M.X.edge M.X.left M.X.right M.X.conj M.X.keep
      (M.mixed_actual))
    (M.family.isometry false) (M.family.isometry true) (M.family.wire false) (M.family.wire true)
    (d.D false).commutantChannel (d.D false).commutantChannel_hermitian (d.D false).commutantChannel_idempotent
    (commutantChannel_identity (d.D false)) act M.X.mirror M.X.conj M.X.keep M.X.edge M.X.left M.X.right
    (M.X.finite _)

/-- **The conjugate code projection of `D_R` passes the cable over the pair `D_R D_R` of the reversed mixed exchange**
(Lemma 13.3 anchored at the identity; Lemma 15.16): `τᴴ` passes the COPY coproduct of `D_R` by the
COPY law of the passed
strand of `τ`. -/
theorem rightCodeProj_cableMixed :
    pairCableMat (M.family.exchange false true).exchangeᴴ *
        ((d.D true).commutantChannel.map star ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) =
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (d.D true).commutantChannel.map star) *
        pairCableMat (M.family.exchange false true).exchangeᴴ := by
  have act := d.codeProj_map_star_actual true
  have hshore : d.F.shore true = M.family.shore true := by
    rw [d.shore, M.family_shore]
  have hchart : d.F.chart true = M.family.chart true := (M.family_chart_eq d true).symm
  rw [hshore, hchart] at act
  have iso := (M.family.exchange false true).iso
  have coiso := (M.family.exchange false true).coiso
  refine pairCableMat_comm_of_cop (M.family.exchange false true).exchangeᴴ
    (by rw [Matrix.conjTranspose_conjTranspose]; exact coiso)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact iso)
    (cop_adj_of_copyRight _ (M.family.exchange false true).copyRight) ?_ ?_
    (by rw [Matrix.conjTranspose_conjTranspose]; exact M.mixed_actual)
    (M.family.isometry true) (M.family.isometry false) (M.family.wire true) (M.family.wire false)
    ((d.D true).commutantChannel.map star) (d.codeProj_map_star_hermitian true) (d.codeProj_map_star_idem true)
    (d.codeProj_map_star_identity true) act M.X.mirror M.X.conj M.X.keep M.X.edge M.X.left M.X.right
    (M.X.finite _)
  · intro y
    rw [← exchange_hostFlip (M.family.exchange false true) y, Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]
  · intro x
    rw [← exchange_probeFlip (M.family.exchange false true) x, Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]

section Opened

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR)

/-- **The opened code projection of `D_L` passes the opened mixed exchange cabled over the pair**
(Lemma 15.16; Lemma 13.19:
the opening of the matrix cable). -/
theorem shoreTwist_codeLeft :
    (pairMap O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) (M.codeProj_outerHom d) ▷
        FO O.res hV hp M.DR pDR) ≫ passCable (M.shoreTwist O hV hp pDL pDR) (M.shoreTwist O hV hp pDL pDR) =
      passCable (M.shoreTwist O hV hp pDL pDR) (M.shoreTwist O hV hp pDL pDR) ≫
        (FO O.res hV hp M.DR pDR ◁ pairMap O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL)
          (M.codeProj_outerHom d)) :=
  pairMap_passCable O.res hV hp pDL pDR (passesCarrier_tensor O.res hV hp _ _ pDL pDL)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pDL pDL) pDR)
    (passesCarrier_tensor O.res hV hp _ _ pDR (passesCarrier_tensor O.res hV hp _ _ pDL pDL))
    (passesCarrier_tensor O.res hV hp _ _ pDL pDR) (passesCarrier_tensor O.res hV hp _ _ pDR pDL)
    (passesCarrier_tensor O.res hV hp _ _ pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDR))
    (passesCarrier_tensor O.res hV hp _ _ pDL (passesCarrier_tensor O.res hV hp _ _ pDR pDL))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pDL pDR) pDL)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pDR pDL) pDL)
    M.mixed_hom (M.codeProj_outerHom d) (M.codeProj_cableMixed d)

/-- **The opened conjugate code projection of `D_R` passes the adjoint of the opened mixed exchange cabled over the
pair** (Lemma 15.16; the adjoint of the opening is the opening of `τᴴ`). -/
theorem shoreTwist_codeRight :
    (pairMap O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) (M.rightCodeProj_hom d) ▷
        FO O.res hV hp M.DL pDL) ≫
        passCable ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (M.shoreTwist O hV hp pDL pDR))
          ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (M.shoreTwist O hV hp pDL pDR)) =
      passCable ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (M.shoreTwist O hV hp pDL pDR))
          ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (M.shoreTwist O hV hp pDL pDR)) ≫
        (FO O.res hV hp M.DL pDL ◁ pairMap O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR)
          (M.rightCodeProj_hom d)) := by
  rw [adjoint_tensorOpened]
  exact pairMap_passCable O.res hV hp pDR pDL (passesCarrier_tensor O.res hV hp _ _ pDR pDR)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pDR pDR) pDL)
    (passesCarrier_tensor O.res hV hp _ _ pDL (passesCarrier_tensor O.res hV hp _ _ pDR pDR))
    (passesCarrier_tensor O.res hV hp _ _ pDR pDL) (passesCarrier_tensor O.res hV hp _ _ pDL pDR)
    (passesCarrier_tensor O.res hV hp _ _ pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDL))
    (passesCarrier_tensor O.res hV hp _ _ pDR (passesCarrier_tensor O.res hV hp _ _ pDL pDR))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pDR pDL) pDR)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pDL pDR) pDR)
    M.mixed_hom.adjoint (M.rightCodeProj_hom d) (M.rightCodeProj_cableMixed d)

variable (i i' : Fin (O.n + 2)) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv)
  (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv)

/-- **The cut code projection of the left shore passes the cut mixed exchange cabled over the pair**: for central
splits of `calA` and `calD` onto the action of a central `e` commuting with both, the cut of the opened code projection
of `D_L` on both letters passes the cable of the cut of `shoreTwist`. -/
theorem shoreCutTwist_codeLeft (hi : O.sort i = true) (hi' : O.sort i' = false) {e : 𝟙_ _ ⟶ 𝟙_ _}
    (SA : CentralSplit (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA)
    (SD : CentralSplit (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA)
    (heA : UnitCommutes e (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.obj)
    (heD : UnitCommutes e (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA.obj)
    (hA : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SA.j ≫ SA.j =
      unitLeft e (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.obj)
    (hD : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SD.j ≫ SD.j =
      unitLeft e (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA.obj) :
    (((SA.j ⊗ₘ SA.j) ≫ pairMap O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL)
        (M.codeProj_outerHom d) ≫ ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SA.j ⊗ₘ
          (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SA.j)) ▷ SD.E) ≫
        passCable (cutTwist SD SA (M.shoreTwist O hV hp pDL pDR)) (cutTwist SD SA (M.shoreTwist O hV hp pDL pDR)) =
      passCable (cutTwist SD SA (M.shoreTwist O hV hp pDL pDR)) (cutTwist SD SA (M.shoreTwist O hV hp pDL pDR)) ≫
        (SD.E ◁ ((SA.j ⊗ₘ SA.j) ≫ pairMap O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL)
          (M.codeProj_outerHom d) ≫ ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SA.j ⊗ₘ
            (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SA.j))) := by
  refine cutTwist_passPair
    (splitProj_tensor_comm (position_commZ _ e heD hA) (position_commD _ e heA hD)) ?_
    (M.shoreTwist_codeLeft d O hV hp pDL pDR)
  rw [hA]
  exact (unitLeft_tensorHom_comm heA heA _).symm

/-- **The cut conjugate code projection of the mirror shore passes the adjoint of the cut mixed exchange cabled over
the pair.** -/
theorem shoreCutTwist_codeRight (hi : O.sort i = true) (hi' : O.sort i' = false) {e : 𝟙_ _ ⟶ 𝟙_ _}
    (SA : CentralSplit (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA)
    (SD : CentralSplit (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA)
    (heA : UnitCommutes e (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.obj)
    (heD : UnitCommutes e (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA.obj)
    (hA : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SA.j ≫ SA.j =
      unitLeft e (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.obj)
    (hD : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SD.j ≫ SD.j =
      unitLeft e (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA.obj) :
    (((SD.j ⊗ₘ SD.j) ≫ pairMap O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR)
        (M.rightCodeProj_hom d) ≫ ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SD.j ⊗ₘ
          (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SD.j)) ▷ SA.E) ≫
        passCable ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
            (cutTwist SD SA (M.shoreTwist O hV hp pDL pDR)))
          ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
            (cutTwist SD SA (M.shoreTwist O hV hp pDL pDR))) =
      passCable ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
            (cutTwist SD SA (M.shoreTwist O hV hp pDL pDR)))
          ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
            (cutTwist SD SA (M.shoreTwist O hV hp pDL pDR))) ≫
        (SA.E ◁ ((SD.j ⊗ₘ SD.j) ≫ pairMap O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR)
          (M.rightCodeProj_hom d) ≫ ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SD.j ⊗ₘ
            (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SD.j))) := by
  refine cutTwist_passPair_adjoint
    (splitProj_tensor_comm (position_commZ _ e heA hD) (position_commD _ e heD hA)) ?_
    (M.shoreTwist_codeRight d O hV hp pDL pDR)
  rw [hD]
  exact (unitLeft_tensorHom_comm heD heD _).symm

end Opened

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
