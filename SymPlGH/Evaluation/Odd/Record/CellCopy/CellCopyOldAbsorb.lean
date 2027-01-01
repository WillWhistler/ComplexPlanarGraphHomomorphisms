module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOldNatural
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The old cable absorbs the transported identity of its word (Section 15)

Lemmas 15.16 and 15.17 (the copy at a word is the old cable through the word;
its source and target lie in the range of the word), Lemma 13.25 (the tensor rules).

At an abstract reading (a transport `T` taking composites to products and tensor products to the tensor rules):

* `pairsOld_absorb_left`: the transported passage of a strand through a word, read on the pairs of coordinates,
  absorbs `T 1_W ⊗ 1` on its target;

at the cell of a support pair (`RNatCell`):

* `copyOld_absorb_left`, `copyOld_absorb_right`: **the old cable through a word absorbs the transported identity of
  the word on both sides**;
* `copyTransport_id_mul_rtensor`: **the interchange law**: `T(1_(U ⊗ X)) · rtensor (T g) = rtensor (T g) ·
  ltensor (T 1_X)` on the pairs of coordinates, for `g : A ⟶ U`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Plain

/-- **A matrix read on equivalent coordinates, beside the identity, after a matrix read on the same coordinates.** -/
theorem kron_one_submatrix_mul {K A A' L L' N N' : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
    (Q : Matrix (K × A) (K × A) ℂ) (M : Matrix ((K × A) × L) N ℂ) (e : A' ≃ A) (f : L' ≃ L) (g : N' → N) :
    (Q.submatrix (Prod.map id e) (Prod.map id e) ⊗ₖ (1 : Matrix L' L' ℂ)) * M.submatrix (Prod.map (Prod.map id e) f) g =
      ((Q ⊗ₖ (1 : Matrix L L ℂ)) * M).submatrix (Prod.map (Prod.map id e) f) g := by
  have h : Q.submatrix (Prod.map id e) (Prod.map id e) ⊗ₖ (1 : Matrix L' L' ℂ) =
      (Q ⊗ₖ (1 : Matrix L L ℂ)).submatrix (((Equiv.refl K).prodCongr e).prodCongr f)
        (((Equiv.refl K).prodCongr e).prodCongr f) := by
    ext ⟨a, l⟩ ⟨b, l'⟩
    simp [Matrix.one_apply, f.injective.eq_iff]
  rw [h]
  exact Matrix.submatrix_mul_equiv _ _ _ (((Equiv.refl K).prodCongr e).prodCongr f) _

/-- **A matrix read on coordinates, before the identity beside a matrix read on equivalent coordinates.** -/
theorem mul_one_kron_submatrix {K A A' L L' N N' : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
    (Q : Matrix (K × A) (K × A) ℂ) (M : Matrix N (L × (K × A)) ℂ) (e : A' ≃ A) (f : L' ≃ L) (g : N' → N) :
    M.submatrix g (Prod.map f (Prod.map id e)) * ((1 : Matrix L' L' ℂ) ⊗ₖ Q.submatrix (Prod.map id e) (Prod.map id e)) =
      (M * ((1 : Matrix L L ℂ) ⊗ₖ Q)).submatrix g (Prod.map f (Prod.map id e)) := by
  have h : (1 : Matrix L' L' ℂ) ⊗ₖ Q.submatrix (Prod.map id e) (Prod.map id e) =
      ((1 : Matrix L L ℂ) ⊗ₖ Q).submatrix (f.prodCongr ((Equiv.refl K).prodCongr e))
        (f.prodCongr ((Equiv.refl K).prodCongr e)) := by
    ext ⟨l, a⟩ ⟨l', b⟩
    simp [Matrix.one_apply, f.injective.eq_iff]
  rw [h]
  exact Matrix.submatrix_mul_equiv _ _ _ (f.prodCongr ((Equiv.refl K).prodCongr e)) _

/-- The entries of a matrix after the right tensor rule of a state, at a type with one element `u`. -/
theorem mul_rtensorMat_unit_apply {X A Xc R Uu : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype Xc] [DecidableEq Xc] [Fintype Uu] [DecidableEq Uu] (Pm : Matrix R (X × (A × Xc)) ℂ)
    (Ts : Matrix (X × A) (X × Uu) ℂ) (u : Uu) (r : R) (t₀ : X) (x₀ : Xc) :
    (Pm * rtensorMat Ts Xc) r (t₀, (u, x₀)) = ∑ t₁, ∑ a, Pm r (t₁, (a, x₀)) * Ts (t₁, a) (t₀, u) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [rtensorMat, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The entries of a matrix after a chain beside the identity, regrouped. -/
theorem mul_chain_kron_apply {X Pw Pw' Ta Wv R : Type} [Fintype X] [DecidableEq X] [Fintype Pw] [DecidableEq Pw]
    [Fintype Ta] [DecidableEq Ta] [Fintype Wv] [DecidableEq Wv] (Pm : Matrix R (X × ((Pw × Ta) × Wv)) ℂ)
    (Ch : Matrix (X × Pw') X ℂ) (f : Pw → Pw') (r : R) (t₀ : X) (τ₀ : Ta) (v₀ : Wv) :
    (Pm * (Ch.submatrix (Prod.map id f) id ⊗ₖ (1 : Matrix (Ta × Wv) (Ta × Wv) ℂ)).submatrix
        (fun r : X × ((Pw × Ta) × Wv) => ((r.1, r.2.1.1), (r.2.1.2, r.2.2))) id) r (t₀, (τ₀, v₀)) =
      ∑ t₁, ∑ w, Pm r (t₁, ((w, τ₀), v₀)) * Ch (t₁, f w) t₀ := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  simp only [Fintype.sum_prod_type, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Prod.map_apply, id,
    Matrix.one_apply, Prod.mk.injEq, ite_and]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp

/-- **A cable carrying `n P` carries `n`** when it absorbs `Π` on its source, the copy absorbs `P` on its target and
`Π n = n P`. -/
theorem cable_carries_of_absorb {L U W : Type} [Fintype L] [DecidableEq L] [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] (M : Matrix (U × L) (L × U) ℂ) (O' : Matrix (W × L) (L × W) ℂ) (Pi : Matrix U U ℂ)
    (n : Matrix U W ℂ) (Pm : Matrix W W ℂ) (hM : M * ((1 : Matrix L L ℂ) ⊗ₖ Pi) = M)
    (hO : (Pm ⊗ₖ (1 : Matrix L L ℂ)) * O' = O') (hPn : Pi * n = n * Pm)
    (hN : M * ((1 : Matrix L L ℂ) ⊗ₖ (n * Pm)) = ((n * Pm) ⊗ₖ (1 : Matrix L L ℂ)) * O') :
    M * ((1 : Matrix L L ℂ) ⊗ₖ n) = (n ⊗ₖ (1 : Matrix L L ℂ)) * O' := by
  calc M * ((1 : Matrix L L ℂ) ⊗ₖ n) = M * ((1 : Matrix L L ℂ) ⊗ₖ Pi) * ((1 : Matrix L L ℂ) ⊗ₖ n) := by rw [hM]
    _ = M * ((1 : Matrix L L ℂ) ⊗ₖ (n * Pm)) := by
        rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hPn]
    _ = ((n * Pm) ⊗ₖ (1 : Matrix L L ℂ)) * O' := hN
    _ = (n ⊗ₖ (1 : Matrix L L ℂ)) * ((Pm ⊗ₖ (1 : Matrix L L ℂ)) * O') := by
        rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    _ = (n ⊗ₖ (1 : Matrix L L ℂ)) * O' := by rw [hO]

/-- **The interchange law entrywise**: if `Π · rtensor Ts = rtensor Ts · T` (with `T` beside a type with one element
`u`), the entries of both sides at `u` agree. -/
theorem interchange_entry {X A Xc Uu : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype Xc]
    [DecidableEq Xc] [Fintype Uu] [DecidableEq Uu] {Pm : Matrix (X × (A × Xc)) (X × (A × Xc)) ℂ}
    {Ts : Matrix (X × A) (X × Uu) ℂ} {Tid : Matrix (X × Xc) (X × Xc) ℂ}
    (h : Pm * rtensorMat Ts Xc = rtensorMat Ts Xc * Tid.submatrix (fun r : X × (Uu × Xc) => (r.1, r.2.2))
      (fun r => (r.1, r.2.2))) (u : Uu) (hu : ∀ a b : Uu, a = b) (t : X) (a₀ : A) (x : Xc) (t₀ : X) (x₀ : Xc) :
    ∑ t₁, ∑ a, Pm (t, (a₀, x)) (t₁, (a, x₀)) * Ts (t₁, a) (t₀, u) =
      ∑ t₁, Ts (t, a₀) (t₁, u) * Tid (t₁, x) (t₀, x₀) := by
  have e := congrFun (congrFun h (t, (a₀, x))) (t₀, (u, x₀))
  rw [mul_rtensorMat_unit_apply] at e
  rw [e, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u (fun b _ hb => absurd (hu b u) hb) (by simp)]
  simp only [rtensorMat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Cancelling a nonzero scalar in an intertwining**: if `Π C = C P` with `C = c • n`, `c ≠ 0`, then `Π n = n P`. -/
theorem mul_eq_mul_of_smul {A C : Type} {iA : Fintype A} {iC : Fintype C} {Pi : Matrix A A ℂ}
    {Cm n : Matrix A C ℂ} {Pm : Matrix C C ℂ} (k : Pi * Cm = Cm * Pm) {c : ℂ} (hC : Cm = c • n) (hc : c ≠ 0) :
    Pi * n = n * Pm := by
  subst hC
  rw [Matrix.mul_smul, Matrix.smul_mul] at k
  have k' := congrArg (fun M => c⁻¹ • M) k
  simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at k'
  exact k'

end Plain

section Generic

variable {Ca : Type*} [Category Ca] [MonoidalCategory Ca] [Preadditive Ca] [Linear ℂ Ca]
  [MonoidalPreadditive Ca] [MonoidalLinear ℂ Ca] {La : Type} {fa : La → Ca} {k : ℕ} {Wd : Type}
  (Yt : Wd → Type) [∀ w, Fintype (Yt w)] [∀ w, DecidableEq (Yt w)]
  (bw : Detectors.Alpha.AWords fa → Wd)
  (T : ∀ {U W : Detectors.Alpha.AWords fa}, (U ⟶ W) →
    Matrix (Fin k × Yt (bw W)) (Fin k × Yt (bw U)) ℂ)
  (ae : ∀ A B : Detectors.Alpha.AWords fa, Yt (bw (A ⊗ B)) ≃ Yt (bw A) × Yt (bw B))
  (c : ∀ W : Detectors.Alpha.AWords fa, Matrix (Yt (bw W) × Fin k) (Fin k × Yt (bw W)) ℂ)
  (hcomp : ∀ {U U' W : Detectors.Alpha.AWords fa} (g : U ⟶ U') (h : U' ⟶ W),
    T (g ≫ h) = T h * T g)
  (hten' : ∀ {A B A' B' : Detectors.Alpha.AWords fa} (g : A ⟶ A') (h : B ⟶ B'),
    (T (g ⊗ₘ h)).submatrix ((Equiv.refl (Fin k)).prodCongr (ae A' B').symm)
      ((Equiv.refl (Fin k)).prodCongr (ae A B).symm) = rtensorMat (T g) (Yt (bw B')) * ltensorMat (c A) (T h))

include hcomp hten' in
/-- **The transported passage of a strand through a word absorbs the transported identity of the word on its
target**, before any matrix. -/
theorem pairsOld_absorb_left (Z : Detectors.Alpha.AWords fa) (p : ∀ W, Z ⊗ W ⟶ W ⊗ Z)
    (W : Detectors.Alpha.AWords fa) {N : Type} [Fintype N] (Fm : Matrix (Fin k × (Yt (bw Z) × Yt (bw W))) N ℂ) :
    (T (𝟙 W) ⊗ₖ (1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ)) * (pairsLetterPass Yt bw T ae Z p W * Fm) =
      pairsLetterPass Yt bw T ae Z p W * Fm := by
  have eL : pairsLetterPass Yt bw T ae Z p W =
      (pairsRead Yt bw T ae (p W)).submatrix (Equiv.prodAssoc _ _ _) id := by
    unfold pairsLetterPass pairsRead
    rw [Matrix.submatrix_submatrix]
    rfl
  rw [← Matrix.mul_assoc, eL, ← rtensorMat_mul_submatrix_assoc,
    rtensor_id_mul_pairsRead Yt bw T ae c hcomp hten' Z W (p W)]

end Generic

namespace RNatCell

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FYw_2

set_option hygiene false in
local notation "LXw" x:max => Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x))

/-- **The old cable through a word absorbs the transported identity of the word on its target.** -/
theorem strandCopyOld_absorb_left (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (W : Detectors.Alpha.AWords (FObjY)) :
    (copyTransport Y (𝟙 W) ⊗ₖ (1 : Matrix (FYw[Z]) (FYw[Z]) ℂ)) * strandCopyOld Y Z p W = strandCopyOld Y Z p W := by
  unfold strandCopyOld strandCopyLetterPass
  exact pairsOld_absorb_left (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
    (fun W => S.outer.compPass (Fine.wordCar (PcY) (copyBase Y W)) Y.O.sort Y.O.res.ι) (copyTransport_comp Y)
    (copyTransport_tensorHom_mats' Y) (Z) (p) W _

/-- **The old cable through a word absorbs the transported identity of the word on its target.** -/
theorem copyOld_absorb_left (x : Bool) (W : Detectors.Alpha.AWords (FObjY)) :
    (copyTransport Y (𝟙 W) ⊗ₖ (1 : Matrix (LXw x) (LXw x) ℂ)) * copyOld Y x W = copyOld Y x W :=
  by kernel_exact strandCopyOld_absorb_left (Z := copyLiftLetter Y x) (p := copyStrandPassF Y x) (W := W) ..

/-- **The old cable through a word absorbs the transported identity of the word on its source.** -/
theorem strandCopyOld_absorb_right (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (W : Detectors.Alpha.AWords (FObjY)) :
    strandCopyOld Y Z p W * ((1 : Matrix (FYw[Z]) (FYw[Z]) ℂ) ⊗ₖ copyTransport Y (𝟙 W)) = strandCopyOld Y Z p W := by
  have hnat : (Z ◁ 𝟙 W) ≫ p W =
      p W ≫ (𝟙 W ▷ Z) := by
    simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
      Category.comp_id]
  exact (strandCopyOld_natural_of Y Z p (𝟙 W) hnat).trans (strandCopyOld_absorb_left Y Z p W)

/-- **The old cable through a word absorbs the transported identity of the word on its source.** -/
theorem copyOld_absorb_right (x : Bool) (W : Detectors.Alpha.AWords (FObjY)) :
    copyOld Y x W * ((1 : Matrix (LXw x) (LXw x) ℂ) ⊗ₖ copyTransport Y (𝟙 W)) = copyOld Y x W :=
  by kernel_exact strandCopyOld_absorb_right (Z := copyLiftLetter Y x) (p := copyStrandPassF Y x) (W := W) ..

/-- **The interchange law on the pairs of coordinates**: for `g : A ⟶ U`, the transported identity of `U ⊗ X` after
the right tensor rule of `T g` is the right tensor rule of `T g` after the left tensor rule of `T 1_X`. -/
theorem copyTransport_id_mul_rtensor {A U : Detectors.Alpha.AWords (FObjY)} (g : A ⟶ U)
    (X : Detectors.Alpha.AWords (FObjY)) :
    (copyTransport Y (𝟙 (U ⊗ X))).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y U X).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y U X).symm) *
        rtensorMat (copyTransport Y g) FYw[X] =
      rtensorMat (copyTransport Y g) FYw[X] *
        ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y A)) Y.O.sort Y.O.res.ι)
          (copyTransport Y (𝟙 X)) := by
  have e1 : 𝟙 (U ⊗ X) = 𝟙 U ⊗ₘ 𝟙 X := (MonoidalCategory.id_tensorHom_id U X).symm
  have hg : copyTransport Y (𝟙 U) * copyTransport Y g = copyTransport Y g :=
    (copyTransport_comp Y g (𝟙 U)).symm.trans
      (copyTransport_congr_hom Y (f := g ≫ 𝟙 U) (g := g) (Category.comp_id g.hom))
  have h1 := (congrArg (fun f : U ⊗ X ⟶ U ⊗ X => (copyTransport Y f).submatrix
    ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y U X).symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y U X).symm)) e1).trans
    (copyTransport_tensorHom_mats Y (𝟙 U) (𝟙 X))
  refine (congrArg (· * rtensorMat (copyTransport Y g) FYw[X]) h1).trans ?_
  refine (Matrix.mul_assoc _ _ _).trans ?_
  refine (congrArg (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y U)) Y.O.sort Y.O.res.ι)
    (copyTransport Y (𝟙 X)) * ·) ((rtensorMat_mul (copyTransport Y g) (copyTransport Y (𝟙 U))).symm.trans
      (congrArg (fun M => rtensorMat M FYw[X]) hg))).trans ?_
  exact (copyTransport_tensorHom_mats Y g (𝟙 X)).symm.trans (copyTransport_tensorHom_mats' Y g (𝟙 X))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
