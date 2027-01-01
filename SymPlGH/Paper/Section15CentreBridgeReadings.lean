module

public import SymPlGH.Paper.Section15CentreBridge
public import SymPlGH.Paper.Section15CentreHostEmbedding
public import SymPlGH.Paper.Section15CentreMarks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host product and unit at the centre-refined cut, read on the marks

At a corner `K` of the numbered centre-refined reference, the carried product of the fine host, read
through the openings of the host word and of the word of two hosts, is the opening of the product of
the fine host on the opened host (`FineCut.CentreCorner.hostMulRm`, `FineCut.CentreCorner.hostMul_hom_eq`),
and its matrix on two compressed columns is the product of the algebra of the marks of the lifted columns,
compressed by `U = ι V'` (`FineCut.CentreCorner.hostMul_mat_eq`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

section Numbered

variable {G Xr Y : Type} [Fintype G] [DecidableEq G] [Fintype Xr] [DecidableEq Xr] [Fintype Y] [DecidableEq Y]
  {k' : ℕ}

/-- The middle passage of the opened product: `(x₁, s, y', y₂) ↤ (x₁, y, x₃, y₂)` through `c'`. -/
def openedMid (c' : Matrix (G × Y) (Y × G) ℂ) : Matrix ((G × G) × (Y × Y)) ((G × Y) × (G × Y)) ℂ :=
  Matrix.of fun i j => if i.1.1 = j.1.1 ∧ i.2.2 = j.2.2 then c' (i.1.2, i.2.1) (j.1.2, j.2.1) else 0

/-- **The opened product is the tensor of the two products after the middle passage.** -/
theorem openedMul_eq_mid (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ) (μ : Matrix Y (Y × Y) ℂ) :
    openedMul m c' μ = (m ⊗ₖ μ) * openedMid c' := by
  ext ⟨x, h⟩ ⟨⟨x₁, y⟩, ⟨x₃, y₂⟩⟩
  simp only [openedMul, openedMid, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    mul_ite, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- The middle passage read in numbered coordinates. -/
theorem openedMid_numbered (ι : Matrix Xr (Fin k') ℂ) (iso' : ι * ιᴴ = 1) (cc : Matrix (Y × Xr) (Xr × Y) ℂ) :
    ((ι ⊗ₖ ι) ⊗ₖ (1 : Matrix (Y × Y) (Y × Y) ℂ)) * openedMid (numberedPass ι cc)ᴴ =
      openedMid ccᴴ * ((ι ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (ι ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  have hι : ∀ x s : Xr, ∑ s', ι x s' * star (ι s s') = if x = s then 1 else 0 := fun x s => by
    have h := congrFun (congrFun iso' x) s
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  ext ⟨⟨x₁, s⟩, ⟨y', y₂⟩⟩ ⟨⟨b, y⟩, ⟨e, y₃⟩⟩
  simp only [openedMid, numberedPass, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    conjTranspose_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_sum, star_mul', star_star,
    apply_ite (star : ℂ → ℂ), star_zero, star_one, Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq]
  split_ifs with hy
  · set C : Xr → ℂ := fun x₂ => ∑ x, ι x e * star (cc (y, x) (x₂, y')) with hC
    calc ∑ x, ι x₁ b * ι s x * ∑ x_1, C x_1 * star (ι x_1 x)
        = ∑ x_1, (∑ x, ι s x * star (ι x_1 x)) * (ι x₁ b * C x_1) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ι x₁ b * C s := by
          simp only [hι, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      _ = _ := by
          rw [hC]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
  · rfl

/-- **The opened product read in numbered coordinates** is the opened product of the numbered reference
through the numbered passage. -/
theorem openedMul_numbered (ι : Matrix Xr (Fin k') ℂ) (iso' : ι * ιᴴ = 1) (m : Matrix Xr (Xr × Xr) ℂ)
    (cc : Matrix (Y × Xr) (Xr × Y) ℂ) (μ : Matrix Y (Y × Y) ℂ) :
    openedMul (numberedMul ι m) (numberedPass ι cc)ᴴ μ =
      (ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * openedMul m ccᴴ μ * ((ι ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (ι ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  rw [openedMul_eq_mid, openedMul_eq_mid]
  have e : numberedMul ι m ⊗ₖ μ = (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (m ⊗ₖ μ) *
      ((ι ⊗ₖ ι) ⊗ₖ (1 : Matrix (Y × Y) (Y × Y) ℂ)) := by
    rw [numberedMul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [e, Matrix.mul_assoc, openedMid_numbered ι iso', conjTranspose_kronecker, conjTranspose_one]
  simp only [Matrix.mul_assoc]

/-- The left multiplications of a product read through any map. -/
theorem leftAction_conj {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Φ : Matrix A B ℂ)
    (N : Matrix A (A × A) ℂ) (a : Matrix B Unit ℂ) :
    frobeniusLeftAction (Φᴴ * N * (Φ ⊗ₖ Φ)) a = Φᴴ * frobeniusLeftAction N (Φ * a) * Φ := by
  have e : (Φ ⊗ₖ Φ) * insertLeftUnit a = insertLeftUnit (Φ * a) * Φ := by
    ext ⟨p, q⟩ b
    simp [insertLeftUnit, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold frobeniusLeftAction
  rw [Matrix.mul_assoc (Φᴴ * N), e]
  simp only [Matrix.mul_assoc]

/-- A left multiplication applied to a column is the product applied to the tensor of the two columns. -/
theorem leftAction_mul_kronCol {A : Type} [Fintype A] [DecidableEq A] (N : Matrix A (A × A) ℂ) (a b : Matrix A Unit ℂ) :
    frobeniusLeftAction N a * b = N * Matrix.of (fun (i : A × A) (_ : Unit) => (a ⊗ₖ b) i ((), ())) := by
  ext x u
  simp [frobeniusLeftAction, insertLeftUnit, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The tensor of two maps applied to the tensor of two columns. -/
theorem kron_mul_col {A B : Type} [Fintype A] [Fintype B] (W : Matrix A B ℂ) (u w : Matrix B Unit ℂ) :
    (W ⊗ₖ W) * Matrix.of (fun (i : B × B) (_ : Unit) => (u ⊗ₖ w) i ((), ())) =
      Matrix.of (fun (i : A × A) (_ : Unit) => ((W * u) ⊗ₖ (W * w)) i ((), ())) := by
  ext ⟨p, q⟩ x
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, kroneckerMap_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Numbered

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}

/-- The passage of the host letter through the centre-refined reference. -/
def FineCut.hostAt (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) :
    Matrix (fineHost c × (FineCut.centreWire c).centreRef.X) ((FineCut.centreWire c).centreRef.X × fineHost c) ℂ :=
  (FineCut.centreWire c).centreRef.c none

namespace FineCut.CentreCorner

variable (K : FineCut.CentreCorner c)

set_option hygiene false in
local notation "eT" => extWordIso c.R c.hV c.hp K.bridgeLetters d.strandCarrier c.pass

set_option hygiene false in
local notation "wD" => extWordData c.R c.hV c.hp K.bridgeLetters d.strandCarrier c.pass

set_option hygiene false in
local notation "hO" => FineCentreWire.hostOpened (FineCut.centreWire c) K.hV K.hp K.passing.pass

set_option hygiene false in
local notation "hI" => FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass

/-- The coproduct naturality of the passage of the host letter through the centre-refined reference, in carrier
form. -/
theorem hostAt_copy :
    (FineCut.hostAt c) *
        ((1 : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ) ⊗ₖ d.hostProductMat) =
      (d.hostProductMat ⊗ₖ
          (1 : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ)) *
        successiveCarrierPassage (FineCut.hostAt c) (FineCut.hostAt c) :=
  (matrixCarrierNaturality_iff_block _ _ _).mpr
    (passNatural_of_coproduct ((FineCut.centreWire c).centreRef.natLetter none))

/-- The passage of the opened host through the reference is natural for the product of the fine host. -/
theorem hostMul_passNatural :
    OpenedCarrierData.PassNatural (wD (.tensor (.tensor (.letter true) (.letter false))
      (.tensor (.letter true) (.letter false)))) (wD (.tensor (.letter true) (.letter false)))
      (PassedCarrier.mat c.cHostMul) := by
  unfold OpenedCarrierData.PassNatural
  rw [FineCut.mat_cHostMul c]
  have e : numberedPass (FineCut.centreWire c).refNumbering (FineCut.hostAt c) =
      successiveCarrierPassage (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt true))
        (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt false)) :=
    by unfold FineCut.hostAt FineCentreWire.strandAt; exact FineCentreWire.numbered_host_successive (c := c)
  change successiveCarrierPassage
      (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt true))
      (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt false)) *
      ((1 : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ) ⊗ₖ d.hostProductMat) =
    (d.hostProductMat ⊗ₖ (1 : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ)) *
      successiveCarrierPassage (successiveCarrierPassage
        (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt true))
        (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt false)))
        (successiveCarrierPassage
        (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt true))
        (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt false)))
  rw [← e, ← numberedPass_successive _ finNumbering_iso']
  exact numberedPass_carrierNat _ hostAt_copy

variable (hR : K.ReadersRealizable)

/-- **The opening of the product of the fine host at the corner**: the refined map of the reading of the host
product. -/
def hostMulRm : (succTensor hO hO).letter ⟶ (hO).letter :=
  extRefineBim (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp
    (D₁ := wD (.tensor (.tensor (.letter true) (.letter false)) (.tensor (.letter true) (.letter false))))
    (D₂ := wD (.tensor (.letter true) (.letter false))) (openHom c.strands.hostMul)
    (nat_hostMul K.bridge (K.realizable hR).mulR (K.realizable hR).mulL (K.realizable hR).tau).2

/-- **The carried host product read through the opened hosts.** -/
theorem hostMul_hom_eq :
    BalObj.hom (FineCut.carriedStrands (K.realizable hR)).hostMul =
      ((hI).hom ⊗ₘ (hI).hom) ≫ (succTensorIso hO hO).hom ≫ K.hostMulRm hR ≫ (hI).inv := by
  have h2 : (eT (.tensor (.letter true) (.letter false))).inv = (hI).inv :=
    congrArg Iso.inv (Iso.ext K.eT_host)
  have h3 : BalObj.hom (FineCut.carriedStrands (K.realizable hR)).hostMul =
      (eT (.tensor (.tensor (.letter true) (.letter false)) (.tensor (.letter true) (.letter false)))).hom ≫
        K.hostMulRm hR ≫ (eT (.tensor (.letter true) (.letter false))).inv :=
    congrArg BalObj.hom (K.carried_hostMul_eq hR)
  rw [h3, K.eT_hostSq, h2]
  exact Category.assoc _ _ _

/-- **The matrix of the opening of the host product**: `1 ⊗ μ_host`. -/
theorem mat_hostMulRm :
    BimCat.mat (K.hostMulRm hR) = (show Matrix (hO).letter.bim.ι (succTensor hO hO).letter.bim.ι ℂ from
      (1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ d.hostProductMat) := by
  have e : openHom c.strands.hostMul = carrierHom c.R c.hV c.hp (PassedCarrier.nat c.cHostMul)
      (wordPassed c.R c.hV c.hp d.strandCarrier c.pass
        (.tensor (.tensor (.letter true) (.letter false)) (.tensor (.letter true) (.letter false)))).pass
      (wordPassed c.R c.hV c.hp d.strandCarrier c.pass (.tensor (.letter true) (.letter false))).pass :=
    (openHom_of_opens c.opens_hostMul).trans (carrierOpening_map _)
  have hψ := extCutNatural_carrierHom (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp
    (passP := (wordPassed c.R c.hV c.hp d.strandCarrier c.pass
      (.tensor (.tensor (.letter true) (.letter false)) (.tensor (.letter true) (.letter false)))).pass)
    (passQ := (wordPassed c.R c.hV c.hp d.strandCarrier c.pass (.tensor (.letter true) (.letter false))).pass)
    K.hU (PassedCarrier.nat c.cHostMul) K.hostMul_passNatural
  have h1 : K.hostMulRm hR = extRefineBim (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp _ hψ :=
    extRefineBim_congr (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp e _ hψ
  have h2 := extRefineBim_carrierHom (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp K.hU _
    K.hostMul_passNatural hψ
  rw [h1, h2]
  exact congrArg (fun M => (1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ M) (FineCut.mat_cHostMul c)

/-- **The host product at the corner on two compressed columns is the product of the marks**: the product of the
algebra of the marks of the columns lifted by `U = ι V'`, compressed by `U`. -/
theorem hostMul_mat_eq (u w : Matrix (Fin K.r' × (hO).Y) Unit ℂ) :
    BimCat.mat (K.hostMulRm hR) * (show Matrix (succTensor hO hO).letter.bim.ι Unit ℂ from
      OpenedCarrierData.tensorMap hO hO *
        Matrix.of (fun (i : (Fin K.r' × (hO).Y) × (Fin K.r' × (hO).Y)) (_ : Unit) => (u ⊗ₖ w) i ((), ()))) =
      CentreWireRelations.compress ((FineCut.centreWire c).refNumbering * K.V') *
        (frobeniusLeftAction (FineCut.centreWire c).markMul
          ((((FineCut.centreWire c).refNumbering * K.V') ⊗ₖ
            (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ)) *
              (show Matrix (Fin K.r' × (FineCut.centreWire c).host.Y) Unit ℂ from u)) *
          ((((FineCut.centreWire c).refNumbering * K.V') ⊗ₖ
            (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ)) *
              (show Matrix (Fin K.r' × (FineCut.centreWire c).host.Y) Unit ℂ from w))) := by
  set ι := (FineCut.centreWire c).refNumbering with hι
  set μ : Matrix (hO).Y ((hO).Y × (hO).Y) ℂ := d.hostProductMat
  have hm : BimCat.mat (K.hostMulRm hR) = (1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ μ := K.mat_hostMulRm hR
  have hc : (hO).c = numberedPass ι (FineCut.hostAt c) := by
    change successiveCarrierPassage (numberedPass ι ((FineCut.centreWire c).strandAt true))
      (numberedPass ι ((FineCut.centreWire c).strandAt false)) = _
    unfold FineCut.hostAt FineCentreWire.strandAt
    exact FineCentreWire.numbered_host_successive.symm
  have hN : openedMul (FineCut.centreWire c).refMul (hO).cᴴ μ =
      (ι ⊗ₖ (1 : Matrix (hO).Y (hO).Y ℂ))ᴴ * (show Matrix ((FineCut.centreWire c).centreRef.X × (hO).Y)
        (((FineCut.centreWire c).centreRef.X × (hO).Y) × ((FineCut.centreWire c).centreRef.X × (hO).Y)) ℂ from
          (FineCut.centreWire c).markMul) *
        ((ι ⊗ₖ (1 : Matrix (hO).Y (hO).Y ℂ)) ⊗ₖ (ι ⊗ₖ (1 : Matrix (hO).Y (hO).Y ℂ))) := by
    rw [hc]
    exact openedMul_numbered ι finNumbering_iso' _ _ _
  have hJ := openedMul_eq_jt (FineCut.centreWire c).centreChain.laws (hO).c (hO).cu (hO).cu' (hO).passMul μ
  have k1 : ((1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ μ) * (K.V'ᴴ ⊗ₖ (1 : Matrix ((hO).Y × (hO).Y) ((hO).Y × (hO).Y) ℂ)) =
      (K.V'ᴴ ⊗ₖ (1 : Matrix (hO).Y (hO).Y ℂ)) *
        ((1 : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ) ⊗ₖ μ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  erw [hm]
  change ((1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ μ) * ((K.V'ᴴ ⊗ₖ (1 : Matrix ((hO).Y × (hO).Y) ((hO).Y × (hO).Y) ℂ)) *
      SymPlGH.Evaluation.Odd.Record.jt (refRegAlgebra (FineCut.centreWire c).centreChain.laws)
        (refPassageOf (hO).c (hO).cu (hO).cu') (hO).Y *
      ((K.V' ⊗ₖ (1 : Matrix (hO).Y (hO).Y ℂ)) ⊗ₖ (K.V' ⊗ₖ (1 : Matrix (hO).Y (hO).Y ℂ))) *
      Matrix.of (fun (i : (Fin K.r' × (hO).Y) × (Fin K.r' × (hO).Y)) (_ : Unit) => (u ⊗ₖ w) i ((), ()))) = _
  simp only [← Matrix.mul_assoc]
  rw [k1]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ) ⊗ₖ μ),
    ← hJ, kron_mul_col, ← leftAction_mul_kronCol, hN, leftAction_conj]
  have e1 : ∀ v : Matrix (Fin K.r' × (hO).Y) Unit ℂ,
      (ι ⊗ₖ (1 : Matrix (hO).Y (hO).Y ℂ)) * ((K.V' ⊗ₖ (1 : Matrix (hO).Y (hO).Y ℂ)) * v) =
        ((ι * K.V') ⊗ₖ (1 : Matrix (hO).Y (hO).Y ℂ)) * v := fun v => by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
  have e3 : (K.V'ᴴ ⊗ₖ (1 : Matrix (hO).Y (hO).Y ℂ)) * (ι ⊗ₖ (1 : Matrix (hO).Y (hO).Y ℂ))ᴴ =
      ((ι * K.V')ᴴ ⊗ₖ (1 : Matrix (hO).Y (hO).Y ℂ)) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (K.V'ᴴ ⊗ₖ (1 : Matrix (hO).Y (hO).Y ℂ)), e3, e1, e1]
  rfl


/-! ### The host unit -/

/-- The unit naturality of the passage of the host letter through the centre-refined reference, in carrier form. -/
theorem hostAt_unit :
    (FineCut.hostAt c) *
        ((1 : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ) ⊗ₖ
          FineCodeData.hostLabelUnit (S := S) (T := T)) =
      (FineCodeData.hostLabelUnit (S := S) (T := T) ⊗ₖ
          (1 : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ)) *
        (unitCarrierPassage (H := (FineCut.centreWire c).centreRef.X))ᴴ := by
  set Xc := (FineCut.centreWire c).centreRef.X
  set cp := FineCut.hostAt c
  set uP : Matrix (Xc × Unit) (Unit × Xc) ℂ := unitCarrierPassage (H := Xc)
  set I1 : Matrix (Xc × fineHost c) (Xc × Unit) ℂ :=
    (1 : Matrix Xc Xc ℂ) ⊗ₖ FineCodeData.hostLabelUnit (S := S) (T := T)
  set I2 : Matrix (fineHost c × Xc) (Unit × Xc) ℂ :=
    FineCodeData.hostLabelUnit (S := S) (T := T) ⊗ₖ (1 : Matrix Xc Xc ℂ)
  have h : cpᴴ * I2 = I1 * uP := (FineCut.centreWire c).centreRef.unitLetter none
  have hu : cp * cpᴴ = 1 := (FineCut.centreWire c).centreRef.cu' none
  have hP : uP * uPᴴ = 1 := by
    ext ⟨x, u⟩ ⟨y, u'⟩
    by_cases hxy : x = y <;>
      simp [uP, unitCarrierPassage, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, hxy]
  have h1 : I2 = cp * (I1 * uP) := by rw [← h, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  calc cp * I1 = cp * I1 * (uP * uPᴴ) := by rw [hP, Matrix.mul_one]
    _ = I2 * uPᴴ := by rw [h1]; simp only [Matrix.mul_assoc]

/-- The passage of the opened host through the reference is natural for the unit of the fine host. -/
theorem hostUnit_passNatural :
    OpenedCarrierData.PassNatural (wD .empty) (wD (.tensor (.letter true) (.letter false)))
      (PassedCarrier.mat c.cHostUnit) := by
  unfold OpenedCarrierData.PassNatural
  rw [FineCut.mat_cHostUnit c]
  have e : numberedPass (FineCut.centreWire c).refNumbering (FineCut.hostAt c) =
      successiveCarrierPassage (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt true))
        (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt false)) :=
    by unfold FineCut.hostAt FineCentreWire.strandAt; exact FineCentreWire.numbered_host_successive (c := c)
  change successiveCarrierPassage
      (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt true))
      (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt false)) *
      ((1 : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ) ⊗ₖ
        FineCodeData.hostLabelUnit (S := S) (T := T)) =
    (FineCodeData.hostLabelUnit (S := S) (T := T) ⊗ₖ
        (1 : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ)) *
      extUnitPass (Fin (FineCut.centreWire c).refDim)
  rw [← e, ← numberedPass_unit]
  exact numberedPass_carrierNat _ hostAt_unit

/-- The unit point of the host is realizable. -/
theorem hostUnit_nat (hR : K.ReadersRealizable) : K.bridge.Nat c.strands.hostUnitPt :=
  K.bridge.nat_comp (K.bridge.nat_leftUnitor_inv _)
    (K.bridge.nat_tensorHom (K.realizable hR).unitR (K.realizable hR).unitL)

/-- **The opening of the unit of the fine host at the corner.** -/
def hostUnitRu (hR : K.ReadersRealizable) : (wD .empty).letter ⟶ (hO).letter :=
  extRefineBim (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp
    (D₁ := wD .empty) (D₂ := wD (.tensor (.letter true) (.letter false))) (openHom c.strands.hostUnitPt)
    (K.hostUnit_nat hR).2

/-- **The carried host unit is the realization of the host unit.** -/
theorem carried_hostUnit_eq (hR : K.ReadersRealizable) :
    (FineCut.carriedStrands (K.realizable hR)).host.unit = K.bridge.map c.strands.hostUnitPt (K.hostUnit_nat hR) := by
  change (λ_ (𝟙_ _)).inv ≫ (K.bridge.map c.strands.KR.A.unit (K.realizable hR).unitR ⊗ₘ
    K.bridge.map c.strands.KL.A.unit (K.realizable hR).unitL) = _
  rw [K.bridge.fold_tensorHom]
  erw [K.bridge.fold_leftUnitor_inv]
  rw [K.bridge.fold_comp]
  exact K.bridge.map_eq _ _ rfl

/-- **The matrix of the opening of the host unit**: `1 ⊗ η_host`. -/
theorem mat_hostUnitRu (hR : K.ReadersRealizable) :
    BimCat.mat (K.hostUnitRu hR) = (show Matrix (hO).letter.bim.ι (wD .empty).letter.bim.ι ℂ from
      (1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ FineCodeData.hostLabelUnit (S := S) (T := T)) := by
  have e : openHom c.strands.hostUnitPt = carrierHom c.R c.hV c.hp (PassedCarrier.nat c.cHostUnit)
      (wordPassed c.R c.hV c.hp d.strandCarrier c.pass .empty).pass
      (wordPassed c.R c.hV c.hp d.strandCarrier c.pass (.tensor (.letter true) (.letter false))).pass :=
    (openHom_of_opens c.opens_hostUnit).trans (carrierOpening_map _)
  have hψ := extCutNatural_carrierHom (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp
    (passP := (wordPassed c.R c.hV c.hp d.strandCarrier c.pass .empty).pass)
    (passQ := (wordPassed c.R c.hV c.hp d.strandCarrier c.pass (.tensor (.letter true) (.letter false))).pass)
    K.hU (PassedCarrier.nat c.cHostUnit) K.hostUnit_passNatural
  have h1 : K.hostUnitRu hR = extRefineBim (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp _ hψ :=
    extRefineBim_congr (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp e _ hψ
  have h2 := extRefineBim_carrierHom (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp K.hU _
    K.hostUnit_passNatural hψ
  rw [h1, h2]
  exact congrArg (fun M => (1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ M) (FineCut.mat_cHostUnit c)

end FineCut.CentreCorner

end SymPlGH.Paper.Section15
