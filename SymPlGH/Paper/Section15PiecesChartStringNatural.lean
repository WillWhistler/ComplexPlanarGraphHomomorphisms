module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs
public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd
public import SymPlGH.Paper.Section15PiecesChartActHom
public import SymPlGH.Paper.Section15PiecesPassages1572
public import SymPlGH.Evaluation.Odd.Codes.PassReaderRead

/-!
# Naturality of the action of a word on a string of pieces

A word of bundles passes the first doubled wire by a map of carriers.
After this passage the head and tail readers act on their respective
wires. Their tensor product gives the action of the word, so naturality
for each code passes to the whole string and then to the numbering.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Tensor

variable {σ X W Y T : Type} [Fintype σ] [DecidableEq σ]
  [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
  [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T] {F : FrobCodeFamily σ}

/-- Compose the passage of the second line through the first carrier with
the tensor product of the two readers. -/
theorem chart_string_tensor_natural (A : F.Carrier X) (D : F.Carrier W) (V : F.Carrier Y)
    (U : F.Carrier T) (B : X → Matrix Y Y ℂ) (C : W → Matrix T T ℂ)
    (P : Matrix (Y × W) (W × Y) ℂ)
    (hB : ∀ s, PassReaderNatural (V.pass s) (A.pass s) B)
    (hC : ∀ s, PassReaderNatural (U.pass s) (D.pass s) C)
    (hP : FrobCodeFamily.Carrier.Hom (D.tensor V) (V.tensor D) P) (s : σ) :
    PassReaderNatural ((V.tensor U).pass s) ((A.tensor D).pass s)
      (fun p => ∑ w', (B p.1 * Matrix.of (fun i j => P (i, w') (p.2, j))) ⊗ₖ C w') := by
  let L : Matrix Y (X × Y) ℂ := Matrix.of fun y p => B p.1 y p.2
  let N : Matrix T (W × T) ℂ := Matrix.of fun t p => C p.1 t p.2
  have hL := carrierHom_of_passReaderNatural A V L hB
  have hN := carrierHom_of_passReaderNatural D U N hC
  have h₁ := frobHom_submatrix (sameBlocks_assoc A D V) (sameBlocks_assoc A V D)
    (frobHom_tensor (frobHom_one A) hP)
  have h₂ := frobHom_submatrix (sameBlocks_assoc (A.tensor D) V U).symm
    (sameBlocks_assoc (A.tensor V) D U).symm (frobHom_tensor h₁ (frobHom_one U))
  have h := frobHom_comp h₂ (frobHom_tensor hL hN)
  let Q := (((((1 : Matrix X X ℂ) ⊗ₖ P).submatrix (Equiv.prodAssoc X Y W)
      (Equiv.prodAssoc X W Y)) ⊗ₖ (1 : Matrix T T ℂ))).submatrix
      (Equiv.prodAssoc (X × Y) W T).symm (Equiv.prodAssoc (X × W) Y T).symm
  have hn := passReaderNatural_of_onePassHom (C := (V.tensor U).pass s) (Lz := (A.tensor D).pass s)
    (N := (L ⊗ₖ N) * Q) (fun a b => h s a b)
  have he : (fun p : X × W => Matrix.of fun i j => ((L ⊗ₖ N) * Q) i (p, j)) =
      fun p => ∑ w', (B p.1 * Matrix.of (fun i j => P (i, w') (p.2, j))) ⊗ₖ C w' := by
    funext ⟨x, w⟩
    ext ⟨y, t⟩ ⟨y', t'⟩
    simp only [L, N, Q, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
      Equiv.prodAssoc_symm_apply, Matrix.one_apply, Matrix.sum_apply,
      ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rwa [he] at hn

end Tensor

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "wc" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Vc" => doubledCarrier M xfer roots conj keep positive d lxfer hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sc" => stringCarrier M xfer roots conj keep positive d lxfer hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

/-- The passage of an entire word through one doubled wire is a map of carriers. -/
theorem liftWordPassDW_jointHom : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    FrobCodeFamily.Carrier.Hom ((wc U).tensor Vc) ((Vc).tensor (wc U))
      (liftWordPassDW M xfer roots conj keep positive d hpc U)
  | [] => by
    have h := frobHom_submatrix
      (sameBlocks_unit_tensor (A := wc []) (liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc) Vc)
      (sameBlocks_tensor_unit (A := wc []) (liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc) Vc)
      (frobHom_one Vc)
    have e : liftWordPassDW M xfer roots conj keep positive d hpc [] =
        (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ).submatrix
          (Equiv.prodPUnit _) (Equiv.punitProd _) := by
      ext ⟨x, ⟨⟩⟩ ⟨⟨⟩, y⟩
      simp [liftWordPassDW, Matrix.one_apply]
    rw [e]
    exact h
  | B :: U => by
    have ht := frobHom_submatrix (sameBlocks_assoc (bc B) (wc U) Vc) (sameBlocks_assoc (bc B) Vc (wc U))
      (frobHom_tensor (frobHom_one (bc B)) (liftWordPassDW_jointHom U))
    have hh := frobHom_submatrix (SameBlocks.refl (((bc B).tensor Vc).tensor (wc U)))
      (sameBlocks_assoc Vc (bc B) (wc U)).symm
      (frobHom_tensor (bundlePassB_jointHom M xfer roots conj keep positive d lxfer hpc B) (frobHom_one (wc U)))
    exact frobHom_comp ht hh

/-- Naturality of the word action for each code of the joint family. -/
theorem chart_string_slices_natural : ∀ (n : ℕ) (s : Bool ⊕ PartCIndex),
    PassReaderNatural ((Sc n).pass s) ((wc (zw n)).pass s) (Sl n)
  | 0, s => by
    change PassReaderNatural ((wc []).pass s) ((wc []).pass s) (fun _ => (1 : Matrix Unit Unit ℂ))
    intro a b x
    simp [liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc]
    split <;> simp [Matrix.one_apply, ite_smul]
  | n + 1, s => by
    have h := chart_string_tensor_natural (bc Z₀) (wc (zw n)) Vc (Sc n)
      (chartSlices M xfer roots conj keep positive d hpc) (Sl n)
      (liftWordPassDW M xfer roots conj keep positive d hpc (zw n))
      (chartSlices_natural M xfer roots conj keep positive d lxfer hpc)
      (chart_string_slices_natural n)
      (liftWordPassDW_jointHom M xfer roots conj keep positive d lxfer hpc (zw n)) s
    exact Codes.PassReaderNatural.reindex_letter h (strAppendEquiv [false, true] (doubledWord n))

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- The action of a word of bundles on the doubled wires is natural for the numbering. -/
theorem chart_string_natural (n : ℕ) :
    PassReaderNatural (stringNumPass M xfer roots conj keep positive d lxfer hpc R n).c
      (wordNumPass M xfer roots conj keep positive d lxfer hpc R n).c (Sl n) :=
  carrierPass_chart_natural R (Sc n) (wc (zw n)) (Sl n)
    (chart_string_slices_natural M xfer roots conj keep positive d lxfer hpc n)

end SymPlGH.Paper.Section15Steps
