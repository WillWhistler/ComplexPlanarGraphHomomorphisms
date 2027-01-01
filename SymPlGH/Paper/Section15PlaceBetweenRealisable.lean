module

public import SymPlGH.Paper.Section15PiecesChartArcPieces
public import SymPlGH.Paper.Section15PiecesChartArcReal

/-!
# Lemma 15.76: realisability of maps placed between strings

* `dwSplit_split_realisable`, `dwSplit_join_realisable`: the string of legs of `(Vᵛ V)^(A B)` is that of `(Vᵛ V)^A`
  beside that of `(Vᵛ V)^B`;
* `dwSplit_sameBlocks`: the carrier of `(Vᵛ V)^(A B)` is the tensor of the carriers;
* `placeBetween_realisable`: a realisable map of strings placed between two strings, `1_L ⊗ f ⊗ 1_R`, is realisable.

Paper: Lemma 15.76; Lemma 13.restriction.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "JL" => jointLegCarrier lxfer Wc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LNR" => LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc


open WordChart

theorem sameBlocks_congr {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {X X₀ : Type} [Fintype X]
    [DecidableEq X] [Fintype X₀] [DecidableEq X₀] {U₀ : F.Carrier X₀} {V : F.Carrier X} {e e' : X₀ ≃ X}
    (h : SameBlocks U₀ V e) (he : ∀ x, e x = e' x) : SameBlocks U₀ V e' := by
  rw [Equiv.ext he] at h; exact h

theorem sameBlocks_tensor_left' {X X₀ Y : Type} [Fintype X] [DecidableEq X] [Fintype X₀] [DecidableEq X₀]
    [Fintype Y] [DecidableEq Y] (A : (Fp).Carrier Y) {U₀ : (Fp).Carrier X₀} {V : (Fp).Carrier X} {e : X₀ ≃ X}
    (h : SameBlocks U₀ V e) : SameBlocks (U₀.tensor A) (V.tensor A) (Equiv.prodCongr e (Equiv.refl Y)) := by
  intro s a b x x'
  simp only [FrobCodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Equiv.prodCongr_apply, Equiv.coe_refl, h s]
  rfl

include positive in
/-- **The string of legs of `(Vᵛ V)^(A B)` is that of `(Vᵛ V)^A` beside that of `(Vᵛ V)^B`.** -/
theorem dwSplit_split_realisable {ι : Type} : ∀ A B : List ι,
    (Ls (doubledWord (A ++ B).length)).Realisable ((Ls (doubledWord A.length)).tensor (Ls (doubledWord B.length)))
      (coordRelabel (dwSplit (q := q) A B).symm)
  | [], B => (legString_wire (M := M) C positive (doubledWord B.length)).unitLeft
  | _ :: A, B => by
    have hf := legWord_wire (M := M) C positive false
    have ht := legWord_wire (M := M) C positive true
    have hA := legString_wire (M := M) C positive (doubledWord A.length)
    have hB := legString_wire (M := M) C positive (doubledWord B.length)
    have h1 := hf.tensor (ht.tensor (dwSplit_split_realisable A B))
    have h2 := hf.tensor (Realisable.assocL ht hA hB)
    have h3 := Realisable.assocL hf (ht.tensor_one hA) hB
    refine ((h1.comp h2).comp h3).of_eq ?_
    rw [one_kron_coordRelabel, one_kron_coordRelabel, one_kron_coordRelabel, coordRelabel_mul_coordRelabel,
      coordRelabel_mul_coordRelabel]
    exact coordRelabel_congr fun _ => rfl

include positive in
/-- **The string of legs of `(Vᵛ V)^A` beside that of `(Vᵛ V)^B` is that of `(Vᵛ V)^(A B)`.** -/
theorem dwSplit_join_realisable {ι : Type} : ∀ A B : List ι,
    ((Ls (doubledWord A.length)).tensor (Ls (doubledWord B.length))).Realisable (Ls (doubledWord (A ++ B).length))
      (coordRelabel (dwSplit (q := q) A B))
  | [], B => (legString_wire (M := M) C positive (doubledWord B.length)).unitLeft_symm
  | _ :: A, B => by
    have hf := legWord_wire (M := M) C positive false
    have ht := legWord_wire (M := M) C positive true
    have hA := legString_wire (M := M) C positive (doubledWord A.length)
    have hB := legString_wire (M := M) C positive (doubledWord B.length)
    have h3 := Realisable.assocR hf (ht.tensor_one hA) hB
    have h2 := hf.tensor (Realisable.assocR ht hA hB)
    have h1 := hf.tensor (ht.tensor (dwSplit_join_realisable A B))
    refine ((h3.comp h2).comp h1).of_eq ?_
    rw [one_kron_coordRelabel, one_kron_coordRelabel, one_kron_coordRelabel, coordRelabel_mul_coordRelabel,
      coordRelabel_mul_coordRelabel]
    exact coordRelabel_congr fun _ => rfl

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

/-- **The carrier of `(Vᵛ V)^(A B)` is the tensor of the carriers of `(Vᵛ V)^A` and `(Vᵛ V)^B`.** -/
theorem dwSplit_sameBlocks {ι : Type} : ∀ A B : List ι,
    SameBlocks (JL (doubledWord (A ++ B).length)) ((JL (doubledWord A.length)).tensor (JL (doubledWord B.length)))
      (dwSplit (q := q) A B)
  | [], B => (sameBlocks_unit_tensor (A := JL (doubledWord 0))
      (jointLeg_nil_block M xfer roots conj keep positive d lxfer hpc Wc) (JL (doubledWord B.length))).symm
  | _ :: A, B => by
    have h1 := chart_arc_split M xfer roots conj keep positive d lxfer hpc (A ++ B).length
    have h2 := sameBlocks_tensor_right M xfer roots conj keep positive d lxfer hpc (V₀) (dwSplit_sameBlocks A B)
    have h3 := (sameBlocks_assoc (V₀) (JL (doubledWord A.length)) (JL (doubledWord B.length))).symm
    have h4 := sameBlocks_tensor_left' M xfer roots conj keep positive d lxfer hpc (JL (doubledWord B.length))
      (chart_arc_split M xfer roots conj keep positive d lxfer hpc A.length).symm
    exact sameBlocks_congr (h1.trans (h2.trans (h3.trans h4))) fun ⟨_, _, _⟩ => rfl

include positive in
/-- **A realisable map of strings placed between two strings is realisable** (Lemma 15.76): for a realisable map `f`
from `𝒩 ⊗ (Vᵛ V)^B` to `𝒩 ⊗ (Vᵛ V)^A`, the map `1_L ⊗ f ⊗ 1_R`, `𝒩` carried past the doubled wires of `L`. -/
theorem placeBetween_realisable {ι : Type} : ∀ (L A B Rw : List ι)
    {f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ},
    LNR (JL (doubledWord B.length)) (JL (doubledWord A.length)) (Ls (doubledWord B.length)) (Ls (doubledWord A.length)) f →
    LNR (JL (doubledWord (L ++ (B ++ Rw)).length)) (JL (doubledWord (L ++ (A ++ Rw)).length))
      (Ls (doubledWord (L ++ (B ++ Rw)).length)) (Ls (doubledWord (L ++ (A ++ Rw)).length)) (placeBetween (cP) L A B Rw f)
  | [], A, B, Rw, f, hf => by
    have hK := liftNumberingRealisable_kron_one M xfer roots conj keep positive d lxfer hpc hper R
      (JL (doubledWord Rw.length)) (legString_wire (M := M) C positive (doubledWord B.length))
      (legString_wire (M := M) C positive (doubledWord A.length)) (legString_wire (M := M) C positive (doubledWord Rw.length)) hf
    have h := liftNumberingRealisable_reindex M xfer roots conj keep positive d lxfer hpc hper R
      (dwSplit_sameBlocks M xfer roots conj keep positive d lxfer hpc B Rw)
      (dwSplit_sameBlocks M xfer roots conj keep positive d lxfer hpc A Rw)
      (dwSplit_split_realisable M positive B Rw) (dwSplit_join_realisable M positive A Rw) hK
    rw [Matrix.submatrix_submatrix] at h
    exact h
  | _ :: L, A, B, Rw, f, hf => by
    have hW := legString_wire (M := M) C positive (doubledWord (L ++ (B ++ Rw)).length)
    have hW' := legString_wire (M := M) C positive (doubledWord (L ++ (A ++ Rw)).length)
    have hB := liftNumberingRealisable_passOver M xfer roots conj keep positive d lxfer hpc hper R hW hW'
      (placeBetween_realisable L A B Rw hf)
    have hgoal := liftNumberingRealisable_reindex M xfer roots conj keep positive d lxfer hpc hper R
      (chart_arc_split M xfer roots conj keep positive d lxfer hpc (L ++ (B ++ Rw)).length)
      (chart_arc_split M xfer roots conj keep positive d lxfer hpc (L ++ (A ++ Rw)).length)
      (legString_split_realisable (M := M) positive [false, true] (doubledWord (L ++ (B ++ Rw)).length))
      (legString_join_realisable (M := M) positive [false, true] (doubledWord (L ++ (A ++ Rw)).length)) hB
    rw [Matrix.submatrix_submatrix] at hgoal
    exact hgoal

/-- `X ⊗ 1` on the one-point space determines `X`. -/
theorem kron_one_unit_inj {m n : Type} {X Y : Matrix m n ℂ}
    (h : X ⊗ₖ (1 : Matrix Unit Unit ℂ) = Y ⊗ₖ (1 : Matrix Unit Unit ℂ)) : X = Y := by
  ext i j
  have := congrFun (congrFun h (i, ())) (j, ())
  simpa [Matrix.kroneckerMap_apply] using this

theorem kron_one_unit_submatrix {m n : Type} (F : Matrix (m × Unit) (n × Unit) ℂ) :
    F = F.submatrix (fun i => (i, ())) (fun j => (j, ())) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  simp [Matrix.kroneckerMap_apply]

include positive in
/-- **A realisable map of `𝒩` beside the empty string is a realisable map of lifts.** -/
theorem liftNumberingRealisable_nil_of {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R A) :
    LNR (JL []) (JL []) (Ls []) (Ls []) (A ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)) := by
  obtain ⟨F, hFc, hF, hFull, hFl, hFrt⟩ := hA
  obtain ⟨c, hc, hFr⟩ := (fullListRealisable_iff_frameWC M xfer roots conj keep positive d lxfer hpc hper F).1 hFull
  refine ⟨F ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ), ?_, ?_, ⟨c, hc, ?_⟩, fun x => ?_, fun z => ?_⟩
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hFc]
  · rw [← Matrix.mul_kronecker_mul, hF, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  · have h := hFr.tensor (legString_wire (M := M) C positive [])
    rw [Matrix.smul_kronecker] at h
    exact h
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hFl x]
  · have e := frameRight_literal Cs (jointLegCarrier lxfer Wc [])
      (jointLeg_nil_block M xfer roots conj keep positive d lxfer hpc Wc) z
    change frameRight Cs (jointLegCarrier lxfer Wc []) z * _ = _ * frameRight Cs (jointLegCarrier lxfer Wc []) z
    rw [e, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hFrt z]

include positive in
/-- **A realisable map of lifts beside the empty string is a realisable map of `𝒩`.** -/
theorem numberingRealisable_of_lift_nil {A : Matrix (Fin k) (Fin k) ℂ}
    (hT : LNR (JL []) (JL []) (Ls []) (Ls []) (A ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ))) :
    NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R A := by
  obtain ⟨F, hFc, hF, ⟨c, hc, hFr⟩, hFl, hFrt⟩ := hT
  set F₀ := F.submatrix (fun i => (i, ())) (fun j => (j, ())) with hF₀
  have hFF : F = F₀ ⊗ₖ (1 : Matrix Unit Unit ℂ) := kron_one_unit_submatrix F
  refine ⟨F₀, ?_, ?_, ?_, fun x => ?_, fun z => ?_⟩
  · apply kron_one_unit_inj
    have h := hFc
    rw [hFF, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at h
    exact h
  · apply kron_one_unit_inj
    have h := hF
    rw [hFF, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul] at h
    exact h
  · refine ⟨c, hc, ?_⟩
    have hW := frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs
    have h := ((hW.unitRight C conj keep).comp hFr).comp (hW.unitRight_symm)
    refine h.of_eq ?_
    rw [← Matrix.mul_assoc, hFF, coordRelabel_mul_mul_coordRelabel]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    simp only [mul_eq_mul_left_iff]
    left
    show F₀ i j * (1 : Matrix Unit Unit ℂ) () () = F₀ i j
    simp
  · apply kron_one_unit_inj
    have h := hFl x
    rw [hFF, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at h
    exact h
  · have e := frameRight_literal Cs (jointLegCarrier lxfer Wc [])
      (jointLeg_nil_block M xfer roots conj keep positive d lxfer hpc Wc) z
    have h := hFrt z
    change frameRight Cs (jointLegCarrier lxfer Wc []) z * F = F * frameRight Cs (jointLegCarrier lxfer Wc []) z at h
    rw [e, hFF, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at h
    exact kron_one_unit_inj h

end SymPlGH.Paper.Section15Steps
