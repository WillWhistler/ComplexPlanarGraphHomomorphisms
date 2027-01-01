module

public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftPass
public import SymPlGH.Paper.Section15PiecesProjRealisable
public import SymPlGH.Paper.Section15PiecesLiftCross
public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftOnePiece

/-!
# Lemma 15.75 (T2a): the transport through one piece is realisable

At the family of Lemma 15.67(a), with the numbering `𝒩` adjoined:

* `realisable_reassoc`, `realisable_reassoc_symm`: regrouping three wires on both sides keeps a map realisable;
* `liftNumberingRealisable_kron_one`: **a realisable map of lifts beside a carrier is a realisable map of lifts**
  (`T ↦ T ⊗ 1_U`), its list extension `F ⊗ 1_U` commuting with the right actions through the two carriers side by
  side.

Paper: Lemma 15.75 (T2a), the proof, *the transport through one piece* (`tp_Y(g)` is realisable); Lemma 13.restriction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "FW" => frameWC M xfer roots conj keep positive d lxfer hpc hper Cs

section Reassoc

variable {X Y Z X' Y' Z' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] [Fintype Z'] [DecidableEq Z']
  {A : WordChart (FramedCyclicPresentation.localPalette D period) X}
  {B : WordChart (FramedCyclicPresentation.localPalette D period) Y}
  {E : WordChart (FramedCyclicPresentation.localPalette D period) Z}
  {A' : WordChart (FramedCyclicPresentation.localPalette D period) X'}
  {B' : WordChart (FramedCyclicPresentation.localPalette D period) Y'}
  {E' : WordChart (FramedCyclicPresentation.localPalette D period) Z'}

/-- **Regrouping three wires on both sides keeps a map realisable**: `(A B) E → (A′ B′) E′` read as
`A (B E) → A′ (B′ E′)`. -/
theorem realisable_reassoc (hA : A.Realisable A 1) (hB : B.Realisable B 1) (hE : E.Realisable E 1)
    (hA' : A'.Realisable A' 1) (hB' : B'.Realisable B' 1) (hE' : E'.Realisable E' 1)
    {f : Matrix ((X' × Y') × Z') ((X × Y) × Z) ℂ} (h : ((A.tensor B).tensor E).Realisable ((A'.tensor B').tensor E') f) :
    (A.tensor (B.tensor E)).Realisable (A'.tensor (B'.tensor E'))
      (f.submatrix (Equiv.prodAssoc X' Y' Z').symm (Equiv.prodAssoc X Y Z).symm) := by
  have h1 := ((WordChart.Realisable.assocL hA hB hE).comp h).comp (WordChart.Realisable.assocR hA' hB' hE')
  refine h1.of_eq ?_
  rw [coordRelabel_mul, mul_coordRelabel]
  ext p r
  rfl

/-- **Regrouping three wires on both sides keeps a map realisable**, the other way. -/
theorem realisable_reassoc_symm (hA : A.Realisable A 1) (hB : B.Realisable B 1) (hE : E.Realisable E 1)
    (hA' : A'.Realisable A' 1) (hB' : B'.Realisable B' 1) (hE' : E'.Realisable E' 1)
    {f : Matrix (X' × (Y' × Z')) (X × (Y × Z)) ℂ} (h : (A.tensor (B.tensor E)).Realisable (A'.tensor (B'.tensor E')) f) :
    ((A.tensor B).tensor E).Realisable ((A'.tensor B').tensor E')
      (f.submatrix (Equiv.prodAssoc X' Y' Z') (Equiv.prodAssoc X Y Z)) := by
  have h1 := ((WordChart.Realisable.assocR hA hB hE).comp h).comp (WordChart.Realisable.assocL hA' hB' hE')
  refine h1.of_eq ?_
  rw [coordRelabel_mul, mul_coordRelabel]
  ext p r
  rfl

end Reassoc

theorem tpKron_one_reassoc {H H' S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (L : Matrix H H' ℂ) :
    ((L ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc H S T).symm
        (Equiv.prodAssoc H' S T).symm = L ⊗ₖ (1 : Matrix (S × T) (S × T) ℂ) := by
  ext ⟨n, s, t⟩ ⟨m, s', t'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq]
  split_ifs <;> simp_all

theorem kron_one_reassoc_mul {H H' H'' S S' S'' T : Type} [Fintype H'] [Fintype S'] [Fintype T] [DecidableEq T]
    (F : Matrix (H × S) (H' × S') ℂ) (G : Matrix (H' × S') (H'' × S'') ℂ) :
    (F ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc H S T).symm (Equiv.prodAssoc H' S' T).symm *
        (G ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc H' S' T).symm (Equiv.prodAssoc H'' S'' T).symm =
      ((F * G) ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc H S T).symm (Equiv.prodAssoc H'' S'' T).symm := by
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

section KronOne

variable {Y Y' Yu : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Yu] [DecidableEq Yu]
  {V : (Fp).Carrier Y} {V' : (Fp).Carrier Y'} (U : (Fp).Carrier Yu)
  {W : WordChart (FramedCyclicPresentation.localPalette D period) Y}
  {W' : WordChart (FramedCyclicPresentation.localPalette D period) Y'}
  {WU : WordChart (FramedCyclicPresentation.localPalette D period) Yu}

/-- **The right actions through two carriers side by side pass `F ⊗ 1_U`** when `F` intertwines those through the
first carriers. -/
theorem listRightThrough_tensor_kron_one {F : Matrix (Cs.frameCode.H × Y') (Cs.frameCode.H × Y) ℂ}
    (hF : ∀ z, listRightThrough M xfer roots conj keep positive d lxfer hpc V' z * F =
      F * listRightThrough M xfer roots conj keep positive d lxfer hpc V z) (z : Cs.frameCode.H → ℂ) :
    listRightThrough M xfer roots conj keep positive d lxfer hpc (V'.tensor U) z *
        (F ⊗ₖ (1 : Matrix Yu Yu ℂ)).submatrix (Equiv.prodAssoc _ Y' Yu).symm (Equiv.prodAssoc _ Y Yu).symm =
      (F ⊗ₖ (1 : Matrix Yu Yu ℂ)).submatrix (Equiv.prodAssoc _ Y' Yu).symm (Equiv.prodAssoc _ Y Yu).symm *
        listRightThrough M xfer roots conj keep positive d lxfer hpc (V.tensor U) z := by
  have e1 := frameRight_tensor Cs V' U z
  have e2 := frameRight_tensor Cs V U z
  change frameRight Cs (V'.tensor U) z * _ = _ * frameRight Cs (V.tensor U) z
  rw [e1, e2, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]
  congr 2
  exact hF (Pi.single t 1)

include conj keep in
/-- **A realisable map of lifts beside a carrier is a realisable map of lifts**: `T ⊗ 1_U`, with the list extension
`F ⊗ 1_U`. -/
theorem liftNumberingRealisable_kron_one (hW : W.Realisable W 1) (hW' : W'.Realisable W' 1)
    (hWU : WU.Realisable WU 1) {T : Matrix (Fin k × Y') (Fin k × Y) ℂ}
    (hT : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R V V' W W' T) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (V.tensor U) (V'.tensor U)
      (W.tensor WU) (W'.tensor WU)
      ((T ⊗ₖ (1 : Matrix Yu Yu ℂ)).submatrix (Equiv.prodAssoc (Fin k) Y' Yu).symm
        (Equiv.prodAssoc (Fin k) Y Yu).symm) := by
  obtain ⟨F, hFc, hF, ⟨c, hc, hFr⟩, hFl, hFrt⟩ := hT
  have hFW := frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs
  refine ⟨(F ⊗ₖ (1 : Matrix Yu Yu ℂ)).submatrix (Equiv.prodAssoc _ Y' Yu).symm (Equiv.prodAssoc _ Y Yu).symm,
    ?_, ?_, ⟨c, hc, ?_⟩, fun x => ?_, fun z => listRightThrough_tensor_kron_one M xfer roots conj keep positive d
      lxfer hpc U hFrt z⟩
  · rw [← tpKron_one_reassoc, ← tpKron_one_reassoc, kron_one_reassoc_mul, kron_one_reassoc_mul, hFc]
  · simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at hF ⊢
    rw [← tpKron_one_reassoc, kron_one_reassoc_mul, hF, ← kron_one_reassoc_mul, ← kron_one_reassoc_mul,
      tpKron_one_reassoc, tpKron_one_reassoc]
  · have h := realisable_reassoc hFW hW hWU hFW hW' hWU (hFr.tensor hWU)
    refine h.of_eq ?_
    rw [Matrix.smul_kronecker]
    rfl
  · rw [← tpKron_one_reassoc, ← tpKron_one_reassoc, kron_one_reassoc_mul, kron_one_reassoc_mul, hFl]

end KronOne

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer Wc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LsD" => KindCharts.legString (shoreKindCharts M) [false, true]

section Psi

variable {B B' : LiftObj M xfer roots conj keep positive d hpc}

include conj keep in
/-- **The passage of a lift through a piece is a realisable map of lifts**, from `X̲ ⊗ Vᵛ V` to `Vᵛ V ⊗ X̲`:
`R_{X,Y} = (G ⊗ 1) R̲_{X,Vᵛ V}`. -/
theorem piecePass_liftNumberingRealisable (x : Cs.X pieceSort) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R ((bc B).tensor V₀) ((V₀).tensor (bc B))
      ((bundleWC M B).tensor LsD) ((LsD).tensor (bundleWC M B))
      ((piecePass M xfer roots conj keep positive d lxfer hpc R B x).submatrix
        (Equiv.prodAssoc (Fin k) DW B.L).symm (Equiv.prodAssoc (Fin k) B.L DW).symm) := by
  have hL := legString_wire (M := M) C positive [false, true]
  have hB := bundleWC_wire M B
  have hG := liftNumberingRealisable_kron_one M xfer roots conj keep positive d lxfer hpc hper R (bc B) hL hL hB
    (pieceProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  have hρ : ((bundleWC M B).tensor LsD).Realisable ((LsD).tensor (bundleWC M B))
      (bundlePassB M xfer roots conj keep positive d B [false, true]) :=
    bundleString_realisable M xfer roots conj keep positive d B lxfer [false, true]
  have hP := liftNumberingRealisable_one_kron_hom M xfer roots conj keep positive d lxfer hpc hper R
    (bundlePassB_jointHom M xfer roots conj keep positive d lxfer hpc B) hρ
  have e : (piecePass M xfer roots conj keep positive d lxfer hpc R B x).submatrix
      (Equiv.prodAssoc (Fin k) DW B.L).symm (Equiv.prodAssoc (Fin k) B.L DW).symm =
      ((pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
        (Equiv.prodAssoc (Fin k) DW B.L).symm (Equiv.prodAssoc (Fin k) DW B.L).symm) *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B [false, true]) := by
    have h1 : piecePass M xfer roots conj keep positive d lxfer hpc R B x =
        pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x *
          liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B :=
      liftDoubledPass_mul_liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x
    rw [h1, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) DW B.L).symm]
    rfl
  rw [e]
  exact liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hG hP

include conj keep in
/-- **`Ψ = R_{X′,Y} (g ⊗ 1) R_{X,Y}^*` is a realisable map of lifts** for a realisable map `g` of the lifts. -/
theorem piecePsi_liftNumberingRealisable (x : Cs.X pieceSort) {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (hg : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (bc B) (bc B')
      (bundleWC M B) (bundleWC M B') g) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R ((V₀).tensor (bc B)) ((V₀).tensor (bc B'))
      ((LsD).tensor (bundleWC M B)) ((LsD).tensor (bundleWC M B'))
      ((piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g).submatrix
        (Equiv.prodAssoc (Fin k) DW B'.L).symm (Equiv.prodAssoc (Fin k) DW B.L).symm) := by
  have hL := legString_wire (M := M) C positive [false, true]
  have h1 := piecePass_liftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (B := B') x
  have h2 := liftNumberingRealisable_kron_one M xfer roots conj keep positive d lxfer hpc hper R (V₀)
    (bundleWC_wire M B) (bundleWC_wire M B') hL hg
  have h3 := liftNumberingRealisable_adjoint M xfer roots conj keep positive d lxfer hpc hper R
    (piecePass_liftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (B := B) x)
  have e : (piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g).submatrix
      (Equiv.prodAssoc (Fin k) DW B'.L).symm (Equiv.prodAssoc (Fin k) DW B.L).symm =
      (piecePass M xfer roots conj keep positive d lxfer hpc R B' x).submatrix
        (Equiv.prodAssoc (Fin k) DW B'.L).symm (Equiv.prodAssoc (Fin k) B'.L DW).symm *
      ((g ⊗ₖ (1 : Matrix DW DW ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
      ((piecePass M xfer roots conj keep positive d lxfer hpc R B x).submatrix
        (Equiv.prodAssoc (Fin k) DW B.L).symm (Equiv.prodAssoc (Fin k) B.L DW).symm)ᴴ := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  rw [e]
  exact liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R
    (liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R h1 h2) h3

end Psi

section TraceDW

variable {Hh Hh' : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Hh'] [DecidableEq Hh']

/-- The partial trace over the doubled wire on the left, from `Vᵛ V ⊗ Hh` to `Vᵛ V ⊗ Hh′`. -/
def ptrDW (E : Matrix (DW × Hh') (DW × Hh) ℂ) : Matrix Hh' Hh ℂ :=
  Matrix.of fun a b => ∑ s, E (s, a) (s, b)

theorem ptrDW_eq_cup (E : Matrix (DW × Hh') (DW × Hh) ℂ) :
    ptrDW E = (cupBesideL (X := Hh') (q := q))ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ E) * cupBesideL (X := Hh) := by
  ext x y
  simp only [ptrDW, cupBesideL, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, apply_ite star, star_one, star_zero]
  simp only [ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq]

theorem ptrDW_smul (a : ℂ) (E : Matrix (DW × Hh') (DW × Hh) ℂ) : ptrDW (a • E) = a • ptrDW E := by
  ext x y
  simp only [ptrDW, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- **The partial trace commutes with the maps commuting with the two sides of a cup**, for maps between two
different wires beside the doubled wire. -/
theorem ptrDW_comm_of_cup (F' : Matrix (DW × Hh') (DW × Hh) ℂ) (Lx' : Matrix Hh' Hh' ℂ) (Lx : Matrix Hh Hh ℂ)
    (Q' : Matrix ((DW × DW) × Hh') ((DW × DW) × Hh') ℂ) (Q : Matrix ((DW × DW) × Hh) ((DW × DW) × Hh) ℂ)
    (hQF : Q' * ((1 : Matrix DW DW ℂ) ⊗ₖ F').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix DW DW ℂ) ⊗ₖ F').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) * Q)
    (hQr : Q * (cupDW (q := q) ⊗ₖ (1 : Matrix Hh Hh ℂ)) = (cupDW (q := q) ⊗ₖ (1 : Matrix Hh Hh ℂ)) *
      ((1 : Matrix (strType q []) (strType q []) ℂ) ⊗ₖ Lx))
    (hQl : (cupDW (q := q) ⊗ₖ (1 : Matrix Hh' Hh' ℂ))ᴴ * Q' =
      ((1 : Matrix (strType q []) (strType q []) ℂ) ⊗ₖ Lx') * (cupDW (q := q) ⊗ₖ (1 : Matrix Hh' Hh' ℂ))ᴴ) :
    Lx' * ptrDW F' = ptrDW F' * Lx := by
  have htr : ∀ {G G' : Type} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']
      (E : Matrix (DW × G') (DW × G) ℂ),
      (cupDW (q := q) ⊗ₖ (1 : Matrix G' G' ℂ))ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ E).submatrix (Equiv.prodAssoc _ _ _)
        (Equiv.prodAssoc _ _ _) * (cupDW (q := q) ⊗ₖ (1 : Matrix G G ℂ)) =
      (1 : Matrix (strType q []) (strType q []) ℂ) ⊗ₖ ptrDW E := by
    intro G G' _ _ _ _ E
    ext ⟨⟨⟩, h⟩ ⟨⟨⟩, h'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.one_apply, Fintype.sum_prod_type, cupDW,
      Matrix.of_apply, ptrDW]
    simp only [apply_ite star, star_one, star_zero, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, ite_and]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Equiv.apply_eq_iff_eq]
  set J := (cupDW (q := q) ⊗ₖ (1 : Matrix Hh Hh ℂ))
  set J' := (cupDW (q := q) ⊗ₖ (1 : Matrix Hh' Hh' ℂ))
  set Fb := ((1 : Matrix DW DW ℂ) ⊗ₖ F').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
  have key : ((1 : Matrix (strType q []) (strType q []) ℂ) ⊗ₖ Lx') * (J'ᴴ * Fb * J) =
      (J'ᴴ * Fb * J) * ((1 : Matrix (strType q []) (strType q []) ℂ) ⊗ₖ Lx) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hQl, Matrix.mul_assoc J'ᴴ Q' Fb, hQF, Matrix.mul_assoc,
      Matrix.mul_assoc, hQr]
    simp only [Matrix.mul_assoc]
  rw [htr, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at key
  ext a b
  have e := congrFun (congrFun key ((), a)) ((), b)
  simpa [Matrix.kroneckerMap_apply] using e

end TraceDW

theorem kron_one_assoc_submatrix' {S N N' X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
    (A : Matrix N N' ℂ) :
    ((1 : Matrix S S ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix X X ℂ) =
      ((1 : Matrix S S ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix X X ℂ))).submatrix (Equiv.prodAssoc S N X) (Equiv.prodAssoc S N' X) := by
  ext ⟨⟨s, n⟩, x⟩ ⟨⟨s', n'⟩, x'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply]
  ring

include conj keep positive in
/-- **The partial trace over the doubled wire on the left of a realisable map is realisable**, between two wires. -/
theorem ptrDW_realisable {Hh Hh' : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Hh'] [DecidableEq Hh']
    {A : WordChart (FramedCyclicPresentation.localPalette D period) Hh}
    {A' : WordChart (FramedCyclicPresentation.localPalette D period) Hh'} (hA : A.Realisable A 1)
    (hA' : A'.Realisable A' 1) {E : Matrix (DW × Hh') (DW × Hh) ℂ}
    (hE : ((LsD).tensor A).Realisable ((LsD).tensor A') E) : A.Realisable A' (ptrDW E) := by
  have hK := cupBesideL_realisable M conj keep positive hA
  have hK' := cupBesideL_realisable M conj keep positive hA'
  have h := (hK.comp ((legString_wire (M := M) C positive [false, true]).tensor hE)).comp (hK'.adjoint C conj keep)
  rw [ptrDW_eq_cup, Matrix.mul_assoc]
  exact h

section Closure

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  {U : (Fp).Carrier Y} {U' : (Fp).Carrier Y'}
  {W : WordChart (FramedCyclicPresentation.localPalette D period) Y}
  {W' : WordChart (FramedCyclicPresentation.localPalette D period) Y'}

set_option quotPrecheck false in
set_option hygiene false in
local notation "cF" => Cs.framePass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "HH" => Cs.frameCode.H

/-- **The right action of the list algebra through the doubled wire beside a carrier** is the right action through the
carrier, placed after the doubled wire. -/
theorem listRightThrough_doubled_tensor {Yx : Type} [Fintype Yx] [DecidableEq Yx] (Ux : (Fp).Carrier Yx)
    (z : HH → ℂ) :
    listRightThrough M xfer roots conj keep positive d lxfer hpc ((V₀).tensor Ux) z =
      (((cF)ᴴ ⊗ₖ (1 : Matrix Yx Yx ℂ)) *
        ((1 : Matrix DW DW ℂ) ⊗ₖ listRightThrough M xfer roots conj keep positive d lxfer hpc Ux z).submatrix
          (Equiv.prodAssoc DW HH Yx) (Equiv.prodAssoc DW HH Yx) * (cF ⊗ₖ (1 : Matrix Yx Yx ℂ))).submatrix
        (Equiv.prodAssoc HH DW Yx).symm (Equiv.prodAssoc HH DW Yx).symm := by
  unfold listRightThrough
  rw [framePass_tensor Cs V₀ Ux]
  unfold tensorPass
  set A₂ := ((1 : Matrix DW DW ℂ) ⊗ₖ Cs.framePass Ux).submatrix (Equiv.prodAssoc DW Yx HH) id
  set A₁ := (cF ⊗ₖ (1 : Matrix Yx Yx ℂ)).submatrix (Equiv.prodAssoc DW HH Yx).symm (Equiv.prodAssoc HH DW Yx).symm
  have hK : A₂ᴴ * ((1 : Matrix (DW × Yx) (DW × Yx) ℂ) ⊗ₖ rightMulM Cs.fullMul z) * A₂ =
      (1 : Matrix DW DW ℂ) ⊗ₖ ((Cs.framePass Ux)ᴴ * ((1 : Matrix Yx Yx ℂ) ⊗ₖ rightMulM Cs.fullMul z) *
        Cs.framePass Ux) := by
    ext ⟨s, h, y⟩ ⟨s', h', y'⟩
    simp only [A₂, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Equiv.prodAssoc_apply, id, Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, star_zero, star_one, apply_ite star,
      ite_and, Prod.mk.injEq]
    by_cases hs : s = s'
    · simp [hs, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and]
    · simp [hs, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and]
      intro h; exact absurd h.symm hs
  rw [Matrix.conjTranspose_mul, show A₁ᴴ * A₂ᴴ * ((1 : Matrix (DW × Yx) (DW × Yx) ℂ) ⊗ₖ rightMulM Cs.fullMul z) *
      (A₂ * A₁) = A₁ᴴ * (A₂ᴴ * ((1 : Matrix (DW × Yx) (DW × Yx) ℂ) ⊗ₖ rightMulM Cs.fullMul z) * A₂) * A₁ by
    simp only [Matrix.mul_assoc], hK]
  ext ⟨h, s, y⟩ ⟨h', s', y'⟩
  simp only [A₁, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [star_mul', apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]


/-- The passage of the full lists through the doubled wire restricts to that of `𝒩`: `c_F (ι ⊗ 1) = (1 ⊗ ι) c`. -/
theorem framePass_iota :
    cF * (R.ι ⊗ₖ (1 : Matrix DW DW ℂ)) = ((1 : Matrix DW DW ℂ) ⊗ₖ R.ι) * R.carrierPass V₀ := by
  have hr : cF * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix DW DW ℂ)) = ((1 : Matrix DW DW ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * cF :=
    R.framePass_range V₀
  have hpi : R.ι * R.ιᴴ * R.ι = R.ι := by rw [Matrix.mul_assoc, R.iso, Matrix.mul_one]
  change _ = ((1 : Matrix DW DW ℂ) ⊗ₖ R.ι) * (((1 : Matrix DW DW ℂ) ⊗ₖ R.ιᴴ) * cF * (R.ι ⊗ₖ (1 : Matrix DW DW ℂ)))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← hr, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, hpi, Matrix.one_mul]

theorem framePass_kron_conj (A : Matrix HH HH ℂ) (hA : cF * (A ⊗ₖ (1 : Matrix DW DW ℂ)) =
      ((1 : Matrix DW DW ℂ) ⊗ₖ A) * cF) {T : Type} [Fintype T] [DecidableEq T] :
    ((cF)ᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
        ((1 : Matrix DW DW ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix T T ℂ))).submatrix (Equiv.prodAssoc DW HH T)
          (Equiv.prodAssoc DW HH T) * (cF ⊗ₖ (1 : Matrix T T ℂ)) =
      (A ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix T T ℂ) := by
  have hu := (V₀).cable_unitary Cs.frameWord
  rw [← kron_one_assoc_submatrix', ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_one, Matrix.mul_assoc, ← hA, ← Matrix.mul_assoc]
  have hu' : (cF)ᴴ * cF = 1 := hu.1
  rw [hu', Matrix.one_mul]

theorem kron_one_reassoc_symm {H H' S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (L : Matrix H H' ℂ) :
    (L ⊗ₖ (1 : Matrix (S × T) (S × T) ℂ)).submatrix (Equiv.prodAssoc H S T) (Equiv.prodAssoc H' S T) =
      (L ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix T T ℂ) := by
  ext ⟨⟨h, s⟩, t⟩ ⟨⟨h', s'⟩, t'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq]
  split_ifs <;> simp_all

theorem reassoc_four {S Hx Yx : Type} [Fintype S] [DecidableEq S] [Fintype Hx] [DecidableEq Hx] [Fintype Yx]
    [DecidableEq Yx] (G : Matrix S S ℂ) (K : Matrix (S × Hx) (S × Hx) ℂ) :
    ((G ⊗ₖ K).submatrix (Equiv.prodAssoc S S Hx) (Equiv.prodAssoc S S Hx) ⊗ₖ (1 : Matrix Yx Yx ℂ)).submatrix
        (Equiv.prodAssoc (S × S) Hx Yx).symm (Equiv.prodAssoc (S × S) Hx Yx).symm =
      (G ⊗ₖ (K ⊗ₖ (1 : Matrix Yx Yx ℂ)).submatrix (Equiv.prodAssoc S Hx Yx).symm
        (Equiv.prodAssoc S Hx Yx).symm).submatrix (Equiv.prodAssoc S S (Hx × Yx)) (Equiv.prodAssoc S S (Hx × Yx)) := by
  ext ⟨⟨a, b⟩, h, y⟩ ⟨⟨a', b'⟩, h', y'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply]
  ring

theorem tpSubmatrix_finsum {ι A B A' B' : Type} [Fintype ι] (f : ι → Matrix A B ℂ) (e₁ : A' → A) (e₂ : B' → B) :
    (∑ t, f t).submatrix e₁ e₂ = ∑ t, (f t).submatrix e₁ e₂ := by
  ext a b
  simp [Matrix.sum_apply]

include conj keep positive in
/-- **The closure from the left commutes with the left action of the list algebra**, the cup of the doubled wire
carrying the left action through the two doubled wires to the left multiplication. -/
theorem closeLeftBeside_frameLeft_comm {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    {F₁ : Matrix ((HH × DW) × Y') ((HH × DW) × Y) ℂ}
    (hF : ∀ w, ((leftMulM Cs.fullMul w ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * F₁ =
      F₁ * ((leftMulM Cs.fullMul w ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) (x : HH → ℂ) :
    (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix Y' Y' ℂ)) * closeLeftBeside cF F₁ =
      closeLeftBeside cF F₁ * (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hu := (V₀).cable_unitary Cs.frameWord
  have hu1 : (cF)ᴴ * cF = 1 := hu.1
  set Z := (cF ⊗ₖ (1 : Matrix Y' Y' ℂ)) * F₁ * ((cF)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) with hZ
  set E := Z.submatrix (Equiv.prodAssoc DW HH Y').symm (Equiv.prodAssoc DW HH Y).symm with hE
  have hT : closeLeftBeside cF F₁ = ptrDW E := by ext p r; rfl
  have kk : ∀ {P₁ P₂ P₃ : Type} [Fintype P₂] (A₁ : Matrix P₁ P₂ ℂ) (A₂ : Matrix P₂ P₃ ℂ) (T : Type) [Fintype T]
      [DecidableEq T], (A₁ ⊗ₖ (1 : Matrix T T ℂ)) * (A₂ ⊗ₖ (1 : Matrix T T ℂ)) = (A₁ * A₂) ⊗ₖ (1 : Matrix T T ℂ) := by
    intro P₁ P₂ P₃ _ A₁ A₂ T _ _
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  -- `Z` commutes with the left action through the doubled wire
  have hKZ : ∀ w, (frameLeft Cs V₀ w ⊗ₖ (1 : Matrix Y' Y' ℂ)) * Z = Z * (frameLeft Cs V₀ w ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    intro w
    have e1 : (frameLeft Cs V₀ w ⊗ₖ (1 : Matrix Y' Y' ℂ)) * (cF ⊗ₖ (1 : Matrix Y' Y' ℂ)) =
        (cF ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((leftMulM Cs.fullMul w ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix Y' Y' ℂ)) := by
      rw [kk, kk]; congr 1; unfold frameLeft; rw [Matrix.mul_assoc, hu1, Matrix.mul_one]
    have e2 : ((cF)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (frameLeft Cs V₀ w ⊗ₖ (1 : Matrix Y Y ℂ)) =
        ((leftMulM Cs.fullMul w ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((cF)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      rw [kk, kk]; congr 1; unfold frameLeft; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
    rw [hZ]
    simp only [← Matrix.mul_assoc]
    rw [e1, Matrix.mul_assoc (cF ⊗ₖ (1 : Matrix Y' Y' ℂ)) _ F₁, hF w]
    simp only [Matrix.mul_assoc]
    have e2' : ((cF)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((cF * ((leftMulM Cs.fullMul w ⊗ₖ (1 : Matrix DW DW ℂ)) * (cF)ᴴ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) =
        ((leftMulM Cs.fullMul w ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((cF)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      rw [← e2]; unfold frameLeft; rw [Matrix.mul_assoc]
    rw [e2']
  have hKE : ∀ w, (frameLeft Cs V₀ w ⊗ₖ (1 : Matrix Y' Y' ℂ)).submatrix (Equiv.prodAssoc DW HH Y').symm
        (Equiv.prodAssoc DW HH Y').symm * E =
      E * (frameLeft Cs V₀ w ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc DW HH Y).symm
        (Equiv.prodAssoc DW HH Y).symm := by
    intro w
    rw [hE, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hKZ]
  have oneKK : ∀ {S N N' Xx : Type} [Fintype S] [DecidableEq S] [Fintype Xx] [DecidableEq Xx] (A : Matrix N N' ℂ),
      (1 : Matrix S S ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix Xx Xx ℂ)) =
        (((1 : Matrix S S ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix Xx Xx ℂ)).submatrix (Equiv.prodAssoc S N Xx).symm
          (Equiv.prodAssoc S N' Xx).symm := by
    intro S N N' Xx _ _ _ _ A
    rw [kron_one_assoc_submatrix']
    simp [Matrix.submatrix_submatrix]
  have h0 := frameLeft_doubled_cup M xfer roots conj keep positive d lxfer hpc x
  have h0' : (cupDW (q := q) ⊗ₖ (1 : Matrix HH HH ℂ))ᴴ * frameLeft Cs ((V₀).tensor V₀) x =
      ((1 : Matrix (strType q []) (strType q []) ℂ) ⊗ₖ leftMulM Cs.fullMul x) *
        (cupDW (q := q) ⊗ₖ (1 : Matrix HH HH ℂ))ᴴ := by
    have e := congrArg Matrix.conjTranspose
      (frameLeft_doubled_cup M xfer roots conj keep positive d lxfer hpc (frameStar Cs x))
    rw [Matrix.conjTranspose_mul (frameLeft Cs ((V₀).tensor V₀) (frameStar Cs x)), frameLeft_conjTranspose,
      Matrix.conjTranspose_mul] at e
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← leftMulM_conjTranspose_frame,
      Matrix.conjTranspose_conjTranspose] at e ⊢
    exact e
  rw [hT]
  refine ptrDW_comm_of_cup E (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix Y' Y' ℂ))
    (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix Y Y ℂ))
    ((frameLeft Cs ((V₀).tensor V₀) x ⊗ₖ (1 : Matrix Y' Y' ℂ)).submatrix (Equiv.prodAssoc (DW × DW) HH Y').symm
      (Equiv.prodAssoc (DW × DW) HH Y').symm)
    ((frameLeft Cs ((V₀).tensor V₀) x ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc (DW × DW) HH Y).symm
      (Equiv.prodAssoc (DW × DW) HH Y).symm) ?_ ?_ ?_
  · rw [frameLeft_tensor Cs V₀ V₀ x, sum_kronecker', sum_kronecker', tpSubmatrix_finsum, tpSubmatrix_finsum,
      Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [reassoc_four, reassoc_four, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hKE]
  · rw [← tpKron_one_reassoc (cupDW (q := q)), oneKK, kron_one_reassoc_mul, h0, ← kron_one_reassoc_mul]
  · rw [← tpKron_one_reassoc (cupDW (q := q)), oneKK, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, kron_one_reassoc_mul, h0', ← kron_one_reassoc_mul]

include conj keep positive in
/-- **The closure from the left over the doubled wire of a realisable map of lifts is a realisable map of lifts**
(Lemma 15.75, the proof: `tp_Y(g)` is realisable, the diagram being plane): if `Ξ` is a realisable map of the lifts
beside the doubled wire, from `Vᵛ V ⊗ U` to `Vᵛ V ⊗ U′`, its closure `cl(Ξ)` is a realisable map of the lifts from
`U` to `U′`, with the list extension the closure of the list extension of `Ξ`. -/
theorem liftNumberingRealisable_closeLeftBeside (hW : W.Realisable W 1) (hW' : W'.Realisable W' 1)
    (Ξ : Matrix ((Fin k × DW) × Y') ((Fin k × DW) × Y) ℂ)
    (h : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R ((V₀).tensor U) ((V₀).tensor U')
      ((LsD).tensor W) ((LsD).tensor W')
      (Ξ.submatrix (Equiv.prodAssoc (Fin k) DW Y').symm (Equiv.prodAssoc (Fin k) DW Y).symm)) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R U U' W W'
      (closeLeftBeside (R.carrierPass V₀) Ξ) := by
  obtain ⟨F, hFc, hF, ⟨c', hc', hFr⟩, hFl, hFrt⟩ := h
  have hu := (V₀).cable_unitary Cs.frameWord
  set F₁ := F.submatrix (Equiv.prodAssoc HH DW Y') (Equiv.prodAssoc HH DW Y) with hF₁
  set PP := R.ι * R.ιᴴ
  have hr : cF * (PP ⊗ₖ (1 : Matrix DW DW ℂ)) = ((1 : Matrix DW DW ℂ) ⊗ₖ PP) * cF := R.framePass_range V₀
  have hFc₁ : F₁ * ((PP ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((PP ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * F₁ := by
    rw [← kron_one_reassoc_symm, ← kron_one_reassoc_symm, hF₁, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      hFc]
  refine ⟨closeLeftBeside cF F₁, ?_, ?_, ⟨c', hc', ?_⟩, fun x => ?_, fun z => ?_⟩
  · rw [← closeLeftBeside_mul_after cF hu.2 F₁, ← closeLeftBeside_after_mul cF hu.2 F₁,
      framePass_kron_conj M xfer roots conj keep positive d lxfer hpc PP hr,
      framePass_kron_conj M xfer roots conj keep positive d lxfer hpc PP hr, hFc₁]
  · have hF₁ : ((PP ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * F₁ =
        ((R.ι ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * Ξ *
          ((R.ιᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      rw [← kron_one_reassoc_symm, hF₁, Matrix.submatrix_mul_equiv, hF, ← kron_one_reassoc_symm,
        ← kron_one_reassoc_symm, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      have hΞ : Ξ = (Ξ.submatrix (Equiv.prodAssoc (Fin k) DW Y').symm (Equiv.prodAssoc (Fin k) DW Y).symm).submatrix
          (Equiv.prodAssoc (Fin k) DW Y') (Equiv.prodAssoc (Fin k) DW Y) := by
        simp [Matrix.submatrix_submatrix]
      conv_rhs => rw [hΞ]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    have hι := framePass_iota M xfer roots conj keep positive d lxfer hpc R
    have hι' : (R.ιᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) * (cF)ᴴ = (R.carrierPass V₀)ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ R.ιᴴ) := by
      have := congrArg Matrix.conjTranspose hι
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] using this
    rw [← closeLeftBeside_after_mul cF hu.2 F₁, framePass_kron_conj M xfer roots conj keep positive d lxfer hpc PP hr,
      hF₁, closeLeftBeside_eq_besideTrace, closeLeftBeside_eq_besideTrace]
    have e : (cF ⊗ₖ (1 : Matrix Y' Y' ℂ)) * (((R.ι ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * Ξ *
        ((R.ιᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) * ((cF)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
        ((1 : Matrix DW DW ℂ) ⊗ₖ (R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ))).submatrix (Equiv.prodAssoc DW HH Y')
            (Equiv.prodAssoc DW (Fin k) Y') *
          ((R.carrierPass V₀ ⊗ₖ (1 : Matrix Y' Y' ℂ)) * Ξ * ((R.carrierPass V₀)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) *
          ((1 : Matrix DW DW ℂ) ⊗ₖ (R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix (Equiv.prodAssoc DW (Fin k) Y)
            (Equiv.prodAssoc DW HH Y) := by
      rw [← kron_one_assoc_submatrix', ← kron_one_assoc_submatrix']
      simp only [← Matrix.mul_assoc]
      rw [← kron_one_mul' cF, hι, kron_one_mul',
        Matrix.mul_assoc _ ((R.ιᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)), ← kron_one_mul' (R.ιᴴ ⊗ₖ _), hι',
        kron_one_mul']
      simp only [Matrix.mul_assoc]
    rw [e, besideTrace_mul_oneKron, besideTrace_oneKron_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  · have hFW := frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs
    have hL := legString_wire (M := M) C positive [false, true]
    have h1 := realisable_reassoc_symm hFW hL hW hFW hL hW' hFr
    have hcF : ((FW).tensor (LsD)).Realisable ((LsD).tensor (FW)) cF :=
      framePass_doubled_realisable M xfer roots conj keep positive d lxfer hpc hper
    have h2 := ((((hcF.adjoint C conj keep).tensor hW).comp h1).comp (hcF.tensor hW'))
    have h3 := realisable_reassoc hL hFW hW hL hFW hW' h2
    have hA : ((FW).tensor W).Realisable ((FW).tensor W) 1 := by
      have := hFW.tensor hW; rwa [Matrix.one_kronecker_one] at this
    have hA' : ((FW).tensor W').Realisable ((FW).tensor W') 1 := by
      have := hFW.tensor hW'; rwa [Matrix.one_kronecker_one] at this
    have h4 := ptrDW_realisable (M := M) (conj := conj) (keep := keep) (positive := positive) hA hA' h3
    refine h4.of_eq ?_
    rw [closeLeftBeside_eq_besideTrace]
    ext p r
    simp only [ptrDW, besideTrace, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, hF₁]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · refine closeLeftBeside_frameLeft_comm M xfer roots conj keep positive d lxfer hpc (fun w => ?_) x
    rw [← kron_one_reassoc_symm, ← kron_one_reassoc_symm, hF₁, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      hFl w]
  · have hl := listRightThrough_doubled_tensor M xfer roots conj keep positive d lxfer hpc U z
    have hl' := listRightThrough_doubled_tensor M xfer roots conj keep positive d lxfer hpc U' z
    have hF2 : F₁ * ((cF)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ) *
        ((1 : Matrix DW DW ℂ) ⊗ₖ listRightThrough M xfer roots conj keep positive d lxfer hpc U z).submatrix
          (Equiv.prodAssoc DW HH Y) (Equiv.prodAssoc DW HH Y) * (cF ⊗ₖ (1 : Matrix Y Y ℂ))) =
        ((cF)ᴴ ⊗ₖ (1 : Matrix Y' Y' ℂ) *
          ((1 : Matrix DW DW ℂ) ⊗ₖ listRightThrough M xfer roots conj keep positive d lxfer hpc U' z).submatrix
            (Equiv.prodAssoc DW HH Y') (Equiv.prodAssoc DW HH Y') * (cF ⊗ₖ (1 : Matrix Y' Y' ℂ))) * F₁ := by
      have e1 : ∀ {Yx : Type} [Fintype Yx] [DecidableEq Yx] (X : Matrix ((HH × DW) × Yx) ((HH × DW) × Yx) ℂ),
          X = (X.submatrix (Equiv.prodAssoc HH DW Yx).symm (Equiv.prodAssoc HH DW Yx).symm).submatrix
            (Equiv.prodAssoc HH DW Yx) (Equiv.prodAssoc HH DW Yx) := by
        intro Yx _ _ X; simp [Matrix.submatrix_submatrix]
      rw [e1 ((cF)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ) * _ * _), e1 ((cF)ᴴ ⊗ₖ (1 : Matrix Y' Y' ℂ) * _ * _), ← hl, ← hl', hF₁,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hFrt]
    rw [← closeLeftBeside_mul_after cF hu.2 F₁, ← closeLeftBeside_after_mul cF hu.2 F₁, hF2]

end Closure

end SymPlGH.Paper.Section15Steps
