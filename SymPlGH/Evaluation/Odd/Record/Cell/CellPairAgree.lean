module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentVacuumPairCompare
public import SymPlGH.Evaluation.Odd.Record.Bent.BentVacuumPairConj
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCarrier
public import SymPlGH.Evaluation.Odd.Structure.ShorePairMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# Two passages through a carrier of the cell compared on the total-zero pair at the full frame (Section 15)

Lemma 15.16 at the word `D D`, with the
total-zero pair `P_DD` of the left strand and its conjugate at the mirror strand (Lemma 15.17: the
mirror shore reads the conjugate data), at an outer opening whose last two slots carry the cell.

* `FineCodeData.pairAgree_of_reads`: **two passages of a fine strand through one carrier with checkerboard block
  projections and a common nonzero literal state agree on every projection `Q` of `D ⊗ D` on whose range the cable of
  two letters of their bent passage passes the density of the bent identity literally** (the argument of
  `FineCodeData.pairAgree_of_scaled`, `agree_of_flip` on `D ⊗ D`, for any such projection);
* `FineCodeData.pairAgreeConj_of_scaled`: the comparison on the conjugate total-zero pair `P̄_DD`, from
  `FineCodeData.bentCable_pairReadsConj_of_scaled`;
* `cellCarrierPass_pairAgree`, `cellCarrierPassR_pairAgreeConj`: **at the left shore of the cell on `P_DD`, and at the
  mirror shore on `P̄_DD`, two range-actual unitary passages through a carrier with a common literal state have equal
  compressions `(1 ⊗ Q) (c^A ⊛ c^A) (Q ⊗ 1)` of the cables of their restricted full-frame padded passages**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Detectors.Density (idVec vecOf)
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) (i : Bool)

/-- **Two passages of a fine strand through one carrier agree on a projection of `D ⊗ D` on whose range the bent cable
of two letters passes the density of the bent identity** (Lemma 15.16 at the word `D D`): for passages `r`, `s` with
checkerboard block projections and a nonzero state `y` of the carrier passed literally by both, and a projection `Q`
of `D ⊗ D` such that the cable of two letters of the bent passage of `r`, `s` passes the density of the bent identity
literally on the range of `Q`, `(1 ⊗ Q) (r ⊛ r) = (1 ⊗ Q) (s ⊛ s)`. -/
theorem pairAgree_of_reads {K : Coord} (r s : Passage Coord.dagger (⟨FineProbeLabel S T i⟩ : Coord) K)
    (hr : CheckerboardBlockProjections (Coord.mat r.map)) (hs : CheckerboardBlockProjections (Coord.mat s.map))
    (Q : Matrix (FineProbeLabel S T i × FineProbeLabel S T i) (FineProbeLabel S T i × FineProbeLabel S T i) ℂ)
    (hQi : Q * Q = Q) (hQh : Qᴴ = Q)
    (reads : ∀ x, Q *ᵥ x = x →
      successiveCablePassage (bentCableMat r s) (bentCableMat r s) *ᵥ
          vtens x (vecOf (vecMulVec (bentState (1 : Matrix K.ι K.ι ℂ)) (star (bentState (1 : Matrix K.ι K.ι ℂ))))) =
        vtens (vecOf (vecMulVec (bentState (1 : Matrix K.ι K.ι ℂ)) (star (bentState (1 : Matrix K.ι K.ι ℂ))))) x)
    {y : K.ι → ℂ} (hy : y ≠ 0) (hry : ∀ v, Coord.mat r.map *ᵥ vtens v y = vtens y v)
    (hsy : ∀ v, Coord.mat s.map *ᵥ vtens v y = vtens y v) :
    ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ Q) * successiveCablePassage (Coord.mat r.map) (Coord.mat r.map) =
      ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ Q) * successiveCablePassage (Coord.mat s.map) (Coord.mat s.map) := by
  have hru := hr.unitary
  have hsu := hs.unitary
  have hsm := (blockProjections_mateMap hs).unitary
  rw [mat_mateMap] at hsm
  have hRR := successiveCablePassage_unitary (Coord.mat r.map) (Coord.mat r.map) hru.1 hru.2 hru.1 hru.2
  have hSS := successiveCablePassage_unitary (Coord.mat s.map) (Coord.mat s.map) hsu.1 hsu.2 hsu.1 hsu.2
  have hSSm : (coordMate (successiveCablePassage (Coord.mat s.map) (Coord.mat s.map)))ᴴ *
        coordMate (successiveCablePassage (Coord.mat s.map) (Coord.mat s.map)) = 1 ∧
      coordMate (successiveCablePassage (Coord.mat s.map) (Coord.mat s.map)) *
        (coordMate (successiveCablePassage (Coord.mat s.map) (Coord.mat s.map)))ᴴ = 1 := by
    rw [coordMate_successive]
    exact successiveCablePassage_unitary _ _ hsm.1 hsm.2 hsm.1 hsm.2
  have hB := (successiveCarrierPassage_unitary (coordMate (successiveCablePassage (Coord.mat s.map)
    (Coord.mat s.map))) (successiveCablePassage (Coord.mat r.map) (Coord.mat r.map)) hSSm.1 hSSm.2 hRR.1 hRR.2).1
  refine agree_of_flip _ _ hRR.1 hSS.1 hB Q hQi hQh ?_ hy (successive_passes_literally _ _ hry hry)
    (successive_passes_literally _ _ hsy hsy)
  intro x hx
  have h := reads x hx
  have hv : vecOf (vecMulVec (bentState (1 : Matrix K.ι K.ι ℂ)) (star (bentState (1 : Matrix K.ι K.ι ℂ)))) =
      (vtens (idVec : K.ι × K.ι → ℂ) idVec) ∘ (bentCarrierEquiv K K).symm := by
    funext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
    simp only [vecOf, vecMulVec, Matrix.of_apply, bentState, Matrix.one_apply, Function.comp_apply, vtens, idVec,
      Pi.star_apply, apply_ite star, star_one, star_zero]
    change (if b₁ = a₁ then (1 : ℂ) else 0) * (if b₂ = a₂ then 1 else 0) =
      (if a₁ = b₁ then 1 else 0) * (if b₂ = a₂ then 1 else 0)
    simp only [eq_comm]
  rw [hv, bentCableMat, ← reindexCarrier_successive] at h
  have h' := (reindexCarrier_reads_iff (bentCarrierEquiv K K)
    (successiveCablePassage (Coord.mat (bentCableMap r s)) (Coord.mat (bentCableMap r s))) x
    (vtens (idVec : K.ι × K.ι → ℂ) idVec)).mp h
  have hmat : Coord.mat (bentCableMap (r.tensorLeft r) (s.tensorLeft s)) =
      successiveCarrierPassage
        (successiveCarrierPassage (coordMate (successiveCablePassage (Coord.mat r.map) (Coord.mat r.map)))
          (successiveCablePassage (Coord.mat s.map) (Coord.mat s.map)))
        (successiveCarrierPassage (coordMate (successiveCablePassage (Coord.mat s.map) (Coord.mat s.map)))
          (successiveCablePassage (Coord.mat r.map) (Coord.mat r.map))) := by
    have er : Coord.mat (r.tensorLeft r).map = successiveCablePassage (Coord.mat r.map) (Coord.mat r.map) :=
      mat_tensorLeftMap r.map r.map
    have es : Coord.mat (s.tensorLeft s).map = successiveCablePassage (Coord.mat s.map) (Coord.mat s.map) :=
      mat_tensorLeftMap s.map s.map
    rw [bentCableMap, mat_passCableMap, mat_passCableMap, mat_passCableMap, mat_mateMap, mat_mateMap, er, es]
  rw [← hmat, bentCableMap_tensorLeft, mat_tensorLeftMap]
  exact h'

/-- **Two scaled member passages of a fine strand through one carrier agree on the conjugate total-zero pair**
(Lemma 15.16 at the word `D D`, the mirror reading of
Lemma 15.17): `(1 ⊗ P̄_DD) (r ⊛ r) = (1 ⊗ P̄_DD) (s ⊛ s)`, from the
literal passage of the density of the bent identity on the range of `P̄_DD`
(`FineCodeData.bentCable_pairReadsConj_of_scaled`). -/
theorem pairAgreeConj_of_scaled {K : Coord} (r s : Passage Coord.dagger (⟨FineProbeLabel S T i⟩ : Coord) K)
    (hr : CheckerboardBlockProjections (Coord.mat r.map)) (hs : CheckerboardBlockProjections (Coord.mat s.map))
    {n : ℕ} {w : Fin n → Bool} {c : Fin n → X.palette.PortCurrent} {Hc : Matrix (Fin n → Fin q ⊕ Fin q) K.ι ℂ}
    (iso : Hcᴴ * Hc = 1) (wire : (1 : Matrix K.ι K.ι ℂ) ∈ X.palette.currentCodeMapBank w w c c Hc Hc)
    (hMr : Coord.mat r.map ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) w)
      (Fin.append w (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 c) (Fin.append c 0)
      (orderedProductChart (d.F.chart i) Hc) (orderedProductChart Hc (d.F.chart i)))
    (hMs : Coord.mat s.map ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) w)
      (Fin.append w (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 c) (Fin.append c 0)
      (orderedProductChart (d.F.chart i) Hc) (orderedProductChart Hc (d.F.chart i)))
    {y : K.ι → ℂ} (hy : y ≠ 0) (hry : ∀ v, Coord.mat r.map *ᵥ vtens v y = vtens y v)
    (hsy : ∀ v, Coord.mat s.map *ᵥ vtens v y = vtens y v) :
    ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ (d.totalZeroPair i).map star) *
        successiveCablePassage (Coord.mat r.map) (Coord.mat r.map) =
      ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ (d.totalZeroPair i).map star) *
        successiveCablePassage (Coord.mat s.map) (Coord.mat s.map) :=
  pairAgree_of_reads i r s hr hs _ (d.totalZeroPair_map_star_idem i).eq (d.totalZeroPair_map_star_hermitian i).eq
    (fun _ hx => d.bentCable_pairReadsConj_of_scaled i r s hr hs iso iso wire wire hMr hMs
      (ResiduePalette.scaledMem_of_mem wire) hx) hy hry hsy

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)

open scoped Notation.Shc Notation.rlc Notation.actc RNatCell.Notation.Yc RNatCell.Notation.Bc_2

/-! ### The left shore -/

section Left

variable {T : BimCat (cornerRefFrobenius hV)} (rT : ReadWords.RangeLetterData (actc) T)
  (F : (Shc).read (.P false) ⊗ T ⟶ T ⊗ (Shc).read (.P false))
  (hF : RangeActual (actc) (rangeTensor _ (rlc (.P false)) rT) (rangeTensor _ rT (rlc (.P false))) F)
  (ur : F ≫ BimCat.bimMonoidalDagger.adjoint F = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F ≫ F = 𝟙 _)
  {K : Type} [Fintype K] [DecidableEq K]
  {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (rangeTensor _ (rangeTensor _ (rlc (.M false)) rT)
    (rlc (.Md false))).base) K ℂ}
  (iso : ιᴴ * ι = 1)
  (range : ι * ιᴴ = padRangeMember (Bc) (rangeTensor _ (rangeTensor _ (rlc (.M false)) rT) (rlc (.Md false))))

variable (lxfer : LocalToFine D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PDDL" =>
  @id (Matrix (Fine.wordTy Yc (rlc (.D false)).base × Fine.wordTy Yc (rlc (.D false)).base)
    (Fine.wordTy Yc (rlc (.D false)).base × Fine.wordTy Yc (rlc (.D false)).base) ℂ) (d.totalZeroPair false)

include lxfer in
/-- **Two passages through a carrier with a common literal state agree on the total-zero pair at the frame**
(Lemma 15.16 at `P_DD` of `D_L`, `FineCodeData.pairAgree_of_scaled`): the compressions `(1 ⊗ P_DD) (c^A ⊛ c^A) (P_DD ⊗
1)` of the cables of their restricted full-frame padded passages are equal. -/
theorem cellCarrierPass_pairAgree
    (F₂ : (Shc).read (.P false) ⊗ T ⟶ T ⊗ (Shc).read (.P false))
    (hF₂ : RangeActual (actc) (rangeTensor _ (rlc (.P false)) rT) (rangeTensor _ rT (rlc (.P false))) F₂)
    (ur₂ : F₂ ≫ BimCat.bimMonoidalDagger.adjoint F₂ = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F₂ ≫ F₂ = 𝟙 _)
    (hmul : MoritaDict.Rel (MoritaDict.tens F F) F ((Shc).sh false).S.X.mulP ((Shc).sh false).S.X.mulP)
    (hunit : MoritaDict.Rel (MoritaDict.unitDict T) F ((Shc).sh false).S.X.unitP ((Shc).sh false).S.X.unitP)
    (hmul₂ : MoritaDict.Rel (MoritaDict.tens F₂ F₂) F₂ ((Shc).sh false).S.X.mulP ((Shc).sh false).S.X.mulP)
    (hunit₂ : MoritaDict.Rel (MoritaDict.unitDict T) F₂ ((Shc).sh false).S.X.unitP ((Shc).sh false).S.X.unitP)
    {yK : K → ℂ} (hyK : yK ≠ 0)
    (h₁ : ∀ v, Coord.mat (cellCarrierPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw h_vv rT F hF ur iso range).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v)
    (h₂ : ∀ v, Coord.mat (cellCarrierPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw h_vv rT F₂ hF₂ ur₂ iso range).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v) :
    ((1 : Matrix K K ℂ) ⊗ₖ (PDDL)) *
        successiveCablePassage
          (Coord.mat (cellCarrierPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
            r₀ hr₀ hw h_vv rT F hF ur iso range).map)
          (Coord.mat (cellCarrierPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
            r₀ hr₀ hw h_vv rT F hF ur iso range).map) * ((PDDL) ⊗ₖ (1 : Matrix K K ℂ)) =
      ((1 : Matrix K K ℂ) ⊗ₖ (PDDL)) *
        successiveCablePassage
          (Coord.mat (cellCarrierPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
            r₀ hr₀ hw h_vv rT F₂ hF₂ ur₂ iso range).map)
          (Coord.mat (cellCarrierPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
            r₀ hr₀ hw h_vv rT F₂ hF₂ ur₂ iso range).map) * ((PDDL) ⊗ₖ (1 : Matrix K K ℂ)) := by
  by_cases hK : Nonempty K
  · exact d.pairAgree_compress false (d.pairAgree_of_scaled false _ _
      (cellCarrierPass_blocks M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv rT F hF ur iso range hmul hunit)
      (cellCarrierPass_blocks M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv rT F₂ hF₂ ur₂ iso range hmul₂ hunit₂)
      (cellCarrierChart_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT
        iso)
      (cell_carrier_wire M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv rT
        iso range lxfer)
      (cellCarrierPass_mem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        rT F hF ur iso range lxfer d)
      (cellCarrierPass_mem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        rT F₂ hF₂ ur₂ iso range lxfer d)
      hyK h₁ h₂)
  · ext i j
    exact absurd ⟨i.1⟩ hK

end Left

/-! ### The mirror shore -/

section Right

variable {T : BimCat (cornerRefFrobenius hV)} (rT : ReadWords.RangeLetterData (actc) T)
  (F : (Shc).read (.P true) ⊗ T ⟶ T ⊗ (Shc).read (.P true))
  (hF : RangeActual (actc) (rangeTensor _ (rlc (.P true)) rT) (rangeTensor _ rT (rlc (.P true))) F)
  (ur : F ≫ BimCat.bimMonoidalDagger.adjoint F = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F ≫ F = 𝟙 _)
  {K : Type} [Fintype K] [DecidableEq K]
  {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (rangeTensor _ (rangeTensor _ (rlc (.M true)) rT)
    (rlc (.Md true))).base) K ℂ}
  (iso : ιᴴ * ι = 1)
  (range : ι * ιᴴ = padRangeMember (Bc) (rangeTensor _ (rangeTensor _ (rlc (.M true)) rT) (rlc (.Md true))))

variable (lxfer : LocalToFine D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PDDR" =>
  @id (Matrix (Fine.wordTy Yc (rlc (.D true)).base × Fine.wordTy Yc (rlc (.D true)).base)
    (Fine.wordTy Yc (rlc (.D true)).base × Fine.wordTy Yc (rlc (.D true)).base) ℂ) ((d.totalZeroPair true).map star)

include lxfer in
/-- **Two passages through a carrier with a common literal state agree on the conjugate total-zero pair at the frame**
at the mirror shore (Lemma 15.16 at `P̄_DD` of `D_R`, `FineCodeData.pairAgreeConj_of_scaled`). -/
theorem cellCarrierPassR_pairAgreeConj
    (F₂ : (Shc).read (.P true) ⊗ T ⟶ T ⊗ (Shc).read (.P true))
    (hF₂ : RangeActual (actc) (rangeTensor _ (rlc (.P true)) rT) (rangeTensor _ rT (rlc (.P true))) F₂)
    (ur₂ : F₂ ≫ BimCat.bimMonoidalDagger.adjoint F₂ = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F₂ ≫ F₂ = 𝟙 _)
    (hmul : MoritaDict.Rel (MoritaDict.tens F F) F ((Shc).sh true).S.X.mulP ((Shc).sh true).S.X.mulP)
    (hunit : MoritaDict.Rel (MoritaDict.unitDict T) F ((Shc).sh true).S.X.unitP ((Shc).sh true).S.X.unitP)
    (hmul₂ : MoritaDict.Rel (MoritaDict.tens F₂ F₂) F₂ ((Shc).sh true).S.X.mulP ((Shc).sh true).S.X.mulP)
    (hunit₂ : MoritaDict.Rel (MoritaDict.unitDict T) F₂ ((Shc).sh true).S.X.unitP ((Shc).sh true).S.X.unitP)
    {yK : K → ℂ} (hyK : yK ≠ 0)
    (h₁ : ∀ v, Coord.mat (cellCarrierPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw h_vv rT F hF ur iso range).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v)
    (h₂ : ∀ v, Coord.mat (cellCarrierPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw h_vv rT F₂ hF₂ ur₂ iso range).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v) :
    ((1 : Matrix K K ℂ) ⊗ₖ (PDDR)) *
        successiveCablePassage
          (Coord.mat (cellCarrierPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
            r₀ hr₀ hw h_vv rT F hF ur iso range).map)
          (Coord.mat (cellCarrierPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
            r₀ hr₀ hw h_vv rT F hF ur iso range).map) * ((PDDR) ⊗ₖ (1 : Matrix K K ℂ)) =
      ((1 : Matrix K K ℂ) ⊗ₖ (PDDR)) *
        successiveCablePassage
          (Coord.mat (cellCarrierPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
            r₀ hr₀ hw h_vv rT F₂ hF₂ ur₂ iso range).map)
          (Coord.mat (cellCarrierPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
            r₀ hr₀ hw h_vv rT F₂ hF₂ ur₂ iso range).map) * ((PDDR) ⊗ₖ (1 : Matrix K K ℂ)) := by
  by_cases hK : Nonempty K
  · have h := d.pairAgreeConj_of_scaled true _ _
      (cellCarrierPassR_blocks M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv rT F hF ur iso range hmul hunit)
      (cellCarrierPassR_blocks M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv rT F₂ hF₂ ur₂ iso range hmul₂ hunit₂)
      (cellCarrierChartR_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT
        iso)
      (cell_carrier_wire_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv rT
        iso range lxfer)
      (cellCarrierPassR_mem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        rT F hF ur iso range lxfer d)
      (cellCarrierPassR_mem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        rT F₂ hF₂ ur₂ iso range lxfer d)
      hyK h₁ h₂
    exact congrArg (· * ((PDDR) ⊗ₖ (1 : Matrix K K ℂ))) h
  · ext i j
    exact absurd ⟨i.1⟩ hK

end Right

end SymPlGH.Evaluation.Odd.Record
