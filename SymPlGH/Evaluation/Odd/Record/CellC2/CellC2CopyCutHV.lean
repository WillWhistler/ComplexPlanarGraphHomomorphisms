module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutTailPsi
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutHVAlg
public import SymPlGH.Evaluation.Odd.Codes.StepOneKappa
public import SymPlGH.Evaluation.Odd.Codes.MergesLeftLin
public import SymPlGH.Evaluation.Odd.Fine.LeftLinInterchange
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized projection at `t :: ts` with the code `t` crossed out (hV of the cons decomposition; Lemma 15.17)

Lemma 15.17 (the merge of the pair of a code carries the right action), (d) (the merges one
pair at a time, the later pairs crossing the first code), Lemma 13.19.

* `leftLin_of_reassoc`: left linearity read through reassociated coordinates;
* `listPresentCodes_leftLin`: **the realized projection at `ts` on the coordinates of the codes is left linear** in
  the old frame (the merges are left linear, `presentProj_leftMul`);
* `cutDec_hV`: **the premise `hV` of `cutDec_of_parts`**: at every index of the old frame, the realized projection
  at `t :: ts` on the codes, regrouped, is the code `t` crossed out of the old frame beside the projection at `ts`.
  The merge of the pair of `t`, conjugated by the passages, commutes with the right multiplications
  (`stepKappa_comm_frobRight`) and therefore passes the left-linear projection at `ts` (`interchange_of_leftLin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false
namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

section Reassoc

variable {T Z₁ Z₂ Xc Hc : Type} [Fintype T] [DecidableEq T] [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂]
  [DecidableEq Z₂] [Fintype Xc] [DecidableEq Xc] [Fintype Hc] [DecidableEq Hc]

/-- **Left linearity through reassociated coordinates**: a matrix on `((T × Z₁) × Z₂) × X` and `(T × H) × X`
commuting with the left multiplication `L` beside the spectators is left linear in the old frame `T`. -/
theorem leftLin_of_reassoc (m : Matrix T (T × T) ℂ) (V : Matrix (((T × Z₁) × Z₂) × Xc) ((T × Hc) × Xc) ℂ)
    (hV : ∀ a, V * ((frobeniusLeftAction m a ⊗ₖ (1 : Matrix Hc Hc ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)) =
      (((frobeniusLeftAction m a ⊗ₖ (1 : Matrix Z₁ Z₁ ℂ)) ⊗ₖ (1 : Matrix Z₂ Z₂ ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)) * V) :
    LeftLin m (V.submatrix ((Equiv.prodAssoc T (Z₁ × Z₂) Xc).symm.trans
      ((Equiv.prodAssoc T Z₁ Z₂).symm.prodCongr (Equiv.refl Xc))) (Equiv.prodAssoc T Hc Xc).symm) := by
  intro a
  set L := frobeniusLeftAction m a
  have k₁ : L ⊗ₖ (1 : Matrix (Hc × Xc) (Hc × Xc) ℂ) =
      ((L ⊗ₖ (1 : Matrix Hc Hc ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc T Hc Xc).symm
        (Equiv.prodAssoc T Hc Xc).symm := by
    ext ⟨b, h, xc⟩ ⟨b', h', xc'⟩
    simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq]
    by_cases e1 : h = h' <;> by_cases e2 : xc = xc' <;> simp [e1, e2]
  have k₂ : L ⊗ₖ (1 : Matrix ((Z₁ × Z₂) × Xc) ((Z₁ × Z₂) × Xc) ℂ) =
      (((L ⊗ₖ (1 : Matrix Z₁ Z₁ ℂ)) ⊗ₖ (1 : Matrix Z₂ Z₂ ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix
        ((Equiv.prodAssoc T (Z₁ × Z₂) Xc).symm.trans ((Equiv.prodAssoc T Z₁ Z₂).symm.prodCongr (Equiv.refl Xc)))
        ((Equiv.prodAssoc T (Z₁ × Z₂) Xc).symm.trans ((Equiv.prodAssoc T Z₁ Z₂).symm.prodCongr (Equiv.refl Xc))) := by
    ext ⟨b, ⟨z, w⟩, xc⟩ ⟨b', ⟨z', w'⟩, xc'⟩
    simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases e1 : z = z' <;> by_cases e2 : w = w' <;> by_cases e3 : xc = xc' <;> simp [e1, e2, e3]
  rw [k₁, k₂, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hV a]

end Reassoc

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.EActY

section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))

open scoped Notation.XC Notation.WT_WR_etc Notation.PP Notation.ZR_ZT Notation.ONEX Notation.ONEW Notation.ONEWT

variable (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)
open scoped Notation.VTT_VRR_etc

open scoped Notation.LObjY

set_option hygiene false in
local notation "XA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "ONEA" => (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)

set_option hygiene false in
local notation "VRRA" => strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)

set_option hygiene false in
local notation "VTTA" => strandListPresentProj Y N Sw e (t :: ts) * (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEA)

set_option synthInstance.maxSize 512 in
/-- **The realized projection at `ts` on the coordinates of the codes is left linear** in the old frame. -/
theorem strandListPresentCodes_leftLin {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (ha : e.hom ∈ (EActY).actual)
    (ts : List N.τ) :
    LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) ((VRRA).submatrix
      ((Equiv.prodAssoc (Fin Y.O.k) (ZR × WR) XA).symm.trans
        ((Equiv.prodAssoc (Fin Y.O.k) ZR WR).symm.prodCongr (Equiv.refl XA)))
      (Equiv.prodAssoc (Fin Y.O.k) (N.G.word ts) XA).symm) := by
  refine leftLin_of_reassoc _ (VRRA) (fun a => ?_)
  set L := frobeniusLeftAction (S.outer.compMulOf Y.O.sort Y.O.res.ι) a
  have hu := adjoinedPass_unitary S.outer Y.O (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
    ts.length
  rw [adjoinedPass_eq_successive] at hu
  set K := (listCellPass Y N Sw ts ⊗ₖ ONEA).submatrix (Equiv.prodAssoc WR (Fin Y.O.k × ZR) XA).symm id with hK
  have hK₁ : K * Kᴴ = 1 := by
    rw [hK, conjTranspose_submatrix,
      show (id : ((Fin Y.O.k × ZR) × WR) × XA → ((Fin Y.O.k × ZR) × WR) × XA) =
        ⇑(Equiv.refl (((Fin Y.O.k × ZR) × WR) × XA)) from rfl,
      Matrix.submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, hu.2, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  have hK₂ : Kᴴ * K = 1 := by
    rw [hK, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, hu.1, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_id_id]
  have hK' : K = (successiveCablePassage
      (S.outer.compPass (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) Y.O.sort Y.O.res.ι)
      (slotPairsPass (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ts.length) ⊗ₖ ONEA).submatrix
        (Equiv.prodAssoc WR (Fin Y.O.k × ZR) XA).symm id := hK
  have hf := realNat_leftLin Y (g := e) ha
  have hP := Codes.presentProj_leftMul S.outer Y.O ts.length (W := WR) (Xc := XA)
    (S.outer.compPass (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) Y.O.sort Y.O.res.ι)
    (slotPairsPass (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ts.length)
    (Y.O.res.compPass_mul' (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts))) K hK' hK₁ hK₂
    ((CTY) e) hf a
  have hΛ : (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA) * ((L ⊗ₖ (1 : Matrix (N.G.word ts) (N.G.word ts) ℂ)) ⊗ₖ ONEA) =
      (((L ⊗ₖ (1 : Matrix ZR ZR ℂ)) ⊗ₖ (1 : Matrix WR WR ℂ)) ⊗ₖ ONEA) *
        (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one]
    congr 1
    ext ⟨⟨b, z⟩, w⟩ ⟨b', h⟩
    simp only [listCodesIncl, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, id,
      Equiv.prodAssoc_apply, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hV : (VRRA) * ((L ⊗ₖ (1 : Matrix (N.G.word ts) (N.G.word ts) ℂ)) ⊗ₖ ONEA) =
      (((L ⊗ₖ (1 : Matrix ZR ZR ℂ)) ⊗ₖ (1 : Matrix WR WR ℂ)) ⊗ₖ ONEA) * (VRRA) := by
    have hPP : strandListPresentProj Y N Sw e ts * (((L ⊗ₖ (1 : Matrix ZR ZR ℂ)) ⊗ₖ (1 : Matrix WR WR ℂ)) ⊗ₖ ONEA) =
        (((L ⊗ₖ (1 : Matrix ZR ZR ℂ)) ⊗ₖ (1 : Matrix WR WR ℂ)) ⊗ₖ ONEA) * strandListPresentProj Y N Sw e ts := hP
    rw [Matrix.mul_assoc, hΛ, ← Matrix.mul_assoc, hPP, Matrix.mul_assoc]
  exact hV

/-- **The premise `hV` of `cutDec_of_parts`** (Lemma 15.17): at every index `a'` of the old frame, the realized
projection at `t :: ts` on the coordinates of the codes, regrouped, is the code `t` crossed out of the old frame
beside the realized projection at `ts`. -/
theorem strandCutDec_hV {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (ha : e.hom ∈ (EActY).actual) (t : N.τ)
    (ts : List N.τ)
    (hΛ : CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    (a' : Fin Y.O.k) :
    (regroupStep Y N Sw t ts ⊗ₖ ONEA)ᴴ *
        (Matrix.of fun (q : (ZT × WTT) × XA) (c : (Fin Y.O.k × N.G.word (t :: ts)) × XA) =>
          (VTTA) (((a', q.1.1), q.1.2), q.2) c : Matrix ((ZT × WTT) × XA) ((Fin Y.O.k × N.G.word (t :: ts)) × XA) ℂ) =
      (((ofEquiv (eI t) * emb t) ⊗ₖ (1 : Matrix ((ZR × WR) × XA) ((ZR × WR) × XA) ℂ)) *
        (Matrix.of fun (p : (N.G.code t).H × ((ZR × WR) × XA)) (c : (Fin Y.O.k × N.G.word (t :: ts)) × XA) =>
          ∑ h₃ : (N.G.code t).H, ∑ b₅ : Fin Y.O.k, star ((PIT) (h₃, b₅) (a', p.1)) *
            ∑ b'' : Fin Y.O.k, (VRRA) (((b₅, p.2.1.1), p.2.1.2), p.2.2) ((b'', c.1.2.2), c.2) *
              (PIT) (h₃, b'') (c.1.1, c.1.2.1) :
          Matrix ((N.G.code t).H × ((ZR × WR) × XA)) ((Fin Y.O.k × N.G.word (t :: ts)) × XA) ℂ)).submatrix
        (Equiv.prodAssoc (PP × WT) (ZR × WR) XA) id := by
  have hBt := (adjoinedPass_unitary S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length).1
  rw [adjoinedPass_eq_successive] at hBt
  have hL := strandListPresentCodes_leftLin Y N Sw eI emb e ha ts
  have hnat : ∀ y wr xc hr xc' wt₂ a₂ z₂ h x₀, ∑ b₂, (VRRA) (((a₂, z₂), wr), xc) ((b₂, hr), xc') *
      (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) Y.O.sort Y.O.res.ι *
        kapM (stepOne S.outer Y.O) (ofEquiv (eI t) * emb t) y * (PIT)ᴴ) (wt₂, b₂) (h, x₀) =
      ∑ x', (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) Y.O.sort Y.O.res.ι *
        kapM (stepOne S.outer Y.O) (ofEquiv (eI t) * emb t) y * (PIT)ᴴ) (wt₂, a₂) (h, x') *
        (VRRA) (((x', z₂), wr), xc) ((x₀, hr), xc') := by
    intro y wr xc hr xc' wt₂ a₂ z₂ h x₀
    have hg := Codes.stepKappa_comm_frobRight S.outer Y.O (N.newCodeCarrier t)
      (Fine.wordCar (PcY) ((CBaseY) (Sw t))) (ofEquiv (eI t) * emb t) hΛ y
    rw [← kapM_eq] at hg
    exact interchange_of_leftLin Y.O.res.specialDaggerFrobenius _ hL _ hg wt₂ h a₂ ((z₂, wr), xc) x₀ (hr, xc')
  exact hv_of_range (stepOne S.outer Y.O) (fun y => stepCoord S.outer Y.O ts.length y)
    (fun y c g a z => stepCoord_apply_spectators S.outer Y.O ts.length y c g a z) (stepCoord_sum S.outer Y.O _)
    (stepOne_sum S.outer Y.O) _ _ hBt (Y.O.res.compPass_unitary' _).1 (ofEquiv (eI t) * emb t) (PIT)
    (Y.O.res.compPass_unitary' _).1 (VTTA) (VRRA) (fun y => strandCopyCut_tailRangeExplicit Y N Sw eI emb (e := e) t ts y) hnat
    (regroupStep Y N Sw t ts)
    (fun g w p w0 z v => regroupStep_entry ts.length (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length)
      g w p w0 z v) (regroupStep_unitary Y N Sw t ts) a'

set_option synthInstance.maxSize 512 in
/-- **The realized projection at `ts` on the coordinates of the codes is left linear** in the old frame. -/
theorem listPresentCodes_leftLin (x : Bool) (ts : List N.τ) :
    LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) ((VRR).submatrix
      ((Equiv.prodAssoc (Fin Y.O.k) (ZR × WR) XC).symm.trans
        ((Equiv.prodAssoc (Fin Y.O.k) ZR WR).symm.prodCongr (Equiv.refl XC)))
      (Equiv.prodAssoc (Fin Y.O.k) (N.G.word ts) XC).symm) := by
  kernel_exact strandListPresentCodes_leftLin Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) ((EActY).id_mem _) ts

/-- **The premise `hV` of `cutDec_of_parts`** (Lemma 15.17): at every index `a'` of the old frame, the realized
projection at `t :: ts` on the coordinates of the codes, regrouped, is the code `t` crossed out of the old frame
beside the realized projection at `ts`. -/
theorem cutDec_hV (x : Bool) (t : N.τ) (ts : List N.τ)
    (hΛ : CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    (a' : Fin Y.O.k) :
    (regroupStep Y N Sw t ts ⊗ₖ ONEX)ᴴ *
        (Matrix.of fun (q : (ZT × WTT) × XC) (c : (Fin Y.O.k × N.G.word (t :: ts)) × XC) =>
          (VTT) (((a', q.1.1), q.1.2), q.2) c : Matrix ((ZT × WTT) × XC) ((Fin Y.O.k × N.G.word (t :: ts)) × XC) ℂ) =
      (((ofEquiv (eI t) * emb t) ⊗ₖ (1 : Matrix ((ZR × WR) × XC) ((ZR × WR) × XC) ℂ)) *
        (Matrix.of fun (p : (N.G.code t).H × ((ZR × WR) × XC)) (c : (Fin Y.O.k × N.G.word (t :: ts)) × XC) =>
          ∑ h₃ : (N.G.code t).H, ∑ b₅ : Fin Y.O.k, star ((PIT) (h₃, b₅) (a', p.1)) *
            ∑ b'' : Fin Y.O.k, (VRR) (((b₅, p.2.1.1), p.2.1.2), p.2.2) ((b'', c.1.2.2), c.2) *
              (PIT) (h₃, b'') (c.1.1, c.1.2.1) :
          Matrix ((N.G.code t).H × ((ZR × WR) × XC)) ((Fin Y.O.k × N.G.word (t :: ts)) × XC) ℂ)).submatrix
        (Equiv.prodAssoc (PP × WT) (ZR × WR) XC) id := by
  kernel_exact strandCutDec_hV Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) ((EActY).id_mem _) t ts hΛ a'

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
