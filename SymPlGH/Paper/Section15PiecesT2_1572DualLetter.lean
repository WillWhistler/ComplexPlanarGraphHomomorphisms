module

public import SymPlGH.Paper.Section15Lemma1575AssemblyChain
public import SymPlGH.Paper.Section15PiecesT2_1572DualTransparent

/-!
# Lemma 15.75 (T2b): the transport is made letter by letter

* `tpString_of_strRule`: the transport `tp_{T₁}(g) ẽ` read off any solution of the rule along the string;
* `oneLetterCut_unique`: the cut reached through one letter is unique;
* `letterByLetter_of_setting`: **the transport along `x :: xs` is the transport along `xs` of the transport through `x`**
  (Lemma 15.75 (T2b), the last clause), in the setting of (T2).

Paper: Lemma 15.75 (T2b); the proof, *properties*.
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
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)


/-- **The transport read off a solution of the rule along a string**: `tp_{T₁}(g) = ∑ R_{n ẽ} ⊗ E`. -/
theorem tpString_of_strRule {B B' : LiftObj M xfer roots conj keep positive d hpc} (xs : List (Cs.X pieceSort))
    {e f : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hch : CutChain M xfer roots conj keep positive d lxfer hpc R xs e f)
    {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ} {n : B'.L → B.L → (Fin k → ℂ)}
    (hn : StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n e) :
    tpString M xfer roots conj keep positive d lxfer hpc R B B' xs e f g =
      rightMulMat (frobRegAlg R) fun x' x => regAlgProd (frobRegAlg R) (n x' x) f := by
  have hex : ∃ n, StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n e := ⟨n, hn⟩
  unfold tpString
  rw [dite_cond_eq_true (eq_true hex)]
  congr 1
  funext x' x
  exact strRule_unique M xfer roots conj keep positive d lxfer hpc R xs g _ n he hch hex.choose_spec hn x' x

/-- **The cut reached through one letter is unique** (tensoring with `Yẽ` faithful). -/
theorem oneLetterCut_unique {x : Cs.X pieceSort} {e e₁ e₁' : Fin k → ℂ}
    (h1 : OneLetterCut M xfer roots conj keep positive d lxfer hpc R x e e₁)
    (h2 : OneLetterCut M xfer roots conj keep positive d lxfer hpc R x e e₁') : e₁ = e₁' := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  have hsub : ∀ a b : Fin k → ℂ, regAlgProd (frobRegAlg R) (a - b)
      (rightEndProj M xfer roots conj keep positive d lxfer hpc R G) =
      regAlgProd (frobRegAlg R) a (rightEndProj M xfer roots conj keep positive d lxfer hpc R G) -
        regAlgProd (frobRegAlg R) b (rightEndProj M xfer roots conj keep positive d lxfer hpc R G) := by
    intro a b; funext i; simp only [regAlgProd, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hz := pieceTensor_faithful_elem (R := R) G
    (fun z => pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x z)
    (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R G) (z := e₁ - e₁')
    (by rw [hsub, h1.2.1, h2.2.1])
    (by unfold rightCut; rw [numRight_sub, Matrix.mul_sub]
        have := h1.2.2.symm.trans h2.2.2
        unfold rightCut at this
        rw [this, sub_self])
  exact sub_eq_zero.mp hz

/-- **The transport is made letter by letter** (Lemma 15.75 (T2b)) in the setting of (T2). -/
theorem letterByLetter_of_setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f) :
    LetterByLetter M xfer roots conj keep positive d lxfer hpc hper R e f (L.map Prod.fst) := by
  have hch := honChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  obtain ⟨-, -, ⟨dd, hdd, hcl⟩, -, -, -, he, -⟩ := id h
  have hec : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e := ⟨he.1.1, he.2.2.1, he.2.1⟩
  generalize L.map Prod.fst = ys at hch ⊢
  cases ys with
  | nil => trivial
  | cons x xs =>
    obtain ⟨hon, e₁', h1', hch'⟩ := hch
    intro e₁ h1 hcut B B' g hg
    have he₁ : e₁ = e₁' := oneLetterCut_unique M xfer roots conj keep positive d lxfer hpc R h1 h1'
    subst he₁
    obtain ⟨he₁c, hsp, hc⟩ := h1
    obtain ⟨n1, hT, hC1⟩ := onePiece_transportRel_isLiftMap M xfer roots conj keep positive d lxfer
      hpc hper R x g hg hec he₁c hsp hc hon hdd (hcl x).2
    have hr1 := onePieceRule_of_transportRel M xfer roots conj keep positive d lxfer hpc R x g n1 hec hg.2.1 hg.2.2.1 hT
    obtain ⟨n2, h2, -⟩ := strRule_exists_hon M xfer roots conj keep positive d lxfer hpc hper R hdd (fun y => (hcl y).2)
      xs e₁ f _ hC1 he₁c hch'
    have hcons := strRule_cons M xfer roots conj keep positive d lxfer hpc R x xs g n1 n2 hc he₁c.1 hr1 h2
      (stringLiftPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B xs)
      (stringLiftPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B' xs)
      (besideStr_leftLinear M xfer roots conj keep positive d lxfer hpc R xs.length n2)
    have hone := strRule_cons M xfer roots conj keep positive d lxfer hpc R x [] g n1 n1 hc he₁c.1 hr1
      (strRule_nil M xfer roots conj keep positive d lxfer hpc R B B' n1 e₁)
      (stringLiftPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B [])
      (stringLiftPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B' [])
      (besideStr_leftLinear M xfer roots conj keep positive d lxfer hpc R 0 n1)
    have hchx := cutChain_of_honChain M xfer roots conj keep positive d lxfer hpc R (x :: xs) e f ⟨hon, e₁, ⟨he₁c, hsp, hc⟩, hch'⟩
    have hch1 : CutChain M xfer roots conj keep positive d lxfer hpc R [x] e e₁ := ⟨e₁, he₁c, hsp, hc, rfl⟩
    have hchxs := cutChain_of_honChain M xfer roots conj keep positive d lxfer hpc R xs e₁ f hch'
    rw [tpString_of_strRule M xfer roots conj keep positive d lxfer hpc R (x :: xs) hec hchx hcons,
      tpString_of_strRule M xfer roots conj keep positive d lxfer hpc R [x] hec hch1 hone]
    -- the rule along `xs` for the cut transport
    have h2' : StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs
        (rightMulMat (frobRegAlg R) fun x' x => regAlgProd (frobRegAlg R) (n1 x' x) e₁) n2 e₁ := by
      have hLk : (leftMulR (frobRegAlg R) e₁ ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (leftMulR (frobRegAlg R) e₁ ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
          leftMulR (frobRegAlg R) e₁ ⊗ₖ (1 : Matrix B.L B.L ℂ) := by
        rw [kronOne_mul_kronOne, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he₁c.2.1]
      have key : (rightMulMat (frobRegAlg R) (fun x' x => regAlgProd (frobRegAlg R) (n1 x' x) e₁) ⊗ₖ
            (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
          ((leftMulR (frobRegAlg R) e₁ ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ
            (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) =
          (rightMulMat (frobRegAlg R) n1 ⊗ₖ
            (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
          ((leftMulR (frobRegAlg R) e₁ ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ
            (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) := by
        rw [rightMulMat_cut M xfer roots conj keep positive d lxfer hpc R n1 he₁c.1, kronOne_mul_kronOne,
          kronOne_mul_kronOne, Matrix.mul_assoc, hLk]
      unfold StrRule at h2 ⊢
      rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc]
      exact h2
    rw [tpString_of_strRule M xfer roots conj keep positive d lxfer hpc R xs he₁c hchxs h2']

end SymPlGH.Paper.Section15Steps
