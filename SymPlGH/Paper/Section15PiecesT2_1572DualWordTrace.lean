module

public import SymPlGH.Paper.Section15PiecesT2_1572DualWordString
public import SymPlGH.Paper.Section15PiecesT2_1572DualTransparent
public import SymPlGH.Paper.Section15PiecesPartialTraces1572

/-!
# Lemma 15.75 (T2e): the transport along a string keeps the traces

For a lift with its passage through the doubled wire (`PassDatum`: the lift of a bundle, of a word of bundles), the
transport along a string keeps the traces of the maps, up to the traces of the cuts:
`tr(L_e) · tr(tp_{T₁}(g) ẽ) = tr(L_ẽ) · tr(g e)`.

Through one piece `Y` this is the rule `R_{X,Y}(g ⊗ 1) = (1_Y ⊗ n) R_{X,Y}` on `eX^♮ ⊗_𝒩 Y` read through the traces,
the passage `R` being unitary from `X^♮ ⊗_𝒩 Y` onto `Y ⊗_𝒩 X^♮`: closing `ge ⊗ 1_Y` over `Y` from the right gives
`r · ge` (the closure of the piece from the right is `r L_{sp′}`, Step 6, and the cut `e` lies under `sp′`), and closing
`1_Y ⊗ nẽ` over `Y` from the left gives `d · nẽ` (the closure from the left is `d L_{sp}`, Step 6, `ẽ ≤ sp`); the
identity gives `r tr(L_e) = d tr(L_ẽ)`. Along a string it follows letter by letter.

* `trace_kron_one_mul_assoc_oneKron`, `trace_kron_one_mul_afterCarrier`: the closure from the right of an operator
  placed after a carrier;
* `trace_carriedPast_rightMulMat_mul`, `trace_rightMulMat`: the traces of `1_Y ⊗_𝒩 n` and of `n`;
* `piece_trace_leftCut`, `piece_trace_mul_numRight`, `piece_cutTrace`: the two closures of a piece, and
  `r tr(L_e) = d tr(L_ẽ)`;
* `datumPiece_rightAct_cut`: `ρ_X(sp′)` is the identity on `eX^♮`;
* `datumPiece_trace`: **the transport through one piece keeps the traces**;
* `UnderChain`: the cuts reached along a string, each under the left end projection of the next letter;
* `datumString_trace`: **the transport along a string keeps the traces**;
* `trace_reading_span`: the trace law on the span of the maps.

Paper: Lemma 15.75 (T2e), the proof, *the carried coordinates* (a closed diagram is its number); Lemma 15.73 (T0a);
Lemma 15.17, Step 6 (the two partial traces of a piece).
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

/-! ### Traces of operators beside a factor -/

section Generic

variable {U A T : Type} [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]

/-- **The closure from the right of an operator beside a factor**: `tr((K ⊗ 1)(1_U ⊗ G)) = tr(K (1_U ⊗ ptrR G))`. -/
theorem trace_kron_one_mul_assoc_oneKron (K : Matrix (U × A) (U × A) ℂ) (G : Matrix (A × T) (A × T) ℂ) :
    Matrix.trace ((K ⊗ₖ (1 : Matrix T T ℂ)) *
        ((1 : Matrix U U ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) =
      Matrix.trace (K * ((1 : Matrix U U ℂ) ⊗ₖ SymPlGH.Evaluation.Odd.Codes.ptrR G)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.one_apply, SymPlGH.Evaluation.Odd.Codes.ptrR,
    Matrix.of_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- **The closure from the right of an operator placed after a carrier**:
`tr((H ⊗ 1)(cᴴ ⊗ 1)(1 ⊗ G)(c ⊗ 1)) = tr(H cᴴ (1 ⊗ ptrR G) c)`. -/
theorem trace_kron_one_mul_afterCarrier {k : ℕ} (c : Matrix (U × Fin k) (Fin k × U) ℂ)
    (H : Matrix (Fin k × U) (Fin k × U) ℂ) (G : Matrix (Fin k × T) (Fin k × T) ℂ) :
    Matrix.trace ((H ⊗ₖ (1 : Matrix T T ℂ)) * afterCarrier c G) =
      Matrix.trace (H * (cᴴ * ((1 : Matrix U U ℂ) ⊗ₖ SymPlGH.Evaluation.Odd.Codes.ptrR G) * c)) := by
  unfold afterCarrier
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    trace_kron_one_mul_assoc_oneKron]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm c]
  simp only [Matrix.mul_assoc]

/-- A Hermitian idempotent `P` with `tr(Q P Q) = tr(Q)` for a Hermitian idempotent `Q`... read as: if
`tr(E (1 - P) E) = 0` then `P E = E`. -/
theorem mul_eq_of_trace_sandwich {S : Type} [Fintype S] [DecidableEq S] {P E : Matrix S S ℂ} (hP : Pᴴ = P)
    (hPP : P * P = P) (hE : Eᴴ = E) (htr : Matrix.trace (E * P * E) = Matrix.trace (E * E)) : P * E = E := by
  have hQ : ((1 - P) * E)ᴴ * ((1 - P) * E) = E * (1 - P) * E := by
    rw [Matrix.conjTranspose_mul, hE, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]
    have : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPP]
      abel
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P), this, ← Matrix.mul_assoc]
  have h0 : Matrix.trace (((1 - P) * E)ᴴ * ((1 - P) * E)) = 0 := by
    rw [hQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub, htr, sub_self]
  have := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
  exact this.symm

end Generic

/-! ### The traces at the printed family -/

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
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "RR" => rightMulR (frobRegAlg R)

/-- **The trace of `1_Y ⊗_𝒩 n` beside an operator `Q` of the doubled wire**: `∑_x tr(ρ(n_{x x}) Q)`. -/
theorem trace_carriedPast_rightMulMat_mul {Y : Type} [Fintype Y] [DecidableEq Y] (n : Y → Y → (Fin k → ℂ))
    (Q : Matrix (Fin k × DW) (Fin k × DW) ℂ) :
    Matrix.trace (carriedPast M xfer roots conj keep positive d lxfer hpc R
        (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (rightMulMat (frobRegAlg R) n) *
        (Q ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ∑ y, Matrix.trace (NR (n y y) * Q) := by
  rw [carriedPast_rightMulMat]
  simp only [Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_eq_single y]
  · rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker, Matrix.trace_single_eq_same, mul_one]
    rfl
  · intro y' hy'
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker,
      Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hy'), mul_zero]

/-- **The trace of a map of left modules** `∑ R_{n_{x'x}} ⊗ E_{x'x}`: `∑_x tr(R_{n_{x x}})`. -/
theorem trace_rightMulMat {Y : Type} [Fintype Y] [DecidableEq Y] (n : Y → Y → (Fin k → ℂ)) :
    Matrix.trace (rightMulMat (frobRegAlg R) n) = ∑ y, Matrix.trace (RR (n y y)) := by
  unfold rightMulMat
  simp only [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_eq_single y]
  · rw [Matrix.trace_kronecker, Matrix.trace_single_eq_same, mul_one]
  · intro y' hy'
    rw [Matrix.trace_kronecker, Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hy'), mul_zero]

variable {M xfer roots conj keep positive d lxfer hpc R}

/-- A central element has the same left and right multiplications. -/
theorem leftMulR_eq_rightMulR_of_central {z : Fin k → ℂ} (hz : RegAlgCentral (frobRegAlg R) z) : LL z = RR z := hz

/-- For central projections `f ≤ s`: `L_s L_f = L_f`. -/
theorem leftMulR_mul_leftMulR_of_le {f s : Fin k → ℂ} (hs : RegAlgCentral (frobRegAlg R) s)
    (hfs : regAlgProd (frobRegAlg R) f s = f) : LL s * LL f = LL f := by
  rw [show LL s = RR s from hs, ← leftMulR_rightMulR_comm (frobRegAlg R) (frobRegAlg_assoc R), ← hs,
    ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hfs]

/-! ### The two closures of a piece -/

section Piece

variable (x : Cs.X pieceSort)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R x

/-- **The closure of the piece cut at its left end, from the right**: `tr(eG) = r tr(L_e L_{sp′})`. -/
theorem piece_trace_leftCut {r : ℂ} {sp' : Fin k → ℂ}
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR GG = r • LL sp') (e : Fin k → ℂ) :
    Matrix.trace (leftCut M xfer roots conj keep positive d lxfer hpc R e GG) = r * Matrix.trace (LL e * LL sp') := by
  unfold leftCut numLeft
  rw [← codes_trace_ptrR, codes_ptrR_kron_one_mul, hR, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- **The closure of the piece against the right action, from the left**: `tr(G ρ(w)) = d tr(L_{sp} R_w)`. -/
theorem piece_trace_mul_numRight {dd : ℂ} {sp : Fin k → ℂ}
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (cP * GG * (cP)ᴴ) = dd • LL sp) (w : Fin k → ℂ) :
    Matrix.trace (GG * NR w) = dd * Matrix.trace (LL sp * RR w) := by
  rw [numRight_eq_doubledPassConj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← codes_trace_ptrL, codes_ptrL_mul_one_kron, hL, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- **The cut traces through one piece**: for central projections `e ≤ sp′`, `ẽ ≤ sp` with `eG = Gẽ`,
`r tr(L_e) = d tr(L_ẽ)`. -/
theorem piece_cutTrace {r dd : ℂ} {sp sp' e f : Fin k → ℂ}
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR GG = r • LL sp')
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (cP * GG * (cP)ᴴ) = dd • LL sp)
    (hsp' : RegAlgCentral (frobRegAlg R) sp') (hsp : RegAlgCentral (frobRegAlg R) sp)
    (hf : RegAlgCentral (frobRegAlg R) f)
    (hesp' : regAlgProd (frobRegAlg R) e sp' = e) (hfsp : regAlgProd (frobRegAlg R) f sp = f)
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG =
      rightCut M xfer roots conj keep positive d lxfer hpc R f GG) :
    r * Matrix.trace (LL e) = dd * Matrix.trace (LL f) := by
  have h1 := piece_trace_leftCut x hR e
  rw [hcut, rightCut, piece_trace_mul_numRight x hL f, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hesp',
    ← leftMulR_eq_rightMulR_of_central hf, leftMulR_mul_leftMulR_of_le hsp hfsp] at h1
  exact h1.symm

end Piece

/-! ### The transport through one piece keeps the traces -/

section Datum

variable (X : PassDatum M xfer roots conj keep positive d lxfer hpc R) (x : Cs.X pieceSort)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R x

/-- The right action `ρ_X(s) = cᴴ (1 ⊗ L_s) c` of a central projection on a lift. -/
abbrev datumRightProj (s : Fin k → ℂ) : Matrix (Fin k × X.Y) (Fin k × X.Y) ℂ :=
  (R.carrierPass X.V)ᴴ * ((1 : Matrix X.Y X.Y ℂ) ⊗ₖ LL s) * R.carrierPass X.V

theorem datumRightProj_herm {s : Fin k → ℂ} (hs : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R s) :
    (datumRightProj X s)ᴴ = datumRightProj X s := by
  unfold datumRightProj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, leftMulR_herm_of hs, Matrix.mul_assoc]

theorem datumRightProj_idem {s : Fin k → ℂ} (hs : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R s) :
    datumRightProj X s * datumRightProj X s = datumRightProj X s := by
  have hc := R.carrierPass_unitary X.V
  unfold datumRightProj
  set c := R.carrierPass X.V
  set K := (1 : Matrix X.Y X.Y ℂ) ⊗ₖ LL s with hKd
  have hK : K * K = K := by rw [hKd, ← Matrix.mul_kronecker_mul, Matrix.mul_one, leftMulR_idem_of hs]
  calc cᴴ * K * c * (cᴴ * K * c) = cᴴ * K * (c * cᴴ) * K * c := by simp only [Matrix.mul_assoc]
    _ = cᴴ * K * c := by rw [hc.2, Matrix.mul_one, Matrix.mul_assoc cᴴ K K, hK]

/-- **The rule through one piece read through the traces**: from `R(g ⊗ 1)(e ⊗ 1) = (1_Y ⊗ n) R (e ⊗ 1)`,
`tr((ge ⊗ 1) A) = tr((1_Y ⊗ n)(eG ⊗ 1))`, with `A = Rᴴ R` the projection of `X^♮ ⊗_𝒩 Y`. -/
theorem datumPiece_trace_rule (g : Matrix (Fin k × X.Y) (Fin k × X.Y) ℂ) (n : X.Y → X.Y → (Fin k → ℂ))
    (e : Fin k → ℂ)
    (h1 : datumPiecePass X x * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
          (rightMulMat (frobRegAlg R) n) * datumPiecePass X x *
        ((LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ))) :
    Matrix.trace (((g * (LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ))) ⊗ₖ (1 : Matrix DW DW ℂ)) *
        afterCarrier (R.carrierPass X.V) GG) =
      Matrix.trace (carriedPast M xfer roots conj keep positive d lxfer hpc R
        (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (rightMulMat (frobRegAlg R) n) *
        (leftCut M xfer roots conj keep positive d lxfer hpc R e GG ⊗ₖ (1 : Matrix X.Y X.Y ℂ))) := by
  have hU := datumPiecePass_unitary X x
  have hI := datumPiecePass_intertwine_left X x e
  set Pp := datumPiecePass X x
  set Cn := carriedPast M xfer roots conj keep positive d lxfer hpc R
    (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (rightMulMat (frobRegAlg R) n)
  set E1 := (LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)
  have h2 := congrArg (fun T => Matrix.trace (T * Ppᴴ)) h1
  have hL : Matrix.trace (Pp * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * E1 * Ppᴴ) =
      Matrix.trace (((g * (LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ))) ⊗ₖ (1 : Matrix DW DW ℂ)) *
        afterCarrier (R.carrierPass X.V) GG) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU.1, Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hR : Matrix.trace (Cn * Pp * E1 * Ppᴴ) =
      Matrix.trace (Cn * (leftCut M xfer roots conj keep positive d lxfer hpc R e GG ⊗ₖ (1 : Matrix X.Y X.Y ℂ))) := by
    congr 1
    calc Cn * Pp * E1 * Ppᴴ = Cn * ((Pp * E1) * Ppᴴ) := by simp only [Matrix.mul_assoc]
      _ = Cn * ((numLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) *
            (Pp * Ppᴴ)) := by rw [hI]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU.2, ← Matrix.mul_kronecker_mul, Matrix.mul_one]; rfl
  rw [hL, hR] at h2
  exact h2

/-- **The closure from the right of `ge ⊗ 1_Y`**: `tr((ge ⊗ 1) A) = r tr(ge ρ_X(sp′))`. -/
theorem datumPiece_trace_right {r : ℂ} {sp' : Fin k → ℂ}
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR GG = r • LL sp') (H : Matrix (Fin k × X.Y) (Fin k × X.Y) ℂ) :
    Matrix.trace ((H ⊗ₖ (1 : Matrix DW DW ℂ)) * afterCarrier (R.carrierPass X.V) GG) =
      r * Matrix.trace (H * datumRightProj X sp') := by
  rw [trace_kron_one_mul_afterCarrier, hR, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]

/-- **The right action of the left end projection is the identity on the cut lift**: for a central projection
`e ≤ sp′`, `ρ_X(sp′) (L_e ⊗ 1) = L_e ⊗ 1`. -/
theorem datumPiece_rightAct_cut {r : ℂ} (hr : r ≠ 0) {sp' e : Fin k → ℂ}
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR GG = r • LL sp')
    (hsp' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R sp')
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hesp' : regAlgProd (frobRegAlg R) e sp' = e) :
    datumRightProj X sp' * (LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) = LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ) := by
  set E := LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ) with hEd
  have hEh : Eᴴ = E := by
    rw [hEd, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, leftMulR_herm_of he]
  have hEE : E * E = E := by
    rw [hEd, ← Matrix.mul_kronecker_mul, Matrix.mul_one, leftMulR_idem_of he]
  -- the rule for the identity, with the transport the unit
  have h1 := datumPiece_trace_rule X x 1 (fun y' y => if y' = y then (frobRegAlg R).unit else 0) e (by
    have hrm : rightMulMat (frobRegAlg R) (fun y' y : X.Y => if y' = y then (frobRegAlg R).unit else 0) = 1 := by
      have := eq_rightMulMat_of_leftLinear (frobRegAlg R) (frobRegAlg_mul_unit R)
        (1 : Matrix (Fin k × X.Y) (Fin k × X.Y) ℂ) (fun z => by rw [Matrix.one_mul, Matrix.mul_one])
      conv_rhs => rw [this]
      congr 1
      funext y' y
      by_cases hy : y' = y
      · subst hy
        simp only [ite_true]
        ext i
        simp [sliceBlock, Matrix.mulVec, dotProduct, Matrix.one_apply]
      · simp only [hy, ite_false]
        ext i
        simp [sliceBlock, Matrix.mulVec, dotProduct, hy]
    rw [hrm]
    have hc1 : carriedPast M xfer roots conj keep positive d lxfer hpc R
        (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
        (1 : Matrix (Fin k × X.Y) (Fin k × X.Y) ℂ) = 1 := by
      rw [← Matrix.one_kronecker_one (m := Fin k) (n := X.Y), carriedPast_kron, Matrix.one_kronecker_one,
        Matrix.mul_one, (R.carrierPass_unitary _).1, Matrix.one_kronecker_one]
    rw [hc1, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul])
  rw [Matrix.one_mul, datumPiece_trace_right X x hR, trace_carriedPast_rightMulMat_mul] at h1
  simp only [ite_true, numRight_unit, Matrix.one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [piece_trace_leftCut x hR, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hesp'] at h1
  have htr : Matrix.trace (E * datumRightProj X sp' * E) = Matrix.trace (E * E) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hEE]
    apply mul_left_cancel₀ hr
    rw [h1, hEd, Matrix.trace_kronecker, Matrix.trace_one]
    ring
  exact mul_eq_of_trace_sandwich (datumRightProj_herm X hsp') (datumRightProj_idem X hsp') hEh htr

/-- **The transport through one piece keeps the traces** (Lemma 15.75 (T2e), a closed diagram is its number): let
`e ≤ sp′` and `ẽ ≤ sp` be central projections, `sp′`, `sp` the end projections of the piece with the closures
`ptrR G = r L_{sp′}` and `ptrL(c G cᴴ) = d L_{sp}` (Step 6), `eG = Gẽ`. If `n` is a transport of `g` through the
piece at `e`, `R_{X,Y}(g ⊗ 1) = (1_Y ⊗ n) R_{X,Y}` on `eX^♮ ⊗_𝒩 Y`, then `tr(L_e) tr(nẽ) = tr(L_ẽ) tr(ge)`. -/
theorem datumPiece_trace {r dd : ℂ} (hr : r ≠ 0) (hdd : dd ≠ 0) {sp sp' e f : Fin k → ℂ}
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR GG = r • LL sp')
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (cP * GG * (cP)ᴴ) = dd • LL sp)
    (hsp' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R sp')
    (hsp : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R sp)
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hf : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R f)
    (hesp' : regAlgProd (frobRegAlg R) e sp' = e) (hfsp : regAlgProd (frobRegAlg R) f sp = f)
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG =
      rightCut M xfer roots conj keep positive d lxfer hpc R f GG)
    (g : Matrix (Fin k × X.Y) (Fin k × X.Y) ℂ) (n : X.Y → X.Y → (Fin k → ℂ))
    (h1 : datumPiecePass X x * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
          (rightMulMat (frobRegAlg R) n) * datumPiecePass X x *
        ((LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ))) :
    Matrix.trace (LL e) * Matrix.trace (rightMulMat (frobRegAlg R) fun y' y => regAlgProd (frobRegAlg R) (n y' y) f) =
      Matrix.trace (LL f) * Matrix.trace ((LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * g) := by
  have hrule := datumPiece_trace_rule X x g n e h1
  have hrho := datumPiece_rightAct_cut X x hr hR hsp' he hesp'
  have hEh : (LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ))ᴴ = LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, leftMulR_herm_of he]
  have hrho' : (LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * datumRightProj X sp' = LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ) := by
    have := congrArg Matrix.conjTranspose hrho
    rwa [Matrix.conjTranspose_mul, hEh, datumRightProj_herm X hsp'] at this
  rw [datumPiece_trace_right X x hR, Matrix.mul_assoc, hrho', trace_carriedPast_rightMulMat_mul, hcut] at hrule
  -- the left closure of each block
  have hblk : ∀ w : Fin k → ℂ, Matrix.trace (NR w * rightCut M xfer roots conj keep positive d lxfer hpc R f GG) =
      dd * Matrix.trace (RR (regAlgProd (frobRegAlg R) w f)) := by
    intro w
    rw [rightCut, Matrix.trace_mul_comm, Matrix.mul_assoc, ← numRight_prod, piece_trace_mul_numRight x hL,
      rightMulR_regAlgProd _ (frobRegAlg_assoc R), ← Matrix.mul_assoc, ← leftMulR_eq_rightMulR_of_central hf.1,
      leftMulR_mul_leftMulR_of_le hsp.1 hfsp]
  simp only [hblk, ← Finset.mul_sum] at hrule
  replace hrule : r * Matrix.trace (g * (LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ))) =
      dd * Matrix.trace (rightMulMat (frobRegAlg R) fun y' y => regAlgProd (frobRegAlg R) (n y' y) f) := by
    rw [trace_rightMulMat]; exact hrule
  have hct := piece_cutTrace x hR hL hsp'.1 hsp.1 hf.1 hesp' hfsp hcut
  apply mul_left_cancel₀ hdd
  rw [Matrix.trace_mul_comm (LL e ⊗ₖ _) g]
  calc dd * (Matrix.trace (LL e) * Matrix.trace (rightMulMat (frobRegAlg R) fun y' y =>
        regAlgProd (frobRegAlg R) (n y' y) f))
      = Matrix.trace (LL e) * (r * Matrix.trace (g * (LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)))) := by
        rw [hrule]; ring
    _ = (r * Matrix.trace (LL e)) * Matrix.trace (g * (LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ))) := by ring
    _ = _ := by rw [hct]; ring

end Datum


/-! ### The transport along a string keeps the traces -/

section String

variable (M xfer roots conj keep positive d lxfer hpc R) in
/-- **The cuts reached along a string, each under the left end projection of its letter**: `e ≤ sp′` of the first
letter, `eG = Gẽ` with a central projection `ẽ ≤ sp` (as in `CutChain`), and so on along the rest of the string. -/
def UnderChain : List (Cs.X pieceSort) → (Fin k → ℂ) → (Fin k → ℂ) → Prop
  | [], e, f => f = e
  | x :: xs, e, f => regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) = e ∧
      ∃ e', IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' ∧
        regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) = e' ∧
        leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
          rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ∧
        UnderChain xs e' f

/-- The cuts reached under the left end projections are a chain of reached cuts. -/
theorem UnderChain.cutChain : ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ),
    UnderChain M xfer roots conj keep positive d lxfer hpc R xs e f →
      CutChain M xfer roots conj keep positive d lxfer hpc R xs e f
  | [], _, _, h => h
  | x :: xs, e, f, ⟨_, e', he', hrp, hc, h⟩ => ⟨e', he', hrp, hc, UnderChain.cutChain xs e' f h⟩

set_option quotPrecheck false in
set_option hygiene false in
local notation "GX" x => pieceProj M xfer roots conj keep positive d lxfer hpc R x

/-- **The cut traces along a string**: if `tr(L_e) = 0`, then `tr(L_ẽ) = 0` at the cut reached. -/
theorem underChain_trace_zero {r dd : ℂ} (hr : r ≠ 0) (hdd : dd ≠ 0)
    (hR : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR (GX x) =
      r • LL (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hL : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrL (cP * (GX x) * (cP)ᴴ) =
      dd • LL (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x))) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ),
      UnderChain M xfer roots conj keep positive d lxfer hpc R xs e f →
      Matrix.trace (LL e) = 0 → Matrix.trace (LL f) = 0
  | [], e, f, h, h0 => by
    change f = e at h
    rw [h]; exact h0
  | x :: xs, e, f, ⟨hlep, e', he', hrp, hc, h⟩, h0 => by
    have hct := piece_cutTrace x (hR x) (hL x)
      (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GX x)).1.1
      (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GX x)).1.1 he'.1 hlep hrp hc
    rw [h0, mul_zero, eq_comm, mul_eq_zero] at hct
    exact underChain_trace_zero hr hdd hR hL xs e' f h (hct.resolve_left hdd)

/-- **The cut traces along a string do not vanish**: if `tr(L_e) ≠ 0`, then `tr(L_ẽ) ≠ 0` at the cut reached. -/
theorem underChain_trace_ne {r dd : ℂ} (hr : r ≠ 0) (hdd : dd ≠ 0)
    (hR : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR (GX x) =
      r • LL (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hL : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrL (cP * (GX x) * (cP)ᴴ) =
      dd • LL (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x))) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ),
      UnderChain M xfer roots conj keep positive d lxfer hpc R xs e f →
      Matrix.trace (LL e) ≠ 0 → Matrix.trace (LL f) ≠ 0
  | [], e, f, h, h0 => by
    change f = e at h
    rw [h]; exact h0
  | x :: xs, e, f, ⟨hlep, e', he', hrp, hc, h⟩, h0 => by
    have hct := piece_cutTrace x (hR x) (hL x)
      (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GX x)).1.1
      (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GX x)).1.1 he'.1 hlep hrp hc
    refine underChain_trace_ne hr hdd hR hL xs e' f h fun h1 => h0 ?_
    rw [h1, mul_zero, mul_eq_zero] at hct
    exact hct.resolve_left hr

variable (X : PassDatum M xfer roots conj keep positive d lxfer hpc R)

/-- **The transport along a string keeps the traces** (Lemma 15.75 (T2e), letter by letter): for a class `𝒦` of maps
of left modules of a lift `X^♮` closed under the transport through one piece (as in `datumStrRule_exists`), the
closures of every piece `ptrR G = r L_{sp′}`, `ptrL(c G cᴴ) = d L_{sp}` (Step 6), and the cuts `e = ẽ₀, …, ẽ_m = ẽ`
reached along the string, each under the left end projection of the next letter: for every `g ∈ 𝒦` and every
transport `n` of `g` along the string at `e`, `tr(L_e) tr(n ẽ) = tr(L_ẽ) tr(e g)`. -/
theorem datumString_trace {r dd : ℂ} (hr : r ≠ 0) (hdd : dd ≠ 0)
    (hR : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR (GX x) =
      r • LL (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hL : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrL (cP * (GX x) * (cP)ᴴ) =
      dd • LL (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (Cls : Matrix (Fin k × X.Y) (Fin k × X.Y) ℂ → Prop)
    (hleft : ∀ g, Cls g → ∀ z, g * (LL z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) = (LL z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * g)
    (hone : ∀ (x : Cs.X pieceSort) (g : Matrix (Fin k × X.Y) (Fin k × X.Y) ℂ) (e e' : Fin k → ℂ), Cls g →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' →
      leftCut M xfer roots conj keep positive d lxfer hpc R e (GX x) =
        rightCut M xfer roots conj keep positive d lxfer hpc R e' (GX x) →
      ∃ n1 : X.Y → X.Y → (Fin k → ℂ),
        datumPiecePass X x * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
            ((LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
          carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
              (rightMulMat (frobRegAlg R) n1) * datumPiecePass X x *
            ((LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) ∧
        Cls (rightMulMat (frobRegAlg R) n1)) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) (g : Matrix (Fin k × X.Y) (Fin k × X.Y) ℂ), Cls g →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      UnderChain M xfer roots conj keep positive d lxfer hpc R xs e f →
      ∀ n : X.Y → X.Y → (Fin k → ℂ), DatumStrRule M xfer roots conj keep positive d lxfer hpc R X X xs g n e →
        Matrix.trace (LL e) *
            Matrix.trace (rightMulMat (frobRegAlg R) fun y' y => regAlgProd (frobRegAlg R) (n y' y) f) =
          Matrix.trace (LL f) * Matrix.trace ((LL e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * g)
  | [], e, f, g, hg, he, hch, n, hn => by
    change f = e at hch
    subst hch
    have hgeq := eq_rightMulMat_of_leftLinear (frobRegAlg R) (frobRegAlg_mul_unit R) g (hleft g hg)
    have h0 := datumStrRule_nil M xfer roots conj keep positive d lxfer hpc R X X
      (fun x' x => sliceBlock g x' x *ᵥ (frobRegAlg R).unit) f
    rw [← hgeq] at h0
    have hu := datumStrRule_unique M xfer roots conj keep positive d lxfer hpc R [] g n _ he
      (show CutChain M xfer roots conj keep positive d lxfer hpc R [] f f from rfl) hn h0
    have hn' : (fun y' y => regAlgProd (frobRegAlg R) (n y' y) f) =
        fun y' y => regAlgProd (frobRegAlg R) (sliceBlock g y' y *ᵥ (frobRegAlg R).unit) f := by
      funext y' y; exact hu y' y
    rw [hn', rightMulMat_cut M xfer roots conj keep positive d lxfer hpc R _ he.1, ← hgeq, Matrix.trace_mul_comm g]
  | x :: xs, e, f, g, hg, he, ⟨hlep, e', he', hrp, hc, hch⟩, n, hn => by
    obtain ⟨n1, h1, hC1⟩ := hone x g e e' hg he he' hc
    obtain ⟨n2, h2⟩ := datumStrRule_exists M xfer roots conj keep positive d lxfer hpc R Cls hleft hone xs e' f _ hC1
      he' (UnderChain.cutChain xs e' f hch)
    have hcons := datumStrRule_cons M xfer roots conj keep positive d lxfer hpc R x xs g n1 n2 hc he'.1 h1 h2
      (datumStringPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R X xs)
      (datumStringPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R X xs)
      (besideStr_leftLinear M xfer roots conj keep positive d lxfer hpc R xs.length n2)
    have hu := datumStrRule_unique M xfer roots conj keep positive d lxfer hpc R (x :: xs) g n n2 he
      (UnderChain.cutChain (x :: xs) e f ⟨hlep, e', he', hrp, hc, hch⟩) hn hcons
    have hn' : (fun y' y => regAlgProd (frobRegAlg R) (n y' y) f) =
        fun y' y => regAlgProd (frobRegAlg R) (n2 y' y) f := by
      funext y' y; exact hu y' y
    have IH := datumString_trace hr hdd hR hL Cls hleft hone xs e' f _ hC1 he' hch n2 h2
    rw [Matrix.trace_mul_comm, ← rightMulMat_cut M xfer roots conj keep positive d lxfer hpc R _ he'.1] at IH
    have hP := datumPiece_trace X x hr hdd (hR x) (hL x)
      (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GX x)).1
      (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GX x)).1 he he' hlep hrp hc g n1 h1
    have hct := piece_cutTrace x (hR x) (hL x)
      (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GX x)).1.1
      (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GX x)).1.1 he'.1 hlep hrp hc
    rw [hn']
    by_cases h0 : Matrix.trace (LL e') = 0
    · have hf0 := underChain_trace_zero hr hdd hR hL xs e' f hch h0
      rw [h0, mul_zero, mul_eq_zero] at hct
      rw [hct.resolve_left hr, hf0, zero_mul, zero_mul]
    · apply mul_left_cancel₀ h0
      linear_combination (Matrix.trace (LL e)) * IH + (Matrix.trace (LL f)) * hP

/-- **The transport along a string keeps the traces, on the lifts of words** (Lemma 15.75 (T2e)): `datumString_trace`
at the lift `𝒩 ⊗ X̲₁ ⊗ ⋯ ⊗ X̲ₙ` of a word `U` of bundles, `tr(L_e) tr(n ẽ) = tr(L_ẽ) tr((L_e ⊗ 1) g)`. -/
theorem wordString_trace (U : List (LiftObj M xfer roots conj keep positive d hpc)) {r dd : ℂ} (hr : r ≠ 0)
    (hdd : dd ≠ 0)
    (hR : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR (GX x) =
      r • LL (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hL : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrL (cP * (GX x) * (cP)ᴴ) =
      dd • LL (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (Cls : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ →
      Prop)
    (hleft : ∀ g, Cls g → ∀ z, g * wordLeft M xfer roots conj keep positive d lxfer hpc R U z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R U z * g)
    (hone : ∀ (x : Cs.X pieceSort)
      (g : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ)
      (e e' : Fin k → ℂ), Cls g →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' →
      leftCut M xfer roots conj keep positive d lxfer hpc R e (GX x) =
        rightCut M xfer roots conj keep positive d lxfer hpc R e' (GX x) →
      ∃ n1 : wordL M xfer roots conj keep positive d hpc U → wordL M xfer roots conj keep positive d hpc U →
          (Fin k → ℂ),
        datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U) x *
            (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
            (wordLeft M xfer roots conj keep positive d lxfer hpc R U e ⊗ₖ (1 : Matrix DW DW ℂ)) =
          carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
              (rightMulMat (frobRegAlg R) n1) *
            datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U) x *
            (wordLeft M xfer roots conj keep positive d lxfer hpc R U e ⊗ₖ (1 : Matrix DW DW ℂ)) ∧
        Cls (rightMulMat (frobRegAlg R) n1))
    (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ)
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ)
    (hg : Cls g) (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hch : UnderChain M xfer roots conj keep positive d lxfer hpc R xs e f)
    (n : wordL M xfer roots conj keep positive d hpc U → wordL M xfer roots conj keep positive d hpc U → (Fin k → ℂ))
    (hn : DatumStrRule M xfer roots conj keep positive d lxfer hpc R
      (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U)
      (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U) xs g n e) :
    Matrix.trace (LL e) *
        Matrix.trace (rightMulMat (frobRegAlg R) fun y' y => regAlgProd (frobRegAlg R) (n y' y) f) =
      Matrix.trace (LL f) * Matrix.trace (wordLeft M xfer roots conj keep positive d lxfer hpc R U e * g) :=
  datumString_trace (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U) hr hdd hR hL Cls hleft hone
    xs e f g hg he hch n hn

end String

/-! ### The trace law on the maps of a calculus -/

/-- **The trace law on the span of the maps**: for a linear map `τ` with `a tr h = b tr τ(h)` on a set of maps, the
same holds on their span. -/
theorem trace_reading_span {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] (a b : ℂ)
    (τ : Matrix S S ℂ →ₗ[ℂ] Matrix T T ℂ) (G : Set (Matrix S S ℂ))
    (hG : ∀ h ∈ G, a * Matrix.trace h = b * Matrix.trace (τ h)) :
    ∀ h ∈ Submodule.span ℂ G, a * Matrix.trace h = b * Matrix.trace (τ h) := by
  intro h hh
  induction hh using Submodule.span_induction with
  | mem y hy => exact hG y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, Matrix.trace_add, Matrix.trace_add, mul_add, mul_add, hy, hz]
  | smul c y _ hy =>
    rw [map_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    linear_combination c * hy

end SymPlGH.Paper.Section15Steps
