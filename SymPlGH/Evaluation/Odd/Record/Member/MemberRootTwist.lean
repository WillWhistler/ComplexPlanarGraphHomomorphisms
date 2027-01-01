module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootReader
public import SymPlGH.Evaluation.Odd.Record.TermAdjointValue
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResCupCore

@[expose] public section

attribute [local simp] Function.swap

/-!
# The coupons at a fixed label, realized with no leg

Lemma 13.25 (the completion of a coupon: `c_V^{-1}(f ⊗ I)c_Y`), Lemma 13.27 (`Π_g = π_g^* π_g`),
Theorem 15.1.

A coupon of the datum at the label `g` is the twisted component `P_g` of its completion (`termX_coupon`):
`P_g(X) = (m ⊗ I)(I ⊗ X)((Π_g(1 ⊗ ·)) ⊗ I)` (`twistPart_eq`), and `Π_g(1 ⊗ ·) = π_g^* α_g` by the unit law. At a line
placement with a frame and an isometric opening, the twisted component of a realized map is realized when the
compressed product and the compressed slot exchange are realized and read the product of the datum and this
resolution (`LinePlacement.realized_twist`), and the completion of a realized coupon matrix is realized when the
passages of the reference through the two words are (`LinePlacement.realized_conjugate`). At the placement of a code
family these are the compressed frame product, `π_g` and the slot exchange, all realized (`realized_twist`,
`realized_conjugate`); a coupon matrix that is a member on the words of the letters is realized (`realized_word`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Entries

variable {K : Type} [CommRing K]

/-- Entries of a reindexed identity times `N` are entries of `N` at the reindexed row. -/
theorem submatrixOne_mul_apply {X Y Z : Type} [Fintype X] [DecidableEq X] (e : Y → X) (N : Matrix X Z K) (i : Y)
    (j : Z) : ((1 : Matrix X X K).submatrix e id * N) i j = N (e i) j := by
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Entries of `(M ⊗ 1) N` are sums of entries of `M` against those of `N` with the same second
index. -/
theorem kronOne_mul_apply {A B C W : Type} [Fintype B] [Fintype W] [DecidableEq W] (M : Matrix A B K)
    (N : Matrix (B × W) C K) (a : A) (w : W) (c : C) :
    ((M ⊗ₖ (1 : Matrix W W K)) * N) (a, w) c = ∑ b, M a b * N (b, w) c := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Entries of `(1 ⊗ M) N` are sums of entries of `M` against those of `N` with the same first
index. -/
theorem oneKron_mul_apply {A B C W : Type} [Fintype B] [Fintype W] [DecidableEq W] (M : Matrix A B K)
    (N : Matrix (W × B) C K) (w : W) (a : A) (c : C) :
    (((1 : Matrix W W K) ⊗ₖ M) * N) (w, a) c = ∑ b, M a b * N (w, b) c := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul]
  rw [Fintype.sum_eq_single w (fun x hx => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx])]
  simp

end Entries

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- The resolution applied after the unit on the first factor: `r ↦ Π_g (1 ⊗ r)`. -/
def resUnit (g : R.Perms) : Matrix (R.Reg × R.Reg) R.Reg L.K :=
  Matrix.of fun ab r => ∑ u, R.resolution g ab (u, r) * R.unit u

/-- The product of the datum as a matrix. -/
def mulMat : Matrix R.Reg (R.Reg × R.Reg) L.K := Matrix.of fun i ab => R.mul i ab

/-- **The twisted component as a composite** (Lemma 13.27): `P_g(X) = (m ⊗ I) α⁻¹ (I ⊗ X) α ((Π_g(1 ⊗ ·)) ⊗ I)`. -/
theorem twistPart_eq {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] (g : R.Perms)
    (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    twistPart laws g X =
      (R.mulMat ⊗ₖ (1 : Matrix V V L.K)) *
        ((1 : Matrix (R.Reg × (R.Reg × V)) (R.Reg × (R.Reg × V)) L.K).submatrix (Equiv.prodAssoc _ _ _) id *
          (((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ X) *
            ((1 : Matrix ((R.Reg × R.Reg) × Y) ((R.Reg × R.Reg) × Y) L.K).submatrix (Equiv.prodAssoc _ _ _).symm id *
              (R.resUnit g ⊗ₖ (1 : Matrix Y Y L.K))))) := by
  ext ⟨p₁, p₂⟩ ⟨r, y⟩
  rw [kronOne_mul_apply]
  simp only [submatrixOne_mul_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, oneKron_mul_apply]
  simp only [Fintype.sum_prod_type, kronOne_mul_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [twistPart, atUnit, Expr.resolve, leftExtend, regAlgebra, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, resUnit, mulMat]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end RecordDatum

section Maps

variable {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K')

/-- Mapping a ring homomorphism over `M ⊗ 1` gives the image of `M` tensored with the identity. -/
theorem kronOne_map {A B W : Type} [DecidableEq W] (M : Matrix A B K) :
    (M ⊗ₖ (1 : Matrix W W K)).map f = M.map f ⊗ₖ (1 : Matrix W W K') := by
  ext ⟨a, w⟩ ⟨b, w'⟩
  simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, map_mul, apply_ite f, map_one,
    map_zero]

/-- Mapping a ring homomorphism over `1 ⊗ M` gives the identity tensored with the image of `M`. -/
theorem oneKron_map {A B W : Type} [DecidableEq W] (M : Matrix A B K) :
    ((1 : Matrix W W K) ⊗ₖ M).map f = (1 : Matrix W W K') ⊗ₖ M.map f := by
  ext ⟨w, a⟩ ⟨w', b⟩
  simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, map_mul, apply_ite f, map_one,
    map_zero]

/-- Mapping a ring homomorphism over a reindexed identity gives the reindexed identity. -/
theorem submatrixOne_map {X Y : Type} [DecidableEq X] (e : Y → X) :
    ((1 : Matrix X X K).submatrix e id).map f = (1 : Matrix X X K').submatrix e id := by
  ext i j
  simp only [Matrix.map_apply, Matrix.submatrix_apply, id, Matrix.one_apply, apply_ite f, map_one, map_zero]

end Maps

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (ι : Matrix T D.Reg ℂ)

/-- **A coupon matrix that is a member on the words of the letters is realized** (the opening of a word is the
identity). -/
theorem realized_word {u v : List (Fin D.letters)} (Tm : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim u) ℂ)
    (hT : Lp.ShapeMem (.word u) (.word v) Tm) : Lp.Realized ι (.word u) (.word v) Tm := by
  refine ⟨Tm, hT, ?_, ?_⟩
  · change (1 : Matrix _ _ ℂ) * Tm = Tm * (1 : Matrix _ _ ℂ)
    rw [Matrix.one_mul, Matrix.mul_one]
  · change (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ)ᴴ * 1 * Tm =
      Tm * ((1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ)ᴴ * 1)
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **The twisted component of a realized map is realized** (Lemma 13.27), when the compressed product `mulC` and the
compressed slot exchange `αg` are realized and read the product of the datum and its resolution after the unit:
`P_g(X) = (m ⊗ I) α⁻¹ (I ⊗ X) α ((π_gᴴ α_g) ⊗ I)` with `π_g = m (1 ⊗ α_g)`. -/
theorem realized_twist {ι} (hι : ιᴴ * ι = 1) (adj : Rp.AdjointClosed) (laws : D.Laws) (g : D.Perms)
    (mulC : Matrix D.Reg (D.Reg × D.Reg) ℂ) (αg : Matrix D.Reg D.Reg ℂ)
    (hmulR : Lp.Realized ι (.prod .ref .ref) .ref mulC) (hαR : Lp.Realized ι .ref .ref αg)
    (hmulE : D.mulMat.map L.complexEmbedding = mulC)
    (hresE : (D.resUnit g).map L.complexEmbedding =
      (Matrix.of fun i ab => ∑ t, mulC i (ab.1, t) * αg t ab.2 : Matrix D.Reg (D.Reg × D.Reg) ℂ)ᴴ * αg)
    {u v : List (Fin D.letters)} (X : Matrix (D.Reg × WordIdx D.letterDim v) (D.Reg × WordIdx D.letterDim u) L.K)
    (hX : Lp.Realized ι (.prod .ref (.word u)) (.prod .ref (.word v)) (X.map L.complexEmbedding)) :
    Lp.Realized ι (.prod .ref (.word u)) (.prod .ref (.word v))
      ((RecordDatum.twistPart laws g X).map L.complexEmbedding) := by
  have hpi : Lp.Realized ι (.prod .ref .ref) .ref
      (Matrix.of fun i ab => ∑ t, mulC i (ab.1, t) * αg t ab.2 : Matrix D.Reg (D.Reg × D.Reg) ℂ) := by
    refine (((Realized.one Lp ι .ref).kron Lp ι hαR).comp Lp ι hmulR).congr Lp ι ?_
    ext i ⟨a, b⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [Finset.sum_comm]
    simp
  have K := hαR.comp Lp ι (hpi.adjoint Lp hι adj)
  have c := ((((K.kron Lp ι (Realized.one Lp ι (.word u))).comp Lp ι
    (Lp.realized_assoc ι .ref .ref (.word u))).comp Lp ι
    ((Realized.one Lp ι .ref).kron Lp ι hX)).comp Lp ι
    (Lp.realized_assoc_symm ι .ref .ref (.word v))).comp Lp ι
    (hmulR.kron Lp ι (Realized.one Lp ι (.word v)))
  refine c.congr Lp ι ?_
  rw [RecordDatum.twistPart_eq, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, kronOne_map,
    kronOne_map, oneKron_map, submatrixOne_map, submatrixOne_map, hmulE, hresE]

/-- **The completion of a realized coupon matrix is realized**: `c_V^{-1}(f ⊗ I)c_Y`, when the passages of the
reference through the two words and the inverse passage are realized. -/
theorem realized_conjugate (laws : D.Laws) {u v : List (Fin D.letters)}
    (hcu : Lp.Realized ι (.prod .ref (.word u)) (.prod (.word u) .ref)
      ((wordPassage (D.refPassage laws) u).c.map L.complexEmbedding))
    (hcv : Lp.Realized ι (.prod (.word v) .ref) (.prod .ref (.word v))
      ((wordPassage (D.refPassage laws) v).cinv.map L.complexEmbedding))
    (f : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim u) L.K)
    (hf : Lp.Realized ι (.word u) (.word v) (f.map L.complexEmbedding)) :
    Lp.Realized ι (.prod .ref (.word u)) (.prod .ref (.word v))
      ((conjugate (wordPassage (D.refPassage laws) u) (wordPassage (D.refPassage laws) v) f).map
        L.complexEmbedding) := by
  have c := (hcu.comp Lp ι (hf.kron Lp ι (Realized.one Lp ι .ref))).comp Lp ι hcv
  refine c.congr Lp ι ?_
  rw [conjugate, Matrix.map_mul, Matrix.map_mul, kronOne_map, Matrix.mul_assoc]

end LinePlacement

/-! ## Coupons at the placement of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim) (laws : D.Laws)
  (hunit : ∀ r, L.complexEmbedding (D.unit r) = (R.ιᴴ *ᵥ F.frameUnit sort) r)
  (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = F.compMulOf sort R.ι r (r₁, r₂))

include hmul in
/-- The complex image of the record's multiplication matrix is the compressed frame product. -/
theorem mulMat_emb : D.mulMat.map L.complexEmbedding = F.compMul sort R.ι := by
  ext i ⟨a, b⟩
  rw [F.compMul_eq_compMulOf sort R.ι]
  exact hmul i a b

include laws hunit hmul in
/-- **`Π_g (1 ⊗ ·) = π_g^* α_g` in `ℂ`**, by the unit law. -/
theorem resUnit_emb (g : D.Perms) (g' : SlotPerm (F.slotCount sort))
    (hα : ∀ r r', L.complexEmbedding (D.slotAction g r r') = R.α g' r r') :
    (D.resUnit g).map L.complexEmbedding = (F.compPi sort R.ι R.α g')ᴴ * R.α g' := by
  have hres := slotAction_resolution D laws F R hmul g g' hα
  have hunitmul : ∀ i t, ∑ u, (R.ιᴴ *ᵥ F.frameUnit sort) u * F.compMul sort R.ι i (u, t) =
      if i = t then 1 else 0 := by
    intro i t
    have h := congrArg L.complexEmbedding (laws.unit_mul i t)
    simp only [map_sum, map_mul, hunit, hmul, apply_ite L.complexEmbedding, map_one, map_zero] at h
    rw [F.compMul_eq_compMulOf sort R.ι]
    exact h
  ext ab r
  simp only [Matrix.map_apply, RecordDatum.resUnit, Matrix.of_apply, map_sum, map_mul, hunit]
  have e1 : ∀ u, L.complexEmbedding (D.resolution g ab (u, r)) =
      ((F.compPi sort R.ι R.α g')ᴴ * F.compPi sort R.ι R.α g') ab (u, r) := by
    intro u
    rw [← hres]
    rfl
  simp only [e1, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [compPi, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hy : ∀ y, ∑ x, F.compMul sort R.ι i (x, y) * R.α g' y r * (R.ιᴴ *ᵥ F.frameUnit sort) x =
      (if i = y then 1 else 0) * R.α g' y r := by
    intro y
    rw [← hunitmul i y, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [hy, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (adj : Rp.AdjointClosed)

namespace SlotPlacementData

include laws hunit hmul mul cross adj in
/-- **The twisted component of a realized map is realized** (Lemma 13.27): through the frame product, `π_g^*` and the
slot exchange. -/
theorem realized_twist (g : D.Perms) (g' : SlotPerm (F.slotCount sort))
    (hα : ∀ r r', L.complexEmbedding (D.slotAction g r r') = R.α g' r r') {u v : List (Fin D.letters)}
    (X : Matrix (D.Reg × WordIdx D.letterDim v) (D.Reg × WordIdx D.letterDim u) L.K)
    (hX : S.Realized sort R (.prod .ref (.word u)) (.prod .ref (.word v)) (X.map L.complexEmbedding)) :
    S.Realized sort R (.prod .ref (.word u)) (.prod .ref (.word v))
      ((RecordDatum.twistPart laws g X).map L.complexEmbedding) :=
  (S.toLine sort).realized_twist R.iso adj laws g (F.compMul sort R.ι) (R.α g') (S.realized_mul sort R mul cross)
    (S.realized_exchange sort R cross g') (mulMat_emb sort R hmul) (resUnit_emb sort R laws hunit hmul g g' hα) X hX

/-- **A coupon matrix that is a member on the words of the letters is realized** (the opening of a word is the
identity). -/
theorem realized_word {u v : List (Fin D.letters)} (T : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim u) ℂ)
    (hT : S.ShapeMem sort (.word u) (.word v) T) : S.Realized sort R (.word u) (.word v) T :=
  (S.toLine sort).realized_word R.ι T hT

variable (P : ∀ a : Fin D.letters, F.Carrier (Fin (D.letterDim a)))
  (hP : ∀ a s, (P a).pass s ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.letterWord a)))
    (Fin.append (shores (S.letterWord a)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.letterWord a)))
    (Fin.append (currents (S.letterWord a)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.letterChart a)) (orderedProductChart (S.letterChart a) (S.codeChart s)))
  (hpass : ∀ (w : List (Fin D.letters)) y'' r r' y,
    L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) (r', y)) =
      F.compPass (wordCarrier D F P w) sort R.ι (y'', r) (r', y))

include hP hpass adj in
/-- **The completion of a realized coupon matrix is realized**: `c_V^{-1}(f ⊗ I)c_Y`. -/
theorem realized_conjugate {u v : List (Fin D.letters)}
    (f : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim u) L.K)
    (hf : S.Realized sort R (.word u) (.word v) (f.map L.complexEmbedding)) :
    S.Realized sort R (.prod .ref (.word u)) (.prod .ref (.word v))
      ((conjugate (wordPassage (D.refPassage laws) u) (wordPassage (D.refPassage laws) v) f).map
        L.complexEmbedding) :=
  (S.toLine sort).realized_conjugate R.ι laws (S.realized_passage sort R P hP laws hpass u)
    (S.realized_passageInv sort R P hP laws hpass adj v) f hf

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
