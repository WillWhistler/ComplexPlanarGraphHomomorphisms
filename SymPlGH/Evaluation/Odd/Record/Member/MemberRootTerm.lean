module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootTensor
public import SymPlGH.Evaluation.Odd.Record.RootTermLinear
public import SymPlGH.Evaluation.Odd.Record.Member.MemberFrameOps
public import SymPlGH.Evaluation.Odd.Record.Member.MemberLegOps
public import SymPlGH.Evaluation.Odd.Record.Member.MemberAct
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootReaderAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The record terms at fixed labels and the root insertions, realized with no leg

Section 13, Lemmas 15.17 and 15.23 and Theorem 15.20.

At a placement of the member frame with an isometric opening `ι`, the realized pieces of the record terms
(`LinePlacement.RootPieces`: the product of the datum, the twisted components through realized slot exchanges, the
passages through the words and their inverses, the readers, and the coupons as members between the words of the
letters) give, read in `ℂ`, every value at the unit of a record term at fixed labels as a realized map
(`LinePlacement.RootPieces.realized_termX`, by the values at the unit of identities, readers, composites and tensor
products, the coupons being the twisted components of their completions). With the left multiplication by the root
realized, the root on the reference between two words is realized (`LinePlacement.realized_rootBetween`: the left
multiplication conjugated by the passages of the first word and extended by the second), and so is every composite of
record terms and root insertions (`LinePlacement.RootPieces.realized_rootTerm`); the values at the unit of their
squares are zero or actual (`LinePlacement.RootPieces.rootTerm_frameAct`).

At the placement of a code family the realized pieces are those of the codes (`SlotPlacementData.root_pieces`) and the
statements are instances.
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

/-! ## The realized pieces at a placement of the member frame -/

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (ι : Matrix T D.Reg ℂ) (laws : D.Laws)

/-- **The realized pieces of the record terms** at a placement of the member frame with an opening `ι` (Section 13):
the product of the datum; for every label, a realized slot exchange `α_g` with which the product reads the resolution
of the datum after the unit; the passages of the reference through the words and their inverses; the readers; and the
coupons as members between the words of the letters. -/
structure RootPieces : Prop where
  mul : Lp.Realized ι (.prod .ref .ref) .ref (D.mulMat.map L.complexEmbedding)
  twist : ∀ g : D.Perms, ∃ αg : Matrix D.Reg D.Reg ℂ, Lp.Realized ι .ref .ref αg ∧
    (D.resUnit g).map L.complexEmbedding =
      (Matrix.of fun i ab => ∑ t, D.mulMat.map L.complexEmbedding i (ab.1, t) * αg t ab.2 :
        Matrix D.Reg (D.Reg × D.Reg) ℂ)ᴴ * αg
  pass : ∀ w : List (Fin D.letters), Lp.Realized ι (.prod .ref (.word w)) (.prod (.word w) .ref)
    ((wordPassage (D.refPassage laws) w).c.map L.complexEmbedding)
  passInv : ∀ w : List (Fin D.letters), Lp.Realized ι (.prod (.word w) .ref) (.prod .ref (.word w))
    ((wordPassage (D.refPassage laws) w).cinv.map L.complexEmbedding)
  reader : ∀ (a : Fin D.letters) (i : Fin (D.readerCount a)),
    Lp.Realized ι (.prod .ref (.word [a])) (.prod .ref (.word [a])) ((D.wordReader a i).map L.complexEmbedding)
  coupon : ∀ k : Fin D.signature.coupons, Lp.ShapeMem (.word (D.signature.input k)) (.word (D.signature.output k))
    ((D.signatureMat k).map L.complexEmbedding)

variable {ι} in
/-- **The root inserted on the reference between two words is realized** (Section 15), when the left multiplication
by the root and the passages through the first word are: the left multiplication conjugated by the passages of the
first word and extended by the second. -/
theorem realized_rootBetween (hι : ιᴴ * ι = 1) (adj : Rp.AdjointClosed) {l : List (Fin D.letters)}
    (hcu : Lp.Realized ι (.prod .ref (.word l)) (.prod (.word l) .ref)
      ((wordPassage (D.refPassage laws) l).c.map L.complexEmbedding))
    (hcuInv : Lp.Realized ι (.prod (.word l) .ref) (.prod .ref (.word l))
      ((wordPassage (D.refPassage laws) l).cinv.map L.complexEmbedding))
    (hL : Lp.Realized ι .ref .ref ((D.leftMul D.root).map L.complexEmbedding)) (r : List (Fin D.letters)) :
    Lp.Realized ι (.prod .ref (.word (l ++ r))) (.prod .ref (.word (l ++ r)))
      ((D.rootBetween laws l r).map L.complexEmbedding) := by
  have hIns : Lp.Realized ι (.prod .ref (.word l)) (.prod .ref (.word l))
      ((D.rootInsert laws l).map L.complexEmbedding) := by
    refine ((hcu.comp Lp ι ((Realized.one Lp ι (.word l)).kron Lp ι hL)).comp Lp ι hcuInv).congr Lp ι ?_
    rw [RecordDatum.rootInsert, Matrix.map_mul, Matrix.map_mul, oneKron_map, Matrix.mul_assoc]
  rw [RecordDatum.rootBetween, ← Matrix.submatrix_map]
  exact Lp.realized_reindexAppend hι adj _ (Lp.realized_extendRight ι _ hIns)

/-- The frame unit beside the empty word is a member, when the frame unit is a member at the frame chart. -/
theorem frameUnitCol_mem (frameUnit : T → ℂ)
    (unitF : (Matrix.of fun t (_ : Unit) => frameUnit t : Matrix T Unit ℂ) ∈ Rp.currentCodeMapBank
      (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord) (currents (.empty : Word (Letter Rp)))
      (currents Lp.frameWord) (emptyChart qP) Lp.frameChart) :
    (Matrix.of fun (tu : T × Unit) (_ : Unit) => frameUnit tu.1) ∈ Rp.currentCodeMapBank
      (shores (.empty : Word (Letter Rp))) (shores (Lp.shapeWord (.prod .ref (.word []))))
      (currents (.empty : Word (Letter Rp))) (currents (Lp.shapeWord (.prod .ref (.word []))))
      (emptyChart qP) (Lp.shapeChart (.prod .ref (.word []))) := by
  have pair := Rp.currentCodeMapBank_parallel unitF Lp.emptyWire
  have drop := bank_emptyInputLeft_drop _ _ pair
  have r := Rp.currentCodeMapBank_recastCuts drop rfl rfl rfl (shores_tensor _ _).symm rfl (currents_tensor _ _).symm
    (Equiv.refl _) (Equiv.refl _) rfl rfl
  refine (congrArg (· ∈ _) ?_).mpr r
  ext ⟨t, ⟨⟩⟩ ⟨⟩
  simp

namespace RootPieces

variable {Lp ι laws} (h : Lp.RootPieces ι laws) (hι : ιᴴ * ι = 1) (adj : Rp.AdjointClosed)

include h hι adj in
/-- **Every record term at fixed labels is realized** with no leg, from the realized pieces. -/
theorem realized_termX : ∀ {u v : List (Fin D.letters)} (e : Expr D.signature u v)
    (ℓ : Expr.Labels D.Perms D.readerCount e),
    Lp.Realized ι (.prod .ref (.word u)) (.prod .ref (.word v)) ((D.termX laws e ℓ).map L.complexEmbedding)
  | _, _, .coupon k, g => by
    obtain ⟨αg, hαR, hresE⟩ := h.twist g
    rw [RecordDatum.termX_coupon]
    exact Lp.realized_twist hι adj laws g (D.mulMat.map L.complexEmbedding) αg h.mul hαR rfl hresE _
      (Lp.realized_conjugate ι laws (h.pass _) (h.passInv _) _ (Lp.realized_word ι _ (h.coupon k)))
  | _, _, .id w, g => by
    rw [D.atUnit_term_id laws w g]
    split_ifs
    · rw [Matrix.map_one _ (map_zero _) (map_one _)]
      exact Realized.one Lp ι _
    · rw [Matrix.map_zero _ (map_zero _)]
      exact Realized.zero Lp ι _ _
  | _, _, .read a, ℓ => by
    rw [D.atUnit_term_read laws a ℓ]
    split_ifs
    · exact h.reader a ℓ.2
    · rw [Matrix.map_zero _ (map_zero _)]
      exact Realized.zero Lp ι _ _
  | _, _, .comp f g, ℓ => by
    rw [D.atUnit_term_comp laws f g ℓ]
    split_ifs
    · rw [Matrix.map_mul]
      exact (realized_termX f ℓ.2.1).comp Lp ι (realized_termX g ℓ.2.2)
    · rw [Matrix.map_zero _ (map_zero _)]
      exact Realized.zero Lp ι _ _
  | _, _, .tensor f g, ℓ => by
    rw [D.atUnit_term_tensor laws f g ℓ]
    split_ifs
    · rw [← Matrix.submatrix_map, Matrix.map_mul]
      exact Lp.realized_reindexAppend hι adj _
        ((Lp.realized_loopMap ι laws (h.pass _) (h.passInv _) _ (realized_termX g ℓ.2.2)).comp Lp ι
          (Lp.realized_extendRight ι _ (realized_termX f ℓ.2.1)))
    · rw [Matrix.map_zero _ (map_zero _)]
      exact Realized.zero Lp ι _ _

variable (hL : Lp.Realized ι .ref .ref ((D.leftMul D.root).map L.complexEmbedding))

include h hι adj hL in
/-- **Every composite of record terms and root insertions is realized** with no leg, from the realized pieces and the
realized left multiplication by the root. -/
theorem realized_rootTerm {u v : List (Fin D.letters)}
    {X : Matrix (D.Reg × WordIdx D.letterDim v) (D.Reg × WordIdx D.letterDim u) L.K} (hX : D.RootTermR laws X) :
    Lp.Realized ι (.prod .ref (.word u)) (.prod .ref (.word v)) (X.map L.complexEmbedding) := by
  induction hX with
  | term e ℓ => exact h.realized_termX hι adj e ℓ
  | root l r => exact Lp.realized_rootBetween laws hι adj (h.pass l) (h.passInv l) hL r
  | mul _ _ ihX ihY =>
    rw [Matrix.map_mul]
    exact ihY.comp Lp ι ihX
  | cast hu hv _ ih =>
    subst hu hv
    exact ih
  | adj _ ih =>
    rw [laws.map_adj]
    exact ih.adjoint Lp hι adj

include h hι adj hL in
/-- **The values at the unit of the squares of record terms with root insertions are actual** (Section 15): read
in `ℂ`, the value at the unit of `W^* W`, for every composite `W` of record terms and root insertions from the unit,
is zero or the compression of a frame state on the reference with the empty block that is a member, when the unit of
the datum is the compression of a frame unit that is a member. -/
theorem rootTerm_frameAct (frameUnit : T → ℂ)
    (hunit : ∀ r, L.complexEmbedding (D.unit r) = (ιᴴ *ᵥ frameUnit) r)
    (unitF : (Matrix.of fun t (_ : Unit) => frameUnit t : Matrix T Unit ℂ) ∈ Rp.currentCodeMapBank
      (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord) (currents (.empty : Word (Letter Rp)))
      (currents Lp.frameWord) (emptyChart qP) Lp.frameChart)
    {w : List (Fin D.letters)} (W : Matrix (D.Reg × WordIdx D.letterDim w) (D.Reg × WordIdx D.letterDim []) L.K)
    (hW : D.RootTermR laws W) :
    (fun i => L.complexEmbedding (D.gramValue W i)) = 0 ∨
      lineFrameAct Lp.placement ι (fun i => L.complexEmbedding (D.gramValue W i)) := by
  have hR := h.realized_rootTerm hι adj hL hW
  obtain ⟨G, hG, fG, -⟩ := hR.comp Lp ι (hR.adjoint Lp hι adj)
  set W' := W.map L.complexEmbedding with hW'
  set v : Shape.Idx T D.letterDim (.prod .ref (.word [])) → ℂ := fun tu => frameUnit tu.1 with hv
  set wst : T → ℂ := fun t => (G *ᵥ v) (t, ()) with hwst
  have hgram : (fun i => L.complexEmbedding (D.gramValue W i)) = ιᴴ *ᵥ wst := by
    funext i
    have key := congrArg (fun M => (M *ᵥ v) (i, ())) fG
    have e1 : ((lineOpenR ι (.prod .ref (.word [])) * G) *ᵥ v) (i, ()) = (ιᴴ *ᵥ wst) i := by
      rw [← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hwst]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Fintype.univ_unit, Finset.sum_singleton]
      change ιᴴ i t * (1 : Matrix Unit Unit ℂ) () () * _ = _
      rw [Matrix.one_apply_eq, mul_one]
    have e2 : (((W'ᴴ * W') * lineOpenR ι (.prod .ref (.word []))) *ᵥ v) (i, ()) =
        L.complexEmbedding (D.gramValue W i) := by
      rw [← Matrix.mulVec_mulVec]
      simp only [RecordDatum.gramValue, map_sum, map_mul, hunit]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton]
      refine Finset.sum_congr rfl fun b _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      · rw [← Matrix.map_apply (f := L.complexEmbedding), Matrix.map_mul, laws.map_adj]
      · refine Finset.sum_congr rfl fun t _ => ?_
        change ιᴴ b t * (1 : Matrix Unit Unit ℂ) () () * frameUnit t = ιᴴ b t * frameUnit t
        rw [Matrix.one_apply_eq, mul_one]
    rw [← e2, ← key, e1]
  rcases hG with hG0 | ⟨c, hc, hmem⟩
  · left
    rw [hgram]
    funext i
    simp [hwst, hG0, Matrix.mulVec, dotProduct]
  · right
    refine ⟨wst, ?_, hgram⟩
    have ser := Rp.currentCodeMapBank_series (by convert Lp.shapeChart_iso (.prod .ref (.word [])))
      (Lp.frameUnitCol_mem frameUnit unitF) hmem
    have drop := bank_tensorEmpty_target ser
    have bm := Lp.bankMem_toEmptyBlock drop
    have bm' := lineBankMem_smul Lp.placement c⁻¹ (inv_ne_zero hc) bm
    refine (congrArg (lineBankMem D sortP T Lp.placement _ _) ?_).mp bm'
    ext i ⟨⟩
    refine (rfl : _ = c⁻¹ * ((c • G * (Matrix.of fun tu _ => frameUnit tu.1 :
      Matrix (Shape.Idx T D.letterDim (.prod .ref (.word []))) Unit ℂ) :
        Matrix (Shape.Idx T D.letterDim (.prod .ref (.word []))) Unit ℂ)
      ((Equiv.prodPUnit T).symm (Lp.emptyEquiv i)) ())).trans ?_
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    simp only [Matrix.mul_apply, Matrix.of_apply, slotStateCol, hwst, hv, Matrix.mulVec, dotProduct]
    rfl

end RootPieces

end LinePlacement

/-! ## At the placement of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim) (laws : D.Laws)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (hunit : ∀ r, L.complexEmbedding (D.unit r) = (R.ιᴴ *ᵥ F.frameUnit sort) r)
  (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = F.compMulOf sort R.ι r (r₁, r₂))
  (P : ∀ a : Fin D.letters, F.Carrier (Fin (D.letterDim a)))
  (hpass : ∀ (w : List (Fin D.letters)) y'' r r' y,
    L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) (r', y)) =
      F.compPass (wordCarrier D F P w) sort R.ι (y'', r) (r', y))
  (ρ : ∀ a : Fin D.letters, F.Pt → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (hreader : ∀ (a : Fin D.letters) (i : Fin (D.readerCount a)) (k' : D.Reg) (y' : WordIdx D.letterDim [a])
    (k : D.Reg) (y : WordIdx D.letterDim [a]), L.complexEmbedding (D.wordReader a i (k', y') (k, y)) =
      legProdS (M := Matrix (D.Reg × WordIdx D.letterDim [a]) (D.Reg × WordIdx D.letterDim [a]) ℂ)
        (fun s j => mergedLineRd D (R.toMergedFrame full) slotOf a (ρ a) s j) (D.readerSys a).w
        ((D.readerSys a).legs i) (k', y') (k, y))
  (hslotSort : ∀ (s : D.sorts) (i : Fin (D.slots s)), sort (slotOf (D.globalSlot ⟨s, i⟩)) = s)
  (hact : SlotActionTie D F R slotOf)
  (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))
  (adj : Rp.AdjointClosed)
  (hP : ∀ a s, (P a).pass s ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.letterWord a)))
    (Fin.append (shores (S.letterWord a)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.letterWord a)))
    (Fin.append (currents (S.letterWord a)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.letterChart a)) (orderedProductChart (S.letterChart a) (S.codeChart s)))
  (hδ : ∀ (a : Fin D.letters) (t : Fin (D.readerSys a).w.length),
    (fun (cy : F.X ((D.readerSys a).w.get t) × Fin (D.letterDim a)) y => ρ a ⟨(D.readerSys a).w.get t, cy.1⟩ cy.2 y) ∈
    Rp.currentCodeMapBank (shores (S.letterWord a))
      (Fin.append (shores (S.codeWord ((D.readerSys a).w.get t))) (shores (S.letterWord a)))
      (currents (S.letterWord a))
      (Fin.append (currents (S.codeWord ((D.readerSys a).w.get t))) (currents (S.letterWord a))) (S.letterChart a)
      (orderedProductChart (S.codeChart ((D.readerSys a).w.get t)) (S.letterChart a)))
  (hcoupon : ∀ k : Fin D.signature.coupons, S.ShapeMem sort (.word (D.signature.input k))
    (.word (D.signature.output k)) ((D.signatureMat k).map L.complexEmbedding))

namespace SlotPlacementData

include hunit hmul hpass hreader hslotSort hact mul cross unitC adj hP hδ hcoupon in
/-- **The realized pieces of the record terms at the placement of a code family**: the compressed COPY product, the
slot exchanges of the slot action, the passages of the codes through the words, the literal slot readers and the
coupons. -/
theorem root_pieces : (S.toLine sort).RootPieces R.ι laws where
  mul := (S.realized_mul sort R mul cross).congr sort S R (mulMat_emb sort R hmul).symm
  twist g := by
    obtain ⟨g', -, hα⟩ := hact g
    refine ⟨R.α g', S.realized_exchange sort R cross g', ?_⟩
    rw [mulMat_emb sort R hmul]
    exact resUnit_emb sort R laws hunit hmul g g' hα
  pass w := S.realized_passage sort R P hP laws hpass w
  passInv w := S.realized_passageInv sort R P hP laws hpass adj w
  reader a i := by
    refine (LinePlacement.realized_legProdS (S.toLine sort) R.ι a
      (fun s j => mergedLineRd D (R.toMergedFrame full) slotOf a (ρ a) s j) (D.readerSys a).w
      ((D.readerSys a).legs i) fun t => S.realized_readerAt sort R mul cross unitC _ a (ρ a) (hδ a t) _
        (hslotSort _ _) _ fun _ _ _ _ => rfl).congr (S.toLine sort) R.ι ?_
    ext ⟨k', y'⟩ ⟨k, y⟩
    exact (hreader a i k' y' k y).symm
  coupon k := hcoupon k

include hunit hmul hpass hreader hslotSort hact mul cross unitC adj hP hδ hcoupon in
/-- **Every record term at fixed labels is realized** with no leg at the placement. -/
theorem realized_termX : ∀ {u v : List (Fin D.letters)} (e : Expr D.signature u v)
    (ℓ : Expr.Labels D.Perms D.readerCount e),
    S.Realized sort R (.prod .ref (.word u)) (.prod .ref (.word v)) ((D.termX laws e ℓ).map L.complexEmbedding) :=
  fun e ℓ => (S.root_pieces sort R laws full slotOf hunit hmul P hpass ρ hreader hslotSort hact mul cross unitC adj hP
    hδ hcoupon).realized_termX R.iso adj e ℓ

variable (w₀ : F.Tup sort → ℂ)
  (state : (Matrix.of fun t (_ : Unit) => w₀ t : Matrix (F.Tup sort) Unit ℂ) ∈ Rp.currentCodeMapBank
    (shores (.empty : Word (Letter Rp))) (shores (S.frameWord sort)) (currents (.empty : Word (Letter Rp)))
    (currents (S.frameWord sort)) (emptyChart qP) (S.frameChart sort))
  (hroot : ∀ i, L.complexEmbedding (D.root i) = (R.ιᴴ *ᵥ w₀) i)

include hmul hroot in
/-- The complex image of the record's left multiplication by the root is the compressed left
multiplication by `ιᴴ w₀`. -/
theorem leftMul_root_emb : (D.leftMul D.root).map L.complexEmbedding = compLeftMul sort R (R.ιᴴ *ᵥ w₀) := by
  ext i b
  simp only [Matrix.map_apply, RecordDatum.leftMul, compLeftMul, Matrix.of_apply, map_sum, map_mul, hmul, hroot,
    F.compMul_eq_compMulOf sort R.ι]

include hmul hpass mul cross adj hP state hroot in
/-- **The root inserted on the reference between two words is realized.** -/
theorem realized_rootBetween (l r : List (Fin D.letters)) :
    S.Realized sort R (.prod .ref (.word (l ++ r))) (.prod .ref (.word (l ++ r)))
      ((D.rootBetween laws l r).map L.complexEmbedding) :=
  (S.toLine sort).realized_rootBetween laws R.iso adj (S.realized_passage sort R P hP laws hpass l)
    (S.realized_passageInv sort R P hP laws hpass adj l)
    ((S.realized_leftMul sort R mul cross w₀ state).congr sort S R (leftMul_root_emb sort R hmul w₀ hroot).symm) r

include hunit hmul hpass hreader hslotSort hact mul cross unitC adj hP hδ hcoupon state hroot in
/-- **Every composite of record terms and root insertions is realized** with no leg at the placement. -/
theorem realized_rootTerm {u v : List (Fin D.letters)}
    {X : Matrix (D.Reg × WordIdx D.letterDim v) (D.Reg × WordIdx D.letterDim u) L.K} (hX : D.RootTermR laws X) :
    S.Realized sort R (.prod .ref (.word u)) (.prod .ref (.word v)) (X.map L.complexEmbedding) :=
  (S.root_pieces sort R laws full slotOf hunit hmul P hpass ρ hreader hslotSort hact mul cross unitC adj hP hδ
    hcoupon).realized_rootTerm R.iso adj
    ((S.realized_leftMul sort R mul cross w₀ state).congr sort S R (leftMul_root_emb sort R hmul w₀ hroot).symm) hX

include unitC in
/-- The frame unit beside the empty word is a member. -/
theorem frameUnitCol_mem : (Matrix.of fun (_ : F.Tup sort × Unit) (_ : Unit) => (1 : ℂ)) ∈ Rp.currentCodeMapBank
    (shores (.empty : Word (Letter Rp))) (shores (S.shapeWord sort (.prod .ref (.word []))))
    (currents (.empty : Word (Letter Rp))) (currents (S.shapeWord sort (.prod .ref (.word []))))
    (emptyChart qP) (S.shapeChart sort (.prod .ref (.word []))) :=
  (S.toLine sort).frameUnitCol_mem (F.frameUnit sort)
    (palette_frameUnit (fun i => S.codeWord (sort i)) (fun i => S.codeChart (sort i)) (fun i => unitC (sort i)))

include hunit hmul hpass hreader hslotSort hact mul cross unitC adj hP hδ hcoupon state hroot in
/-- **The values at the unit of the squares of record terms with root insertions are actual** (Section 15):
read in `ℂ`, the value at the unit of `W^* W`, for every composite `W` of record terms and root insertions from the
unit, is zero or the compression of a frame state on the reference with the empty block that is a member. -/
theorem rootTerm_frameAct {w : List (Fin D.letters)}
    (W : Matrix (D.Reg × WordIdx D.letterDim w) (D.Reg × WordIdx D.letterDim []) L.K) (hW : D.RootTermR laws W) :
    (fun i => L.complexEmbedding (D.gramValue W i)) = 0 ∨
      frameAct (S.placement sort) R (fun i => L.complexEmbedding (D.gramValue W i)) :=
  (S.root_pieces sort R laws full slotOf hunit hmul P hpass ρ hreader hslotSort hact mul cross unitC adj hP hδ
    hcoupon).rootTerm_frameAct R.iso adj
    ((S.realized_leftMul sort R mul cross w₀ state).congr sort S R (leftMul_root_emb sort R hmul w₀ hroot).symm)
    (F.frameUnit sort) hunit
    (palette_frameUnit (fun i => S.codeWord (sort i)) (fun i => S.codeChart (sort i)) (fun i => unitC (sort i))) W hW

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
