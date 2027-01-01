module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastNative
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCellAct
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMembers
public import SymPlGH.Evaluation.Odd.Fine.PointBlock
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFullPassage
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The reading at the copied points of the cell (Section 15)

Section 15 (`p = z^R_j`, `l = z^L_i` the images of the copied points, `e := l p`; the host at
`e` is the cut opening of `C_0` over `eK⁺`), Lemma 15.17 (in its proof, the realisation `F_B(f)` of a map
at the last pair of slots), Lemma 15.16 (the structural maps lift to the transported objects and are
checked at the matching cut), Lemma 13.19 (the frame product: for a pattern with indicator `o : 1 → A`,
its multiplication is a central orthogonal projection even in the original algebra).

* `pairReads_smul`: a scalar multiple of a map read at the last two slots reads as the scalar multiple, for a scalar
  under which the bank is closed;
* `pairReads_centralUnit`: the central unit of a state of the last two slots placed on the frame reads, at the last two
  slots, as the right multiplication of their frame by the state;
* `frameMul_two_literal`, `frobeniusRightAction_frameMul_two`: on two slots whose crossing is the literal exchange the
  frame product is the COPY product of the pairs, and the right multiplication by a state is diagonal.

At the cell, `cellRead` reads a map of the words with projection letters at the last two slots through its transport
to the base words: composites, adjoints, tensor products and multiples of actual maps read as products, adjoints,
tensor rules and multiples (`cellRead_comp`, `cellRead_adjoint`, `cellRead_tensorHom`, `cellRead_smul_of_actual`). The
position `e = l p` of the cell reads as the indicator of the copied point pair `cellPt` (`cellRead_cellPos_eq`), so a
map after the left action of `e` vanishes off the columns over the pair (`cellRead_lact_rSupp`), and the block over the
pair of a map after the right action of `e` is the block of the map times `uᴴ u` (`pointBlock_cellRead_ract`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair (lact ract lact_natural ract_natural)
open scoped Kronecker

/-! ### Scalars and central units read at the last two slots -/

section Reading

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

/-- **The reading of a central unit given by a state of the last two slots** (Lemma 15.17, Section 13): when the
right multiplication of the frame by the placed state is a member and the compressed element is central with equal
left and right multiplications, the central unit of its corner image reads at the last two slots as the right
multiplication of the frame of the last two slots by the state. -/
theorem pairReads_centralUnit (B : FrameBank (sort := sort) (Y := Y) P) (w : Matrix (F.Tup (lastTwo sort)) Unit ℂ)
    (mem : (frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix Unit Unit ℂ)) ∈
      B.mem .empty .empty)
    (central : ∀ A ∈ R.refAlg, frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w) * A =
      A * frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w))
    (hLR : frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w) =
      frobeniusRightAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w))
    (c : cornerAlg hV) (hc : ∀ a, c * a = a * c)
    (hcz : (c : Matrix (Fin r) (Fin r) ℂ) =
      Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w) * V) :
    PairReads R hV hp P pass B
      (InducedCategory.homMk (BimCat.centralUnit c hc) :
        @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty)
      (frobeniusRightAction (F.frameMul (lastTwo sort)) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  have hz : frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w) ∈ R.refAlg :=
    frobeniusLeftAction_intertwines _ _ R.specialDaggerFrobenius.assoc
  refine ⟨_, mem, pairOpened_frameRight sort w, ?_, _, OpenedCarrierData.isBimMat_left _ hz central, ?_,
    wordTransport_centralUnit R hV hp P pass c hc hz central hcz⟩
  · change frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix Unit Unit ℂ) *
        ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix Unit Unit ℂ)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, frameRight_regular, Matrix.mul_one]
  · change _ = R.ιᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ) * (frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ
        (1 : Matrix Unit Unit ℂ)) * (R.ι ⊗ₖ (1 : Matrix Unit Unit ℂ))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      compress_frameRight, hLR]
    rfl

section ReadLaws

variable {R hV hp P pass}
variable (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : lastTwo sort 0 ≠ lastTwo sort 1)
  (h_vv : V * Vᴴ = 1) {B : FrameBank (sort := sort) (Y := Y) P}

include hcard hA h_vv

/-- **The reading of a multiple of an actual map is the multiple of the reading** when the multiple is actual
(Lemma 15.17): the uniqueness of the reading uses only the openings, the regularity and the
compressions, not the bank. -/
theorem pairRead_smul_of_actual {u v : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) {c : ℂ}
    (hcφ : c • φ ∈ (pairOpenedAct R hV hp P pass B).actual) :
    pairRead R hV hp P pass B (c • φ) = c • pairRead R hV hp P pass B φ := by
  obtain ⟨M, -, hM, rM, g, hb, hgM, e⟩ := pairReads_pairRead hφ
  obtain ⟨M', -, hM', rM', g', hb', hgM', e'⟩ := pairReads_pairRead hcφ
  have et : wordTransport R hV hp P pass (c • φ).hom = c • wordTransport R hV hp P pass φ.hom := by
    change wordTransport R hV hp P pass (c • φ.hom) = _
    unfold wordTransport
    rw [CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul]
  have e2 := e'.symm.trans (et.trans ((congrArg (c • ·) e).trans (cmpHom_smul hb c).symm))
  have hcmp : FrameBank.cmp (R := R) M' = c • FrameBank.cmp (R := R) M := by
    rw [← hgM', cmpHom_injective h_vv hb' (isBimMat_smul hb c) e2, hgM]
    rfl
  have hQ : (F.regularProjectionOn sort ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * (M' - c • M) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, ← regular_cmp M' rM', ← regular_cmp M rM, hcmp]
    simp only [Matrix.mul_smul, Matrix.smul_mul, sub_self]
  exact sub_eq_zero.mp ((hM'.sub (PairOpened.smul c hM)).eq_zero_of_regular hcard hA hQ)

/-- The inverse left unitor reads as the adjoint of the left unitor matrix. -/
theorem pairRead_leftUnitor_inv (u : Word L) :
    pairRead R hV hp P pass B (@MonoidalCategoryStruct.leftUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _
        u).inv =
      ((1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        (CodeFamily.Carrier.leftUnitorMat (wordTy Y u) : Matrix (wordTy Y u) (wordTy Y (.tensor .empty u)) ℂ))ᴴ := by
  rw [← (ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint_leftUnitor,
    pairRead_adjoint hcard hA h_vv ((pairOpenedAct R hV hp P pass B).leftUnitor_mem _)]
  exact congrArg Matrix.conjTranspose (pairRead_leftUnitor hcard hA h_vv u)

/-- The inverse right unitor reads as the adjoint of the right unitor matrix. -/
theorem pairRead_rightUnitor_inv (u : Word L) :
    pairRead R hV hp P pass B (@MonoidalCategoryStruct.rightUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _
        u).inv =
      ((1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        (CodeFamily.Carrier.rightUnitorMat (wordTy Y u) : Matrix (wordTy Y u) (wordTy Y (.tensor u .empty)) ℂ))ᴴ := by
  rw [← (ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint_rightUnitor,
    pairRead_adjoint hcard hA h_vv ((pairOpenedAct R hV hp P pass B).rightUnitor_mem _)]
  exact congrArg Matrix.conjTranspose (pairRead_rightUnitor hcard hA h_vv u)

/-- The inverse associator reads as the reassociation of the carriers. -/
theorem pairRead_associator_inv (u v w : Word L) :
    pairRead R hV hp P pass B (@MonoidalCategoryStruct.associator (ReadWords.Words (letterRead R hV hp P pass)) _ _
        u v w).inv =
      ((1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        ((CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w))ᴴ :
          Matrix (wordTy Y (.tensor u (.tensor v w))) (wordTy Y (.tensor (.tensor u v) w)) ℂ))ᴴ := by
  rw [← (ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint_associator,
    pairRead_adjoint hcard hA h_vv ((pairOpenedAct R hV hp P pass B).associator_mem _ _ _)]
  exact congrArg Matrix.conjTranspose (pairRead_associator hcard hA h_vv u v w)

/-- **The left action of an actual closed arrow vanishing off the columns over a point vanishes off those columns**:
it reads through the right tensor rule, moved by the left unitor. -/
theorem pairRead_lact_rSupp {x₀ : F.Tup (lastTwo sort)}
    {q : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty}
    (hq : q ∈ (pairOpenedAct R hV hp P pass B).actual) (hqr : RSupp x₀ (pairRead R hV hp P pass B q)) (w : Word L) :
    RSupp x₀ (pairRead R hV hp P pass B
      (SymPlGH.Decision.Spaces.Pair.lact (K := ReadWords.Words (letterRead R hV hp P pass)) q w)) := by
  have hli : (@MonoidalCategoryStruct.leftUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _ w).inv ∈
      (pairOpenedAct R hV hp P pass B).actual := by
    have h := (pairOpenedAct R hV hp P pass B).adjoint_mem ((pairOpenedAct R hV hp P pass B).leftUnitor_mem w)
    rwa [(ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint_leftUnitor] at h
  have hwr := (pairOpenedAct R hV hp P pass B).whiskerRight_mem w hq
  have hl := (pairOpenedAct R hV hp P pass B).leftUnitor_mem w
  unfold SymPlGH.Decision.Spaces.Pair.lact
  rw [pairRead_comp hcard hA h_vv hli ((pairOpenedAct R hV hp P pass B).comp_mem hwr hl),
    pairRead_comp hcard hA h_vv hwr hl, pairRead_whiskerRight hcard hA h_vv hq,
    pairRead_leftUnitor_inv hcard hA h_vv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  exact RSupp.mul_one_kron (RSupp.mul_left _ (RSupp.rtensorMat hqr)) _

/-- **The block over a point of the right action of an actual closed arrow** whose read vanishes off the coordinates
over the point and has the block `1` there: the square `uᴴ u` of the block of the passage of the frame of the last
two slots past the word at the point. -/
theorem pointBlock_pairRead_ract {x₀ : F.Tup (lastTwo sort)}
    {q : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty}
    (hq : q ∈ (pairOpenedAct R hV hp P pass B).actual) (hql : LSupp x₀ (pairRead R hV hp P pass B q))
    (hqr : RSupp x₀ (pairRead R hV hp P pass B q)) (hqb : pointBlock x₀ (pairRead R hV hp P pass B q) = 1)
    (w : Word L) :
    pointBlock x₀ (pairRead R hV hp P pass B
        (SymPlGH.Decision.Spaces.Pair.ract (K := ReadWords.Words (letterRead R hV hp P pass)) q w)) =
      (passageBlock (F.framePassage (wordCar P w) (lastTwo sort)) x₀ x₀)ᴴ *
        passageBlock (F.framePassage (wordCar P w) (lastTwo sort)) x₀ x₀ := by
  have hri : (@MonoidalCategoryStruct.rightUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _ w).inv ∈
      (pairOpenedAct R hV hp P pass B).actual := by
    have h := (pairOpenedAct R hV hp P pass B).adjoint_mem ((pairOpenedAct R hV hp P pass B).rightUnitor_mem w)
    rwa [(ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint_rightUnitor] at h
  have hwl := (pairOpenedAct R hV hp P pass B).whiskerLeft_mem w hq
  have hr := (pairOpenedAct R hV hp P pass B).rightUnitor_mem w
  unfold SymPlGH.Decision.Spaces.Pair.ract
  rw [pairRead_comp hcard hA h_vv hri ((pairOpenedAct R hV hp P pass B).comp_mem hwl hr),
    pairRead_comp hcard hA h_vv hwl hr, pairRead_rightUnitor hcard hA h_vv, pairRead_whiskerLeft hcard hA h_vv hq,
    pairRead_rightUnitor_inv hcard hA h_vv]
  exact pointBlock_rightUnitor_ltensorMat _ hql hqr hqb

end ReadLaws

end Reading

/-! ### The frame of two slots with the literal exchange -/

section TwoSlots

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (sort : Fin 2 → σ)

/-- **On two slots whose crossing is the literal exchange the frame product is the COPY product of the pairs**
(Section 13: the second factor passes the first by the crossing and the slots multiply by their COPY products). -/
theorem frameMul_two_literal
    (hlit : ∀ e i, passageBlock (F.cross (sort 1) (sort 0)) e i = if e = i then 1 else 0)
    (z x y : F.Tup sort) :
    F.frameMul sort z (x, y) = if x = z ∧ y = z then 1 else 0 := by
  have hz : ∀ a b : F.Tup sort, a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := fun a b =>
    ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ => funext fun i => by fin_cases i <;> assumption⟩
  rw [frameMul_succ]
  have hhead : ∀ (a c : F.Tup (fun i : Fin 1 => sort i.succ)) (p q : F.X (sort 0)),
      F.headCross sort a c p q = if a 0 = c 0 ∧ p = q then 1 else 0 := by
    intro a c p q
    unfold headCross Opened.cableBlocks
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one]
    change passageBlock (F.cross (sort 1) (sort 0)) (a 0) (c 0) p q = _
    rw [hlit]
    by_cases hac : a 0 = c 0
    · by_cases hpq : p = q
      · subst hpq
        simp [hac, Matrix.one_apply_eq]
      · simp [hac, hpq, Matrix.one_apply_ne hpq]
    · simp [hac]
  have htail : ∀ (z' a y' : F.Tup (fun i : Fin 1 => sort i.succ)),
      F.frameMul (fun i : Fin 1 => sort i.succ) z' (a, y') = if a 0 = z' 0 ∧ y' 0 = z' 0 then 1 else 0 := by
    intro z' a y'
    rw [frameMul_succ]
    by_cases ha : a 0 = z' 0
    · simp only [ha, true_and, ite_true]
      rw [Fintype.sum_eq_single (fun i => Fin.elim0 i)]
      · unfold headCross Opened.cableBlocks
        rw [List.ofFn_zero, List.prod_nil, frameMul_zero, mul_one, Matrix.one_apply]
        by_cases hy : y' 0 = z' 0
        · simp [hy]
        · have hy' : ¬ z' 0 = y' 0 := fun h => hy h.symm
          simp [hy, hy']
      · intro b hb
        exact absurd (funext fun i => Fin.elim0 i) hb
    · simp [ha]
  by_cases hx0 : x 0 = z 0
  · simp only [hx0, ite_true]
    simp only [hhead, htail]
    rw [Fintype.sum_eq_single (Fin.tail x)]
    · by_cases hy0 : z 0 = y 0
      · by_cases hx1 : x 1 = z 1
        · by_cases hy1 : y 1 = z 1
          · have hxz : x = z := (hz x z).2 ⟨hx0, hx1⟩
            have hyz : y = z := (hz y z).2 ⟨hy0.symm, hy1⟩
            simp [hxz, hyz, Fin.tail]
          · have hyz : ¬ y = z := fun h => hy1 (by rw [h])
            simp [hy0, Fin.tail, hx1, hy1, hyz]
        · have hxz : ¬ x = z := fun h => hx1 (by rw [h])
          simp [Fin.tail, hx1, hxz]
      · have hyz : ¬ y = z := fun h => hy0 (by rw [h])
        simp [hy0, hyz]
    · intro b hb
      have hb' : ¬ b 0 = (Fin.tail x) 0 := fun h => hb (funext fun i => by fin_cases i; exact h)
      simp [hb']
  · have hxz : ¬ (x = z ∧ y = z) := fun h => hx0 (by rw [h.1])
    simp [hx0, hxz]

/-- **On two slots with the literal exchange the right multiplication of the frame by a state is diagonal**. -/
theorem frobeniusRightAction_frameMul_two
    (hlit : ∀ e i, passageBlock (F.cross (sort 1) (sort 0)) e i = if e = i then 1 else 0)
    (w : Matrix (F.Tup sort) Unit ℂ) :
    frobeniusRightAction (F.frameMul sort) w = Matrix.diagonal fun τ => w τ () := by
  ext τ τ'
  rw [frobeniusRightAction_apply, Matrix.diagonal_apply]
  simp only [frameMul_two_literal sort hlit]
  rw [Fintype.sum_eq_single τ]
  · by_cases h : τ' = τ
    · subst h
      simp
    · have h' : ¬ τ = τ' := fun e => h e.symm
      simp [h, h']
  · intro b hb
    simp [hb]

/-- The product of two diagonal matrices tensored with the scalar `1` is the diagonal of the products. -/
theorem diagonal_kron_one_mul {X : Type} [Fintype X] [DecidableEq X] (a b : X → ℂ) :
    (Matrix.diagonal a ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (Matrix.diagonal b ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      Matrix.diagonal (fun x => a x * b x) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.diagonal_mul_diagonal, Matrix.mul_one]

end TwoSlots

/-! ### The copied point pair as a tuple of the last two slots -/

section Tuples

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

/-- **The indicator of a pair of points at two slots of the sorts `false`, `true`**: the product of the indicators of
the two points is the indicator of the tuple of the pair. -/
theorem pairTup_indicator {t : Fin 2 → Bool} (ht : t = ![false, true]) (τ : S.outer.Tup t)
    (xL : S.outer.X false) (xR : S.outer.X true) :
    (if (⟨t 1, τ 1⟩ : S.outer.Pt) = ⟨true, xR⟩ then (1 : ℂ) else 0) *
      (if (⟨t 0, τ 0⟩ : S.outer.Pt) = ⟨false, xL⟩ then (1 : ℂ) else 0) =
    if τ = pairTupEquivAt ht (xL, xR) then 1 else 0 := by
  subst ht
  have e1 : (⟨(![false, true] : Fin 2 → Bool) 1, τ 1⟩ : S.outer.Pt) = ⟨true, xR⟩ ↔ τ 1 = xR :=
    ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => Sigma.ext rfl (heq_of_eq h)⟩
  have e0 : (⟨(![false, true] : Fin 2 → Bool) 0, τ 0⟩ : S.outer.Pt) = ⟨false, xL⟩ ↔ τ 0 = xL :=
    ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => Sigma.ext rfl (heq_of_eq h)⟩
  have key : τ = pairTupEquivAt rfl (xL, xR) ↔ τ 0 = xL ∧ τ 1 = xR := by
    rw [← (pairTupEquiv S).apply_eq_iff_eq, pairTupEquiv_pairTupEquivAt]
    exact Prod.ext_iff
  by_cases hτ : τ = pairTupEquivAt rfl (xL, xR)
  · obtain ⟨h0, h1⟩ := key.1 hτ
    rw [ite_eq_left (e1.2 h1), ite_eq_left (e0.2 h0), ite_eq_left hτ, mul_one]
  · rw [ite_eq_right hτ]
    by_cases h1 : τ 1 = xR
    · have h0 : ¬ τ 0 = xL := fun h0 => hτ (key.2 ⟨h0, h1⟩)
      rw [ite_eq_right (fun h => h0 (e0.1 h)), mul_zero]
    · rw [ite_eq_right (fun h => h1 (e1.1 h)), zero_mul]

end Tuples

/-! ### The tensor product of transports to the base words -/

section ExtTensor

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} {L₀ : Type}
  {read₀ : L₀ → BimCat Fr} {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := Fr)))}
  {L : Type} {B : L → BimCat Fr} {β : L → Word L₀}

/-- **The transport to the base words of a tensor product of maps is the tensor product of the transports.** -/
theorem extHom_tensorHom (j : ∀ a, B a ⟶ Words.real read₀ (β a))
    {u v u' v' : ReadWords.Words (ReadWords.extRead act₀ B)} (f : u ⟶ v) (g : u' ⟶ v') :
    ReadWords.extHom j (f ⊗ₘ g) = ReadWords.extHom j f ⊗ₘ ReadWords.extHom j g := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u ⊗ₘ ReadWords.extJ j u') ≫
      (f.hom ⊗ₘ g.hom) ≫ (ReadWords.extJ j v ⊗ₘ ReadWords.extJ j v') =
    ((BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u) ≫ f.hom ≫ ReadWords.extJ j v) ⊗ₘ
      ((BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u') ≫ g.hom ≫ ReadWords.extJ j v')
  rw [SymPlGH.Tensor.Symmetry.adjoint_tensorHom', MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom]

/-- **The transport after the inverse left unitor** is the transport after the inverse left unitor of the base
word. -/
theorem extHom_leftUnitor_inv_comp (j : ∀ a, B a ⟶ Words.real read₀ (β a))
    {u w : ReadWords.Words (ReadWords.extRead act₀ B)} (g : 𝟙_ _ ⊗ u ⟶ w) :
    ReadWords.extHom j ((λ_ u).inv ≫ g) =
      (@MonoidalCategoryStruct.leftUnitor (ReadWords.Words read₀) _ _
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) u)).inv ≫
        ReadWords.extHom j g := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u) ≫
      ((λ_ (Words.real (ReadWords.extRead act₀ B) u)).inv ≫ g.hom) ≫ ReadWords.extJ j w =
    (λ_ (Words.real read₀ (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) u))).inv ≫
      (BimCat.bimMonoidalDagger (F := Fr)).adjoint (𝟙 _ ⊗ₘ ReadWords.extJ j u) ≫ g.hom ≫ ReadWords.extJ j w
  rw [SymPlGH.Tensor.Symmetry.adjoint_tensorHom', (BimCat.bimMonoidalDagger (F := Fr)).adjoint_id,
    MonoidalCategory.id_tensorHom]
  simp only [Category.assoc]
  rw [MonoidalCategory.leftUnitor_inv_naturality_assoc]

/-- **The transport after the inverse right unitor** is the transport after the inverse right unitor of the base
word. -/
theorem extHom_rightUnitor_inv_comp (j : ∀ a, B a ⟶ Words.real read₀ (β a))
    {u w : ReadWords.Words (ReadWords.extRead act₀ B)} (g : u ⊗ 𝟙_ _ ⟶ w) :
    ReadWords.extHom j ((ρ_ u).inv ≫ g) =
      (@MonoidalCategoryStruct.rightUnitor (ReadWords.Words read₀) _ _
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) u)).inv ≫
        ReadWords.extHom j g := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u) ≫
      ((ρ_ (Words.real (ReadWords.extRead act₀ B) u)).inv ≫ g.hom) ≫ ReadWords.extJ j w =
    (ρ_ (Words.real read₀ (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) u))).inv ≫
      (BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u ⊗ₘ 𝟙 _) ≫ g.hom ≫ ReadWords.extJ j w
  rw [SymPlGH.Tensor.Symmetry.adjoint_tensorHom', (BimCat.bimMonoidalDagger (F := Fr)).adjoint_id,
    MonoidalCategory.tensorHom_id]
  simp only [Category.assoc]
  rw [MonoidalCategory.rightUnitor_inv_naturality_assoc]

/-- **The transport after the associator** is the transport after the associator of the base words. -/
theorem extHom_associator_hom_comp (j : ∀ a, B a ⟶ Words.real read₀ (β a))
    {u v w x : ReadWords.Words (ReadWords.extRead act₀ B)} (g : u ⊗ (v ⊗ w) ⟶ x) :
    ReadWords.extHom j ((α_ u v w).hom ≫ g) =
      (@MonoidalCategoryStruct.associator (ReadWords.Words read₀) _ _
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) u)
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) v)
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) w)).hom ≫ ReadWords.extHom j g := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := Fr)).adjoint
      ((ReadWords.extJ j u ⊗ₘ ReadWords.extJ j v) ⊗ₘ ReadWords.extJ j w) ≫
      ((α_ (Words.real (ReadWords.extRead act₀ B) u) (Words.real (ReadWords.extRead act₀ B) v)
        (Words.real (ReadWords.extRead act₀ B) w)).hom ≫ g.hom) ≫ ReadWords.extJ j x =
    (α_ _ _ _).hom ≫ (BimCat.bimMonoidalDagger (F := Fr)).adjoint
      (ReadWords.extJ j u ⊗ₘ (ReadWords.extJ j v ⊗ₘ ReadWords.extJ j w)) ≫ g.hom ≫ ReadWords.extJ j x
  simp only [SymPlGH.Tensor.Symmetry.adjoint_tensorHom', Category.assoc]
  rw [MonoidalCategory.associator_naturality_assoc]

/-- **The transport after the inverse associator** is the transport after the inverse associator of the base
words. -/
theorem extHom_associator_inv_comp (j : ∀ a, B a ⟶ Words.real read₀ (β a))
    {u v w x : ReadWords.Words (ReadWords.extRead act₀ B)} (g : (u ⊗ v) ⊗ w ⟶ x) :
    ReadWords.extHom j ((α_ u v w).inv ≫ g) =
      (@MonoidalCategoryStruct.associator (ReadWords.Words read₀) _ _
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) u)
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) v)
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) w)).inv ≫ ReadWords.extHom j g := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := Fr)).adjoint
      (ReadWords.extJ j u ⊗ₘ (ReadWords.extJ j v ⊗ₘ ReadWords.extJ j w)) ≫
      ((α_ (Words.real (ReadWords.extRead act₀ B) u) (Words.real (ReadWords.extRead act₀ B) v)
        (Words.real (ReadWords.extRead act₀ B) w)).inv ≫ g.hom) ≫ ReadWords.extJ j x =
    (α_ _ _ _).inv ≫ (BimCat.bimMonoidalDagger (F := Fr)).adjoint
      ((ReadWords.extJ j u ⊗ₘ ReadWords.extJ j v) ⊗ₘ ReadWords.extJ j w) ≫ g.hom ≫ ReadWords.extJ j x
  simp only [SymPlGH.Tensor.Symmetry.adjoint_tensorHom', Category.assoc]
  rw [MonoidalCategory.associator_inv_naturality_assoc]

/-- **The transport after the left action of a closed arrow** is the transport after the left action of its
transport. -/
theorem extHom_lact_comp (j : ∀ a, B a ⟶ Words.real read₀ (β a))
    (p : 𝟙_ (ReadWords.Words (ReadWords.extRead act₀ B)) ⟶ 𝟙_ (ReadWords.Words (ReadWords.extRead act₀ B)))
    {u w : ReadWords.Words (ReadWords.extRead act₀ B)} (g : u ⟶ w) :
    ReadWords.extHom j (lact p u ≫ g) =
      lact (ReadWords.extHom j p : 𝟙_ (ReadWords.Words read₀) ⟶ 𝟙_ (ReadWords.Words read₀))
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) u) ≫ ReadWords.extHom j g := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u) ≫
      (lact p.hom (Words.real (ReadWords.extRead act₀ B) u) ≫ g.hom) ≫ ReadWords.extJ j w =
    lact ((BimCat.bimMonoidalDagger (F := Fr)).adjoint (𝟙 _) ≫ p.hom ≫ 𝟙 _)
        (Words.real read₀ (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) u)) ≫
      (BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u) ≫ g.hom ≫ ReadWords.extJ j w
  rw [(BimCat.bimMonoidalDagger (F := Fr)).adjoint_id, Category.id_comp, Category.comp_id,
    reassoc_of% (lact_natural p.hom ((BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u)))]
  simp only [Category.assoc]

/-- **The transport after the right action of a closed arrow** is the transport after the right action of its
transport. -/
theorem extHom_ract_comp (j : ∀ a, B a ⟶ Words.real read₀ (β a))
    (p : 𝟙_ (ReadWords.Words (ReadWords.extRead act₀ B)) ⟶ 𝟙_ (ReadWords.Words (ReadWords.extRead act₀ B)))
    {u w : ReadWords.Words (ReadWords.extRead act₀ B)} (g : u ⟶ w) :
    ReadWords.extHom j (ract p u ≫ g) =
      ract (ReadWords.extHom j p : 𝟙_ (ReadWords.Words read₀) ⟶ 𝟙_ (ReadWords.Words read₀))
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) u) ≫ ReadWords.extHom j g := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u) ≫
      (ract p.hom (Words.real (ReadWords.extRead act₀ B) u) ≫ g.hom) ≫ ReadWords.extJ j w =
    ract ((BimCat.bimMonoidalDagger (F := Fr)).adjoint (𝟙 _) ≫ p.hom ≫ 𝟙 _)
        (Words.real read₀ (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) u)) ≫
      (BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u) ≫ g.hom ≫ ReadWords.extJ j w
  rw [(BimCat.bimMonoidalDagger (F := Fr)).adjoint_id, Category.id_comp, Category.comp_id,
    reassoc_of% (ract_natural p.hom ((BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u)))]
  simp only [Category.assoc]

/-- The transport is linear. -/
theorem extHom_smul (j : ∀ a, B a ⟶ Words.real read₀ (β a)) {u w : ReadWords.Words (ReadWords.extRead act₀ B)}
    (c : ℂ) (f : u ⟶ w) : ReadWords.extHom j (c • f) = c • ReadWords.extHom j f := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u) ≫ (c • f.hom) ≫ ReadWords.extJ j w =
    c • ((BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u) ≫ f.hom ≫ ReadWords.extJ j w)
  rw [Linear.smul_comp, Linear.comp_smul]

end ExtTensor

/-! ### The reading at the cell -/

section Cell

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors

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

open scoped RNatCell.Notation.Rng Notation.EW_2 RNatCell.Notation.EActC RNatCell.Notation.EDagC RNatCell.Notation.BB_3

/-- **The reading at the cell of a map of the words with projection letters** (Lemma 15.17 of the base change): the
reading at the last two slots of its transport to the base words. -/
noncomputable def cellRead {u w : EW} (g : u ⟶ w) :=
  Fine.pairRead O.res hV hp _ _ (BB) (ReadWords.extHom (fun a => ((Rng) a).j) g)

open scoped RNatCell.Notation.CR_2

/-- **The reading at the cell takes composites of actual maps to products** (Lemma 15.17), for a unitary corner. -/
theorem cellRead_comp (h_vv : V * Vᴴ = 1) {u v w : EW} {g : u ⟶ v} {h : v ⟶ w} (hg : g ∈ (EActC).actual)
    (hh : h ∈ (EActC).actual) : (CR) (g ≫ h) = (CR) h * (CR) g := by
  unfold cellRead
  rw [ReadWords.extHom_comp (fun a => ((Rng) a).iso)]
  exact Fine.pairRead_comp (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv
    (ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hg)
    (ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hh)

/-- **The reading at the cell takes the adjoint of an actual map to the adjoint**, for a unitary corner. -/
theorem cellRead_adjoint (h_vv : V * Vᴴ = 1) {u w : EW} {g : u ⟶ w} (hg : g ∈ (EActC).actual) :
    (CR) ((EDagC).adjoint g) = ((CR) g)ᴴ := by
  unfold cellRead
  rw [← ReadWords.extHom_adjoint]
  exact Fine.pairRead_adjoint (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv
    (ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hg)

/-- **The reading at the cell of a tensor product of actual maps** (Lemmas 15.17 and 13.25, the tensor rule): the left
tensor rule through the passage of the frame of the last two slots past the base word of the first target, after the
right tensor rule. -/
theorem cellRead_tensorHom (h_vv : V * Vᴴ = 1) {u v u' v' : EW} {g : u ⟶ v} {h : u' ⟶ v'}
    (hg : g ∈ (EActC).actual) (hh : h ∈ (EActC).actual) :
    (CR) (g ⊗ₘ h) = ltensorMat ((S.outer).framePassage (wordCar (baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M))
        (shoreFine M xfer (rightFine M xfer))) (ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base)
          ReadWords.ProjLetter.base) v)) (Fine.lastTwo O.sort)) ((CR) h) *
      rtensorMat ((CR) g) (wordTy (baseY _ (shoreFine M xfer (rightFine M xfer)))
        (ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base) u')) := by
  have eg := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hg
  have eh := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hh
  unfold cellRead
  rw [extHom_tensorHom, MonoidalCategory.tensorHom_def]
  have hφ := (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
    finite).whiskerRight_mem (ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base) u') eg
  have hψ := (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
    finite).whiskerLeft_mem (ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base) v) eh
  erw [Fine.pairRead_comp (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hφ hψ]
  erw [Fine.pairRead_whiskerLeft (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv eh,
    Fine.pairRead_whiskerRight (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv eg]
  rfl

/-- **The crossings of the two outer codes of different sorts are the literal exchange** (for Lemma 15.17). -/
theorem outer_cross_block {b0 b1 : Bool} (h : b0 ≠ b1) (e i : S.outer.X b1) :
    passageBlock (S.outer.cross b1 b0) e i = if e = i then 1 else 0 := by
  cases b0 <;> cases b1
  · exact absurd rfl h
  · exact coordinateCodeExchange_block e i
  · exact coordinateCodeExchange_block e i
  · exact absurd rfl h

include l₀ hl₀ r₀ hr₀ in
/-- **The position of a copied point at the last slot reads at the cell as the indicator of the point at the second of
the last two slots** (Section 15: `p = z^R_j` the image of the copied point; Section 13: the multiplication by a
point indicator), for a unitary corner. -/
theorem cell_pairRead_posLast (h_vv : V * Vᴴ = 1) {s : Bool} {x : S.outer.X s} (flips : S.outer.PointFlips s x)
    (hs : O.sort (Fin.last (O.n + 1)) = s)
    (point : (Matrix.of fun (y : S.outer.X s) (_ : Unit) => if y = x then (1 : ℂ) else 0) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (outerCodeWord D period s))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (outerCodeWord D period s)) (SymPlGH.Record.Direct.emptyChart q) (outerCodeChart S.charts s)) :
    Fine.pairRead O.res hV hp _
        (Fine.passesCarrier_word O.res hV hp _
          (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR)) (BB)
        (InducedCategory.homMk (O.unitPos hV flips (Fin.last (O.n + 1))) :
          @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) =
      Matrix.diagonal (fun τ : S.outer.Tup (Fine.lastTwo O.sort) =>
        if (⟨Fine.lastTwo O.sort 1, τ 1⟩ : S.outer.Pt) = ⟨s, x⟩ then (1 : ℂ) else 0) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  subst hs
  have hw := outerSlotPoint_mem S xfer roots O.sort (Fin.last (O.n + 1)) x point
  have mem := frameRight_mem_bank
    (baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C positive
      conj keep roots) O.sort (outerFrame_mul S xfer roots O.sort) hw
  have central := O.position_central flips (Fin.last (O.n + 1))
  rw [Fine.compSlotImage_literal] at central
  have hLR := O.res.compSlotImage_central (S.outer.card_pt_of_full O.sort O.full) flips (Fin.last (O.n + 1))
  rw [Fine.compSlotImage_literal] at hLR
  have hcz : ((O.cornerPos hV x (Fin.last (O.n + 1)) : Fine.cornerAlg hV) : Matrix (Fin r) (Fin r) ℂ) =
      Vᴴ * frobeniusLeftAction (S.outer.compMulOf O.sort O.res.ι)
        (O.res.ιᴴ * (S.outer.slotColumn O.sort (Fin.last (O.n + 1)) (O.sort (Fin.last (O.n + 1)))).submatrix id
          (fun _ : Unit => x)) * V := by
    change Fine.cornerHom hV (O.position x (Fin.last (O.n + 1))) = _
    rw [Fine.cornerHom_apply]
    change Vᴴ * frobeniusLeftAction O.mul (S.outer.compSlotImage O.sort O.res ⟨O.sort (Fin.last (O.n + 1)), x⟩
      (Fin.last (O.n + 1))) * V = _
    rw [Fine.compSlotImage_literal]
  rw [slotColumn_last_eq_placeLast] at mem central hLR hcz
  have h := pairReads_centralUnit O.res hV hp _
    (Fine.passesCarrier_word O.res hV hp _
      (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR)) (BB) _ mem
    central hLR _ (O.cornerPos_central hV flips (Fin.last (O.n + 1))) hcz
  refine (Fine.pairRead_eq (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv h).trans ?_
  rw [frobeniusRightAction_frameMul_two _ (fun e i => outer_cross_block (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) e i)]
  rfl

include l₀ hl₀ r₀ hr₀ in
/-- **The position of a copied point at the slot before the last reads at the cell as the indicator of the point at
the first of the last two slots** (Section 15: `l = z^L_i`), for a unitary corner. -/
theorem cell_pairRead_posCastSucc (h_vv : V * Vᴴ = 1) {s : Bool} {x : S.outer.X s} (flips : S.outer.PointFlips s x)
    (hs : O.sort (Fin.castSucc (Fin.last O.n)) = s)
    (point : (Matrix.of fun (y : S.outer.X s) (_ : Unit) => if y = x then (1 : ℂ) else 0) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (outerCodeWord D period s))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (outerCodeWord D period s)) (SymPlGH.Record.Direct.emptyChart q) (outerCodeChart S.charts s)) :
    Fine.pairRead O.res hV hp _
        (Fine.passesCarrier_word O.res hV hp _
          (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR)) (BB)
        (InducedCategory.homMk (O.unitPos hV flips (Fin.castSucc (Fin.last O.n))) :
          @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) =
      Matrix.diagonal (fun τ : S.outer.Tup (Fine.lastTwo O.sort) =>
        if (⟨Fine.lastTwo O.sort 0, τ 0⟩ : S.outer.Pt) = ⟨s, x⟩ then (1 : ℂ) else 0) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  subst hs
  have hw := outerSlotPoint_mem S xfer roots O.sort (Fin.castSucc (Fin.last O.n)) x point
  have mem := frameRight_mem_bank
    (baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C positive
      conj keep roots) O.sort (outerFrame_mul S xfer roots O.sort) hw
  have central := O.position_central flips (Fin.castSucc (Fin.last O.n))
  rw [Fine.compSlotImage_literal] at central
  have hLR := O.res.compSlotImage_central (S.outer.card_pt_of_full O.sort O.full) flips (Fin.castSucc (Fin.last O.n))
  rw [Fine.compSlotImage_literal] at hLR
  have hcz : ((O.cornerPos hV x (Fin.castSucc (Fin.last O.n)) : Fine.cornerAlg hV) : Matrix (Fin r) (Fin r) ℂ) =
      Vᴴ * frobeniusLeftAction (S.outer.compMulOf O.sort O.res.ι)
        (O.res.ιᴴ * (S.outer.slotColumn O.sort (Fin.castSucc (Fin.last O.n))
          (O.sort (Fin.castSucc (Fin.last O.n)))).submatrix id (fun _ : Unit => x)) * V := by
    change Fine.cornerHom hV (O.position x (Fin.castSucc (Fin.last O.n))) = _
    rw [Fine.cornerHom_apply]
    change Vᴴ * frobeniusLeftAction O.mul (S.outer.compSlotImage O.sort O.res
      ⟨O.sort (Fin.castSucc (Fin.last O.n)), x⟩ (Fin.castSucc (Fin.last O.n))) * V = _
    rw [Fine.compSlotImage_literal]
  rw [slotColumn_castSucc_eq_placeLast] at mem central hLR hcz
  have h := pairReads_centralUnit O.res hV hp _
    (Fine.passesCarrier_word O.res hV hp _
      (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR)) (BB) _ mem
    central hLR _ (O.cornerPos_central hV flips (Fin.castSucc (Fin.last O.n))) hcz
  refine (Fine.pairRead_eq (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv h).trans ?_
  rw [frobeniusRightAction_frameMul_two _ (fun e i => outer_cross_block (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) e i)]
  rfl

include l₀ hl₀ r₀ hr₀ in
/-- **The position of the cell reads as the indicator of the copied point pair at the last two slots** (Section 15:
`e = l p` with `p = z^R_{r₀}` and `l = z^L_{l₀}` the images of the copied points), for a unitary corner. -/
theorem cellRead_cellPos (h_vv : V * Vᴴ = 1) :
    (CR) (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) =
      Matrix.diagonal (fun τ : S.outer.Tup (Fine.lastTwo O.sort) =>
        (if (⟨Fine.lastTwo O.sort 1, τ 1⟩ : S.outer.Pt) = ⟨true, S.charts.right.referenceClass⟩ then (1 : ℂ)
          else 0) *
        (if (⟨Fine.lastTwo O.sort 0, τ 0⟩ : S.outer.Pt) = ⟨false, S.charts.left.referenceClass⟩ then (1 : ℂ)
          else 0)) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  have e1 : ReadWords.extHom (fun a => ((Rng) a).j)
      (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) =
      (InducedCategory.homMk (M.leftPosS O hV l₀) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ≫
        (InducedCategory.homMk (M.rightPosS O hV r₀) :
          @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) := by
    apply InducedCategory.hom_ext
    change (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (𝟙 _) ≫
        (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).hom ≫
          𝟙 _ = M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀
    rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_id, cellPosE_hom, Category.id_comp]
    exact Category.comp_id _
  have aL : (InducedCategory.homMk (M.leftPosS O hV l₀) :
      @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
        pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual :=
    cellOpenedAct_posUnitCellL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  have aR : (InducedCategory.homMk (M.rightPosS O hV r₀) :
      @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
        pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual :=
    cellOpenedAct_posUnitCell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀
  have eR := cell_pairRead_posLast M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ h_vv M.flipsR (cell_sortR M O r₀ hr₀) (outerCode_pointRight xfer S.charts C finite roots)
  have eL := cell_pairRead_posCastSucc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ h_vv M.flipsL (cell_sortL M O l₀ hl₀) (outerCode_pointLeft xfer S.charts C finite roots)
  rw [← hr₀] at eR
  rw [← hl₀] at eL
  unfold cellRead
  rw [e1]
  refine (Fine.pairRead_comp (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv aL aR).trans ?_
  refine (congrArg₂ (· * ·) eR eL).trans ?_
  exact diagonal_kron_one_mul _ _

/-- The transport of the position of the cell to the base words is the product of the two slot positions. -/
theorem cell_extHom_cellPosE :
    ReadWords.extHom (fun a => ((Rng) a).j)
      (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) =
      (InducedCategory.homMk (M.leftPosS O hV l₀) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ≫
        (InducedCategory.homMk (M.rightPosS O hV r₀) :
          @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (𝟙 _) ≫
      (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).hom ≫
        𝟙 _ = M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀
  rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_id, cellPosE_hom, Category.id_comp]
  exact Category.comp_id _

/-- The transport of the position of the cell is actual. -/
theorem cell_extHom_cellPosE_actual :
    ReadWords.extHom (fun a => ((Rng) a).j)
      (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual := by
  rw [cell_extHom_cellPosE]
  exact (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).comp_mem
    (cellOpenedAct_posUnitCellL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀)
    (cellOpenedAct_posUnitCell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀)

/-- **The copied point pair of the cell** (Section 15): the reference classes of the left and the right chart at the
last two slots. -/
noncomputable def cellPt : S.outer.Tup (Fine.lastTwo O.sort) :=
  pairTupEquivAt (S := S) (cell_lastTwo M O l₀ hl₀ r₀ hr₀)
    (S.charts.left.referenceClass, S.charts.right.referenceClass)

/-- **The position of the cell reads as the indicator of the copied point pair** (Section 15). -/
theorem cellRead_cellPos_eq (h_vv : V * Vᴴ = 1) :
    (CR) (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) =
      pointProj (cellPt M O l₀ hl₀ r₀ hr₀) Unit := by
  refine (cellRead_cellPos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv).trans ?_
  exact congrArg (fun d => Matrix.diagonal d ⊗ₖ (1 : Matrix Unit Unit ℂ))
    (funext fun τ => pairTup_indicator S (cell_lastTwo M O l₀ hl₀ r₀ hr₀) τ _ _)

/-- **The reading at the cell of an actual multiple of an actual map** is the multiple of the reading. -/
theorem cellRead_smul_of_actual (h_vv : V * Vᴴ = 1) {u w : EW} {g : u ⟶ w} (hg : g ∈ (EActC).actual) {c : ℂ}
    (hcg : c • g ∈ (EActC).actual) : (CR) (c • g) = c • (CR) g := by
  unfold cellRead
  rw [extHom_smul]
  refine pairRead_smul_of_actual (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv
    (ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hg) ?_
  rw [← extHom_smul]
  exact ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hcg

/-- The position of the cell reads as a matrix vanishing off the columns over the copied point pair. -/
theorem cellRead_cellPos_rSupp (h_vv : V * Vᴴ = 1) :
    RSupp (cellPt M O l₀ hl₀ r₀ hr₀)
      ((CR) (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)) := by
  rw [cellRead_cellPos_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv]
  exact rSupp_pointProj

/-- **The reading at the cell of a map after the left action of a closed arrow reading off the columns over the copied
point pair vanishes off those columns** (Section 15: the maps cut by `e` live over the copied points). -/
theorem cellRead_lact_rSupp (h_vv : V * Vᴴ = 1) (p : 𝟙_ (EW) ⟶ 𝟙_ (EW))
    (hpa : ReadWords.extHom (fun a => ((Rng) a).j) p ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual)
    (hpr : RSupp (cellPt M O l₀ hl₀ r₀ hr₀) ((CR) p)) {u w : EW} {g : u ⟶ w} (hg : g ∈ (EActC).actual) :
    RSupp (cellPt M O l₀ hl₀ r₀ hr₀) ((CR) (SymPlGH.Decision.Spaces.Pair.lact p u ≫ g)) := by
  have hg' := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hg
  have hli : (@MonoidalCategoryStruct.leftUnitor (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M)
      (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ _
      (ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base) u)).inv ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual := by
    have h := (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
      finite).adjoint_mem ((cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
        finite).leftUnitor_mem (ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base) u))
    rwa [(ReadWords.dagger _ BimCat.bimMonoidalDagger).adjoint_leftUnitor] at h
  have hl := (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).comp_mem
    hli ((cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).comp_mem
      ((cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).whiskerRight_mem
        _ hpa)
      ((cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).leftUnitor_mem
        _))
  unfold cellRead at hpr ⊢
  rw [extHom_lact_comp]
  erw [Fine.pairRead_comp (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hl hg']
  exact RSupp.mul_left _ (pairRead_lact_rSupp (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hpa
    hpr _)

/-- **The block over the copied point pair of a map after the right action of a closed arrow** reading as the point
indicator: the block of the map times `uᴴ u`, `u` the block at the copied point pair of the passage of the frame of
the last two slots past the base word. -/
theorem pointBlock_cellRead_ract (h_vv : V * Vᴴ = 1) (p : 𝟙_ (EW) ⟶ 𝟙_ (EW))
    (hpa : ReadWords.extHom (fun a => ((Rng) a).j) p ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual)
    (hpe : (CR) p = pointProj (cellPt M O l₀ hl₀ r₀ hr₀) Unit) {u w : EW} {g : u ⟶ w} (hg : g ∈ (EActC).actual)
    (hgr : RowCut (cellPt M O l₀ hl₀ r₀ hr₀) ((CR) g)) :
    pointBlock (cellPt M O l₀ hl₀ r₀ hr₀) ((CR) (SymPlGH.Decision.Spaces.Pair.ract p u ≫ g)) =
      pointBlock (cellPt M O l₀ hl₀ r₀ hr₀) ((CR) g) *
        ((passageBlock ((S.outer).framePassage (wordCar (baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M))
            (shoreFine M xfer (rightFine M xfer))) (ReadWords.baseWord (Sum.elim (fun a =>
              ((Rng) a).base) ReadWords.ProjLetter.base) u)) (Fine.lastTwo O.sort))
              (cellPt M O l₀ hl₀ r₀ hr₀) (cellPt M O l₀ hl₀ r₀ hr₀))ᴴ *
          passageBlock ((S.outer).framePassage (wordCar (baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M))
            (shoreFine M xfer (rightFine M xfer))) (ReadWords.baseWord (Sum.elim (fun a =>
              ((Rng) a).base) ReadWords.ProjLetter.base) u)) (Fine.lastTwo O.sort))
              (cellPt M O l₀ hl₀ r₀ hr₀) (cellPt M O l₀ hl₀ r₀ hr₀)) := by
  have hg' := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hg
  have hri : (@MonoidalCategoryStruct.rightUnitor (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M)
    (mirrorRv M) (rightFine M xfer) O hV hp pDL
        pAR pL1 pLv pAL pR1 pRv pDR)) _ _
      (ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base) u)).inv ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual := by
    have h := (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
      finite).adjoint_mem ((cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
        finite).rightUnitor_mem (ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base) u))
    rwa [(ReadWords.dagger _ BimCat.bimMonoidalDagger).adjoint_rightUnitor] at h
  have hract := (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
    finite).comp_mem hri ((cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
      finite).comp_mem ((cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
        finite).whiskerLeft_mem _ hpa)
      ((cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).rightUnitor_mem
        _))
  unfold cellRead at hpe hgr ⊢
  have hql : LSupp (cellPt M O l₀ hl₀ r₀ hr₀)
      (Fine.pairRead O.res hV hp _ _ (BB) (ReadWords.extHom (fun a => ((Rng) a).j) p)) := by
    rw [hpe]
    exact lSupp_pointProj
  have hqr : RSupp (cellPt M O l₀ hl₀ r₀ hr₀)
      (Fine.pairRead O.res hV hp _ _ (BB) (ReadWords.extHom (fun a => ((Rng) a).j) p)) := by
    rw [hpe]
    exact rSupp_pointProj
  have hqb : pointBlock (cellPt M O l₀ hl₀ r₀ hr₀)
      (Fine.pairRead O.res hV hp _ _ (BB) (ReadWords.extHom (fun a => ((Rng) a).j) p)) = 1 := by
    rw [hpe]
    exact pointBlock_pointProj
  rw [extHom_ract_comp]
  erw [Fine.pairRead_comp (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hract hg']
  rw [pointBlock_mul_of_rowCut hgr]
  congr 1
  exact pointBlock_pairRead_ract (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hpa hql hqr hqb _

/-- The reading at the cell after the inverse left unitor is the reading of the transport after the inverse left
unitor of the base word. -/
theorem cellRead_leftUnitor_inv_comp {u w : EW} (g : 𝟙_ (EW) ⊗ u ⟶ w) :
    (CR) ((λ_ u).inv ≫ g) = Fine.pairRead O.res hV hp _ _ (BB)
      ((@MonoidalCategoryStruct.leftUnitor (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M)
        (rightFine M xfer) O hV hp pDL
        pAR pL1 pLv pAL pR1 pRv pDR)) _ _
        (ReadWords.baseWord (Sum.elim (fun a =>
          ((Rng) a).base) ReadWords.ProjLetter.base) u)).inv ≫ ReadWords.extHom (fun a => ((Rng) a).j) g) := by
  unfold cellRead
  rw [extHom_leftUnitor_inv_comp]

/-- The reading at the cell after the inverse right unitor. -/
theorem cellRead_rightUnitor_inv_comp {u w : EW} (g : u ⊗ 𝟙_ (EW) ⟶ w) :
    (CR) ((ρ_ u).inv ≫ g) = Fine.pairRead O.res hV hp _ _ (BB)
      ((@MonoidalCategoryStruct.rightUnitor (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M)
        (rightFine M xfer) O hV hp pDL
        pAR pL1 pLv pAL pR1 pRv pDR)) _ _
        (ReadWords.baseWord (Sum.elim (fun a =>
          ((Rng) a).base) ReadWords.ProjLetter.base) u)).inv ≫ ReadWords.extHom (fun a => ((Rng) a).j) g) := by
  unfold cellRead
  rw [extHom_rightUnitor_inv_comp]

/-- The reading at the cell after the associator. -/
theorem cellRead_associator_hom_comp {u v w x : EW} (g : u ⊗ (v ⊗ w) ⟶ x) :
    (CR) ((α_ u v w).hom ≫ g) = Fine.pairRead O.res hV hp _ _ (BB)
      ((@MonoidalCategoryStruct.associator (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M)
        (rightFine M xfer) O hV hp pDL
        pAR pL1 pLv pAL pR1 pRv pDR)) _ _
        (ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base) u) (ReadWords.baseWord
          (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base) v)
        (ReadWords.baseWord (Sum.elim (fun a =>
          ((Rng) a).base) ReadWords.ProjLetter.base) w)).hom ≫ ReadWords.extHom (fun a => ((Rng) a).j) g) := by
  unfold cellRead
  rw [extHom_associator_hom_comp]
  rfl

/-- The reading at the cell after the inverse associator. -/
theorem cellRead_associator_inv_comp {u v w x : EW} (g : (u ⊗ v) ⊗ w ⟶ x) :
    (CR) ((α_ u v w).inv ≫ g) = Fine.pairRead O.res hV hp _ _ (BB)
      ((@MonoidalCategoryStruct.associator (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M)
        (rightFine M xfer) O hV hp pDL
        pAR pL1 pLv pAL pR1 pRv pDR)) _ _
        (ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base) u) (ReadWords.baseWord
          (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base) v)
        (ReadWords.baseWord (Sum.elim (fun a =>
          ((Rng) a).base) ReadWords.ProjLetter.base) w)).inv ≫ ReadWords.extHom (fun a => ((Rng) a).j) g) := by
  unfold cellRead
  rw [extHom_associator_inv_comp]
  rfl

end Cell

end SymPlGH.Evaluation.Odd.Record
