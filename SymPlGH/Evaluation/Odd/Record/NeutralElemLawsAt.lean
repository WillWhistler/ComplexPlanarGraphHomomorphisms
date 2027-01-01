module

public import SymPlGH.Evaluation.Odd.Record.NeutralReceiverAt
public import SymPlGH.Evaluation.Odd.Record.ElemCombR
public import SymPlGH.Evaluation.Odd.Record.LeafFamilies
public import SymPlGH.Evaluation.Odd.Record.PlacedCycle
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTestsAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerJoinAt

/-!
# The element laws of the neutral comb at a member

Lemma 15.24 (the compressed neutral objects `C_I = D_I H_I D_I`; the corner of a node absorbs the corners of
its halves; the passage coefficients, the return to columns and the unit used in the recursion).

At a member `C` of the phase calculation over an abstract action, for a letter family `xs` whose members below the
frame count are the frames and a letter function `a` read at the member:

* `PhaseComp.lmulMor`, `PhaseComp.rmulMor`: the left and the right multiplication by an actual state as actual maps;
  `PhaseComp.lmulMor_tensor`, `PhaseComp.rmulMor_tensor`: for a tensor of actual states they are the tensors of the
  multiplications (the states are even, so no sign occurs); `PhaseComp.neutral_juxt`: **the corner projection of a
  tensor of actual states acts factorwise on chain composites**;
* `PhaseComp.frameFam`, `PhaseComp.frameFam_frame`, `PhaseComp.isOE_frameFam`: the letter family of the frames, zero
  beyond them, with its frame property;
* `PhaseComp.neutral_elemLawsR`: **the element laws of the neutral comb** (`PhaseComp.ElemLawsR` at the neutral
  representation, with no guard and the cut of the member at every letter), for static data whose letter actions,
  passage coefficients and corners are `nXs`, `nPi` and the unit states.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx SiteIdx siteParity sgn)
open RecordDatum
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

open VerShared (classAverageOp_of_length_le_one)
open VerShared (opCoords classAverageOp blockAverageOp clsL clsR)
open CombExt (pfx clsPfx clsPfx_refines)

/-! ## Multiplications by actual states -/

variable (C) in
/-- **The left multiplication by an actual state** as an actual map: `m ∘ (x ⊗ 1)`. -/
def lmulMor (U : List (Fin V.pieces)) (x : C.NMor [] U) : C.NMor U U :=
  (NMor.wordMul C U).comp (x.tensor (NMor.id C U))

variable (C) in
/-- **The right multiplication by an actual state** as an actual map: `m ∘ (1 ⊗ x)` on `U = U []`. -/
def rmulMor (U : List (Fin V.pieces)) (x : C.NMor [] U) : C.NMor U U :=
  NMor.castSrc C (List.append_nil U).symm ((NMor.wordMul C U).comp ((NMor.id C U).tensor x))

/-- The neutral left action of a neutral state is the unit reading of its left multiplication map.
-/
theorem nAct_eq_lmulMor (U : List (Fin V.pieces)) (x : C.NMor [] U) :
    nAct C U x.1 = atUnit (R.regAlgebra laws) (lmulMor C U x).1 := rfl

/-- The neutral right action of a neutral state is the unit reading of its right multiplication map.
-/
theorem nActR_eq_rmulMor (U : List (Fin V.pieces)) (x : C.NMor [] U) :
    nActR C U x.1 = atUnit (R.regAlgebra laws) (rmulMor C U x).1 := by
  rw [nActR_eq, rmul_id_eq_comp]
  rfl

/-- The left multiplication by an actual state in the fibre. -/
theorem ω_lmulMor_apply (U : List (Fin V.pieces)) (hU : C.LiveWord U) (x : C.NMor [] U)
    (i j : WordSiteIdx (pieceSites V.spin V.parity) U) :
    (lmulMor C U x).ω i j = ∑ a, VerificationData.mulVal U i a j * x.ω a () := by
  have hj : ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) [] U) j).2 = j := rfl
  rw [lmulMor, NMor.ω_comp, Matrix.mul_apply, sum_site_append, NMor.ω_wordMul_eq U hU, NMor.ω_tensor,
    NMor.ω_id U hU]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single j (fun a' _ ha' => by
      simp only [VerificationData.wordMulMat, siteKron, Matrix.of_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Equiv.apply_symm_apply, Matrix.one_apply, hj, ha', ite_false, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [VerificationData.wordMulMat, siteKron, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Equiv.apply_symm_apply, Matrix.one_apply, hj, ite_true, mul_one]

/-- The right multiplication by an actual state in the fibre. -/
theorem ω_rmulMor_apply (U : List (Fin V.pieces)) (hU : C.LiveWord U) (x : C.NMor [] U)
    (i j : WordSiteIdx (pieceSites V.spin V.parity) U) :
    (rmulMor C U x).ω i j = ∑ a, VerificationData.mulVal U i j a * x.ω a () := by
  rw [rmulMor, NMor.ω_castSrc, Matrix.submatrix_apply, _root_.id,
    cast_site_append_nil_symm (S := pieceSites V.spin V.parity) U _ j, NMor.ω_comp, Matrix.mul_apply,
    sum_site_append, NMor.ω_wordMul_eq U hU, NMor.ω_tensor, NMor.ω_id U hU]
  rw [Finset.sum_eq_single j (fun a' _ ha' => Finset.sum_eq_zero fun a _ => by
      simp only [VerificationData.wordMulMat, siteKron, Matrix.of_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Equiv.apply_symm_apply, Matrix.one_apply]
      rw [ite_eq_right ha', zero_mul, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [VerificationData.wordMulMat, siteKron, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Equiv.apply_symm_apply, Matrix.one_apply, ite_true, one_mul]

/-- On a nonzero entry of an actual state the coordinate is even. -/
theorem wordParity_of_state_ne {U : List (Fin V.pieces)} (x : C.NMor [] U)
    (a : WordSiteIdx (pieceSites V.spin V.parity) U) (h : x.ω a () ≠ 0) :
    Overlap.wordParity (pieceSites V.spin V.parity) a = 0 :=
  NMor.siteEven_ω x a () h

/-- The entries of a tensor of actual states. -/
theorem ω_tensor_state {P Q : List (Fin V.pieces)} (D : C.NMor [] P) (u : C.NMor [] Q)
    (a₁ : WordSiteIdx (pieceSites V.spin V.parity) P) (a₂ : WordSiteIdx (pieceSites V.spin V.parity) Q) :
    NMor.ω (U := []) (D.tensor u) ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) P Q).symm (a₁, a₂)) () =
      D.ω a₁ () * u.ω a₂ () := by
  show (D.tensor u).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) P Q).symm (a₁, a₂)) () = _
  rw [NMor.ω_tensor]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply]

/-- The left multiplication by a tensor of actual states in the fibre. -/
theorem ω_lmulMor_tensor_apply (P Q : List (Fin V.pieces)) (hPQ : C.LiveWord (P ++ Q)) (D : C.NMor [] P)
    (u : C.NMor [] Q) (i j : WordSiteIdx (pieceSites V.spin V.parity) (P ++ Q)) :
    (lmulMor C (P ++ Q) (D.tensor u)).ω i j = ∑ a₁, ∑ a₂, VerificationData.mulVal (P ++ Q) i
      ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) P Q).symm (a₁, a₂)) j * (D.ω a₁ () * u.ω a₂ ()) := by
  rw [ω_lmulMor_apply (P ++ Q) hPQ, sum_site_append]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact ω_tensor_state D u a₁ a₂

/-- The right multiplication by a tensor of actual states in the fibre. -/
theorem ω_rmulMor_tensor_apply (P Q : List (Fin V.pieces)) (hPQ : C.LiveWord (P ++ Q)) (D : C.NMor [] P)
    (u : C.NMor [] Q) (i j : WordSiteIdx (pieceSites V.spin V.parity) (P ++ Q)) :
    (rmulMor C (P ++ Q) (D.tensor u)).ω i j = ∑ a₁, ∑ a₂, VerificationData.mulVal (P ++ Q) i j
      ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) P Q).symm (a₁, a₂)) * (D.ω a₁ () * u.ω a₂ ()) := by
  rw [ω_rmulMor_apply (P ++ Q) hPQ, sum_site_append]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact ω_tensor_state D u a₁ a₂

/-- **The left multiplication by a tensor of actual states is the tensor of the left multiplications**, on words of
read pieces. -/
theorem lmulMor_tensor (P Q : List (Fin V.pieces)) (hP : C.LiveWord P) (hQ : C.LiveWord Q) (D : C.NMor [] P)
    (u : C.NMor [] Q) : lmulMor C (P ++ Q) (D.tensor u) = (lmulMor C P D).tensor (lmulMor C Q u) := by
  refine NMor.ω_injective ?_
  ext y x
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) P Q).symm.surjective y
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) P Q).symm.surjective x
  rw [ω_lmulMor_tensor_apply P Q (LiveWord.append hP hQ), NMor.ω_tensor (lmulMor C P D) (lmulMor C Q u)]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
    ω_lmulMor_apply P hP, ω_lmulMor_apply Q hQ, Finset.sum_mul_sum, VerificationData.mulVal_append]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  by_cases hu : u.ω a₂ () = 0
  · simp only [hu, mul_zero]
  · simp only [wordParity_of_state_ne u a₂ hu, zero_mul, sgn, ite_true, mul_one]
    ring

/-- **The right multiplication by a tensor of actual states is the tensor of the right multiplications**, on words of
read pieces. -/
theorem rmulMor_tensor (P Q : List (Fin V.pieces)) (hP : C.LiveWord P) (hQ : C.LiveWord Q) (D : C.NMor [] P)
    (u : C.NMor [] Q) : rmulMor C (P ++ Q) (D.tensor u) = (rmulMor C P D).tensor (rmulMor C Q u) := by
  refine NMor.ω_injective ?_
  ext y x
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) P Q).symm.surjective y
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) P Q).symm.surjective x
  rw [ω_rmulMor_tensor_apply P Q (LiveWord.append hP hQ), NMor.ω_tensor (rmulMor C P D) (rmulMor C Q u)]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
    ω_rmulMor_apply P hP, ω_rmulMor_apply Q hQ, Finset.sum_mul_sum, VerificationData.mulVal_append]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  by_cases hD : D.ω a₁ () = 0
  · simp only [hD, zero_mul, mul_zero]
  · simp only [wordParity_of_state_ne D a₁ hD, mul_zero, sgn, ite_true, mul_one]
    ring

/-- **A tensor of actual maps acts factorwise on chain composites** of a right-linear left column. -/
theorem atUnit_tensor_mul_nChain {P Q : List (Fin V.pieces)} (F₁ : C.NMor P P) (F₂ : C.NMor Q Q)
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw P)) (R.Reg × Unit) L.K} (hX₁ : R.RightLinVec laws X₁)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw Q)) (R.Reg × Unit) L.K) :
    atUnit (R.regAlgebra laws) (F₁.tensor F₂).1 * nChain A P Q X₁ X₂ =
      nChain A P Q (atUnit (R.regAlgebra laws) F₁.1 * X₁) (atUnit (R.regAlgebra laws) F₂.1 * X₂) := by
  have h₁ := C.actual_bimodule _ F₁.2
  have h₂ := C.actual_bimodule _ F₂.2
  rw [nChain_eq_atUnit, nChain_eq_atUnit, ← atUnit_ocomp']
  congr 1
  show ocomp laws (ocast R (A.nw_append P Q).symm (A.nw_append P Q).symm (otensor laws F₁.1 F₂.1))
    (ocast R rfl (A.nw_append P Q).symm (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.nw P))
      (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw Q)))) = _
  rw [ocomp_ocast_src_tgt, ocast_ocast, ocast_self, otensor_ocomp laws _ _ _ _ (olin_leftExtend_state hX₁) h₂.2.1,
    ocomp_leftExtend_state F₁.1 h₁.1, ocomp_leftExtend_state F₂.1 h₂.1]

/-- **The corner projection of a tensor of actual states acts factorwise on chain composites** (Section 15), on a
word of read pieces. -/
theorem neutral_juxt {P Q : List (Fin V.pieces)} (hPQ : C.LiveWord (P ++ Q)) (D : C.NMor [] P) (u : C.NMor [] Q)
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw P)) (R.Reg × Unit) L.K} (hX₁ : R.RightLinVec laws X₁)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw Q)) (R.Reg × Unit) L.K) :
    nAct C (P ++ Q) (D.tensor u).1 * nActR C (P ++ Q) (D.tensor u).1 * nChain A P Q X₁ X₂ =
      nChain A P Q (nAct C P D.1 * nActR C P D.1 * X₁) (nAct C Q u.1 * nActR C Q u.1 * X₂) := by
  have hP : C.LiveWord P := LiveWord.left hPQ
  have hQ : C.LiveWord Q := LiveWord.right hPQ
  rw [Matrix.mul_assoc, nActR_eq_rmulMor (P ++ Q) (D.tensor u), rmulMor_tensor P Q hP hQ,
    atUnit_tensor_mul_nChain _ _ hX₁, ← nActR_eq_rmulMor P D, ← nActR_eq_rmulMor Q u,
    nAct_eq_lmulMor (P ++ Q) (D.tensor u), lmulMor_tensor P Q hP hQ,
    atUnit_tensor_mul_nChain _ _ (rightLinVec_nActR_mul P D X₁ hX₁), ← nAct_eq_lmulMor P D, ← nAct_eq_lmulMor Q u,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-! ## The first letter, the projected tensors and the corners -/

/-- **The corner of the empty word is its identity.** -/
theorem cornerNil_eq_id {Cl : Type} [DecidableEq Cl] (cls : Fin ([] : List (Fin V.pieces)).length → Cl)
    (D : C.NMor [] []) (hD : D.ω = opCoords (V := V) [] (V.classAverageOp [] cls)) : D = NMor.id C [] := by
  apply NMor.ω_injective
  rw [hD, classAverageOp_of_length_le_one (V := V) (by simp), ← NMor.ω_unitWord_eq [] C.liveWord_nil]
  rfl

/-- **The tensor of the identity of the empty word with a state is the cut of the state by the member.** -/
theorem sTen_id_nil (hA : A.Laws) {b : Fin V.pieces} (x : A.St [b]) (hx : R.LeftLinear x) :
    A.sTen (NMor.id C []).1 x = ocut R C.comp x := by
  have e1 : (NMor.id C []).1 = ocut R C.comp (ocast R A.nw_nil.symm A.nw_nil.symm (oid laws [])) := by
    show ocut R C.comp (A.projWord []) = _
    rw [hA.projWord_nil]
  rw [e1]
  show ocast R _ (A.nw_append [] [b]).symm
    (otensor laws (ocut R C.comp (ocast R A.nw_nil.symm A.nw_nil.symm (oid laws []))) x) = _
  rw [otensor_ocut_left laws C.comp_central, ← ocut_ocast]
  refine congrArg (ocut R C.comp) (eq_of_heq ?_)
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_otensor A.nw_nil A.nw_nil A.nw_nil rfl (heq_ocast _ _ _) (heq_ocast A.nw_nil rfl x).symm).trans ?_
  rw [oid_nil_otensor laws _ (leftLinear_ocast _ _ hx)]
  exact heq_ocast _ _ _

/-- The identity of a word absorbs the cut of the columns by the member. -/
theorem id_ocomp_ocut_oid (U : List (Fin V.pieces)) :
    ocomp laws (NMor.id C U).1 (ocut R C.comp (oid laws (A.nw U))) = (NMor.id C U).1 := by
  have hi := C.actual_bimodule _ (NMor.id C U).2
  rw [ocomp_ocut_right laws C.comp_central _ _ hi.1 hi.2.1, ocomp_oid_right]
  show ocut R C.comp (ocut R C.comp (A.projWord U)) = ocut R C.comp (A.projWord U)
  rw [ocut_ocut (laws := laws), C.comp_idem]

/-- **The left multiplication by a state absorbs the column cut by the member.** -/
theorem nAct_mul_colCut (U : List (Fin V.pieces)) (z : A.St U) :
    nAct C U z * PhaseWire.colCut R C.comp (A.nw U) = nAct C U z := by
  have hi := C.actual_bimodule _ (NMor.id C U).2
  have e : PhaseWire.colCut R C.comp (A.nw U) = atUnit (R.regAlgebra laws) (ocut R C.comp (oid laws (A.nw U))) := by
    rw [atUnit_ocut, atUnit_oid', Matrix.mul_one]
  rw [e, nAct_eq, ← atUnit_ocomp', lmul_ocomp U z _ _ hi.2.1
    (leftLinear_ocut_central laws C.comp_central (leftLinear_oid laws _)), id_ocomp_ocut_oid]

/-- **The column cut by the member fixes the corner projections.** -/
theorem colCut_mul_cor (U : List (Fin V.pieces)) (x z : A.St U) :
    PhaseWire.colCut R C.comp (A.nw U) * (nAct C U x * nActR C U z) = nAct C U x * nActR C U z := by
  rw [← Matrix.mul_assoc, colCut_mul_nAct]

/-- **The first letter of a comb** (Section 15): the corner projection of the tensor of the corner
of the empty word with
a letter element is that of the letter element. -/
theorem nAct_leaf {b : Fin V.pieces} (hA : A.Laws) (D₀ : C.NMor [] []) (hD₀ : D₀ = NMor.id C []) (D : C.NMor [] [b])
    {x : A.St [b]} (hx : R.LeftLinear x) :
    nAct C [b] D.1 * nAct C [b] (A.sTen D₀.1 x) * nAct C [b] D.1 =
      nAct C [b] D.1 * nAct C [b] x * nAct C [b] D.1 := by
  subst hD₀
  rw [sTen_id_nil hA x hx, nAct_ocut, ← Matrix.mul_assoc (nAct C [b] D.1), nAct_mul_colCut]

/-- **The projected action of a projected tensor** (Section 15): `act (D (y ⊗ x) D) = D act (y ⊗ x) D`. -/
theorem nAct_projTen (hA : A.Laws) {K : List (Fin V.pieces)} {b : Fin V.pieces} (D : C.NMor [] (K ++ [b]))
    {x : A.St [b]} (hx : A.IsOE [b] x) {y : A.St K} (hy : A.IsOE K y) :
    nAct C (K ++ [b]) (C.projTen D.1 x y) =
      nAct C (K ++ [b]) D.1 * nAct C (K ++ [b]) (A.sTen y x) * nAct C (K ++ [b]) D.1 := by
  have hD := isOE_nmor hA D
  have hT := PhaseAction.isOE_sTen hA hy hx
  rw [projTen_apply, nAct_sMul_right hA _ D _ (isOE_sMul (C := C) hA _ hD hT) (PhaseWire.ocut_sMul _ _ _),
    nAct_sMul_left hA _ D _ hT]

/-- **The product absorbs the identity of the word on its right factor**, on a word of read pieces. -/
theorem sMul_id_right (hA : A.Laws) {U : List (Fin V.pieces)} (hU : C.LiveWord U) {x : A.St U} (hx : A.IsOE U x)
    (z : A.St U) : C.sMul U x (ocomp laws (NMor.id C U).1 z) = C.sMul U x z := by
  have e : z = ocast R A.nw_nil.symm rfl (stCol z) := by
    show z = ocast R A.nw_nil.symm rfl (ocast R A.nw_nil rfl z)
    rw [ocast_ocast, ocast_self]
  rw [e, ocomp_ocast_src, sMul_eq_lmul, sMul_eq_lmul, lmul_ocast, lmul_ocast, lmul_eq_split, lmul_eq_split,
    split_absorb_id hA U hU (olin_ocast _ _ hx.2.1) (leftLinear_ocast _ _ hx.1)]

/-- **A corner state is a corner element of itself**, on a word of read pieces. -/
theorem cornerEl_corner_self (hA : A.Laws) {U : List (Fin V.pieces)} (hU : C.LiveWord U) {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) : C.CornerEl U D.1 D.1 := by
  have h : C.sMul U D.1 D.1 = D.1 := congrArg Subtype.val (wordProd_corner_self hU cls hcls D hD)
  exact ⟨isOE_nmor hA D, by rw [h, h]⟩

/-- **The projected tensors are corner elements** (Section 15), on a word of read pieces. -/
theorem cornerEl_projTen (hA : A.Laws) {K : List (Fin V.pieces)} {b : Fin V.pieces} (hKb : C.LiveWord (K ++ [b]))
    (D : C.NMor [] (K ++ [b])) (hDD : C.sMul (K ++ [b]) D.1 D.1 = D.1) {x : A.St [b]} (hx : A.IsOE [b] x)
    {y : A.St K} (hy : A.IsOE K y) : C.CornerEl (K ++ [b]) D.1 (C.projTen D.1 x y) := by
  have hD := isOE_nmor hA D
  have hT := PhaseAction.isOE_sTen hA hy hx
  have hDi : ocomp laws (NMor.id C (K ++ [b])).1 D.1 = D.1 := id_ocomp_actual hA D.2
  have hZ := isOE_sMul (C := C) hA _ hD hT
  have hZi := id_ocomp_sMul (C := C) hA (K ++ [b]) D.1 (A.sTen y x)
  have hTi : ocomp laws (NMor.id C (K ++ [b])).1 (ocomp laws (NMor.id C (K ++ [b])).1 (A.sTen y x)) =
      ocomp laws (NMor.id C (K ++ [b])).1 (A.sTen y x) := by
    rw [ocomp_assoc, id_ocomp_actual hA (NMor.id C (K ++ [b])).2]
  have hDZ : C.sMul (K ++ [b]) D.1 (C.sMul (K ++ [b]) D.1 (A.sTen y x)) = C.sMul (K ++ [b]) D.1 (A.sTen y x) := by
    rw [← sMul_id_right hA hKb hD (A.sTen y x), ← sMul_assoc hA _ hD.2.1 hD.2.1 hDi hTi, hDD]
  refine ⟨isOE_sMul hA _ hZ hD, ?_⟩
  rw [projTen_apply, ← sMul_assoc hA _ hD.2.1 hZ.2.1 hDi hDi, hDZ, sMul_assoc hA _ hZ.2.1 hD.2.1 hZi hDi, hDD]

/-! ## The family of the frames -/

variable (A) in
/-- **The letter family of the frames**: the `k`-th frame of a letter below the frame count, zero beyond. -/
def frameFam (b : Fin V.pieces) (k : ℕ) : A.St [b] :=
  if h : k < nwFrameCount A b then A.frameAt b (nwFrameEnum A b ⟨k, h⟩) else 0

/-! ## The element laws of the neutral comb -/

/-- **The fibre image of the tensor of the corner of a prefix with the unit of the next letter** is the block average
of the extended prefix (Section 15). -/
theorem ω_tensor_unitWord_pfx {Cl : Type} [DecidableEq Cl] (a : ℕ → Fin V.pieces) (cl : ℕ → Cl)
    (hcl : ∀ i j, cl i = cl j → a i = a j) (k : ℕ) (hb : C.LiveWord [a (k + 1)]) (D : C.NMor [] (pfx a (k + 1)))
    (hD : D.ω = opCoords (pfx a (k + 1)) (V.classAverageOp (pfx a (k + 1)) (clsPfx cl a (k + 1)))) :
    (D.tensor (NMor.unitWord C [a (k + 1)])).ω = opCoords (pfx a (k + 1) ++ [a (k + 1)])
      (blockAverageOp (V := V) (pfx a (k + 1)) [a (k + 1)] (clsPfx cl a (k + 2))) := by
  have hD₁ : D.ω = opCoords (pfx a (k + 1))
      (V.classAverageOp (pfx a (k + 1)) (clsL (pfx a (k + 1)) [a (k + 1)] (clsPfx cl a (k + 2)))) := by
    rw [VerShared.clsL_clsPfx cl a (k + 1)]
    exact hD
  have hD₂ : (NMor.unitWord C [a (k + 1)]).ω = opCoords [a (k + 1)]
      (V.classAverageOp [a (k + 1)] (clsR (pfx a (k + 1)) [a (k + 1)] (clsPfx cl a (k + 2)))) := by
    rw [classAverageOp_of_length_le_one (V := V) (by simp), NMor.ω_unitWord_eq [a (k + 1)] hb]
  exact ω_tensor_corners (pfx a (k + 1)) [a (k + 1)] (clsPfx cl a (k + 2)) (clsPfx_refines cl a hcl (k + 2)) D
    (NMor.unitWord C [a (k + 1)]) hD₁ hD₂

/-- **The element laws of the neutral comb** (Lemma 15.24): over the neutral representation, with
no guard and the cut of the member at every letter, for static data whose letter actions are the left multiplications
of the letter family, whose passage coefficients are those of the family at the frames and whose corners of letters
are the unit states, the comb along a letter function read at the member satisfies the element laws, for a letter
family whose members below the frame count are the frames and whose members are open-end elements, and corner states
of the prefixes. The corner of the node is the tensor of the corner of the prefix with the unit of the letter.

It applies to the static data of the neutral combs (`PhaseComp.combStaticN` over the opened neutral representations
`nWire` and `nWireR`, with the letter actions `nXs (frameFam A)` and the passage coefficients `nPi (frameFam A)`):
there the hypotheses on the static data hold by definition, and those on the letter family by `frameFam_frame` and
`isOE_frameFam`. -/
theorem neutral_elemLawsR (hA : A.Laws) {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ}
    (St : ElemStaticR C (neutralRep C) (fun _ => True) Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl)
    (Dn : ∀ k, C.NMor [] (pfx a k)) (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (hXs : St.Xs = nXs C xs)
    (hPi : St.Pi = nPi C xs) (hcor : ∀ A' b, St.letCor A' b = (NMor.unitWord C [b]).1)
    (hcl : ∀ i j, cl i = cl j → a i = a j)
    (hD : ∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k)))
    (liveP : ∀ k, C.LiveWord (pfx a k)) (hxs : ∀ b k t, frameIdx A d b k = some t → xs b k = A.frameAt b t)
    (hxs_oe : ∀ b g, A.IsOE [b] (xs b g)) (hd : ∀ b, nwFrameCount A b ≤ d) :
    ElemLawsR (fun _ => True) (fun _ => C.comp) St a cl Dn xs where
  hcl := hcl
  hD := hD
  hA := hA
  hρ := neutralRep_laws hA
  liveP := liveP
  rch := fun _ => trivial
  split := fun k y g hy hyc X₁ X₂ hX₁ _ => by
    rw [hPi, hXs]
    exact nAct_sTen_chainOn_fin hA xs hxs (hd (a (k + 1))) (liveP (k + 2)) hy hyc g (hxs_oe _ g) hX₁ X₂
  receiver := fun k a' k'' k₀ X₁ X₂ hX₁ hX₂ => by
    rw [hPi]
    exact nPi_receiver hA xs hxs hxs_oe hd (liveP (k + 2)) a' k'' k₀ hX₁ hX₂
  letCorCut := fun k => colCut_mul_cor _ _ _
  corner := fun k a' k' k'' v hv hfix => by
    rw [hPi]
    exact nPi_corner hA xs hxs_oe (liveP k) (Dn k) a' k' k'' hv hfix
  juxt := fun k => ⟨(Dn (k + 1)).tensor (NMor.unitWord C [a (k + 1)]),
    ω_tensor_unitWord_pfx a cl hcl k (LiveWord.right (liveP (k + 2))) (Dn (k + 1)) (hD (k + 1)),
    fun X₁ X₂ hX₁ _ => by
      rw [hcor]
      exact neutral_juxt (liveP (k + 2)) (Dn (k + 1)) (NMor.unitWord C [a (k + 1)]) hX₁ X₂⟩
  proj := fun k g y hy => nAct_projTen hA (Dn (k + 1)) (hxs_oe (a k) g) hy
  leaf := fun g => by
    rw [hXs]
    exact nAct_leaf hA (Dn 0) (cornerNil_eq_id _ (Dn 0) (hD 0)) (Dn 1) (hxs_oe (a 0) g).1
  isOE_xs := hxs_oe
  corner_one := fun k _ => cornerEl_corner_self hA (liveP k) (clsPfx cl a k) (clsPfx_refines cl a hcl k) (Dn k) (hD k)
  cornerT := fun k g y hy _ => cornerEl_projTen hA (liveP (k + 1)) (Dn (k + 1))
    (congrArg Subtype.val (wordProd_corner_self (liveP (k + 1)) (clsPfx cl a (k + 1))
      (clsPfx_refines cl a hcl (k + 1)) (Dn (k + 1)) (hD (k + 1)))) (hxs_oe (a k) g) hy

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
