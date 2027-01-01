module

public import SymPlGH.Evaluation.Odd.Record.JointSelectorCentral
public import SymPlGH.Evaluation.Odd.Record.JointSelectorPass
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPositionNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodesFull
public import SymPlGH.Evaluation.Odd.Record.FrameCentralBlocks
public import SymPlGH.Evaluation.Odd.Record.HeadWeightColumns

/-!
# The joint selector of a marginal constant in the old controls (Lemma 15.17)

Lemma 15.17 (A).

When the controlled first marginal does not depend on the old junction (`F((b, p), z) = λ f(b, z)`, the old controls at
the units of the COPY codes, whose junction blocks sum to `1`), the map of the ordered word is
`M(z, (b, (u, v))) = c · M₀(z, b)`. Since the passages of a COPY code have column sums `1` (its unit passes),
`M` is natural for every carrier for which `M₀` is (`markedM_natural`). At the new codes realized in opened words:

* `markedSelector_central`: the joint selector of `M` is central;
* `markedSelector_pairPass`: it passes the carrier of each pair by left multiplication;
* `markedSelector_hpassG`: its block sum passes the pair passage, `c (G ⊗ 1) = (1 ⊗ G) c`,

for `M₀` natural for the half-passages and the outer passages of the comparison code and of the code of the centre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker

namespace JointSelector

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passage of a code with unit `1` through a carrier has column sums `1`**: `Σ_w B_(w u) = 1`. -/
theorem passBlock_colSum_of_unit (V : F.Carrier Y) (s : σ) (hη : ∀ x, (F.code s).η x () = 1)
    (u : (F.code s).H) : ∑ w, passageBlock (V.pass s) w u = 1 := by
  have h := MatrixPassNatural.adjoint (V.laws s).unit (unitCarrierPassage_unitary (X := Y)).2 (V.laws s).iso
  rw [matrixPassNatural_iff_block] at h
  have e := h () u
  have hu : passageBlock (unitCarrierPassage (H := Y)) () () = 1 := by
    ext a b
    simp [passageBlock, unitCarrierPassage, Matrix.submatrix_apply, Matrix.one_apply]
  have eU : ∀ f : Unit → Matrix Y Y ℂ, ∑ w : Unit, f w = f () := fun f => Fintype.sum_unique f
  rw [eU, hu] at e
  simp only [Matrix.conjTranspose_apply, hη, star_one, one_smul] at e
  exact e.symm

/-- **A map constant in two COPY legs is natural when its first leg is**: `M(z, (b, (u, v))) = c · M₀(z, b)`
intertwines the cabled passage of `J ⊗ (O ⊗ L)` with that of `Z` when `M₀` intertwines those of `J` and `Z` and the
units of `O`, `L` are `1`. -/
theorem markedM_natural (V : F.Carrier Y) (sL sO sJ sZ : σ) (M₀ : Matrix (F.code sZ).H (F.code sJ).H ℂ)
    (hM₀ : MatrixPassNatural (V.pass sJ) (V.pass sZ) M₀) (hηO : ∀ x, (F.code sO).η x () = 1)
    (hηL : ∀ x, (F.code sL).η x () = 1) (c : ℂ) :
    MatrixPassNatural (successiveCablePassage (V.pass sJ) (successiveCablePassage (V.pass sO) (V.pass sL)))
      (V.pass sZ) (Matrix.of fun (z : (F.code sZ).H) (y : (F.code sJ).H × ((F.code sO).H × (F.code sL).H)) =>
        c * M₀ z y.1) := by
  rw [matrixPassNatural_iff_block] at hM₀ ⊢
  rintro z' ⟨b, u, v⟩
  have hO := passBlock_colSum_of_unit V sO hηO u
  have hL := passBlock_colSum_of_unit V sL hηL v
  have lhs : ∑ z, (Matrix.of fun (z : (F.code sZ).H) (y : (F.code sJ).H × ((F.code sO).H × (F.code sL).H)) =>
      c * M₀ z y.1) z (b, u, v) • passageBlock (V.pass sZ) z' z =
      c • ∑ z, M₀ z b • passageBlock (V.pass sZ) z' z := by
    simp only [Matrix.of_apply, Finset.smul_sum, smul_smul]
  have inner : ∀ b' : (F.code sJ).H, ∑ u' : (F.code sO).H, ∑ v' : (F.code sL).H,
      passageBlock (V.pass sJ) b' b * (passageBlock (V.pass sO) u' u * passageBlock (V.pass sL) v' v) =
      passageBlock (V.pass sJ) b' b := by
    intro b'
    have e : ∑ u' : (F.code sO).H, ∑ v' : (F.code sL).H,
        passageBlock (V.pass sJ) b' b * (passageBlock (V.pass sO) u' u * passageBlock (V.pass sL) v' v) =
        passageBlock (V.pass sJ) b' b *
          ((∑ u', passageBlock (V.pass sO) u' u) * (∑ v', passageBlock (V.pass sL) v' v)) := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_comm
    rw [e, hO, hL, Matrix.mul_one, Matrix.mul_one]
  have rhs : ∑ w : (F.code sJ).H × ((F.code sO).H × (F.code sL).H),
      (Matrix.of fun (z : (F.code sZ).H) (y : (F.code sJ).H × ((F.code sO).H × (F.code sL).H)) =>
        c * M₀ z y.1) z' w •
        passageBlock (successiveCablePassage (V.pass sJ) (successiveCablePassage (V.pass sO) (V.pass sL))) w (b, u, v) =
      c • ∑ b', M₀ z' b' • passageBlock (V.pass sJ) b' b := by
    rw [Fintype.sum_prod_type]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Fintype.sum_prod_type]
    have e : ∀ u' v', (Matrix.of fun (z : (F.code sZ).H) (y : (F.code sJ).H × ((F.code sO).H × (F.code sL).H)) =>
        c * M₀ z y.1) z' (b', u', v') •
        passageBlock (successiveCablePassage (V.pass sJ) (successiveCablePassage (V.pass sO) (V.pass sL)))
          (b', u', v') (b, u, v) =
        (c * M₀ z' b') • (passageBlock (V.pass sJ) b' b *
          (passageBlock (V.pass sO) u' u * passageBlock (V.pass sL) v' v)) := fun _ _ => rfl
    simp only [e, ← Finset.smul_sum, inner, smul_smul]
  rw [lhs, rhs, hM₀ z' b]

end Generic

section Opened

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) (a : Fin 2)
  {M₀ : Matrix (Dt RNatSort.centre).code.H (Dt (RNatSort.comp a)).code.H ℂ}
  (hV : ∀ m, MatrixPassNatural ((Dt (RNatSort.comp a)).passV m) ((Dt RNatSort.centre).passV m) M₀)
  (hW : ∀ m, MatrixPassNatural ((Dt (RNatSort.comp a)).passW m) ((Dt RNatSort.centre).passW m) M₀)
  (hO : ∀ o, MatrixPassNatural (oldMix S (Dt (RNatSort.comp a)).code (Dt (RNatSort.comp a)).word
      (Dt (RNatSort.comp a)).emb o)ᴴ (oldMix S (Dt RNatSort.centre).code (Dt RNatSort.centre).word
      (Dt RNatSort.centre).emb o)ᴴ M₀)
  (c : ℂ)

/-- The unit of each outer code of the opened new codes is identically `1`. -/
theorem outer_eta_one (o : Bool) (x : ((openedNewCodes Dt L).family.code (Sum.inl o)).H) :
    ((openedNewCodes Dt L).family.code (Sum.inl o)).η x () = 1 := by
  obtain ⟨-, -, hη⟩ := FrobNewCodes.outer_isCopy (openedNewCodes Dt L) o
  rw [hη]
  rfl

/-- The map of the ordered word of a marginal constant in the old controls. -/
abbrev markedMap : Matrix ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H
    (((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))).H ×
      (((openedNewCodes Dt L).family.code (Sum.inl true)).H × ((openedNewCodes Dt L).family.code (Sum.inl false)).H))
    ℂ :=
  Matrix.of fun z y => c * M₀ z y.1

include hV hW hO in
/-- **The joint selector of a marginal constant in the old controls is central**. -/
theorem markedSelector_central (hD : ∀ t, (Dt t).code.P = 1)
    (iL : Fin (Fintype.card (Cd.X (Sum.inl false)))) (iO : Fin (Fintype.card (Cd.X (Sum.inl true))))
    (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
    (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))) :
    leftMulM R.toSlotFrame.mul (jointSelector R (Sum.inl false) (Sum.inl true) (Sum.inr (RNatSort.comp a))
        (Sum.inr RNatSort.centre) (markedMap L a (M₀ := M₀) c) iL iO i x) =
      rightMulM R.toSlotFrame.mul (jointSelector R (Sum.inl false) (Sum.inl true) (Sum.inr (RNatSort.comp a))
        (Sum.inr RNatSort.centre) (markedMap L a (M₀ := M₀) c) iL iO i x) := by
  have hM : ∀ t, MatrixPassNatural
      (successiveCablePassage ((openedNewCodes Dt L).family.T (Sum.inr (RNatSort.comp a)) t)
        (successiveCablePassage ((openedNewCodes Dt L).family.T (Sum.inl true) t)
          ((openedNewCodes Dt L).family.T (Sum.inl false) t)))
      ((openedNewCodes Dt L).family.T (Sum.inr RNatSort.centre) t) (markedMap L a (M₀ := M₀) c) := by
    intro t
    have hT := openedNewCodes_T_natural Dt L hV hW hO t
    have e := markedM_natural ((openedNewCodes Dt L).family.lineCarrier t) (Sum.inl false) (Sum.inl true)
      (Sum.inr (RNatSort.comp a)) (Sum.inr RNatSort.centre) M₀ hT (outer_eta_one L true) (outer_eta_one L false) c
    exact e
  have e := jointSelector_central R (openedNewCodes_family_P Dt L hD) (Sum.inl false) (Sum.inl true)
    (Sum.inr (RNatSort.comp a)) (Sum.inr RNatSort.centre) (markedMap L a (M₀ := M₀) c) hM iL iO i x
  exact e

include hV hW in
/-- **The joint selector of a marginal constant in the old controls passes the carrier of each pair by left
multiplication.** -/
theorem markedSelector_pairPass (j : Fin 2)
    (iL : Fin (Fintype.card (Cd.X (Sum.inl false)))) (iO : Fin (Fintype.card (Cd.X (Sum.inl true))))
    (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
    (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))) :
    MatrixPassNatural (R.carrierPass (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j))
      (R.carrierPass (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j))
      (leftMulM R.toSlotFrame.mul (jointSelector R (Sum.inl false) (Sum.inl true) (Sum.inr (RNatSort.comp a))
        (Sum.inr RNatSort.centre) (markedMap L a (M₀ := M₀) c) iL iO i x)) := by
  have hP := openedNewCodes_pair_natural Dt L hV hW j
  have hM := markedM_natural (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j)
    (Sum.inl false) (Sum.inl true) (Sum.inr (RNatSort.comp a)) (Sum.inr RNatSort.centre) M₀ hP
    (outer_eta_one L true) (outer_eta_one L false) c
  have e := carrierPass_leftMulM_jointSelector R
    (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j) (Sum.inl false) (Sum.inl true)
    (Sum.inr (RNatSort.comp a)) (Sum.inr RNatSort.centre) (markedMap L a (M₀ := M₀) c) hM iL iO i x
  exact e

variable {X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R.toSlotFrame ((openedNewCodes Dt L).points R) ((openedNewCodes Dt L).readers R))}

include hV hW hO in
/-- **The block sum of the joint selector of a marginal constant in the old controls passes the pair passage**: `c (G ⊗ 1) = (1 ⊗ G) c` for any weights with `R(g) = Σ_β G_β E_β`. -/
theorem markedSelector_hpassG (hD : ∀ t, (Dt t).code.P = 1) (j : Fin 2)
    (iL : Fin (Fintype.card (Cd.X (Sum.inl false)))) (iO : Fin (Fintype.card (Cd.X (Sum.inl true))))
    (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
    (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre))))
    (Gs : Fin X.refUnits.blocks → ℂ)
    (hG : rightMulM R.toSlotFrame.mul (jointSelector R (Sum.inl false) (Sum.inl true) (Sum.inr (RNatSort.comp a))
        (Sum.inr RNatSort.centre) (markedMap L a (M₀ := M₀) c) iL iO i x) = ∑ β, Gs β • X.blockE β) :
    X.pairPassB j * ((∑ β, Gs β • X.blockE β) ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j))
        (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) =
      ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ) ⊗ₖ
        ∑ β, Gs β • X.blockE β) * X.pairPassB j :=
  ResolvedChargedData.pairPassB_blockSum_of_leftMul (V := (openedNewCodes Dt L).V') (W := (openedNewCodes Dt L).W')
    X j _ (markedSelector_pairPass L R a hV hW c j iL iO i x) (markedSelector_central L R a hV hW hO c hD iL iO i x)
    Gs hG

end Opened

end JointSelector

end SymPlGH.Evaluation.Odd.Record
