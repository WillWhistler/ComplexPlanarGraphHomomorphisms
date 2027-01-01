module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of the cup of the wire at the cell (Lemma 15.17, the reader bends)

Lemma 15.16 and its proof: the coordinate copairing is the sum of a basis vector tensored with
its dual, with the nested order for a word; the bends are transported by the opened tensor comparisons,
including the range projections, and the snake identities then have those projections as identities.
Applying the opening and its tensor comparisons to the two snakes gives a perfect pairing of `F(V^∨)`
with `W`, whose comparison with the genuine bimodule dual is the composite inserting one cup and
contracting by the other cap; a bend uses the pairing itself, with the Gram check, and the opened cap of
the wire; Lemma 15.17 (in its proof, the realisation `F_B(f)` of a map at the last pair of slots).

* `Fine.pairRead_capAdj_unitor`: at the last two slots, the adjoint of the opening of a natural cap `b a → 𝟙` followed
  by the inverse right unitor on the letter `a` reads as the identity of the frame of the two slots tensored with the
  adjoint of the cap, reindexed by the right unitor;
* `Fine.transport_wireCup`: in a monoidal dagger category, the realization of a cup `𝟙 → Wᵛ W` in the one-letter
  words of `Wᵛ` and `W`, transported along a coisometry `u : Wᵛ → Vᵛ` on the letter `Wᵛ`, is the adjoint of a cap
  `ev : Vᵛ W → 𝟙` followed by the inverse right unitor, when the cup is the adjoint of `ev` read through `u`;
* at the cell of a support pair (`RNatCell`): `cellCupW`, the cup `𝟙 → Wᵛ W` of the wire as a map of words over the
  alphabet of the two vacuum lifts, the adjoint of the opened cap read through the unitary comparison `u` of the
  genuine dual `Wᵛ` with `F(Vᵛ)` (`cellCupW_hom`); `cell_extHom_cupW`, its realization transported to the base words is
  the adjoint of the opened cap of the wire followed by the inverse right unitor (`u` cancels against the isometry of
  `Wᵛ` into its base word); `cellLastRead_cellCupW`, its reading at the cell is the identity of the frame of the last
  two slots tensored with the coordinate copairing of `Vᵛ` and `V`; `pairReadAll_cellCupW`, at the point pairs `a`,
  `a'` and the coordinates `y` of `Wᵛ` and `y'` of `W` the cup reads `δ_(a,a') δ_(y,y')`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

/-! ### The adjoint of an opened cap read at the last two slots -/

/-- The adjoint of the identity of a frame tensored with a matrix. -/
theorem conjTranspose_one_kron {X A B : Type} [Fintype X] [DecidableEq X] (G : Matrix A B ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ G)ᴴ = (1 : Matrix X X ℂ) ⊗ₖ Gᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one]

section CapRead

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}

/-- **The adjoint of an opened cap followed by the inverse right unitor reads at the last two slots** as the identity
of the frame of the two slots tensored with the adjoint of the cap, reindexed by the right unitor (Lemma 15.17: the
base change and the reader bends): for a map `g : b a → 𝟙` of word carriers natural for the passages of the
codes whose opening on the frame is a member, a map `ev` of the readings equal to the opening of `g`, at least as many
points of every code as slots of its sort, the last two slots of different sorts and a unitary corner. -/
theorem pairRead_capAdj_unitor (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s))
    (hA : lastTwo sort 0 ≠ lastTwo sort 1) (h_vv : V * Vᴴ = 1) {B : FrameBank (sort := sort) (Y := Y) P}
    {a b : L} {g : Matrix (wordTy Y (Word.empty : Word L)) (wordTy Y (Word.tensor (.letter b) (.letter a))) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P (.tensor (.letter b) (.letter a))) (wordCar P .empty) g)
    (mem : ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ g) ∈ B.mem (.tensor (.letter b) (.letter a)) .empty)
    (ev : letterRead R hV hp P pass b ⊗ letterRead R hV hp P pass a ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)))
    (hev : ev = (wordIso R hV hp P pass (.tensor (.letter b) (.letter a))).hom ≫ wordHom R hV hp P pass hg ≫
      (wordIso R hV hp P pass .empty).inv) :
    pairRead R hV hp P pass B
        (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint ev ≫
          (letterRead R hV hp P pass b ◁ (ρ_ (letterRead R hV hp P pass a)).inv)) :
          @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty
            (.tensor (.letter b) (.tensor (.letter a) .empty))) =
      (1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        (((1 : Matrix (wordTy Y (.letter b)) (wordTy Y (.letter b)) ℂ) ⊗ₖ
          (CodeFamily.Carrier.rightUnitorMat (wordTy Y (.letter a)) :
            Matrix (wordTy Y (.letter a)) (wordTy Y (.tensor (.letter a) .empty)) ℂ)ᴴ) *
          (gᴴ : Matrix (wordTy Y (.letter b) × wordTy Y (.letter a)) (wordTy Y (Word.empty : Word L)) ℂ)) := by
  subst hev
  have hev' := frameAct_wordHom R hV hp P pass B.pairOpened hg ⟨mem, _, pairOpened_one_kron g sort⟩
  have hρ := (pairOpenedAct R hV hp P pass B).rightUnitor_mem
    (Word.letter a : ReadWords.Words (letterRead R hV hp P pass))
  have hρi : (@MonoidalCategoryStruct.rightUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _
      (Word.letter a)).inv ∈ (pairOpenedAct R hV hp P pass B).actual := by
    have h := (pairOpenedAct R hV hp P pass B).adjoint_mem hρ
    rwa [MonoidalDagger.adjoint_rightUnitor] at h
  have e : (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint
        ((wordIso R hV hp P pass (.tensor (.letter b) (.letter a))).hom ≫ wordHom R hV hp P pass hg ≫
          (wordIso R hV hp P pass .empty).inv) ≫
        (letterRead R hV hp P pass b ◁ (ρ_ (letterRead R hV hp P pass a)).inv)) :
        @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty
          (.tensor (.letter b) (.tensor (.letter a) .empty))) =
      (ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint
        (InducedCategory.homMk ((wordIso R hV hp P pass (.tensor (.letter b) (.letter a))).hom ≫
          wordHom R hV hp P pass hg ≫ (wordIso R hV hp P pass .empty).inv) :
          @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ (.tensor (.letter b) (.letter a)) .empty) ≫
        @MonoidalCategoryStruct.whiskerLeft (ReadWords.Words (letterRead R hV hp P pass)) _ _ (Word.letter b) _ _
          (@MonoidalCategoryStruct.rightUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _
            (Word.letter a)).inv := rfl
  have hri : pairRead R hV hp P pass B (@MonoidalCategoryStruct.rightUnitor
      (ReadWords.Words (letterRead R hV hp P pass)) _ _ (Word.letter a)).inv =
      (1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        ((CodeFamily.Carrier.rightUnitorMat (wordTy Y (.letter a)))ᴴ :
          Matrix (wordTy Y (.tensor (.letter a) .empty)) (wordTy Y (.letter a)) ℂ) := by
    rw [← MonoidalDagger.adjoint_rightUnitor (ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger),
      pairRead_adjoint hcard hA h_vv hρ, pairRead_rightUnitor hcard hA h_vv]
    exact conjTranspose_one_kron _
  have hc : (F.framePassage (wordCar P (.letter b)) (lastTwo sort))ᴴ *
      F.framePassage (wordCar P (.letter b)) (lastTwo sort) = 1 :=
    (CodeFamily.cablePass_unitary _ fun i => (wordCar P (.letter b)).magic (lastTwo sort i)).2
  rw [e, pairRead_comp hcard hA h_vv ((pairOpenedAct R hV hp P pass B).adjoint_mem hev')
      ((pairOpenedAct R hV hp P pass B).whiskerLeft_mem _ hρi),
    pairRead_adjoint hcard hA h_vv hev', pairRead_wordHom hcard hA h_vv hg mem,
    pairRead_whiskerLeft hcard hA h_vv hρi, hri, ltensorMat_one_kron _ hc, conjTranspose_kronecker,
    conjTranspose_one]
  show ((1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
      ((1 : Matrix (wordTy Y (.letter b)) (wordTy Y (.letter b)) ℂ) ⊗ₖ
        (CodeFamily.Carrier.rightUnitorMat (wordTy Y (.letter a)) :
          Matrix (wordTy Y (.letter a)) (wordTy Y (.tensor (.letter a) .empty)) ℂ)ᴴ)) *
      ((1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        (gᴴ : Matrix (wordTy Y (.letter b) × wordTy Y (.letter a)) (wordTy Y (Word.empty : Word L)) ℂ)) = _
  rw [← mul_kronecker_mul, Matrix.one_mul]

end CapRead

/-! ### The realization of a cup transported along a coisometry -/

section Transport

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] (d : MonoidalDagger C)

/-- **The realization of a cup in the one-letter words, transported along a coisometry on the first letter**
(Lemma 15.17, the reader bends): if the cup `𝟙 → Wᵛ W` is the adjoint of a cap `ev : Vᵛ W → 𝟙` read through a
coisometry `u : Wᵛ → Vᵛ`, then its realization in the words `Wᵛ 𝟙` and `W 𝟙`, transported along `u` on `Wᵛ` and the
identities on `W` and `𝟙`, is the adjoint of `ev` followed by the inverse right unitor on `W`. -/
theorem transport_wireCup {W Wd Vd : C} (cup : 𝟙_ C ⟶ Wd ⊗ W) (ev : Vd ⊗ W ⟶ 𝟙_ C) (u : Wd ⟶ Vd)
    (hcup : cup = d.adjoint ev ≫ (d.adjoint u ▷ W)) (hu : d.adjoint u ≫ u = 𝟙 Vd) :
    d.adjoint (𝟙 (𝟙_ C)) ≫ (d.adjoint (𝟙 (𝟙_ C)) ≫ cup ≫ (((ρ_ Wd).inv ⊗ₘ (ρ_ W).inv) ≫
        ((α_ Wd (𝟙_ C) (W ⊗ 𝟙_ C)).hom ≫ Wd ◁ (λ_ (W ⊗ 𝟙_ C)).hom))) ≫
      ((u ≫ 𝟙 Vd) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 (𝟙_ C))) = d.adjoint ev ≫ (Vd ◁ (ρ_ W).inv) := by
  have e1 : ((ρ_ Wd).inv ⊗ₘ (ρ_ W).inv) ≫ ((α_ Wd (𝟙_ C) (W ⊗ 𝟙_ C)).hom ≫ Wd ◁ (λ_ (W ⊗ 𝟙_ C)).hom) =
      Wd ◁ (ρ_ W).inv := by
    monoidal
  rw [e1, d.adjoint_id, Category.id_comp, Category.id_comp, Category.comp_id, id_tensorHom_id, tensorHom_id, hcup]
  simp only [Category.assoc]
  rw [whisker_exchange, ← comp_whiskerRight_assoc, hu, id_whiskerRight, Category.id_comp]

end Transport

end SymPlGH.Evaluation.Odd.Fine

/-! ### The cup of the wire at the cell of a support pair -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

/-- An entry of the identity of a frame tensored with a matrix. -/
theorem oneFrame_kron_apply {X A B : Type} [Fintype X] [DecidableEq X] (G : Matrix A B ℂ) (τ τ' : X) (x : A) (z : B) :
    ((1 : Matrix X X ℂ) ⊗ₖ G) (τ, x) (τ', z) = (if τ = τ' then 1 else 0) * G x z := by
  rw [kroneckerMap_apply, Matrix.one_apply]

/-- **The adjoint of the cap of the wire is the coordinate copairing** (Lemma 15.17, the reader bends): the
adjoint of `Σ_y e_y* ⊗ e_y*` is `Σ_y e_y ⊗ e_y`. -/
theorem capMat_conjTranspose_eq {q : ℕ} :
    (CodeFamily.Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)ᴴ =
      Matrix.of fun (yy : Fin q × Fin q) (_ : Unit) => if yy.1 = yy.2 then (1 : ℂ) else 0 := by
  ext ⟨x, z⟩ u
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_apply]
  simp only [conjTranspose_apply, coordinateCopy, CodeFamily.Carrier.onesRow, Matrix.of_apply, star_one, mul_one,
    Prod.mk.injEq]
  by_cases hxz : x = z
  · subst hxz
    simp
  · simp only [hxz, ite_false]
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with h
    · exact absurd (h.1.trans h.2.symm) hxz
    · rfl

/-- **The coordinate copairing of `Vᵛ` and `V`, read with the empty word on `V`** (Lemma 15.17, the reader bends): the
adjoint of the cap of Section 15, reindexed by the right unitor on `V`, has the entries `δ_(y,y')`. -/
theorem copairing_unitor_apply {q : ℕ} (y y' : Fin q) :
    (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (CodeFamily.Carrier.rightUnitorMat (Fin q))ᴴ) *
      (CodeFamily.Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)ᴴ) (y, (y', ())) () =
      if y = y' then 1 else 0 := by
  rw [capMat_conjTranspose_eq, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, CodeFamily.Carrier.rightUnitorMat,
    Matrix.of_apply]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  by_cases h : y = y'
  · subst h
    simp
  · simp [h]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.CRY Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.BBY Notation.FVY_UY
  Notation.FVdY_EvY Notation.JRY

/-- **The cup `𝟙 → Wᵛ W` of the wire of the cell** as a map of words over the alphabet of the two vacuum lifts
(Lemma 15.16: the genuine cup of the chains of the cell, `W = F(V)`, `Wᵛ = F(Vᵛ)` the genuine dual). -/
def cellCupW : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶
    (FreeMonoidalCategory.of (Sum.inl true) : Detectors.Alpha.AWords (LObjY)) ⊗
      FreeMonoidalCategory.of (Sum.inl false) :=
  InducedCategory.homMk (ExtCY).cup

/-- **The cup of the wire of the cell is the adjoint of the opened cap read through the unitary
comparison** (Section 15:
the comparison with the genuine bimodule dual inserts one cup and contracts by the other cap): the genuine cup
`𝟙 → Wᵛ W` of the chains of the cell is `F(cap)^* (u^* ⊗ 1)` for the opened cap
`F(cap) : F(Vᵛ) F(V) → 𝟙` and the unitary comparison `u : Wᵛ → F(Vᵛ)`. -/
theorem cellCupW_hom : (cellCupW Y).hom.hom =
    BimCat.bimMonoidalDagger.adjoint (EvY) ≫ (BimCat.bimMonoidalDagger.adjoint (UY) ▷ (FVY)) := by
  refine Eq.trans ?_ (sideWire_cup_eq Y.M.leftSide Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv))
  exact (Category.id_comp _).trans ((congrArg (fun t => _ ≫ t) (id_tensorHom_id _ _)).trans (Category.comp_id _))

/-- **The cup of the wire of the cell transported to the base words** (Lemma 15.17, the reader bends): the
realization of the cup in the words `Wᵛ` and `W`, transported to the base words `Vᵛ` and `V`, is the adjoint of the
opened cap `F(Vᵛ) F(V) → 𝟙` followed by the inverse right unitor on `F(V)`: the isometry of the letter `Wᵛ` into its
base word is the unitary comparison `u` (`cellCupW_hom`), which cancels by `u u^* = 1`. -/
theorem cell_extHom_cupW :
    ReadWords.extHom (fun a => ((RngY) a).j) ((AlphY).realize (cellCupW Y).hom) =
      (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint (EvY) ≫ ((FVdY) ◁ (ρ_ (FVY)).inv)) :
        @Quiver.Hom (ReadWords.Words (JRY)) _ Word.empty
          (Word.tensor (.letter (Sum.inl ShoreCharged.Vd)) (.tensor (.letter (Sum.inl ShoreCharged.V)) .empty))) := by
  have hu : BimCat.bimMonoidalDagger.adjoint (UY) ≫ (UY) = 𝟙 _ :=
    dualCarrierHom_coiso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply InducedCategory.hom_ext
  exact Fine.transport_wireCup BimCat.bimMonoidalDagger _ (EvY) (UY) (cellCupW_hom Y) hu

/-- **The reading at the cell of the cup of the wire** (Lemma 15.17, the reader bends): the identity of the frame of the
last two slots tensored with the coordinate copairing of `Vᵛ` and `V`, the adjoint of the cap of Section 15,
reindexed by the right unitor on `V`. -/
theorem cellLastRead_cellCupW :
    (CRY) (cellCupW Y) =
      (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) (S.outer.Tup (Fine.lastTwo Y.O.sort)) ℂ) ⊗ₖ
        (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (CodeFamily.Carrier.rightUnitorMat (Fin q))ᴴ) *
          (CodeFamily.Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)ᴴ) := by
  unfold cellLastRead
  rw [cell_extHom_cupW Y]
  exact Fine.pairRead_capAdj_unitor (fun s => (Y.O.full s).le) (cellLastTwo_ne Y)
    (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) (B := BBY) (a := Sum.inl ShoreCharged.V)
    (b := Sum.inl ShoreCharged.Vd) Y.M.cap_hom
    ((jointFrameData Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.positive Y.conj Y.keep
      Y.roots).bank_opening Y.O.sort (leftCap_mem D period C Y.positive Y.conj Y.keep)) (EvY)
    (jointMap_letters_empty Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
      (a := Sum.inl ShoreCharged.Vd) (b := Sum.inl ShoreCharged.V) Y.M.cap_hom).symm

/-- **The cup of the wire of the cell reads at every point pair as the coordinate copairing** (Lemma 15.17, the reader
bends): at the point pairs `a`, `a'` of one slot of each outer code and the coordinates `y` of `Wᵛ` and `y'` of `W`
(the pair of coordinates of the two letters, `cellAppendEquiv`), the reading is `δ_(a,a') δ_(y,y')`. -/
theorem pairReadAll_cellCupW (a a' : oneSlotPt S) (y y' : Fin q) :
    pairReadAll Y (cellCupW Y) (a, (cellAppendEquiv Y (FreeMonoidalCategory.of (Sum.inl true))
      (FreeMonoidalCategory.of (Sum.inl false))).symm ((y, ()), (y', ()))) (a', ()) =
      if a = a' ∧ y = y' then 1 else 0 := by
  have h := congrFun (congrFun (cellLastRead_cellCupW Y) (cellPairEquiv Y a, (cellAppendEquiv Y
    (FreeMonoidalCategory.of (Sum.inl true)) (FreeMonoidalCategory.of (Sum.inl false))).symm ((y, ()), (y', ()))))
    (cellPairEquiv Y a', ())
  refine h.trans ((oneFrame_kron_apply _ (cellPairEquiv Y a) (cellPairEquiv Y a')
    ((y, (y', ())) : Fin q × (Fin q × Unit)) ()).trans ?_)
  rw [copairing_unitor_apply]
  by_cases ha : a = a'
  · subst ha
    by_cases hy : y = y' <;> simp [hy]
  · have hne : cellPairEquiv Y a ≠ cellPairEquiv Y a' := (cellPairEquiv Y).injective.ne ha
    simp [ha, hne]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
