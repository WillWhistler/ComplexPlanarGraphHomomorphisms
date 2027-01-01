module

public import SymPlGH.Evaluation.Odd.Fine.PairReadLinear
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Frames.SlotPassageBlocks
public import SymPlGH.Evaluation.Frames.SlotPairings
public import SymPlGH.Decision.Spaces.Pair.UnitAction

/-!
# The copied point passes the reading at the last two slots (Section 15)

Lemma 15.16, Lemma 15.17, Lemma 13.19; Section 15 (the position of the copied point).

Let `x₀` be a point of the code of sort `s` carried by the point flips, `γ_i(x)` the image of a point at the slot `i`,
`z_i = L(γ_i(x₀))` the position of `x₀` at `i`, `β_Y` the passage of the reference through the carrier of a word `Y`
and `B_{x,x₀}` the block of the passage of the code `s` through `Y` from `x₀` to `x`. For a map `φ` of opened words read
at the last two slots as `f` (`PairReads`), whose target absorbs the left and the right action of every `z_i` equally:

* `unitComm_cmp`: on the compressed member `g` of the reading, `(z_i ⊗ 1) g = β_Yᴴ (1 ⊗ z_i) β_Y g`;
* `pointSlotPos_block_zero`: `(B_{x,x₀} ⊗ L(γ_i(x))) β_Y g = 0` for `x ≠ x₀`, from the passage of `z_i` through `Y`
  (`compPass_compSlotImage_code`, `pass_leftAction`) and the orthogonality of the images at one slot;
* `PairReads.copied_sum`: summing over the slots of the sort, `(B_{x,x₀} ⊗ 1) β_Y g = 0`; the unit `η` of the
  reference passes `Y`, so `(ηᴴ ⊗ B_{x,x₀}) g = 0`; contracting the member with the units of the slots before the last
  two (`lastPairUnits_regular`) gives `((1 … 1) ⊗ B_{x,x₀}) f = 0`, the sum over the output pairs of the last two slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Slots

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **The position of a point at a slot**: the left multiplication of the reference by the image of the point. -/
abbrev pointSlotPos {s : σ} (x : F.X s) (i : Fin (n + 2)) : Matrix (Fin k) (Fin k) ℂ :=
  frobeniusLeftAction (F.compMulOf sort R.ι) (F.compSlotImage sort R ⟨s, x⟩ i)

/-- **The positions of two points at one slot multiply as the points.** -/
theorem pointSlotPos_mul {s : σ} (x b : F.X s) (i : Fin (n + 2)) :
    pointSlotPos R x i * pointSlotPos R b i = if x = b then pointSlotPos R x i else 0 := by
  unfold pointSlotPos
  have hin : frobeniusLeftAction (F.compMulOf sort R.ι) (F.compSlotImage sort R ⟨s, x⟩ i) *
      F.compSlotImage sort R ⟨s, b⟩ i =
      F.compMulOf sort R.ι * columnTensor (F.compSlotImage sort R ⟨s, x⟩ i) (F.compSlotImage sort R ⟨s, b⟩ i) := by
    rw [frobeniusLeftAction, Matrix.mul_assoc, insertLeftUnit_mul_column]
  rw [← leftAction_leftAction R.specialDaggerFrobenius, hin, R.compSlotImage_mul_slot]
  by_cases h : x = b
  · subst h
    simp only [↓reduceIte]
  · have h' : (⟨s, x⟩ : F.Pt) ≠ ⟨s, b⟩ := fun e => h (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
    simp only [h', h, ↓reduceIte]
    ext i j
    simp [frobeniusLeftAction_apply]

/-- **The positions of a point over the slots of its sort sum to one.** -/
theorem sum_pointSlotPos (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) {s : σ} (x : F.X s) :
    ∑ j, pointSlotPos R x (F.slotAt sort s j) = 1 := by
  unfold pointSlotPos
  rw [← frobeniusLeftAction_sum, R.sum_slotAt_compSlotImage full s x]
  exact R.specialDaggerFrobenius.leftUnit

/-- **The position of a point carried by the point flips is its right multiplication**: `R_{z_i η} = z_i`. -/
theorem frobRight_pointSlotPos (full : Fintype.card F.Pt = n + 2) {s : σ} {x : F.X s} (flips : F.PointFlips s x)
    (i : Fin (n + 2)) :
    frobRight (F.compMulOf sort R.ι) (pointSlotPos R x i * R.unitCol) = pointSlotPos R x i := by
  have hη : pointSlotPos R x i * R.unitCol = F.compSlotImage sort R ⟨s, x⟩ i := by
    unfold pointSlotPos
    rw [leftAction_mul_eq_frobRight_mul, frobRight_eq_rightAction,
      show frobeniusRightAction (F.compMulOf sort R.ι) R.unitCol = 1 from R.specialDaggerFrobenius.rightUnit,
      Matrix.one_mul]
  rw [hη, frobRight_eq_rightAction]
  change F.compMulOf sort R.ι * insertRightUnit (F.compSlotImage sort R ⟨s, x⟩ i) =
    F.compMulOf sort R.ι * insertLeftUnit (F.compSlotImage sort R ⟨s, x⟩ i)
  rw [R.compSlotImage_central full flips i]

end Slots

section Passage

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Z : Type} [Fintype Z] [DecidableEq Z] (Q : F.Carrier Z)

/-- **The passage of a position through a carrier** is read from the blocks of the passage of its code:
`β_Y (z_i ⊗ 1) = (∑_b B_{b,x} ⊗ L(γ_i(b))) β_Y`. -/
theorem compPass_pointSlotPos {s : σ} (x : F.X s) (i : Fin (n + 2)) :
    F.compPass Q sort R.ι * (pointSlotPos R x i ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (∑ b : F.X s, passageBlock (Q.pass s) b x ⊗ₖ pointSlotPos R b i) * F.compPass Q sort R.ι :=
  pass_leftAction (R.compPass_mul' Q) (fun e => R.compPass_compSlotImage_code F Q s x i e)

/-- **The unit of the reference passes the carrier from the right**: with `w = η` the unit,
`∑_v w̄_v β_Y(y, v; u, y') = [y = y'] w̄_u`, the adjoint form of the unit law of the passage. -/
theorem counit_compPass :
    (Matrix.of fun (y : Z) (p : Z × Fin k) => if p.1 = y then star (R.unitCol p.2 ()) else 0) *
        F.compPass Q sort R.ι =
      Matrix.of fun (y : Z) (p : Fin k × Z) => if p.2 = y then star (R.unitCol p.1 ()) else 0 := by
  set Wc : Matrix (Fin k × Z) Z ℂ := Matrix.of fun p y => if p.2 = y then R.unitCol p.1 () else 0 with hWc
  set Wr : Matrix (Z × Fin k) Z ℂ := Matrix.of fun p y => if p.1 = y then R.unitCol p.2 () else 0 with hWr
  have hunit : F.compPass Q sort R.ι * Wc = Wr := by
    ext ⟨y', v⟩ y
    have h := F.compPass_unit Q sort R.ι R.iso (R.comm Q) y' v y
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, hWc, hWr, Matrix.of_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show (∑ x, F.compPass Q sort R.ι (y', v) (x, y) * R.unitCol x ()) =
        ∑ u, R.unitCol u () * F.compPass Q sort R.ι (y', v) (u, y) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    exact h
  have u := R.compPass_unitary' Q
  have hc : Wc = (F.compPass Q sort R.ι)ᴴ * Wr := by
    rw [← hunit, ← Matrix.mul_assoc, u.1, Matrix.one_mul]
  have hadj := congrArg Matrix.conjTranspose hc
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hadj
  have e1 : (Matrix.of fun (y : Z) (p : Z × Fin k) => if p.1 = y then star (R.unitCol p.2 ()) else 0) = Wrᴴ := by
    ext y ⟨y', v⟩
    simp only [hWr, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_zero]
  have e2 : (Matrix.of fun (y : Z) (p : Fin k × Z) => if p.2 = y then star (R.unitCol p.1 ()) else 0) = Wcᴴ := by
    ext y ⟨u, y'⟩
    simp only [hWc, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_zero]
  rw [e1, e2, hadj]

/-- **A block killed after the passage is killed after the unit of the reference**: if
`(B ⊗ 1) β_Y G = 0`, then `(ηᴴ ⊗ B) G = 0`, the unit `η` passing `Y` (`counit_compPass`). -/
theorem counit_block (Bm : Matrix Z Z ℂ) {T : Type} [Fintype T] (G : Matrix (Fin k × Z) T ℂ)
    (h : (Bm ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * F.compPass Q sort R.ι * G = 0) :
    (R.unitColᴴ ⊗ₖ Bm) * G = 0 := by
  set Wl : Matrix Z (Z × Fin k) ℂ :=
    Matrix.of fun (y : Z) (p : Z × Fin k) => if p.1 = y then star (R.unitCol p.2 ()) else 0 with hWl
  set Wm : Matrix Z (Fin k × Z) ℂ :=
    Matrix.of fun (y : Z) (p : Fin k × Z) => if p.2 = y then star (R.unitCol p.1 ()) else 0 with hWm
  have hWB : Wl * (Bm ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      Matrix.of fun (y : Z) (p : Z × Fin k) => Bm y p.1 * star (R.unitCol p.2 ()) := by
    ext y ⟨y₁, v₁⟩
    simp only [hWl, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  have hBW : Bm * Wl = Matrix.of fun (y : Z) (p : Z × Fin k) => Bm y p.1 * star (R.unitCol p.2 ()) := by
    ext y ⟨y₁, v₁⟩
    simp only [hWl, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  have e : Bm * (Wm * G) = 0 := by
    calc Bm * (Wm * G) = Bm * (Wl * F.compPass Q sort R.ι * G) := by rw [hWm, hWl, counit_compPass]
      _ = Wl * ((Bm ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * F.compPass Q sort R.ι * G) := by
          have hre : Wl * ((Bm ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * F.compPass Q sort R.ι * G) =
              Wl * (Bm ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * F.compPass Q sort R.ι * G := by
            simp only [Matrix.mul_assoc]
          rw [hre, hWB, ← hBW]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero]
  ext ⟨⟨⟩, y'⟩ t
  have e' := congrFun (congrFun e y') t
  simp only [hWm, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul,
    Matrix.zero_apply] at e'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Matrix.zero_apply]
  rw [← e']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  simp only [↓reduceIte]
  ring

/-- **The block of the passage from the point to another point vanishes on an absorbed range** (Lemma 15.16): if
`(z_i ⊗ 1) g = β_Yᴴ (1 ⊗ R_{z_i η}) β_Y g` for the position `z_i` of a point `x₀` carried by the point flips, then
`(B_{x,x₀} ⊗ L(γ_i(x))) β_Y g = 0` for every other point `x` of its code. -/
theorem pointSlotPos_block_zero (full : Fintype.card F.Pt = n + 2) {s : σ} {x₀ : F.X s} (flips : F.PointFlips s x₀)
    (i : Fin (n + 2)) {T : Type} [Fintype T] {g : Matrix (Fin k × Z) T ℂ}
    (hg : (pointSlotPos R x₀ i ⊗ₖ (1 : Matrix Z Z ℂ)) * g =
      openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (pointSlotPos R x₀ i) * g)
    {x : F.X s} (hx : x ≠ x₀) :
    (passageBlock (Q.pass s) x x₀ ⊗ₖ pointSlotPos R x i) * F.compPass Q sort R.ι * g = 0 := by
  have u := R.compPass_unitary' Q
  have hOR : openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (pointSlotPos R x₀ i) =
      (F.compPass Q sort R.ι)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ pointSlotPos R x₀ i) * F.compPass Q sort R.ι := by
    unfold openedRight
    rw [frobRight_pointSlotPos R full flips i]
  rw [hOR] at hg
  have h2 : (∑ b : F.X s, passageBlock (Q.pass s) b x₀ ⊗ₖ pointSlotPos R b i) * F.compPass Q sort R.ι * g =
      ((1 : Matrix Z Z ℂ) ⊗ₖ pointSlotPos R x₀ i) * F.compPass Q sort R.ι * g := by
    calc (∑ b : F.X s, passageBlock (Q.pass s) b x₀ ⊗ₖ pointSlotPos R b i) * F.compPass Q sort R.ι * g
        = F.compPass Q sort R.ι * (pointSlotPos R x₀ i ⊗ₖ (1 : Matrix Z Z ℂ)) * g := by
          rw [compPass_pointSlotPos R Q x₀ i]
      _ = F.compPass Q sort R.ι * ((pointSlotPos R x₀ i ⊗ₖ (1 : Matrix Z Z ℂ)) * g) := Matrix.mul_assoc _ _ _
      _ = F.compPass Q sort R.ι * ((F.compPass Q sort R.ι)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ pointSlotPos R x₀ i) *
            F.compPass Q sort R.ι * g) := by rw [hg]
      _ = (F.compPass Q sort R.ι * (F.compPass Q sort R.ι)ᴴ) * ((1 : Matrix Z Z ℂ) ⊗ₖ pointSlotPos R x₀ i) *
            F.compPass Q sort R.ι * g := by simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix Z Z ℂ) ⊗ₖ pointSlotPos R x₀ i) * F.compPass Q sort R.ι * g := by rw [u.2, Matrix.one_mul]
  have hL : ((1 : Matrix Z Z ℂ) ⊗ₖ pointSlotPos R x i) *
      (∑ b : F.X s, passageBlock (Q.pass s) b x₀ ⊗ₖ pointSlotPos R b i) =
        passageBlock (Q.pass s) x x₀ ⊗ₖ pointSlotPos R x i := by
    rw [Matrix.mul_sum]
    simp only [← mul_kronecker_mul, Matrix.one_mul, pointSlotPos_mul]
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [↓reduceIte]
  have hR : ((1 : Matrix Z Z ℂ) ⊗ₖ pointSlotPos R x i) * ((1 : Matrix Z Z ℂ) ⊗ₖ pointSlotPos R x₀ i) = 0 := by
    simp only [← mul_kronecker_mul, Matrix.one_mul, pointSlotPos_mul, hx, ↓reduceIte, Matrix.kronecker_zero]
  calc (passageBlock (Q.pass s) x x₀ ⊗ₖ pointSlotPos R x i) * F.compPass Q sort R.ι * g
      = ((1 : Matrix Z Z ℂ) ⊗ₖ pointSlotPos R x i) *
          ((∑ b : F.X s, passageBlock (Q.pass s) b x₀ ⊗ₖ pointSlotPos R b i) * F.compPass Q sort R.ι * g) := by
        rw [← hL]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Z Z ℂ) ⊗ₖ pointSlotPos R x i) *
          (((1 : Matrix Z Z ℂ) ⊗ₖ pointSlotPos R x₀ i) * F.compPass Q sort R.ι * g) := by rw [h2]
    _ = 0 := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hR, Matrix.zero_mul, Matrix.zero_mul]

end Passage

section Reads

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}

/-- The transport of the left action of a closed arrow is its left action on the opening. -/
theorem wordTransport_unitLeft {v : Word L}
    (z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) :
    wordTransport R hV hp P pass (unitLeft z (Words.real (letterRead R hV hp P pass) v)) =
      unitLeft z (wordOpen R hV hp P pass v) := by
  unfold wordTransport
  rw [← Category.assoc, ← unitLeft_natural, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The transport of the right action of a closed arrow is its right action on the opening. -/
theorem wordTransport_unitRight {v : Word L}
    (z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) :
    wordTransport R hV hp P pass (unitRight z (Words.real (letterRead R hV hp P pass) v)) =
      unitRight z (wordOpen R hV hp P pass v) := by
  unfold wordTransport
  rw [← Category.assoc, ← unitRight_natural, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **A closed arrow acting equally on both sides of the target of a read map**, read on the compressed member: for
the central unit of the corner image `Vᴴ z V` of an element `z` of the reference,
`(z ⊗ 1) g = β_Yᴴ (1 ⊗ R_{z η}) β_Y g`. -/
theorem unitComm_cmp (h_vv : V * Vᴴ = 1) {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    (hb : OpenedCarrierData.IsBimMat (wordData R hV hp P pass u) (wordData R hV hp P pass v) g)
    (htr : wordTransport R hV hp P pass φ.hom = OpenedCarrierData.cmpHom g hb)
    (c : cornerAlg hV) (hc : ∀ a, c * a = a * c) (z : Matrix (Fin k) (Fin k) ℂ)
    (hcz : (c : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * z * V)
    (hφ : φ ≫ SymPlGH.Decision.Spaces.Pair.lact (InducedCategory.homMk (BimCat.centralUnit c hc) :
          @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty) v =
        φ ≫ SymPlGH.Decision.Spaces.Pair.ract (InducedCategory.homMk (BimCat.centralUnit c hc) :
          @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty) v) :
    (z ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * g =
      openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P v) sort R.ι) z * g := by
  have e := congrArg (fun ψ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v =>
    BimCat.mat (wordTransport R hV hp P pass ψ.hom)) hφ
  change BimCat.mat (wordTransport R hV hp P pass (φ.hom ≫ unitLeft (BimCat.centralUnit c hc)
      (Words.real (letterRead R hV hp P pass) v))) =
    BimCat.mat (wordTransport R hV hp P pass (φ.hom ≫ unitRight (BimCat.centralUnit c hc)
      (Words.real (letterRead R hV hp P pass) v))) at e
  rw [wordTransport_comp, wordTransport_comp, htr, wordTransport_unitLeft, wordTransport_unitRight,
    BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_unitLeft, BimCat.mat_unitRight,
    OpenedCarrierData.letter_left, OpenedCarrierData.letter_right] at e
  have e2 : ((Vᴴ * (Supported.pre c : Matrix (Fin k) (Fin k) ℂ) * V) ⊗ₖ
      (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
        ((V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ * g * (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))) =
      ((V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ *
          openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P v) sort R.ι)
            (Supported.pre c : Matrix (Fin k) (Fin k) ℂ) * (V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))) *
        ((V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ * g * (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))) := e
  have hpre : (Supported.pre c : Matrix (Fin k) (Fin k) ℂ) = z := by
    have h' : Vᴴ * (Supported.pre c : Matrix (Fin k) (Fin k) ℂ) * V = Vᴴ * z * V := by
      rw [← hcz]
      exact Supported.pre_spec c
    calc (Supported.pre c : Matrix (Fin k) (Fin k) ℂ)
        = (V * Vᴴ) * (Supported.pre c : Matrix (Fin k) (Fin k) ℂ) * (V * Vᴴ) := by
          rw [h_vv, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * (Supported.pre c : Matrix (Fin k) (Fin k) ℂ) * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (Vᴴ * z * V) * Vᴴ := by rw [h']
      _ = (V * Vᴴ) * z * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = z := by rw [h_vv, Matrix.one_mul, Matrix.mul_one]
  rw [hpre] at e2
  set W₂ := V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ) with hW₂
  set W₁ := V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ) with hW₁
  set Op := openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P v) sort R.ι) z with hOp
  have hW2 : W₂ * W₂ᴴ = 1 := by
    rw [hW₂, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← mul_kronecker_mul, h_vv, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hW1 : W₁ * W₁ᴴ = 1 := by
    rw [hW₁, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← mul_kronecker_mul, h_vv, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hzW : (Vᴴ * z * V) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ) =
      W₂ᴴ * (z ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * W₂ := by
    rw [hW₂, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one]
  rw [hzW] at e2
  have e' : W₂ᴴ * ((z ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * g) * W₁ = W₂ᴴ * (Op * g) * W₁ := by
    have l1 : W₂ᴴ * (z ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * W₂ * (W₂ᴴ * g * W₁) =
        W₂ᴴ * ((z ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * g) * W₁ := by
      calc _ = W₂ᴴ * (z ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * (W₂ * W₂ᴴ) * g * W₁ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have r1 : W₂ᴴ * Op * W₂ * (W₂ᴴ * g * W₁) = W₂ᴴ * (Op * g) * W₁ := by
      calc _ = W₂ᴴ * Op * (W₂ * W₂ᴴ) * g * W₁ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [← l1, ← r1]
    exact e2
  calc (z ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * g
      = (W₂ * W₂ᴴ) * ((z ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * g) * (W₁ * W₁ᴴ) := by
        rw [hW2, hW1, Matrix.one_mul, Matrix.mul_one]
    _ = W₂ * (W₂ᴴ * ((z ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * g) * W₁) * W₁ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = W₂ * (W₂ᴴ * (Op * g) * W₁) * W₁ᴴ := by rw [e']
    _ = (W₂ * W₂ᴴ) * (Op * g) * (W₁ * W₁ᴴ) := by simp only [Matrix.mul_assoc]
    _ = Op * g := by rw [hW2, hW1, Matrix.one_mul, Matrix.mul_one]

/-- **The copied point passes the reading at the last two slots** (Lemmas 15.16 and 15.17, Section 15): for a map
read at the last two slots whose target absorbs the two actions of the position of a point `x₀` carried by the point
flips at every slot of its sort equally (numbered by `F.slotAt`), the block of the passage of the code of `x₀` through
the target word from
`x₀` to every other point vanishes on the reading, summed over the output pairs of the last two slots. -/
theorem PairReads.copied_sum (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (hA : lastTwo sort 0 ≠ lastTwo sort 1) (h_vv : V * Vᴴ = 1) {B : FrameBank (sort := sort) (Y := Y) P}
    {u v : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : PairReads R hV hp P pass B φ f) {s : σ} {x₀ : F.X s} (flips : F.PointFlips s x₀)
    (c : Fin (n + 2) → cornerAlg hV) (hc : ∀ i a, c i * a = a * c i)
    (hcz : ∀ i, (c i : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * pointSlotPos R x₀ i * V)
    (hφ : ∀ j : Fin (F.slotCount sort s),
      φ ≫ SymPlGH.Decision.Spaces.Pair.lact (InducedCategory.homMk
          (BimCat.centralUnit (c (F.slotAt sort s j)) (hc (F.slotAt sort s j))) :
          @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty) v =
        φ ≫ SymPlGH.Decision.Spaces.Pair.ract (InducedCategory.homMk
          (BimCat.centralUnit (c (F.slotAt sort s j)) (hc (F.slotAt sort s j))) :
          @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty) v)
    {x : F.X s} (hx : x ≠ x₀) :
    ((Matrix.of fun _ _ => (1 : ℂ) : Matrix Unit (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        passageBlock ((wordCar P v).pass s) x x₀) * f = 0 := by
  obtain ⟨M, -, hpo, rM, g, hb, hg, htr⟩ := h
  have hcard : Fintype.card F.Pt = n + 2 := F.card_pt_of_full sort full
  set Bx := passageBlock ((wordCar P v).pass s) x x₀ with hBx
  set cY := F.compPass (wordCar P v) sort R.ι with hcY
  -- the block vanishes at every slot of the sort, hence after summing the positions of `x`
  have h2 : (Bx ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * cY * g = 0 := by
    have hsum : Bx ⊗ₖ (∑ j, pointSlotPos R x (F.slotAt sort s j)) =
        ∑ j, Bx ⊗ₖ pointSlotPos R x (F.slotAt sort s j) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [← sum_pointSlotPos R full x, hsum, Matrix.sum_mul, Matrix.sum_mul]
    exact Finset.sum_eq_zero fun j _ => pointSlotPos_block_zero R (wordCar P v) hcard flips _
      (unitComm_cmp h_vv hb htr (c _) (hc _) _ (hcz _) (hφ j)) hx
  -- the unit of the reference passes the word: `(ηᴴ ⊗ B) g = 0`
  have h3 : (R.unitColᴴ ⊗ₖ Bx) * g = 0 := counit_block R (wordCar P v) Bx g h2
  -- decompress and contract with the units of the slots before the last two
  have hgM : g = (R.ιᴴ ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * M *
      (R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) := hg
  have hreg : M * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * M := rM
  have hι : R.unitColᴴ * R.ιᴴ * (R.ι * R.ιᴴ) = R.unitColᴴ * R.ιᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc R.unitColᴴ R.ιᴴ R.ι, R.iso, Matrix.mul_one]
  have hkr : (R.unitColᴴ ⊗ₖ Bx) * (R.ιᴴ ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) = (R.unitColᴴ * R.ιᴴ * (R.ι * R.ιᴴ)) ⊗ₖ Bx := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  have hQ : (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ) =
      (R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have h5 : ((R.unitColᴴ * R.ιᴴ) ⊗ₖ Bx) * M = 0 := by
    calc ((R.unitColᴴ * R.ιᴴ) ⊗ₖ Bx) * M
        = (R.unitColᴴ ⊗ₖ Bx) * (R.ιᴴ ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
            (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * M) := by
          rw [← Matrix.mul_assoc, hkr, hι]
      _ = (R.unitColᴴ ⊗ₖ Bx) * (R.ιᴴ ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
            (M * ((R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) *
              (R.ιᴴ ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)))) := by
          rw [← hreg, hQ]
      _ = (R.unitColᴴ ⊗ₖ Bx) * ((R.ιᴴ ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * M *
            (R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))) *
            (R.ιᴴ ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [← hgM, h3, Matrix.zero_mul]
  have h6 : ((R.unitColᴴ * R.ιᴴ * lastPairUnits F sort) ⊗ₖ Bx) * f = 0 := by
    have e := congrArg (· * (lastPairUnits F sort ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))) h5
    simp only [Matrix.zero_mul] at e
    rw [Matrix.mul_assoc, PairOpened.mul_lastPairUnits hpo, ← Matrix.mul_assoc, ← mul_kronecker_mul,
      Matrix.mul_one] at e
    exact e
  have hu1 : R.unitCol = R.ιᴴ * (Matrix.of fun _ _ => (1 : ℂ) : Matrix (F.Tup sort) Unit ℂ) := by
    ext i ⟨⟩
    simp [CodeFamily.SlotResolution.unitCol, Matrix.mulVec, Matrix.mul_apply, dotProduct, CodeFamily.frameUnit]
  have hone : lastPairUnits F sort * (Matrix.of fun _ _ => (1 : ℂ) : Matrix (F.Tup (lastTwo sort)) Unit ℂ) =
      (Matrix.of fun _ _ => (1 : ℂ) : Matrix (F.Tup sort) Unit ℂ) := by
    rw [lastPairUnits_mul]
    ext τ ⟨⟩
    rfl
  have h7 : R.unitColᴴ * R.ιᴴ * lastPairUnits F sort =
      lastPairCount F sort • (Matrix.of fun _ _ => (1 : ℂ) : Matrix Unit (F.Tup (lastTwo sort)) ℂ) := by
    calc R.unitColᴴ * R.ιᴴ * lastPairUnits F sort
        = (lastPairUnits F sort * (Matrix.of fun _ _ => (1 : ℂ) : Matrix (F.Tup (lastTwo sort)) Unit ℂ))ᴴ *
            (R.ι * R.ιᴴ) * lastPairUnits F sort := by
          rw [hone, hu1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = (Matrix.of fun _ _ => (1 : ℂ) : Matrix (F.Tup (lastTwo sort)) Unit ℂ)ᴴ *
            ((lastPairUnits F sort)ᴴ * F.regularProjectionOn sort * lastPairUnits F sort) := by
          rw [R.range, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = (Matrix.of fun _ _ => (1 : ℂ) : Matrix (F.Tup (lastTwo sort)) Unit ℂ)ᴴ *
            (lastPairCount F sort • (1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ)) := by
          rw [lastPairUnits_regular, regularProjectionOn_two (F := F) (lastTwo sort) hA]
      _ = _ := by
          rw [Matrix.mul_smul, Matrix.mul_one]
          congr 1
          ext i j
          simp
  rw [h7, Matrix.smul_kronecker, Matrix.smul_mul] at h6
  exact (smul_eq_zero.mp h6).resolve_left (lastPairCount_ne_zero sort fun s => (full s).le)

end Reads

section Rows

variable {T Y₁ Y₂ X : Type} [Fintype T] [DecidableEq T] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
  [Fintype X]

/-- **A block killing the sum of the rows of a block-diagonal matrix kills every row**: if `f` commutes with the
diagonal projections onto the points `a` and `((1 … 1) ⊗ B) f = 0`, then `(1 ⊗ B) f = 0`. -/
theorem one_kron_mul_eq_zero_of_rowSum (B : Matrix Y₁ Y₁ ℂ) (f : Matrix (T × Y₁) (T × Y₂) ℂ)
    (hsum : ((Matrix.of fun _ _ => (1 : ℂ) : Matrix Unit T ℂ) ⊗ₖ B) * f = 0)
    (hblk : ∀ a : T, f * (Matrix.diagonal (fun τ => (Matrix.of fun τ (_ : Unit) => if a = τ then (1 : ℂ) else 0) τ ())
        ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) =
      (Matrix.diagonal (fun τ => (Matrix.of fun τ (_ : Unit) => if a = τ then (1 : ℂ) else 0) τ ()) ⊗ₖ
        (1 : Matrix Y₁ Y₁ ℂ)) * f) :
    ((1 : Matrix T T ℂ) ⊗ₖ B) * f = 0 := by
  ext ⟨a, y⟩ col
  have h3 := congrArg (· * (Matrix.diagonal (fun τ => (Matrix.of fun τ (_ : Unit) => if a = τ then (1 : ℂ) else 0) τ ())
    ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) hsum
  simp only [Matrix.zero_mul] at h3
  rw [Matrix.mul_assoc, hblk a, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one] at h3
  have e := congrFun (congrFun h3 ((), y)) col
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
    Matrix.of_apply, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.zero_apply] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.zero_apply]
  exact e

/-- **`1 ⊗ B` passes a reindexing of the first factor.** -/
theorem one_kron_mul_submatrix {A : Type} [Fintype A] [DecidableEq A] (e : A ≃ T) (B : Matrix Y₁ Y₁ ℂ)
    {Z : Type} (f : Matrix (T × Y₁) Z ℂ) {W : Type} (g : W → Z) :
    ((1 : Matrix A A ℂ) ⊗ₖ B) * f.submatrix (e.prodCongr (Equiv.refl Y₁)) g =
      (((1 : Matrix T T ℂ) ⊗ₖ B) * f).submatrix (e.prodCongr (Equiv.refl Y₁)) g := by
  have h : ((1 : Matrix A A ℂ) ⊗ₖ B) =
      ((1 : Matrix T T ℂ) ⊗ₖ B).submatrix (e.prodCongr (Equiv.refl Y₁)) (e.prodCongr (Equiv.refl Y₁)) := by
    ext ⟨a, y⟩ ⟨b, y'⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodCongr_apply,
      Prod.map, Equiv.refl_apply, e.apply_eq_iff_eq]
  rw [h, Matrix.submatrix_mul_equiv]

end Rows

end SymPlGH.Evaluation.Odd.Fine
