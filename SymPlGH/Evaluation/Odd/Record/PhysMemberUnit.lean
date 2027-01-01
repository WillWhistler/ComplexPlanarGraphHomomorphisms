module

public import SymPlGH.Evaluation.Odd.Record.PhysOpened
public import SymPlGH.Evaluation.Odd.Record.Member.MemberWordShape
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreRanges
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwist
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent

/-!
# Opened maps realized at a placement of the member frame through their value at the unit

Lemma 13.19 (in the central case restriction at `1_K` is inverse to the extension), Lemma 13.28 (any number of
occurrences gives one actual tensor at the boundary of the frame and the remaining free legs, and restriction there is
a single linear map), Lemma 15.17 (actual: the restriction of an actual map, full powers being used inside).

At a placement of the member frame (`LinePlacement`) with regular coordinates `ι`, an opened map has its *value at the
unit realized* (`LinePlacement.URealized`) when a member from the word `u` to the frame beside the word `v`, at the
charts of the shapes, opens to the value `φ = atUnit f (η ⊗ ·)` of the map at the unit. The member of shapes is a
member at the placement from the word `u` to the reference with the empty block beside `v`
(`LinePlacement.zeroMem_unit_of_shapeMem`), so at the member frame of a merged frame with the physical closure of the
frame operations an opened bimodule map whose value at the unit is realized is realized physically with no free legs
(`LinePlacement.phys0_of_uRealized`): the value at the unit has no reference in its source and needs no spectators.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Typed PhysicalFrame RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {D : RecordDatum L} (laws : D.Laws)

/-- **The unit beside the identity of a word**, `η ⊗ 1 : v → R ⊗ v`. -/
def unitBeside (v : List (Fin D.letters)) : Matrix (D.Reg × WordIdx D.letterDim v) (WordIdx D.letterDim v) L.K :=
  Matrix.of fun q y => D.unit q.1 * (if q.2 = y then 1 else 0)

/-- **The value at the unit is the product with the unit beside the identity.** -/
theorem unitRead_eq_mul {u v : List (Fin D.letters)}
    (X : Matrix (D.Reg × WordIdx D.letterDim v) (D.Reg × WordIdx D.letterDim u) L.K) :
    D.unitRead (u := u) (v := v) X = X * D.unitBeside u := by
  ext p y
  simp only [RecordDatum.unitRead, unitBeside, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- A regular matrix beside the identity, on the unit beside the identity. -/
theorem kron_mul_unitBeside (A : Matrix D.Reg D.Reg L.K) (u : List (Fin D.letters)) :
    (A ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) L.K)) * D.unitBeside u =
      Matrix.of fun (q : D.Reg × WordIdx D.letterDim u) (y : WordIdx D.letterDim u) =>
        (A *ᵥ D.unit) q.1 * (if q.2 = y then 1 else 0) := by
  ext ⟨q, y'⟩ y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [unitBeside, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [eq_self_iff_true, ite_true, mul_one]
  ring

include laws in
/-- **The slot action fixes the unit beside a word** (`α_g η = η`). -/
theorem slotAction_mul_unitBeside (g : D.Perms) (u : List (Fin D.letters)) :
    (D.slotAction g ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) L.K)) * D.unitBeside u =
      D.unitBeside u := by
  rw [kron_mul_unitBeside, laws.slotAction_unit]
  rfl

include laws in
/-- **The value at the unit of a slot twist** is the slot action on the value at the unit: `α_g` fixes the unit. -/
theorem unitRead_slotTwist (g : D.Perms) {u v : List (Fin D.letters)}
    (X : Matrix (D.Reg × WordIdx D.letterDim v) (D.Reg × WordIdx D.letterDim u) L.K) :
    D.unitRead (u := u) (v := v) (slotTwist g X) =
      (D.slotAction g ⊗ₖ (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) L.K)) *
        D.unitRead (u := u) (v := v) X := by
  rw [unitRead_eq_mul, unitRead_eq_mul, slotTwist, Matrix.mul_assoc, slotAction_mul_unitBeside laws,
    Matrix.mul_assoc]

end RecordDatum

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (ι : Matrix T D.Reg ℂ) (laws : D.Laws)

/-- **An opened map whose value at the unit is realized** (Lemma 13.19, central case): a member from
the word `u` to the frame beside the word `v`, at the charts of the shapes, whose opening is the value
`atUnit f (η ⊗ ·)` of the map at the unit, read in `ℂ`. -/
def URealized {u v : List (Fin D.letters)} (f : D.OMap u v) : Prop :=
  ∃ M : Matrix (Shape.Idx T D.letterDim (.prod .ref (.word v))) (Shape.Idx T D.letterDim (.word u)) ℂ,
    Lp.ShapeMem (.word u) (.prod .ref (.word v)) M ∧
      lineOpenR ι (.prod .ref (.word v)) * M = (D.unitRead (atUnit (D.regAlgebra laws) f)).map L.complexEmbedding

/-- **A frame state beside the identity of a word**: a map from the word to the frame beside it. -/
def frameStateBeside (w : T → ℂ) (u : List (Fin D.letters)) :
    Matrix (Shape.Idx T D.letterDim (.prod .ref (.word u))) (Shape.Idx T D.letterDim (.word u)) ℂ :=
  Matrix.of fun p y => w p.1 * (if p.2 = y then 1 else 0)

/-- **A frame state that is a member up to a nonzero factor is, beside the identity of a word, a member from the word
to the frame beside it.** -/
theorem shapeMem_frameStateBeside {w : T → ℂ}
    (hw : (Matrix.of fun t (_ : Unit) => w t : Matrix T Unit ℂ) ∈ Rp.ScaledMem
      (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord) (currents (.empty : Word (Letter Rp)))
      (currents Lp.frameWord) (emptyChart qP) Lp.frameChart) (u : List (Fin D.letters)) :
    Lp.ShapeMem (.word u) (.prod .ref (.word u)) (frameStateBeside w u) := by
  right
  have h := ResiduePalette.scaledMem_parallel hw (ResiduePalette.scaledMem_of_mem (Lp.wordCh_wire u))
  have hu : Fin.append (shores (.empty : Word (Letter Rp))) (shores (Lp.wordW u)) ∘
      Fin.cast (Nat.zero_add (len (Lp.wordW u))).symm = shores (Lp.shapeWord (.word u)) := by
    rw [← shores_tensor]
    exact shores_empty_left_cast (Lp.wordW u)
  have hp : Fin.append (currents (.empty : Word (Letter Rp))) (currents (Lp.wordW u)) ∘
      Fin.cast (Nat.zero_add (len (Lp.wordW u))).symm = currents (Lp.shapeWord (.word u)) := by
    rw [← currents_tensor]
    exact currents_empty_left_cast (Lp.wordW u)
  have r := ResiduePalette.scaledMem_recastCuts (u' := shores (Lp.shapeWord (.word u)))
    (v' := shores (Lp.shapeWord (.prod .ref (.word u)))) (p' := currents (Lp.shapeWord (.word u)))
    (q' := currents (Lp.shapeWord (.prod .ref (.word u)))) (A' := Lp.shapeChart (.word u))
    (B' := Lp.shapeChart (.prod .ref (.word u))) h (Nat.zero_add _).symm rfl hu (shores_tensor _ _).symm hp
    (currents_tensor _ _).symm (Equiv.punitProd _).symm (Equiv.refl _) (chart_emptyLeft_cast (Lp.wordCh u))
    (by ext z x; rfl)
  refine (congrArg (· ∈ _) ?_).mp r
  ext ⟨t, y'⟩ y
  simp only [Matrix.submatrix_apply, Equiv.refl_apply, Equiv.punitProd_symm_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.one_apply, frameStateBeside]

/-- **The opening of a frame state beside a word** is the compression of the state beside the identity. -/
theorem lineOpenR_frameStateBeside (w : T → ℂ) (u : List (Fin D.letters)) :
    lineOpenR ι (.prod .ref (.word u)) * frameStateBeside w u =
      Matrix.of fun (q : D.Reg × WordIdx D.letterDim u) (y : WordIdx D.letterDim u) =>
        (ιᴴ *ᵥ w) q.1 * (if q.2 = y then 1 else 0) := by
  ext ⟨r, y'⟩ y
  change ∑ x : T × WordIdx D.letterDim u, (ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ))
      (r, y') x * (w x.1 * (if x.2 = y then 1 else 0)) = (ιᴴ *ᵥ w) r * (if y' = y then 1 else 0)
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [eq_self_iff_true, ite_true, mul_one]
  ring

/-- **An opened map whose value at the unit, as a map of opened words, is realized has its value at the unit
realized**: the member composed with the frame unit beside the word, the frame unit opening to the unit. -/
theorem uRealized_of_realized {w : T → ℂ}
    (hw : (Matrix.of fun t (_ : Unit) => w t : Matrix T Unit ℂ) ∈ Rp.ScaledMem
      (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord) (currents (.empty : Word (Letter Rp)))
      (currents Lp.frameWord) (emptyChart qP) Lp.frameChart)
    (hunit : ∀ r, L.complexEmbedding (D.unit r) = (ιᴴ *ᵥ w) r) {u v : List (Fin D.letters)} {f : D.OMap u v}
    (h : Lp.Realized ι (.prod .ref (.word u)) (.prod .ref (.word v))
      ((atUnit (D.regAlgebra laws) f).map L.complexEmbedding)) :
    Lp.URealized ι laws f := by
  obtain ⟨M, hM, hO, -⟩ := h
  refine ⟨M * frameStateBeside w u, Lp.shapeMem_comp (Lp.shapeMem_frameStateBeside hw u) hM, ?_⟩
  rw [← Matrix.mul_assoc, hO, Matrix.mul_assoc, lineOpenR_frameStateBeside, unitRead_eq_mul, Matrix.map_mul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  ext ⟨r, y'⟩ y
  simp only [unitBeside, Matrix.map_apply, Matrix.of_apply, map_mul, ← hunit r]
  split_ifs <;> simp

/-- **The slot twist of an opened map whose value at the unit is realized has its value at the unit realized**, when
the slot action is realized Lemma 13.27: the slot action of the frame beside the word, `α_g` fixing the unit. -/
theorem uRealized_otwist {g : D.Perms} (hα : Lp.Realized ι .ref .ref ((D.slotAction g).map L.complexEmbedding))
    {u v : List (Fin D.letters)} {f : D.OMap u v} (h : Lp.URealized ι laws f) :
    Lp.URealized ι laws (otwist laws g f) := by
  obtain ⟨M, hM, hO⟩ := h
  obtain ⟨Mα, hMα, hOα, -⟩ := hα
  refine ⟨(Mα ⊗ₖ (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ)) * M,
    Lp.shapeMem_comp hM (Lp.shapeMem_kron hMα (Lp.shapeMem_one (.word v))), ?_⟩
  have hOα' : ιᴴ * Mα = (D.slotAction g).map L.complexEmbedding * ιᴴ := hOα
  have e1 : lineOpenR ι (.prod .ref (.word v)) *
      (Mα ⊗ₖ (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ)) =
      ((D.slotAction g).map L.complexEmbedding ⊗ₖ (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ)) *
        lineOpenR ι (.prod .ref (.word v)) := by
    change (ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ)) *
        (Mα ⊗ₖ (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ)) =
      ((D.slotAction g).map L.complexEmbedding ⊗ₖ (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ)) *
        (ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hOα']
  rw [← Matrix.mul_assoc, e1, Matrix.mul_assoc, hO, atUnit_otwist, unitRead_slotTwist laws, Matrix.map_mul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  ext ⟨r, y'⟩ ⟨r', y⟩
  simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

end LinePlacement

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {slots : D.sorts → ℕ}
  (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} (Lp : LinePlacement D MF.sortP MF.T (Rp := Rp))

local notation "MMFz" => mergedMemberFrame D MF slotOf typed hslot Lp.ZeroMem

/-- **A member from a word to the frame beside a word is a member to the reference with the empty block beside the
word** at the placement, the coordinates read through the empty block and the words of letters. -/
theorem zeroMem_unit_of_shapeMem {u v : List (Fin D.letters)}
    {M : Matrix (Shape.Idx MF.T D.letterDim (.prod .ref (.word v))) (Shape.Idx MF.T D.letterDim (.word u)) ℂ}
    (h : Lp.ShapeMem (.word u) (.prod .ref (.word v)) M) :
    Lp.ZeroMem ((MMFz).toPhysical.lettersWord u) (.tensor (refEmpty D) ((MMFz).toPhysical.lettersWord v))
      (M.submatrix (Lp.emptyEquiv.prodCongr ((MMFz).wordIdxEquiv v)) ((MMFz).wordIdxEquiv u)) := by
  rcases h with rfl | ⟨c, hc, hb⟩
  · left
    ext x y
    rfl
  · right
    refine ⟨c, hc, ?_⟩
    have hw := (Lp.realize_lettersWord MF slotOf typed hslot Lp.ZeroMem u).symm
    have hv := (Lp.realize_lettersWord MF slotOf typed hslot Lp.ZeroMem v).symm
    have b1 := bank_congr_words (v₂ := .tensor Lp.frameWord
        (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord v))) hw (congrArg (Word.tensor _) hv)
      (Lp.lettersWordChart_heq MF slotOf typed hslot Lp.ZeroMem u).symm
      (orderedProductChart_heq rfl (congrArg len hv) HEq.rfl
        (Lp.lettersWordChart_heq MF slotOf typed hslot Lp.ZeroMem v).symm) hb
    have hsh : shores (Lp.placement.realization.realize (.tensor (refEmpty D) ((MMFz).toPhysical.lettersWord v))) =
        shores (Word.tensor Lp.frameWord (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord v))) ∘
          Fin.cast rfl := by
      change shores (Word.tensor (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts))
        (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord v))) = _
      rw [shores_tensor (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts)), Lp.shores_blockWord_empty, shores_tensor]
      rfl
    have hcu : currents (Lp.placement.realization.realize (.tensor (refEmpty D) ((MMFz).toPhysical.lettersWord v))) =
        currents (Word.tensor Lp.frameWord (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord v))) ∘
          Fin.cast rfl := by
      change currents (Word.tensor (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts))
        (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord v))) = _
      rw [currents_tensor (Lp.blockWord (Fin.elim0 : Fin 0 → D.sorts)), Lp.currents_blockWord_empty, currents_tensor]
      rfl
    have hA : (Lp.lettersWordChart MF slotOf typed hslot Lp.ZeroMem u).submatrix (fun pins => pins ∘ Fin.cast rfl)
        ((MMFz).wordIdxEquiv u) = Lp.placement.tupleChart ((MMFz).toPhysical.lettersWord u) := by
      ext z y
      exact Lp.lettersWordChart_apply MF slotOf typed hslot Lp.ZeroMem u z y
    have hB : (orderedProductChart Lp.frameChart (Lp.lettersWordChart MF slotOf typed hslot Lp.ZeroMem v)).submatrix
        (fun pins => pins ∘ Fin.cast rfl) (Lp.emptyEquiv.prodCongr ((MMFz).wordIdxEquiv v)) =
        Lp.placement.tupleChart (.tensor (refEmpty D) ((MMFz).toPhysical.lettersWord v)) := by
      change _ = orderedProductChart (Lp.blockChart (Fin.elim0 : Fin 0 → D.sorts))
        (Lp.placement.tupleChart ((MMFz).toPhysical.lettersWord v))
      rw [blockChart_empty]
      ext z ⟨i, y⟩
      exact congrArg (Lp.frameChart _ (Lp.emptyEquiv i) * ·)
        (Lp.lettersWordChart_apply MF slotOf typed hslot Lp.ZeroMem v _ y)
    have r := Rp.currentCodeMapBank_recastCuts b1 rfl rfl rfl hsh.symm rfl hcu.symm ((MMFz).wordIdxEquiv u)
      (Lp.emptyEquiv.prodCongr ((MMFz).wordIdxEquiv v)) hA hB
    refine (congrArg (· ∈ _) ?_).mp r
    ext x y
    rfl

/-- **The opening of the reference with the empty block beside a word of letters**: the regular coordinates of the
frame at the empty block, the identification of the coordinates of the word. -/
theorem opening_refEmpty_apply (v : List (Fin D.letters)) (r : D.Reg) (y' : WordIdx D.letterDim v)
    (w : (MMFz).toPhysical.Typed (Attach.sorts (MMFz).toPhysical
      (s := .prod .ref (.word v)) ((⟨0, Fin.elim0⟩, ()) : (MMFz).toPhysical.Attach (.prod .ref (.word v)))))
    (i : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) (Fin.elim0 : Fin 0 → D.sorts))))
    (z' : Index (MMFz).dim ((MMFz).toPhysical.lettersWord v)) :
    (MMFz).toPhysical.opening (.prod .ref (.word v)) (⟨0, Fin.elim0⟩, ()) ((r, y'), w) (i, z') =
      star (MF.ι (Lp.emptyEquiv i) r) * (if (MMFz).wordIdxEquiv v z' = y' then 1 else 0) := by
  change lineBlockOpen D MF.merges MF.sortP slotOf MF.ι (Fin.elim0 : Fin 0 → D.sorts) (r, TypedLegs.left w) i *
      (MMFz).toPhysical.lettersChart v y' z' = _
  rw [MemberFrame.lettersChart_apply]
  congr 1
  change (MF.merges.lineProd (slotPB D MF.sortP (Fin.elim0 : Fin 0 → D.sorts) i).2.1 _ * MF.ιᴴ) r
    (slotPB D MF.sortP (Fin.elim0 : Fin 0 → D.sorts) i).1 = _
  rw [LineMerges.lineProd_zero, Matrix.one_mul, Matrix.conjTranspose_apply]
  rfl

/-- **An opened bimodule map whose value at the unit is realized is realized physically with no free legs** at the
member frame of a merged frame (Lemma 13.19, central case): the member of the value at the unit, at the reference
with the empty block, realizes the value at the unit, and the frame product carries the spectator legs. -/
theorem phys0_of_uRealized (laws : D.Laws) {CL : RecordCodeLegs D laws D.slotWidth}
    (C : PhysicalClosure (MMFz).toPhysical laws CL) {u v : List (Fin D.letters)} {f : D.OMap u v}
    (hf : D.LeftLinear f) (hc : D.LeftComm laws f) (h : Lp.URealized MF.ι laws f) : Phys0 (MMFz).toPhysical f := by
  refine phys0_of_unitRead C hf hc ?_
  obtain ⟨M, hM, hO⟩ := h
  refine (MMFz).physHolds_const_of_mem fun a => ?_
  refine ⟨((⟨0, Fin.elim0⟩ : Σ p : ℕ, Fin p → D.sorts), ()), rfl,
    M.submatrix (Lp.emptyEquiv.prodCongr ((MMFz).wordIdxEquiv v)) ((MMFz).wordIdxEquiv u), 1,
    Lp.zeroMem_unit_of_shapeMem MF slotOf typed hslot hM, one_ne_zero, fun i => i.elim0, ?_⟩
  refine Matrix.ext fun ⟨⟨r, y'⟩, w⟩ (z : Index (MMFz).dim ((MMFz).toPhysical.lettersWord u)) => ?_
  have hL := congrFun (congrFun hO (r, y')) ((MMFz).wordIdxEquiv u z)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hL
  erw [Matrix.mul_apply, Matrix.mul_apply]
  erw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  -- the left side: the regular coordinates of the frame and the identification of the coordinates of `v`
  have hlhs : ∀ (i : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) (Fin.elim0 : Fin 0 → D.sorts))))
      (z' : Index (MMFz).dim ((MMFz).toPhysical.lettersWord v)),
      (MMFz).toPhysical.opening (.prod .ref (.word v)) (⟨0, Fin.elim0⟩, ()) ((r, y'), w) (i, z') *
        M (Lp.emptyEquiv i, (MMFz).wordIdxEquiv v z') ((MMFz).wordIdxEquiv u z) =
      lineOpenR MF.ι (.prod .ref (.word v)) (r, y') (Lp.emptyEquiv i, (MMFz).wordIdxEquiv v z') *
        M (Lp.emptyEquiv i, (MMFz).wordIdxEquiv v z') ((MMFz).wordIdxEquiv u z) := by
    intro i z'
    rw [Lp.opening_refEmpty_apply MF slotOf typed hslot v r y' w i z']
    congr 1
    change star (MF.ι (Lp.emptyEquiv i) r) * (if (MMFz).wordIdxEquiv v z' = y' then 1 else 0) =
      MF.ιᴴ r (Lp.emptyEquiv i) * (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ) y'
        ((MMFz).wordIdxEquiv v z')
    rw [Matrix.conjTranspose_apply, Matrix.one_apply]
    simp only [eq_comm]
  have hsum : ∀ g : MF.T → WordIdx D.letterDim v → ℂ,
      ∑ i : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) (Fin.elim0 : Fin 0 → D.sorts))),
        ∑ z' : Index (MMFz).dim ((MMFz).toPhysical.lettersWord v), g (Lp.emptyEquiv i) ((MMFz).wordIdxEquiv v z') =
      ∑ t, ∑ y, g t y := by
    intro g
    rw [Equiv.sum_comp Lp.emptyEquiv (fun t => ∑ z', g t ((MMFz).wordIdxEquiv v z'))]
    exact Finset.sum_congr rfl fun t _ => Equiv.sum_comp ((MMFz).wordIdxEquiv v) (g t)
  have hL' := (hsum fun t y => lineOpenR MF.ι (.prod .ref (.word v)) (r, y') (t, y) *
    M (t, y) ((MMFz).wordIdxEquiv u z)).trans hL
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z' _ => hlhs i z') (hL'.trans ?_)
  have hsub : ∀ y₁ y₂ : (MMFz).toPhysical.Typed (Attach.sorts (MMFz).toPhysical (s := .word u) a), y₁ = y₂ :=
    fun y₁ y₂ => Subtype.ext (funext fun i => i.elim0)
  symm
  calc _ = ∑ x : WordIdx D.letterDim u,
        ∑ y : (MMFz).toPhysical.Typed (Attach.sorts (MMFz).toPhysical (s := .word u) a),
          (if (MMFz).wordIdxEquiv u z = x then
            (D.unitRead (atUnit (D.regAlgebra laws) f)).map L.complexEmbedding (r, y') x else 0) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [one_smul]
        simp only [PhysicalFrame.withSpectators, PhysicalFrame.opening, Matrix.of_apply]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (funext fun i => i.elim0))]
        change _ * (MMFz).toPhysical.lettersChart u x z = _
        rw [MemberFrame.lettersChart_apply]
        split_ifs <;> simp
    _ = _ := by
        have hcard : Fintype.card ((MMFz).toPhysical.Typed (Attach.sorts (MMFz).toPhysical (s := .word u) a)) = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, fun i => i.elim0⟩, fun y => hsub y _⟩
        simp only [Finset.sum_const, Finset.card_univ, hcard, one_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end LinePlacement

end SymPlGH.Evaluation.Odd.Record
