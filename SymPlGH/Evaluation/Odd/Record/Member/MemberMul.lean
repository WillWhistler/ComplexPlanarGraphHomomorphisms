module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberLinesAppend
public import SymPlGH.Evaluation.Frames.FrameThreadedBank
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMulField

/-!
# The product of two references with their blocks as a member

Lemmas 13.19 and 13.28 (on the full frame the factors are multiplied slotwise, interleaved by the symmetries:
the frame product of two references with their blocks, the first block passing the second reference by code
crossings).

At a placement of a member frame, the product of two references with blocks of sorts `τ₁`, `τ₂` (`lineMulPB`, for a
frame product `frameMul` and the passage `lp` of the lines through the frame) is the threaded product of the palette
(`currentCodeMapBank_threadedMul`: the lines of the first block pass the frame of the second reference,
`LinePlacement.linesPassFrame_mem`, then the frames are multiplied) followed by the joining of the two blocks of lines
into one (`LinesPlacement.linesAppend_mem`): `LinePlacement.placement_mul`.

The product of a merged frame is the instance with its frame product and line passage (`mergedMulPB_eq_line`); the
product of a code family (`slotMulPB`) is the instance with the frame product of the codes and the passage of the
points (`slotMulPB_eq_line`), and `SlotPlacementData.placement_mul` the instance at its placement.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- The entries of the threaded product. -/
theorem threaded_apply {TA TB TC : Type} [Fintype TA] [Fintype TB] [Fintype TC] [DecidableEq TA] [DecidableEq TB]
    [DecidableEq TC] (m : Matrix TA (TA × TA) ℂ) (cc : Matrix (TA × TB) (TB × TA) ℂ) (t t₁ t₂ : TA) (y₁' y₁ : TB)
    (y₂' y₂ : TC) :
    ((m ⊗ₖ (1 : Matrix (TB × TC) (TB × TC) ℂ)) *
      ((((((1 : Matrix TA TA ℂ) ⊗ₖ cc).submatrix (Equiv.prodAssoc TA TA TB) id).submatrix id
        (Equiv.prodAssoc TA TB TA)) ⊗ₖ (1 : Matrix TC TC ℂ)).submatrix id
          (Equiv.prodAssoc (TA × TB) TA TC).symm).submatrix (Equiv.prodAssoc (TA × TA) TB TC).symm id)
      (t, (y₁', y₂')) ((t₁, y₁), (t₂, y₂)) =
      if y₂' = y₂ then ∑ t₂', m t (t₁, t₂') * cc (t₂', y₁') (y₁, t₂) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    id, Matrix.one_apply]
  refine (Fintype.sum_eq_single t₁ ?_).trans ?_
  · intro x hx
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp [hx]
  · by_cases h : y₂' = y₂
    · simp only [h, ite_true]
      refine Finset.sum_congr rfl fun t₂' _ => ?_
      refine (Fintype.sum_eq_single (y₁', y₂) ?_).trans ?_
      · intro x hx
        obtain ⟨a, b⟩ := x
        by_cases ha : y₁' = a <;> by_cases hb : y₂ = b <;> simp_all
      · simp
    · simp only [h, ite_false]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      obtain ⟨b₁, b₂⟩ := b
      by_cases hb : b₂ = y₂ <;> by_cases hb' : y₂' = b₂ <;> simp_all

/-- Entries of `(1 ⊗ LA) T` are sums of the entries of `LA` against those of `T` at the same first
index. -/
theorem frameKron_mul_apply {A Y Z K : Type} [Fintype A] [Fintype Z] [DecidableEq A] (LA : Matrix Y Z ℂ)
    (T : Matrix (A × Z) K ℂ) (t : A) (y : Y) (k : K) :
    (((1 : Matrix A A ℂ) ⊗ₖ LA) * T) (t, y) k = ∑ z, LA y z * T (t, z) k := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single t (fun x hx => by
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hx])]
  simp [Matrix.kroneckerMap_apply]

/-- Summing `f` against the indicator of the pair `(a, b)` gives `f (a, b)`. -/
theorem sum_ite_pair {Z₁ Z₂ : Type} [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] (a : Z₁) (b : Z₂)
    (f : Z₁ × Z₂ → ℂ) : ∑ z : Z₁ × Z₂, (if z.1 = a ∧ z.2 = b then (1 : ℂ) else 0) * f z = f (a, b) := by
  rw [Fintype.sum_eq_single (a, b) (fun z hz => by
    have : ¬ (z.1 = a ∧ z.2 = b) := fun h => hz (Prod.ext h.1 h.2)
    simp [this])]
  simp

namespace LineCoords

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} (Lc : LineCoords D sortP)

/-- The tuple of the first lines of a joined block. -/
def firstTup {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) (y' : Lc.LinesTup (Fin.append τ₁ τ₂)) :
    Lc.LinesTup τ₁ :=
  Lc.pointsLines τ₁ ⟨fun l => Lc.linePt (y' (Fin.castAdd p₂ l)),
    fun l => (((Lc.lineEquiv _).symm (y' (Fin.castAdd p₂ l))).2).trans (Fin.append_left τ₁ τ₂ l)⟩

/-- The tuple of the last lines of a joined block. -/
def secondTup {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) (y' : Lc.LinesTup (Fin.append τ₁ τ₂)) :
    Lc.LinesTup τ₂ :=
  Lc.pointsLines τ₂ ⟨fun l => Lc.linePt (y' (Fin.natAdd p₁ l)),
    fun l => (((Lc.lineEquiv _).symm (y' (Fin.natAdd p₁ l))).2).trans (Fin.append_right τ₁ τ₂ l)⟩

/-- The line points of the first part of a tuple over `τ₁ ++ τ₂` are those of its first `p₁`
entries. -/
theorem linePt_firstTup {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts)
    (y' : Lc.LinesTup (Fin.append τ₁ τ₂)) (l : Fin p₁) :
    Lc.linePt (Lc.firstTup τ₁ τ₂ y' l) = Lc.linePt (y' (Fin.castAdd p₂ l)) :=
  Lc.pointsLines_pt τ₁ _ l

/-- The line points of the second part of a tuple over `τ₁ ++ τ₂` are those of its last `p₂`
entries. -/
theorem linePt_secondTup {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts)
    (y' : Lc.LinesTup (Fin.append τ₁ τ₂)) (l : Fin p₂) :
    Lc.linePt (Lc.secondTup τ₁ τ₂ y' l) = Lc.linePt (y' (Fin.natAdd p₁ l)) :=
  Lc.pointsLines_pt τ₂ _ l

/-- The line append matrix is the indicator that the pair of tuples is the split of the tuple over
the appended sorts. -/
theorem linesAppendMat_apply {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts)
    (y' : Lc.LinesTup (Fin.append τ₁ τ₂)) (z₁ : Lc.LinesTup τ₁) (z₂ : Lc.LinesTup τ₂) :
    Lc.linesAppendMat τ₁ τ₂ (Fin.append τ₁ τ₂) y' (z₁, z₂) =
      if z₁ = Lc.firstTup τ₁ τ₂ y' ∧ z₂ = Lc.secondTup τ₁ τ₂ y' then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  rw [Lc.linesTup_eq_iff, Lc.linesTup_eq_iff]
  constructor
  · intro h
    refine ⟨fun l => ?_, fun l => ?_⟩
    · rw [linePt_firstTup]
      exact ((h _).trans (Fin.append_left (fun l => Lc.linePt (z₁ l)) (fun l => Lc.linePt (z₂ l)) l)).symm
    · rw [linePt_secondTup]
      exact ((h _).trans (Fin.append_right (fun l => Lc.linePt (z₁ l)) (fun l => Lc.linePt (z₂ l)) l)).symm
  · rintro ⟨h₁, h₂⟩ l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · have := h₁ i
      rw [linePt_firstTup] at this
      exact this.symm.trans (Fin.append_left (fun l => Lc.linePt (z₁ l)) (fun l => Lc.linePt (z₂ l)) i).symm
    · have := h₂ i
      rw [linePt_secondTup] at this
      exact this.symm.trans (Fin.append_right (fun l => Lc.linePt (z₁ l)) (fun l => Lc.linePt (z₂ l)) i).symm

end LineCoords

section Mul

variable {L : ExactFieldPresentation} (D : RecordDatum L) {P : Type} [Fintype P] [DecidableEq P]
  (sortP : P → D.sorts) (T : Type) [Fintype T] [DecidableEq T]

/-- **The product of two references with their blocks** on the coordinates of the blocks: the lines of the first
block pass the frame of the second reference (`lineCable lp`), the frames are multiplied by `frameMul`, the blocks
concatenated. -/
def lineMulMat (frameMul : Matrix T (T × T) ℂ) (lp : P → T → P → T → ℂ) {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts)
    (τ₂ : Fin p₂ → D.sorts) :
    Matrix (SlotPB D sortP (T := T) (Fin.append τ₁ τ₂)) (SlotPB D sortP (T := T) τ₁ × SlotPB D sortP (T := T) τ₂) ℂ :=
  Matrix.of fun a b => if (fun i => a.2.1 (Fin.natAdd p₁ i)) = b.2.2.1 then
    ∑ t₂', frameMul a.1 (b.1.1, t₂') * lineCable lp p₁ (fun i => a.2.1 (Fin.castAdd p₂ i)) t₂' b.1.2.1 b.2.1 else 0

/-- The product of two references with their blocks, on the numbered coordinates. -/
abbrev lineMulPB (frameMul : Matrix T (T × T) ℂ) (lp : P → T → P → T → ℂ) {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts)
    (τ₂ : Fin p₂ → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D sortP (T := T) (Fin.append τ₁ τ₂))))
      (Fin (Fintype.card (SlotPB D sortP (T := T) τ₁)) × Fin (Fintype.card (SlotPB D sortP (T := T) τ₂))) ℂ :=
  (lineMulMat D sortP T frameMul lp τ₁ τ₂).submatrix (slotPB D sortP (Fin.append τ₁ τ₂))
    (Prod.map (slotPB D sortP τ₁) (slotPB D sortP τ₂))

end Mul

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp))

/-- **The product of two references with their blocks is a member** (Lemma 13.28), when the frame product is a member
at the frame chart and the passages of the lines through the frame are members at the line and frame charts. -/
theorem placement_mul (frameMul : Matrix T (T × T) ℂ)
    (mulF : frameMul ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores Lp.frameWord))
      (shores Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) (currents Lp.frameWord)
      (orderedProductChart Lp.frameChart Lp.frameChart) Lp.frameChart)
    (lpM : ∀ s, Matrix (T × Lp.LineX s) (Lp.LineX s × T) ℂ) (lp : P → T → P → T → ℂ)
    (hlp : ∀ s a b, lpM s a b = lp (Lp.linePt a.2) a.1 (Lp.linePt b.1) b.2)
    (pass : ∀ s, lpM s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s)) (shores Lp.frameWord))
      (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord s)))
      (Fin.append (currents (Lp.lineWord s)) (currents Lp.frameWord))
      (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord s)))
      (orderedProductChart (Lp.lineChart s) Lp.frameChart) (orderedProductChart Lp.frameChart (Lp.lineChart s)))
    {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    lineBankMem D sortP T Lp.placement (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.letter (.inl ⟨p₁ + p₂, Fin.append τ₁ τ₂⟩)) (lineMulPB D sortP T frameMul lp τ₁ τ₂) := by
  have Tm := Rp.currentCodeMapBank_threadedMul Lp.frame_iso (Lp.linesChart_iso τ₁) (Lp.linesChart_iso τ₂)
    Lp.frame_wire (Lp.linesChart_wire τ₁) (Lp.linesChart_wire τ₂) mulF (Lp.linesPassFrame_mem lpM pass τ₁)
  have A := Rp.currentCodeMapBank_parallel Lp.frame_wire (Lp.linesAppend_mem τ₁ τ₂ (Fin.append τ₁ τ₂) (fun _ => rfl))
  have M := Rp.currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ Lp.frame_iso (orderedProductChart_isometry _ _ (Lp.linesChart_iso τ₁)
      (Lp.linesChart_iso τ₂))) Tm A
  refine lineBankMem_of_mem _ ?_
  have r := Rp.currentCodeMapBank_recastCuts
    (u' := shores (.tensor (Lp.blockWord τ₁) (Lp.blockWord τ₂)))
    (v' := shores (Lp.blockWord (Fin.append τ₁ τ₂)))
    (p' := currents (.tensor (Lp.blockWord τ₁) (Lp.blockWord τ₂)))
    (q' := currents (Lp.blockWord (Fin.append τ₁ τ₂)))
    (A' := orderedProductChart (Lp.blockChart τ₁) (Lp.blockChart τ₂))
    (B' := Lp.blockChart (Fin.append τ₁ τ₂)) M rfl rfl
    ((congrArg₂ Fin.append (shores_tensor _ _).symm (shores_tensor _ _).symm).trans (shores_tensor _ _).symm)
    (shores_tensor _ _).symm
    ((congrArg₂ Fin.append (currents_tensor _ _).symm (currents_tensor _ _).symm).trans (currents_tensor _ _).symm)
    (currents_tensor _ _).symm
    ((Lp.blockEquiv τ₁).prodCongr (Lp.blockEquiv τ₂)) (Lp.blockEquiv (Fin.append τ₁ τ₂))
    (by ext z x; rfl) (by ext z x; rfl)
  refine (congrArg (· ∈ _) ?_).mpr r
  ext a ⟨b₁, b₂⟩
  rw [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map, frameKron_mul_apply]
  have e1 : ∀ z, Lp.linesAppendMat τ₁ τ₂ (Fin.append τ₁ τ₂) (Lp.blockEquiv (Fin.append τ₁ τ₂) a).2 z =
      if z.1 = Lp.firstTup τ₁ τ₂ (Lp.blockEquiv (Fin.append τ₁ τ₂) a).2 ∧
        z.2 = Lp.secondTup τ₁ τ₂ (Lp.blockEquiv (Fin.append τ₁ τ₂) a).2 then 1 else 0 :=
    fun z => Lp.linesAppendMat_apply _ _ _ z.1 z.2
  simp only [e1]
  rw [sum_ite_pair]
  refine Eq.trans ?_ (threaded_apply _ _ _ _ _ _ _ _ _).symm
  have hfirst : (fun l => Lp.linePt (Lp.firstTup τ₁ τ₂ (Lp.blockEquiv (Fin.append τ₁ τ₂) a).2 l)) =
      fun i => (slotPB D sortP (Fin.append τ₁ τ₂) a).2.1 (Fin.castAdd p₂ i) := by
    funext l
    rw [LineCoords.linePt_firstTup]
    exact Lp.pointsLines_pt _ _ _
  have hb₁ : (fun l => Lp.linePt (Lp.pointsLines τ₁ (slotPB D sortP τ₁ b₁).2 l)) = (slotPB D sortP τ₁ b₁).2.1 :=
    funext fun l => Lp.pointsLines_pt _ _ _
  change (if (fun i => (slotPB D sortP (Fin.append τ₁ τ₂) a).2.1 (Fin.natAdd p₁ i)) = (slotPB D sortP τ₂ b₂).2.1 then
      ∑ t₂', frameMul (slotPB D sortP (Fin.append τ₁ τ₂) a).1 ((slotPB D sortP τ₁ b₁).1, t₂') *
        lineCable lp p₁ (fun i => (slotPB D sortP (Fin.append τ₁ τ₂) a).2.1 (Fin.castAdd p₂ i)) t₂'
          (slotPB D sortP τ₁ b₁).2.1 (slotPB D sortP τ₂ b₂).1 else 0) = _
  refine if_congr ?_ (Finset.sum_congr rfl fun t₂' _ => ?_) rfl
  · rw [Lp.linesTup_eq_iff]
    constructor
    · intro h l
      rw [LineCoords.linePt_secondTup]
      exact (Lp.pointsLines_pt (Fin.append τ₁ τ₂) (slotPB D sortP (Fin.append τ₁ τ₂) a).2 (Fin.natAdd p₁ l)).trans
        ((congrFun h l).trans (Lp.pointsLines_pt τ₂ (slotPB D sortP τ₂ b₂).2 l).symm)
    · intro h
      funext l
      have := h l
      rw [LineCoords.linePt_secondTup] at this
      exact (Lp.pointsLines_pt (Fin.append τ₁ τ₂) (slotPB D sortP (Fin.append τ₁ τ₂) a).2 (Fin.natAdd p₁ l)).symm.trans
        (this.trans (Lp.pointsLines_pt τ₂ (slotPB D sortP τ₂ b₂).2 l))
  · rw [Lp.linesPassFrame_apply lpM lp hlp, hfirst]
    exact congrArg (fun x => frameMul _ (_, t₂') * lineCable lp p₁ _ t₂' x _) hb₁.symm

end LinePlacement

/-! ## The product of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts}

/-- The tuple of the first lines of a joined block. -/
def firstTup {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) (y' : F.Tup (Fin.append τ₁ τ₂)) :
    F.Tup τ₁ :=
  typedPointsEquiv D F τ₁ ⟨fun l => ptOf (Fin.append τ₁ τ₂) y' (Fin.castAdd p₂ l), fun l => Fin.append_left τ₁ τ₂ l⟩

/-- The tuple of the last lines of a joined block. -/
def secondTup {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) (y' : F.Tup (Fin.append τ₁ τ₂)) :
    F.Tup τ₂ :=
  typedPointsEquiv D F τ₂ ⟨fun l => ptOf (Fin.append τ₁ τ₂) y' (Fin.natAdd p₁ l), fun l => Fin.append_right τ₁ τ₂ l⟩

/-- The append matrix is the indicator that the pair of tuples is the split of the tuple over the
appended sorts. -/
theorem linesAppendMat_apply {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts)
    (y' : F.Tup (Fin.append τ₁ τ₂)) (z₁ : F.Tup τ₁) (z₂ : F.Tup τ₂) :
    linesAppendMat τ₁ τ₂ (Fin.append τ₁ τ₂) y' (z₁, z₂) =
      if z₁ = firstTup τ₁ τ₂ y' ∧ z₂ = secondTup τ₁ τ₂ y' then 1 else 0 :=
  (codeLineCoords D F).linesAppendMat_apply τ₁ τ₂ y' z₁ z₂

variable {n : ℕ} (sort : Fin (n + 2) → D.sorts)

/-- **The product of a code family is the product on the coordinates** with the frame product of the codes and the
passage of the points through the frame. -/
theorem slotMulPB_eq_line {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    slotMulPB D F (sort := sort) τ₁ τ₂ =
      lineMulPB D (Sigma.fst : F.Pt → D.sorts) (F.Tup sort) (F.frameMul sort) (F.linePass sort) τ₁ τ₂ := by
  ext a b
  simp only [slotMulPB, lineMulPB, slotMulMat, lineMulMat, Matrix.submatrix_apply, Matrix.of_apply,
    cablePass'_eq_lineCable]

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} (S : SlotPlacementData D F (Rp := Rp))

namespace SlotPlacementData

variable (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
  (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
  (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
  (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
  (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
  (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (adj : Rp.AdjointClosed)
  (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
  (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
  (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
  (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))

include cross adj mul in
/-- **The product of two references with their blocks is a member** (Lemma 13.28): the hypothesis `mul` of
`SlotMembers` at the placement. -/
theorem placement_mul {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    bankMem D F sort (S.placement sort) (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.letter (.inl ⟨p₁ + p₂, Fin.append τ₁ τ₂⟩)) (slotMulPB D F τ₁ τ₂) := by
  rw [slotMulPB_eq_line]
  exact (S.toLine sort).placement_mul (F.frameMul sort)
    (palette_frameMul F S.codeWord S.codeChart S.codeIso S.codeWire mul cross sort)
    (CodeFamily.linePassOf (F := F) (sort := sort)) (F.linePass sort)
    (fun s a b => (linePass_same sort s a.2 b.1 a.1 b.2).symm) (S.linePassOf_mem sort cross adj) τ₁ τ₂

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
