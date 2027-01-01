module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberFrameOps
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLegOps

/-!
# The code-line operations on blocks as members

Section 13 (the COPY product, the unit and the counit of a code are actual; on the free legs, code COPY,
symmetric exchanges and counit are used).

At a placement of a member frame on a palette (`LinePlacement.placement`), the lines of a block are placed with the
last line outermost, so the operations on the last lines are the operations of the lines next to identities:

* `LinePlacement.placement_counit`: the counit `η^*` of the last line (`slotCounitMatOf`) is the frame wire, the wire
  of the first lines and the counit of the lines of the last sort (`LineCoords.lineCounit`);
* `LinePlacement.placement_merge`: the product `m` of the last two lines (`slotMergeMatOf`) is the frame wire, the
  wire of the first lines and the product of the lines of the last sort (`LineCoords.mulAcross`).

At the placement of a code family (`SlotPlacementData.placement`) these are the COPY counit and the COPY product of
the codes (`SlotPlacementData.placement_counit`, `SlotPlacementData.placement_merge`).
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

section Generic

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}

/-- **An empty word at the end of the target can be dropped.** -/
theorem bank_tensorEmpty_target {a : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool}
    {p : Fin a → Rp.PortCurrent} {A : Matrix (Fin a → Fin qP ⊕ Fin qP) I ℂ} {v : Word (Letter Rp)}
    {B : Matrix (Fin (len v) → Fin qP ⊕ Fin qP) J ℂ} {M : Matrix (J × Unit) I ℂ}
    (h : M ∈ Rp.currentCodeMapBank u (shores (.tensor v .empty)) p (currents (.tensor v .empty)) A
      (orderedProductChart B (emptyChart qP))) :
    M.submatrix (Equiv.prodPUnit J).symm id ∈ Rp.currentCodeMapBank u (shores v) p (currents v) A B := by
  have r := Rp.currentCodeMapBank_recastCuts (u' := u) (v' := shores v) (p' := p) (q' := currents v) (A' := A)
    (B' := B) h rfl (rfl : len v = len v + 0) rfl (by rw [SlotPlacementData.shores_tensor_empty]; rfl) rfl
    (by rw [SlotPlacementData.currents_tensor_empty]; rfl) (Equiv.refl I) (Equiv.prodPUnit J).symm
    (by ext z i; rfl) (by
      ext z j
      change B _ j * 1 = B z j
      rw [mul_one]
      rfl)
  exact r

end Generic

/-! ## The line operations at a placement of a member frame -/

namespace LineCoords

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} (C : LineCoords D sortP)

/-- The line of a line coordinate. -/
def linePt {s : D.sorts} (y : C.LineX s) : P := ((C.lineEquiv s).symm y).1

/-- The line point of the line coordinate of a point of sort `s` is that point. -/
theorem linePt_lineEquiv {s : D.sorts} (c : {c : P // sortP c = s}) : C.linePt (C.lineEquiv s c) = c.1 := by
  simp only [linePt, Equiv.symm_apply_apply]

/-- The first component of the split of a line tuple is its initial segment. -/
theorem snocLines_fst {p : ℕ} (τ : Fin (p + 1) → D.sorts) (y : C.LinesTup τ) : (C.snocLines τ y).1 = Fin.init y :=
  rfl

/-- The second component of the split of a line tuple is its last entry. -/
theorem snocLines_snd {p : ℕ} (τ : Fin (p + 1) → D.sorts) (y : C.LinesTup τ) :
    (C.snocLines τ y).2 = y (Fin.last p) :=
  rfl

/-- The line coordinates of the initial segment of a typed tuple are the initial segment of its line
coordinates. -/
theorem pointsLines_init {p : ℕ} (τ : Fin (p + 1) → D.sorts) (x : TypedPoints D sortP τ) :
    C.pointsLines (Fin.init τ) (TypedPoints.init D sortP x) = Fin.init (C.pointsLines τ x) :=
  rfl

/-- A typed tuple is the initial segment of `x` exactly when its line coordinates are the initial
segment of those of `x`. -/
theorem init_pointsLines_iff {p : ℕ} (τ : Fin (p + 1) → D.sorts) (x' : TypedPoints D sortP (Fin.init τ))
    (x : TypedPoints D sortP τ) :
    x'.1 = Fin.init x.1 ↔ C.pointsLines (Fin.init τ) x' = Fin.init (C.pointsLines τ x) := by
  rw [← pointsLines_init, (C.pointsLines (Fin.init τ)).apply_eq_iff_eq]
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    rw [h]
    rfl

/-- **The line of a coordinate of the tuple of a typed point is its point.** -/
theorem pointsLines_pt {p : ℕ} (τ : Fin p → D.sorts) (x : TypedPoints D sortP τ) (l : Fin p) :
    C.linePt (C.pointsLines τ x l) = x.1 l :=
  C.linePt_lineEquiv ⟨x.1 l, x.2 l⟩

/-- Two tuples of line coordinates are equal when their lines are. -/
theorem linesTup_eq_iff {p : ℕ} {τ : Fin p → D.sorts} (y₁ y₂ : C.LinesTup τ) :
    y₁ = y₂ ↔ ∀ l, C.linePt (y₁ l) = C.linePt (y₂ l) := by
  constructor
  · rintro rfl l
    rfl
  · intro h
    funext l
    exact (C.lineEquiv (τ l)).symm.injective (Subtype.ext (h l))

/-- The first lines of a block of `p + 2` lines agree with the first lines of a block of `p + 1` lines exactly when
their points do. -/
theorem init_pointsLines_merge_iff {p : ℕ} (τ' : Fin (p + 2) → D.sorts) (x' : TypedPoints D sortP (Fin.init τ'))
    (x : TypedPoints D sortP τ') :
    Fin.init (C.pointsLines (Fin.init τ') x') = Fin.init (Fin.init (C.pointsLines τ' x)) ↔
      Fin.init x'.1 = Fin.init (Fin.init x.1) := by
  constructor
  · intro h
    funext l
    exact (C.pointsLines_pt (Fin.init τ') x' l.castSucc).symm.trans
      ((congrArg (fun y => C.linePt (y l)) h).trans (C.pointsLines_pt τ' x l.castSucc.castSucc))
  · intro h
    funext l
    refine (C.lineEquiv _).symm.injective (Subtype.ext ?_)
    exact (C.pointsLines_pt (Fin.init τ') x' l.castSucc).trans
      ((congrFun h l).trans (C.pointsLines_pt τ' x l.castSucc.castSucc).symm)

/-- **The counit of the lines of a sort**: `η^*` on the line coordinates. -/
def lineCounit (η : P → ℂ) (s : D.sorts) : Matrix Unit (C.LineX s) ℂ :=
  Matrix.of fun _ y => star (η (C.linePt y))

/-- **The product of the lines of two sorts into the lines of the first**: `m` on the line coordinates. -/
def mulAcross (m : Matrix P (P × P) ℂ) (a b : D.sorts) : Matrix (C.LineX a) (C.LineX a × C.LineX b) ℂ :=
  Matrix.of fun z xy => m (C.linePt z) (C.linePt xy.1, C.linePt xy.2)

/-- The product of the frame identity, the identity of the first lines and the product of the last two, on the
coordinates. -/
theorem kron_mulAcross_apply {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (m : Matrix P (P × P) ℂ) (a b : D.sorts) (t' t : A) (y' y : B) (c' c₁ : C.LineX a) (c₂ : C.LineX b) :
    ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ C.mulAcross m a b).submatrix id
      (Equiv.prodAssoc B (C.LineX a) (C.LineX b))) (t', (y', c')) (t, ((y, c₁), c₂)) =
      if t' = t ∧ y' = y then m (C.linePt c') (C.linePt c₁, C.linePt c₂) else 0 := by
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Matrix.one_apply,
    mulAcross, Matrix.of_apply]
  by_cases h1 : t' = t <;> by_cases h2 : y' = y <;> simp [h1, h2]

end LineCoords

namespace LinesPlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinesPlacement D sortP (Rp := Rp))

/-- The line product across a sort is in the current code map bank, given that its diagonal
instances are. -/
theorem mulAcross_mem (m : Matrix P (P × P) ℂ)
    (mul : ∀ s, Lp.mulAcross m s s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s)) (shores (Lp.lineWord s))) (shores (Lp.lineWord s))
      (Fin.append (currents (Lp.lineWord s)) (currents (Lp.lineWord s))) (currents (Lp.lineWord s))
      (orderedProductChart (Lp.lineChart s) (Lp.lineChart s)) (Lp.lineChart s))
    (a b s : D.sorts) (ha : a = s) (hb : b = s) :
    Lp.mulAcross m a b ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord a)) (shores (Lp.lineWord b))) (shores (Lp.lineWord a))
      (Fin.append (currents (Lp.lineWord a)) (currents (Lp.lineWord b))) (currents (Lp.lineWord a))
      (orderedProductChart (Lp.lineChart a) (Lp.lineChart b)) (Lp.lineChart a) := by
  subst ha hb
  exact mul _

end LinesPlacement

section Blocks

variable {L : ExactFieldPresentation} (D : RecordDatum L) {P : Type} [Fintype P] [DecidableEq P]
  (sortP : P → D.sorts) (T : Type) [Fintype T] [DecidableEq T]

/-- **The coordinates of a block depend on its sorts only through the points**: equal sorts give the same
coordinates, the points unchanged. -/
def lineBlockCongr {p : ℕ} {τ₁ τ₂ : Fin p → D.sorts} (h : τ₁ = τ₂) :
    Fin (Fintype.card (SlotPB D sortP (T := T) τ₁)) ≃ Fin (Fintype.card (SlotPB D sortP (T := T) τ₂)) :=
  (slotPB D sortP τ₁).trans (((Equiv.refl _).prodCongr
    (Equiv.subtypeEquivRight fun x => by rw [h])).trans (slotPB D sortP τ₂).symm)

/-- The line block reindexing along `rfl` is the identity. -/
theorem lineBlockCongr_rfl {p : ℕ} (τ : Fin p → D.sorts) : lineBlockCongr D sortP T (rfl : τ = τ) = Equiv.refl _ := by
  ext i
  change ((slotPB D sortP τ).symm ((slotPB D sortP τ) i) : ℕ) = i
  rw [Equiv.symm_apply_apply]

/-- The inverse of the line block reindexing along `h` is the reindexing along `h.symm`. -/
theorem lineBlockCongr_symm {p : ℕ} {τ₁ τ₂ : Fin p → D.sorts} (h : τ₁ = τ₂) :
    (lineBlockCongr D sortP T h).symm = lineBlockCongr D sortP T h.symm := by
  subst h
  rw [lineBlockCongr_rfl]
  rfl

/-- **The product `m` of the last two lines**, for a block whose last two lines carry the same sort, on the numbered
coordinates. -/
def lineMergeMatGen (m : Matrix P (P × P) ℂ) {p : ℕ} (τ' : Fin (p + 2) → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D sortP (T := T) (Fin.init τ'))))
      (Fin (Fintype.card (SlotPB D sortP (T := T) τ'))) ℂ :=
  (Matrix.of fun (a : SlotPB D sortP (T := T) (Fin.init τ')) (b : SlotPB D sortP (T := T) τ') =>
    if a.1 = b.1 ∧ Fin.init a.2.1 = Fin.init (Fin.init b.2.1) then
      m (a.2.1 (Fin.last p)) (b.2.1 (Fin.last p).castSucc, b.2.1 (Fin.last (p + 1))) else 0).submatrix
    (slotPB D sortP (Fin.init τ')) (slotPB D sortP τ')

variable {D sortP T}

/-- The slot point of a reindexed line block index is the slot point of the index, transported along
the equality of sorts. -/
theorem slotPB_lineBlockCongr {p : ℕ} {τ₁ τ₂ : Fin p → D.sorts} (h : τ₁ = τ₂)
    (i : Fin (Fintype.card (SlotPB D sortP (T := T) τ₁))) :
    slotPB D sortP τ₂ (lineBlockCongr D sortP T h i) =
      ((slotPB D sortP τ₁ i).1, ⟨(slotPB D sortP τ₁ i).2.1, by rw [← h]; exact (slotPB D sortP τ₁ i).2.2⟩) := by
  simp only [lineBlockCongr, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}

/-- **A member into a block is a member into the block of equal sorts**, reindexed by the coordinates. -/
theorem lineBankMem_retarget {X : Word (BlockLetter D.sorts D.letters)} {p : ℕ} {τ₁ τ₂ : Fin p → D.sorts}
    (h : τ₁ = τ₂) (pl : BankLetters (lineDimAlphabet D sortP T) Rp)
    {M : Mat (lineDim D sortP T) X (.letter (.inl ⟨p, τ₁⟩))}
    (hM : lineBankMem D sortP T pl X (.letter (.inl ⟨p, τ₁⟩)) M) :
    lineBankMem D sortP T pl X (.letter (.inl ⟨p, τ₂⟩)) (M.submatrix (lineBlockCongr D sortP T h).symm id) := by
  subst h
  rw [lineBlockCongr_rfl]
  exact hM

end Blocks

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp))

/-- The first component of the block equivalence is the slot tuple of the index. -/
theorem blockEquiv_fst {p : ℕ} (τ : Fin p → D.sorts) (i : Fin (Fintype.card (SlotPB D sortP (T := T) τ))) :
    (Lp.blockEquiv τ i).1 = (slotPB D sortP τ i).1 :=
  rfl

/-- The second component of the block equivalence is the line coordinates of the slot points of the
index. -/
theorem blockEquiv_snd {p : ℕ} (τ : Fin p → D.sorts) (i : Fin (Fintype.card (SlotPB D sortP (T := T) τ))) :
    (Lp.blockEquiv τ i).2 = Lp.pointsLines τ (slotPB D sortP τ i).2 :=
  rfl

/-- **The counit of the last line is a member** (Section 13), when the counit of the lines of every sort is a
member at the line chart. -/
theorem placement_counit (η : P → ℂ)
    (counit : ∀ s, Lp.lineCounit η s ∈ Rp.currentCodeMapBank (shores (Lp.lineWord s))
      (shores (.empty : Word (Letter Rp))) (currents (Lp.lineWord s)) (currents (.empty : Word (Letter Rp)))
      (Lp.lineChart s) (emptyChart qP))
    {p : ℕ} (τ : Fin (p + 1) → D.sorts) :
    lineBankMem D sortP T Lp.placement (.letter (.inl ⟨p + 1, τ⟩)) (.letter (.inl ⟨p, Fin.init τ⟩))
      (slotPBMat D sortP (Fin.init τ) τ (slotCounitMatOf D sortP (T := T) η τ)) := by
  have N := Rp.currentCodeMapBank_parallel (Lp.linesChart_wire (Fin.init τ)) (counit (τ (Fin.last p)))
  rw [← shores_tensor (Lp.linesWord (Fin.init τ)) .empty, ← currents_tensor (Lp.linesWord (Fin.init τ)) .empty] at N
  have N' := bank_tensorEmpty_target N
  have M := Rp.currentCodeMapBank_parallel Lp.frame_wire N'
  refine lineBankMem_of_mem _ ?_
  have r := Rp.currentCodeMapBank_recastCuts
    (u' := shores (Lp.blockWord τ)) (v' := shores (Lp.blockWord (Fin.init τ)))
    (p' := currents (Lp.blockWord τ)) (q' := currents (Lp.blockWord (Fin.init τ)))
    (A' := Lp.blockChart τ) (B' := Lp.blockChart (Fin.init τ)) M rfl rfl
    (by
      exact (congrArg (Fin.append (shores Lp.frameWord))
        (shores_tensor (Lp.linesWord (Fin.init τ)) (Lp.lineWord (τ (Fin.last p)))).symm).trans
        (shores_tensor Lp.frameWord (.tensor (Lp.linesWord (Fin.init τ)) (Lp.lineWord (τ (Fin.last p))))).symm)
    (by rw [shores_tensor]; rfl)
    (by
      exact (congrArg (Fin.append (currents Lp.frameWord))
        (currents_tensor (Lp.linesWord (Fin.init τ)) (Lp.lineWord (τ (Fin.last p)))).symm).trans
        (currents_tensor Lp.frameWord (.tensor (Lp.linesWord (Fin.init τ)) (Lp.lineWord (τ (Fin.last p))))).symm)
    (by rw [currents_tensor]; rfl)
    ((Lp.blockEquiv τ).trans ((Equiv.refl _).prodCongr (Lp.snocLines τ))) (Lp.blockEquiv (Fin.init τ))
    (by ext z x; rfl) (by ext z x; rfl)
  have e : slotPBMat D sortP (Fin.init τ) τ (slotCounitMatOf D sortP (T := T) η τ) =
      ((1 : Matrix T T ℂ) ⊗ₖ
        ((1 : Matrix (Lp.LinesTup (Fin.init τ)) (Lp.LinesTup (Fin.init τ)) ℂ) ⊗ₖ
          Lp.lineCounit η (τ (Fin.last p))).submatrix (Equiv.prodPUnit _).symm id).submatrix
        (Lp.blockEquiv (Fin.init τ)) ((Lp.blockEquiv τ).trans ((Equiv.refl _).prodCongr (Lp.snocLines τ))) := by
    ext i j
    simp only [slotPBMat, slotCounitMatOf, Matrix.submatrix_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.prodPUnit_symm_apply,
      Matrix.one_apply, LineCoords.lineCounit, id, blockEquiv_fst, blockEquiv_snd,
      LineCoords.snocLines_fst, LineCoords.snocLines_snd, Lp.pointsLines_pt]
    by_cases h1 : (slotPB D sortP (Fin.init τ) i).1 = (slotPB D sortP τ j).1
    · by_cases h2 : (slotPB D sortP (Fin.init τ) i).2.1 = Fin.init (slotPB D sortP τ j).2.1
      · have h2' := (Lp.init_pointsLines_iff τ _ _).mp h2
        simp only [h1, h2, eq_true h2', and_self, ite_true, one_mul]
      · have h2' := mt (Lp.init_pointsLines_iff τ _ _).mpr h2
        simp [h1, h2, h2']
    · simp [h1]
  rw [e]
  exact r

/-- **The product of the last two lines of equal sort is a member** (Section 13), for any block, when the product
of the lines of every sort is a member at the line charts. -/
theorem placement_merge_gen (m : Matrix P (P × P) ℂ)
    (mul : ∀ s, Lp.mulAcross m s s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s)) (shores (Lp.lineWord s))) (shores (Lp.lineWord s))
      (Fin.append (currents (Lp.lineWord s)) (currents (Lp.lineWord s))) (currents (Lp.lineWord s))
      (orderedProductChart (Lp.lineChart s) (Lp.lineChart s)) (Lp.lineChart s))
    {p : ℕ} (τ' : Fin (p + 2) → D.sorts) (s : D.sorts)
    (h₁ : τ' (Fin.last p).castSucc = s) (h₂ : τ' (Fin.last (p + 1)) = s) :
    lineBankMem D sortP T Lp.placement (.letter (.inl ⟨p + 2, τ'⟩)) (.letter (.inl ⟨p + 1, Fin.init τ'⟩))
      (lineMergeMatGen D sortP T m τ') := by
  have N1 := Rp.currentCodeMapBank_parallel (Lp.linesChart_wire (Fin.init (Fin.init τ')))
    (Lp.mulAcross_mem m mul (τ' (Fin.last p).castSucc) (τ' (Fin.last (p + 1))) s h₁ h₂)
  have N2 := Rp.currentCodeMapBank_assocInputLeft N1
  have M := Rp.currentCodeMapBank_parallel Lp.frame_wire N2
  refine lineBankMem_of_mem _ ?_
  have r := Rp.currentCodeMapBank_recastCuts
    (u' := shores (Lp.blockWord τ')) (v' := shores (Lp.blockWord (Fin.init τ')))
    (p' := currents (Lp.blockWord τ')) (q' := currents (Lp.blockWord (Fin.init τ')))
    (A' := Lp.blockChart τ') (B' := Lp.blockChart (Fin.init τ')) M rfl rfl
    (by
      exact (congrArg (Fin.append (shores Lp.frameWord))
        ((congrArg (fun w => Fin.append w (shores (Lp.lineWord (τ' (Fin.last (p + 1))))))
          (shores_tensor (Lp.linesWord (Fin.init (Fin.init τ'))) (Lp.lineWord (τ' (Fin.last p).castSucc))).symm).trans
        (shores_tensor (.tensor (Lp.linesWord (Fin.init (Fin.init τ'))) (Lp.lineWord (τ' (Fin.last p).castSucc)))
          (Lp.lineWord (τ' (Fin.last (p + 1))))).symm)).trans
        (shores_tensor Lp.frameWord (Lp.linesWord τ')).symm)
    (by
      exact (congrArg (Fin.append (shores Lp.frameWord))
        (shores_tensor (Lp.linesWord (Fin.init (Fin.init τ'))) (Lp.lineWord (τ' (Fin.last p).castSucc))).symm).trans
        (shores_tensor Lp.frameWord (Lp.linesWord (Fin.init τ'))).symm)
    (by
      exact (congrArg (Fin.append (currents Lp.frameWord))
        ((congrArg (fun w => Fin.append w (currents (Lp.lineWord (τ' (Fin.last (p + 1))))))
          (currents_tensor (Lp.linesWord (Fin.init (Fin.init τ')))
            (Lp.lineWord (τ' (Fin.last p).castSucc))).symm).trans
        (currents_tensor (.tensor (Lp.linesWord (Fin.init (Fin.init τ'))) (Lp.lineWord (τ' (Fin.last p).castSucc)))
          (Lp.lineWord (τ' (Fin.last (p + 1))))).symm)).trans
        (currents_tensor Lp.frameWord (Lp.linesWord τ')).symm)
    (by
      exact (congrArg (Fin.append (currents Lp.frameWord))
        (currents_tensor (Lp.linesWord (Fin.init (Fin.init τ'))) (Lp.lineWord (τ' (Fin.last p).castSucc))).symm).trans
        (currents_tensor Lp.frameWord (Lp.linesWord (Fin.init τ'))).symm)
    ((Lp.blockEquiv τ').trans ((Equiv.refl _).prodCongr
      ((Lp.snocLines τ').trans ((Lp.snocLines (Fin.init τ')).prodCongr (Equiv.refl _)))))
    ((Lp.blockEquiv (Fin.init τ')).trans ((Equiv.refl _).prodCongr (Lp.snocLines (Fin.init τ'))))
    (by ext z x; rfl) (by ext z x; rfl)
  refine (congrArg (· ∈ _) ?_).mpr r
  ext i j
  simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  rw [LineCoords.kron_mulAcross_apply]
  simp only [lineMergeMatGen, Matrix.submatrix_apply, Matrix.of_apply]
  refine if_congr (and_congr Iff.rfl (Lp.init_pointsLines_merge_iff τ' _ _).symm) ?_ rfl
  exact congrArg₂ m (Lp.pointsLines_pt (Fin.init τ') _ (Fin.last p)).symm
    (Prod.ext (Lp.pointsLines_pt τ' _ (Fin.last p).castSucc).symm (Lp.pointsLines_pt τ' _ (Fin.last (p + 1))).symm)

/-- **The product of the last two lines is a member** (Section 13), when the product of the lines of every sort is
a member at the line charts. -/
theorem placement_merge (m : Matrix P (P × P) ℂ)
    (mul : ∀ s, Lp.mulAcross m s s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s)) (shores (Lp.lineWord s))) (shores (Lp.lineWord s))
      (Fin.append (currents (Lp.lineWord s)) (currents (Lp.lineWord s))) (currents (Lp.lineWord s))
      (orderedProductChart (Lp.lineChart s) (Lp.lineChart s)) (Lp.lineChart s))
    {p : ℕ} (τ : Fin (p + 1) → D.sorts) :
    lineBankMem D sortP T Lp.placement (.letter (.inl ⟨p + 2, Fin.snoc τ (τ (Fin.last p))⟩))
      (.letter (.inl ⟨p + 1, τ⟩))
      (slotPBMat D sortP τ (Fin.snoc τ (τ (Fin.last p))) (slotMergeMatOf D sortP (T := T) m τ)) := by
  have g := Lp.placement_merge_gen m mul (Fin.snoc τ (τ (Fin.last p))) (τ (Fin.last p))
    (by rw [Fin.snoc_castSucc]) (by rw [Fin.snoc_last])
  have hh : Fin.init (Fin.snoc τ (τ (Fin.last p)) : Fin (p + 2) → D.sorts) = τ := by
    funext i
    simp only [Fin.init, Fin.snoc_castSucc]
  have h := lineBankMem_retarget hh _ g
  refine (congrArg (lineBankMem D sortP T Lp.placement _ _) ?_).mpr h
  ext i j
  rw [lineBlockCongr_symm]
  change _ = lineMergeMatGen D sortP T m (Fin.snoc τ (τ (Fin.last p))) (lineBlockCongr D sortP T hh.symm i) j
  simp only [slotPBMat, slotMergeMatOf, lineMergeMatGen, Matrix.submatrix_apply, Matrix.of_apply]
  rw [slotPB_lineBlockCongr]

end LinePlacement

/-! ## The COPY operations at the placement of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp))

/-- The first component of the block equivalence is the slot tuple of the index. -/
theorem blockEquiv_fst {p : ℕ} (τ : Fin p → D.sorts)
    (i : Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ))) :
    (blockEquiv D F sort τ i).1 = (slotPB D (Sigma.fst : F.Pt → D.sorts) τ i).1 := rfl

/-- The second component of the block equivalence is the typed point equivalence applied to the slot
points of the index. -/
theorem blockEquiv_snd {p : ℕ} (τ : Fin p → D.sorts)
    (i : Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ))) :
    (blockEquiv D F sort τ i).2 = typedPointsEquiv D F τ (slotPB D (Sigma.fst : F.Pt → D.sorts) τ i).2 := rfl

/-- Two tuples are equal when their points are. -/
theorem tup_eq_iff {p : ℕ} (τ : Fin p → D.sorts) (y₁ y₂ : F.Tup τ) :
    y₁ = y₂ ↔ ∀ l, (⟨τ l, y₁ l⟩ : F.Pt) = ⟨τ l, y₂ l⟩ :=
  (codeLineCoords D F).linesTup_eq_iff y₁ y₂

/-- **The COPY product across equal sorts**, on the points. -/
def copyAcross (a b : D.sorts) : Matrix (F.X a) (F.X a × F.X b) ℂ :=
  Matrix.of fun z xy => if (⟨a, xy.1⟩ : F.Pt) = ⟨a, z⟩ ∧ (⟨b, xy.2⟩ : F.Pt) = ⟨a, z⟩ then 1 else 0

/-- The copy product across equal sorts is the copy product of the code. -/
theorem copyAcross_self (s : D.sorts) : copyAcross (F := F) s s = copyProduct (F.X s) := by
  ext z ⟨x, y⟩
  simp only [copyAcross, copyProduct, Matrix.of_apply, Sigma.mk.inj_iff, heq_iff_eq, true_and]

/-- **The product of the points of a code family on its line coordinates is the COPY product across sorts.** -/
theorem codeLineCoords_mulAcross (a b : D.sorts) :
    (codeLineCoords D F).mulAcross (copyLineMul F.Pt) a b = copyAcross a b :=
  rfl

/-- **The counit of the points of a code family on its line coordinates is the COPY counit.** -/
theorem codeLineCoords_lineCounit (s : D.sorts) :
    (codeLineCoords D F).lineCounit (fun _ => 1) s = (unitColumn (F.X s))ᴴ := by
  ext u x
  rfl

/-- **The COPY product of the last two lines**, for a block whose last two lines carry the same sort, on the
numbered coordinates. -/
def mergeMatGen {p : ℕ} (τ' : Fin (p + 2) → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) (Fin.init τ'))))
      (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ'))) ℂ :=
  (Matrix.of fun (a : SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) (Fin.init τ'))
      (b : SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ') =>
    if a.1 = b.1 ∧ Fin.snoc a.2.1 (a.2.1 (Fin.last p)) = b.2.1 then (1 : ℂ) else 0).submatrix
    (slotPB D (Sigma.fst : F.Pt → D.sorts) (Fin.init τ')) (slotPB D (Sigma.fst : F.Pt → D.sorts) τ')

/-- The COPY product of the last two lines is the product of COPY on the last two lines. -/
theorem mergeMatGen_eq {p : ℕ} (τ' : Fin (p + 2) → D.sorts) :
    mergeMatGen sort τ' = lineMergeMatGen D (Sigma.fst : F.Pt → D.sorts) (F.Tup sort) (copyLineMul F.Pt) τ' := by
  ext i j
  simp only [mergeMatGen, lineMergeMatGen, copyLineMul, Matrix.submatrix_apply, Matrix.of_apply,
    snoc_self_last_eq_iff, ← and_assoc, ite_and]

namespace SlotPlacementData

variable (counit : ∀ s, (unitColumn (F.X s))ᴴ ∈ Rp.currentCodeMapBank (shores (S.codeWord s))
  (shores (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (currents (.empty : Word (Letter Rp)))
  (S.codeChart s) (emptyChart qP))

include counit in
/-- **The counit of the last line is a member** (Section 13). -/
theorem placement_counit {p : ℕ} (τ : Fin (p + 1) → D.sorts) :
    bankMem D F sort (S.placement sort) (.letter (.inl ⟨p + 1, τ⟩)) (.letter (.inl ⟨p, Fin.init τ⟩))
      (slotPBMat D (Sigma.fst : F.Pt → D.sorts) (Fin.init τ) τ
        (slotCounitMat D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ)) := by
  rw [slotCounitMat_eq]
  exact (S.toLine sort).placement_counit (fun _ => 1) (fun s => by
    change (codeLineCoords D F).lineCounit (fun _ => 1) s ∈ _
    rw [codeLineCoords_lineCounit]
    exact counit s) τ

variable (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
  (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
  (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
  (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))

include mul in
/-- The COPY product of the codes as the product of the lines of the placement. -/
theorem toLines_mul (s : D.sorts) :
    (codeLineCoords D F).mulAcross (copyLineMul F.Pt) s s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
      (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
      (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s) := by
  rw [codeLineCoords_mulAcross, copyAcross_self]
  exact mul s

include mul in
/-- **The COPY product of the last two lines of equal sort is a member** (Section 13), for any block. -/
theorem placement_merge_gen {p : ℕ} (τ' : Fin (p + 2) → D.sorts) (s : D.sorts)
    (h₁ : τ' (Fin.last p).castSucc = s) (h₂ : τ' (Fin.last (p + 1)) = s) :
    bankMem D F sort (S.placement sort) (.letter (.inl ⟨p + 2, τ'⟩)) (.letter (.inl ⟨p + 1, Fin.init τ'⟩))
      (mergeMatGen sort τ') := by
  rw [mergeMatGen_eq]
  exact (S.toLine sort).placement_merge_gen (copyLineMul F.Pt) (S.toLines_mul mul) τ' s h₁ h₂

include mul in
/-- **The COPY product of the last two lines is a member** (Section 13): the hypothesis `memMerge` of
`resMemberFrame_frameParts` at the placement. -/
theorem placement_merge {p : ℕ} (τ : Fin (p + 1) → D.sorts) :
    bankMem D F sort (S.placement sort) (.letter (.inl ⟨p + 2, Fin.snoc τ (τ (Fin.last p))⟩))
      (.letter (.inl ⟨p + 1, τ⟩))
      (slotPBMat D (Sigma.fst : F.Pt → D.sorts) τ (Fin.snoc τ (τ (Fin.last p)))
        (slotMergeMat D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ)) := by
  rw [slotMergeMat_eq]
  exact (S.toLine sort).placement_merge (copyLineMul F.Pt) (S.toLines_mul mul) τ

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
