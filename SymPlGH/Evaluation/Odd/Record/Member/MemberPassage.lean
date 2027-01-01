module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberMul
public import SymPlGH.Evaluation.Frames.SlotLetterPassage

/-!
# A reference with its block passes a carrier, as a member

Lemma 13.19 (a word is passed by successive passages; moving `γ_i(d)` from the left to the right of `Y` by
`c_Y` equals passing `d` through `Y` and merging it into the same slot there), Lemma 13.28 (cabling).

At a placement of a member frame, a carrier placed on a word with an isometric chart whose identity is a member, and
through which the lines of every sort and the frame pass by members, is passed by a reference with its block
(`lineBlockPassMat`, on the points `lineLetterCable`): the lines pass the carrier, the last line first
(`LineCoords.linesPassObj`, `LinesPlacement.linesPassObj_mem`), then the frame (`LinePlacement.blockPass_mem`).

At the placement of a code family the carrier passes the codes, and the frame passage is the cable of the passages
through the codes of the slots (`currentCodeMapBank_frameCable`): `SlotPlacementData.blockPass_mem`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- Entries of the passage of a frame and a line block, composed from their two passages, are
products of the entries of the frame passage and the line passage. -/
theorem blockPass_apply_gen {TF TL Y : Type} [Fintype TF] [Fintype TL] [Fintype Y] [DecidableEq TF] [DecidableEq TL]
    [DecidableEq Y] (FP : Matrix (Y × TF) (TF × Y) ℂ) (LP : Matrix (Y × TL) (TL × Y) ℂ) (y' y : Y) (t' t : TF)
    (z' z : TL) :
    (((FP ⊗ₖ (1 : Matrix TL TL ℂ)).submatrix (Equiv.prodAssoc Y TF TL).symm id) *
      ((((1 : Matrix TF TF ℂ) ⊗ₖ LP).submatrix id (Equiv.prodAssoc TF TL Y)).submatrix
        (Equiv.prodAssoc TF Y TL) id)) (y', (t', z')) ((t, z), y) =
      ∑ y₁, FP (y', t') (t, y₁) * LP (y₁, z') (z, y) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    id, Matrix.one_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Fintype.sum_eq_single t (fun x hx => by
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [hx])]
  rw [Fintype.sum_eq_single z' (fun x hx => by simp [Ne.symm hx])]
  simp

/-- **The lines pass a carrier**, the last line first, by the passage `cp y' c' c y` of a line carrying `c` left of
`y` to `c'` right of `y'`. -/
def lineObjCable {P Y : Type} [Fintype Y] [DecidableEq Y] (cp : Y → P → P → Y → ℂ) :
    (p : ℕ) → Y → (Fin p → P) → (Fin p → P) → Y → ℂ
  | 0, y', _, _, y => if y' = y then 1 else 0
  | p + 1, y', x', x, y => ∑ y₁, cp y₁ (x' (Fin.last p)) (x (Fin.last p)) y * lineObjCable cp p y' (Fin.init x')
      (Fin.init x) y₁

/-- **A reference with its lines passes a carrier**: the lines first, the last line first, then the frame by `FP`. -/
def lineLetterCable {P T Y : Type} [Fintype Y] [DecidableEq Y] (FP : Matrix (Y × T) (T × Y) ℂ)
    (cp : Y → P → P → Y → ℂ) : (p : ℕ) → Y → T → (Fin p → P) → T → (Fin p → P) → Y → ℂ
  | 0, y', t', _, t, _, y => FP (y', t') (t, y)
  | p + 1, y', t', x', t, x, y => ∑ y₁, cp y₁ (x' (Fin.last p)) (x (Fin.last p)) y *
      lineLetterCable FP cp p y' t' (Fin.init x') t (Fin.init x) y₁

/-- **`lineLetterCable` splits into the lines passing the carrier and the frame passing it.** -/
theorem lineLetterCable_split {P T Y : Type} [Fintype T] [Fintype Y] [DecidableEq Y] (FP : Matrix (Y × T) (T × Y) ℂ)
    (cp : Y → P → P → Y → ℂ) : ∀ (p : ℕ) (y' : Y) (t' : T) (x' : Fin p → P) (t : T) (x : Fin p → P) (y : Y),
      lineLetterCable FP cp p y' t' x' t x y = ∑ y₁, lineObjCable cp p y₁ x' x y * FP (y', t') (t, y₁)
  | 0, y', t', x', t, x, y => by
    simp only [lineLetterCable, lineObjCable, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp
  | p + 1, y', t', x', t, x, y => by
    simp only [lineLetterCable, lineObjCable]
    rw [Finset.sum_congr rfl fun y₁ _ => by rw [lineLetterCable_split FP cp p]]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace LineCoords

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} (Lc : LineCoords D sortP) {Y : Type} [Fintype Y] [DecidableEq Y]
  (cpM : ∀ s, Matrix (Y × Lc.LineX s) (Lc.LineX s × Y) ℂ)

/-- **A block of lines passes a carrier**, the last line first: from the lines followed by the carrier to the carrier
followed by the lines, by the passages `cpM` of the lines of each sort. -/
def linesPassObj : ∀ {p : ℕ} (τ : Fin p → D.sorts), Matrix (Y × Lc.LinesTup τ) (Lc.LinesTup τ × Y) ℂ
  | 0, _ => fun a b => if a.1 = b.2 then 1 else 0
  | _ + 1, τ =>
    ((((linesPassObj (Fin.init τ)) ⊗ₖ (1 : Matrix (Lc.LineX (τ (Fin.last _))) (Lc.LineX (τ (Fin.last _))) ℂ)).submatrix
        (Equiv.prodAssoc Y (Lc.LinesTup (Fin.init τ)) (Lc.LineX (τ (Fin.last _)))).symm id) *
      (((1 : Matrix (Lc.LinesTup (Fin.init τ)) (Lc.LinesTup (Fin.init τ)) ℂ) ⊗ₖ cpM (τ (Fin.last _))).submatrix
        (Equiv.prodAssoc (Lc.LinesTup (Fin.init τ)) Y (Lc.LineX (τ (Fin.last _))))
        (Equiv.prodAssoc (Lc.LinesTup (Fin.init τ)) (Lc.LineX (τ (Fin.last _))) Y))).submatrix
      (Prod.map id (Lc.snocLines τ)) (Prod.map (Lc.snocLines τ) id)

/-- The passage of a block of lines is the cable of the per-line passages `cp` along the lines. -/
theorem linesPassObj_apply (cp : Y → P → P → Y → ℂ)
    (hcp : ∀ s a b, cpM s a b = cp a.1 (Lc.linePt a.2) (Lc.linePt b.1) b.2) :
    ∀ {p : ℕ} (τ : Fin p → D.sorts) (z' z : Y) (y' y : Lc.LinesTup τ),
      Lc.linesPassObj cpM τ (z', y') (y, z) =
        lineObjCable cp p z' (fun l => Lc.linePt (y' l)) (fun l => Lc.linePt (y l)) z
  | 0, τ, z', z, y', y => rfl
  | p + 1, τ, z', z, y', y => by
    have e : Lc.linesPassObj cpM τ (z', y') (y, z) = ∑ f, Lc.linesPassObj cpM (Fin.init τ)
        (z', (Fin.init y' : Lc.LinesTup (Fin.init τ))) ((Fin.init y : Lc.LinesTup (Fin.init τ)), f) *
          cpM (τ (Fin.last p)) (f, y' (Fin.last p)) (y (Fin.last p), z) := by
      change ∑ m, _ = _
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_symm_apply,
        Equiv.prodAssoc_apply, id, Matrix.one_apply, snocLines_fst, snocLines_snd, Prod.map, Equiv.refl_apply]
      exact sum_collapse _ _ _ _
    rw [e, lineObjCable]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [linesPassObj_apply cp hcp (Fin.init τ) z' f (Fin.init y') (Fin.init y), hcp, mul_comm]
    rfl

end LineCoords

section BlockPass

variable {L : ExactFieldPresentation} (D : RecordDatum L) {P : Type} [Fintype P] [DecidableEq P]
  (sortP : P → D.sorts) (T : Type) [Fintype T] [DecidableEq T]

/-- **A reference with its block passes a carrier**, on the numbered coordinates: `lineLetterCable FP cp`. -/
def lineBlockPassMat {Y : Type} [Fintype Y] [DecidableEq Y] (FP : Matrix (Y × T) (T × Y) ℂ)
    (cp : Y → P → P → Y → ℂ) {p : ℕ} (τ : Fin p → D.sorts) :
    Matrix (Y × Fin (Fintype.card (SlotPB D sortP (T := T) τ)))
      (Fin (Fintype.card (SlotPB D sortP (T := T) τ)) × Y) ℂ :=
  fun a b => lineLetterCable FP cp p a.1 (slotPB D sortP τ a.2).1 (slotPB D sortP τ a.2).2.1 (slotPB D sortP τ b.1).1
    (slotPB D sortP τ b.1).2.1 b.2

end BlockPass

namespace LinesPlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinesPlacement D sortP (Rp := Rp))
  {Y : Type} [Fintype Y] [DecidableEq Y] {Yw : Word (Letter Rp)} {χY : Matrix (Fin (len Yw) → Fin qP ⊕ Fin qP) Y ℂ}
  (isoY : χYᴴ * χY = 1)
  (wireY : (1 : Matrix Y Y ℂ) ∈ Rp.currentCodeMapBank (shores Yw) (shores Yw) (currents Yw) (currents Yw) χY χY)
  (cpM : ∀ s, Matrix (Y × Lp.LineX s) (Lp.LineX s × Y) ℂ)
  (passY : ∀ s, cpM s ∈ Rp.currentCodeMapBank (Fin.append (shores (Lp.lineWord s)) (shores Yw))
    (Fin.append (shores Yw) (shores (Lp.lineWord s))) (Fin.append (currents (Lp.lineWord s)) (currents Yw))
    (Fin.append (currents Yw) (currents (Lp.lineWord s))) (orderedProductChart (Lp.lineChart s) χY)
    (orderedProductChart χY (Lp.lineChart s)))

include isoY wireY passY in
/-- **A block of lines passes a carrier** (Lemma 13.19): a member at the line chart beside the carrier chart. -/
theorem linesPassObj_mem : ∀ {p : ℕ} (τ : Fin p → D.sorts),
    Lp.linesPassObj cpM τ ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.linesWord τ)) (shores Yw)) (Fin.append (shores Yw) (shores (Lp.linesWord τ)))
      (Fin.append (currents (Lp.linesWord τ)) (currents Yw)) (Fin.append (currents Yw) (currents (Lp.linesWord τ)))
      (orderedProductChart (Lp.linesChart τ) χY) (orderedProductChart χY (Lp.linesChart τ))
  | 0, τ => by
    let e : Lp.LinesTup τ ≃ Unit := ⟨fun _ => (), fun _ i => i.elim0, fun _ => funext fun i => i.elim0, fun _ => rfl⟩
    have r := Rp.currentCodeMapBank_recastCuts
      (u' := Fin.append (shores (Lp.linesWord τ)) (shores Yw))
      (v' := Fin.append (shores Yw) (shores (Lp.linesWord τ)))
      (p' := Fin.append (currents (Lp.linesWord τ)) (currents Yw))
      (q' := Fin.append (currents Yw) (currents (Lp.linesWord τ)))
      (A' := orderedProductChart (Lp.linesChart τ) χY)
      (B' := orderedProductChart χY (Lp.linesChart τ)) wireY (Nat.zero_add _) rfl
      (Fine.append_emptyLeft _ _) (Fine.append_emptyRight _ _) (Fine.append_emptyLeft _ _)
      (Fine.append_emptyRight _ _)
      ((Equiv.punitProd _).symm.trans ((e.symm).prodCongr (Equiv.refl _))).symm
      (((Equiv.prodPUnit _).symm.trans ((Equiv.refl _).prodCongr e.symm))).symm
      (by
        ext z ⟨u, f⟩
        change χY _ f = 1 * χY _ f
        rw [one_mul]
        congr 1
        funext i
        change z (Fin.cast _ i) = z (Fin.natAdd (len (Lp.linesWord τ)) i)
        congr 1
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_natAdd]
        change (i : ℕ) = 0 + i
        omega)
      (by
        ext z ⟨f, u⟩
        change χY _ f = χY _ f * 1
        rw [mul_one]
        rfl)
    refine (congrArg (· ∈ _) ?_).mpr r
    ext ⟨f', u'⟩ ⟨u, f⟩
    simp only [LineCoords.linesPassObj, Matrix.submatrix_apply, Matrix.one_apply]
    rfl
  | p + 1, τ => by
    have m1 := Rp.currentCodeMapBank_assocOutputLeft (Rp.currentCodeMapBank_assocInputLeft
      (Rp.currentCodeMapBank_parallel (Lp.linesChart_wire (Fin.init τ)) (passY (τ (Fin.last p)))))
    have m2 := Rp.currentCodeMapBank_assocOutputRight
      (Rp.currentCodeMapBank_parallel (linesPassObj_mem (Fin.init τ)) (Lp.lineWire (τ (Fin.last p))))
    have m := Rp.currentCodeMapBank_series (by
      convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ (Lp.linesChart_iso (Fin.init τ))
        isoY) (Lp.lineIso (τ (Fin.last p)))) m1 m2
    have r := Rp.currentCodeMapBank_recastCuts
      (u' := Fin.append (shores (Lp.linesWord τ)) (shores Yw))
      (v' := Fin.append (shores Yw) (shores (Lp.linesWord τ)))
      (p' := Fin.append (currents (Lp.linesWord τ)) (currents Yw))
      (q' := Fin.append (currents Yw) (currents (Lp.linesWord τ)))
      (A' := orderedProductChart (Lp.linesChart τ) χY)
      (B' := orderedProductChart χY (Lp.linesChart τ)) m rfl rfl
      (congrArg (fun w => Fin.append w (shores Yw))
        (shores_tensor (Lp.linesWord (Fin.init τ)) (Lp.lineWord (τ (Fin.last p)))).symm)
      (congrArg (Fin.append (shores Yw))
        (shores_tensor (Lp.linesWord (Fin.init τ)) (Lp.lineWord (τ (Fin.last p)))).symm)
      (congrArg (fun w => Fin.append w (currents Yw))
        (currents_tensor (Lp.linesWord (Fin.init τ)) (Lp.lineWord (τ (Fin.last p)))).symm)
      (congrArg (Fin.append (currents Yw))
        (currents_tensor (Lp.linesWord (Fin.init τ)) (Lp.lineWord (τ (Fin.last p)))).symm)
      ((Lp.snocLines τ).prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr (Lp.snocLines τ))
      (by ext z x; rfl) (by ext z x; rfl)
    exact r

end LinesPlacement

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp))
  {Y : Type} [Fintype Y] [DecidableEq Y] {Yw : Word (Letter Rp)} {χY : Matrix (Fin (len Yw) → Fin qP ⊕ Fin qP) Y ℂ}
  (isoY : χYᴴ * χY = 1)
  (wireY : (1 : Matrix Y Y ℂ) ∈ Rp.currentCodeMapBank (shores Yw) (shores Yw) (currents Yw) (currents Yw) χY χY)
  (cpM : ∀ s, Matrix (Y × Lp.LineX s) (Lp.LineX s × Y) ℂ)
  (passY : ∀ s, cpM s ∈ Rp.currentCodeMapBank (Fin.append (shores (Lp.lineWord s)) (shores Yw))
    (Fin.append (shores Yw) (shores (Lp.lineWord s))) (Fin.append (currents (Lp.lineWord s)) (currents Yw))
    (Fin.append (currents Yw) (currents (Lp.lineWord s))) (orderedProductChart (Lp.lineChart s) χY)
    (orderedProductChart χY (Lp.lineChart s)))

include isoY wireY passY in
/-- **A reference with its block passes a carrier** (Lemma 13.19): the lines pass the carrier, the last line first,
then the frame. A member at the block chart beside the carrier chart, when the frame passage `FP` is a member at the
frame chart beside the carrier chart. -/
theorem blockPass_mem (cp : Y → P → P → Y → ℂ) (hcp : ∀ s a b, cpM s a b = cp a.1 (Lp.linePt a.2) (Lp.linePt b.1) b.2)
    (FP : Matrix (Y × T) (T × Y) ℂ)
    (passF : FP ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores Yw))
      (Fin.append (shores Yw) (shores Lp.frameWord)) (Fin.append (currents Lp.frameWord) (currents Yw))
      (Fin.append (currents Yw) (currents Lp.frameWord)) (orderedProductChart Lp.frameChart χY)
      (orderedProductChart χY Lp.frameChart))
    {p : ℕ} (τ : Fin p → D.sorts) :
    lineBlockPassMat D sortP T FP cp τ ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.blockWord τ)) (shores Yw)) (Fin.append (shores Yw) (shores (Lp.blockWord τ)))
      (Fin.append (currents (Lp.blockWord τ)) (currents Yw))
      (Fin.append (currents Yw) (currents (Lp.blockWord τ)))
      (orderedProductChart (Lp.blockChart τ) χY) (orderedProductChart χY (Lp.blockChart τ)) := by
  have S1 := Rp.currentCodeMapBank_assocOutputLeft (Rp.currentCodeMapBank_assocInputLeft
    (Rp.currentCodeMapBank_parallel Lp.frame_wire (Lp.linesPassObj_mem isoY wireY cpM passY τ)))
  have S2 := Rp.currentCodeMapBank_assocOutputRight (Rp.currentCodeMapBank_parallel passF (Lp.linesChart_wire τ))
  have M := Rp.currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ Lp.frame_iso isoY)
      (Lp.linesChart_iso τ)) S1 S2
  have r := Rp.currentCodeMapBank_recastCuts
    (u' := Fin.append (shores (Lp.blockWord τ)) (shores Yw))
    (v' := Fin.append (shores Yw) (shores (Lp.blockWord τ)))
    (p' := Fin.append (currents (Lp.blockWord τ)) (currents Yw))
    (q' := Fin.append (currents Yw) (currents (Lp.blockWord τ)))
    (A' := orderedProductChart (Lp.blockChart τ) χY) (B' := orderedProductChart χY (Lp.blockChart τ)) M rfl rfl
    (congrArg (fun w => Fin.append w (shores Yw)) (shores_tensor _ _).symm)
    (congrArg (Fin.append (shores Yw)) (shores_tensor _ _).symm)
    (congrArg (fun w => Fin.append w (currents Yw)) (currents_tensor _ _).symm)
    (congrArg (Fin.append (currents Yw)) (currents_tensor _ _).symm)
    ((Lp.blockEquiv τ).prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr (Lp.blockEquiv τ))
    (by ext z x; rfl) (by ext z x; rfl)
  refine (congrArg (· ∈ _) ?_).mpr r
  ext ⟨y', a'⟩ ⟨a, y⟩
  rw [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.prodCongr_apply, Prod.map, Prod.map, Equiv.refl_apply,
    Equiv.refl_apply]
  refine Eq.trans ?_ (blockPass_apply_gen _ _ _ _ _ _ _ _).symm
  change lineLetterCable FP cp p y' _ _ _ _ y = _
  rw [lineLetterCable_split]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Lp.linesPassObj_apply cpM cp hcp, mul_comm]
  congr 2 <;> exact funext fun l => (Lp.pointsLines_pt _ _ _).symm

end LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {Y : Type} [Fintype Y]
  [DecidableEq Y] (P : F.Carrier Y)

/-- **A block of lines passes a carrier**, the last line first: from the lines followed by the carrier to the carrier
followed by the lines. -/
def linesPassObj : ∀ {p : ℕ} (τ : Fin p → D.sorts), Matrix (Y × F.Tup τ) (F.Tup τ × Y) ℂ
  | 0, _ => fun a b => if a.1 = b.2 then 1 else 0
  | _ + 1, τ =>
    ((((linesPassObj (Fin.init τ)) ⊗ₖ (1 : Matrix (F.X (τ (Fin.last _))) (F.X (τ (Fin.last _))) ℂ)).submatrix
        (Equiv.prodAssoc Y (F.Tup (Fin.init τ)) (F.X (τ (Fin.last _)))).symm id) *
      (((1 : Matrix (F.Tup (Fin.init τ)) (F.Tup (Fin.init τ)) ℂ) ⊗ₖ P.pass (τ (Fin.last _))).submatrix
        (Equiv.prodAssoc (F.Tup (Fin.init τ)) Y (F.X (τ (Fin.last _))))
        (Equiv.prodAssoc (F.Tup (Fin.init τ)) (F.X (τ (Fin.last _))) Y))).submatrix
      (Prod.map id (SlotPlacementData.snocTup τ)) (Prod.map (SlotPlacementData.snocTup τ) id)

/-- **A block of code lines passes a carrier as the lines of the points pass it.** -/
theorem codeLineCoords_linesPassObj : ∀ {p : ℕ} (τ : Fin p → D.sorts),
    (codeLineCoords D F).linesPassObj P.pass τ = linesPassObj P τ
  | 0, _ => rfl
  | p + 1, τ => by
    have ih := codeLineCoords_linesPassObj (Fin.init τ)
    simp only [LineCoords.linesPassObj, linesPassObj, ih]
    rfl

/-- **The lines pass a carrier on the points**, the last line first. -/
def linesCable : (p : ℕ) → Y → (Fin p → F.Pt) → (Fin p → F.Pt) → Y → ℂ
  | 0, y', _, _, y => if y' = y then 1 else 0
  | p + 1, y', x', x, y => ∑ y₁, pointPass P y₁ (x' (Fin.last p)) (x (Fin.last p)) y *
      linesCable p y' (Fin.init x') (Fin.init x) y₁

/-- `linesCable` is the cable of the passage of the points. -/
theorem linesCable_eq_line : ∀ p, linesCable P p = lineObjCable (pointPass P) p
  | 0 => rfl
  | p + 1 => by
    funext y' x' x y
    simp only [linesCable, lineObjCable, linesCable_eq_line p]

/-- The point passage at two points of the same sort is the passage of that sort. -/
theorem pointPass_same (s : D.sorts) (c' c : F.X s) (y' y : Y) :
    pointPass P y' ⟨s, c'⟩ ⟨s, c⟩ y = P.pass s (y', c') (c, y) := by
  simp only [pointPass, dite_true]
  rfl

/-- The passage of a block of codes is the cable of the point passages along its points. -/
theorem linesPassObj_apply : ∀ {p : ℕ} (τ : Fin p → D.sorts) (z' z : Y) (y' y : F.Tup τ),
    linesPassObj P τ (z', y') (y, z) = linesCable P p z' (fun l => ⟨τ l, y' l⟩) (fun l => ⟨τ l, y l⟩) z := by
  intro p τ z' z y' y
  rw [← codeLineCoords_linesPassObj, linesCable_eq_line]
  exact (codeLineCoords D F).linesPassObj_apply P.pass (pointPass P)
    (fun s a b => (pointPass_same P s a.2 b.1 a.1 b.2).symm) τ z' z y' y

variable {n : ℕ} (sort : Fin (n + 2) → D.sorts)

/-- `letterCable` is the cable of the frame passage and the passage of the points. -/
theorem letterCable_eq_line : ∀ p, letterCable sort P p = lineLetterCable (F.framePassage P sort) (pointPass P) p
  | 0 => rfl
  | p + 1 => by
    funext y' t' x' t x y
    simp only [letterCable, lineLetterCable, letterCable_eq_line p]

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} (S : SlotPlacementData D F (Rp := Rp))
  {Yw : Word (Letter Rp)} {χY : Matrix (Fin (len Yw) → Fin qP ⊕ Fin qP) Y ℂ} (isoY : χYᴴ * χY = 1)
  (wireY : (1 : Matrix Y Y ℂ) ∈ Rp.currentCodeMapBank (shores Yw) (shores Yw) (currents Yw) (currents Yw) χY χY)
  (passY : ∀ s, P.pass s ∈ Rp.currentCodeMapBank (Fin.append (shores (S.codeWord s)) (shores Yw))
    (Fin.append (shores Yw) (shores (S.codeWord s))) (Fin.append (currents (S.codeWord s)) (currents Yw))
    (Fin.append (currents Yw) (currents (S.codeWord s))) (orderedProductChart (S.codeChart s) χY)
    (orderedProductChart χY (S.codeChart s)))

namespace SlotPlacementData

include isoY wireY passY in
/-- **A block of lines passes a carrier** (Lemma 13.19): a member at the line chart beside the carrier chart. -/
theorem linesPassObj_mem : ∀ {p : ℕ} (τ : Fin p → D.sorts),
    linesPassObj P τ ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.linesWord τ)) (shores Yw)) (Fin.append (shores Yw) (shores (S.linesWord τ)))
      (Fin.append (currents (S.linesWord τ)) (currents Yw)) (Fin.append (currents Yw) (currents (S.linesWord τ)))
      (orderedProductChart (S.linesChart τ) χY) (orderedProductChart χY (S.linesChart τ)) := by
  intro p τ
  rw [← codeLineCoords_linesPassObj]
  exact S.toLines.linesPassObj_mem isoY wireY P.pass passY τ

/-- **A reference with its block passes a carrier**, on the numbered coordinates: `letterCable`. -/
def blockPassMat {p : ℕ} (τ : Fin p → D.sorts) :
    Matrix (Y × Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ)))
      (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ)) × Y) ℂ :=
  fun a b => letterCable sort P p a.1 (slotPB D (Sigma.fst : F.Pt → D.sorts) τ a.2).1
    (slotPB D (Sigma.fst : F.Pt → D.sorts) τ a.2).2.1 (slotPB D (Sigma.fst : F.Pt → D.sorts) τ b.1).1
    (slotPB D (Sigma.fst : F.Pt → D.sorts) τ b.1).2.1 b.2

/-- The passage of a reference with its block is the passage on the coordinates with the frame passage and the
passage of the points. -/
theorem blockPassMat_eq {p : ℕ} (τ : Fin p → D.sorts) :
    blockPassMat P sort τ =
      lineBlockPassMat D (Sigma.fst : F.Pt → D.sorts) (F.Tup sort) (F.framePassage P sort) (pointPass P) τ := by
  ext a b
  simp only [blockPassMat, lineBlockPassMat, letterCable_eq_line]

include isoY wireY passY in
/-- **A reference with its block passes a carrier** (Lemma 13.19): the lines pass the carrier, the last line first,
then the frame. A member at the block chart beside the carrier chart. -/
theorem blockPass_mem {p : ℕ} (τ : Fin p → D.sorts) :
    blockPassMat P sort τ ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.blockWord sort τ)) (shores Yw)) (Fin.append (shores Yw) (shores (S.blockWord sort τ)))
      (Fin.append (currents (S.blockWord sort τ)) (currents Yw))
      (Fin.append (currents Yw) (currents (S.blockWord sort τ)))
      (orderedProductChart (S.blockChart sort τ) χY) (orderedProductChart χY (S.blockChart sort τ)) := by
  rw [blockPassMat_eq]
  exact (S.toLine sort).blockPass_mem isoY wireY P.pass passY (pointPass P)
    (fun s a b => (pointPass_same P s a.2 b.1 a.1 b.2).symm) (F.framePassage P sort)
    (currentCodeMapBank_frameCable isoY wireY (fun i => S.codeWord (sort i))
      (fun i => S.codeChart (sort i)) (fun i => S.codeIso (sort i)) (fun i => S.codeWire (sort i))
      (fun i => P.pass (sort i)) (fun i => passY (sort i))) τ

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
