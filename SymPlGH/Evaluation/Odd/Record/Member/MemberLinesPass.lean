module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberCross
public import SymPlGH.Evaluation.Frames.SlotCablePassage

/-!
# A block of lines passes a frame, as a member

Lemmas 13.19 and 13.28 (crossings extend to words by cabling; on the full frame the factors are multiplied
slotwise, interleaved by the symmetries, the first block passing the second reference by code crossings).

At a placement of a member frame (lines with the last line outermost), the block of lines of sorts `τ` placed to the
left of the frame passes it (`LineCoords.linesPassFrame`): the last line passes first, by the passage of the lines of
its sort through the frame, then the first lines. It is a member when the passages of the lines of every sort are
(`LinePlacement.linesPassFrame_mem`), and its entries are the cable passage `lineCable` of the passage of the points
(`LineCoords.linesPassFrame_apply`).

At the placement of a code family the passage of a line is the adjoint of the frame passage through its code
(`linePassOf`, a member when the bank is closed under adjoints and the code crossings are members), and the entries
are `cablePass'` (`linesPassFrame_apply`).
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

/-- A triple sum against two Kronecker deltas collapses to the single sum `∑ f, G a₀ f * H f c₀`. -/
theorem sum_collapse {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq C]
    (G : A → B → ℂ) (H : B → C → ℂ) (a₀ : A) (c₀ : C) :
    ∑ x, ∑ x₁, ∑ x₂, (G x x₁ * if c₀ = x₂ then 1 else 0) * ((if x = a₀ then 1 else 0) * H x₁ x₂) =
      ∑ f, G a₀ f * H f c₀ := by
  rw [Fintype.sum_eq_single a₀ (fun x hx => by simp [hx])]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_eq_single c₀ (fun x hx => by simp [Ne.symm hx])]
  simp

namespace LineCoords

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} (Lc : LineCoords D sortP) {T : Type} [Fintype T] [DecidableEq T]
  (lpM : ∀ s, Matrix (T × Lc.LineX s) (Lc.LineX s × T) ℂ)

/-- **A block of lines passes the frame**, the last line first: from the lines followed by the frame to the frame
followed by the lines, by the passages `lpM` of the lines of each sort. -/
def linesPassFrame : ∀ {p : ℕ} (τ : Fin p → D.sorts), Matrix (T × Lc.LinesTup τ) (Lc.LinesTup τ × T) ℂ
  | 0, _ => fun a b => if a.1 = b.2 then 1 else 0
  | _ + 1, τ =>
    ((((linesPassFrame (Fin.init τ)) ⊗ₖ
        (1 : Matrix (Lc.LineX (τ (Fin.last _))) (Lc.LineX (τ (Fin.last _))) ℂ)).submatrix
        (Equiv.prodAssoc T (Lc.LinesTup (Fin.init τ)) (Lc.LineX (τ (Fin.last _)))).symm id) *
      (((1 : Matrix (Lc.LinesTup (Fin.init τ)) (Lc.LinesTup (Fin.init τ)) ℂ) ⊗ₖ lpM (τ (Fin.last _))).submatrix
        (Equiv.prodAssoc (Lc.LinesTup (Fin.init τ)) T (Lc.LineX (τ (Fin.last _))))
        (Equiv.prodAssoc (Lc.LinesTup (Fin.init τ)) (Lc.LineX (τ (Fin.last _))) T))).submatrix
      (Prod.map id (Lc.snocLines τ)) (Prod.map (Lc.snocLines τ) id)

/-- **The entries of the passage of a block of lines through the frame are `lineCable`** of the passage of the
points, when the passages of the lines read the passage of their points. -/
theorem linesPassFrame_apply (lp : P → T → P → T → ℂ)
    (hlp : ∀ s a b, lpM s a b = lp (Lc.linePt a.2) a.1 (Lc.linePt b.1) b.2) :
    ∀ {p : ℕ} (τ : Fin p → D.sorts) (t' t : T) (y' y : Lc.LinesTup τ),
      Lc.linesPassFrame lpM τ (t', y') (y, t) =
        lineCable lp p (fun l => Lc.linePt (y' l)) t' (fun l => Lc.linePt (y l)) t
  | 0, τ, t', t, y', y => rfl
  | p + 1, τ, t', t, y', y => by
    have e : Lc.linesPassFrame lpM τ (t', y') (y, t) = ∑ f, Lc.linesPassFrame lpM (Fin.init τ)
        (t', (Fin.init y' : Lc.LinesTup (Fin.init τ))) ((Fin.init y : Lc.LinesTup (Fin.init τ)), f) *
          lpM (τ (Fin.last p)) (f, y' (Fin.last p)) (y (Fin.last p), t) := by
      change ∑ m, _ = _
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_symm_apply,
        Equiv.prodAssoc_apply, id, Matrix.one_apply, snocLines_fst, snocLines_snd, Prod.map, Equiv.refl_apply]
      exact sum_collapse _ _ _ _
    rw [e, lineCable]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [linesPassFrame_apply lp hlp (Fin.init τ) t' f (Fin.init y') (Fin.init y), hlp, mul_comm]
    rfl

end LineCoords

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp))
  (lpM : ∀ s, Matrix (T × Lp.LineX s) (Lp.LineX s × T) ℂ)
  (pass : ∀ s, lpM s ∈ Rp.currentCodeMapBank
    (Fin.append (shores (Lp.lineWord s)) (shores Lp.frameWord))
    (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord s)))
    (Fin.append (currents (Lp.lineWord s)) (currents Lp.frameWord))
    (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord s)))
    (orderedProductChart (Lp.lineChart s) Lp.frameChart) (orderedProductChart Lp.frameChart (Lp.lineChart s)))

include pass in
/-- **A block of lines passes the frame** (Lemma 13.28): a member at the line chart beside the frame chart, when the
passages of the lines of every sort are. -/
theorem linesPassFrame_mem : ∀ {p : ℕ} (τ : Fin p → D.sorts),
    Lp.linesPassFrame lpM τ ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.linesWord τ)) (shores Lp.frameWord))
      (Fin.append (shores Lp.frameWord) (shores (Lp.linesWord τ)))
      (Fin.append (currents (Lp.linesWord τ)) (currents Lp.frameWord))
      (Fin.append (currents Lp.frameWord) (currents (Lp.linesWord τ)))
      (orderedProductChart (Lp.linesChart τ) Lp.frameChart)
      (orderedProductChart Lp.frameChart (Lp.linesChart τ))
  | 0, τ => by
    let e : Lp.LinesTup τ ≃ Unit := ⟨fun _ => (), fun _ i => i.elim0, fun _ => funext fun i => i.elim0, fun _ => rfl⟩
    have r := Rp.currentCodeMapBank_recastCuts
      (u' := Fin.append (shores (Lp.linesWord τ)) (shores Lp.frameWord))
      (v' := Fin.append (shores Lp.frameWord) (shores (Lp.linesWord τ)))
      (p' := Fin.append (currents (Lp.linesWord τ)) (currents Lp.frameWord))
      (q' := Fin.append (currents Lp.frameWord) (currents (Lp.linesWord τ)))
      (A' := orderedProductChart (Lp.linesChart τ) Lp.frameChart)
      (B' := orderedProductChart Lp.frameChart (Lp.linesChart τ)) Lp.frame_wire (Nat.zero_add _) rfl
      (Fine.append_emptyLeft _ _) (Fine.append_emptyRight _ _) (Fine.append_emptyLeft _ _)
      (Fine.append_emptyRight _ _)
      ((Equiv.punitProd _).symm.trans ((e.symm).prodCongr (Equiv.refl _))).symm
      (((Equiv.prodPUnit _).symm.trans ((Equiv.refl _).prodCongr e.symm))).symm
      (by
        ext z ⟨u, f⟩
        change Lp.frameChart _ f = 1 * Lp.frameChart _ f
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
        change Lp.frameChart _ f = Lp.frameChart _ f * 1
        rw [mul_one]
        rfl)
    refine (congrArg (· ∈ _) ?_).mpr r
    ext ⟨f', u'⟩ ⟨u, f⟩
    simp only [LineCoords.linesPassFrame, Matrix.submatrix_apply, Matrix.one_apply]
    rfl
  | p + 1, τ => by
    have m1 := Rp.currentCodeMapBank_assocOutputLeft (Rp.currentCodeMapBank_assocInputLeft
      (Rp.currentCodeMapBank_parallel (Lp.linesChart_wire (Fin.init τ)) (pass (τ (Fin.last p)))))
    have m2 := Rp.currentCodeMapBank_assocOutputRight
      (Rp.currentCodeMapBank_parallel (linesPassFrame_mem (Fin.init τ)) (Lp.lineWire (τ (Fin.last p))))
    have m := Rp.currentCodeMapBank_series (by
      convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ (Lp.linesChart_iso (Fin.init τ))
        Lp.frame_iso) (Lp.lineIso (τ (Fin.last p)))) m1 m2
    have r := Rp.currentCodeMapBank_recastCuts
      (u' := Fin.append (shores (Lp.linesWord τ)) (shores Lp.frameWord))
      (v' := Fin.append (shores Lp.frameWord) (shores (Lp.linesWord τ)))
      (p' := Fin.append (currents (Lp.linesWord τ)) (currents Lp.frameWord))
      (q' := Fin.append (currents Lp.frameWord) (currents (Lp.linesWord τ)))
      (A' := orderedProductChart (Lp.linesChart τ) Lp.frameChart)
      (B' := orderedProductChart Lp.frameChart (Lp.linesChart τ)) m rfl rfl
      (congrArg (fun w => Fin.append w (shores Lp.frameWord))
        (shores_tensor (Lp.linesWord (Fin.init τ)) (Lp.lineWord (τ (Fin.last p)))).symm)
      (congrArg (Fin.append (shores Lp.frameWord))
        (shores_tensor (Lp.linesWord (Fin.init τ)) (Lp.lineWord (τ (Fin.last p)))).symm)
      (congrArg (fun w => Fin.append w (currents Lp.frameWord))
        (currents_tensor (Lp.linesWord (Fin.init τ)) (Lp.lineWord (τ (Fin.last p)))).symm)
      (congrArg (Fin.append (currents Lp.frameWord))
        (currents_tensor (Lp.linesWord (Fin.init τ)) (Lp.lineWord (τ (Fin.last p)))).symm)
      ((Lp.snocLines τ).prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr (Lp.snocLines τ))
      (by ext z x; rfl) (by ext z x; rfl)
    exact r

end LinePlacement

/-! ## The passage of the code lines at the placement of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts)

/-- **A block of lines passes the frame**, the last line first: from the lines followed by the frame to the frame
followed by the lines. -/
def linesPassFrame : ∀ {p : ℕ} (τ : Fin p → D.sorts),
    Matrix (F.Tup sort × F.Tup τ) (F.Tup τ × F.Tup sort) ℂ
  | 0, _ => fun a b => if a.1 = b.2 then 1 else 0
  | _ + 1, τ =>
    ((((linesPassFrame (Fin.init τ)) ⊗ₖ (1 : Matrix (F.X (τ (Fin.last _))) (F.X (τ (Fin.last _))) ℂ)).submatrix
        (Equiv.prodAssoc (F.Tup sort) (F.Tup (Fin.init τ)) (F.X (τ (Fin.last _)))).symm id) *
      (((1 : Matrix (F.Tup (Fin.init τ)) (F.Tup (Fin.init τ)) ℂ) ⊗ₖ
        linePassOf (F := F) (sort := sort) (τ (Fin.last _))).submatrix
        (Equiv.prodAssoc (F.Tup (Fin.init τ)) (F.Tup sort) (F.X (τ (Fin.last _))))
        (Equiv.prodAssoc (F.Tup (Fin.init τ)) (F.X (τ (Fin.last _))) (F.Tup sort)))).submatrix
      (Prod.map id (SlotPlacementData.snocTup τ)) (Prod.map (SlotPlacementData.snocTup τ) id)

/-- **The passage of a block of code lines through the frame is the passage of the lines of the points.** -/
theorem codeLineCoords_linesPassFrame : ∀ {p : ℕ} (τ : Fin p → D.sorts),
    (codeLineCoords D F).linesPassFrame (linePassOf (F := F) (sort := sort)) τ = linesPassFrame sort τ
  | 0, _ => rfl
  | p + 1, τ => by
    have ih := codeLineCoords_linesPassFrame (Fin.init τ)
    simp only [LineCoords.linesPassFrame, linesPassFrame, ih]
    rfl

/-- The line passage of the family at two points of the same sort is the passage of that sort. -/
theorem linePass_same (s : D.sorts) (c' c : F.X s) (t' t : F.Tup sort) :
    F.linePass sort ⟨s, c'⟩ t' ⟨s, c⟩ t = linePassOf (F := F) (sort := sort) s (t', c') (c, t) := by
  simp only [linePass, dite_true]
  rfl

/-- `cablePass'` is the cable passage of the passage of the points. -/
theorem cablePass'_eq_lineCable : ∀ p, F.cablePass' sort p = lineCable (F.linePass sort) p
  | 0 => rfl
  | p + 1 => by
    funext x' t' x t
    simp only [cablePass', lineCable, cablePass'_eq_lineCable p]

/-- **The entries of the passage of a block of lines through the frame are `cablePass'`** on the points. -/
theorem linesPassFrame_apply : ∀ {p : ℕ} (τ : Fin p → D.sorts) (t' t : F.Tup sort) (y' y : F.Tup τ),
    linesPassFrame sort τ (t', y') (y, t) = F.cablePass' sort p (fun l => ⟨τ l, y' l⟩) t' (fun l => ⟨τ l, y l⟩) t := by
  intro p τ t' t y' y
  rw [← codeLineCoords_linesPassFrame, cablePass'_eq_lineCable]
  exact (codeLineCoords D F).linesPassFrame_apply _ (F.linePass sort)
    (fun s a b => (linePass_same sort s a.2 b.1 a.1 b.2).symm) τ t' t y' y

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} (S : SlotPlacementData D F (Rp := Rp))

namespace SlotPlacementData

variable (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
  (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
  (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
  (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
  (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
  (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (adj : Rp.AdjointClosed)

include cross adj in
/-- **A line passes the frame** (Lemma 13.28): the adjoint of the frame passage through the code of the line. -/
theorem linePassOf_mem (s : D.sorts) : linePassOf (F := F) (sort := sort) s ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.frameWord sort)))
    (Fin.append (shores (S.frameWord sort)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.frameWord sort)))
    (Fin.append (currents (S.frameWord sort)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.frameChart sort))
    (orderedProductChart (S.frameChart sort) (S.codeChart s)) :=
  adj (currentCodeMapBank_frameCable (S.codeIso s) (S.codeWire s) (fun i => S.codeWord (sort i))
    (fun i => S.codeChart (sort i)) (fun i => S.codeIso (sort i)) (fun i => S.codeWire (sort i))
    (fun i => (F.lineCarrier s).pass (sort i)) (fun i => cross (sort i) s))

include cross adj in
/-- **A block of lines passes the frame** (Lemma 13.28): a member at the line chart beside the frame chart. -/
theorem linesPassFrame_mem : ∀ {p : ℕ} (τ : Fin p → D.sorts),
    linesPassFrame sort τ ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.linesWord τ)) (shores (S.frameWord sort)))
      (Fin.append (shores (S.frameWord sort)) (shores (S.linesWord τ)))
      (Fin.append (currents (S.linesWord τ)) (currents (S.frameWord sort)))
      (Fin.append (currents (S.frameWord sort)) (currents (S.linesWord τ)))
      (orderedProductChart (S.linesChart τ) (S.frameChart sort))
      (orderedProductChart (S.frameChart sort) (S.linesChart τ)) := by
  intro p τ
  rw [← codeLineCoords_linesPassFrame]
  exact (S.toLine sort).linesPassFrame_mem _ (S.linePassOf_mem sort cross adj) τ

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
