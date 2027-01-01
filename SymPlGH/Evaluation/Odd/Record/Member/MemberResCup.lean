module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootFrame
public import SymPlGH.Evaluation.Odd.Record.Member.MemberLinesAppend
public import SymPlGH.Evaluation.Frames.FrameOperationsBank
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResCup

/-!
# The code cups of the labelled resolution, as members

Lemma 13.27 (the resolution by code cups), Lemma 13.19 (the merges `β_j`).

At a placement of the member frame (`LinePlacement`), a cup of a line of the sort `s` with the cup weights `cup` on
the line coordinates (`LineCoords.cupMat`), its right end merged into the frame from the left by the frame maps `fL` of
the points (`LineCoords.leftMergeOf`), is a member from the frame to a new line beside the frame
(`LineCoords.cupLeftMat`, `LinePlacement.cupLeft_mem`). Repeating it for lines of the sorts `ρ`, the line of index `0`
first, gives the new lines beside the frame multiplied on the left by the cup-weighted ordered products of the merges
(`LineCoords.cupsLeftMat`, `LinePlacement.cupsLeft_mem`, `LineCoords.cupsLeftMat_apply`). Next to the identities of the
two blocks these are the member `lineCupsPB` (`LinePlacement.placement_cups`), when the cup weights vanish between
sorts. At the member frame of a merged frame, with the merges of the moved line coordinates into the places `b`, they
are the moved cups of the labelled resolution (`mergedMovedCupPB_eq_line`, `LinePlacement.placement_movedCups`).

At the placement of a code family the cups are diagonal (`SlotPlacementData.copyCup_mem`) and the merges are the left
multiplications of the frame by the literal states of the points at the slots (`leftMergeAt`): the cup merged into a
slot (`cupMergeMat`, `cupMerge_mem`; in entries `frameLeftState (litSlotState c j)`), the cups of the slots `b`
(`cupsMat`, `slotCups_mem`) and the code cups of the labelled resolution (`placement_res`) are instances.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- The ordered product read from the last factor: `f (last) * ⋯ * f 0`. -/
theorem revProd_last {α : Type} [Fintype α] [DecidableEq α] : ∀ {W : ℕ} (f : Fin (W + 1) → Matrix α α ℂ),
    revProd f = f (Fin.last W) * revProd (Fin.init f)
  | 0, f => by
    rw [revProd_succ]
    change (1 : Matrix α α ℂ) * f 0 = f 0 * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  | W + 1, f => by
    show revProd (Fin.tail f) * f 0 = f (Fin.last (W + 1)) * (revProd (Fin.tail (Fin.init f)) * Fin.init f 0)
    rw [revProd_last (Fin.tail f), Matrix.mul_assoc]
    rfl

/-! ## Cups merged into the frame from the left, on line coordinates -/

namespace LineCoords

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} (Lc : LineCoords D sortP)

/-- The point of a line coordinate determines the coordinate. -/
theorem linePt_inj {s : D.sorts} {x x' : Lc.LineX s} : Lc.linePt x = Lc.linePt x' ↔ x = x' :=
  ⟨fun h => (Lc.lineEquiv s).symm.injective (Subtype.ext h), fun h => h ▸ rfl⟩

/-- **A sum vanishing off the typed tuples is the sum over the tuples of line coordinates.** -/
theorem sum_typed {W : ℕ} (ρ : Fin W → D.sorts) (G : (Fin W → P) → ℂ)
    (hG : ∀ c, (¬ ∀ j, sortP (c j) = ρ j) → G c = 0) :
    ∑ c : Fin W → P, G c = ∑ c : Lc.LinesTup ρ, G (fun j => Lc.linePt (c j)) := by
  rw [← sum_subtype_of_vanish (fun c : Fin W → P => ∀ j, sortP (c j) = ρ j) G hG]
  rw [← (Lc.pointsLines ρ).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Lc.pointsLines_pt]

/-- **Summing over the last lines of a join** picks the last lines of the joined tuple. -/
theorem sum_linesAppendMat_second {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts)
    (y' : Lc.LinesTup (Fin.append τ₁ τ₂)) (y₁ : Lc.LinesTup τ₁) (g : Lc.LinesTup τ₂ → ℂ) :
    ∑ y₂, Lc.linesAppendMat τ₁ τ₂ (Fin.append τ₁ τ₂) y' (y₁, y₂) * g y₂ =
      if y₁ = Lc.firstTup τ₁ τ₂ y' then g (Lc.secondTup τ₁ τ₂ y') else 0 := by
  simp only [Lc.linesAppendMat_apply, ite_and, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_ite_eq']
    simp
  · simp

variable {T : Type} [Fintype T] [DecidableEq T] (cup : P → P → ℂ)

/-- **The cup of a line**: the cup weights on its line coordinates. -/
def cupMat (s : D.sorts) : Matrix (Lc.LineX s × Lc.LineX s) Unit ℂ :=
  Matrix.of fun xx _ => cup (Lc.linePt xx.1) (Lc.linePt xx.2)

/-- **A line of the sort `s` merged into the frame from the left** by the frame maps `fL` of its points. -/
def leftMergeOf (fL : P → Matrix T T ℂ) (s : D.sorts) : Matrix T (Lc.LineX s × T) ℂ :=
  Matrix.of fun t' xt => fL (Lc.linePt xt.1) t' xt.2

/-- **A cup of a line of the sort `s`, its right end merged into the frame from the left** by `fL`: the new line
beside the frame carries the left end. -/
def cupLeftMat (fL : P → Matrix T T ℂ) (s : D.sorts) : Matrix (Lc.LineX s × T) T ℂ :=
  Matrix.of fun xt t => ∑ x' : Lc.LineX s, cup (Lc.linePt xt.1) (Lc.linePt x') * fL (Lc.linePt x') xt.2 t

/-- With diagonal cup weights a cup merged from the left is the merge of the point of the new line. -/
theorem cupLeftMat_delta (fL : P → Matrix T T ℂ) (s : D.sorts) :
    Lc.cupLeftMat (fun c c' => if c = c' then (1 : ℂ) else 0) fL s =
      Matrix.of fun xt t => fL (Lc.linePt xt.1) xt.2 t := by
  ext ⟨x, t'⟩ t
  simp only [cupLeftMat, Matrix.of_apply, Lc.linePt_inj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **The cups of the lines of the sorts `ρ`, merged from the left by `fL`**, the line of index `0` first: the new
lines beside the frame. -/
def cupsLeftMat : ∀ {W : ℕ} (ρ : Fin W → D.sorts), (Fin W → P → Matrix T T ℂ) → Matrix (Lc.LinesTup ρ × T) T ℂ
  | 0, _, _ => Matrix.of fun yt t => (1 : Matrix T T ℂ) yt.2 t
  | _ + 1, ρ, fL => Matrix.of fun yt t => ∑ t'',
      Lc.cupLeftMat cup (fL (Fin.last _)) (ρ (Fin.last _)) (yt.1 (Fin.last _), yt.2) t'' *
        cupsLeftMat (Fin.init ρ) (Fin.init fL) (Fin.init yt.1, t'') t

/-- **The cups merged from the left, entrywise**: the cup-weighted ordered products of the left merges, the line of
index `0` merged first. -/
theorem cupsLeftMat_apply : ∀ {W : ℕ} (ρ : Fin W → D.sorts) (fL : Fin W → P → Matrix T T ℂ) (y : Lc.LinesTup ρ)
    (t' t : T),
    Lc.cupsLeftMat cup ρ fL (y, t') t =
      ∑ c' : Lc.LinesTup ρ, (∏ j, cup (Lc.linePt (y j)) (Lc.linePt (c' j))) *
        revProd (fun j => fL j (Lc.linePt (c' j))) t' t
  | 0, ρ, fL, y, t', t => by
    have : Unique (Lc.LinesTup ρ) := ⟨⟨fun i => i.elim0⟩, fun _ => funext fun i => i.elim0⟩
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rfl
  | W + 1, ρ, fL, y, t', t => by
    have ih : ∀ t'', Lc.cupsLeftMat cup (Fin.init ρ) (Fin.init fL) (Fin.init y, t'') t =
        ∑ c' : Lc.LinesTup (Fin.init ρ), (∏ j, cup (Lc.linePt (y j.castSucc)) (Lc.linePt (c' j))) *
          revProd (fun j => fL j.castSucc (Lc.linePt (c' j))) t'' t :=
      fun t'' => cupsLeftMat_apply (Fin.init ρ) (Fin.init fL) (Fin.init y) t'' t
    show ∑ t'', Lc.cupLeftMat cup (fL (Fin.last W)) (ρ (Fin.last W)) (y (Fin.last W), t') t'' *
        Lc.cupsLeftMat cup (Fin.init ρ) (Fin.init fL) (Fin.init y, t'') t = _
    simp only [ih, cupLeftMat, Matrix.of_apply]
    rw [← (Lc.snocLines ρ).symm.sum_comp, Fintype.sum_prod_type]
    have hsnoc : ∀ (ci : Lc.LinesTup (Fin.init ρ)) (cl : Lc.LineX (ρ (Fin.last W))) (j : Fin W),
        (Lc.snocLines ρ).symm (ci, cl) (Fin.castSucc j) = ci j := fun ci cl j =>
      Fin.snoc_castSucc (α := fun i => Lc.LineX (ρ i)) (p := ci) (x := cl) j
    have hlast : ∀ (ci : Lc.LinesTup (Fin.init ρ)) (cl : Lc.LineX (ρ (Fin.last W))),
        (Lc.snocLines ρ).symm (ci, cl) (Fin.last W) = cl := fun ci cl =>
      Fin.snoc_last (α := fun i => Lc.LineX (ρ i)) (p := ci) (x := cl)
    have hprod : ∀ (ci : Lc.LinesTup (Fin.init ρ)) (cl : Lc.LineX (ρ (Fin.last W))),
        (∏ j, cup (Lc.linePt (y j)) (Lc.linePt ((Lc.snocLines ρ).symm (ci, cl) j))) =
          (∏ j : Fin W, cup (Lc.linePt (y j.castSucc)) (Lc.linePt (ci j))) *
            cup (Lc.linePt (y (Fin.last W))) (Lc.linePt cl) := by
      intro ci cl
      rw [Fin.prod_univ_castSucc, hlast]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact Finset.prod_congr rfl fun j _ =>
        congrArg (fun x => cup (Lc.linePt (y j.castSucc)) (Lc.linePt x)) (hsnoc ci cl j)
    have hrevF : ∀ (ci : Lc.LinesTup (Fin.init ρ)) (cl : Lc.LineX (ρ (Fin.last W))),
        revProd (fun j => fL j (Lc.linePt ((Lc.snocLines ρ).symm (ci, cl) j))) =
          fL (Fin.last W) (Lc.linePt cl) * revProd (fun j => fL j.castSucc (Lc.linePt (ci j))) := by
      intro ci cl
      rw [revProd_last, hlast]
      congr 1
      congr 1
      funext j
      exact congrArg (fun x => fL j.castSucc (Lc.linePt x)) (hsnoc ci cl j)
    simp only [hprod, hrevF, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ci _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun cl _ => ?_
    refine Finset.sum_congr rfl fun t'' _ => ?_
    ring

end LineCoords

/-! ## The cups of new lines next to two blocks -/

section LineCups

variable {L : ExactFieldPresentation} (D : RecordDatum L) {P : Type} [Fintype P] [DecidableEq P]
  (sortP : P → D.sorts) {T : Type} [Fintype T] [DecidableEq T] (cup : P → P → ℂ)

/-- **The cup-weighted left merges**: for the left ends `c` of the cups, the sum over their right ends `c'`, weighted
by the cups, of the ordered products of the left merges `fL j (c' j)`, the line `0` merged first. -/
def lineCupsFrame {W : ℕ} (fL : Fin W → P → Matrix T T ℂ) (c : Fin W → P) : Matrix T T ℂ :=
  ∑ c' : Fin W → P, (∏ j, cup (c j) (c' j)) • revProd (fun j => fL j (c' j))

/-- **The cups of new lines of the sorts `ρ` merged from the left by `fL`** on physical coordinates: the first block
gets one new last line for each index, carrying a line coordinate; the frame of the second reference is multiplied on
the left by the cup-weighted left merges; the first frame and the lines of the second block are unchanged. -/
def lineCupsMat {W p₁ p₂ : ℕ} (ρ : Fin W → D.sorts) (fL : Fin W → P → Matrix T T ℂ) (τ₁ : Fin p₁ → D.sorts)
    (τ₂ : Fin p₂ → D.sorts) :
    Matrix (SlotPB D sortP (T := T) (Fin.append τ₁ ρ) × SlotPB D sortP (T := T) τ₂)
      (SlotPB D sortP (T := T) τ₁ × SlotPB D sortP (T := T) τ₂) ℂ :=
  Matrix.of fun a a' =>
    if a.1.1 = a'.1.1 ∧ (fun i => a.1.2.1 (Fin.castAdd W i)) = a'.1.2.1 ∧ a.2.2.1 = a'.2.2.1 then
      lineCupsFrame cup fL (fun j => a.1.2.1 (Fin.natAdd p₁ j)) a.2.1 a'.2.1
    else 0

/-- The cups of new lines merged from the left on the numbered physical coordinates. -/
abbrev lineCupsPB {W p₁ p₂ : ℕ} (ρ : Fin W → D.sorts) (fL : Fin W → P → Matrix T T ℂ) (τ₁ : Fin p₁ → D.sorts)
    (τ₂ : Fin p₂ → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D sortP (T := T) (Fin.append τ₁ ρ))) ×
        Fin (Fintype.card (SlotPB D sortP (T := T) τ₂)))
      (Fin (Fintype.card (SlotPB D sortP (T := T) τ₁)) × Fin (Fintype.card (SlotPB D sortP (T := T) τ₂))) ℂ :=
  (lineCupsMat D sortP cup ρ fL τ₁ τ₂).submatrix (Prod.map (slotPB D sortP (Fin.append τ₁ ρ)) (slotPB D sortP τ₂))
    (Prod.map (slotPB D sortP τ₁) (slotPB D sortP τ₂))

/-- With diagonal cup weights the cup-weighted left merges are the ordered products of the merges of the left ends. -/
theorem lineCupsFrame_delta {W : ℕ} (fL : Fin W → P → Matrix T T ℂ) (c : Fin W → P) :
    lineCupsFrame (fun c c' : P => if c = c' then (1 : ℂ) else 0) fL c = revProd (fun j => fL j (c j)) := by
  unfold lineCupsFrame
  rw [Finset.sum_eq_single c (fun c' _ hc' => ?_) (by simp)]
  · rw [Finset.prod_eq_one (fun j _ => ite_eq_left rfl), one_smul]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hc'
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right fun e => hj e.symm), zero_smul]

end LineCups

/-! ## The cups as members at a placement of the member frame -/

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (cup : P → P → ℂ)

/-- **A cup merged into the frame from the left is a member** from the frame to the new line beside the frame, when
the cup of the line and the left merge are members. -/
theorem cupLeft_mem (fL : P → Matrix T T ℂ) (s : D.sorts)
    (cupL : Lp.cupMat cup s ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
      (Fin.append (shores (Lp.lineWord s)) (shores (Lp.lineWord s))) (currents (.empty : Word (Letter Rp)))
      (Fin.append (currents (Lp.lineWord s)) (currents (Lp.lineWord s))) (emptyChart qP)
      (orderedProductChart (Lp.lineChart s) (Lp.lineChart s)))
    (leftM : Lp.leftMergeOf fL s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s)) (shores Lp.frameWord)) (shores Lp.frameWord)
      (Fin.append (currents (Lp.lineWord s)) (currents Lp.frameWord)) (currents Lp.frameWord)
      (orderedProductChart (Lp.lineChart s) Lp.frameChart) Lp.frameChart) :
    Lp.cupLeftMat cup fL s ∈ Rp.currentCodeMapBank
      (shores Lp.frameWord) (Fin.append (shores (Lp.lineWord s)) (shores Lp.frameWord))
      (currents Lp.frameWord) (Fin.append (currents (Lp.lineWord s)) (currents Lp.frameWord))
      Lp.frameChart (orderedProductChart (Lp.lineChart s) Lp.frameChart) := by
  have pair := Rp.currentCodeMapBank_parallel cupL Lp.frame_wire
  have drop := bank_emptyInputLeft_drop _ _ pair
  have a1 := Rp.currentCodeMapBank_assocOutputRight drop
  have lm := Rp.currentCodeMapBank_parallel (Lp.lineWire s) leftM
  have ser := Rp.currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ (Lp.lineIso s)
      (orderedProductChart_isometry _ _ (Lp.lineIso s) Lp.frame_iso)) a1 lm
  refine (congrArg (· ∈ _) ?_).mp ser
  ext ⟨c, t'⟩ t
  simp only [LineCoords.cupLeftMat, LineCoords.leftMergeOf, LineCoords.cupMat, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type,
    Matrix.one_apply, id, Equiv.punitProd_symm_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single c (fun x hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
    simp [Ne.symm hx])]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Fintype.sum_eq_single t (fun u hu => by simp [hu])]
  simp only [ite_true]
  ring

/-- **The cups of the lines `ρ` merged from the left by `fL` are a member** from the frame to the new lines beside the
frame, when every cup merged into the frame is. -/
theorem cupsLeft_mem : ∀ {W : ℕ} (ρ : Fin W → D.sorts) (fL : Fin W → P → Matrix T T ℂ),
    (∀ j, Lp.cupLeftMat cup (fL j) (ρ j) ∈ Rp.currentCodeMapBank
      (shores Lp.frameWord) (Fin.append (shores (Lp.lineWord (ρ j))) (shores Lp.frameWord))
      (currents Lp.frameWord) (Fin.append (currents (Lp.lineWord (ρ j))) (currents Lp.frameWord))
      Lp.frameChart (orderedProductChart (Lp.lineChart (ρ j)) Lp.frameChart)) →
    Lp.cupsLeftMat cup ρ fL ∈ Rp.currentCodeMapBank (shores Lp.frameWord)
      (Fin.append (shores (Lp.linesWord ρ)) (shores Lp.frameWord))
      (currents Lp.frameWord) (Fin.append (currents (Lp.linesWord ρ)) (currents Lp.frameWord))
      Lp.frameChart (orderedProductChart (Lp.linesChart ρ) Lp.frameChart)
  | 0, ρ, _, _ => by
    let e : Lp.LinesTup ρ ≃ Unit :=
      ⟨fun _ => (), fun _ i => i.elim0, fun _ => funext fun i => i.elim0, fun _ => rfl⟩
    have h := bank_emptyOutputLeft (shores (.empty : Word (Letter Rp))) (currents (.empty : Word (Letter Rp)))
      Lp.frame_wire
    have r := Rp.currentCodeMapBank_recastCuts h rfl rfl rfl rfl rfl rfl (Equiv.refl _)
      (e.prodCongr (Equiv.refl _)) rfl (by ext z ⟨y, t⟩; rfl)
    refine (congrArg (· ∈ _) ?_).mp r
    ext ⟨y, t'⟩ t
    rfl
  | W + 1, ρ, fL, hstep => by
    have K := cupsLeft_mem (Fin.init ρ) (Fin.init fL) (fun j => hstep (Fin.castSucc j))
    have step := Rp.currentCodeMapBank_parallel (Lp.linesChart_wire (Fin.init ρ)) (hstep (Fin.last W))
    have ser := Rp.currentCodeMapBank_series (by
      convert orderedProductChart_isometry _ _ (Lp.linesChart_iso (Fin.init ρ)) Lp.frame_iso) K step
    have a := Rp.currentCodeMapBank_assocOutputLeft ser
    have r := Rp.currentCodeMapBank_recastCuts
      (u' := shores Lp.frameWord)
      (v' := Fin.append (shores (Lp.linesWord ρ)) (shores Lp.frameWord))
      (p' := currents Lp.frameWord)
      (q' := Fin.append (currents (Lp.linesWord ρ)) (currents Lp.frameWord))
      (A' := Lp.frameChart)
      (B' := orderedProductChart (Lp.linesChart ρ) Lp.frameChart) a rfl rfl rfl
      (congrArg (fun x => Fin.append x (shores Lp.frameWord)) (shores_tensor _ _).symm) rfl
      (congrArg (fun x => Fin.append x (currents Lp.frameWord)) (currents_tensor _ _).symm)
      (Equiv.refl _) ((Lp.snocLines ρ).prodCongr (Equiv.refl _))
      rfl (by ext z ⟨y, t⟩; rfl)
    refine (congrArg (· ∈ _) ?_).mp r
    ext ⟨y, t'⟩ t
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_apply,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, id, Fintype.sum_prod_type, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, LineCoords.cupsLeftMat, Matrix.of_apply]
    change (∑ x, ∑ x₁, if Fin.init y = x then
      Lp.cupLeftMat cup (fL (Fin.last W)) (ρ (Fin.last W)) (y (Fin.last W), t') x₁ *
        Lp.cupsLeftMat cup (Fin.init ρ) (Fin.init fL) (x, x₁) t else 0) = _
    rw [Fintype.sum_eq_single (Fin.init y) (fun x hx => Finset.sum_eq_zero fun _ _ => by
      rw [ite_eq_right_iff]; intro h; exact absurd h.symm hx)]
    simp only [ite_true]

/-- **The cups of new lines merged from the left are a member** next to two blocks (Lemma 13.27 rule 3): the cups of
lines of the sorts `ρ` with their right ends merged from the left by `fL` into the frame of the second reference, the
left ends joining the first block, when the cup weights vanish between sorts and every cup merged into the frame is a
member. -/
theorem placement_cups (hcupS : ∀ c c', sortP c ≠ sortP c' → cup c c' = 0) {W : ℕ} (ρ : Fin W → D.sorts)
    (fL : Fin W → P → Matrix T T ℂ)
    (step : ∀ j, Lp.cupLeftMat cup (fL j) (ρ j) ∈ Rp.currentCodeMapBank
      (shores Lp.frameWord) (Fin.append (shores (Lp.lineWord (ρ j))) (shores Lp.frameWord))
      (currents Lp.frameWord) (Fin.append (currents (Lp.lineWord (ρ j))) (currents Lp.frameWord))
      Lp.frameChart (orderedProductChart (Lp.lineChart (ρ j)) Lp.frameChart))
    {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    lineBankMem D sortP T Lp.placement (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.tensor (.letter (.inl ⟨p₁ + W, Fin.append τ₁ ρ⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (lineCupsPB D sortP cup ρ fL τ₁ τ₂) := by
  have T1 := Rp.currentCodeMapBank_parallel (Lp.cupsLeft_mem cup ρ fL step) (Lp.linesChart_wire τ₂)
  have T2 := Rp.currentCodeMapBank_assocOutputRight T1
  have wFL1 := Rp.currentCodeMapBank_parallel Lp.frame_wire (Lp.linesChart_wire τ₁)
  rw [Matrix.one_kronecker_one] at wFL1
  have T3 := Rp.currentCodeMapBank_parallel wFL1 T2
  have T4 := Rp.currentCodeMapBank_assocOutputLeft T3
  have A := Rp.currentCodeMapBank_parallel Lp.frame_wire (Lp.linesAppend_mem τ₁ ρ (Fin.append τ₁ ρ) (fun _ => rfl))
  have A' := Rp.currentCodeMapBank_assocInputLeft A
  have wFL2 := Rp.currentCodeMapBank_parallel Lp.frame_wire (Lp.linesChart_wire τ₂)
  rw [Matrix.one_kronecker_one] at wFL2
  have Q := Rp.currentCodeMapBank_parallel A' wFL2
  have T5 := Rp.currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _
      (orderedProductChart_isometry _ _ Lp.frame_iso (Lp.linesChart_iso τ₁)) (Lp.linesChart_iso ρ))
      (orderedProductChart_isometry _ _ Lp.frame_iso (Lp.linesChart_iso τ₂))) T4 Q
  refine lineBankMem_of_mem _ ?_
  have r := Rp.currentCodeMapBank_recastCuts
    (u' := shores (.tensor (Lp.blockWord τ₁) (Lp.blockWord τ₂)))
    (v' := shores (.tensor (Lp.blockWord (Fin.append τ₁ ρ)) (Lp.blockWord τ₂)))
    (p' := currents (.tensor (Lp.blockWord τ₁) (Lp.blockWord τ₂)))
    (q' := currents (.tensor (Lp.blockWord (Fin.append τ₁ ρ)) (Lp.blockWord τ₂)))
    (A' := orderedProductChart (Lp.blockChart τ₁) (Lp.blockChart τ₂))
    (B' := orderedProductChart (Lp.blockChart (Fin.append τ₁ ρ)) (Lp.blockChart τ₂)) T5 rfl rfl
    ((congrArg₂ Fin.append (shores_tensor _ _).symm (shores_tensor _ _).symm).trans (shores_tensor _ _).symm)
    ((congrArg₂ Fin.append (shores_tensor _ _).symm (shores_tensor _ _).symm).trans (shores_tensor _ _).symm)
    ((congrArg₂ Fin.append (currents_tensor _ _).symm (currents_tensor _ _).symm).trans (currents_tensor _ _).symm)
    ((congrArg₂ Fin.append (currents_tensor _ _).symm (currents_tensor _ _).symm).trans (currents_tensor _ _).symm)
    ((Lp.blockEquiv τ₁).prodCongr (Lp.blockEquiv τ₂))
    ((Lp.blockEquiv (Fin.append τ₁ ρ)).prodCongr (Lp.blockEquiv τ₂))
    (by ext z x; rfl) (by ext z x; rfl)
  refine (congrArg (· ∈ _) ?_).mpr r
  have hbe : ∀ {p : ℕ} (τ : Fin p → D.sorts) (i : Fin (Fintype.card (SlotPB D sortP (T := T) τ))),
      Lp.blockEquiv τ i = ((slotPB D sortP τ i).1, Lp.pointsLines τ (slotPB D sortP τ i).2) :=
    fun _ _ => rfl
  ext ⟨i₁', i₂'⟩ ⟨i₁, i₂⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map, id, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply,
    hbe, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  set A := slotPB D sortP (Fin.append τ₁ ρ) i₁' with hA
  set A₂ := slotPB D sortP τ₂ i₂' with hA₂
  set C₁ := slotPB D sortP τ₁ i₁ with hC₁
  set C₂ := slotPB D sortP τ₂ i₂ with hC₂
  rw [Fintype.sum_eq_single C₁.1 (fun x hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [hx]),
    Fintype.sum_eq_single (Lp.pointsLines τ₁ C₁.2) (fun y hy => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [hy])]
  rw [Finset.sum_congr rfl fun x₂ _ => Fintype.sum_eq_single A₂.1 (fun x h => by simp [Ne.symm h])]
  simp only [ite_true, Prod.mk.injEq, true_and]
  unfold lineCupsMat
  rw [Matrix.of_apply]
  dsimp only
  have e2 : Lp.pointsLines τ₂ A₂.2 = Lp.pointsLines τ₂ C₂.2 ↔ A₂.2.1 = C₂.2.1 := by
    rw [(Lp.pointsLines τ₂).apply_eq_iff_eq, Subtype.ext_iff]
  have hfirst : Lp.pointsLines τ₁ C₁.2 = Lp.firstTup τ₁ ρ (Lp.pointsLines (Fin.append τ₁ ρ) A.2) ↔
      (fun i => A.2.1 (Fin.castAdd W i)) = C₁.2.1 := by
    rw [Lp.linesTup_eq_iff]
    constructor
    · intro h
      funext i
      have := h i
      rw [LineCoords.linePt_firstTup, Lp.pointsLines_pt, Lp.pointsLines_pt] at this
      exact this.symm
    · intro h i
      rw [LineCoords.linePt_firstTup, Lp.pointsLines_pt, Lp.pointsLines_pt]
      exact (congrFun h i).symm
  have hsecond : ∀ j, Lp.linePt (Lp.secondTup τ₁ ρ (Lp.pointsLines (Fin.append τ₁ ρ) A.2) j) =
      A.2.1 (Fin.natAdd p₁ j) := fun j => by
    rw [LineCoords.linePt_secondTup, Lp.pointsLines_pt]
  have htyped : ∀ j, sortP (A.2.1 (Fin.natAdd p₁ j)) = ρ j := fun j =>
    (A.2.2 (Fin.natAdd p₁ j)).trans (Fin.append_right τ₁ ρ j)
  by_cases h1 : A.1 = C₁.1
  · by_cases h2 : A₂.2.1 = C₂.2.1
    · simp only [h1, h2, e2.mpr h2, ite_true, true_and, and_true]
      rw [LineCoords.sum_linesAppendMat_second]
      refine if_congr hfirst.symm ?_ rfl
      rw [Lp.cupsLeftMat_apply]
      simp only [lineCupsFrame, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Lp.sum_typed ρ _ (fun c' hc' => by
        obtain ⟨j, hj⟩ := not_forall.mp hc'
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (hcupS _ _ (fun e => hj (e.symm.trans (htyped j)))),
          zero_mul])]
      simp only [hsecond]
    · simp [h1, h2, mt e2.mp h2]
  · simp [h1]

end LinePlacement

/-! ## The moved cups of a merged frame -/

/-- **The moved cups of a merged frame are cups of new lines merged from the left**: by the merges of the moved line
coordinates into the places `b`, weighted by the cups of the codes. -/
theorem mergedMovedCupPB_eq_line {L : ExactFieldPresentation} (D : RecordDatum L) {slots : D.sorts → ℕ}
    (MF : MergedFrame D.sorts slots D.rdim) (b : Fin D.slotWord.length → MF.Q) (π : MF.P → MF.P) {p₁ p₂ : ℕ}
    (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    mergedMovedCupPB D MF b π τ₁ τ₂ =
      lineCupsPB D MF.sortP MF.cup (resSorts D) (fun j c => MF.frameLeft (π c) (b j)) τ₁ τ₂ := by
  show (mergedMovedCupMat D MF b π τ₁ τ₂).submatrix _ _ =
    (lineCupsMat D MF.sortP MF.cup (resSorts D) (fun j c => MF.frameLeft (π c) (b j)) τ₁ τ₂).submatrix _ _
  congr 1
  ext a a'
  simp only [mergedMovedCupMat, lineCupsMat, Matrix.of_apply, mergedMovedCupFrame, lineCupsFrame,
    MergedFrame.frameLeftRev_eq_revProd]

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {slots : D.sorts → ℕ}
  (MF : MergedFrame D.sorts slots D.rdim) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinePlacement D MF.sortP MF.T (Rp := Rp)) (π : MF.P → MF.P)

/-- **The moved code cups of the labelled resolution are a member** at a placement of the member frame of a merged
frame (Lemma 13.27 rule 3): the right end of the cup of the line `j` moved by `π` and merged from
the left into the place
`b j`, when the cup weights vanish between sorts and every cup merged into its place is a member. -/
theorem placement_movedCups (b : Fin D.slotWord.length → MF.Q)
    (hcupS : ∀ c c', MF.sortP c ≠ MF.sortP c' → MF.cup c c' = 0)
    (step : ∀ j, Lp.cupLeftMat MF.cup (fun c => MF.frameLeft (π c) (b j)) (resSorts D j) ∈ Rp.currentCodeMapBank
      (shores Lp.frameWord) (Fin.append (shores (Lp.lineWord (resSorts D j))) (shores Lp.frameWord))
      (currents Lp.frameWord) (Fin.append (currents (Lp.lineWord (resSorts D j))) (currents Lp.frameWord))
      Lp.frameChart (orderedProductChart (Lp.lineChart (resSorts D j)) Lp.frameChart))
    {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    lineBankMem D MF.sortP MF.T Lp.placement (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.tensor (.letter (.inl ⟨p₁ + D.slotWord.length, Fin.append τ₁ (resSorts D)⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (mergedMovedCupPB D MF b π τ₁ τ₂) := by
  rw [mergedMovedCupPB_eq_line]
  exact Lp.placement_cups MF.cup hcupS (resSorts D) (fun j c => MF.frameLeft (π c) (b j)) step τ₁ τ₂

end LinePlacement

/-! ## The cups at the placement of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp))
  (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))
  (comul : ∀ s, copyMatrix (F.X s) ∈ Rp.currentCodeMapBank (shores (S.codeWord s))
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (currents (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s)))
    (S.codeChart s) (orderedProductChart (S.codeChart s) (S.codeChart s)))

/-- The merge of a code into the slot `j` of the frame from the left: `m(γ_j ⊗ I)`. -/
def leftMergeMat (j : Fin (n + 2)) : Matrix (F.Tup sort) (F.X (sort j) × F.Tup sort) ℂ :=
  F.frameMul sort * (slotEmbedding (C := fun i => F.X (sort i)) j ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ))

/-- **A code cup merged into the slot `j` from the left**: the new line beside the frame. -/
def cupMergeMat (j : Fin (n + 2)) : Matrix (F.X (sort j) × F.Tup sort) (F.Tup sort) ℂ :=
  Matrix.of fun ct t => leftMergeMat sort j ct.2 (ct.1, t)

/-- The merge of a code line of the sort `s'` into the slot `i` of the frame from the left. -/
def leftMergeAt (i : Fin (n + 2)) (s' : D.sorts) : Matrix (F.Tup sort) (F.X s' × F.Tup sort) ℂ :=
  Matrix.of fun t' yt => frameLeftState D F (litSlotState D F ⟨s', yt.1⟩ i) t' yt.2

/-- The entries of the cup merge matrix at slot `j` are the left frame state of the lit slot state
there. -/
theorem cupMergeMat_apply (j : Fin (n + 2)) (c : F.X (sort j)) (t' t : F.Tup sort) :
    cupMergeMat sort j (c, t') t = frameLeftState D F (litSlotState D F ⟨sort j, c⟩ j) t' t := by
  simp only [cupMergeMat, leftMergeMat, frameLeftState, litSlotState, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, slotEmbedding, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Sigma.mk.inj_iff, heq_iff_eq, true_and]

namespace SlotPlacementData

include mul cross unitC in
/-- The left merge at slot `j` is in the current code map bank. -/
theorem leftMerge_mem (j : Fin (n + 2)) : leftMergeMat sort j ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord (sort j))) (shores (S.frameWord sort))) (shores (S.frameWord sort))
    (Fin.append (currents (S.codeWord (sort j))) (currents (S.frameWord sort))) (currents (S.frameWord sort))
    (orderedProductChart (S.codeChart (sort j)) (S.frameChart sort)) (S.frameChart sort) := by
  have γ := currentCodeMapBank_slotEmbedding (fun i => S.codeWord (sort i)) (fun i => S.codeChart (sort i))
    (fun i => S.codeWire (sort i)) (fun i => unitC (sort i)) j
  have pair := Rp.currentCodeMapBank_parallel γ (frameCableChart_wire _ _ (fun i => S.codeWire (sort i)))
  have fI := frameCableChart_isometry (fun i => S.codeWord (sort i)) (fun i => S.codeChart (sort i))
    (fun i => S.codeIso (sort i))
  exact Rp.currentCodeMapBank_series (by convert orderedProductChart_isometry _ _ fI fI) pair
    (palette_frameMul F S.codeWord S.codeChart S.codeIso S.codeWire mul cross sort)

include mul cross unitC in
/-- The left merge at slot `i` into a code of sort `s' = sort i` is in the current code map bank. -/
theorem leftMergeAt_mem (i : Fin (n + 2)) (s' : D.sorts) (h : sort i = s') :
    leftMergeAt (F := F) sort i s' ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.codeWord s')) (shores (S.frameWord sort))) (shores (S.frameWord sort))
      (Fin.append (currents (S.codeWord s')) (currents (S.frameWord sort))) (currents (S.frameWord sort))
      (orderedProductChart (S.codeChart s') (S.frameChart sort)) (S.frameChart sort) := by
  subst h
  refine (congrArg (· ∈ _) ?_).mp (S.leftMerge_mem sort mul cross unitC i)
  ext t' ⟨c, t⟩
  exact cupMergeMat_apply sort i c t' t

include unitC comul in
/-- **The code cup is a member** from the empty word to two code lines of one sort: `Σ_c e_c ⊗ e_c`, the coproduct of
the code unit, is the cup with diagonal weights. -/
theorem copyCup_mem (s : D.sorts) :
    (codeLineCoords D F).cupMat (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0) s ∈ Rp.currentCodeMapBank
      (shores (.empty : Word (Letter Rp))) (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s)))
      (currents (.empty : Word (Letter Rp))) (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s)))
      (emptyChart qP) (orderedProductChart (S.codeChart s) (S.codeChart s)) := by
  have cup := Rp.currentCodeMapBank_series (by convert S.codeIso s) (unitC s) (comul s)
  refine (congrArg (· ∈ _) ?_).mp cup
  ext ⟨x, x'⟩ u
  show _ = if (⟨s, x⟩ : F.Pt) = ⟨s, x'⟩ then (1 : ℂ) else 0
  simp only [Matrix.mul_apply, copyMatrix, SymPlGH.Record.Direct.unitColumn, Matrix.of_apply, mul_one, ite_and, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases h : x = x'
  · subst h
    simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right fun e => h (sigma_mk_injective e)]

end SlotPlacementData

namespace SlotPlacementData

end SlotPlacementData

/-- **The code cups of the labelled resolution are cups of new lines of the resolution sorts with diagonal weights**,
merged from the left by the literal states of the points at the slots of the lines. -/
theorem slotResCupPB_eq_line (slotOf : Fin D.slotWidth → Fin (n + 2)) {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts)
    (τ₂ : Fin p₂ → D.sorts) :
    slotResCupPB D F (sort := sort) slotOf τ₁ τ₂ = lineCupsPB D (Sigma.fst : F.Pt → D.sorts)
      (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0) (resSorts D)
      (fun j c => frameLeftState D F (litSlotState D F c (lineSlot D slotOf j))) τ₁ τ₂ := by
  show (slotResCupMat D F (sort := sort) slotOf τ₁ τ₂).submatrix _ _ =
    (lineCupsMat D (Sigma.fst : F.Pt → D.sorts) (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0) (resSorts D)
      (fun j c => frameLeftState D F (litSlotState D F c (lineSlot D slotOf j))) τ₁ τ₂).submatrix _ _
  congr 1
  ext a a'
  simp only [slotResCupMat, lineCupsMat, Matrix.of_apply, lineCupsFrame_delta, resCupFrameFull]

namespace SlotPlacementData

variable (slotOf : Fin D.slotWidth → Fin (n + 2))
  (hρ : ∀ j, sort (lineSlot D slotOf j) = resSorts D j)

include mul cross unitC comul hρ in
/-- **The code cups of the labelled resolution are a member** (Lemma 13.27 rule 3): the field `res` of `SlotMembers` at
the placement. -/
theorem placement_res {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    bankMem D F sort (S.placement sort) (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.tensor (.letter (.inl ⟨p₁ + D.slotWord.length, Fin.append τ₁ (resSorts D)⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (slotResCupPB D F (sort := sort) slotOf τ₁ τ₂) := by
  rw [slotResCupPB_eq_line]
  exact (S.toLine sort).placement_cups (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
    (fun c c' h => ite_eq_right fun e => h (congrArg Sigma.fst e)) (resSorts D)
    (fun j c => frameLeftState D F (litSlotState D F c (lineSlot D slotOf j)))
    (fun j => (S.toLine sort).cupLeft_mem (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
      (fun c => frameLeftState D F (litSlotState D F c (lineSlot D slotOf j))) (resSorts D j)
      (S.copyCup_mem unitC comul (resSorts D j))
      (S.leftMergeAt_mem sort mul cross unitC (lineSlot D slotOf j) (resSorts D j) (hρ j))) τ₁ τ₂

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
