module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberResCup
public import SymPlGH.Evaluation.Odd.Record.Member.MemberLinesPass
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResRevCup
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootTwist

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code cups of the labelled reversed resolution, as members

Lemma 13.27 (the reversed resolution by code cups), Lemma 13.19 (the merges `β_j`).

At a placement of the member frame (`LinePlacement`), a cup of a line of the sort `s` with the cup weights `cup`, its
left end merged into the frame from the right by the frame maps `fR` of the points (`LineCoords.rightMergeOf`), is a
member from the frame to the frame beside a new line (`LineCoords.cupRightMat`, `LinePlacement.cupRight_mem`).
Repeating it for lines of the sorts `ρ`, the line of the last index first, gives the frame beside the new lines
multiplied on the right by the cup-weighted forward products of the merges (`LineCoords.cupsRightMat`,
`LinePlacement.cupsRight_mem`, `LineCoords.cupsRightMat_apply`). Applied to a frame unit `u` this is the state of the
cups (`lineRevCupsState`). The first reference multiplied on its right by the state, its lines passing the cable of the
state (`LineCoords.revOneOf`, `LinePlacement.revOne_mem`), and the new lines passing the second frame to the front of
its block (`LineCoords.revTwoOf`, `LinePlacement.revTwo_mem`) compose to the member `lineRevCupsPB`
(`LinePlacement.placement_revCups`), when the cup weights vanish between sorts and the merges vanish off the sorts of
the lines. At the member frame of a merged frame these are the moved cups of the labelled reversed resolution
(`mergedMovedRevCupPB_eq_line`, `LinePlacement.placement_movedRevCups`).

At the placement of a code family the cups are diagonal and the merges are the right multiplications of the frame by the
literal states of the points at the slots (`rightMergeAt`): the cup merged into the slot `j` from the right
(`rightCupMat`, `rightCup_mem`; in entries `frameRightState (litSlotState c j)`), the right cups of the slots `b`
(`cupsRMat`, `cupsR_mem`), `revOne_mem`, `revTwo_mem` and the code cups of the labelled reversed resolution
(`placement_resRev`) are instances; the state of the cups is `revCupState`.
-/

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

section EmptyInput

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {a b : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → Pal.PortCurrent} {p' : Fin b → Pal.PortCurrent}
  {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ}
  (e : Fin 0 → Bool) (pe : Fin 0 → Pal.PortCurrent)

/-- **An empty word at the end of the source can be dropped.** -/
theorem bank_emptyInputRight_drop {M : Matrix J (I × Unit) ℂ}
    (h : M ∈ Pal.currentCodeMapBank (Fin.append u e) v (Fin.append p pe) p' (orderedProductChart A (emptyChart q)) B) :
    M.submatrix id (Equiv.prodPUnit I).symm ∈ Pal.currentCodeMapBank u v p p' A B := by
  refine Pal.currentCodeMapBank_recastCuts h (Nat.add_zero a).symm rfl ?_ rfl ?_ rfl
    (Equiv.prodPUnit I).symm (Equiv.refl J) ?_ rfl
  · rw [← append_emptyRight e u]
    funext i
    simp only [Function.comp_apply, Fin.cast_cast]
    rfl
  · rw [← append_emptyRight pe p]
    funext i
    simp only [Function.comp_apply, Fin.cast_cast]
    rfl
  · rw [← chart_emptyRight A, Matrix.submatrix_submatrix]
    ext pins i
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.prodPUnit_apply, Equiv.prodPUnit_symm_apply]
    congr 1

end EmptyInput

/-- The forward product read from the last factor: `(f 0 * ⋯) * f (last)`. -/
theorem fwdProd_last {α : Type} [Fintype α] [DecidableEq α] : ∀ {W : ℕ} (f : Fin (W + 1) → Matrix α α ℂ),
    fwdProd f = fwdProd (Fin.init f) * f (Fin.last W)
  | 0, f => by
    rw [fwdProd_succ]
    change f 0 * (1 : Matrix α α ℂ) = 1 * f 0
    rw [Matrix.one_mul, Matrix.mul_one]
  | W + 1, f => by
    show f 0 * fwdProd (Fin.tail f) = (Fin.init f 0 * fwdProd (Fin.tail (Fin.init f))) * f (Fin.last (W + 1))
    rw [fwdProd_last (Fin.tail f), ← Matrix.mul_assoc]
    rfl

/-- A forward product with a zero factor is zero. -/
theorem fwdProd_eq_zero {α : Type} [Fintype α] [DecidableEq α] :
    ∀ {W : ℕ} (f : Fin W → Matrix α α ℂ) (j : Fin W), f j = 0 → fwdProd f = 0
  | 0, _, j, _ => j.elim0
  | W + 1, f, j, h => by
    rw [fwdProd_succ]
    refine Fin.cases (fun h0 => ?_) (fun j hj => ?_) j h
    · rw [h0, Matrix.zero_mul]
    · rw [fwdProd_eq_zero (Fin.tail f) j hj, Matrix.mul_zero]

/-- Multiplying by an identity reindexed along an equivalence reindexes the columns. -/
theorem mul_submatrixOne_apply {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] (A : Matrix Z Y ℂ) (e : Y ≃ X)
    (i : Z) (j : X) : (A * (1 : Matrix X X ℂ).submatrix e id) i j = A i (e.symm j) := by
  rw [Matrix.mul_submatrix_one]
  rfl

/-! ## Cups merged into the frame from the right, on line coordinates -/

namespace LineCoords

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} (Lc : LineCoords D sortP)

/-- **Summing over the first lines of a join** picks the first lines of the joined tuple. -/
theorem sum_linesAppendMat_first {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts)
    (y' : Lc.LinesTup (Fin.append τ₁ τ₂)) (y₂ : Lc.LinesTup τ₂) (g : Lc.LinesTup τ₁ → ℂ) :
    ∑ y₁, Lc.linesAppendMat τ₁ τ₂ (Fin.append τ₁ τ₂) y' (y₁, y₂) * g y₁ =
      if y₂ = Lc.secondTup τ₁ τ₂ y' then g (Lc.firstTup τ₁ τ₂ y') else 0 := by
  simp only [Lc.linesAppendMat_apply]
  by_cases h : y₂ = Lc.secondTup τ₁ τ₂ y'
  · simp only [h, and_true, ite_true, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp
  · simp [h]

/-- **Diagonal cup weights pick the tuple itself**, the tuple on the right of the weights. -/
theorem sum_delta_lines' {W : ℕ} (ρ : Fin W → D.sorts) (y : Lc.LinesTup ρ) (G : Lc.LinesTup ρ → ℂ) :
    ∑ c : Lc.LinesTup ρ, (∏ j, if Lc.linePt (c j) = Lc.linePt (y j) then (1 : ℂ) else 0) * G c = G y := by
  simp only [Finset.prod_boole]
  have key : ∀ c : Lc.LinesTup ρ, (∀ j ∈ Finset.univ, Lc.linePt (c j) = Lc.linePt (y j)) ↔ c = y := by
    intro c
    rw [Lc.linesTup_eq_iff]
    simp
  simp only [key, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

variable {T : Type} [Fintype T] [DecidableEq T] (cup : P → P → ℂ)

/-- **A line of the sort `s` merged into the frame from the right** by the frame maps `fR` of its points. -/
def rightMergeOf (fR : P → Matrix T T ℂ) (s : D.sorts) : Matrix T (T × Lc.LineX s) ℂ :=
  Matrix.of fun t' tx => fR (Lc.linePt tx.2) t' tx.1

/-- **A cup of a line of the sort `s`, its left end merged into the frame from the right** by `fR`: the frame beside
the new line carrying the right end. -/
def cupRightMat (fR : P → Matrix T T ℂ) (s : D.sorts) : Matrix (T × Lc.LineX s) T ℂ :=
  Matrix.of fun tx t => ∑ x' : Lc.LineX s, cup (Lc.linePt x') (Lc.linePt tx.2) * fR (Lc.linePt x') tx.1 t

/-- With diagonal cup weights a cup merged from the right is the merge of the point of the new line. -/
theorem cupRightMat_delta (fR : P → Matrix T T ℂ) (s : D.sorts) :
    Lc.cupRightMat (fun c c' => if c = c' then (1 : ℂ) else 0) fR s =
      Matrix.of fun tx t => fR (Lc.linePt tx.2) tx.1 t := by
  ext ⟨t', x⟩ t
  simp only [cupRightMat, Matrix.of_apply, Lc.linePt_inj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **The cups of the lines of the sorts `ρ`, merged from the right by `fR`**, the line of the last index first: the
frame beside the new lines. -/
def cupsRightMat : ∀ {W : ℕ} (ρ : Fin W → D.sorts), (Fin W → P → Matrix T T ℂ) → Matrix (T × Lc.LinesTup ρ) T ℂ
  | 0, _, _ => Matrix.of fun ty t => (1 : Matrix T T ℂ) ty.1 t
  | _ + 1, ρ, fR => Matrix.of fun ty t => ∑ t'', cupsRightMat (Fin.init ρ) (Fin.init fR) (ty.1, Fin.init ty.2) t'' *
      Lc.cupRightMat cup (fR (Fin.last _)) (ρ (Fin.last _)) (t'', ty.2 (Fin.last _)) t

/-- **The cups merged from the right, entrywise**: the cup-weighted forward products of the right merges. -/
theorem cupsRightMat_apply : ∀ {W : ℕ} (ρ : Fin W → D.sorts) (fR : Fin W → P → Matrix T T ℂ) (y : Lc.LinesTup ρ)
    (t' t : T),
    Lc.cupsRightMat cup ρ fR (t', y) t =
      ∑ c : Lc.LinesTup ρ, (∏ j, cup (Lc.linePt (c j)) (Lc.linePt (y j))) *
        fwdProd (fun j => fR j (Lc.linePt (c j))) t' t
  | 0, ρ, fR, y, t', t => by
    have : Unique (Lc.LinesTup ρ) := ⟨⟨fun i => i.elim0⟩, fun _ => funext fun i => i.elim0⟩
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rfl
  | W + 1, ρ, fR, y, t', t => by
    have ih : ∀ t'', Lc.cupsRightMat cup (Fin.init ρ) (Fin.init fR) (t', Fin.init y) t'' =
        ∑ c : Lc.LinesTup (Fin.init ρ), (∏ j, cup (Lc.linePt (c j)) (Lc.linePt (y j.castSucc))) *
          fwdProd (fun j => fR j.castSucc (Lc.linePt (c j))) t' t'' :=
      fun t'' => cupsRightMat_apply (Fin.init ρ) (Fin.init fR) (Fin.init y) t' t''
    show ∑ t'', Lc.cupsRightMat cup (Fin.init ρ) (Fin.init fR) (t', Fin.init y) t'' *
        Lc.cupRightMat cup (fR (Fin.last W)) (ρ (Fin.last W)) (t'', y (Fin.last W)) t = _
    simp only [ih, cupRightMat, Matrix.of_apply]
    rw [← (Lc.snocLines ρ).symm.sum_comp, Fintype.sum_prod_type]
    have hsnoc : ∀ (ci : Lc.LinesTup (Fin.init ρ)) (cl : Lc.LineX (ρ (Fin.last W))) (j : Fin W),
        (Lc.snocLines ρ).symm (ci, cl) (Fin.castSucc j) = ci j := fun ci cl j =>
      Fin.snoc_castSucc (α := fun i => Lc.LineX (ρ i)) (p := ci) (x := cl) j
    have hlast : ∀ (ci : Lc.LinesTup (Fin.init ρ)) (cl : Lc.LineX (ρ (Fin.last W))),
        (Lc.snocLines ρ).symm (ci, cl) (Fin.last W) = cl := fun ci cl =>
      Fin.snoc_last (α := fun i => Lc.LineX (ρ i)) (p := ci) (x := cl)
    have hprod : ∀ (ci : Lc.LinesTup (Fin.init ρ)) (cl : Lc.LineX (ρ (Fin.last W))),
        (∏ j, cup (Lc.linePt ((Lc.snocLines ρ).symm (ci, cl) j)) (Lc.linePt (y j))) =
          (∏ j : Fin W, cup (Lc.linePt (ci j)) (Lc.linePt (y j.castSucc))) *
            cup (Lc.linePt cl) (Lc.linePt (y (Fin.last W))) := by
      intro ci cl
      rw [Fin.prod_univ_castSucc, hlast]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact Finset.prod_congr rfl fun j _ =>
        congrArg (fun x => cup (Lc.linePt x) (Lc.linePt (y j.castSucc))) (hsnoc ci cl j)
    have hfwdF : ∀ (ci : Lc.LinesTup (Fin.init ρ)) (cl : Lc.LineX (ρ (Fin.last W))),
        fwdProd (fun j => fR j (Lc.linePt ((Lc.snocLines ρ).symm (ci, cl) j))) =
          fwdProd (fun j => fR j.castSucc (Lc.linePt (ci j))) * fR (Fin.last W) (Lc.linePt cl) := by
      intro ci cl
      rw [fwdProd_last, hlast]
      congr 1
      congr 1
      funext j
      exact congrArg (fun x => fR j.castSucc (Lc.linePt x)) (hsnoc ci cl j)
    simp only [hprod, hfwdF, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    have swap13 : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (G : α → β → γ → ℂ),
        ∑ a, ∑ b, ∑ c, G a b c = ∑ c, ∑ b, ∑ a, G a b c := by
      intro α β γ _ _ _ G
      calc ∑ a, ∑ b, ∑ c, G a b c = ∑ b, ∑ a, ∑ c, G a b c := Finset.sum_comm
        _ = ∑ b, ∑ c, ∑ a, G a b c := Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ c, ∑ b, ∑ a, G a b c := Finset.sum_comm
    conv_lhs => rw [swap13]
    refine Finset.sum_congr rfl fun ci _ => Finset.sum_congr rfl fun cl _ => Finset.sum_congr rfl fun t'' _ => ?_
    ring

/-- With diagonal cup weights the cups merged from the right are the forward products of the merges of the points of
the new lines. -/
theorem cupsRightMat_delta {W : ℕ} (ρ : Fin W → D.sorts) (fR : Fin W → P → Matrix T T ℂ) (y : Lc.LinesTup ρ)
    (t' t : T) :
    Lc.cupsRightMat (fun c c' => if c = c' then (1 : ℂ) else 0) ρ fR (t', y) t =
      fwdProd (fun j => fR j (Lc.linePt (y j))) t' t := by
  rw [Lc.cupsRightMat_apply]
  exact Lc.sum_delta_lines' ρ y (fun c => fwdProd (fun j => fR j (Lc.linePt (c j))) t' t)

variable (lpM : ∀ s, Matrix (T × Lc.LineX s) (Lc.LineX s × T) ℂ)

/-- **New lines passing the second frame and joining its block**: the lines of the sorts `ρ` pass the frame by the
passages `lpM`, then stand before the block of the sorts `τ₂`. -/
def revTwoOf {W p₂ : ℕ} (ρ : Fin W → D.sorts) (τ₂ : Fin p₂ → D.sorts) (τ' : Fin (W + p₂) → D.sorts) :
    Matrix (T × Lc.LinesTup τ') (Lc.LinesTup ρ × (T × Lc.LinesTup τ₂)) ℂ :=
  Matrix.of fun r c => ∑ yr', Lc.linesAppendMat ρ τ₂ τ' r.2 (yr', c.2.2) *
    Lc.linesPassFrame lpM ρ (r.1, yr') (c.1, c.2.1)

/-- **The first reference multiplied on its right by the state of the cups**, beside the new lines: the cups merged
from the right into the frame unit `u`, the state passing the lines of the first block, then the frame product. -/
def revOneOf (frameMul : Matrix T (T × T) ℂ) (u : T → ℂ) {W p₁ : ℕ} (ρ : Fin W → D.sorts)
    (fR : Fin W → P → Matrix T T ℂ) (τ₁ : Fin p₁ → D.sorts) :
    Matrix ((T × Lc.LinesTup τ₁) × Lc.LinesTup ρ) (T × Lc.LinesTup τ₁) ℂ :=
  Matrix.of fun r c => ∑ t'', frameMul r.1.1 (c.1, t'') *
    ∑ s, (∑ t, Lc.cupsRightMat cup ρ fR (s, r.2) t * u t) * Lc.linesPassFrame lpM τ₁ (t'', r.1.2) (c.2, s)

/-- **The first reference multiplied on its right by the state of the cups, entrywise**: summed over the line
coordinates of the left ends of the cups. -/
theorem revOneOf_apply (frameMul : Matrix T (T × T) ℂ) (u : T → ℂ) {W p₁ : ℕ} (ρ : Fin W → D.sorts)
    (fR : Fin W → P → Matrix T T ℂ) (τ₁ : Fin p₁ → D.sorts) (t' : T) (y' : Lc.LinesTup τ₁) (x : Lc.LinesTup ρ)
    (t : T) (y : Lc.LinesTup τ₁) :
    Lc.revOneOf cup lpM frameMul u ρ fR τ₁ ((t', y'), x) (t, y) =
      ∑ c : Lc.LinesTup ρ, (∏ j, cup (Lc.linePt (c j)) (Lc.linePt (x j))) *
        ∑ t'', frameMul t' (t, t'') * ∑ s, (∑ t₀, fwdProd (fun j => fR j (Lc.linePt (c j))) s t₀ * u t₀) *
          Lc.linesPassFrame lpM τ₁ (t'', y') (y, s) := by
  have pull4 : ∀ {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (F : α → β → γ → δ → ℂ),
      ∑ a, ∑ b, ∑ d, ∑ c, F a b d c = ∑ c, ∑ a, ∑ b, ∑ d, F a b d c := by
    intro α β γ δ _ _ _ _ F
    calc ∑ a, ∑ b, ∑ d, ∑ c, F a b d c = ∑ a, ∑ b, ∑ c, ∑ d, F a b d c :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a, ∑ c, ∑ b, ∑ d, F a b d c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b d c := Finset.sum_comm
  simp only [revOneOf, Matrix.of_apply, Lc.cupsRightMat_apply, Finset.sum_mul, Finset.mul_sum]
  rw [pull4]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t'' _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t₀ _ => ?_
  ring

end LineCoords

/-! ## The reversed cups of new lines next to two blocks -/

section LineRevCups

variable {L : ExactFieldPresentation} (D : RecordDatum L) {P : Type} [Fintype P] [DecidableEq P]
  (sortP : P → D.sorts) {T : Type} [Fintype T] [DecidableEq T] (cup : P → P → ℂ)

/-- **Diagonal cup weights between two tuples** pick equal tuples. -/
theorem sum_delta_pair {W : ℕ} (X Y : (Fin W → P) → ℂ) :
    ∑ c : Fin W → P, ∑ c' : Fin W → P, (∏ j, if c j = c' j then (1 : ℂ) else 0) * X c * Y c' =
      ∑ c, X c * Y c := by
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c (fun c' _ hc' => ?_) (by simp)]
  · rw [Finset.prod_eq_one (fun j _ => ite_eq_left rfl), one_mul]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hc'
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right fun e => hj e.symm), zero_mul, zero_mul]

/-- **The state of the cups merged from the right into a frame unit** `u`: the forward product of the right merges of
the left ends `c`, applied to `u`. -/
def lineRevCupsState (u : T → ℂ) {W : ℕ} (fR : Fin W → P → Matrix T T ℂ) (c : Fin W → P) : T → ℂ :=
  fun s => ∑ t, fwdProd (fun j => fR j (c j)) s t * u t

/-- **The cups of new lines of the sorts `ρ` merged from the right into the frame unit** on physical coordinates: for
line coordinates `c` on the left ends and `c'` on the right ends of the cups, weighted by the cups, the first reference
multiplied on its right by the state of `c` (its lines passing the cable `lineCable lp` of the state, then the frame
product), and the new lines carrying `c'` passing the cable of the second reference to the front of its block. -/
def lineRevCupsMat (frameMul : Matrix T (T × T) ℂ) (u : T → ℂ) (lp : P → T → P → T → ℂ) {W p₁ p₂ : ℕ}
    (ρ : Fin W → D.sorts) (fR : Fin W → P → Matrix T T ℂ) (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (SlotPB D sortP (T := T) τ₁ × SlotPB D sortP (T := T) (Fin.append ρ τ₂))
      (SlotPB D sortP (T := T) τ₁ × SlotPB D sortP (T := T) τ₂) ℂ :=
  Matrix.of fun a a' =>
    if (fun i => a.2.2.1 (Fin.natAdd W i)) = a'.2.2.1 then
      ∑ c, ∑ c', (∏ j, cup (c j) (c' j)) *
        (∑ t'', frameMul a.1.1 (a'.1.1, t'') *
          ∑ s, lineRevCupsState u fR c s * lineCable lp p₁ a.1.2.1 t'' a'.1.2.1 s) *
          lineCable lp W (fun j => a.2.2.1 (Fin.castAdd p₂ j)) a.2.1 c' a'.2.1
    else 0

/-- The reversed cups of new lines on the numbered physical coordinates. -/
abbrev lineRevCupsPB (frameMul : Matrix T (T × T) ℂ) (u : T → ℂ) (lp : P → T → P → T → ℂ) {W p₁ p₂ : ℕ}
    (ρ : Fin W → D.sorts) (fR : Fin W → P → Matrix T T ℂ) (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D sortP (T := T) τ₁)) ×
        Fin (Fintype.card (SlotPB D sortP (T := T) (Fin.append ρ τ₂))))
      (Fin (Fintype.card (SlotPB D sortP (T := T) τ₁)) × Fin (Fintype.card (SlotPB D sortP (T := T) τ₂))) ℂ :=
  (lineRevCupsMat D sortP cup frameMul u lp ρ fR τ₁ τ₂).submatrix
    (Prod.map (slotPB D sortP τ₁) (slotPB D sortP (Fin.append ρ τ₂))) (Prod.map (slotPB D sortP τ₁) (slotPB D sortP τ₂))

end LineRevCups

/-! ## The reversed cups as members at a placement of the member frame -/

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (cup : P → P → ℂ)

/-- **A cup merged into the frame from the right is a member** from the frame to the frame beside the new line, when
the cup of the line and the right merge are members. -/
theorem cupRight_mem (fR : P → Matrix T T ℂ) (s : D.sorts)
    (cupL : Lp.cupMat cup s ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
      (Fin.append (shores (Lp.lineWord s)) (shores (Lp.lineWord s))) (currents (.empty : Word (Letter Rp)))
      (Fin.append (currents (Lp.lineWord s)) (currents (Lp.lineWord s))) (emptyChart qP)
      (orderedProductChart (Lp.lineChart s) (Lp.lineChart s)))
    (rightM : Lp.rightMergeOf fR s ∈ Rp.currentCodeMapBank
      (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord s))) (shores Lp.frameWord)
      (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord s))) (currents Lp.frameWord)
      (orderedProductChart Lp.frameChart (Lp.lineChart s)) Lp.frameChart) :
    Lp.cupRightMat cup fR s ∈ Rp.currentCodeMapBank
      (shores Lp.frameWord) (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord s)))
      (currents Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord s)))
      Lp.frameChart (orderedProductChart Lp.frameChart (Lp.lineChart s)) := by
  have pair := Rp.currentCodeMapBank_parallel Lp.frame_wire cupL
  have drop := bank_emptyInputRight_drop _ _ pair
  have a1 := Rp.currentCodeMapBank_assocOutputLeft drop
  have rm2 := Rp.currentCodeMapBank_parallel rightM (Lp.lineWire s)
  have ser := Rp.currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ Lp.frame_iso (Lp.lineIso s))
      (Lp.lineIso s)) a1 rm2
  refine (congrArg (· ∈ _) ?_).mp ser
  ext ⟨t', c⟩ t
  simp only [LineCoords.cupRightMat, LineCoords.rightMergeOf, LineCoords.cupMat, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Fintype.sum_prod_type,
    Matrix.one_apply, id, Equiv.prodPUnit_symm_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single t (fun x hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
    simp [hx])]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Fintype.sum_eq_single c (fun x₂ h => by simp [Ne.symm h])]
  simp only [ite_true]
  ring

/-- **The cups of the lines `ρ` merged from the right by `fR` are a member** from the frame to the frame beside the
new lines, when every cup merged into the frame is. -/
theorem cupsRight_mem : ∀ {W : ℕ} (ρ : Fin W → D.sorts) (fR : Fin W → P → Matrix T T ℂ),
    (∀ j, Lp.cupRightMat cup (fR j) (ρ j) ∈ Rp.currentCodeMapBank
      (shores Lp.frameWord) (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord (ρ j))))
      (currents Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord (ρ j))))
      Lp.frameChart (orderedProductChart Lp.frameChart (Lp.lineChart (ρ j)))) →
    Lp.cupsRightMat cup ρ fR ∈ Rp.currentCodeMapBank (shores Lp.frameWord)
      (Fin.append (shores Lp.frameWord) (shores (Lp.linesWord ρ)))
      (currents Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents (Lp.linesWord ρ)))
      Lp.frameChart (orderedProductChart Lp.frameChart (Lp.linesChart ρ))
  | 0, ρ, _, _ => by
    let e : Lp.LinesTup ρ ≃ Unit :=
      ⟨fun _ => (), fun _ i => i.elim0, fun _ => funext fun i => i.elim0, fun _ => rfl⟩
    have r := Rp.currentCodeMapBank_recastCuts
      (u' := shores Lp.frameWord)
      (v' := Fin.append (shores Lp.frameWord) (shores (Lp.linesWord ρ)))
      (p' := currents Lp.frameWord)
      (q' := Fin.append (currents Lp.frameWord) (currents (Lp.linesWord ρ)))
      (A' := Lp.frameChart)
      (B' := orderedProductChart Lp.frameChart (Lp.linesChart ρ)) Lp.frame_wire rfl rfl rfl
      (append_emptyRight (shores (.empty : Word (Letter Rp))) _) rfl
      (append_emptyRight (currents (.empty : Word (Letter Rp))) _) (Equiv.refl _)
      ((Equiv.refl _).prodCongr e |>.trans (Equiv.prodPUnit _)) rfl (by
        ext z ⟨t, y⟩
        change Lp.frameChart _ t = Lp.frameChart _ t * 1
        rw [mul_one]
        congr 1)
    refine (congrArg (· ∈ _) ?_).mp r
    ext ⟨t', y⟩ t
    rfl
  | W + 1, ρ, fR, hstep => by
    have K := cupsRight_mem (Fin.init ρ) (Fin.init fR) (fun j => hstep (Fin.castSucc j))
    have step := hstep (Fin.last W)
    have k2 := Rp.currentCodeMapBank_parallel K (Lp.lineWire (ρ (Fin.last W)))
    have ser := Rp.currentCodeMapBank_series (by
      convert orderedProductChart_isometry _ _ Lp.frame_iso (Lp.lineIso (ρ (Fin.last W)))) step k2
    have a := Rp.currentCodeMapBank_assocOutputRight ser
    have r := Rp.currentCodeMapBank_recastCuts
      (u' := shores Lp.frameWord)
      (v' := Fin.append (shores Lp.frameWord) (shores (Lp.linesWord ρ)))
      (p' := currents Lp.frameWord)
      (q' := Fin.append (currents Lp.frameWord) (currents (Lp.linesWord ρ)))
      (A' := Lp.frameChart)
      (B' := orderedProductChart Lp.frameChart (Lp.linesChart ρ)) a rfl rfl rfl
      (congrArg (Fin.append (shores Lp.frameWord)) (shores_tensor _ _).symm) rfl
      (congrArg (Fin.append (currents Lp.frameWord)) (currents_tensor _ _).symm)
      (Equiv.refl _) ((Equiv.refl _).prodCongr (Lp.snocLines ρ))
      rfl (by ext z ⟨t, y⟩; rfl)
    refine (congrArg (· ∈ _) ?_).mp r
    ext ⟨t', y⟩ t
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_symm_apply,
      Equiv.refl_apply, id, Fintype.sum_prod_type, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, LineCoords.cupsRightMat, Matrix.of_apply]
    change (∑ x, ∑ x₁, (if y (Fin.last W) = x₁ then
      Lp.cupsRightMat cup (Fin.init ρ) (Fin.init fR) (t', Fin.init y) x else 0) *
        Lp.cupRightMat cup (fR (Fin.last W)) (ρ (Fin.last W)) (x, x₁) t) = _
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_eq_single (y (Fin.last W)) (fun x₁ h => by
      rw [ite_eq_right_iff.mpr (fun e => absurd e.symm h), zero_mul])]
    exact congrArg (· * _) (ite_eq_left_of_eq_true _ _ (eq_true rfl))

variable (lpM : ∀ s, Matrix (T × Lp.LineX s) (Lp.LineX s × T) ℂ)
  (pass : ∀ s, lpM s ∈ Rp.currentCodeMapBank
    (Fin.append (shores (Lp.lineWord s)) (shores Lp.frameWord))
    (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord s)))
    (Fin.append (currents (Lp.lineWord s)) (currents Lp.frameWord))
    (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord s)))
    (orderedProductChart (Lp.lineChart s) Lp.frameChart) (orderedProductChart Lp.frameChart (Lp.lineChart s)))

include pass in
/-- **The new lines passing the second frame and joining its block are a member**, when the passages of the lines
through the frame are. -/
theorem revTwo_mem {W p₂ : ℕ} (ρ : Fin W → D.sorts) (τ₂ : Fin p₂ → D.sorts) (τ' : Fin (W + p₂) → D.sorts)
    (hτ : ∀ l, τ' l = Fin.append ρ τ₂ l) :
    Lp.revTwoOf lpM ρ τ₂ τ' ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.linesWord ρ)) (Fin.append (shores Lp.frameWord) (shores (Lp.linesWord τ₂))))
      (Fin.append (shores Lp.frameWord) (shores (Lp.linesWord τ')))
      (Fin.append (currents (Lp.linesWord ρ)) (Fin.append (currents Lp.frameWord) (currents (Lp.linesWord τ₂))))
      (Fin.append (currents Lp.frameWord) (currents (Lp.linesWord τ')))
      (orderedProductChart (Lp.linesChart ρ) (orderedProductChart Lp.frameChart (Lp.linesChart τ₂)))
      (orderedProductChart Lp.frameChart (Lp.linesChart τ')) := by
  have X1 := Rp.currentCodeMapBank_parallel (Lp.linesPassFrame_mem lpM pass ρ) (Lp.linesChart_wire τ₂)
  have X3 := Rp.currentCodeMapBank_assocOutputRight (Rp.currentCodeMapBank_assocInputRight X1)
  have X4 := Rp.currentCodeMapBank_parallel Lp.frame_wire (Lp.linesAppend_mem ρ τ₂ τ' hτ)
  have X5 := Rp.currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ Lp.frame_iso (orderedProductChart_isometry _ _
      (Lp.linesChart_iso ρ) (Lp.linesChart_iso τ₂))) X3 X4
  refine (congrArg (· ∈ _) ?_).mp X5
  ext ⟨t', y'⟩ ⟨yr, t, y⟩
  rw [oneKron_mul_apply]
  simp only [Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, LineCoords.revTwoOf, Matrix.of_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single y (fun x₁ h => by simp [h])]
  simp

include pass in
/-- **The first reference multiplied on its right by the state of the cups is a member**, when the frame product, the
frame unit, the passages of the lines and the cups merged into the frame are. -/
theorem revOne_mem (frameMul : Matrix T (T × T) ℂ) (u : T → ℂ)
    (mulF : frameMul ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores Lp.frameWord))
      (shores Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) (currents Lp.frameWord)
      (orderedProductChart Lp.frameChart Lp.frameChart) Lp.frameChart)
    (unitF : (Matrix.of fun t (_ : Unit) => u t : Matrix T Unit ℂ) ∈ Rp.currentCodeMapBank
      (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord) (currents (.empty : Word (Letter Rp)))
      (currents Lp.frameWord) (emptyChart qP) Lp.frameChart)
    {W p₁ : ℕ} (ρ : Fin W → D.sorts) (fR : Fin W → P → Matrix T T ℂ)
    (hstep : ∀ j, Lp.cupRightMat cup (fR j) (ρ j) ∈ Rp.currentCodeMapBank
      (shores Lp.frameWord) (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord (ρ j))))
      (currents Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord (ρ j))))
      Lp.frameChart (orderedProductChart Lp.frameChart (Lp.lineChart (ρ j))))
    (τ₁ : Fin p₁ → D.sorts) :
    Lp.revOneOf cup lpM frameMul u ρ fR τ₁ ∈ Rp.currentCodeMapBank
      (Fin.append (shores Lp.frameWord) (shores (Lp.linesWord τ₁)))
      (Fin.append (Fin.append (shores Lp.frameWord) (shores (Lp.linesWord τ₁))) (shores (Lp.linesWord ρ)))
      (Fin.append (currents Lp.frameWord) (currents (Lp.linesWord τ₁)))
      (Fin.append (Fin.append (currents Lp.frameWord) (currents (Lp.linesWord τ₁))) (currents (Lp.linesWord ρ)))
      (orderedProductChart Lp.frameChart (Lp.linesChart τ₁))
      (orderedProductChart (orderedProductChart Lp.frameChart (Lp.linesChart τ₁)) (Lp.linesChart ρ)) := by
  have fI := Lp.frame_iso
  have wF := Lp.frame_wire
  have l1I := Lp.linesChart_iso τ₁
  have lrI := Lp.linesChart_iso ρ
  have wL1 := Lp.linesChart_wire τ₁
  have wLr := Lp.linesChart_wire ρ
  have KS := Rp.currentCodeMapBank_series (by convert fI) unitF (Lp.cupsRight_mem cup ρ fR hstep)
  have wFL1 := Rp.currentCodeMapBank_parallel wF wL1
  rw [Matrix.one_kronecker_one] at wFL1
  have A2 := bank_emptyInputRight_drop _ _ (Rp.currentCodeMapBank_parallel wFL1 KS)
  have A3 := Rp.currentCodeMapBank_assocOutputRight A2
  have wFLr := Rp.currentCodeMapBank_parallel wF wLr
  rw [Matrix.one_kronecker_one] at wFLr
  have wB := Rp.currentCodeMapBank_parallel wL1 wFLr
  rw [Matrix.one_kronecker_one] at wB
  have B1 := Rp.currentCodeMapBank_assocOutputLeft wB
  have C := Rp.currentCodeMapBank_parallel (Lp.linesPassFrame_mem lpM pass τ₁) wLr
  have BC := Rp.currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ l1I fI) lrI) B1 C
  have FBC := Rp.currentCodeMapBank_parallel wF BC
  have A4 := Rp.currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ fI (orderedProductChart_isometry _ _ l1I
      (orderedProductChart_isometry _ _ fI lrI))) A3 FBC
  have A5 := Rp.currentCodeMapBank_assocOutputLeft A4
  have wE := Rp.currentCodeMapBank_parallel wF wFL1
  rw [Matrix.one_kronecker_one] at wE
  have E := Rp.currentCodeMapBank_parallel (Rp.currentCodeMapBank_assocOutputLeft wE) wLr
  have A6 := Rp.currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ fI
      (orderedProductChart_isometry _ _ fI l1I)) lrI) A5 E
  have Mm := Rp.currentCodeMapBank_parallel (Rp.currentCodeMapBank_parallel mulF wL1) wLr
  have A7 := Rp.currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _
      (orderedProductChart_isometry _ _ fI fI) l1I) lrI) A6 Mm
  refine (congrArg (· ∈ _) ?_).mp A7
  ext ⟨⟨t', y'⟩, yr⟩ ⟨t, y⟩
  rw [kronOne_mul_apply]
  simp only [kronOne_mul_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    oneKron_mul_apply, Matrix.submatrix_apply, id, mul_submatrixOne_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodAssoc_apply, Equiv.prodPUnit_symm_apply,
    Prod.mk.injEq, id, Matrix.mul_apply, Matrix.of_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
    zero_mul, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true, LineCoords.revOneOf]
  rw [Fintype.sum_eq_single t (fun x hx => Finset.sum_eq_zero fun x₁ _ => by
    rw [Fintype.sum_eq_single x (fun x₂ h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm h])]
    simp [hx])]
  refine Finset.sum_congr rfl fun x₁ _ => congrArg (frameMul t' (t, x₁) * ·) ?_
  rw [Fintype.sum_eq_single t (fun x₂ h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm h]),
    Fintype.sum_eq_single x₁ (fun x₃ h => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm h]),
    Fintype.sum_eq_single y' (fun x₄ h => by simp [Ne.symm h])]
  simp only [ite_true]
  rw [Fintype.sum_eq_single y (fun a h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
    simp [h])]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun x₅ _ => ?_
  rw [Fintype.sum_eq_single yr (fun x₆ h => by simp [Ne.symm h])]
  simp only [ite_true]
  ring

include pass in
/-- **The cups of new lines merged from the right into the frame unit are a member** next to two blocks (Lemma 13.27
rule 3): the left ends of the cups of lines of the sorts `ρ` merged from the right by `fR` into the frame unit of the
first reference, the right ends passing the second frame to the front of its block; when the cup weights vanish between
sorts, the merges vanish off the sorts of the lines, the passages `lpM` of the lines read the passage `lp` of the
points, and the frame product, the frame unit, the passages and the cups merged into the frame are members. -/
theorem placement_revCups (hcupS : ∀ c c', sortP c ≠ sortP c' → cup c c' = 0) (frameMul : Matrix T (T × T) ℂ)
    (u : T → ℂ)
    (mulF : frameMul ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores Lp.frameWord))
      (shores Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) (currents Lp.frameWord)
      (orderedProductChart Lp.frameChart Lp.frameChart) Lp.frameChart)
    (unitF : (Matrix.of fun t (_ : Unit) => u t : Matrix T Unit ℂ) ∈ Rp.currentCodeMapBank
      (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord) (currents (.empty : Word (Letter Rp)))
      (currents Lp.frameWord) (emptyChart qP) Lp.frameChart)
    (lp : P → T → P → T → ℂ) (hlp : ∀ s a c, lpM s a c = lp (Lp.linePt a.2) a.1 (Lp.linePt c.1) c.2)
    {W : ℕ} (ρ : Fin W → D.sorts) (fR : Fin W → P → Matrix T T ℂ) (hR0 : ∀ j c, sortP c ≠ ρ j → fR j c = 0)
    (step : ∀ j, Lp.cupRightMat cup (fR j) (ρ j) ∈ Rp.currentCodeMapBank
      (shores Lp.frameWord) (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord (ρ j))))
      (currents Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord (ρ j))))
      Lp.frameChart (orderedProductChart Lp.frameChart (Lp.lineChart (ρ j))))
    {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    lineBankMem D sortP T Lp.placement (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨W + p₂, Fin.append ρ τ₂⟩)))
      (lineRevCupsPB D sortP cup frameMul u lp ρ fR τ₁ τ₂) := by
  have wFL1 := Rp.currentCodeMapBank_parallel Lp.frame_wire (Lp.linesChart_wire τ₁)
  rw [Matrix.one_kronecker_one] at wFL1
  have wFL2 := Rp.currentCodeMapBank_parallel Lp.frame_wire (Lp.linesChart_wire τ₂)
  rw [Matrix.one_kronecker_one] at wFL2
  have Z1 := Rp.currentCodeMapBank_parallel (Lp.revOne_mem cup lpM pass frameMul u mulF unitF ρ fR step τ₁) wFL2
  have Z2 := Rp.currentCodeMapBank_assocOutputRight Z1
  have Z3 := Rp.currentCodeMapBank_parallel wFL1 (Lp.revTwo_mem lpM pass ρ τ₂ (Fin.append ρ τ₂) (fun _ => rfl))
  have Z := Rp.currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ Lp.frame_iso (Lp.linesChart_iso τ₁))
      (orderedProductChart_isometry _ _ (Lp.linesChart_iso ρ)
        (orderedProductChart_isometry _ _ Lp.frame_iso (Lp.linesChart_iso τ₂)))) Z2 Z3
  refine lineBankMem_of_mem _ ?_
  have r := Rp.currentCodeMapBank_recastCuts
    (u' := shores (.tensor (Lp.blockWord τ₁) (Lp.blockWord τ₂)))
    (v' := shores (.tensor (Lp.blockWord τ₁) (Lp.blockWord (Fin.append ρ τ₂))))
    (p' := currents (.tensor (Lp.blockWord τ₁) (Lp.blockWord τ₂)))
    (q' := currents (.tensor (Lp.blockWord τ₁) (Lp.blockWord (Fin.append ρ τ₂))))
    (A' := orderedProductChart (Lp.blockChart τ₁) (Lp.blockChart τ₂))
    (B' := orderedProductChart (Lp.blockChart τ₁) (Lp.blockChart (Fin.append ρ τ₂))) Z rfl rfl
    ((congrArg₂ Fin.append (shores_tensor _ _).symm (shores_tensor _ _).symm).trans (shores_tensor _ _).symm)
    ((congrArg₂ Fin.append (shores_tensor _ _).symm (shores_tensor _ _).symm).trans (shores_tensor _ _).symm)
    ((congrArg₂ Fin.append (currents_tensor _ _).symm (currents_tensor _ _).symm).trans (currents_tensor _ _).symm)
    ((congrArg₂ Fin.append (currents_tensor _ _).symm (currents_tensor _ _).symm).trans (currents_tensor _ _).symm)
    ((Lp.blockEquiv τ₁).prodCongr (Lp.blockEquiv τ₂))
    ((Lp.blockEquiv τ₁).prodCongr (Lp.blockEquiv (Fin.append ρ τ₂)))
    (by ext z x; rfl) (by ext z x; rfl)
  refine (congrArg (· ∈ _) ?_).mpr r
  ext ⟨i₁', i₂'⟩ ⟨i₁, i₂⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map]
  rw [oneKron_mul_apply]
  simp only [Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
  set R2 := Lp.revTwoOf lpM ρ τ₂ (Fin.append ρ τ₂) with hR2
  set R1 := Lp.revOneOf cup lpM frameMul u ρ fR τ₁ with hR1
  have hcol : ∀ x : Lp.LinesTup ρ, (∑ x₁, ∑ y, if (x₁, y) = Lp.blockEquiv τ₂ i₂ then
      R2 (Lp.blockEquiv (Fin.append ρ τ₂) i₂') (x, x₁, y) * R1 (Lp.blockEquiv τ₁ i₁', x) (Lp.blockEquiv τ₁ i₁)
        else 0) =
      R2 (Lp.blockEquiv (Fin.append ρ τ₂) i₂') (x, Lp.blockEquiv τ₂ i₂) *
        R1 (Lp.blockEquiv τ₁ i₁', x) (Lp.blockEquiv τ₁ i₁) := by
    intro x
    rw [← Fintype.sum_prod_type' (f := fun x₁ y => if (x₁, y) = Lp.blockEquiv τ₂ i₂ then
      R2 (Lp.blockEquiv (Fin.append ρ τ₂) i₂') (x, x₁, y) * R1 (Lp.blockEquiv τ₁ i₁', x) (Lp.blockEquiv τ₁ i₁)
        else 0)]
    rw [Finset.sum_ite_eq' Finset.univ (Lp.blockEquiv τ₂ i₂)]
    simp
  rw [Finset.sum_congr rfl fun x _ => hcol x]
  have hbe : ∀ {p : ℕ} (τ : Fin p → D.sorts) (i : Fin (Fintype.card (SlotPB D sortP (T := T) τ))),
      Lp.blockEquiv τ i = ((slotPB D sortP τ i).1, Lp.pointsLines τ (slotPB D sortP τ i).2) :=
    fun _ _ => rfl
  simp only [hbe]
  set A₁ := slotPB D sortP τ₁ i₁' with hA₁
  set A₂ := slotPB D sortP (Fin.append ρ τ₂) i₂' with hA₂
  set C₁ := slotPB D sortP τ₁ i₁ with hC₁
  set C₂ := slotPB D sortP τ₂ i₂ with hC₂
  have hTwo : ∀ yr, R2 (A₂.1, Lp.pointsLines (Fin.append ρ τ₂) A₂.2) (yr, C₂.1, Lp.pointsLines τ₂ C₂.2) =
      if Lp.pointsLines τ₂ C₂.2 = Lp.secondTup ρ τ₂ (Lp.pointsLines (Fin.append ρ τ₂) A₂.2) then
        Lp.linesPassFrame lpM ρ (A₂.1, Lp.firstTup ρ τ₂ (Lp.pointsLines (Fin.append ρ τ₂) A₂.2)) (yr, C₂.1)
      else 0 := fun yr =>
    Lp.sum_linesAppendMat_first ρ τ₂ _ _ (fun yr' => Lp.linesPassFrame lpM ρ (A₂.1, yr') (yr, C₂.1))
  simp only [hTwo]
  unfold lineRevCupsMat
  rw [Matrix.of_apply]
  dsimp only
  have hcond : ((fun i => A₂.2.1 (Fin.natAdd W i)) = C₂.2.1) ↔
      Lp.pointsLines τ₂ C₂.2 = Lp.secondTup ρ τ₂ (Lp.pointsLines (Fin.append ρ τ₂) A₂.2) := by
    rw [Lp.linesTup_eq_iff]
    constructor
    · intro h l
      rw [LineCoords.linePt_secondTup, Lp.pointsLines_pt, Lp.pointsLines_pt]
      exact (congrFun h l).symm
    · intro h
      funext l
      have := h l
      rw [LineCoords.linePt_secondTup, Lp.pointsLines_pt, Lp.pointsLines_pt] at this
      exact this.symm
  by_cases hc : (fun i => A₂.2.1 (Fin.natAdd W i)) = C₂.2.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    simp only [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mp hc))]
    have hState0 : ∀ c : Fin W → P, (¬ ∀ j, sortP (c j) = ρ j) → lineRevCupsState u fR c = 0 := fun c hc' => by
      obtain ⟨j, hj⟩ := not_forall.mp hc'
      have h0 : fwdProd (fun j => fR j (c j)) = 0 := fwdProd_eq_zero (fun j => fR j (c j)) j (hR0 j (c j) hj)
      funext s
      simp only [lineRevCupsState, h0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, Pi.zero_apply]
    rw [Lp.sum_typed ρ _ (fun c hc' => by
      simp only [hState0 c hc', Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero])]
    have hsortx : ∀ (x : Lp.LinesTup ρ) (j : Fin W), sortP (Lp.linePt (x j)) = ρ j := fun x j =>
      ((Lp.lineEquiv _).symm (x j)).2
    rw [Finset.sum_congr rfl fun x _ => Lp.sum_typed ρ _ (fun c' hc' => by
      obtain ⟨j, hj⟩ := not_forall.mp hc'
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (hcupS _ _ (fun e => hj (e.symm.trans (hsortx x j)))),
        zero_mul, zero_mul])]
    rw [hR1]
    simp only [Lp.revOneOf_apply, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hpl : ∀ {p : ℕ} (τ : Fin p → D.sorts) (z : TypedPoints D sortP τ),
        (fun l => Lp.linePt (Lp.pointsLines τ z l)) = z.1 := fun τ z => funext fun l => Lp.pointsLines_pt τ z l
    have hfirstP : (fun l => Lp.linePt (Lp.firstTup ρ τ₂ (Lp.pointsLines (Fin.append ρ τ₂) A₂.2) l)) =
        fun j => A₂.2.1 (Fin.castAdd p₂ j) :=
      funext fun l => by rw [LineCoords.linePt_firstTup, Lp.pointsLines_pt]
    simp only [Lp.linesPassFrame_apply lpM lp hlp, hpl, hfirstP]
    simp only [lineRevCupsState, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t'' _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t₀ _ => ?_
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    simp only [ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mpr hc)), zero_mul, Finset.sum_const_zero]

end LinePlacement

/-! ## The moved reversed cups of a merged frame -/

section MergedRevCups

variable {L : ExactFieldPresentation} (D : RecordDatum L) {slots : D.sorts → ℕ}
  (MF : MergedFrame D.sorts slots D.rdim) (b : Fin D.slotWord.length → MF.Q) (π : MF.P → MF.P)

/-- The moved state of the cups of a merged frame is the state of the cups merged from the right by the merges of the
moved line coordinates into the places `b`, applied to the frame unit. -/
theorem mergedMovedRevCupState_eq_line (c : Fin D.slotWord.length → MF.P) :
    mergedMovedRevCupState D MF b π c =
      lineRevCupsState MF.frameUnit (fun j c => MF.frameRight (π c) (b j)) c := by
  funext s
  simp only [mergedMovedRevCupState, lineRevCupsState, MergedFrame.frameRightFwd_eq_fwdProd, Matrix.mul_apply,
    frameStateCol, Matrix.of_apply]

/-- The moved reversed cups of a merged frame on physical coordinates are reversed cups of new lines. -/
theorem mergedMovedRevCupMat_eq_line {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    mergedMovedRevCupMat D MF b π τ₁ τ₂ = lineRevCupsMat D MF.sortP MF.cup MF.frameMul MF.frameUnit MF.linePass
      (resSorts D) (fun j c => MF.frameRight (π c) (b j)) τ₁ τ₂ := by
  ext a a'
  unfold mergedMovedRevCupMat lineRevCupsMat
  simp only [Matrix.of_apply]
  refine if_congr Iff.rfl ?_ rfl
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [mergedMovedRevCupFrameOne]
  simp only [mergedMovedRevCupState_eq_line]
  rfl

/-- **The moved reversed cups of a merged frame are reversed cups of new lines**: merged from the right by the merges
of the moved line coordinates into the places `b`, into the frame unit, weighted by the cups of the codes. -/
theorem mergedMovedRevCupPB_eq_line {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    mergedMovedRevCupPB D MF b π τ₁ τ₂ = lineRevCupsPB D MF.sortP MF.cup MF.frameMul MF.frameUnit MF.linePass
      (resSorts D) (fun j c => MF.frameRight (π c) (b j)) τ₁ τ₂ := by
  show (mergedMovedRevCupMat D MF b π τ₁ τ₂).submatrix _ _ = (lineRevCupsMat D MF.sortP MF.cup MF.frameMul
    MF.frameUnit MF.linePass (resSorts D) (fun j c => MF.frameRight (π c) (b j)) τ₁ τ₂).submatrix _ _
  rw [mergedMovedRevCupMat_eq_line]

end MergedRevCups

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {slots : D.sorts → ℕ}
  (MF : MergedFrame D.sorts slots D.rdim) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinePlacement D MF.sortP MF.T (Rp := Rp)) (π : MF.P → MF.P)

/-- **The moved code cups of the labelled reversed resolution are a member** at a placement of the member frame of a
merged frame (Lemma 13.27 rule 3): the left end of the cup of the line `j` moved by `π` and merged
from the right into the
frame unit at the place `b j`, the right ends passing the second frame to the front of its block; when the cup weights
vanish between sorts, the moved merges vanish off the sorts of the lines, and the frame product, the frame unit, the
passages of the lines through the frame and the cups merged into the frame are members. -/
theorem placement_movedRevCups (b : Fin D.slotWord.length → MF.Q)
    (hcupS : ∀ c c', MF.sortP c ≠ MF.sortP c' → MF.cup c c' = 0)
    (hR0 : ∀ j c, MF.sortP c ≠ resSorts D j → MF.frameRight (π c) (b j) = 0)
    (mulF : MF.frameMul ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores Lp.frameWord))
      (shores Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) (currents Lp.frameWord)
      (orderedProductChart Lp.frameChart Lp.frameChart) Lp.frameChart)
    (unitF : (Matrix.of fun t (_ : Unit) => MF.frameUnit t : Matrix MF.T Unit ℂ) ∈ Rp.currentCodeMapBank
      (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord) (currents (.empty : Word (Letter Rp)))
      (currents Lp.frameWord) (emptyChart qP) Lp.frameChart)
    (lpM : ∀ s, Matrix (MF.T × Lp.LineX s) (Lp.LineX s × MF.T) ℂ)
    (hlp : ∀ s a c, lpM s a c = MF.linePass (Lp.linePt a.2) a.1 (Lp.linePt c.1) c.2)
    (pass : ∀ s, lpM s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s)) (shores Lp.frameWord))
      (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord s)))
      (Fin.append (currents (Lp.lineWord s)) (currents Lp.frameWord))
      (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord s)))
      (orderedProductChart (Lp.lineChart s) Lp.frameChart) (orderedProductChart Lp.frameChart (Lp.lineChart s)))
    (step : ∀ j, Lp.cupRightMat MF.cup (fun c => MF.frameRight (π c) (b j)) (resSorts D j) ∈ Rp.currentCodeMapBank
      (shores Lp.frameWord) (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord (resSorts D j))))
      (currents Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord (resSorts D j))))
      Lp.frameChart (orderedProductChart Lp.frameChart (Lp.lineChart (resSorts D j))))
    {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    lineBankMem D MF.sortP MF.T Lp.placement (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨D.slotWord.length + p₂, Fin.append (resSorts D) τ₂⟩)))
      (mergedMovedRevCupPB D MF b π τ₁ τ₂) := by
  rw [mergedMovedRevCupPB_eq_line]
  exact Lp.placement_revCups MF.cup lpM pass hcupS MF.frameMul MF.frameUnit mulF unitF MF.linePass hlp (resSorts D)
    (fun j c => MF.frameRight (π c) (b j)) hR0 step τ₁ τ₂

end LinePlacement

/-! ## The reversed cups at the placement of a code family -/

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

/-- The merge of a code into the slot `j` of the frame from the right: `m(I ⊗ γ_j)`. -/
def rightMergeMat (j : Fin (n + 2)) : Matrix (F.Tup sort) (F.Tup sort × F.X (sort j)) ℂ :=
  F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ slotEmbedding (C := fun i => F.X (sort i)) j)

/-- **A code cup merged into the slot `j` from the right**: the frame beside the new line. -/
def rightCupMat (j : Fin (n + 2)) : Matrix (F.Tup sort × F.X (sort j)) (F.Tup sort) ℂ :=
  Matrix.of fun tc t => rightMergeMat sort j tc.1 (t, tc.2)

/-- The merge of a code line of the sort `s'` into the slot `i` of the frame from the right. -/
def rightMergeAt (i : Fin (n + 2)) (s' : D.sorts) : Matrix (F.Tup sort) (F.Tup sort × F.X s') ℂ :=
  Matrix.of fun t' ty => frameRightState D F (litSlotState D F ⟨s', ty.2⟩ i) t' ty.1

/-- The entries of the right cup matrix at slot `j` are the right frame state of the lit slot state
there. -/
theorem rightCupMat_apply (j : Fin (n + 2)) (c : F.X (sort j)) (t' t : F.Tup sort) :
    rightCupMat sort j (t', c) t = frameRightState D F (litSlotState D F ⟨sort j, c⟩ j) t' t := by
  simp only [rightCupMat, rightMergeMat, frameRightState, litSlotState, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, slotEmbedding, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Sigma.mk.inj_iff, heq_iff_eq, true_and]
  rw [Fintype.sum_eq_single t (fun x hx => Finset.sum_eq_zero fun _ _ => by simp [hx])]
  simp

/-- **A code cup merged into the slot `j` from the right is the cup of the line with diagonal weights**, merged from
the right by the literal states of the points at the slot. -/
theorem rightCupMat_eq (j : Fin (n + 2)) :
    rightCupMat sort j = (codeLineCoords D F).cupRightMat (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
      (fun c => frameRightState D F (litSlotState D F c j)) (sort j) := by
  rw [LineCoords.cupRightMat_delta]
  ext ⟨t', c⟩ t
  exact rightCupMat_apply sort j c t' t

namespace SlotPlacementData

include mul cross unitC in
/-- The right merge at slot `i` into a code of sort `s' = sort i` is in the current code map bank.
-/
theorem rightMergeAt_mem (i : Fin (n + 2)) (s' : D.sorts) (h : sort i = s') :
    rightMergeAt (F := F) sort i s' ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.frameWord sort)) (shores (S.codeWord s'))) (shores (S.frameWord sort))
      (Fin.append (currents (S.frameWord sort)) (currents (S.codeWord s'))) (currents (S.frameWord sort))
      (orderedProductChart (S.frameChart sort) (S.codeChart s')) (S.frameChart sort) := by
  subst h
  refine (congrArg (· ∈ _) ?_).mp
    (currentCodeMapBank_slotMerge F S.codeWord S.codeChart S.codeIso S.codeWire unitC mul cross sort i)
  ext t' ⟨t, c⟩
  exact rightCupMat_apply sort i c t' t

include mul cross unitC comul in
/-- **The cup merged into a slot from the right is a member** from the frame to the frame beside the new line. -/
theorem rightCup_mem (j : Fin (n + 2)) : rightCupMat sort j ∈ Rp.currentCodeMapBank
    (shores (S.frameWord sort)) (Fin.append (shores (S.frameWord sort)) (shores (S.codeWord (sort j))))
    (currents (S.frameWord sort)) (Fin.append (currents (S.frameWord sort)) (currents (S.codeWord (sort j))))
    (S.frameChart sort) (orderedProductChart (S.frameChart sort) (S.codeChart (sort j))) := by
  rw [rightCupMat_eq]
  exact (S.toLine sort).cupRight_mem (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
    (fun c => frameRightState D F (litSlotState D F c j)) (sort j) (S.copyCup_mem unitC comul (sort j))
    (S.rightMergeAt_mem sort mul cross unitC j (sort j) rfl)

end SlotPlacementData

/-- **The right cups of the slots `b`**, the line of `b (W-1)` first: the frame beside the new lines. -/
def cupsRMat : ∀ {W : ℕ} (b : Fin W → Fin (n + 2)),
    Matrix (F.Tup sort × F.Tup (fun i => sort (b i))) (F.Tup sort) ℂ
  | 0, _ => Matrix.of fun ty t => (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ty.1 t
  | _ + 1, b => Matrix.of fun ty t => ∑ t'', cupsRMat (Fin.init b) (ty.1, Fin.init ty.2) t'' *
      rightCupMat sort (b (Fin.last _)) (t'', ty.2 (Fin.last _)) t

/-- The entries of the right cups matrix are the forward product of the right frame states of the
lit slot states. -/
theorem cupsRMat_apply : ∀ {W : ℕ} (b : Fin W → Fin (n + 2)) (y : F.Tup (fun i => sort (b i))) (t' t : F.Tup sort),
    cupsRMat sort b (t', y) t =
      fwdProd (fun j => frameRightState D F (litSlotState D F ⟨sort (b j), y j⟩ (b j))) t' t
  | 0, b, y, t', t => rfl
  | W + 1, b, y, t', t => by
    show ∑ t'', cupsRMat sort (Fin.init b) (t', Fin.init y) t'' *
      rightCupMat sort (b (Fin.last W)) (t'', y (Fin.last W)) t = _
    rw [fwdProd_last, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t'' _ => ?_
    rw [rightCupMat_apply]
    exact congrArg (· * _) (cupsRMat_apply (Fin.init b) (Fin.init y) t' t'')

/-- **The right cups of the slots `b` are the cups of their lines with diagonal weights**, merged from the right by the
literal states of the points at the slots. -/
theorem cupsRMat_eq {W : ℕ} (b : Fin W → Fin (n + 2)) :
    cupsRMat sort b = (codeLineCoords D F).cupsRightMat (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
      (fun i => sort (b i)) (fun j c => frameRightState D F (litSlotState D F c (b j))) := by
  ext ⟨t', y⟩ t
  exact (cupsRMat_apply sort b y t' t).trans ((codeLineCoords D F).cupsRightMat_delta (fun i => sort (b i))
    (fun j c => frameRightState D F (litSlotState D F c (b j))) y t' t).symm

namespace SlotPlacementData

end SlotPlacementData

/-- **The first reference multiplied on its right by the state of the cups**, beside the new lines: the state passes
the lines of the first block, then the frame product. -/
def revOneMat {W p₁ : ℕ} (b : Fin W → Fin (n + 2)) (τ₁ : Fin p₁ → D.sorts) :
    Matrix ((F.Tup sort × F.Tup τ₁) × F.Tup (fun i => sort (b i))) (F.Tup sort × F.Tup τ₁) ℂ :=
  Matrix.of fun r c => ∑ t'', F.frameMul sort r.1.1 (c.1, t'') *
    ∑ s, (∑ t, cupsRMat sort b (s, r.2) t) * linesPassFrame sort τ₁ (t'', r.1.2) (c.2, s)

/-- The first reference multiplied on its right by the state of the cups is the state of the cups with diagonal weights
merged into the frame unit of the codes. -/
theorem revOneMat_eq {W p₁ : ℕ} (b : Fin W → Fin (n + 2)) (τ₁ : Fin p₁ → D.sorts) :
    revOneMat sort b τ₁ = (codeLineCoords D F).revOneOf (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
      (linePassOf (F := F) (sort := sort)) (F.frameMul sort) (F.frameUnit sort) (fun i => sort (b i))
      (fun j c => frameRightState D F (litSlotState D F c (b j))) τ₁ := by
  unfold revOneMat LineCoords.revOneOf
  rw [cupsRMat_eq, codeLineCoords_linesPassFrame]
  simp only [CodeFamily.frameUnit, mul_one]
  rfl

variable (adj : Rp.AdjointClosed)

namespace SlotPlacementData

include mul cross unitC comul adj in
/-- The first reversed one-block matrix is in the current code map bank. -/
theorem revOne_mem {W p₁ : ℕ} (b : Fin W → Fin (n + 2)) (τ₁ : Fin p₁ → D.sorts) :
    revOneMat sort b τ₁ ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.frameWord sort)) (shores (S.linesWord τ₁)))
      (Fin.append (Fin.append (shores (S.frameWord sort)) (shores (S.linesWord τ₁)))
        (shores (S.linesWord (fun i => sort (b i)))))
      (Fin.append (currents (S.frameWord sort)) (currents (S.linesWord τ₁)))
      (Fin.append (Fin.append (currents (S.frameWord sort)) (currents (S.linesWord τ₁)))
        (currents (S.linesWord (fun i => sort (b i)))))
      (orderedProductChart (S.frameChart sort) (S.linesChart τ₁))
      (orderedProductChart (orderedProductChart (S.frameChart sort) (S.linesChart τ₁))
        (S.linesChart (fun i => sort (b i)))) := by
  rw [revOneMat_eq]
  exact (S.toLine sort).revOne_mem (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
    (linePassOf (F := F) (sort := sort)) (S.linePassOf_mem sort cross adj) (F.frameMul sort) (F.frameUnit sort)
    (palette_frameMul F S.codeWord S.codeChart S.codeIso S.codeWire mul cross sort)
    (palette_frameUnit (fun i => S.codeWord (sort i)) (fun i => S.codeChart (sort i)) (fun i => unitC (sort i)))
    (fun i => sort (b i)) (fun j c => frameRightState D F (litSlotState D F c (b j))) (fun j => by
      have h := S.rightCup_mem sort mul cross unitC comul (b j)
      rw [rightCupMat_eq] at h
      exact h) τ₁

end SlotPlacementData

/-- **The new lines pass the second frame and join its block.** -/
def revTwoMat {W p₂ : ℕ} (b : Fin W → Fin (n + 2)) (τ₂ : Fin p₂ → D.sorts) (τ' : Fin (W + p₂) → D.sorts) :
    Matrix (F.Tup sort × F.Tup τ') (F.Tup (fun i => sort (b i)) × (F.Tup sort × F.Tup τ₂)) ℂ :=
  Matrix.of fun r c => ∑ yr', linesAppendMat (fun i => sort (b i)) τ₂ τ' r.2 (yr', c.2.2) *
    linesPassFrame sort (fun i => sort (b i)) (r.1, yr') (c.1, c.2.1)

/-- The new lines passing the second frame of the codes are the new code lines passing it. -/
theorem revTwoMat_eq {W p₂ : ℕ} (b : Fin W → Fin (n + 2)) (τ₂ : Fin p₂ → D.sorts) (τ' : Fin (W + p₂) → D.sorts) :
    revTwoMat sort b τ₂ τ' =
      (codeLineCoords D F).revTwoOf (linePassOf (F := F) (sort := sort)) (fun i => sort (b i)) τ₂ τ' := by
  unfold revTwoMat LineCoords.revTwoOf
  rw [codeLineCoords_linesPassFrame, codeLineCoords_linesAppendMat]
  rfl

namespace SlotPlacementData

include cross adj in
/-- The second reversed one-block matrix is in the current code map bank. -/
theorem revTwo_mem {W p₂ : ℕ} (b : Fin W → Fin (n + 2)) (τ₂ : Fin p₂ → D.sorts) (τ' : Fin (W + p₂) → D.sorts)
    (hτ : ∀ l, τ' l = Fin.append (fun i => sort (b i)) τ₂ l) :
    revTwoMat sort b τ₂ τ' ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.linesWord (fun i => sort (b i))))
        (Fin.append (shores (S.frameWord sort)) (shores (S.linesWord τ₂))))
      (Fin.append (shores (S.frameWord sort)) (shores (S.linesWord τ')))
      (Fin.append (currents (S.linesWord (fun i => sort (b i))))
        (Fin.append (currents (S.frameWord sort)) (currents (S.linesWord τ₂))))
      (Fin.append (currents (S.frameWord sort)) (currents (S.linesWord τ')))
      (orderedProductChart (S.linesChart (fun i => sort (b i)))
        (orderedProductChart (S.frameChart sort) (S.linesChart τ₂)))
      (orderedProductChart (S.frameChart sort) (S.linesChart τ')) := by
  rw [revTwoMat_eq]
  exact (S.toLine sort).revTwo_mem (linePassOf (F := F) (sort := sort)) (S.linePassOf_mem sort cross adj)
    (fun i => sort (b i)) τ₂ τ' hτ

end SlotPlacementData

/-- The lit slot state of a point whose sort differs from the slot's sort is zero. -/
theorem litSlotState_eq_zero (c : F.Pt) (i : Fin (n + 2)) (h : c.1 ≠ sort i) :
    litSlotState D F (sort := sort) c i = 0 := by
  funext t
  simp only [litSlotState, Pi.zero_apply]
  rw [ite_eq_right_iff]
  intro e
  exact absurd (congrArg Sigma.fst e).symm h

/-- The state of the cups of the labelled reversed resolution is the state of the cups merged from the right by the
literal states of the points at the slots of the lines, applied to the frame unit of the codes. -/
theorem revCupState_eq_line (slotOf : Fin D.slotWidth → Fin (n + 2)) (c : Fin D.slotWord.length → F.Pt) :
    revCupState D F (sort := sort) slotOf c = lineRevCupsState (F.frameUnit sort)
      (fun j c => frameRightState D F (litSlotState D F c (lineSlot D slotOf j))) c := by
  funext s
  simp only [revCupState, lineRevCupsState, Matrix.mul_apply, Matrix.of_apply]

/-- **The code cups of the labelled reversed resolution are reversed cups of new lines of the resolution sorts with
diagonal weights**, merged from the right by the literal states of the points at the slots of the lines into the frame
unit of the codes. -/
theorem slotResRevCupPB_eq_line (slotOf : Fin D.slotWidth → Fin (n + 2)) {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts)
    (τ₂ : Fin p₂ → D.sorts) :
    slotResRevCupPB D F (sort := sort) slotOf τ₁ τ₂ = lineRevCupsPB D (Sigma.fst : F.Pt → D.sorts)
      (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0) (F.frameMul sort) (F.frameUnit sort) (F.linePass sort)
      (resSorts D) (fun j c => frameRightState D F (litSlotState D F c (lineSlot D slotOf j))) τ₁ τ₂ := by
  show (slotResRevCupMat D F (sort := sort) slotOf τ₁ τ₂).submatrix _ _ =
    (lineRevCupsMat D (Sigma.fst : F.Pt → D.sorts) (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
      (F.frameMul sort) (F.frameUnit sort) (F.linePass sort) (resSorts D)
      (fun j c => frameRightState D F (litSlotState D F c (lineSlot D slotOf j))) τ₁ τ₂).submatrix _ _
  congr 1
  ext a a'
  simp only [slotResRevCupMat, lineRevCupsMat, Matrix.of_apply, sum_delta_pair, revCupFrameOne,
    revCupState_eq_line, cablePass'_eq_lineCable]

namespace SlotPlacementData

variable (slotOf : Fin D.slotWidth → Fin (n + 2))
  (hρ : ∀ j, sort (lineSlot D slotOf j) = resSorts D j)

include mul cross unitC comul adj hρ in
/-- **The code cups of the labelled reversed resolution are a member** (Lemma 13.27 rule 3): the field `resRev` of
`SlotMembers` at the placement. -/
theorem placement_resRev {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    bankMem D F sort (S.placement sort) (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨D.slotWord.length + p₂, Fin.append (resSorts D) τ₂⟩)))
      (slotResRevCupPB D F (sort := sort) slotOf τ₁ τ₂) := by
  rw [slotResRevCupPB_eq_line]
  exact (S.toLine sort).placement_revCups (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
    (linePassOf (F := F) (sort := sort)) (S.linePassOf_mem sort cross adj)
    (fun c c' h => ite_eq_right fun e => h (congrArg Sigma.fst e)) (F.frameMul sort) (F.frameUnit sort)
    (palette_frameMul F S.codeWord S.codeChart S.codeIso S.codeWire mul cross sort)
    (palette_frameUnit (fun i => S.codeWord (sort i)) (fun i => S.codeChart (sort i)) (fun i => unitC (sort i)))
    (F.linePass sort) (fun s a c => (linePass_same sort s a.2 c.1 a.1 c.2).symm) (resSorts D)
    (fun j c => frameRightState D F (litSlotState D F c (lineSlot D slotOf j)))
    (fun j c h => by
      show frameRightState D F (litSlotState D F c (lineSlot D slotOf j)) = 0
      rw [litSlotState_eq_zero sort c _ (by rw [hρ j]; exact h)]
      ext t' t
      simp [frameRightState])
    (fun j => (S.toLine sort).cupRight_mem (fun c c' : F.Pt => if c = c' then (1 : ℂ) else 0)
      (fun c => frameRightState D F (litSlotState D F c (lineSlot D slotOf j))) (resSorts D j)
      (S.copyCup_mem unitC comul (resSorts D j))
      (S.rightMergeAt_mem sort mul cross unitC (lineSlot D slotOf j) (resSorts D j) (hρ j))) τ₁ τ₂

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
