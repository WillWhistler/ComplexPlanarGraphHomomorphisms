module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberLegOps

/-!
# The crossing of two adjacent lines of a block as a member

Lemma 13.28 (the crossings of the codes are part of the data and extend to words by cabling; the exchanges
are symmetric), Theorem 15.11 (the crossings of the outer codes).

At a placement of a member frame (lines with the last line outermost), the crossing of the lines `i` and `i + 1` of a
block (`slotCrossMat` with a crossing `C` of the lines) is a member when the crossing of the lines of every two sorts
is (`LinePlacement.placement_cross`). The line part is proved by induction on the number of lines
(`LinesPlacement.linesCross_mem`): at the last two lines it is the crossing of their lines next to the identity of
the first lines, reassociated; below, it is the crossing of the first lines next to the identity of the last.
Identities and crossings across sorts that are equal but not syntactically so are read on the lines
(`LineCoords.linesAcross`, `LineCoords.wireAcross`, `LineCoords.crossAcross`).

At the placement of a code family (`SlotPlacementData.placement`) the crossing is the fused crossing of the codes
(`SlotPlacementData.placement_cross`).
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

/-- The swap of the last two positions fixes every position below them. -/
theorem swap_last_fixes {q : ℕ} (l : Fin q) :
    Equiv.swap (Fin.last q).castSucc (Fin.last q).succ l.castSucc.castSucc = l.castSucc.castSucc := by
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · intro h
    have := congrArg Fin.val h
    simp at this
    omega

/-- A swap of adjacent positions commutes with `castSucc` on positions. -/
theorem swap_castSucc {q : ℕ} (j : Fin (q + 1)) (l : Fin (q + 2)) :
    Equiv.swap j.castSucc.castSucc j.castSucc.succ l.castSucc = (Equiv.swap j.castSucc j.succ l).castSucc := by
  rcases eq_or_ne l j.castSucc with rfl | h1
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    rfl
  rcases eq_or_ne l j.succ with rfl | h2
  · rw [show j.succ.castSucc = j.castSucc.succ from rfl, Equiv.swap_apply_right, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne]
  · intro h
    exact h1 (Fin.castSucc_injective _ h)
  · intro h
    apply h2
    apply Fin.castSucc_injective
    rw [h]
    rfl

/-- A swap of two adjacent non-final positions fixes the last position. -/
theorem swap_castSucc_last {q : ℕ} (j : Fin (q + 1)) :
    Equiv.swap j.castSucc.castSucc j.castSucc.succ (Fin.last (q + 2)) = Fin.last (q + 2) := by
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · intro h
    have := congrArg Fin.val h
    simp at this
    omega

namespace SlotPlacementData

/-- The product of a guarded value and a guarded one is the value guarded by the conjunction. -/
theorem ite_mul_ite_one {P Q : Prop} [Decidable P] [Decidable Q] (X : ℂ) :
    (if P then X else 0) * (if Q then 1 else 0) = if P ∧ Q then X else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- The product of a guarded one and a guarded value is the value guarded by the conjunction. -/
theorem ite_one_mul_ite {P Q : Prop} [Decidable P] [Decidable Q] (X : ℂ) :
    (if P then (1 : ℂ) else 0) * (if Q then X else 0) = if P ∧ Q then X else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- A tuple equals the crossing of `x` at lines `i, i+1` (with the values of `x''` there) exactly
when it agrees with `x` off those two lines. -/
theorem crossLines_iff {P : Type} {q : ℕ} (x'' x : Fin (q + 2) → P) (i : Fin (q + 1)) :
    x'' = SlotReaders.crossLines x i (x'' i.castSucc) (x'' i.succ) ↔
      ∀ l, l ≠ i.castSucc → l ≠ i.succ → x'' l = x l := by
  constructor
  · intro h l h1 h2
    have := congrFun h l
    rw [this]
    simp only [SlotReaders.crossLines, Function.update_apply, h1, h2, ite_false]
  · intro h
    funext l
    simp only [SlotReaders.crossLines, Function.update_apply]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · exact h l h2 h1

end SlotPlacementData

/-! ## The crossing at a placement of a member frame -/

namespace LineCoords

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} (Lc : LineCoords D sortP) (C : Matrix (P × P) (P × P) ℂ)

/-- **The identity of a block of lines across equal sorts**, on the lines. -/
def linesAcross {p : ℕ} (τ₁ τ₂ : Fin p → D.sorts) : Matrix (Lc.LinesTup τ₂) (Lc.LinesTup τ₁) ℂ :=
  fun y' y => if ∀ l, Lc.linePt (y' l) = Lc.linePt (y l) then 1 else 0

/-- **The identity of the lines of a sort across equal sorts**, on the lines. -/
def wireAcross (a a' : D.sorts) : Matrix (Lc.LineX a') (Lc.LineX a) ℂ :=
  fun y' y => if Lc.linePt y' = Lc.linePt y then 1 else 0

/-- **The crossing `C` of the lines of two sorts across equal sorts**, on the lines. -/
def crossAcross (a b a' b' : D.sorts) : Matrix (Lc.LineX a' × Lc.LineX b') (Lc.LineX a × Lc.LineX b) ℂ :=
  fun yz uv => C (Lc.linePt yz.1, Lc.linePt yz.2) (Lc.linePt uv.1, Lc.linePt uv.2)

/-- **The lines of a block with `i` and `i + 1` crossed by `C`**, on the lines: the other lines unchanged. -/
def linesCrossMat {q : ℕ} (τ τ'' : Fin (q + 2) → D.sorts) (i : Fin (q + 1)) :
    Matrix (Lc.LinesTup τ'') (Lc.LinesTup τ) ℂ :=
  fun y'' y => if ∀ l, l ≠ i.castSucc → l ≠ i.succ → Lc.linePt (y'' l) = Lc.linePt (y l) then
    C (Lc.linePt (y'' i.castSucc), Lc.linePt (y'' i.succ)) (Lc.linePt (y i.castSucc), Lc.linePt (y i.succ)) else 0

/-- The line point map of a sort is injective. -/
theorem linePt_injective (s : D.sorts) : Function.Injective (Lc.linePt (s := s)) :=
  fun _ _ h => (Lc.lineEquiv s).symm.injective (Subtype.ext h)

/-- The transport of a block of lines along the identity of sorts is the identity. -/
theorem linesAcross_self {p : ℕ} (τ : Fin p → D.sorts) : Lc.linesAcross τ τ = 1 := by
  ext y' y
  simp only [linesAcross, Matrix.one_apply]
  exact if_congr (Lc.linesTup_eq_iff y' y).symm rfl rfl

/-- The transport of a line along the identity of sorts is the identity. -/
theorem wireAcross_self (a : D.sorts) : Lc.wireAcross a a = 1 := by
  ext y' y
  simp only [wireAcross, Matrix.one_apply]
  exact if_congr (Lc.linePt_injective a).eq_iff rfl rfl

end LineCoords

namespace LinesPlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinesPlacement D sortP (Rp := Rp)) (C : Matrix (P × P) (P × P) ℂ)

/-- The transport of a block of lines between equal sort lists is in the current code map bank. -/
theorem linesAcross_mem {p : ℕ} (τ₁ τ₂ : Fin p → D.sorts) (h : ∀ l, τ₂ l = τ₁ l) :
    Lp.linesAcross τ₁ τ₂ ∈ Rp.currentCodeMapBank (shores (Lp.linesWord τ₁)) (shores (Lp.linesWord τ₂))
      (currents (Lp.linesWord τ₁)) (currents (Lp.linesWord τ₂)) (Lp.linesChart τ₁) (Lp.linesChart τ₂) := by
  obtain rfl : τ₂ = τ₁ := funext h
  rw [LineCoords.linesAcross_self]
  exact Lp.linesChart_wire τ₂

/-- The transport of a line between equal sorts is in the current code map bank. -/
theorem wireAcross_mem (a a' : D.sorts) (h : a' = a) :
    Lp.wireAcross a a' ∈ Rp.currentCodeMapBank (shores (Lp.lineWord a)) (shores (Lp.lineWord a'))
      (currents (Lp.lineWord a)) (currents (Lp.lineWord a')) (Lp.lineChart a) (Lp.lineChart a') := by
  subst h
  rw [LineCoords.wireAcross_self]
  exact Lp.lineWire _

variable (cross : ∀ s t, Lp.crossAcross C s t t s ∈ Rp.currentCodeMapBank
  (Fin.append (shores (Lp.lineWord s)) (shores (Lp.lineWord t)))
  (Fin.append (shores (Lp.lineWord t)) (shores (Lp.lineWord s)))
  (Fin.append (currents (Lp.lineWord s)) (currents (Lp.lineWord t)))
  (Fin.append (currents (Lp.lineWord t)) (currents (Lp.lineWord s)))
  (orderedProductChart (Lp.lineChart s) (Lp.lineChart t)) (orderedProductChart (Lp.lineChart t) (Lp.lineChart s)))

include cross in
/-- The crossing of two adjacent lines, from sorts `a, b` to `b, a`, is in the current code map
bank. -/
theorem crossAcross_mem (a b a' b' : D.sorts) (ha : a' = b) (hb : b' = a) :
    Lp.crossAcross C a b a' b' ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord a)) (shores (Lp.lineWord b)))
      (Fin.append (shores (Lp.lineWord a')) (shores (Lp.lineWord b')))
      (Fin.append (currents (Lp.lineWord a)) (currents (Lp.lineWord b)))
      (Fin.append (currents (Lp.lineWord a')) (currents (Lp.lineWord b')))
      (orderedProductChart (Lp.lineChart a) (Lp.lineChart b))
      (orderedProductChart (Lp.lineChart a') (Lp.lineChart b')) := by
  subst ha hb
  exact cross _ _

include cross in
/-- **The crossing of the last two lines** at the lines of a block. -/
theorem linesCross_last {q : ℕ} (τ τ'' : Fin (q + 2) → D.sorts)
    (h : ∀ l, τ'' l = τ (Equiv.swap (Fin.last q).castSucc (Fin.last q).succ l)) :
    Lp.linesCrossMat C τ τ'' (Fin.last q) ∈ Rp.currentCodeMapBank (shores (Lp.linesWord τ))
      (shores (Lp.linesWord τ'')) (currents (Lp.linesWord τ)) (currents (Lp.linesWord τ'')) (Lp.linesChart τ)
      (Lp.linesChart τ'') := by
  have la := Lp.linesAcross_mem (Fin.init (Fin.init τ)) (Fin.init (Fin.init τ'')) (fun l => by
    simp only [Fin.init]
    rw [h, swap_last_fixes])
  have ca := Lp.crossAcross_mem C cross (τ (Fin.last q).castSucc) (τ (Fin.last q).succ)
    (τ'' (Fin.last q).castSucc) (τ'' (Fin.last q).succ) (by rw [h, Equiv.swap_apply_left])
    (by rw [h, Equiv.swap_apply_right])
  have P1 := Rp.currentCodeMapBank_assocOutputLeft
    (Rp.currentCodeMapBank_assocInputLeft (Rp.currentCodeMapBank_parallel la ca))
  have r := Rp.currentCodeMapBank_recastCuts
    (u' := shores (Lp.linesWord τ)) (v' := shores (Lp.linesWord τ''))
    (p' := currents (Lp.linesWord τ)) (q' := currents (Lp.linesWord τ''))
    (A' := Lp.linesChart τ) (B' := Lp.linesChart τ'') P1 rfl rfl
    (by
      exact (congrArg (fun w => Fin.append w (shores (Lp.lineWord (τ (Fin.last q).succ))))
        (shores_tensor (Lp.linesWord (Fin.init (Fin.init τ))) (Lp.lineWord (τ (Fin.last q).castSucc))).symm).trans
        (shores_tensor (.tensor (Lp.linesWord (Fin.init (Fin.init τ))) (Lp.lineWord (τ (Fin.last q).castSucc)))
          (Lp.lineWord (τ (Fin.last q).succ))).symm)
    (by
      exact (congrArg (fun w => Fin.append w (shores (Lp.lineWord (τ'' (Fin.last q).succ))))
        (shores_tensor (Lp.linesWord (Fin.init (Fin.init τ''))) (Lp.lineWord (τ'' (Fin.last q).castSucc))).symm).trans
        (shores_tensor (.tensor (Lp.linesWord (Fin.init (Fin.init τ''))) (Lp.lineWord (τ'' (Fin.last q).castSucc)))
          (Lp.lineWord (τ'' (Fin.last q).succ))).symm)
    (by
      exact (congrArg (fun w => Fin.append w (currents (Lp.lineWord (τ (Fin.last q).succ))))
        (currents_tensor (Lp.linesWord (Fin.init (Fin.init τ))) (Lp.lineWord (τ (Fin.last q).castSucc))).symm).trans
        (currents_tensor (.tensor (Lp.linesWord (Fin.init (Fin.init τ))) (Lp.lineWord (τ (Fin.last q).castSucc)))
          (Lp.lineWord (τ (Fin.last q).succ))).symm)
    (by
      exact (congrArg (fun w => Fin.append w (currents (Lp.lineWord (τ'' (Fin.last q).succ))))
        (currents_tensor (Lp.linesWord (Fin.init (Fin.init τ'')))
          (Lp.lineWord (τ'' (Fin.last q).castSucc))).symm).trans
        (currents_tensor (.tensor (Lp.linesWord (Fin.init (Fin.init τ''))) (Lp.lineWord (τ'' (Fin.last q).castSucc)))
          (Lp.lineWord (τ'' (Fin.last q).succ))).symm)
    ((Lp.snocLines τ).trans ((Lp.snocLines (Fin.init τ)).prodCongr (Equiv.refl _)))
    ((Lp.snocLines τ'').trans ((Lp.snocLines (Fin.init τ'')).prodCongr (Equiv.refl _)))
    (by ext z x; rfl) (by ext z x; rfl)
  refine (congrArg (· ∈ _) ?_).mpr r
  ext y'' y
  change _ = Lp.linesAcross (Fin.init (Fin.init τ)) (Fin.init (Fin.init τ'')) (Fin.init (Fin.init y''))
      (Fin.init (Fin.init y)) * Lp.crossAcross C (τ (Fin.last q).castSucc) (τ (Fin.last q).succ)
      (τ'' (Fin.last q).castSucc) (τ'' (Fin.last q).succ) (y'' (Fin.last q).castSucc, y'' (Fin.last q).succ)
      (y (Fin.last q).castSucc, y (Fin.last q).succ)
  dsimp only [LineCoords.linesCrossMat, LineCoords.linesAcross, LineCoords.crossAcross]
  rw [ite_mul, one_mul, zero_mul]
  apply if_congr _ rfl rfl
  refine ⟨fun hA l => hA _ ?_ ?_, fun hB l h1 h2 => ?_⟩
  · intro e
    have := congrArg Fin.val e
    simp at this
    omega
  · intro e
    have := congrArg Fin.val e
    simp at this
    omega
  · induction l using Fin.lastCases with
    | last => exact absurd rfl h2
    | cast l =>
      induction l using Fin.lastCases with
      | last => exact absurd rfl h1
      | cast l => exact hB l

include cross in
/-- **The crossing of two lines below the last** at the lines of a block, from the crossing of the first lines. -/
theorem linesCross_step {q : ℕ} (τ τ'' : Fin (q + 3) → D.sorts) (j : Fin (q + 1))
    (h : ∀ l, τ'' l = τ (Equiv.swap j.castSucc.castSucc j.castSucc.succ l))
    (ih : Lp.linesCrossMat C (Fin.init τ) (Fin.init τ'') j ∈ Rp.currentCodeMapBank
      (shores (Lp.linesWord (Fin.init τ))) (shores (Lp.linesWord (Fin.init τ''))) (currents (Lp.linesWord (Fin.init τ)))
      (currents (Lp.linesWord (Fin.init τ''))) (Lp.linesChart (Fin.init τ)) (Lp.linesChart (Fin.init τ''))) :
    Lp.linesCrossMat C τ τ'' j.castSucc ∈ Rp.currentCodeMapBank (shores (Lp.linesWord τ))
      (shores (Lp.linesWord τ'')) (currents (Lp.linesWord τ)) (currents (Lp.linesWord τ'')) (Lp.linesChart τ)
      (Lp.linesChart τ'') := by
  have cl := Lp.wireAcross_mem (τ (Fin.last (q + 2))) (τ'' (Fin.last (q + 2))) (by rw [h, swap_castSucc_last])
  have P := Rp.currentCodeMapBank_parallel ih cl
  have r := Rp.currentCodeMapBank_recastCuts
    (u' := shores (Lp.linesWord τ)) (v' := shores (Lp.linesWord τ''))
    (p' := currents (Lp.linesWord τ)) (q' := currents (Lp.linesWord τ''))
    (A' := Lp.linesChart τ) (B' := Lp.linesChart τ'') P rfl rfl
    (shores_tensor _ _).symm (shores_tensor _ _).symm (currents_tensor _ _).symm (currents_tensor _ _).symm
    (Lp.snocLines τ) (Lp.snocLines τ'') (by ext z x; rfl) (by ext z x; rfl)
  refine (congrArg (· ∈ _) ?_).mpr r
  ext y'' y
  change _ = Lp.linesCrossMat C (Fin.init τ) (Fin.init τ'') j (Fin.init y'') (Fin.init y) *
    Lp.wireAcross (τ (Fin.last (q + 2))) (τ'' (Fin.last (q + 2))) (y'' (Fin.last (q + 2))) (y (Fin.last (q + 2)))
  dsimp only [LineCoords.linesCrossMat, LineCoords.wireAcross]
  rw [SlotPlacementData.ite_mul_ite_one]
  apply if_congr _ rfl rfl
  refine ⟨fun hA => ⟨fun l h1 h2 => hA _ ?_ ?_, hA _ ?_ ?_⟩, fun hB l h1 h2 => ?_⟩
  · intro e
    exact h1 (Fin.castSucc_injective _ e)
  · intro e
    apply h2
    apply Fin.castSucc_injective
    rw [e]
    rfl
  · intro e
    have := congrArg Fin.val e
    simp at this
    omega
  · intro e
    have := congrArg Fin.val e
    simp at this
    omega
  · induction l using Fin.lastCases with
    | last => exact hB.2
    | cast l =>
      refine hB.1 l ?_ ?_
      · intro e
        exact h1 (by rw [e])
      · intro e
        exact h2 (by rw [e]; rfl)

include cross in
/-- **The crossing of two adjacent lines** at the lines of a block (Lemma 13.28). -/
theorem linesCross_mem : ∀ {q : ℕ} (τ τ'' : Fin (q + 2) → D.sorts) (i : Fin (q + 1)),
    (∀ l, τ'' l = τ (Equiv.swap i.castSucc i.succ l)) →
    Lp.linesCrossMat C τ τ'' i ∈ Rp.currentCodeMapBank (shores (Lp.linesWord τ)) (shores (Lp.linesWord τ''))
      (currents (Lp.linesWord τ)) (currents (Lp.linesWord τ'')) (Lp.linesChart τ) (Lp.linesChart τ'')
  | 0, τ, τ'', i, h => by
    obtain rfl : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    exact Lp.linesCross_last C cross τ τ'' h
  | q + 1, τ, τ'', i, h => by
    induction i using Fin.lastCases with
    | last => exact Lp.linesCross_last C cross τ τ'' h
    | cast j =>
      exact Lp.linesCross_step C cross τ τ'' j h (linesCross_mem (Fin.init τ) (Fin.init τ'') j (fun l => by
        simp only [Fin.init]
        rw [h, swap_castSucc]))

end LinesPlacement

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (C : Matrix (P × P) (P × P) ℂ)

/-- **The crossing of two adjacent lines of a block is a member** (Lemma 13.28), when the crossing of the lines of
every two sorts is a member at the line charts. -/
theorem placement_cross
    (cross : ∀ s t, Lp.crossAcross C s t t s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s)) (shores (Lp.lineWord t)))
      (Fin.append (shores (Lp.lineWord t)) (shores (Lp.lineWord s)))
      (Fin.append (currents (Lp.lineWord s)) (currents (Lp.lineWord t)))
      (Fin.append (currents (Lp.lineWord t)) (currents (Lp.lineWord s)))
      (orderedProductChart (Lp.lineChart s) (Lp.lineChart t)) (orderedProductChart (Lp.lineChart t) (Lp.lineChart s)))
    {q : ℕ} (τ : Fin (q + 2) → D.sorts) (i : Fin (q + 1)) :
    lineBankMem D sortP T Lp.placement (.letter (.inl ⟨q + 2, τ⟩))
      (.letter (.inl ⟨q + 2, τ ∘ Equiv.swap i.castSucc i.succ⟩))
      (slotPBMat D sortP (τ ∘ Equiv.swap i.castSucc i.succ) τ (slotCrossMat D sortP (T := T) C τ i)) := by
  have Ml := Lp.linesCross_mem C cross τ (τ ∘ Equiv.swap i.castSucc i.succ) i (fun _ => rfl)
  have M := Rp.currentCodeMapBank_parallel Lp.frame_wire Ml
  refine lineBankMem_of_mem _ ?_
  have r := Rp.currentCodeMapBank_recastCuts
    (u' := shores (Lp.blockWord τ)) (v' := shores (Lp.blockWord (τ ∘ Equiv.swap i.castSucc i.succ)))
    (p' := currents (Lp.blockWord τ)) (q' := currents (Lp.blockWord (τ ∘ Equiv.swap i.castSucc i.succ)))
    (A' := Lp.blockChart τ) (B' := Lp.blockChart (τ ∘ Equiv.swap i.castSucc i.succ)) M rfl rfl
    (shores_tensor _ _).symm (shores_tensor _ _).symm (currents_tensor _ _).symm (currents_tensor _ _).symm
    (Lp.blockEquiv τ) (Lp.blockEquiv (τ ∘ Equiv.swap i.castSucc i.succ)) (by ext z x; rfl) (by ext z x; rfl)
  refine (congrArg (· ∈ _) ?_).mpr r
  ext a b
  change slotCrossMat D sortP (T := T) C τ i _ _ =
    (1 : Matrix T T ℂ) (Lp.blockEquiv _ a).1 (Lp.blockEquiv τ b).1 *
      Lp.linesCrossMat C τ (τ ∘ Equiv.swap i.castSucc i.succ) i (Lp.blockEquiv _ a).2 (Lp.blockEquiv τ b).2
  simp only [slotCrossMat, LineCoords.linesCrossMat, Matrix.of_apply, Matrix.one_apply, blockEquiv_fst,
    blockEquiv_snd, Lp.pointsLines_pt]
  exact (if_congr (and_congr Iff.rfl (SlotPlacementData.crossLines_iff _ _ i)) rfl rfl).trans
    (SlotPlacementData.ite_one_mul_ite _).symm

end LinePlacement

/-! ## The fused crossing at the placement of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts}

/-- The point of the line `l` of a tuple of a block. -/
abbrev ptOf {p : ℕ} (τ : Fin p → D.sorts) (y : F.Tup τ) (l : Fin p) : F.Pt := ⟨τ l, y l⟩

/-- **The identity of a block of lines across equal sorts**, on the points. -/
def linesAcross {p : ℕ} (τ₁ τ₂ : Fin p → D.sorts) : Matrix (F.Tup τ₂) (F.Tup τ₁) ℂ :=
  fun y' y => if ∀ l, ptOf τ₂ y' l = ptOf τ₁ y l then 1 else 0

/-- **The crossing of two codes across equal sorts**, read from the fused crossing on the points. -/
def crossAcross (a b a' b' : D.sorts) : Matrix (F.X a' × F.X b') (F.X a × F.X b) ℂ :=
  fun yz uv => F.fusedCross (⟨a', yz.1⟩, ⟨b', yz.2⟩) (⟨a, uv.1⟩, ⟨b, uv.2⟩)

/-- The transport of a block of codes along the identity of sorts is the identity. -/
theorem linesAcross_self {p : ℕ} (τ : Fin p → D.sorts) : linesAcross (F := F) τ τ = 1 :=
  (codeLineCoords D F).linesAcross_self τ

/-- The crossing of two codes along matching sorts is the family's crossing `F.cross a b`. -/
theorem crossAcross_self (a b : D.sorts) : crossAcross (F := F) a b b a = F.cross a b := by
  ext ⟨y, z⟩ ⟨u, v⟩
  exact F.fusedCross_mk a b z u y v

/-- **The lines of a block with `i` and `i + 1` crossed**, on the points: the other lines unchanged, the two lines
crossed by the fused crossing. -/
def linesCrossMat {q : ℕ} (τ τ'' : Fin (q + 2) → D.sorts) (i : Fin (q + 1)) : Matrix (F.Tup τ'') (F.Tup τ) ℂ :=
  fun y'' y => if ∀ l, l ≠ i.castSucc → l ≠ i.succ → ptOf τ'' y'' l = ptOf τ y l then
    F.fusedCross (ptOf τ'' y'' i.castSucc, ptOf τ'' y'' i.succ) (ptOf τ y i.castSucc, ptOf τ y i.succ) else 0

/-- **The fused crossing across equal sorts is the crossing of the line coordinates.** -/
theorem codeLineCoords_crossAcross (a b a' b' : D.sorts) :
    (codeLineCoords D F).crossAcross F.fusedCross a b a' b' = crossAcross (F := F) a b a' b' :=
  rfl

variable {n : ℕ} (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp))

namespace SlotPlacementData

/-- The transport of a block of codes between equal sort lists is in the current code map bank. -/
theorem linesAcross_mem {p : ℕ} (τ₁ τ₂ : Fin p → D.sorts) (h : ∀ l, τ₂ l = τ₁ l) :
    linesAcross (F := F) τ₁ τ₂ ∈ Rp.currentCodeMapBank (shores (S.linesWord τ₁)) (shores (S.linesWord τ₂))
      (currents (S.linesWord τ₁)) (currents (S.linesWord τ₂)) (S.linesChart τ₁) (S.linesChart τ₂) :=
  S.toLines.linesAcross_mem τ₁ τ₂ h

variable (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
  (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
  (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
  (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
  (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
  (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))

include cross in
/-- The crossings of the codes as the crossings of the lines of the placement. -/
theorem toLines_cross (s t : D.sorts) :
    (codeLineCoords D F).crossAcross F.fusedCross s t t s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
      (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
      (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
      (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
      (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)) := by
  rw [codeLineCoords_crossAcross, crossAcross_self]
  exact cross s t

include cross in
/-- The crossing of two adjacent codes, from sorts `a, b` to `b, a`, is in the current code map
bank. -/
theorem crossAcross_mem (a b a' b' : D.sorts) (ha : a' = b) (hb : b' = a) :
    crossAcross (F := F) a b a' b' ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.codeWord a)) (shores (S.codeWord b)))
      (Fin.append (shores (S.codeWord a')) (shores (S.codeWord b')))
      (Fin.append (currents (S.codeWord a)) (currents (S.codeWord b)))
      (Fin.append (currents (S.codeWord a')) (currents (S.codeWord b')))
      (orderedProductChart (S.codeChart a) (S.codeChart b)) (orderedProductChart (S.codeChart a') (S.codeChart b')) :=
  S.toLines.crossAcross_mem F.fusedCross (S.toLines_cross cross) a b a' b' ha hb

include cross in
/-- **The crossing of the last two lines** at the lines of a block. -/
theorem linesCross_last {q : ℕ} (τ τ'' : Fin (q + 2) → D.sorts)
    (h : ∀ l, τ'' l = τ (Equiv.swap (Fin.last q).castSucc (Fin.last q).succ l)) :
    linesCrossMat τ τ'' (Fin.last q) ∈ Rp.currentCodeMapBank (shores (S.linesWord τ)) (shores (S.linesWord τ''))
      (currents (S.linesWord τ)) (currents (S.linesWord τ'')) (S.linesChart τ) (S.linesChart τ'') :=
  S.toLines.linesCross_last F.fusedCross (S.toLines_cross cross) τ τ'' h

include cross in
/-- **The crossing of two lines below the last** at the lines of a block, from the crossing of the first lines. -/
theorem linesCross_step {q : ℕ} (τ τ'' : Fin (q + 3) → D.sorts) (j : Fin (q + 1))
    (h : ∀ l, τ'' l = τ (Equiv.swap j.castSucc.castSucc j.castSucc.succ l))
    (ih : linesCrossMat (Fin.init τ) (Fin.init τ'') j ∈ Rp.currentCodeMapBank (shores (S.linesWord (Fin.init τ)))
      (shores (S.linesWord (Fin.init τ''))) (currents (S.linesWord (Fin.init τ)))
      (currents (S.linesWord (Fin.init τ''))) (S.linesChart (Fin.init τ)) (S.linesChart (Fin.init τ''))) :
    linesCrossMat τ τ'' j.castSucc ∈ Rp.currentCodeMapBank (shores (S.linesWord τ)) (shores (S.linesWord τ''))
      (currents (S.linesWord τ)) (currents (S.linesWord τ'')) (S.linesChart τ) (S.linesChart τ'') :=
  S.toLines.linesCross_step F.fusedCross (S.toLines_cross cross) τ τ'' j h ih

include cross in
/-- **The crossing of two adjacent lines** at the lines of a block (Lemma 13.28). -/
theorem linesCross_mem {q : ℕ} (τ τ'' : Fin (q + 2) → D.sorts) (i : Fin (q + 1))
    (h : ∀ l, τ'' l = τ (Equiv.swap i.castSucc i.succ l)) :
    linesCrossMat τ τ'' i ∈ Rp.currentCodeMapBank (shores (S.linesWord τ)) (shores (S.linesWord τ''))
      (currents (S.linesWord τ)) (currents (S.linesWord τ'')) (S.linesChart τ) (S.linesChart τ'') :=
  S.toLines.linesCross_mem F.fusedCross (S.toLines_cross cross) τ τ'' i h

include cross in
/-- **The crossing of two adjacent lines of a block is a member** (Lemma 13.28): the hypothesis `memCross` of
`resMemberFrame_frameParts` at the placement. -/
theorem placement_cross {q : ℕ} (τ : Fin (q + 2) → D.sorts) (i : Fin (q + 1)) :
    bankMem D F sort (S.placement sort) (.letter (.inl ⟨q + 2, τ⟩))
      (.letter (.inl ⟨q + 2, τ ∘ Equiv.swap i.castSucc i.succ⟩))
      (slotPBMat D (Sigma.fst : F.Pt → D.sorts) (τ ∘ Equiv.swap i.castSucc i.succ) τ
        (slotCrossMat D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) F.fusedCross τ i)) :=
  (S.toLine sort).placement_cross F.fusedCross (S.toLines_cross cross) τ i

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
