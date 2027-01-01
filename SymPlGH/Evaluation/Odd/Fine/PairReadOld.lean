module

public import SymPlGH.Evaluation.Odd.Fine.PairReadLinear

@[expose] public section

attribute [local simp] Function.swap

/-!
# Old naturality of the reading at the last two slots (Lemma 15.17)

Lemma 15.17 and its proof (the maps defining the representative of a chain are, on their supporting objects,
natural for the passages of another copy `B`; the realisation of a lift `X` at the first pair of slots of `K`
is `X^1 := F_B(U X)` with the opened `A`-actions), Lemma 13.19 (for a coupon `f : Y → V` of the same type,
`I ⊗ f` is a bimodule map exactly when `c_V(I ⊗ f) = (f ⊗ I)c_Y`; naturality for a frame is equivalent to
naturality for its codes, since each coordinate embedding `γ_i` intertwines the passages, and any slot on an
unpointed sort may be used; at the opened points, moving `γ_i(d)` from the left to the right of `Y` by `c_Y`
equals passing `d` through `Y` and merging it into that same slot there), and Section 13 (the regular part of
the full frame consists of the bijective lists).

For a map of opened words read at the last two slots (`PairReads`, the matrix `f` of a regular member `F_B(f)` whose
compression is a bimodule map), `f` is natural for the passage of every code `o` of the family through the lines of the
last two slots followed by the word (`PairReads.oldNatural`), when the frame is full and the crossings of codes of
different sorts are the literal exchange.

* `linesBlock`, `linesPassBlock`: the blocks of the passage of a code through the lines of slots, and through the lines
  followed by a carrier; their row sums are the identity (`linesPassBlock_rowSum`).
* `PairReads.right_regular`: `F_B(f)` commutes on the regular range with the right action of EVERY state of the frame
  through the passages of the words (the right part of the bimodule property, as in `PairReads.right`).
* `rightDefect_peel`: at a state constant in the first slot the defect of right linearity is opened by the first slot,
  and its vanishing on the regular range passes to the other slots (the count of free labels,
  `FirstOpened.regular_eq_zero`).
* `headPointCol_openedRight`: the opened right action of the point indicator `x` at the first slot is diagonal in that
  slot, with the block (output `x`) of the passage of its code through the other slots and the word at every point of
  the slot (Lemma 13.19, opened points; the cable is natural for the frame product, `frameMul_cable`).
* `fTest_sortProjection_literal`: on a sector whose slots between `0` and `p` have sorts other than that of slot `0`,
  the pair test of the slots `0` and `p` is the literal equality test (the exchanges of codes of different sorts are
  literal).
* `headPoint_regular_headPoint`: `H_xᴴ Q H_x = Q'(1 − T_x)` for the point `x` at the first slot, `T_x` the literal test
  of the other slots against `x`.
* `oldNatural_head`, `oldNatural_core`: at the last slot of the sort of `o` before the last two, contracting by the
  point at that slot and the units of the other slots before the last two gives `c (1 − T₂(x)) (f B_u − B_v f) = 0`
  with `c ≠ 0` the count of regular completions (`lastPairUnits_regular`); the magic row sums of the blocks remove
  `T₂` (`eq_zero_of_masked_rows`).
* `PairReads.oldNatural`: the theorem; the slot exists when `o` has two points (`exists_last_slot`), and for one point
  the passage of `o` is literal (its blocks sum to the identity).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

/-! ### The blocks of the passage of a code through lines of slots -/

section Lines

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The blocks of opposite crossings are exchanged** (Section 13: opposite passages are inverse, and the blocks are
Hermitian): the entry `(p, q)` of the block `(a, c)` of the crossing of `s` through `t` is the entry `(a, c)` of the
block `(q, p)` of the crossing of `t` through `s`. -/
theorem cross_block_swap (s t : σ) (a c : F.X s) (p q : F.X t) :
    passageBlock (F.cross s t) a c p q = passageBlock (F.cross t s) q p a c := by
  have herm := (F.magic t s).hermitian q p
  have h1 : passageBlock (F.cross t s) q p a c = star (passageBlock (F.cross t s) q p c a) := by
    have := congrFun (congrFun herm.eq a) c
    rw [← this]
    rfl
  rw [h1]
  change F.cross s t (p, a) (c, q) = star (F.cross t s (c, q) (p, a))
  rw [F.opposite s t, conjTranspose_apply, star_star]

/-- **The columns of a block of a crossing sum to the unit flip**: `∑_b B_{ac}(b, h) = [a = c]`. -/
theorem cross_block_colSum (s t : σ) (a c : F.X s) (h : F.X t) :
    ∑ b, passageBlock (F.cross s t) a c b h = if a = c then 1 else 0 := by
  have herm := (F.magic s t).hermitian a c
  have uf := congrFun (F.unitFlip s t a c) h
  calc ∑ b, passageBlock (F.cross s t) a c b h = ∑ b, star (passageBlock (F.cross s t) a c h b) :=
        Finset.sum_congr rfl fun b _ => (herm.apply b h).symm
    _ = star ((passageBlock (F.cross s t) a c *ᵥ fun _ => (1 : ℂ)) h) := by
        simp [Matrix.mulVec, dotProduct, star_sum]
    _ = if a = c then 1 else 0 := by
        rw [uf]
        split_ifs <;> simp

/-- **The columns of a cable of blocks sum to the unit flip**, when the columns of every block do. -/
theorem cableBlocks_colSum_apply {Y : Type} [Fintype Y] [DecidableEq Y] : ∀ {k : ℕ} {D : Fin k → Type}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ),
    (∀ i a c (h : Y), ∑ b, passageBlock (P i) a c b h = if a = c then 1 else 0) →
    ∀ a c (h : Y), ∑ b, cableBlocks P a c b h = if a = c then 1 else 0
  | 0, D, _, _, P, _, a, c, h => by
    have : a = c := funext fun i => i.elim0
    simp [cableBlocks, this, Matrix.one_apply]
  | k + 1, D, _, _, P, hP, a, c, h => by
    have ih := cableBlocks_colSum_apply (fun i => P i.succ) (fun i => hP i.succ) (fun i : Fin k => a i.succ)
      (fun i : Fin k => c i.succ)
    simp only [cableBlocks_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hP 0 (a 0) (c 0)]
    have split : a = c ↔ a 0 = c 0 ∧ (fun i : Fin k => a i.succ) = fun i : Fin k => c i.succ := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun ht j
    by_cases h0 : a 0 = c 0
    · simp only [h0, ite_true, one_mul, ih h, split, true_and]
    · simp [h0, split]

/-- **The block of the passage of a code `o` through the lines of slots `w`**, input `b` and output `h`: the entry
`(τ, τ')` is the entry `(b, h)` of the ordered product of the blocks `(τ_j, τ'_j)` of the crossings of the slot codes
through `o` (by `cross_block_swap`, the product over the slots of the blocks `(h_j, h_{j-1})` of the crossings of `o`
through the slot codes: `o` passes the lines in the order of the slots). -/
def linesBlock {N : ℕ} (w : Fin N → σ) (o : σ) (b h : F.X o) : Matrix (F.Tup w) (F.Tup w) ℂ :=
  Matrix.of fun τ τ' => cableBlocks (fun j => F.cross (w j) o) τ τ' b h

/-- **The block of the passage of a code `o` through the lines of slots `w` followed by a carrier**, output `a` and
input `b`: `∑_h B^lines_{h ← b} ⊗ B^Z_{a ← h}`. -/
def linesPassBlock {N : ℕ} (w : Fin N → σ) {Z : Type} [Fintype Z] [DecidableEq Z]
    (pz : ∀ s, Matrix (Z × F.X s) (F.X s × Z) ℂ) (o : σ) (a b : F.X o) : Matrix (F.Tup w × Z) (F.Tup w × Z) ℂ :=
  ∑ h : F.X o, linesBlock F w o b h ⊗ₖ passageBlock (pz o) a h

/-- **The blocks of the passage through lines sum to the identity over the inputs.** -/
theorem linesBlock_colSum {N : ℕ} (w : Fin N → σ) (o : σ) (h : F.X o) :
    ∑ b, linesBlock F w o b h = 1 := by
  ext τ τ'
  rw [Matrix.sum_apply]
  simp only [linesBlock, Matrix.of_apply, Matrix.one_apply]
  exact cableBlocks_colSum_apply _ (fun j a c h => cross_block_colSum F (w j) o a c h) τ τ' h

/-- **The blocks of the passage through lines and a carrier sum to the identity over the inputs** (the magic row sums
of the blocks of the carrier). -/
theorem linesPassBlock_rowSum {N : ℕ} (w : Fin N → σ) {Z : Type} [Fintype Z] [DecidableEq Z]
    (pz : ∀ s, Matrix (Z × F.X s) (F.X s × Z) ℂ) (magic : ∀ s, CheckerboardBlockProjections (pz s)) (o : σ)
    (a : F.X o) : ∑ b, linesPassBlock F w pz o a b = 1 := by
  have hc := linesBlock_colSum F w o
  have hr := (magic o).rowSum a
  ext ⟨τ, z⟩ ⟨τ', z'⟩
  have hc' : ∀ h, ∑ b, linesBlock F w o b h τ τ' = if τ = τ' then 1 else 0 := fun h => by
    rw [← Matrix.sum_apply, hc h, Matrix.one_apply]
  have hr' : ∑ h, passageBlock (pz o) a h z z' = if z = z' then 1 else 0 := by
    rw [← Matrix.sum_apply, hr, Matrix.one_apply]
  rw [Matrix.sum_apply]
  simp only [linesPassBlock, Matrix.sum_apply, kroneckerMap_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hc', ite_mul, one_mul, zero_mul]
  by_cases hτ : τ = τ'
  · subst hτ
    simp only [ite_true, hr', Matrix.one_apply, Prod.mk.injEq, true_and]
  · simp [hτ]

end Lines

/-! ### Right linearity at every state of the frame -/

section Right

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The right action of a frame state on an opened carrier** through the passage of the frame
(`ltensorMat` of the passage of the frame through the carrier, on the frame tensored with the empty word). -/
abbrev openedFrameRight {N : ℕ} (sort : Fin N → σ) {Z : Type} [Fintype Z] [DecidableEq Z] (PZ : F.Carrier Z)
    (w : Matrix (F.Tup sort) Unit ℂ) : Matrix (F.Tup sort × (Z × Unit)) (F.Tup sort × (Z × Unit)) ℂ :=
  ltensorMat (F.framePassage PZ sort) (frobeniusRightAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ))

/-- **The defect of right linearity** of a matrix `M` of opened carriers at a frame state `w`:
`(M ⊗ 1_∅) R_u(w) − R_v(w) (M ⊗ 1_∅)`. -/
abbrev rightDefect {N : ℕ} (sort : Fin N → σ) {Zu Zv : Type} [Fintype Zu] [DecidableEq Zu] [Fintype Zv]
    [DecidableEq Zv] (Pu : F.Carrier Zu) (Pv : F.Carrier Zv) (M : Matrix (F.Tup sort × Zv) (F.Tup sort × Zu) ℂ)
    (w : Matrix (F.Tup sort) Unit ℂ) : Matrix (F.Tup sort × (Zv × Unit)) (F.Tup sort × (Zu × Unit)) ℂ :=
  rtensorMat M Unit * openedFrameRight sort Pu w - openedFrameRight sort Pv w * rtensorMat M Unit

variable {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}

/-- **The reading at the last two slots comes from a member right-linear on the regular range at every frame state**
(Lemma 15.17 of the base change: the opened `A`-actions; Lemma 13.19, the bimodule maps of the opening): the member
`M = F_B(f)` of a reading commutes on the regular range with the right action of every state of the frame through the
passages of the words, `(Q ⊗ 1)((M ⊗ 1_∅) R_u(w) − R_v(w) (M ⊗ 1_∅)) = 0`. -/
theorem PairReads.right_regular {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : PairReads R hV hp P pass B φ f) :
    ∃ M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ, PairOpened sort M f ∧
      ∀ w : Matrix (F.Tup sort) Unit ℂ,
        (F.regularProjectionOn sort ⊗ₖ (1 : Matrix (wordTy Y v × Unit) (wordTy Y v × Unit) ℂ)) *
          rightDefect sort (wordCar P u) (wordCar P v) M w = 0 := by
  obtain ⟨M, -, hpo, rM, g, hb, hg, -⟩ := h
  refine ⟨M, hpo, fun w => ?_⟩
  have hRreg : FrameBank.Regular (R := R)
      (frobeniusRightAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    change frobeniusRightAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ) *
        ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        frobeniusRightAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, frameRight_regular, Matrix.mul_one]
  have hRcmp : FrameBank.cmp (R := R)
      (frobeniusRightAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      frobeniusRightAction (F.compMulOf sort R.ι) (R.ιᴴ * w) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    change R.ιᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ) * (frobeniusRightAction (F.frameMul sort) w ⊗ₖ
        (1 : Matrix Unit Unit ℂ)) * (R.ι ⊗ₖ (1 : Matrix Unit Unit ℂ)) = _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      compress_frameRight]
  have hT : frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w) ∈ R.refAlg :=
    frobeniusLeftAction_intertwines _ _ R.specialDaggerFrobenius.assoc
  have hTη : frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w) * R.unitCol = R.ιᴴ * w := by
    rw [leftAction_mul_eq_frobRight_mul, frobRight_eq_rightAction,
      show frobeniusRightAction (F.compMulOf sort R.ι) R.unitCol = 1 from R.specialDaggerFrobenius.rightUnit,
      Matrix.one_mul]
  have hN : ∀ x : Word L, FrameBank.cmp (R := R) (openedFrameRight sort (wordCar P x) w) =
      rtensorMat (openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P x) sort R.ι)
        (frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w))) Unit := by
    intro x
    rw [← FrameBank.cmp_ltensor _ (FrameBank.compPass_regular (R := R) (P := P) x) hRreg, hRcmp,
      ltensorMat_kron_unit]
    unfold openedRight
    rw [hTη, frobRight_eq_rightAction]
    rfl
  have hreg : ∀ x : Word L, FrameBank.Regular (R := R) (openedFrameRight sort (wordCar P x) w) :=
    fun x => FrameBank.regular_ltensor _ (FrameBank.compPass_regular (R := R) (P := P) x) hRreg
  have hMreg : FrameBank.Regular (R := R) (rtensorMat M Unit) := FrameBank.regular_rtensor rM Unit
  have hbim := hb.2 _ hT
  change g * openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P u) sort R.ι) _ =
    openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P v) sort R.ι) _ * g at hbim
  have hDreg : FrameBank.Regular (R := R) (rightDefect sort (wordCar P u) (wordCar P v) M w) := by
    have h1 := FrameBank.regular_mul (hreg u) hMreg
    have h2 := FrameBank.regular_mul hMreg (hreg v)
    unfold FrameBank.Regular at h1 h2 ⊢
    rw [Matrix.sub_mul, Matrix.mul_sub, h1, h2]
  have hDcmp : FrameBank.cmp (R := R) (rightDefect sort (wordCar P u) (wordCar P v) M w) = 0 := by
    have e1 : FrameBank.cmp (R := R) (rtensorMat M Unit * openedFrameRight sort (wordCar P u) w) =
        rtensorMat (g * openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P u) sort R.ι)
          (frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w))) Unit := by
      rw [← FrameBank.cmp_mul (hreg u), FrameBank.cmp_rtensor, hN u, ← hg, rtensorMat_mul]
    have e2 : FrameBank.cmp (R := R) (openedFrameRight sort (wordCar P v) w * rtensorMat M Unit) =
        rtensorMat (openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P v) sort R.ι)
          (frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w)) * g) Unit := by
      rw [← FrameBank.cmp_mul hMreg, FrameBank.cmp_rtensor, hN v, ← hg, rtensorMat_mul]
    have e3 : FrameBank.cmp (R := R) (rightDefect sort (wordCar P u) (wordCar P v) M w) =
        FrameBank.cmp (R := R) (rtensorMat M Unit * openedFrameRight sort (wordCar P u) w) -
          FrameBank.cmp (R := R) (openedFrameRight sort (wordCar P v) w * rtensorMat M Unit) := by
      simp only [FrameBank.cmp, Matrix.mul_sub, Matrix.sub_mul]
    rw [e3, e1, e2, hbim, sub_self]
  exact regular_proj_eq_zero_of_cmp hDreg hDcmp

end Right

/-! ### Peeling the slots before the chosen slot -/

section Peel

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Zu Zv : Type} [Fintype Zu] [DecidableEq Zu] [Fintype Zv] [DecidableEq Zv]

/-- **The defect at a state constant in the first slot is opened by the first slot** (the second factor of the frame
product passes the first slot only through its unit, `firstOpened_frameRight`). -/
theorem firstOpened_rightDefect {n : ℕ} (sort : Fin (n + 1) → σ) (Pu : F.Carrier Zu) (Pv : F.Carrier Zv)
    {M : Matrix (F.Tup sort × Zv) (F.Tup sort × Zu) ℂ}
    {M' : Matrix (F.Tup (slotTail sort) × Zv) (F.Tup (slotTail sort) × Zu) ℂ} (hM : FirstOpened sort M M')
    (v : Matrix (F.Tup (slotTail sort)) Unit ℂ) :
    FirstOpened sort (rightDefect sort Pu Pv M (Matrix.of fun τ u => v (Fin.tail τ) u))
      (rightDefect (slotTail sort) Pu Pv M' v) := by
  have hR := firstOpened_frameRight (F := F) sort v
  exact ((hR.ltensor Pu).mul (hM.rtensor Unit)).sub ((hM.rtensor Unit).mul (hR.ltensor Pv))

/-- **The vanishing of the defect on the regular range passes to the slots after the first** (Section 13, the count of
free labels), at a state constant in the first slot. -/
theorem rightDefect_peel {n : ℕ} {sort : Fin (n + 1 + 2) → σ}
    (hcard : F.slotCount sort (sort 0) ≤ Fintype.card (F.X (sort 0))) (Pu : F.Carrier Zu) (Pv : F.Carrier Zv)
    {M : Matrix (F.Tup sort × Zv) (F.Tup sort × Zu) ℂ}
    {M' : Matrix (F.Tup (slotTail sort) × Zv) (F.Tup (slotTail sort) × Zu) ℂ} (hM : FirstOpened sort M M')
    (v : Matrix (F.Tup (slotTail sort)) Unit ℂ)
    (h : (F.regularProjectionOn sort ⊗ₖ (1 : Matrix (Zv × Unit) (Zv × Unit) ℂ)) *
      rightDefect sort Pu Pv M (Matrix.of fun τ u => v (Fin.tail τ) u) = 0) :
    (F.regularProjectionOn (slotTail sort) ⊗ₖ (1 : Matrix (Zv × Unit) (Zv × Unit) ℂ)) *
      rightDefect (slotTail sort) Pu Pv M' v = 0 :=
  (firstOpened_rightDefect sort Pu Pv hM v).regular_eq_zero hcard h

/-- The literal slot column of a point at a later slot is constant in the first slot. -/
theorem slotColumn_succ {n : ℕ} (sort : Fin (n + 1) → σ) (j : Fin n) (o : σ) (x : F.X o) :
    (F.slotColumn sort j.succ o).submatrix id (fun _ : Unit => x) =
      Matrix.of fun τ u => (F.slotColumn (slotTail sort) j o).submatrix id (fun _ : Unit => x) (Fin.tail τ) u := by
  ext τ u
  rfl

end Peel

/-! ### The opened right action of a point at the first slot -/

section Head

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **The indicator of the point `x` at the first slot**, a state of the frame with the units at the other slots. -/
def headPointCol {N : ℕ} (sort : Fin (N + 1) → σ) (x : F.X (sort 0)) : Matrix (F.Tup sort) Unit ℂ :=
  Matrix.of fun τ _ => if τ 0 = x then 1 else 0

/-- **The tuples with the point `x` at the first slot**: `H_x ρ = x ⊗ ρ`. -/
def headPoint {N : ℕ} (sort : Fin (N + 1) → σ) (x : F.X (sort 0)) :
    Matrix (F.Tup sort) (F.Tup (slotTail sort)) ℂ :=
  Matrix.of fun t ρ => if t = (Fin.cons x ρ : F.Tup sort) then 1 else 0

/-- Each head point is an isometry. -/
theorem headPoint_adj_mul_self {N : ℕ} (sort : Fin (N + 1) → σ) (x : F.X (sort 0)) :
    (headPoint sort x)ᴴ * headPoint sort x = 1 := by
  ext ρ ρ'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, headPoint, Matrix.of_apply, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply,
    Fin.cons_inj, true_and]

/-- **A matrix on the tuples with first point `x`**: `(X (H_x ⊗ 1))(r, (ρ, y)) = X(r, (x ⊗ ρ, y))`. -/
theorem mul_headPoint_kron_apply {N : ℕ} (sort : Fin (N + 1) → σ) (x : F.X (sort 0)) {Ya Rw : Type}
    [Fintype Ya] [DecidableEq Ya] (X : Matrix Rw (F.Tup sort × Ya) ℂ) (r : Rw) (ρ : F.Tup (slotTail sort))
    (y : Ya) :
    (X * (headPoint sort x ⊗ₖ (1 : Matrix Ya Ya ℂ))) r (ρ, y) = X r ((Fin.cons x ρ : F.Tup sort), y) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, headPoint, Matrix.of_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **A matrix opened by the first slot on the tuples with first point `x`**: `M (H_x ⊗ 1) = (H_x ⊗ 1) M'`. -/
theorem FirstOpened.mul_headPoint {N : ℕ} {sort : Fin (N + 1) → σ} {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya]
    [Fintype Yb] [DecidableEq Yb] {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {M' : Matrix (F.Tup (slotTail sort) × Yb) (F.Tup (slotTail sort) × Ya) ℂ} (hM : FirstOpened sort M M')
    (x : F.X (sort 0)) :
    M * (headPoint sort x ⊗ₖ (1 : Matrix Ya Ya ℂ)) = (headPoint sort x ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M' := by
  unfold FirstOpened at hM
  ext ⟨t, y⟩ ⟨ρ, y'⟩
  rw [mul_headPoint_kron_apply, ← Fin.cons_self_tail t, hM]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, headPoint, Matrix.of_apply,
    Matrix.one_apply, Fin.cons_inj, ite_and, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The tuples with first point `x` pass the identity on the first slot**: `H_xᴴ (1 ⊗ A) = A H_xᴴ`. -/
theorem headPoint_adj_headKron {n : ℕ} (sort : Fin (n + 1 + 2) → σ) (x : F.X (sort 0))
    (A : Matrix (F.Tup (slotTail sort)) (F.Tup (slotTail sort)) ℂ) :
    (headPoint sort x)ᴴ * F.headKron sort A = A * (headPoint sort x)ᴴ := by
  ext ρ t
  have lhs : ((headPoint sort x)ᴴ * F.headKron sort A) ρ t = if x = t 0 then A ρ (Fin.tail t) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.cons x ρ : F.Tup sort)]
    · simp [headPoint, CodeFamily.headKron]
    · intro t' _ ht'
      simp [headPoint, ht']
    · simp
  have rhs : (A * (headPoint sort x)ᴴ) ρ t = if x = t 0 then A ρ (Fin.tail t) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.tail t)]
    · simp only [headPoint, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h0 : x = t 0
      · have ht : t = (Fin.cons x (Fin.tail t) : F.Tup sort) := by rw [h0, Fin.cons_self_tail]
        rw [ite_eq_left ht, ite_eq_left h0, star_one, mul_one]
      · have ht : t ≠ (Fin.cons x (Fin.tail t) : F.Tup sort) := fun h => h0 (by rw [h, Fin.cons_zero])
        rw [ite_eq_right ht, ite_eq_right h0, star_zero, mul_zero]
    · intro ρ' _ hρ'
      simp only [headPoint, Matrix.conjTranspose_apply, Matrix.of_apply]
      have ht : t ≠ (Fin.cons x ρ' : F.Tup sort) := fun h => hρ' (by rw [h, Fin.tail_cons])
      rw [ite_eq_right ht, star_zero, mul_zero]
    · simp
  rw [lhs, rhs]

/-- **A diagonal matrix on the tuples with first point `x`.** -/
theorem headPoint_conj_diagonal {N : ℕ} (sort : Fin (N + 1) → σ) (x : F.X (sort 0)) (d : F.Tup sort → ℂ) :
    (headPoint sort x)ᴴ * Matrix.diagonal d * headPoint sort x =
      Matrix.diagonal fun ρ : F.Tup (slotTail sort) => d (Fin.cons x ρ : F.Tup sort) := by
  ext ρ ρ'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, headPoint, Matrix.of_apply, Matrix.diagonal_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.cons_inj, true_and]
  by_cases h : ρ = ρ'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The columns of a cable sum to the identity over the outputs.** -/
theorem cableBlocks_outputSum {Y : Type} [Fintype Y] [DecidableEq Y] : ∀ {k : ℕ} {D : Fin k → Type}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ),
    (∀ i c, ∑ a, passageBlock (P i) a c = 1) → ∀ c, ∑ a, cableBlocks P a c = 1
  | 0, D, _, _, P, _, c => by
    simp [cableBlocks]
  | k + 1, D, _, _, P, h, c => by
    have ih := cableBlocks_outputSum (fun i => P i.succ) (fun i => h i.succ) (fun i : Fin k => c i.succ)
    rw [← (Fin.consEquiv D).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, cableBlocks_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [← Matrix.mul_sum, ih, Matrix.mul_one, h 0 (c 0)]

/-- **The cable is natural for the frame product at the first input** (Lemma 13.19, the product law of the passage,
with its unitarity): `∑_b m(d; b, c) B(b, t) = ∑_y (∑_a m(a; t, y) B(d, a)) B(c, y)ᴴ`. -/
theorem frameMul_cable_first {N : ℕ} (sort : Fin N → σ) (P : F.Carrier Z) (d t c : F.Tup sort) :
    ∑ b, F.frameMul sort d (b, c) • cableBlocks (fun i => P.pass (sort i)) b t =
      ∑ y, (∑ a, F.frameMul sort a (t, y) • cableBlocks (fun i => P.pass (sort i)) d a) *
        (cableBlocks (fun i => P.pass (sort i)) c y)ᴴ := by
  have cable := F.frameMul_cable P.pass P.magic P.braid sort d t
  have unit := cableBlocks_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))
  symm
  calc ∑ y, (∑ a, F.frameMul sort a (t, y) • cableBlocks (fun i => P.pass (sort i)) d a) *
        (cableBlocks (fun i => P.pass (sort i)) c y)ᴴ
      = ∑ y, ∑ x', ∑ y', F.frameMul sort d (x', y') • (cableBlocks (fun i => P.pass (sort i)) x' t *
          (cableBlocks (fun i => P.pass (sort i)) y' y * (cableBlocks (fun i => P.pass (sort i)) c y)ᴴ)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [cable y, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_assoc]
    _ = ∑ x', ∑ y', F.frameMul sort d (x', y') • (cableBlocks (fun i => P.pass (sort i)) x' t *
          ∑ y, cableBlocks (fun i => P.pass (sort i)) y' y * (cableBlocks (fun i => P.pass (sort i)) c y)ᴴ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Matrix.mul_sum, Finset.smul_sum]
    _ = ∑ x', F.frameMul sort d (x', c) • cableBlocks (fun i => P.pass (sort i)) x' t := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        simp only [unit, mul_ite, Matrix.mul_one, Matrix.mul_zero, smul_ite, smul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]

/-- **The point indicator at the first slot passing a carrier back** (Lemma 13.19, opened points: the units of the
other slots pass literally): `∑_c [c₀ = x] B(c, y)ᴴ = B⁰_{x, y₀}`. -/
theorem headPointCol_cable_adj {N : ℕ} (sort : Fin (N + 1) → σ) (P : F.Carrier Z) (x : F.X (sort 0))
    (y : F.Tup sort) :
    ∑ c : F.Tup sort, (if c 0 = x then (1 : ℂ) else 0) • (cableBlocks (fun i => P.pass (sort i)) c y)ᴴ =
      passageBlock (P.pass (sort 0)) x (y 0) := by
  have hcol := cableBlocks_outputSum (fun i : Fin N => P.pass (sort i.succ))
    (fun i c => (P.magic (sort i.succ)).columnSum c) (Fin.tail y)
  rw [F.sum_tup_succ sort]
  simp only [Fin.cons_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, F.cableBlocks_head sort P.pass, Fin.tail_cons,
    Matrix.conjTranspose_mul]
  rw [← Finset.sum_mul, ← Matrix.conjTranspose_sum, hcol, Matrix.conjTranspose_one, Matrix.one_mul]
  exact (P.magic (sort 0)).hermitian x (y 0)

/-- **The frame product against a function of the first point of the second factor** Section 13: the crossing of the
other slots through the first, `∑_y m(a; t, y) g(y₀) = ∑_h [t₀ = a₀] headCross(tail a, tail t)(a₀, h) g(h)`. -/
theorem frameMul_headPoint_sum {N : ℕ} (sort : Fin (N + 1) → σ) {Mo : Type} [AddCommMonoid Mo] [Module ℂ Mo]
    (g : F.X (sort 0) → Mo) (a t : F.Tup sort) :
    ∑ y : F.Tup sort, F.frameMul sort a (t, y) • g (y 0) =
      ∑ h, (if t 0 = a 0 then F.headCross sort (Fin.tail a) (Fin.tail t) (a 0) h else 0) • g h := by
  rw [F.sum_tup_succ sort]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Fin.cons_zero, ← Finset.sum_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  simp only [CodeFamily.frameMul_succ, Fin.cons_zero, Fin.tail_cons]
  by_cases ht : t 0 = a 0
  · simp only [ht, ite_true]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, F.frame_mul_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  · simp [ht]

/-- **The opened right action of a point indicator at the first slot, in blocks** (Lemma 13.19, opened points):
`∑_b R(e_x)(d, b) B(b, xi ⊗ ρ) = ∑_ρ' B(d, xi ⊗ ρ') ∑_h headCross(ρ', ρ)(xi, h) B⁰_{x, h}`. -/
theorem headPointCol_right_block {N : ℕ} (sort : Fin (N + 1) → σ) (P : F.Carrier Z) (x xi : F.X (sort 0))
    (d : F.Tup sort) (ρ : F.Tup (slotTail sort)) :
    ∑ b, frobeniusRightAction (F.frameMul sort) (headPointCol sort x) d b •
        cableBlocks (fun i => P.pass (sort i)) b (Fin.cons xi ρ : F.Tup sort) =
      ∑ ρ' : F.Tup (slotTail sort), cableBlocks (fun i => P.pass (sort i)) d (Fin.cons xi ρ' : F.Tup sort) *
        ∑ h, F.headCross sort ρ' ρ xi h • passageBlock (P.pass (sort 0)) x h := by
  set t : F.Tup sort := Fin.cons xi ρ with ht
  have hK1 := frameMul_cable_first sort P d t
  have hK2 := headPointCol_cable_adj sort P x
  have hK3 := fun a => frameMul_headPoint_sum sort (fun h => passageBlock (P.pass (sort 0)) x h) a t
  calc ∑ b, frobeniusRightAction (F.frameMul sort) (headPointCol sort x) d b •
        cableBlocks (fun i => P.pass (sort i)) b t
      = ∑ c : F.Tup sort, (if c 0 = x then (1 : ℂ) else 0) •
          ∑ b, F.frameMul sort d (b, c) • cableBlocks (fun i => P.pass (sort i)) b t := by
        simp only [frobeniusRightAction_apply, headPointCol, Matrix.of_apply, Finset.sum_smul, Finset.smul_sum,
          smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
        rw [mul_comm]
    _ = ∑ c : F.Tup sort, (if c 0 = x then (1 : ℂ) else 0) •
          ∑ y, (∑ a, F.frameMul sort a (t, y) • cableBlocks (fun i => P.pass (sort i)) d a) *
            (cableBlocks (fun i => P.pass (sort i)) c y)ᴴ := by
        simp only [hK1]
    _ = ∑ y, (∑ a, F.frameMul sort a (t, y) • cableBlocks (fun i => P.pass (sort i)) d a) *
          ∑ c : F.Tup sort, (if c 0 = x then (1 : ℂ) else 0) • (cableBlocks (fun i => P.pass (sort i)) c y)ᴴ := by
        simp only [Finset.smul_sum, Matrix.mul_sum, Matrix.mul_smul]
        rw [Finset.sum_comm]
    _ = ∑ y, (∑ a, F.frameMul sort a (t, y) • cableBlocks (fun i => P.pass (sort i)) d a) *
          passageBlock (P.pass (sort 0)) x (y 0) := by
        simp only [hK2]
    _ = ∑ a, cableBlocks (fun i => P.pass (sort i)) d a *
          ∑ y : F.Tup sort, F.frameMul sort a (t, y) • passageBlock (P.pass (sort 0)) x (y 0) := by
        simp only [Finset.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
        rw [Finset.sum_comm]
    _ = ∑ a, cableBlocks (fun i => P.pass (sort i)) d a *
          ∑ h, (if t 0 = a 0 then F.headCross sort (Fin.tail a) (Fin.tail t) (a 0) h else 0) •
            passageBlock (P.pass (sort 0)) x h := by
        simp only [hK3]
    _ = _ := by
        rw [F.sum_tup_succ sort]
        simp only [ht, Fin.cons_zero, Fin.tail_cons, ite_smul, zero_smul, Finset.sum_ite_irrel,
          Finset.sum_const_zero, mul_ite, Matrix.mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The opened right action of a point indicator at the first slot, through the cable** (Lemma 13.19, opened
points): `(1 ⊗ R(e_x)) c (H_xi ⊗ 1) = c (H_xi ⊗ 1) B_{x ← xi}`, with `B_{x ← xi}` the block of the passage of the
code of the first slot through the other slots and the carrier. -/
theorem headPointCol_right_cable {N : ℕ} (sort : Fin (N + 1) → σ) (P : F.Carrier Z) (x xi : F.X (sort 0)) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ frobeniusRightAction (F.frameMul sort) (headPointCol sort x)) *
        F.framePassage P sort * (headPoint sort xi ⊗ₖ (1 : Matrix Z Z ℂ)) =
      F.framePassage P sort * (headPoint sort xi ⊗ₖ (1 : Matrix Z Z ℂ)) *
        linesPassBlock F (slotTail sort) (fun s => P.pass s) (sort 0) x xi := by
  ext ⟨y', d⟩ ⟨ρ, y⟩
  have hb := congrFun (congrFun (headPointCol_right_block sort P x xi d ρ) y') y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, CodeFamily.headCross] at hb
  rw [mul_headPoint_kron_apply]
  have lhs : (((1 : Matrix Z Z ℂ) ⊗ₖ frobeniusRightAction (F.frameMul sort) (headPointCol sort x)) *
      F.framePassage P sort) (y', d) ((Fin.cons xi ρ : F.Tup sort), y) =
      ∑ b, frobeniusRightAction (F.frameMul sort) (headPointCol sort x) d b *
        cableBlocks (fun i => P.pass (sort i)) b (Fin.cons xi ρ : F.Tup sort) y' y := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  have rhs : (F.framePassage P sort * (headPoint sort xi ⊗ₖ (1 : Matrix Z Z ℂ)) *
      linesPassBlock F (slotTail sort) (fun s => P.pass s) (sort 0) x xi) (y', d) (ρ, y) =
      ∑ ρ' : F.Tup (slotTail sort), ∑ z, cableBlocks (fun i => P.pass (sort i)) d (Fin.cons xi ρ' : F.Tup sort) y' z *
        ∑ h, cableBlocks (fun i : Fin N => F.cross (sort i.succ) (sort 0)) ρ' ρ xi h *
          passageBlock (P.pass (sort 0)) x h z y := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ρ' _ => Finset.sum_congr rfl fun z _ => ?_
    rw [mul_headPoint_kron_apply]
    simp only [linesPassBlock, linesBlock, Matrix.sum_apply, kroneckerMap_apply, Matrix.of_apply]
    rfl
  rw [lhs, rhs, hb]

/-- **The opened right action of a point indicator at the first slot is diagonal in that slot** (Lemma 13.19, opened
points: moving the point from the right of the word to its left by the passage is passing its code through the word
and merging it there; Lemma 15.17): `R_P(e_x) (H_xi ⊗ 1) = (H_xi ⊗ 1) B_{x ← xi}`. -/
theorem headPointCol_openedRight {N : ℕ} (sort : Fin (N + 1) → σ) (P : F.Carrier Z) (x xi : F.X (sort 0)) :
    (F.framePassage P sort)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ frobeniusRightAction (F.frameMul sort) (headPointCol sort x)) *
        F.framePassage P sort * (headPoint sort xi ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (headPoint sort xi ⊗ₖ (1 : Matrix Z Z ℂ)) *
        linesPassBlock F (slotTail sort) (fun s => P.pass s) (sort 0) x xi := by
  have hu : (F.framePassage P sort)ᴴ * F.framePassage P sort = 1 :=
    (CodeFamily.cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))).2
  calc (F.framePassage P sort)ᴴ *
        ((1 : Matrix Z Z ℂ) ⊗ₖ frobeniusRightAction (F.frameMul sort) (headPointCol sort x)) *
        F.framePassage P sort * (headPoint sort xi ⊗ₖ (1 : Matrix Z Z ℂ))
      = (F.framePassage P sort)ᴴ * (((1 : Matrix Z Z ℂ) ⊗ₖ frobeniusRightAction (F.frameMul sort)
          (headPointCol sort x)) * F.framePassage P sort * (headPoint sort xi ⊗ₖ (1 : Matrix Z Z ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = (F.framePassage P sort)ᴴ * (F.framePassage P sort * (headPoint sort xi ⊗ₖ (1 : Matrix Z Z ℂ)) *
          linesPassBlock F (slotTail sort) (fun s => P.pass s) (sort 0) x xi) := by
        rw [headPointCol_right_cable]
    _ = _ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul]

end Head

/-! ### The pair test against the first slot on a sector -/

section PairTest

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The literal permutation of the wires** of a cable of the fused code: `(u, v) ↦ [u = v ∘ π]`. -/
def wireLitPerm {N : ℕ} (π : Equiv.Perm (Fin N)) : Matrix (Fin N → F.Pt) (Fin N → F.Pt) ℂ :=
  Matrix.of fun u v => if u = v ∘ π then 1 else 0

variable {F}

/-- **The fused crossing of points of different sorts is literal** when the crossings of codes of different sorts are
the literal exchange. -/
theorem fusedCross_literal
    (hlit : ∀ s t, s ≠ t → ∀ a b : F.X s, passageBlock (F.cross s t) a b = if a = b then 1 else 0)
    (p₁ p₂ q₁ q₂ : F.Pt) (hq : q₁.1 ≠ q₂.1) :
    F.fusedCross (p₁, p₂) (q₁, q₂) = if p₁ = q₂ ∧ p₂ = q₁ then 1 else 0 := by
  obtain ⟨s, b⟩ := q₁
  obtain ⟨t, z⟩ := q₂
  obtain ⟨t', y⟩ := p₁
  obtain ⟨s', a⟩ := p₂
  simp only at hq
  by_cases hs : s' = s
  · subst hs
    by_cases ht : t' = t
    · subst ht
      rw [F.fusedCross_mk s' t' a b y z]
      have e : F.cross s' t' (y, a) (b, z) = passageBlock (F.cross s' t') a b y z := rfl
      rw [e, hlit s' t' hq a b]
      by_cases hab : a = b
      · subst hab
        by_cases hyz : y = z
        · subst hyz
          simp
        · simp [hyz]
      · simp [hab]
    · rw [F.fusedCross_eq_zero _ _ (Or.inr (Ne.symm ht))]
      have : ¬ ((⟨t', y⟩ : F.Pt) = ⟨t, z⟩ ∧ (⟨s', a⟩ : F.Pt) = ⟨s', b⟩) := fun h => ht (congrArg Sigma.fst h.1)
      rw [ite_eq_right this]
  · rw [F.fusedCross_eq_zero _ _ (Or.inl (Ne.symm hs))]
    have : ¬ ((⟨t', y⟩ : F.Pt) = ⟨t, z⟩ ∧ (⟨s', a⟩ : F.Pt) = ⟨s, b⟩) := fun h => hs (congrArg Sigma.fst h.2)
    rw [ite_eq_right this]

/-- **The exchange of two adjacent wires carrying points of different sorts is the literal transposition.** -/
theorem fρ_adjacentSwap_apply
    (hlit : ∀ s t, s ≠ t → ∀ a b : F.X s, passageBlock (F.cross s t) a b = if a = b then 1 else 0)
    {m : ℕ} (k : Fin (m + 1)) (u v : Fin (m + 2) → F.Pt) (hv : (v k.castSucc).1 ≠ (v k.succ).1) :
    F.fρ m (adjacentSwap k) u v = if u = v ∘ adjacentSwap k then 1 else 0 := by
  have h0 : (adjacentWirePorts k) 0 = k.castSucc := Fin.ext rfl
  have h1 : (adjacentWirePorts k) 1 = k.succ := Fin.ext rfl
  change physicalExchangeRepresentation F.fR F.fR_square F.fR_braid (adjacentSwap k) u v = _
  rw [physicalExchangeRepresentation_swap, placedExchange, localizeMatrix_apply, F.fR_apply]
  simp only [Function.comp_apply, h0, h1]
  rw [fusedCross_literal hlit _ _ _ _ hv]
  have hrange : ∀ j : Fin (m + 2), j ∉ Set.range (adjacentWirePorts k) ↔ j ≠ k.castSucc ∧ j ≠ k.succ := by
    intro j
    constructor
    · intro hj
      exact ⟨fun e => hj ⟨0, by rw [h0, e]⟩, fun e => hj ⟨1, by rw [h1, e]⟩⟩
    · rintro ⟨hj0, hj1⟩ ⟨p, hp⟩
      rcases p with ⟨_ | _ | p, hp2⟩
      · exact hj0 (Fin.ext (by rw [← hp]; rfl))
      · exact hj1 (Fin.ext (by rw [← hp]; rfl))
      · omega
  have key : (EqualOffPorts (adjacentWirePorts k) u v ∧ (u k.castSucc = v k.succ ∧ u k.succ = v k.castSucc)) ↔
      u = v ∘ adjacentSwap k := by
    constructor
    · rintro ⟨hoff, e0, e1⟩
      funext j
      simp only [Function.comp_apply, adjacentSwap]
      by_cases hj0 : j = k.castSucc
      · subst hj0
        rw [Equiv.swap_apply_left]
        exact e0
      · by_cases hj1 : j = k.succ
        · subst hj1
          rw [Equiv.swap_apply_right]
          exact e1
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
          exact hoff j ((hrange j).mpr ⟨hj0, hj1⟩)
    · intro h
      refine ⟨fun j hj => ?_, ?_, ?_⟩
      · obtain ⟨hj0, hj1⟩ := (hrange j).mp hj
        rw [h]
        simp only [Function.comp_apply, adjacentSwap]
        rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
      · rw [h]
        simp [adjacentSwap, Equiv.swap_apply_left]
      · rw [h]
        simp [adjacentSwap, Equiv.swap_apply_right]
  by_cases h : u = v ∘ adjacentSwap k
  · obtain ⟨hoff, e⟩ := key.mpr h
    rw [ite_eq_left hoff, ite_eq_left e, ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases hoff : EqualOffPorts (adjacentWirePorts k) u v
    · rw [ite_eq_left hoff, ite_eq_right (fun e => h (key.mp ⟨hoff, e⟩))]
    · rw [ite_eq_right hoff]

/-- **On a sector whose adjacent wires carry different sorts, their exchange is the literal transposition.** -/
theorem fρ_adjacentSwap_sortProjection
    (hlit : ∀ s t, s ≠ t → ∀ a b : F.X s, passageBlock (F.cross s t) a b = if a = b then 1 else 0)
    {m : ℕ} (k : Fin (m + 1)) (w : Fin (m + 2) → σ) (hw : w k.castSucc ≠ w k.succ) :
    F.fρ m (adjacentSwap k) * F.sortProjection w = wireLitPerm F (adjacentSwap k) * F.sortProjection w := by
  ext u v
  simp only [CodeFamily.sortProjection, Matrix.mul_diagonal, wireLitPerm, Matrix.of_apply]
  by_cases hv : ∀ i, (v i).1 = w i
  · rw [fρ_adjacentSwap_apply hlit k u v (by rw [hv k.castSucc, hv k.succ]; exact hw)]
  · simp [hv]

/-- **The literal permutation moves the sorts with the wires.** -/
theorem wireLitPerm_sortProjection {N : ℕ} (π : Equiv.Perm (Fin N)) (w : Fin N → σ) :
    wireLitPerm F π * F.sortProjection w = F.sortProjection (w ∘ π) * wireLitPerm F π := by
  ext u v
  simp only [CodeFamily.sortProjection, Matrix.mul_diagonal, Matrix.diagonal_mul, wireLitPerm, Matrix.of_apply]
  by_cases h : u = v ∘ π
  · subst h
    have e : (∀ i, (v i).1 = w i) ↔ ∀ i, ((v ∘ π) i).1 = (w ∘ π) i :=
      ⟨fun hv i => hv (π i), fun hv i => by simpa using hv (π.symm i)⟩
    simp only [ite_true, one_mul, mul_one]
    exact if_congr e rfl rfl
  · simp [h]

/-- **The literal transposition conjugates a literal equality test to the transposed pair.** -/
theorem wireLitPerm_conj_coordinateEquality {N : ℕ} (π : Equiv.Perm (Fin N)) (hπ : ∀ i, π (π i) = i)
    (a b : Fin N) :
    wireLitPerm F π * coordinateEqualityProjection (C := F.Pt) (K := ℂ) a b * wireLitPerm F π =
      coordinateEqualityProjection (C := F.Pt) (K := ℂ) (π a) (π b) := by
  have hcomp : ∀ u : Fin N → F.Pt, (u ∘ π) ∘ π = u := fun u => funext fun i => by simp [hπ i]
  have hiff : ∀ u v : Fin N → F.Pt, u = v ∘ π ↔ v = u ∘ π := fun u v =>
    ⟨fun h => by rw [h, hcomp], fun h => by rw [h, hcomp]⟩
  ext u u'
  rw [Matrix.mul_apply, Finset.sum_eq_single (u' ∘ π)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (u ∘ π)]
    · simp only [wireLitPerm, Matrix.of_apply, coordinateEqualityProjection, Matrix.diagonal_apply, hcomp,
        ite_true, one_mul, mul_one, Function.comp_apply]
      by_cases huu : u = u'
      · subst huu
        simp
      · have : ¬ u ∘ π = u' ∘ π := fun e => huu (by rw [← hcomp u, e, hcomp])
        simp [huu, this]
    · intro v _ hv
      have : ¬ u = v ∘ π := fun e => hv ((hiff u v).mp e)
      simp [wireLitPerm, this]
    · simp
  · intro v' _ hv'
    simp [wireLitPerm, hv']
  · simp

/-- **A literal equality test of two slots of different prescribed sorts vanishes on the sector.** -/
theorem coordinateEquality_sortProjection_eq_zero {N : ℕ} {i j : Fin N} (w : Fin N → σ) (hw : w i ≠ w j) :
    coordinateEqualityProjection (C := F.Pt) (K := ℂ) i j * F.sortProjection w = 0 := by
  ext u v
  simp only [coordinateEqualityProjection, CodeFamily.sortProjection, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.zero_apply]
  by_cases huv : u = v
  · subst huv
    by_cases e : u i = u j
    · by_cases hs : ∀ l, (u l).1 = w l
      · exact absurd (by rw [← hs i, ← hs j, e]) hw
      · simp [hs]
    · simp [e]
  · simp [huv]

/-- **The pair test of the slots `0` and `p` is literal on a sector whose slots between them have other sorts**
(Section 13: the pair tests are transported by the exchanges, and the exchanges of codes of different sorts are
literal): `T(0, p) Λ_w = E(0, p) Λ_w`. -/
theorem fTest_sortProjection_literal
    (hlit : ∀ s t, s ≠ t → ∀ a b : F.X s, passageBlock (F.cross s t) a b = if a = b then 1 else 0) {m : ℕ} :
    ∀ (p : ℕ) (hp : p < m + 2) (w : Fin (m + 2) → σ), 0 < p →
      (∀ j : Fin (m + 2), 0 < (j : ℕ) → (j : ℕ) < p → w j ≠ w 0) →
      F.fTest m 0 ⟨p, hp⟩ * F.sortProjection w =
        coordinateEqualityProjection (C := F.Pt) (K := ℂ) 0 ⟨p, hp⟩ * F.sortProjection w
  | 0, _, _, h0, _ => absurd h0 (lt_irrefl 0)
  | 1, hp, w, _, _ => by
      rw [show F.fTest m 0 ⟨1, hp⟩ = coordinateEqualityProjection (C := F.Pt) (K := ℂ) 0 ⟨1, hp⟩ from
        physicalCopyPairTest_consecutive F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural
          (i := 0) (j := ⟨1, hp⟩) (by simp)]
  | q + 2, hp, w, _, hw => by
      by_cases hwp : w ⟨q + 2, hp⟩ = w 0
      · have hq1 : q + 1 < m + 1 := by omega
        have hkc : (Fin.castSucc (⟨q + 1, hq1⟩ : Fin (m + 1)) : Fin (m + 2)) = ⟨q + 1, by omega⟩ := rfl
        have hks : (Fin.succ (⟨q + 1, hq1⟩ : Fin (m + 1)) : Fin (m + 2)) = ⟨q + 2, hp⟩ := rfl
        have hs0 : adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1)) 0 = 0 := by
          rw [adjacentSwap]
          exact Equiv.swap_apply_of_ne_of_ne (by rw [hkc]; exact Fin.ne_of_val_ne (by simp))
            (by rw [hks]; exact Fin.ne_of_val_ne (by simp))
        have hsq : adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1)) ⟨q + 1, by omega⟩ = ⟨q + 2, hp⟩ := by
          rw [adjacentSwap, ← hkc, Equiv.swap_apply_left, hks]
        have hss : ∀ i, adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1)) (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1)) i) = i :=
          fun i => Equiv.swap_apply_self _ _ _
        have hsinv : (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1)))⁻¹ = adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1)) :=
          Equiv.swap_inv _ _
        have cov := physicalCopyPairTest_covariant F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
          (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) 0 ⟨q + 1, by omega⟩
        rw [hs0, hsq] at cov
        have hE : F.fTest m 0 ⟨q + 2, hp⟩ = F.fρ m (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) *
            F.fTest m 0 ⟨q + 1, by omega⟩ * F.fρ m (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) := by
          change physicalCopyPairTest F.fR F.fR_square F.fR_braid 0 ⟨q + 2, hp⟩ = _
          rw [← cov, conjugateByPermutation, hsinv]
        have hw1 : w (Fin.castSucc (⟨q + 1, hq1⟩ : Fin (m + 1))) ≠ w (Fin.succ (⟨q + 1, hq1⟩ : Fin (m + 1))) := by
          rw [hkc, hks, hwp]
          exact hw _ (by simp) (by simp)
        have hP1 := fρ_adjacentSwap_sortProjection hlit (⟨q + 1, hq1⟩ : Fin (m + 1)) w hw1
        have hw2 : (w ∘ adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) (Fin.castSucc (⟨q + 1, hq1⟩ : Fin (m + 1))) ≠
            (w ∘ adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) (Fin.succ (⟨q + 1, hq1⟩ : Fin (m + 1))) := by
          simp only [Function.comp_apply, adjacentSwap, Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact Ne.symm hw1
        have hP2 := fρ_adjacentSwap_sortProjection hlit (⟨q + 1, hq1⟩ : Fin (m + 1))
          (w ∘ adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) hw2
        have hL := wireLitPerm_sortProjection (F := F) (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) w
        have hcomm := F.fTest_sortProjection m 0 ⟨q + 1, by omega⟩ (w ∘ adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1)))
        have ih := fTest_sortProjection_literal hlit (q + 1) (by omega)
          (w ∘ adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) (by omega) (fun j hj0 hjq => by
            have hj1 : j ≠ Fin.castSucc (⟨q + 1, hq1⟩ : Fin (m + 1)) := fun e => by
              rw [e, hkc] at hjq
              simp at hjq
            have hj2 : j ≠ Fin.succ (⟨q + 1, hq1⟩ : Fin (m + 1)) := fun e => by
              rw [e, hks] at hjq
              simp at hjq
            simp only [Function.comp_apply, hs0]
            rw [show adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1)) j = j from Equiv.swap_apply_of_ne_of_ne hj1 hj2]
            exact hw j hj0 (by omega))
        calc F.fTest m 0 ⟨q + 2, hp⟩ * F.sortProjection w
            = F.fρ m (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) * F.fTest m 0 ⟨q + 1, by omega⟩ *
                (F.fρ m (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) * F.sortProjection w) := by
              rw [hE]
              simp only [Matrix.mul_assoc]
          _ = F.fρ m (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) * (F.fTest m 0 ⟨q + 1, by omega⟩ *
                F.sortProjection (w ∘ adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1)))) *
                wireLitPerm F (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) := by
              rw [hP1, hL]
              simp only [Matrix.mul_assoc]
          _ = (F.fρ m (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) *
                F.sortProjection (w ∘ adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1)))) * F.fTest m 0 ⟨q + 1, by omega⟩ *
                wireLitPerm F (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) := by
              rw [hcomm]
              simp only [Matrix.mul_assoc]
          _ = wireLitPerm F (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) * (F.fTest m 0 ⟨q + 1, by omega⟩ *
                F.sortProjection (w ∘ adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1)))) *
                wireLitPerm F (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) := by
              rw [hP2, hcomm]
              simp only [Matrix.mul_assoc]
          _ = wireLitPerm F (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) *
                coordinateEqualityProjection (C := F.Pt) (K := ℂ) 0 ⟨q + 1, by omega⟩ *
                (F.sortProjection (w ∘ adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) *
                  wireLitPerm F (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1)))) := by
              rw [ih]
              simp only [Matrix.mul_assoc]
          _ = (wireLitPerm F (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) *
                coordinateEqualityProjection (C := F.Pt) (K := ℂ) 0 ⟨q + 1, by omega⟩ *
                wireLitPerm F (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1)))) * F.sortProjection w := by
              rw [← hL]
              simp only [Matrix.mul_assoc]
          _ = coordinateEqualityProjection (C := F.Pt) (K := ℂ) 0 ⟨q + 2, hp⟩ * F.sortProjection w := by
              rw [wireLitPerm_conj_coordinateEquality (adjacentSwap (⟨q + 1, hq1⟩ : Fin (m + 1))) hss, hs0, hsq]
      · rw [F.fTest_sortProjection_eq_zero m w (Ne.symm hwp), coordinateEquality_sortProjection_eq_zero w (Ne.symm hwp)]

/-- **The pair test against the first slot is literal on the sector** of a frame whose slots before the tested one
have other sorts than the first (or whose tested slot has another sort). -/
theorem fTest_head_sector
    (hlit : ∀ s t, s ≠ t → ∀ a b : F.X s, passageBlock (F.cross s t) a b = if a = b then 1 else 0)
    {n : ℕ} (sort : Fin (n + 1 + 2) → σ) (j : Fin (n + 2))
    (hj : (∀ i : Fin (n + 1 + 2), 0 < (i : ℕ) → (i : ℕ) < (j.succ : ℕ) → sort i ≠ sort 0) ∨ sort j.succ ≠ sort 0) :
    F.fTest (n + 1) 0 j.succ * F.sortProjection sort =
      coordinateEqualityProjection (C := F.Pt) (K := ℂ) 0 j.succ * F.sortProjection sort := by
  by_cases hsj : sort j.succ = sort 0
  · have h := hj.resolve_right (not_not.mpr hsj)
    have := fTest_sortProjection_literal hlit (j.succ : ℕ) j.succ.isLt sort (Nat.succ_pos _) h
    simpa only [Fin.eta] using this
  · rw [F.fTest_sortProjection_eq_zero (n + 1) sort (Ne.symm hsj),
      coordinateEquality_sortProjection_eq_zero sort (Ne.symm hsj)]

/-- **The pair test of the first slot against another, read on the frame, is the literal test** under the condition
of `fTest_head_sector`. -/
theorem headTest_literal
    (hlit : ∀ s t, s ≠ t → ∀ a b : F.X s, passageBlock (F.cross s t) a b = if a = b then 1 else 0)
    {n : ℕ} (sort : Fin (n + 1 + 2) → σ) (j : Fin (n + 2))
    (hj : (∀ i : Fin (n + 1 + 2), 0 < (i : ℕ) → (i : ℕ) < (j.succ : ℕ) → sort i ≠ sort 0) ∨ sort j.succ ≠ sort 0) :
    F.headTest sort j = Matrix.diagonal fun t : F.Tup sort =>
      if (⟨sort 0, t 0⟩ : F.Pt) = ⟨sort j.succ, t j.succ⟩ then 1 else 0 := by
  have hΛJ : F.sortProjection sort * F.sectorMat sort = F.sectorMat sort := by
    rw [← F.sectorMat_range sort, Matrix.mul_assoc, F.sectorMat_iso sort, Matrix.mul_one]
  change (F.sectorMat sort)ᴴ * F.fTest (n + 1) 0 j.succ * F.sectorMat sort = _
  calc (F.sectorMat sort)ᴴ * F.fTest (n + 1) 0 j.succ * F.sectorMat sort
      = (F.sectorMat sort)ᴴ * (F.fTest (n + 1) 0 j.succ * F.sortProjection sort) * F.sectorMat sort := by
        simp only [Matrix.mul_assoc, hΛJ]
    _ = (F.sectorMat sort)ᴴ * (coordinateEqualityProjection (C := F.Pt) (K := ℂ) 0 j.succ * F.sortProjection sort) *
          F.sectorMat sort := by
        rw [fTest_head_sector hlit sort j hj]
    _ = (F.sectorMat sort)ᴴ * coordinateEqualityProjection (C := F.Pt) (K := ℂ) 0 j.succ * F.sectorMat sort := by
        simp only [Matrix.mul_assoc, hΛJ]
    _ = _ := by
        ext t t'
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, CodeFamily.sectorMat, Matrix.of_apply,
          apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, coordinateEqualityProjection,
          Matrix.diagonal_apply, (F.sectorEmb_injective sort).eq_iff]
        by_cases htt : t = t'
        · subst htt
          simp [CodeFamily.sectorEmb]
          exact if_congr Iff.rfl rfl rfl
        · simp [htt, Ne.symm htt]

end PairTest

/-! ### The count of regular completions with a point at the first slot -/

section Count

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The number of the slots of `w` carrying the point `c`**, as a diagonal matrix on the tuples. -/
abbrev pinCount {N : ℕ} (w : Fin N → σ) (c : F.Pt) : Matrix (F.Tup w) (F.Tup w) ℂ :=
  Matrix.diagonal fun ρ => ∑ j, if c = ⟨w j, ρ j⟩ then (1 : ℂ) else 0

/-- **The regular projection on the tuples with first point `x`** (Section 13, the pair tests through slot `0`):
`H_xᴴ Q H_x = Q'(1 − T_x)`, with `Q'` the regular projection of the other slots and `T_x` the number of the other slots
carrying `x`, when every pair test against the first slot is literal (`headTest_literal`). -/
theorem headPoint_regular_headPoint
    (hlit : ∀ s t, s ≠ t → ∀ a b : F.X s, passageBlock (F.cross s t) a b = if a = b then 1 else 0)
    {n : ℕ} (sort : Fin (n + 1 + 2) → σ)
    (hj : ∀ j : Fin (n + 2), (∀ i : Fin (n + 1 + 2), 0 < (i : ℕ) → (i : ℕ) < (j.succ : ℕ) → sort i ≠ sort 0) ∨
      sort j.succ ≠ sort 0)
    (x : F.X (sort 0)) :
    (headPoint sort x)ᴴ * F.regularProjectionOn sort * headPoint sort x =
      F.regularProjectionOn (slotTail sort) * (1 - pinCount (slotTail sort) ⟨sort 0, x⟩) := by
  have hT : ∀ j : Fin (n + 2), (headPoint sort x)ᴴ * F.headTest sort j * headPoint sort x =
      Matrix.diagonal fun ρ : F.Tup (slotTail sort) =>
        if (⟨sort 0, x⟩ : F.Pt) = ⟨sort j.succ, ρ j⟩ then (1 : ℂ) else 0 := by
    intro j
    rw [headTest_literal hlit sort j (hj j), headPoint_conj_diagonal]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hsum : (headPoint sort x)ᴴ * (∑ j, F.headTest sort j) * headPoint sort x =
      pinCount (slotTail sort) ⟨sort 0, x⟩ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    simp only [hT]
    ext ρ ρ'
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases h : ρ = ρ' <;> simp [h]
  rw [F.regularProjectionOn_succ sort, ← Matrix.mul_assoc (headPoint sort x)ᴴ, headPoint_adj_headKron,
    Matrix.mul_assoc, Matrix.mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, headPoint_adj_mul_self, ← Matrix.mul_assoc, hsum]

/-- **The passage through lines on the elements constant at the slots before the last two** is the passage through
the lines of the last two (the units pass every crossing literally, the row sums of the blocks). -/
theorem linesBlock_mul_lastPairUnits : ∀ {m : ℕ} (w : Fin (m + 2) → σ) (o : σ) (b h : F.X o),
    linesBlock F w o b h * lastPairUnits F w = lastPairUnits F w * linesBlock F (lastTwo w) o b h
  | 0, w, o, b, h => by
    change linesBlock F w o b h * (1 : Matrix (F.Tup w) (F.Tup w) ℂ) =
      (1 : Matrix (F.Tup w) (F.Tup w) ℂ) * linesBlock F w o b h
    rw [Matrix.mul_one, Matrix.one_mul]
  | m + 1, w, o, b, h => by
    have hhead : linesBlock F w o b h * F.headMat w = F.headMat w * linesBlock F (slotTail w) o b h := by
      ext a ρ
      have hrs := (F.magic (w 0) o).rowSum (a 0)
      have e : ∀ c₀ : F.X (w 0), cableBlocks (fun j => F.cross (w j) o) a (Fin.cons c₀ ρ : F.Tup w) =
          passageBlock (F.cross (w 0) o) (a 0) c₀ *
            cableBlocks (fun j => F.cross (slotTail w j) o) (Fin.tail a) ρ := by
        intro c₀
        rw [cableBlocks_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rfl
      simp only [Matrix.mul_apply, linesBlock, CodeFamily.headMat, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [F.sum_tup_succ w]
      simp only [Fin.tail_cons, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, e]
      rw [← Matrix.sum_apply, ← Finset.sum_mul, hrs, Matrix.one_mul]
    change linesBlock F w o b h * (F.headMat w * lastPairUnits F (slotTail w)) =
      (F.headMat w * lastPairUnits F (slotTail w)) * linesBlock F (lastTwo (slotTail w)) o b h
    rw [← Matrix.mul_assoc, hhead, Matrix.mul_assoc, linesBlock_mul_lastPairUnits (slotTail w), Matrix.mul_assoc]

/-- **The passage through lines and a carrier on the elements constant at the slots before the last two.** -/
theorem linesPassBlock_mul_lastPairUnits {m : ℕ} (w : Fin (m + 2) → σ) {Z : Type} [Fintype Z] [DecidableEq Z]
    (pz : ∀ s, Matrix (Z × F.X s) (F.X s × Z) ℂ) (o : σ) (a b : F.X o) :
    linesPassBlock F w pz o a b * (lastPairUnits F w ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (lastPairUnits F w ⊗ₖ (1 : Matrix Z Z ℂ)) * linesPassBlock F (lastTwo w) pz o a b := by
  simp only [linesPassBlock, Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, linesBlock_mul_lastPairUnits]

/-- **The count of the slots carrying a point passes the unit of a first slot of another sort.** -/
theorem pinCount_mul_headMat (c : F.Pt) {N : ℕ} (w : Fin (N + 1) → σ) (hw : w 0 ≠ c.1) :
    pinCount w c * F.headMat w = F.headMat w * pinCount (slotTail w) c := by
  ext ρ v
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [CodeFamily.headMat, Matrix.of_apply]
  by_cases h : Fin.tail ρ = v
  · subst h
    have h0 : ¬ c = ⟨w 0, ρ 0⟩ := fun e => hw (by rw [e])
    rw [Fin.sum_univ_succ, ite_eq_right h0, zero_add, ite_eq_left rfl, mul_one, one_mul]
    rfl
  · simp [h]

/-- **The count of the slots carrying a point passes the units at the slots before the last two**, when those slots
have other sorts. -/
theorem pinCount_mul_lastPairUnits (c : F.Pt) : ∀ {m : ℕ} (w : Fin (m + 2) → σ),
    (∀ j : Fin (m + 2), (j : ℕ) < m → w j ≠ c.1) →
    pinCount w c * lastPairUnits F w = lastPairUnits F w * pinCount (lastTwo w) c
  | 0, w, _ => by
    change pinCount w c * (1 : Matrix (F.Tup w) (F.Tup w) ℂ) = (1 : Matrix (F.Tup w) (F.Tup w) ℂ) * pinCount w c
    rw [Matrix.mul_one, Matrix.one_mul]
  | m + 1, w, hw => by
    change pinCount w c * (F.headMat w * lastPairUnits F (slotTail w)) =
      (F.headMat w * lastPairUnits F (slotTail w)) * pinCount (lastTwo (slotTail w)) c
    rw [← Matrix.mul_assoc, pinCount_mul_headMat c w (hw 0 (Nat.succ_pos m)), Matrix.mul_assoc,
      pinCount_mul_lastPairUnits c (slotTail w) (fun j hj => hw j.succ (by simp only [Fin.val_succ]; omega)),
      Matrix.mul_assoc]

/-- **A masked matrix in entries**: `((1 − diag d) ⊗ 1) X` at `((t, y), w)` is `(1 − d t) X((t, y), w)`. -/
theorem one_sub_diagonal_kron_mul_apply {T Y W : Type} [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    (d : T → ℂ) (X : Matrix (T × Y) W ℂ) (t : T) (y : Y) (w : W) :
    ((((1 - Matrix.diagonal d) ⊗ₖ (1 : Matrix Y Y ℂ)) * X : Matrix (T × Y) W ℂ)) (t, y) w =
      (1 - d t) * X (t, y) w := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (t, y)]
  · simp [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
  · rintro ⟨t', y'⟩ _ h
    rw [kroneckerMap_apply]
    by_cases ht : t = t'
    · subst ht
      have hy : y ≠ y' := fun e => h (by rw [e])
      simp [Matrix.one_apply_ne hy]
    · simp [Matrix.sub_apply, Matrix.one_apply_ne ht, Matrix.diagonal_apply_ne _ ht]
  · simp

/-- **A family of matrices summing to zero whose rows vanish except at one index each vanishes**: if
`(1 − t_i(r)) Δ_i(r, ·) = 0`, at most one `i` has `t_i(r) = 1` for every row `r`, and `∑_i Δ_i = 0`, then every
`Δ_i = 0` (the magic row sums at the point equal to the pin). -/
theorem eq_zero_of_masked_rows {ι R C : Type} [Fintype ι] [DecidableEq ι] (Δ : ι → Matrix R C ℂ) (t : ι → R → ℂ)
    (hrow : ∀ i r c, (1 - t i r) * Δ i r c = 0) (huniq : ∀ r i i', t i r = 1 → t i' r = 1 → i = i')
    (hsum : ∑ i, Δ i = 0) (i : ι) : Δ i = 0 := by
  ext r c
  have hz : ∀ i, t i r ≠ 1 → Δ i r c = 0 := fun i hi =>
    (mul_eq_zero.mp (hrow i r c)).resolve_left (fun h => hi (sub_eq_zero.mp h).symm)
  have hs : ∑ i, Δ i r c = 0 := by
    have := congrFun (congrFun hsum r) c
    rwa [Matrix.sum_apply] at this
  by_cases hex : ∃ i₀, t i₀ r = 1
  · obtain ⟨i₀, hi₀⟩ := hex
    have hzero : ∀ i, i ≠ i₀ → Δ i r c = 0 := fun i hi => hz i (fun h => hi (huniq r i i₀ h hi₀))
    have h₀ : Δ i₀ r c = 0 := by
      rwa [Finset.sum_eq_single i₀ (fun i _ hi => hzero i hi) (by simp)] at hs
    by_cases hii : i = i₀
    · rw [hii, h₀]
      rfl
    · rw [hzero i hii]
      rfl
  · have hex' : ∀ i, t i r ≠ 1 := fun i h => hex ⟨i, h⟩
    rw [hz i (hex' i)]
    rfl

/-- **At most one point of a sort is carried by the last two slots**, when they have different sorts. -/
theorem pin_uniq {w : Fin 2 → σ} (hw : w 0 ≠ w 1) {o : σ} (τ : F.Tup w) (x x' : F.X o)
    (hx : (∑ i : Fin 2, if (⟨o, x⟩ : F.Pt) = ⟨w i, τ i⟩ then (1 : ℂ) else 0) = 1)
    (hx' : (∑ i : Fin 2, if (⟨o, x'⟩ : F.Pt) = ⟨w i, τ i⟩ then (1 : ℂ) else 0) = 1) : x = x' := by
  have ex : ∀ y : F.X o, (∑ i : Fin 2, if (⟨o, y⟩ : F.Pt) = ⟨w i, τ i⟩ then (1 : ℂ) else 0) = 1 →
      ∃ i, (⟨o, y⟩ : F.Pt) = ⟨w i, τ i⟩ := by
    intro y hy
    by_contra hn
    have hn' : ∀ i, ¬ (⟨o, y⟩ : F.Pt) = ⟨w i, τ i⟩ := fun i h => hn ⟨i, h⟩
    simp only [hn', ite_false, Finset.sum_const_zero] at hy
    exact zero_ne_one hy
  obtain ⟨i, hi⟩ := ex x hx
  obtain ⟨i', hi'⟩ := ex x' hx'
  have hii : i = i' := by
    by_contra hne
    have e1 : o = w i := congrArg Sigma.fst hi
    have e2 : o = w i' := congrArg Sigma.fst hi'
    have key : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
    rcases key i with rfl | rfl <;> rcases key i' with rfl | rfl
    · exact hne rfl
    · exact hw (e1.symm.trans e2)
    · exact hw (e2.symm.trans e1)
    · exact hne rfl
  subst hii
  have := hi.trans hi'.symm
  exact eq_of_heq (Sigma.mk.inj this).2

end Count

/-! ### The head step: a point at the first slot -/

section HeadStep

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Zu Zv : Type} [Fintype Zu] [DecidableEq Zu] [Fintype Zv] [DecidableEq Zv]

/-- **The opened right action of the point indicator `x` at the first slot** through the passage of the frame
through a carrier. -/
def openedPointRight {N : ℕ} (sort : Fin (N + 1) → σ) {Z : Type} [Fintype Z] [DecidableEq Z] (P : F.Carrier Z)
    (x : F.X (sort 0)) : Matrix (F.Tup sort × Z) (F.Tup sort × Z) ℂ :=
  (F.framePassage P sort)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ frobeniusRightAction (F.frameMul sort) (headPointCol sort x)) *
    F.framePassage P sort

/-- The right defect on a head point column is the right tensor of the corresponding block of `M`. -/
theorem rightDefect_headPointCol {N : ℕ} (sort : Fin (N + 1) → σ) (Pu : F.Carrier Zu) (Pv : F.Carrier Zv)
    (M : Matrix (F.Tup sort × Zv) (F.Tup sort × Zu) ℂ) (x : F.X (sort 0)) :
    rightDefect sort Pu Pv M (headPointCol sort x) =
      rtensorMat (M * openedPointRight sort Pu x - openedPointRight sort Pv x * M) Unit := by
  unfold rightDefect openedFrameRight openedPointRight
  rw [ltensorMat_kron_unit, ltensorMat_kron_unit, ← rtensorMat_mul, ← rtensorMat_mul]
  ext ⟨i, y, u⟩ ⟨j, y', u'⟩
  simp only [rtensorMat, Matrix.of_apply, Matrix.sub_apply, sub_mul]

/-- `A` tensored with the identity on `Y' × Unit` composed with a right tensor by `Unit` is
    computed blockwise. -/
theorem kron_one_mul_rtensorMat_unit {T Y Y' : Type} [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    [Fintype Y'] [DecidableEq Y'] (A : Matrix T T ℂ) (X : Matrix (T × Y') (T × Y) ℂ) :
    (A ⊗ₖ (1 : Matrix (Y' × Unit) (Y' × Unit) ℂ)) * rtensorMat X Unit =
      rtensorMat ((A ⊗ₖ (1 : Matrix Y' Y' ℂ)) * X) Unit := by
  ext ⟨t, y', u⟩ ⟨s, y, u'⟩
  simp [rtensorMat, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Finset.sum_mul]

/-- **The literal slot column of a point at the first slot is its indicator.** -/
theorem slotColumn_zero {N : ℕ} (sort : Fin (N + 1) → σ) (x : F.X (sort 0)) :
    (F.slotColumn sort 0 (sort 0)).submatrix id (fun _ : Unit => x) = headPointCol sort x := by
  ext τ u
  simp [CodeFamily.slotColumn, headPointCol]

/-- **The head step of old naturality** (Lemmas 15.17 and 13.19): for a member `M = F_B(f)` opened by the slots
before the last two whose right defect at the point indicator `a` of the first slot vanishes on the regular range,
when no other slot before the last two has the sort of the first, `B_v(a, b) f = f B_u(a, b)` for the blocks of the
passage of the code of the first slot through the lines of the last two slots and the words. -/
theorem oldNatural_head
    (hlit : ∀ s t, s ≠ t → ∀ a b : F.X s, passageBlock (F.cross s t) a b = if a = b then 1 else 0)
    (Pu : F.Carrier Zu) (Pv : F.Carrier Zv) {n : ℕ} (sort : Fin (n + 1 + 2) → σ)
    (hnone : ∀ j : Fin (n + 2), (j : ℕ) < n → sort j.succ ≠ sort 0)
    (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : lastTwo sort 0 ≠ lastTwo sort 1)
    {M : Matrix (F.Tup sort × Zv) (F.Tup sort × Zu) ℂ}
    {f : Matrix (F.Tup (lastTwo (slotTail sort)) × Zv) (F.Tup (lastTwo (slotTail sort)) × Zu) ℂ}
    (hM : PairOpened sort M f) (a : F.X (sort 0))
    (hD : (F.regularProjectionOn sort ⊗ₖ (1 : Matrix (Zv × Unit) (Zv × Unit) ℂ)) *
      rightDefect sort Pu Pv M (headPointCol sort a) = 0) (b : F.X (sort 0)) :
    linesPassBlock F (lastTwo (slotTail sort)) (fun s => Pv.pass s) (sort 0) a b * f =
      f * linesPassBlock F (lastTwo (slotTail sort)) (fun s => Pu.pass s) (sort 0) a b := by
  obtain ⟨M'', hM1, hM2⟩ := hM
  have hj : ∀ j : Fin (n + 2), (∀ i : Fin (n + 1 + 2), 0 < (i : ℕ) → (i : ℕ) < (j.succ : ℕ) → sort i ≠ sort 0) ∨
      sort j.succ ≠ sort 0 := by
    intro j
    by_cases hsj : sort j.succ = sort 0
    · left
      intro i hi0 hij
      by_cases hin : (i : ℕ) ≤ n
      · have e : (Fin.succ (⟨(i : ℕ) - 1, by omega⟩ : Fin (n + 2)) : Fin (n + 1 + 2)) = i :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have := hnone ⟨(i : ℕ) - 1, by omega⟩ (by simp only; omega)
        rwa [e] at this
      · intro hs
        apply hA
        rw [lastTwo_zero, lastTwo_one]
        have hi1 : (i : ℕ) = n + 1 := by have := j.succ.isLt; omega
        have hj2 : (j.succ : ℕ) = n + 2 := by have := j.succ.isLt; omega
        have e1 : (Fin.castSucc (Fin.last (n + 1)) : Fin (n + 1 + 2)) = i := Fin.ext (by simp [hi1])
        have e2 : (Fin.last (n + 1 + 1) : Fin (n + 1 + 2)) = j.succ := Fin.ext (by rw [Fin.val_last, hj2])
        rw [e1, e2, hs, hsj]
    · exact Or.inr hsj
  have hQ : (F.regularProjectionOn sort ⊗ₖ (1 : Matrix Zv Zv ℂ)) *
      (M * openedPointRight sort Pu a - openedPointRight sort Pv a * M) = 0 := by
    rw [rightDefect_headPointCol, kron_one_mul_rtensorMat_unit] at hD
    apply rtensorMat_unit_injective
    rw [hD]
    ext ⟨i, y, u⟩ ⟨j, y', u'⟩
    simp [rtensorMat]
  have hc0 : lastPairCount F (slotTail sort) ≠ 0 :=
    lastPairCount_ne_zero (slotTail sort) (fun s => (slotCount_tail_le (F := F) sort s).trans (hcard s))
  have hunit : (lastPairUnits F (slotTail sort))ᴴ * F.regularProjectionOn (slotTail sort) *
      lastPairUnits F (slotTail sort) =
      lastPairCount F (slotTail sort) •
        (1 : Matrix (F.Tup (lastTwo (slotTail sort))) (F.Tup (lastTwo (slotTail sort))) ℂ) := by
    rw [lastPairUnits_regular, regularProjectionOn_two (F := F) (lastTwo (slotTail sort)) hA]
  have hrow : ∀ xi : F.X (sort 0),
      ((1 - pinCount (lastTwo (slotTail sort)) ⟨sort 0, xi⟩) ⊗ₖ (1 : Matrix Zv Zv ℂ)) *
        (f * linesPassBlock F (lastTwo (slotTail sort)) (fun s => Pu.pass s) (sort 0) a xi -
          linesPassBlock F (lastTwo (slotTail sort)) (fun s => Pv.pass s) (sort 0) a xi * f) = 0 := by
    intro xi
    have hu : openedPointRight sort Pu a * (headPoint sort xi ⊗ₖ (1 : Matrix Zu Zu ℂ)) =
        (headPoint sort xi ⊗ₖ (1 : Matrix Zu Zu ℂ)) *
          linesPassBlock F (slotTail sort) (fun s => Pu.pass s) (sort 0) a xi :=
      headPointCol_openedRight sort Pu a xi
    have hv : openedPointRight sort Pv a * (headPoint sort xi ⊗ₖ (1 : Matrix Zv Zv ℂ)) =
        (headPoint sort xi ⊗ₖ (1 : Matrix Zv Zv ℂ)) *
          linesPassBlock F (slotTail sort) (fun s => Pv.pass s) (sort 0) a xi :=
      headPointCol_openedRight sort Pv a xi
    have hD' : (M * openedPointRight sort Pu a - openedPointRight sort Pv a * M) *
        (headPoint sort xi ⊗ₖ (1 : Matrix Zu Zu ℂ)) =
        (headPoint sort xi ⊗ₖ (1 : Matrix Zv Zv ℂ)) *
          (M'' * linesPassBlock F (slotTail sort) (fun s => Pu.pass s) (sort 0) a xi -
            linesPassBlock F (slotTail sort) (fun s => Pv.pass s) (sort 0) a xi * M'') := by
      rw [Matrix.sub_mul, Matrix.mul_assoc M, hu, ← Matrix.mul_assoc M, hM1.mul_headPoint xi,
        Matrix.mul_assoc (openedPointRight sort Pv a), hM1.mul_headPoint xi,
        ← Matrix.mul_assoc (openedPointRight sort Pv a), hv, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
    have h2 : ((headPoint sort xi)ᴴ ⊗ₖ (1 : Matrix Zv Zv ℂ)) * ((F.regularProjectionOn sort ⊗ₖ (1 : Matrix Zv Zv ℂ)) *
        (M * openedPointRight sort Pu a - openedPointRight sort Pv a * M)) *
          (headPoint sort xi ⊗ₖ (1 : Matrix Zu Zu ℂ)) = 0 := by
      rw [hQ, Matrix.mul_zero, Matrix.zero_mul]
    have hHQH : ((headPoint sort xi)ᴴ ⊗ₖ (1 : Matrix Zv Zv ℂ)) * (F.regularProjectionOn sort ⊗ₖ (1 : Matrix Zv Zv ℂ)) *
        (headPoint sort xi ⊗ₖ (1 : Matrix Zv Zv ℂ)) =
        (F.regularProjectionOn (slotTail sort) * (1 - pinCount (slotTail sort) ⟨sort 0, xi⟩)) ⊗ₖ
          (1 : Matrix Zv Zv ℂ) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
        headPoint_regular_headPoint hlit sort hj xi]
    have h2' : ((F.regularProjectionOn (slotTail sort) * (1 - pinCount (slotTail sort) ⟨sort 0, xi⟩)) ⊗ₖ
        (1 : Matrix Zv Zv ℂ)) *
        (M'' * linesPassBlock F (slotTail sort) (fun s => Pu.pass s) (sort 0) a xi -
          linesPassBlock F (slotTail sort) (fun s => Pv.pass s) (sort 0) a xi * M'') = 0 := by
      rw [← hHQH, ← h2]
      simp only [Matrix.mul_assoc]
      rw [hD']
    have hLu : linesPassBlock F (slotTail sort) (fun s => Pu.pass s) (sort 0) a xi *
        (lastPairUnits F (slotTail sort) ⊗ₖ (1 : Matrix Zu Zu ℂ)) =
        (lastPairUnits F (slotTail sort) ⊗ₖ (1 : Matrix Zu Zu ℂ)) *
          linesPassBlock F (lastTwo (slotTail sort)) (fun s => Pu.pass s) (sort 0) a xi :=
      linesPassBlock_mul_lastPairUnits (slotTail sort) _ _ _ _
    have hLv : linesPassBlock F (slotTail sort) (fun s => Pv.pass s) (sort 0) a xi *
        (lastPairUnits F (slotTail sort) ⊗ₖ (1 : Matrix Zv Zv ℂ)) =
        (lastPairUnits F (slotTail sort) ⊗ₖ (1 : Matrix Zv Zv ℂ)) *
          linesPassBlock F (lastTwo (slotTail sort)) (fun s => Pv.pass s) (sort 0) a xi :=
      linesPassBlock_mul_lastPairUnits (slotTail sort) _ _ _ _
    have hMf : M'' * (lastPairUnits F (slotTail sort) ⊗ₖ (1 : Matrix Zu Zu ℂ)) =
        (lastPairUnits F (slotTail sort) ⊗ₖ (1 : Matrix Zv Zv ℂ)) * f := PairOpened.mul_lastPairUnits hM2
    have hU2 : (M'' * linesPassBlock F (slotTail sort) (fun s => Pu.pass s) (sort 0) a xi -
          linesPassBlock F (slotTail sort) (fun s => Pv.pass s) (sort 0) a xi * M'') *
        (lastPairUnits F (slotTail sort) ⊗ₖ (1 : Matrix Zu Zu ℂ)) =
        (lastPairUnits F (slotTail sort) ⊗ₖ (1 : Matrix Zv Zv ℂ)) *
          (f * linesPassBlock F (lastTwo (slotTail sort)) (fun s => Pu.pass s) (sort 0) a xi -
            linesPassBlock F (lastTwo (slotTail sort)) (fun s => Pv.pass s) (sort 0) a xi * f) := by
      rw [Matrix.sub_mul, Matrix.mul_assoc M'', hLu, ← Matrix.mul_assoc M'', hMf,
        Matrix.mul_assoc (linesPassBlock F (slotTail sort) (fun s => Pv.pass s) (sort 0) a xi), hMf,
        ← Matrix.mul_assoc (linesPassBlock F (slotTail sort) (fun s => Pv.pass s) (sort 0) a xi), hLv,
        Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
    have hpin : pinCount (slotTail sort) ⟨sort 0, xi⟩ * lastPairUnits F (slotTail sort) =
        lastPairUnits F (slotTail sort) * pinCount (lastTwo (slotTail sort)) ⟨sort 0, xi⟩ :=
      pinCount_mul_lastPairUnits ⟨sort 0, xi⟩ (slotTail sort) (fun j hj => hnone j hj)
    have hTL : (1 - pinCount (slotTail sort) ⟨sort 0, xi⟩) * lastPairUnits F (slotTail sort) =
        lastPairUnits F (slotTail sort) * (1 - pinCount (lastTwo (slotTail sort)) ⟨sort 0, xi⟩) := by
      rw [Matrix.sub_mul, Matrix.one_mul, hpin, Matrix.mul_sub, Matrix.mul_one]
    have hcount : (lastPairUnits F (slotTail sort))ᴴ *
        (F.regularProjectionOn (slotTail sort) * (1 - pinCount (slotTail sort) ⟨sort 0, xi⟩)) *
        lastPairUnits F (slotTail sort) =
        lastPairCount F (slotTail sort) • (1 - pinCount (lastTwo (slotTail sort)) ⟨sort 0, xi⟩) := by
      calc (lastPairUnits F (slotTail sort))ᴴ *
            (F.regularProjectionOn (slotTail sort) * (1 - pinCount (slotTail sort) ⟨sort 0, xi⟩)) *
            lastPairUnits F (slotTail sort)
          = (lastPairUnits F (slotTail sort))ᴴ * F.regularProjectionOn (slotTail sort) *
              ((1 - pinCount (slotTail sort) ⟨sort 0, xi⟩) * lastPairUnits F (slotTail sort)) := by
            simp only [Matrix.mul_assoc]
        _ = ((lastPairUnits F (slotTail sort))ᴴ * F.regularProjectionOn (slotTail sort) *
              lastPairUnits F (slotTail sort)) * (1 - pinCount (lastTwo (slotTail sort)) ⟨sort 0, xi⟩) := by
            rw [hTL]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hunit, Matrix.smul_mul, Matrix.one_mul]
    have hkey : ((lastPairUnits F (slotTail sort))ᴴ ⊗ₖ (1 : Matrix Zv Zv ℂ)) *
        ((F.regularProjectionOn (slotTail sort) * (1 - pinCount (slotTail sort) ⟨sort 0, xi⟩)) ⊗ₖ
          (1 : Matrix Zv Zv ℂ)) * (lastPairUnits F (slotTail sort) ⊗ₖ (1 : Matrix Zv Zv ℂ)) =
        (lastPairCount F (slotTail sort) • (1 - pinCount (lastTwo (slotTail sort)) ⟨sort 0, xi⟩)) ⊗ₖ
          (1 : Matrix Zv Zv ℂ) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hcount]
    have hfin : lastPairCount F (slotTail sort) • (((1 - pinCount (lastTwo (slotTail sort)) ⟨sort 0, xi⟩) ⊗ₖ
        (1 : Matrix Zv Zv ℂ)) *
        (f * linesPassBlock F (lastTwo (slotTail sort)) (fun s => Pu.pass s) (sort 0) a xi -
          linesPassBlock F (lastTwo (slotTail sort)) (fun s => Pv.pass s) (sort 0) a xi * f)) = 0 := by
      rw [← Matrix.smul_mul, ← Matrix.smul_kronecker, ← hkey]
      simp only [Matrix.mul_assoc]
      rw [← hU2, ← Matrix.mul_assoc ((F.regularProjectionOn (slotTail sort) *
        (1 - pinCount (slotTail sort) ⟨sort 0, xi⟩)) ⊗ₖ (1 : Matrix Zv Zv ℂ)), h2', Matrix.zero_mul, Matrix.mul_zero]
    exact (smul_eq_zero.mp hfin).resolve_left hc0
  have hsum : ∑ xi, (f * linesPassBlock F (lastTwo (slotTail sort)) (fun s => Pu.pass s) (sort 0) a xi -
      linesPassBlock F (lastTwo (slotTail sort)) (fun s => Pv.pass s) (sort 0) a xi * f) = 0 := by
    rw [Finset.sum_sub_distrib, ← Matrix.mul_sum, ← Matrix.sum_mul,
      linesPassBlock_rowSum F (lastTwo (slotTail sort)) (fun s => Pu.pass s) (fun s => Pu.magic s) (sort 0) a,
      linesPassBlock_rowSum F (lastTwo (slotTail sort)) (fun s => Pv.pass s) (fun s => Pv.magic s) (sort 0) a,
      Matrix.mul_one, Matrix.one_mul, sub_self]
  have hzero := eq_zero_of_masked_rows
    (fun xi => f * linesPassBlock F (lastTwo (slotTail sort)) (fun s => Pu.pass s) (sort 0) a xi -
      linesPassBlock F (lastTwo (slotTail sort)) (fun s => Pv.pass s) (sort 0) a xi * f)
    (fun xi r => ∑ i : Fin 2, if (⟨sort 0, xi⟩ : F.Pt) = ⟨lastTwo (slotTail sort) i, r.1 i⟩ then (1 : ℂ) else 0)
    (fun xi r c => by
      obtain ⟨τ, z⟩ := r
      have h := congrFun (congrFun (hrow xi) (τ, z)) c
      rw [one_sub_diagonal_kron_mul_apply] at h
      exact h)
    (fun r xi xi' h h' => pin_uniq hA r.1 xi xi' h h') hsum b
  exact (sub_eq_zero.mp hzero).symm

/-- **The head step with the sort of the first slot named.** -/
theorem oldNatural_head'
    (hlit : ∀ s t, s ≠ t → ∀ a b : F.X s, passageBlock (F.cross s t) a b = if a = b then 1 else 0)
    (Pu : F.Carrier Zu) (Pv : F.Carrier Zv) {n : ℕ} (sort : Fin (n + 1 + 2) → σ) (o : σ) (ho : sort 0 = o)
    (hnone : ∀ j : Fin (n + 2), (j : ℕ) < n → sort j.succ ≠ o)
    (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : lastTwo sort 0 ≠ lastTwo sort 1)
    {M : Matrix (F.Tup sort × Zv) (F.Tup sort × Zu) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Zv) (F.Tup (lastTwo sort) × Zu) ℂ} (hM : PairOpened sort M f) (a : F.X o)
    (hD : (F.regularProjectionOn sort ⊗ₖ (1 : Matrix (Zv × Unit) (Zv × Unit) ℂ)) *
      rightDefect sort Pu Pv M ((F.slotColumn sort 0 o).submatrix id (fun _ : Unit => a)) = 0) (b : F.X o) :
    linesPassBlock F (lastTwo sort) (fun s => Pv.pass s) o a b * f =
      f * linesPassBlock F (lastTwo sort) (fun s => Pu.pass s) o a b := by
  subst ho
  rw [slotColumn_zero] at hD
  exact oldNatural_head hlit Pu Pv sort hnone hcard hA hM a hD b

end HeadStep

/-! ### Old naturality -/

section Core

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Zu Zv : Type} [Fintype Zu] [DecidableEq Zu] [Fintype Zv] [DecidableEq Zv]

/-- **Old naturality from right linearity at the last slot of a sort before the last two**
(Lemmas 15.17 and 13.19): peel the slots before the chosen slot `i` (`rightDefect_peel`) and apply
the head step (`oldNatural_head`). -/
theorem oldNatural_core
    (hlit : ∀ s t, s ≠ t → ∀ a b : F.X s, passageBlock (F.cross s t) a b = if a = b then 1 else 0)
    (Pu : F.Carrier Zu) (Pv : F.Carrier Zv) (o : σ) :
    ∀ (n : ℕ) (sort : Fin (n + 2) → σ) (i : ℕ) (hi : i < n), sort ⟨i, by omega⟩ = o →
      (∀ j : Fin (n + 2), i < (j : ℕ) → (j : ℕ) < n → sort j ≠ o) →
      (∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) → lastTwo sort 0 ≠ lastTwo sort 1 →
      ∀ (M : Matrix (F.Tup sort × Zv) (F.Tup sort × Zu) ℂ)
        (f : Matrix (F.Tup (lastTwo sort) × Zv) (F.Tup (lastTwo sort) × Zu) ℂ), PairOpened sort M f →
      ∀ a : F.X o, (F.regularProjectionOn sort ⊗ₖ (1 : Matrix (Zv × Unit) (Zv × Unit) ℂ)) *
        rightDefect sort Pu Pv M ((F.slotColumn sort ⟨i, by omega⟩ o).submatrix id (fun _ : Unit => a)) = 0 →
      ∀ b : F.X o, linesPassBlock F (lastTwo sort) (fun s => Pv.pass s) o a b * f =
        f * linesPassBlock F (lastTwo sort) (fun s => Pu.pass s) o a b
  | 0, _, i, hi, _, _, _, _, _, _, _, _, _, _ => absurd hi (Nat.not_lt_zero i)
  | n + 1, sort, 0, _, ho, hlast, hcard, hA, M, f, hM, a, hD, b => by
    have e : (⟨0, by omega⟩ : Fin (n + 1 + 2)) = 0 := rfl
    rw [e] at ho hD
    exact oldNatural_head' hlit Pu Pv sort o ho
      (fun j hj => hlast j.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega))
      hcard hA hM a hD b
  | n + 1, sort, i + 1, hi, ho, hlast, hcard, hA, M, f, hM, a, hD, b => by
    obtain ⟨M'', hM1, hM2⟩ := hM
    have hD' := rightDefect_peel (hcard (sort 0)) Pu Pv hM1
      ((F.slotColumn (slotTail sort) ⟨i, by omega⟩ o).submatrix id (fun _ : Unit => a))
      (by rw [← slotColumn_succ]; exact hD)
    exact oldNatural_core hlit Pu Pv o n (slotTail sort) i (by omega) ho
      (fun j h1 h2 => hlast j.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega))
      (fun s => (slotCount_tail_le (F := F) sort s).trans (hcard s)) hA M'' f hM2 a hD' b

/-- **The last slot of a sort before the last two** exists in a full frame when the code has two points and the last
two slots have different sorts. -/
theorem exists_last_slot {n : ℕ} {sort : Fin (n + 2) → σ}
    (hfull : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (hA : lastTwo sort 0 ≠ lastTwo sort 1) {o : σ}
    (ho : 1 < Fintype.card (F.X o)) :
    ∃ i : Fin (n + 2), (i : ℕ) < n ∧ sort i = o ∧ ∀ j : Fin (n + 2), (i : ℕ) < j → (j : ℕ) < n → sort j ≠ o := by
  set S := Finset.univ.filter fun j : Fin (n + 2) => (j : ℕ) < n ∧ sort j = o with hS
  have hne : S.Nonempty := by
    by_contra hS0
    rw [Finset.not_nonempty_iff_eq_empty] at hS0
    have hle : F.slotCount sort o ≤ 1 := by
      change (Finset.univ.filter fun j : Fin (n + 2) => sort j = o).card ≤ 1
      rw [Finset.card_le_one]
      intro j1 hj1 j2 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      have h1 : ¬ (j1 : ℕ) < n := fun h => by
        have : j1 ∈ S := by simp [hS, h, hj1]
        rw [hS0] at this
        simp at this
      have h2 : ¬ (j2 : ℕ) < n := fun h => by
        have : j2 ∈ S := by simp [hS, h, hj2]
        rw [hS0] at this
        simp at this
      by_contra hne
      apply hA
      rw [lastTwo_zero, lastTwo_one]
      have hval : (j1 : ℕ) ≠ j2 := fun e => hne (Fin.ext e)
      have hj1' : (j1 : ℕ) = n ∨ (j1 : ℕ) = n + 1 := by have := j1.isLt; omega
      have hj2' : (j2 : ℕ) = n ∨ (j2 : ℕ) = n + 1 := by have := j2.isLt; omega
      rcases hj1' with e1 | e1 <;> rcases hj2' with e2 | e2
      · omega
      · have a1 : (Fin.castSucc (Fin.last n) : Fin (n + 2)) = j1 := Fin.ext (by simp [e1])
        have a2 : (Fin.last (n + 1) : Fin (n + 2)) = j2 := Fin.ext (by simp [e2])
        rw [a1, a2, hj1, hj2]
      · have a1 : (Fin.castSucc (Fin.last n) : Fin (n + 2)) = j2 := Fin.ext (by simp [e2])
        have a2 : (Fin.last (n + 1) : Fin (n + 2)) = j1 := Fin.ext (by simp [e1])
        rw [a1, a2, hj1, hj2]
      · omega
    have := hfull o
    omega
  refine ⟨S.max' hne, ?_, ?_, ?_⟩
  · have h := Finset.max'_mem S hne
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.1
  · have h := Finset.max'_mem S hne
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.2
  · intro j hij hjn hjo
    have hj : j ∈ S := by simp [hS, hjn, hjo]
    have := Fin.le_iff_val_le_val.mp (Finset.le_max' S j hj)
    omega

end Core

section Reading

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}

/-- **Old naturality of the reading at the last two slots** (the proof of Lemma 15.17: the maps defining the
representative of a chain, on their supporting objects, are natural for the passages of another copy `B`;
Lemma 13.19: a bimodule map of
the opening is natural for the passages of the codes, through the coordinate embedding of a slot of each sort): on a
full frame whose last two slots have different sorts, when the crossings of codes of different sorts are the literal
exchange, the reading `f` of a map at the last two slots is natural for the passage of every code `o` through the lines
of the last two slots followed by the word: `B_v(a, b) f = f B_u(a, b)` for the blocks `linesPassBlock`. -/
theorem PairReads.oldNatural (hfull : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (hA : lastTwo sort 0 ≠ lastTwo sort 1)
    (hlit : ∀ s t, s ≠ t → ∀ a b : F.X s, passageBlock (F.cross s t) a b = if a = b then 1 else 0)
    {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : PairReads R hV hp P pass B φ f) (o : σ) (a b : F.X o) :
    linesPassBlock F (lastTwo sort) (fun s => (wordCar P v).pass s) o a b * f =
      f * linesPassBlock F (lastTwo sort) (fun s => (wordCar P u).pass s) o a b := by
  by_cases hone : Fintype.card (F.X o) ≤ 1
  · have : Subsingleton (F.X o) := Fintype.card_le_one_iff_subsingleton.mp hone
    have e : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (Pz : F.Carrier Z),
        linesPassBlock F (lastTwo sort) (fun s => Pz.pass s) o a b = 1 := by
      intro Z _ _ Pz
      have := linesPassBlock_rowSum F (lastTwo sort) (fun s => Pz.pass s) (fun s => Pz.magic s) o a
      rwa [Fintype.sum_subsingleton _ b] at this
    rw [e, e, Matrix.one_mul, Matrix.mul_one]
  · obtain ⟨i, hin, hio, hlast⟩ := exists_last_slot hfull hA (not_le.mp hone)
    obtain ⟨M, hM, hreg⟩ := h.right_regular
    exact oldNatural_core hlit (wordCar P u) (wordCar P v) o n sort i hin (by simpa using hio)
      (fun j h1 h2 => hlast j h1 h2) (fun s => (hfull s).le) hA M f hM a (hreg _) b

end Reading

end SymPlGH.Evaluation.Odd.Fine
