module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCoordsGaugeLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitLiveLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The letter operators of the odd generators in a coherent matrix-unit gauge of type Q

See Lemma 17.27.

Blocks of operators on the fibres of the letters at the pairs of labels assemble to letter operators in Kronecker
coordinates (`letterBlocksOp`) whose blocks read through the letter columns are the given ones
(`colBlocks_letterBlocksOp`) and which keep the labels (`letterBlocksOp_labels`). On the bit coordinates of a toggle the
Kronecker operator of a diagonal matrix part and the toggle of the bit is the toggle of the coordinates with the
diagonal entry (`letterKr_tog_apply`), and the parity of the bit is diagonal (`letterKr_par_apply`).

In a coherent matrix-unit gauge of type Q the left and right multiplications by the odd generator, conjugated by the
gauge and assembled on the gauged fibre (`CutGaugeQ.gaugeGens`), and the gradings (`CutGaugeQ.gaugePar`) keep the live
coordinates and restrict there to the odd generators of type Q and the parity of the bit coordinates of the gauge
(`CutGaugeQ.liveGens`), with the sign of the sector on the right generator of the dual of the typed `X` and on the left
generator of the typed `X` (`qRS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record LabelProp
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Blocks

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- **The letter operator assembled from blocks** on the fibres of a letter at the pairs of labels. -/
def letterBlocksOp (H : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)
    (x : Fin n) : Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ :=
  ∑ p : J₀ × J₀, letterCol Φ σ x p.1 p.2 * H x p.1 p.2 * (letterCol Φ σ x p.1 p.2)ᴴ

variable {Φ σ} (H : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)

/-- **A row of an assembled letter operator** at a numbered coordinate is the row of its block there. -/
theorem letterBlocksOp_apply_tot (x : Fin n) (p : J₀ × J₀) (c : Φ.Idx (.letter (σ x)) p.1 p.2) (s : Fin (pdim Φ σ x)) :
    letterBlocksOp Φ σ H x (totEquiv Φ σ x ⟨p, c⟩) s =
      ∑ k, H x p.1 p.2 c k * (if s = totEquiv Φ σ x ⟨p, k⟩ then 1 else 0) := by
  classical
  simp only [letterBlocksOp, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, letterCol]
  rw [Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [EmbeddingLike.apply_eq_iff_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Prod.mk.eta]
    split_ifs <;> simp
  · intro p' _ hp'
    have hne : p ≠ (p'.1, p'.2) := fun e => hp' (e.trans Prod.mk.eta).symm
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hne]
  · simp

/-- A nonzero entry of an assembled letter operator is a nonzero entry of a block. -/
theorem letterBlocksOp_ne_zero {x : Fin n} {s s' : Fin (pdim Φ σ x)} (h : letterBlocksOp Φ σ H x s s' ≠ 0) :
    ∃ (p : J₀ × J₀) (c k : Φ.Idx (.letter (σ x)) p.1 p.2), s = totEquiv Φ σ x ⟨p, c⟩ ∧
      s' = totEquiv Φ σ x ⟨p, k⟩ ∧ H x p.1 p.2 c k ≠ 0 := by
  obtain ⟨⟨p, c⟩, rfl⟩ := (totEquiv Φ σ x).surjective s
  rw [letterBlocksOp_apply_tot] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨p, c, k, rfl, ?_, left_ne_zero_of_mul hk⟩
  by_contra hne
  exact hk (by rw [ite_eq_right hne, mul_zero])

/-- **An assembled letter operator keeps the labels.** -/
theorem letterBlocksOp_labels (x : Fin n) (s s' : Fin (pdim Φ σ x)) (h : letterBlocksOp Φ σ H x s s' ≠ 0) :
    coordLabels Φ σ x s = coordLabels Φ σ x s' := by
  obtain ⟨p, c, k, rfl, rfl, -⟩ := letterBlocksOp_ne_zero H h
  rw [coordLabels_totEquiv, coordLabels_totEquiv]

/-- **The blocks of an assembled letter operator read through the letter columns are its blocks.** -/
theorem colBlocks_letterBlocksOp : colBlocks Φ σ (letterBlocksOp Φ σ H) = H := by
  classical
  funext x a b
  ext i i'
  show ((letterCol Φ σ x a b)ᴴ * letterBlocksOp Φ σ H x * letterCol Φ σ x a b) i i' = _
  rw [letterCol_conj_apply, letterBlocksOp_apply_tot H x (a, b) i]
  simp [Finset.sum_ite_eq]

/-- `if` is invariant under equivalent conditions and equal branches. -/
theorem ite_congr' {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b c d : α}
    (hab : a = b) (hcd : c = d) : (if p then a else c) = (if q then b else d) := by
  subst hab hcd
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt h.mpr hp)]

/-- The row of an assembled letter operator whose block toggles the coordinates by `f` with weights `w`. -/
theorem letterBlocksOp_apply_tog (x : Fin n) (p : J₀ × J₀)
    (f : Φ.Idx (.letter (σ x)) p.1 p.2 → Φ.Idx (.letter (σ x)) p.1 p.2)
    (w : Φ.Idx (.letter (σ x)) p.1 p.2 → ℂ) (c : Φ.Idx (.letter (σ x)) p.1 p.2)
    (hH : ∀ k, H x p.1 p.2 c k = if k = f c then w c else 0) (s : Fin (pdim Φ σ x)) :
    letterBlocksOp Φ σ H x (totEquiv Φ σ x ⟨p, c⟩) s = if s = totEquiv Φ σ x ⟨p, f c⟩ then w c else 0 := by
  classical
  rw [letterBlocksOp_apply_tot]
  simp only [hH, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  split_ifs <;> simp

end Blocks

section TogKr

variable {J₀ : Type} {n : ℕ} (K : KronCoords n J₀) (live : ∀ x, Fin (K.dim x) → Prop) [∀ x, DecidablePred (live x)]
  (q : Fin n → Prop) [DecidablePred q] (tog : ∀ x, {t // live x t} → {t // live x t})
  (bit : ∀ x, {t // live x t} → Fin 2) (htog : ∀ x, q x → ∀ t, tog x (tog x t) = t)
  (hbit : ∀ x, q x → ∀ t, bit x (tog x t) = bit x t + 1)
  (htlab : ∀ x, q x → ∀ t, K.lab x (tog x t).1 = K.lab x t.1)

/-- Rotating `Fin m` adds one modulo `m`. -/
theorem val_finRotate_mod : ∀ {m : ℕ} (i : Fin m), (finRotate m i).val = (i.val + 1) % m
  | 0, i => i.elim0
  | k + 1, i => by
    rw [coe_finRotate]
    split_ifs with h
    · subst h
      simp
    · have : i.val < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun e => h (Fin.ext e))
      rw [Nat.mod_eq_of_lt (by omega)]

/-- `b = a + 1` in `Fin 2` iff `b.val = (a.val + 1) % 2`. -/
theorem fin2_val_succ_iff (a b : Fin 2) : b.val = (a.val + 1) % 2 ↔ b = a + 1 := by
  fin_cases a <;> fin_cases b <;> decide

include htog hbit in
/-- **The split of a toggle moves the matrix part with the toggle of the bit exactly at the toggle.** -/
theorem togLetterSplit_step_iff (x : Fin n) (u u' : {t // live x t}) :
    ((togLetterSplit K live q tog bit htog hbit x u).1 = (togLetterSplit K live q tog bit htog hbit x u').1 ∧
      finRotate _ (togLetterSplit K live q tog bit htog hbit x u).2 =
        (togLetterSplit K live q tog bit htog hbit x u').2)
      ↔ (q x ∧ u' = tog x u) ∨ (¬ q x ∧ u' = u) := by
  have hrep := togLetterSplit_rep K live q tog bit htog hbit
  have hb := togLetterSplit_bit K live q tog bit htog hbit
  have hm : ∀ v v' : {t // live x t}, (togLetterSplit K live q tog bit htog hbit x v).1 =
      (togLetterSplit K live q tog bit htog hbit x v').1 ↔
      (togLetterSplit K live q tog bit htog hbit x v).1.1 = (togLetterSplit K live q tog bit htog hbit x v').1.1 :=
    fun v v' => Subtype.ext_iff
  by_cases h : q x
  · have hμ : togMu q x = 2 := ite_eq_left h
    have hrot : finRotate _ (togLetterSplit K live q tog bit htog hbit x u).2 =
        (togLetterSplit K live q tog bit htog hbit x u').2 ↔ bit x u' = bit x u + 1 := by
      rw [Fin.ext_iff, val_finRotate_mod, hb x u, hb x u', ite_eq_left h, ite_eq_left h, hμ, eq_comm]
      exact fin2_val_succ_iff _ _
    rw [hm, hrot]
    simp only [h, true_and, not_true_eq_false, false_and, or_false]
    have hne : ∀ v : {t // live x t}, bit x v + 1 ≠ bit x v := fun v => by
      generalize bit x v = z
      fin_cases z <;> decide
    have bit_rep : ∀ v, bit x (togLetterSplit K live q tog bit htog hbit x v).1.1 = 0 := fun v =>
      (togLetterSplit K live q tog bit htog hbit x v).1.2 h
    constructor
    · rintro ⟨e, hbu⟩
      rcases hrep x u with h1 | ⟨-, h1⟩ <;> rcases hrep x u' with h2 | ⟨-, h2⟩
      · rw [h1, h2] at e
        subst e
        exact absurd hbu.symm (hne u)
      · rw [h1, h2] at e
        rw [e, htog x h]
      · rw [h1, h2] at e
        exact e.symm
      · rw [h1, h2] at e
        have e' : u = u' := by rw [← htog x h u, e, htog x h]
        subst e'
        exact absurd hbu.symm (hne u)
    · rintro rfl
      refine ⟨?_, hbit x h u⟩
      have b1 := bit_rep u
      have b2 := bit_rep (tog x u)
      rcases hrep x u with h1 | ⟨-, h1⟩ <;> rcases hrep x (tog x u) with h2 | ⟨-, h2⟩
      · rw [h1] at b1
        rw [h2, hbit x h, b1] at b2
        exact absurd b2 (by decide)
      · rw [h1, h2, htog x h]
      · rw [h1, h2]
      · rw [h1, hbit x h] at b1
        rw [h2, htog x h] at b2
        rw [b2] at b1
        exact absurd b1 (by decide)
  · have hrot : finRotate _ (togLetterSplit K live q tog bit htog hbit x u).2 =
        (togLetterSplit K live q tog bit htog hbit x u').2 := by
      rw [Fin.ext_iff, hb x u']
      have := ((finRotate _ (togLetterSplit K live q tog bit htog hbit x u).2)).isLt
      have h1 : togMu q x = 1 := ite_eq_right h
      rw [ite_eq_right h]
      omega
    rw [hm]
    simp only [hrot, and_true, h, false_and, false_or, not_false_eq_true, true_and]
    have e1 := (hrep x u).resolve_right fun hh => h hh.1
    have e2 := (hrep x u').resolve_right fun hh => h hh.1
    rw [e1, e2]
    exact eq_comm

set_option hygiene false in
local notation "CT" => qCoordsOfTog K live q tog bit htog hbit htlab

/-- **The Kronecker operator of a diagonal matrix part and the toggle of the bit on the bit coordinates of a toggle**:
the toggle of the live coordinates with the diagonal entry on a letter of type Q, the diagonal on the others. -/
theorem letterKr_tog_apply (D : ∀ x, Fin ((CT).dim₀ x) → ℂ) (x : Fin n)
    (t t' : Fin ((liveCoords K live).dim x)) :
    letterKr (CT).sp (fun x => diagonal (D x)) (togM (CT).μx) x t t' =
      if (q x ∧ liveEnum K live x t' = tog x (liveEnum K live x t)) ∨ (¬ q x ∧ t' = t) then
        D x ((CT).sp x t).1 else 0 := by
  classical
  have key := togLetterSplit_step_iff K live q tog bit htog hbit x (liveEnum K live x t) (liveEnum K live x t')
  have ht : (¬ q x ∧ liveEnum K live x t' = liveEnum K live x t) ↔ (¬ q x ∧ t' = t) :=
    and_congr_right fun _ => (liveEnum K live x).injective.eq_iff
  simp only [letterKr, submatrix_apply, kroneckerMap_apply, diagonal_apply, togM, Matrix.one_apply, id]
  show (if (Fintype.equivFin _ (togLetterSplit K live q tog bit htog hbit x (liveEnum K live x t)).1) =
      (Fintype.equivFin _ (togLetterSplit K live q tog bit htog hbit x (liveEnum K live x t')).1) then
        D x (Fintype.equivFin _ (togLetterSplit K live q tog bit htog hbit x (liveEnum K live x t)).1) else 0) *
      (if finRotate _ (togLetterSplit K live q tog bit htog hbit x (liveEnum K live x t)).2 =
        (togLetterSplit K live q tog bit htog hbit x (liveEnum K live x t')).2 then 1 else 0) = _
  simp only [EmbeddingLike.apply_eq_iff_eq]
  by_cases hc : (q x ∧ liveEnum K live x t' = tog x (liveEnum K live x t)) ∨ (¬ q x ∧ t' = t)
  · have hc' := key.mpr (hc.imp id ht.mpr)
    rw [ite_eq_left hc'.1, ite_eq_left hc'.2, ite_eq_left hc, mul_one]
    rfl
  · rw [ite_eq_right hc]
    by_cases h1 : (togLetterSplit K live q tog bit htog hbit x (liveEnum K live x t)).1 =
        (togLetterSplit K live q tog bit htog hbit x (liveEnum K live x t')).1
    · rw [ite_eq_left h1]
      rw [ite_eq_right fun h2 => hc ((key.mp ⟨h1, h2⟩).imp id ht.mp), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

end TogKr

/-- **The parity of the bit in bit coordinates is diagonal**, the sign of the bit. -/
theorem letterKr_par_apply {J₀ : Type} {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K) (x : Fin n)
    (t t' : Fin (K.dim x)) :
    parOp C x t t' = if t = t' then sgnOf (fin2 (C.sp x t).2.val) else 0 := by
  classical
  simp only [parOp, letterKr, parM, submatrix_apply, kroneckerMap_apply, diagonal_apply]
  by_cases h : t = t'
  · subst h
    simp
  · rw [ite_eq_right h]
    have hne : C.sp x t ≠ C.sp x t' := fun e => h ((C.sp x).injective e)
    by_cases h1 : (C.sp x t).1 = (C.sp x t').1
    · rw [ite_eq_left h1, ite_eq_right (fun h2 => hne (Prod.ext h1 h2)), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- The sign of `s` is `(-1) ^ s`. -/
theorem sgnOf_eq_neg_one_pow (s : Fin 2) : sgnOf s = (-1 : ℂ) ^ s.val := by
  fin_cases s <;> simp [sgnOf]

/-- `fin2 b.val = b`. -/
theorem fin2_val_eq (b : Fin 2) : fin2 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}


/-- **The generator carrying the sign of the sector on a letter**: the right one on the dual of the typed `X`, the left
one elsewhere. -/
def qRS (ρ : CompiledRoles T N W) (x : Fin T.letters) : Bool := decide (x = ρ.letter (.odd true))

omit [NeZero N] in
/-- The split side of an odd letter is its orientation. -/
theorem qRS_odd (b : Bool) : qRS ρ (ρ.letter (.odd b)) = b := by
  cases b
  · exact decide_eq_false fun h => by simpa using ρ.letter_injective h
  · exact decide_eq_true rfl

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)

open scoped Notation.PG

variable (ρ σ')

/-- **The letter operators of the odd generators in the gauge**: the left (`false`) and right (`true`) multiplications
`H` on the fibres of the letters, conjugated by the gauge and assembled in Kronecker coordinates. -/
def gaugeGens (H : Bool → ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (Q : Bool) : ∀ x : Fin T.letters, Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ :=
  letterBlocksOp PG (someL σ') fun x a b => V (someL σ' x) a b * H Q (someL σ' x) a b * (V (someL σ' x) a b)ᴴ

/-- **The letter operator of the grading in the gauge**: the grading `Hp` on the fibres of the letters, conjugated by
the gauge and assembled in Kronecker coordinates. -/
def gaugePar (Hp : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ) :
    ∀ x : Fin T.letters, Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ :=
  letterBlocksOp PG (someL σ') fun x a b => V (someL σ' x) a b * Hp (someL σ' x) a b * (V (someL σ' x) a b)ᴴ

variable (H : Bool → ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  (Hp : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)

/-- **The blocks of the letter operators of the generators read through the letter columns** are the generators
conjugated by the unitaries of the gauge (the hypothesis `hcolG` of the port laws of type Q of the fibre family). -/
theorem colBlocks_gaugeGens (Q : Bool) (x : Fin T.letters) (a b : J₀) :
    colBlocks PG (someL σ') (hQ.gaugeGens ρ σ' H Q) x a b =
      (FibreGauge.ofLetters R V hQ.unitary).U (.letter (someL σ' x)) a b * H Q (someL σ' x) a b *
        ((FibreGauge.ofLetters R V hQ.unitary).U (.letter (someL σ' x)) a b)ᴴ := by
  rw [gaugeGens, colBlocks_letterBlocksOp]
  rfl

/-- The letter operators of the generators in the gauge keep the labels. -/
theorem gaugeGens_labels (Q : Bool) (x : Fin T.letters) (s s' : Fin (pdim PG (someL σ') x))
    (h : hQ.gaugeGens ρ σ' H Q x s s' ≠ 0) : coordLabels PG (someL σ') x s = coordLabels PG (someL σ') x s' :=
  letterBlocksOp_labels _ x s s' h

variable {ρ σ'}

include hQ in
/-- **The odd generator on `A` in the gauge toggles to the partner.** -/
theorem leftQA_apply (l m : J₀) (c' c : R.Idx (.letter LA) l m) :
    (V LA l m * lA l m * (V LA l m)ᴴ) c' c = if c = hQ.togA hlA2 l m c' then 1 else 0 := by
  rw [hQ.leftQA l m, of_apply]
  refine if_congr ⟨fun ⟨hf, hm, hr, hc⟩ => ?_, fun e => ?_⟩ rfl rfl
  · obtain ⟨f1, m1, r1, c1⟩ := hQ.togA_spec hlA2 l m c'
    refine hQ.injA l m _ _ (hf.symm.trans f1.symm) ?_ (hr.symm.trans r1.symm) (hc.symm.trans c1.symm)
    rw [m1, hm, fin2_add_one_add_one]
  · subst e
    obtain ⟨f1, m1, r1, c1⟩ := hQ.togA_spec hlA2 l m c'
    exact ⟨f1.symm, by rw [m1, fin2_add_one_add_one], r1.symm, c1.symm⟩

include hQ in
/-- **An odd generator on the typed `X` or its dual in the gauge toggles a live coordinate to its partner** with a
weight kept by the toggle of the multiplicity numbers. -/
theorem togX_apply (w : Fin K → ℂ) (hw : ∀ k, w (Mq.tog k) = w k) (b : Bool) (l m : J₀)
    (c' c : R.Idx (.letter (letterX ρ σ' b)) l m) (hc' : liveX b l m c' = true) :
    (if liveX b l m c = true ∧ liveX b l m c' = true ∧ blkX b l m c' = blkX b l m c ∧ rowX b l m c' = rowX b l m c ∧
      colX b l m c' = colX b l m c ∧ multX b l m c' = Mq.tog (multX b l m c) then w (multX b l m c) else 0) =
      if c = hQ.togX hlX2 b l m c' then w (multX b l m c') else 0 := by
  obtain ⟨l1, b1, r1, c1, m1⟩ := hQ.togX_spec hlX2 b l m c' hc'
  by_cases h : c = hQ.togX hlX2 b l m c'
  · subst h
    rw [ite_eq_left ⟨l1, hc', b1.symm, r1.symm, c1.symm, by rw [m1, Mq.tog_tog]⟩, ite_eq_left rfl, m1, hw]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨-, -, hb, hr, hcl, hm⟩
    refine h (hQ.injX b l m _ _ (hb.symm.trans b1.symm) (hr.symm.trans r1.symm) (hcl.symm.trans c1.symm) ?_)
    rw [m1, hm, Mq.tog_tog]

omit [NeZero N] in
/-- The sign is invariant under toggling. -/
theorem qSign_tog (right b : Bool) (k : Fin K) : qSign Mq right b (Mq.tog k) = qSign Mq right b k := by
  unfold qSign
  rw [Mq.sec_tog]

section Live

variable (hσ : Function.Injective σ')
  (hHA : ∀ Q l m, H Q LA l m = lA l m)
  (hHX : ∀ b l m, H false (letterX ρ σ' b) l m = lX b l m ∧ H true (letterX ρ σ' b) l m = rX b l m)
  (hHo : ∀ Q y, ¬ IsQY (ρ := ρ) (σ' := σ') y → ∀ l m, H Q y l m = 1)
  (hpA : ∀ l m, Hp LA l m = GrA l m) (hpX : ∀ b l m, Hp (letterX ρ σ' b) l m = GrX b l m)
  (hpo : ∀ y, ¬ IsQY (ρ := ρ) (σ' := σ') y → ∀ l m, Hp y l m = 1)

include hQ hHX in
/-- The generators on the typed `X` or its dual in the gauge. -/
theorem gaugeX_eq (Q b : Bool) (l m : J₀) :
    V (letterX ρ σ' b) l m * H Q (letterX ρ σ' b) l m * (V (letterX ρ σ' b) l m)ᴴ = Matrix.of fun c' c =>
      if liveX b l m c = true ∧ liveX b l m c' = true ∧ blkX b l m c' = blkX b l m c ∧ rowX b l m c' = rowX b l m c ∧
        colX b l m c' = colX b l m c ∧ multX b l m c' = Mq.tog (multX b l m c)
      then qSign Mq Q b (multX b l m c) else 0 := by
  cases Q
  · rw [(hHX b l m).1]
    exact hQ.leftQX b l m
  · rw [(hHX b l m).2]
    exact hQ.rightQX b l m

omit [NeZero N] in
/-- Decoding the total coordinate of a fibre index recovers the index. -/
theorem dec_tot (x : Fin T.letters) (p : J₀ × J₀) (c : R.Idx (.letter (someL σ' x)) p.1 p.2) :
    (totEquiv P.fibre (someL σ') x).symm (totEquiv PG (someL σ') x ⟨p, c⟩) = ⟨p, c⟩ :=
  (totEquiv P.fibre (someL σ') x).symm_apply_apply ⟨p, c⟩

/-- The total coordinate of a fibre index is live iff the index is live for its letter. -/
theorem liveKG_tot (x : Fin T.letters) (p : J₀ × J₀) (c : R.Idx (.letter (someL σ' x)) p.1 p.2) :
    hQ.LiveKG ρ σ' x (totEquiv PG (someL σ') x ⟨p, c⟩) ↔ liveY σ' (liveX := liveX) (someL σ' x) p.1 p.2 c = true := by
  unfold LiveKG LiveK decK
  rw [dec_tot hQ]

omit [NeZero N] in
/-- The bit of a total coordinate at a pair of labels. -/
theorem bitK_tot_pair (x : Fin T.letters) (p : J₀ × J₀) (c : R.Idx (.letter (someL σ' x)) p.1 p.2) :
    bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) x (totEquiv PG (someL σ') x ⟨p, c⟩) =
      bitY σ' (multA := multA) (multX := multX) (Mq := Mq) (someL σ' x) p.1 p.2 c := by
  unfold bitK decK
  rw [dec_tot hQ]

/-- The toggle of a total coordinate. -/
theorem togK_tot (x : Fin T.letters) (e : {t // LiveK (P := P) (liveX := liveX) x t}) (p : J₀ × J₀)
    (c : R.Idx (.letter (someL σ' x)) p.1 p.2) (he : e.1 = totEquiv PG (someL σ') x ⟨p, c⟩) :
    (hQ.togK hlA2 hlX2 hσ x e).1 = totEquiv PG (someL σ') x ⟨p, hQ.togY σ' hlA2 hlX2 (someL σ' x) p.1 p.2 c⟩ := by
  show totEquiv P.fibre (someL σ') x (hQ.togT hlA2 hlX2 x ((totEquiv P.fibre (someL σ') x).symm e.1)) = _
  rw [he, dec_tot hQ]
  rfl

include hσ in
omit [NeZero N] in
/-- Letters that are not odd are live everywhere. -/
theorem liveY_of_not_X (x : Fin T.letters) (hX : ¬ ∃ b, x = ρ.letter (.odd b)) (l m : J₀)
    (c : R.Idx (.letter (someL σ' x)) l m) : liveY σ' (liveX := liveX) (someL σ' x) l m c = true := by
  by_cases hA : someL σ' x = LA
  · obtain rfl : x = ρ.letter .even := hσ (Option.some.inj hA)
    simp only [liveY, mergeAX_A]
  · have hT : someL σ' x ≠ letterX ρ σ' true := fun h => hX ⟨true, hσ (Option.some.inj h)⟩
    have hF : someL σ' x ≠ letterX ρ σ' false := fun h => hX ⟨false, hσ (Option.some.inj h)⟩
    simp only [liveY, mergeAX, dite_eq_right hA, dite_eq_right hT, dite_eq_right hF]

omit [NeZero N] in
/-- Letters other than the strand and the odd letters are not of type Y. -/
theorem not_isQY (x : Fin T.letters) (hA : x ≠ ρ.letter .even) (hX : ¬ ∃ b, x = ρ.letter (.odd b))
    (hσ : Function.Injective σ') : ¬ IsQY (ρ := ρ) (σ' := σ') (someL σ' x) := by
  rintro (h | h | h)
  · exact hA (hσ (Option.some.inj h))
  · exact hX ⟨true, hσ (Option.some.inj h)⟩
  · exact hX ⟨false, hσ (Option.some.inj h)⟩

include hQ hpA hpX hpo hσ in
/-- **The grading in the gauge is diagonal.** -/
theorem gaugePar_diag (x : Fin T.letters) (p : J₀ × J₀) (c k : R.Idx (.letter (someL σ' x)) p.1 p.2)
    (h : (V (someL σ' x) p.1 p.2 * Hp (someL σ' x) p.1 p.2 * (V (someL σ' x) p.1 p.2)ᴴ) c k ≠ 0) : c = k := by
  by_contra hne
  apply h
  by_cases hA : x = ρ.letter .even
  · subst hA
    rw [hpA, hQ.parA, diagonal_apply_ne _ hne]
  by_cases hX : ∃ b, x = ρ.letter (.odd b)
  · obtain ⟨b, rfl⟩ := hX
    rw [hpX, hQ.parX, diagonal_apply_ne _ hne]
  · rw [hpo _ (not_isQY x hA hX hσ), Matrix.mul_one, (hQ.unitary _ _ _).2, Matrix.one_apply_ne hne]

open scoped Notation.K₀_CQ

open Classical in
/-- **The sector of the matrix part of a live coordinate of the typed `X` or its dual** is the sector of its
multiplicity number. -/
theorem qSecQ_sp (b : Bool) (t : Fin ((liveCoords K₀ (hQ.LiveKG ρ σ')).dim (ρ.letter (.odd b)))) (p : J₀ × J₀)
    (c : R.Idx (.letter (letterX ρ σ' b)) p.1 p.2)
    (hval : (liveEnum K₀ (hQ.LiveKG ρ σ') (ρ.letter (.odd b)) t).1 = totEquiv PG (someL σ') _ ⟨p, c⟩)
    (hcl : liveX b p.1 p.2 c = true) :
    hQ.qSecQ ρ σ' hlA2 hlX2 hσ (ρ.letter (.odd b)) ((CQ).sp _ t).1 = Mq.sec (multX b p.1 p.2 c) := by
  unfold qSecQ
  erw [togRep_sp]
  rcases togLetterSplit_rep K₀ (hQ.LiveKG ρ σ') (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
      (fun x t => bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) x t.1)
      (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t)
      (ρ.letter (.odd b)) (liveEnum K₀ (hQ.LiveKG ρ σ') _ t) with h | ⟨-, h⟩ <;> rw [h]
  · show secY ρ σ' (someL σ' (ρ.letter (.odd b))) _ _
      ((totEquiv P.fibre (someL σ') _).symm (liveEnum K₀ (hQ.LiveKG ρ σ') _ t).1).2 = _
    rw [hval, dec_tot hQ]
    simp only [secY, mergeAX_X ρ σ' _ _ _ hσ]
  · rw [togK_tot hQ hlA2 hlX2 hσ _ _ p c hval, dec_tot hQ]
    simp only [secY, togY, mergeAX_X ρ σ' _ _ _ hσ, mergeEnd_X ρ σ' _ _ hσ]
    rw [(hQ.togX_spec hlX2 b p.1 p.2 c hcl).2.2.2.2, Mq.sec_tog]

include hpA hpX hpo in
open Classical in
/-- **The grading in the gauge restricts on the live coordinates to the parity of the bit coordinates.** -/
theorem gaugePar_live (x : Fin T.letters) (t t' : Fin ((liveCoords K₀ (hQ.LiveKG ρ σ')).dim x)) :
    hQ.gaugePar ρ σ' Hp x (liveEnum K₀ (hQ.LiveKG ρ σ') x t).1 (liveEnum K₀ (hQ.LiveKG ρ σ') x t').1 =
      parOp (CQ) x t t' := by
  rw [letterKr_par_apply]
  obtain ⟨⟨p, c⟩, hpc⟩ := (totEquiv PG (someL σ') x).surjective (liveEnum K₀ (hQ.LiveKG ρ σ') x t).1
  have hval := hpc.symm
  have hb := togSp_snd (Φ := PG) (live := hQ.LiveKG ρ σ') (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
    (fun x t => bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) x t.1)
    (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t)
    (fun x _ t => hQ.lab_togK hlA2 hlX2 hσ x t) x t
  have hcond : (liveEnum K₀ (hQ.LiveKG ρ σ') x t').1 = totEquiv PG (someL σ') x ⟨p, id c⟩ ↔ t = t' := by
    rw [show totEquiv PG (someL σ') x ⟨p, id c⟩ = (liveEnum K₀ (hQ.LiveKG ρ σ') x t).1 from hpc, ← Subtype.ext_iff,
      (liveEnum K₀ (hQ.LiveKG ρ σ') x).injective.eq_iff]
    exact eq_comm
  have hbit : (bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) x
      (liveEnum K₀ (hQ.LiveKG ρ σ') x t).1) =
        bitY σ' (multA := multA) (multX := multX) (Mq := Mq) (someL σ' x) p.1 p.2 c := by
    rw [hval]
    exact hQ.bitK_tot_pair x p c
  rw [hval]
  by_cases hA : x = ρ.letter .even
  · subst hA
    rw [gaugePar, letterBlocksOp_apply_tog _ _ p id (fun c => (-1 : ℂ) ^ (multA p.1 p.2 c).val) c (fun k => by
      show (V LA p.1 p.2 * Hp LA p.1 p.2 * (V LA p.1 p.2)ᴴ) c k = _
      rw [hpA, hQ.parA, diagonal_apply]
      exact ite_congr' eq_comm rfl rfl)]
    refine ite_congr' hcond ?_ rfl
    have hq : qK (ρ := ρ) (σ' := σ') (ρ.letter .even) := (isQY_letter_iff hσ .even).mpr (Or.inl rfl)
    have hv : ((CQ).sp (ρ.letter .even) t).2.val = (multA p.1 p.2 c).val := by
      rw [hb, ite_eq_left hq]
      show (bitK _ (liveEnum K₀ (hQ.LiveKG ρ σ') (ρ.letter .even) t).1).val = _
      refine (congrArg Fin.val hbit).trans ?_
      simp only [bitY, mergeAX_A]
    rw [hv, fin2_val_eq, sgnOf_eq_neg_one_pow]
  by_cases hX : ∃ b, x = ρ.letter (.odd b)
  · obtain ⟨b, rfl⟩ := hX
    rw [gaugePar, letterBlocksOp_apply_tog _ _ p id (fun c => (-1 : ℂ) ^ (Mq.bit (multX b p.1 p.2 c)).val) c
      (fun k => by
      show (V (letterX ρ σ' b) p.1 p.2 * Hp (letterX ρ σ' b) p.1 p.2 * (V (letterX ρ σ' b) p.1 p.2)ᴴ) c k = _
      rw [hpX, hQ.parX, diagonal_apply]
      exact ite_congr' eq_comm rfl rfl)]
    refine ite_congr' hcond ?_ rfl
    have hq : qK (ρ := ρ) (σ' := σ') (ρ.letter (.odd b)) :=
      (isQY_letter_iff hσ (.odd b)).mpr (by cases b <;> simp)
    have hv : ((CQ).sp (ρ.letter (.odd b)) t).2.val = (Mq.bit (multX b p.1 p.2 c)).val := by
      rw [hb, ite_eq_left hq]
      show (bitK _ (liveEnum K₀ (hQ.LiveKG ρ σ') (ρ.letter (.odd b)) t).1).val = _
      refine (congrArg Fin.val hbit).trans ?_
      simp only [bitY, mergeAX_X ρ σ' _ _ _ hσ]
    rw [hv, fin2_val_eq, sgnOf_eq_neg_one_pow]
  · have hnq := not_isQY x hA hX hσ
    rw [gaugePar, letterBlocksOp_apply_tog _ _ p id (fun _ => 1) c (fun k => by
      show (V (someL σ' x) p.1 p.2 * Hp (someL σ' x) p.1 p.2 * (V (someL σ' x) p.1 p.2)ᴴ) c k = _
      rw [hpo _ hnq, Matrix.mul_one, (hQ.unitary _ _ _).2, Matrix.one_apply]
      exact ite_congr' eq_comm rfl rfl)]
    refine ite_congr' hcond ?_ rfl
    rw [hb, ite_eq_right (show ¬ qK (ρ := ρ) (σ' := σ') x from hnq)]
    simp [fin2, sgnOf]

end Live

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
