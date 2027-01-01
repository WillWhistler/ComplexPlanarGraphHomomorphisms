module

public import SymPlGH.Evaluation.Odd.Fine.StrandCopy
public import SymPlGH.Evaluation.Odd.Fine.CodeFamily
public import SymPlGH.Evaluation.Frames.SlotResolutionPassage
public import SymPlGH.Evaluation.Odd.Opened.Cable
public import SymPlGH.Evaluation.Odd.Fine.GradedMatrix

/-!
# The compressed passage of the reference through a fine strand carries the strand COPY

Lemma 15.16, Lemma 13.19.

* `CarrierMagic P`: the column law of the adjoint of a passage `P` through a carrier, in entries:
  `∑_v P_(v u)[x, a] P_(w v)[x, c] = [a = c] P_(w u)[x, a]`; it is the column law of `Pᴴ`
  (`columnProduct_adjoint_iff`).
* `carrierMagic_cablePass`: the cable of passages with this law has it.
* `compPass_columnProduct`: on a slot resolution, the adjoint of the compressed passage of the frame
  through a carrier whose passages have the law has the column law, so it carries the coordinate
  coproduct of the carrier (`compPass_copyNatural`).
* `FineCodeData.strandCarrier_copyNatural`: for the strand carriers of the fine code family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

/-- The column law of the adjoint of a passage through a carrier, in entries. -/
def CarrierMagic {X C : Type} [Fintype X] [DecidableEq X] [Fintype C]
    (P : Matrix (X × C) (C × X) ℂ) : Prop :=
  ∀ u w x a c, ∑ v, passageBlock P v u x a * passageBlock P w v x c =
    if a = c then passageBlock P w u x a else 0

/-- The adjoint of a passage is a column product exactly when the passage is a magic carrier. -/
theorem columnProduct_adjoint_iff {X C : Type} [Fintype X] [DecidableEq X] [Fintype C]
    [DecidableEq C] (P : Matrix (X × C) (C × X) ℂ) : ColumnProduct Pᴴ ↔ CarrierMagic P := by
  have blk (a x : X) (u w : C) : passageBlock Pᴴ a x u w = star (passageBlock P w u x a) := by
    simp [passageBlock, conjTranspose_apply]
  constructor
  · intro h u w x a c
    have e := congrFun (congrFun (h x a c) u) w
    simp only [Matrix.mul_apply, blk] at e
    have e' := congrArg star e
    simp only [star_sum, star_mul', star_star] at e'
    rw [e']
    split_ifs <;> simp [blk]
  · intro h x a c
    ext u w
    simp only [Matrix.mul_apply, blk]
    have e := congrArg star (h u w x a c)
    simp only [star_sum, star_mul'] at e
    rw [e]
    split_ifs <;> simp [blk]

/-- A sum over dependent tuples splits off the first coordinate. -/
theorem sum_cons_split {k : ℕ} {C : Fin (k + 1) → Type} [∀ i, Fintype (C i)] (f : (∀ i, C i) → ℂ) :
    ∑ v, f v = ∑ v₀, ∑ v' : (∀ i : Fin k, C i.succ), f (Fin.cons v₀ v') := by
  rw [← (Fin.consEquiv C).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **The cable of passages with the carrier column law has it.** -/
theorem carrierMagic_cablePass {X : Type} [Fintype X] [DecidableEq X] :
    ∀ {k : ℕ} {C : Fin k → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
      (P : ∀ i, Matrix (X × C i) (C i × X) ℂ), (∀ i, CarrierMagic (P i)) →
      CarrierMagic (cablePass P)
  | 0, C, _, _, P, _ => by
    intro u w x a c
    have one : ∀ a c : ∀ i : Fin 0, C i, cableBlocks P a c = 1 := fun _ _ => by simp [cableBlocks]
    simp only [passageBlock_cablePass, one, Matrix.one_apply]
    rw [Fintype.sum_unique]
    by_cases hxa : x = a <;> by_cases hac : a = c <;> simp_all
  | k + 1, C, _, _, P, hP => by
    intro u w x a c
    have ih := carrierMagic_cablePass (fun i => P i.succ) (fun i => hP i.succ)
    simp only [passageBlock_cablePass, cableBlocks_succ, Matrix.mul_apply]
    rw [sum_cons_split]
    simp only [Fin.cons_zero, Fin.cons_succ]
    set Q := fun (v : ∀ i : Fin k, C i.succ) (u : ∀ i : Fin k, C i.succ) =>
      cableBlocks (fun i => P i.succ) v u
    have ih' : ∀ (u' w' : ∀ i : Fin k, C i.succ) (m a c : X), ∑ v', Q v' u' m a * Q w' v' m c =
        if a = c then Q w' u' m a else 0 := fun u' w' m a c => by
      have := ih u' w' m a c
      simpa only [passageBlock_cablePass] using this
    have h0 : ∀ m m' : X, ∑ v₀, passageBlock (P 0) v₀ (u 0) x m * passageBlock (P 0) (w 0) v₀ x m' =
        if m = m' then passageBlock (P 0) (w 0) (u 0) x m else 0 := fun m m' => hP 0 _ _ x m m'
    calc ∑ v₀, ∑ v', (∑ m, passageBlock (P 0) v₀ (u 0) x m * Q v' (fun i => u i.succ) m a) *
          (∑ m', passageBlock (P 0) (w 0) v₀ x m' * Q (fun i => w i.succ) v' m' c)
        = ∑ m, ∑ m', (∑ v₀, passageBlock (P 0) v₀ (u 0) x m * passageBlock (P 0) (w 0) v₀ x m') *
            (∑ v', Q v' (fun i => u i.succ) m a * Q (fun i => w i.succ) v' m' c) := by
          have e1 : ∀ v₀ v', (∑ m, passageBlock (P 0) v₀ (u 0) x m * Q v' (fun i => u i.succ) m a) *
              (∑ m', passageBlock (P 0) (w 0) v₀ x m' * Q (fun i => w i.succ) v' m' c) =
              ∑ m, ∑ m', passageBlock (P 0) v₀ (u 0) x m * passageBlock (P 0) (w 0) v₀ x m' *
                (Q v' (fun i => u i.succ) m a * Q (fun i => w i.succ) v' m' c) := by
            intro v₀ v'
            rw [Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          simp only [e1]
          rw [sum_four_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
          rw [Finset.sum_mul_sum]
      _ = ∑ m, passageBlock (P 0) (w 0) (u 0) x m *
            (∑ v', Q v' (fun i => u i.succ) m a * Q (fun i => w i.succ) v' m c) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_eq_single m]
          · rw [h0, ite_eq_left rfl]
          · intro m' _ hm'; rw [h0, ite_eq_right (Ne.symm hm'), zero_mul]
          · intro hh; exact absurd (Finset.mem_univ m) hh
      _ = _ := by
          simp only [ih']
          by_cases hac : a = c
          · simp only [hac, ite_true]
            rfl
          · simp [hac]

section Frame

open SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The adjoint of the compressed passage has the column law** when every code passage through
the carrier has the carrier column law. -/
theorem compPass_columnProduct (hP : ∀ t, CarrierMagic (P.pass t)) :
    ColumnProduct (F.compPass P sort R.ι)ᴴ := by
  have cable : ColumnProduct (F.framePassage P sort)ᴴ :=
    (columnProduct_adjoint_iff _).mpr (carrierMagic_cablePass _ fun i => hP (sort i))
  have keep : ∀ a x, passageBlock (F.framePassage P sort)ᴴ a x * (R.ι * R.ιᴴ) =
      (R.ι * R.ιᴴ) * passageBlock (F.framePassage P sort)ᴴ a x := by
    refine block_comm_of_carried _ _ ?_
    have h := congrArg conjTranspose (R.comm P)
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_conjTranspose] at h
    exact h.symm
  have eq : (F.compPass P sort R.ι)ᴴ =
      restrictBetweenCurrentCharts R.ι R.ι (F.framePassage P sort)ᴴ := by
    unfold CodeFamily.compPass restrictBetweenCurrentCharts
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
      conjTranspose_one, conjTranspose_conjTranspose]
  rw [eq]
  exact columnProduct_restrict R.ι R.iso _ cable keep

/-- **The compressed passage carries the coordinate coproduct of the carrier.** -/
theorem compPass_copyNatural (hP : ∀ t, CarrierMagic (P.pass t)) :
    MatrixPassNatural (F.compPass P sort R.ι)ᴴ
      (successiveCablePassage (F.compPass P sort R.ι)ᴴ (F.compPass P sort R.ι)ᴴ)
      (coordinateCopy (C := Y)) :=
  copyNatural_of_columnProduct _ (compPass_columnProduct R P hP)

end Frame

open SymPlGH.TwoSorted MarkedRectangularOperator

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- The column law of the passage of a fine strand through a fine code (the core of
`strandCopyNatural`). -/
theorem strandPass_columnProduct (p c : Bool) : ColumnProduct (d.strandPass p c) := by
  set E := d.F.exchange p c
  have rowUnit : ∀ k, ∑ i, passageBlock E.exchange k i = 1 := by
    intro k
    ext y z
    have h := E.units.first y k z
    simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply]
    rw [h]
  have colX : ColumnProduct E.exchange :=
    (checkerboardBlockProjections_of_copyNatural E.exchange E.iso E.coiso E.copyLeft rowUnit).columnProduct
  have colS := columnProduct_successiveCarrierPassage E.exchange E.exchange colX colX
  have keep := block_comm_of_carried _ _ (d.strand_transport p c)
  have eq : d.strandPass p c = restrictBetweenCurrentCharts (d.B c) (d.B c)
      (successiveCarrierPassage (d.exch p c) (d.exch p c)) := by
    unfold strandPass
    rw [mixedProbePassage_eq_carrierPassage E]
  rw [eq]
  exact columnProduct_restrict (d.B c) (d.B_isometry c) _ colS keep

/-- The code passages through a fine strand have the carrier column law. -/
theorem strandCarrier_magic (p t : Bool) : CarrierMagic ((d.strandCarrier p).pass t) := by
  have h := (columnProduct_adjoint_iff (d.pass t p)).mp
  apply h
  show ColumnProduct (d.strandPass p t)ᴴᴴ
  rw [conjTranspose_conjTranspose]
  exact d.strandPass_columnProduct p t

/-- **Lemma 15.16 on the fine opening: the compressed passage of the reference through a fine strand
carries the COPY of the strand.** -/
theorem strandCarrier_copyNatural {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
    (R : d.codeFamily.SlotResolution sort k) (p : Bool) :
    MatrixPassNatural (d.codeFamily.compPass (d.strandCarrier p) sort R.ι)ᴴ
      (successiveCablePassage (d.codeFamily.compPass (d.strandCarrier p) sort R.ι)ᴴ
        (d.codeFamily.compPass (d.strandCarrier p) sort R.ι)ᴴ)
      (coordinateCopy (C := FineProbeLabel S T p)) :=
  compPass_copyNatural R (d.strandCarrier p) (d.strandCarrier_magic p)

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
