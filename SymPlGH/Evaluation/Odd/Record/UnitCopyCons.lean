module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLaws
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairRegroup
public import SymPlGH.Evaluation.Odd.Record.MergeCoordLeft
public import SymPlGH.Evaluation.Odd.Structure.OuterStepSpectators
public import SymPlGH.Evaluation.Odd.Fine.OpenedColumnMerge

/-!
# The unit copies of the regrouped codes at position pairs (Section 15)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker


namespace FrameChain

section UnitCopy

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **The unit of the old reference beside the regrouped isometries of the codes `ts`.** -/
def unitPresentList (ts : List τ) :
    Matrix ((Fin O.k × (Fin ts.length → F.X false × F.X true)) × Fine.wordTy Yl (regroupWord lw ts)) (G.word ts) ℂ :=
  Fine.unitPairsBeside O.res.unitCol (regroupMat Pcar I lw eI ts * listEmb emb ts)

/-- **The unit copy of the codes `ts` at the position pairs `xs`**: the merge of the pairs into the old slots after
the unit of the old reference beside the regrouped isometries of the codes. -/
def unitCopy (ts : List τ) (xs : Fin ts.length → PositionPair F O) :
    Matrix (Fin O.k × Fine.wordTy Yl (regroupWord lw ts)) (G.word ts) ℂ :=
  ((mergeCoordOn F O ts.length xs)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (regroupWord lw ts))
    (Fine.wordTy Yl (regroupWord lw ts)) ℂ)) * unitPresentList F G O Pcar emb lw eI ts

/-- **The unit copy of one code at the position pair `x`.** -/
def unitCopyOne (t : τ) (x : PositionPair F O) : Matrix (Fin O.k × Fine.wordTy Yl (lw t)) (G.code t).H ℂ :=
  ((stepOne F O x)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (lw t)) (Fine.wordTy Yl (lw t)) ℂ)) *
    Fine.unitPairsBeside O.res.unitCol (ofEquiv (eI t) * emb t)

/-- The entries of the one-position unit copy are the unit times the embedded inclusion. -/
theorem unitCopyOne_apply (t : τ) (x : PositionPair F O) (b : Fin O.k) (w : Fine.wordTy Yl (lw t))
    (h : (G.code t).H) :
    unitCopyOne F G O emb lw eI t x (b, w) h =
      ∑ a, ∑ f₀, star (stepOne F O x (a, f₀) b) * (O.res.unitCol a () * (ofEquiv (eI t) * emb t) (f₀, w) h) := by
  unfold unitCopyOne
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fine.unitPairsBeside, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The step merge of the first code at its pair**, the later pairs passed back through its cell word. -/
theorem stepCoord_unitPresentList (t : τ) (ts : List τ) (x : PositionPair F O) :
    ((stepCoord F O ts.length x)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (regroupWord lw (t :: ts)))
        (Fine.wordTy Yl (regroupWord lw (t :: ts))) ℂ)) * unitPresentList F G O Pcar emb lw eI (t :: ts) =
      Fine.pairsBackIn (slotPairsPass (Fine.wordCar Pcar (lw t)) ts.length) (unitCopyOne F G O emb lw eI t x)
        (regroupMat Pcar I lw eI ts * listEmb emb ts) := by
  ext ⟨⟨b, g⟩, x'⟩ ⟨h₁, h₂⟩
  obtain ⟨w₁, w'⟩ := x'
  have hstep : ∀ (a : Fin O.k) (X : (Fin (ts.length + 1) → F.X false × F.X true) → ℂ),
      ∑ f, star (stepCoord F O ts.length x (a, f) (b, g)) * X f =
        ∑ f₀, star (stepOne F O x (a, f₀) b) * X (Fin.cons f₀ g) := by
    intro a X
    rw [← (Fin.consEquiv fun _ : Fin (ts.length + 1) => F.X false × F.X true).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f₀ _ => ?_
    change ∑ g', star (stepCoord F O ts.length x (a, Fin.cons f₀ g') (b, g)) * X (Fin.cons f₀ g') = _
    simp only [stepCoord_apply_spectators, Fin.cons_zero, Fin.tail_cons, apply_ite star, star_zero, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp
  have hR := regroupList_cons_apply F G Pcar emb lw eI t ts
  simp only [pairsCons, regWordCons, wordHeadEquiv, Equiv.refl_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq]
    at hR
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, unitPresentList, Fine.unitPairsBeside,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_congr rfl fun a _ => hstep a (fun f => O.res.unitCol a () *
    (regroupMat Pcar I lw eI (t :: ts) * listEmb emb (t :: ts)) (f, (w₁, w')) (h₁, h₂))]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f₀ _ =>
    congrArg (fun z => star (stepOne F O x (a, f₀) b) * (O.res.unitCol a () * z))
      (hR (Fin.cons f₀ g) w₁ w' h₁ h₂)) ?_
  simp only [Fine.pairsBackIn, Matrix.of_apply, unitCopyOne_apply, Matrix.conjTranspose_apply, Fin.cons_zero,
    Fin.tail_cons]
  set sO := fun a f₀ => star (stepOne F O x (a, f₀) b) * O.res.unitCol a ()
  set B := fun f₀ w => (ofEquiv (eI t) * emb t) (f₀, w) h₁
  set Sp := fun w p => star (slotPairsPass (Fine.wordCar Pcar (lw t)) ts.length (w, p) (g, w₁))
  set R := fun p => (regroupMat Pcar I lw eI ts * listEmb emb ts) (p, w') h₂
  calc ∑ a, ∑ f₀, star (stepOne F O x (a, f₀) b) * (O.res.unitCol a () * ∑ w, ∑ p, Sp w p * (B f₀ w * R p))
      = ∑ a, ∑ f₀, ∑ w, ∑ p, sO a f₀ * Sp w p * B f₀ w * R p := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f₀ _ => ?_
        simp only [Finset.mul_sum, sO]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun p _ => ?_
        ring
    _ = ∑ a, ∑ w, ∑ f₀, ∑ p, sO a f₀ * Sp w p * B f₀ w * R p :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ w, ∑ p, ∑ f₀, sO a f₀ * Sp w p * B f₀ w * R p :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = ∑ w, ∑ a, ∑ p, ∑ f₀, sO a f₀ * Sp w p * B f₀ w * R p := Finset.sum_comm
    _ = ∑ w, ∑ p, ∑ a, ∑ f₀, sO a f₀ * Sp w p * B f₀ w * R p :=
        Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = ∑ w, ∑ p, Sp w p * (∑ a, ∑ f₀, star (stepOne F O x (a, f₀) b) * (O.res.unitCol a () * B f₀ w)) * R p := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun p _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul, sO]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f₀ _ => ?_
        ring

include M in
/-- **The unit copy of a list with a first code** (Section 15): the tensor product over the old reference
of the unit copy of the first code at its pair with the unit copy of the later codes, through the passage of the old
regular frame through the cell word of the first code. -/
theorem unitCopy_cons (t : τ) (ts : List τ) (xs : Fin (ts.length + 1) → PositionPair F O) :
    unitCopy F G O Pcar emb lw eI (t :: ts) xs =
      Fine.tensK (F.compMulOf O.sort O.res.ι) (F.compPass (Fine.wordCar Pcar (lw t)) O.sort O.res.ι)
        (unitCopyOne F G O emb lw eI t (xs 0)) (unitCopy F G O Pcar emb lw eI ts (fun j => xs j.succ)) := by
  have hnat := adjoinedPass_merge F O (Fine.wordCar Pcar (lw t)) ts.length (fun j => xs j.succ)
  have hiso := (adjoinedPass_unitary F O (Fine.wordCar Pcar (lw t)) ts.length).1
  rw [adjoinedPass_eq_successive] at hnat hiso
  have hS := (slotPairsPass_unitary (Fine.wordCar Pcar (lw t)) ts.length).2
  have hm := Fine.mergeAdj_pairsBackIn O.res.specialDaggerFrobenius
    (F.compPass (Fine.wordCar Pcar (lw t)) O.sort O.res.ι) (slotPairsPass (Fine.wordCar Pcar (lw t)) ts.length)
    hnat hiso hS (mergeCoordOn_adjoint_leftAction F G M O ts.length (fun j => xs j.succ))
    (unitCopyOne F G O emb lw eI t (xs 0)) (regroupMat Pcar I lw eI ts * listEmb emb ts)
  have hk : ∀ {A B C : Type} [Fintype B] (X : Matrix A B ℂ) (Y : Matrix B C ℂ),
      (X * Y) ⊗ₖ (1 : Matrix (Fine.wordTy Yl (regroupWord lw (t :: ts)))
        (Fine.wordTy Yl (regroupWord lw (t :: ts))) ℂ) =
      (X ⊗ₖ (1 : Matrix (Fine.wordTy Yl (regroupWord lw (t :: ts))) (Fine.wordTy Yl (regroupWord lw (t :: ts))) ℂ)) *
        (Y ⊗ₖ (1 : Matrix (Fine.wordTy Yl (regroupWord lw (t :: ts)))
          (Fine.wordTy Yl (regroupWord lw (t :: ts))) ℂ)) := by
    intros
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have e : mergeCoordOn F O (t :: ts).length xs = stepCoord F O ts.length (xs 0) *
      mergeCoordOn F O ts.length (fun j => xs j.succ) := mergeCoordOn_succ F O ts.length xs
  unfold unitCopy
  rw [e, conjTranspose_mul, hk, Matrix.mul_assoc, stepCoord_unitPresentList]
  exact hm

end UnitCopy

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
