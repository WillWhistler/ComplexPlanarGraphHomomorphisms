module

public import SymPlGH.Evaluation.Odd.Fine.ChainTwist
public import SymPlGH.Evaluation.Odd.Fine.ChainInduce
public import SymPlGH.Evaluation.Frames.FrameChainSplit
public import SymPlGH.Evaluation.Odd.Fine.BankActual
public import SymPlGH.Evaluation.Frames.FrameBims
/-!
# The slot permutations fixing the last pair fix the maps opened by the other slots (Lemmas 15.17 and 13.27)

Lemma 15.17 (proof: the realization `F_B(U X)` at the last pair of slots, `B` the slots before
them), Lemma 13.27 (the slot permutations `α_g`), Lemma 15.17.

A frame matrix opened by the slots before the last two with matrix `f` of the last two (`PairOpened`) is diagonal in
the points of the first slots, with `f` at every list of them (`PairOpened.apply`). A permutation of the slots fixing
the last two acts on the cable of the first slots alone (`fρ_cellFix`, by the locality of the coherent exchanges), so
its exchange commutes with every such matrix (`exchOn_comm_pairOpened`): the two act on disjoint sets of slots. The
entries are compared through the list taking its points at the first slots from one list and at the last two from
another (`cellMix`).

At a slot resolution the compression of a regular matrix commuting with a slot exchange is fixed by the slot action
(`kronConj_cmp_of_comm`). Hence every map of the openings over the old reference whose transport is actual over the
members opened by the slots before the last two is fixed by the slot twists of the permutations fixing the last two
slots (`slotTwistBim_wordBimHom`): the maps of the cell are invariant under the stabilizer of the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily Equiv
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Cell

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)
  {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- **The labels at the last two slots.** -/
def cellTup : ∀ {n : ℕ} (sort : Fin (n + 2) → σ), F.Tup sort → F.Tup (lastTwo sort)
  | 0, _, x => x
  | n + 1, sort, x => cellTup (n := n) (slotTail sort) (Fin.tail x)

/-- The sector embedding of the cell tuple reads the last two slots. -/
theorem sectorEmb_cellTup : ∀ {n : ℕ} (sort : Fin (n + 2) → σ) (x : F.Tup sort) (j : Fin 2),
    F.sectorEmb (lastTwo sort) (cellTup F sort x) j = F.sectorEmb sort x (Fin.natAdd n j)
  | 0, sort, x, j => congrArg (F.sectorEmb sort x) (Fin.ext (Nat.zero_add j.val).symm)
  | n + 1, sort, x, j => by
    rw [show F.sectorEmb sort x (Fin.natAdd (n + 1) j) = F.sectorEmb (slotTail sort) (Fin.tail x) (Fin.natAdd n j) from
      congrArg (F.sectorEmb sort x) (Fin.ext (by simp only [Fin.val_natAdd, Fin.val_succ]; omega))]
    exact sectorEmb_cellTup (n := n) (slotTail sort) (Fin.tail x) j

/-- Two tuples have the same sector embedding at a slot exactly when they agree there. -/
theorem sectorEmb_eq_iff {N : ℕ} (sort : Fin N → σ) (x x' : F.Tup sort) (i : Fin N) :
    F.sectorEmb sort x i = F.sectorEmb sort x' i ↔ x i = x' i := by
  constructor
  · intro h
    exact eq_of_heq (Sigma.mk.inj h).2
  · intro h
    simp only [sectorEmb, h]

/-- The first-slot criterion for agreeing at the slots before the last two. -/
theorem castAdd_agree_succ {n : ℕ} (sort : Fin ((n + 1) + 2) → σ) (x x' : F.Tup sort) :
    F.sectorEmb sort x ∘ Fin.castAdd 2 = F.sectorEmb sort x' ∘ Fin.castAdd 2 ↔
      x 0 = x' 0 ∧ F.sectorEmb (slotTail sort) (Fin.tail x) ∘ Fin.castAdd 2 =
        F.sectorEmb (slotTail sort) (Fin.tail x') ∘ Fin.castAdd 2 := by
  constructor
  · intro h
    refine ⟨(sectorEmb_eq_iff F sort x x' 0).1 (congrFun h 0), funext fun i => congrFun h i.succ⟩
  · rintro ⟨h0, h1⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (sectorEmb_eq_iff F sort x x' 0).2 h0
    · exact congrFun h1 i

/-- **The entries of a matrix opened by the slots before the last two**: diagonal in the points of those slots,
with the matrix of the last two slots. -/
theorem PairOpened.apply : ∀ {n : ℕ} {sort : Fin (n + 2) → σ} {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ}, PairOpened sort M f →
    ∀ (x : F.Tup sort) (y : Yb) (x' : F.Tup sort) (y' : Ya),
      M (x, y) (x', y') = if F.sectorEmb sort x ∘ Fin.castAdd 2 = F.sectorEmb sort x' ∘ Fin.castAdd 2 then
        f (cellTup F sort x, y) (cellTup F sort x', y') else 0
  | 0, sort, M, f, h, x, y, x', y' => by
    change M = f at h
    subst h
    have hc : F.sectorEmb sort x ∘ Fin.castAdd 2 = F.sectorEmb sort x' ∘ Fin.castAdd 2 := funext fun i => i.elim0
    rw [ite_eq_left hc]
    rfl
  | n + 1, sort, M, f, ⟨g, hM, hg⟩, x, y, x', y' => by
    have e1 := hM (x 0) (Fin.tail x) y (x' 0) (Fin.tail x') y'
    rw [Fin.cons_self_tail, Fin.cons_self_tail] at e1
    rw [e1, PairOpened.apply hg (Fin.tail x) y (Fin.tail x') y']
    have key := castAdd_agree_succ F sort x x'
    by_cases hc : F.sectorEmb sort x ∘ Fin.castAdd 2 = F.sectorEmb sort x' ∘ Fin.castAdd 2
    · obtain ⟨h0, h1⟩ := key.1 hc
      rw [ite_eq_left h0, ite_eq_left h1, ite_eq_left hc]
      rfl
    · rw [ite_eq_right hc]
      by_cases h0 : x 0 = x' 0
      · rw [ite_eq_left h0, ite_eq_right (fun h1 => hc (key.2 ⟨h0, h1⟩))]
      · rw [ite_eq_right h0]

/-- The list taking its points at the slots before the last two from `x'` and at the last two from `x`. -/
def cellMix {n : ℕ} {sort : Fin (n + 2) → σ} (x x' : F.Tup sort) : F.Tup sort :=
  fun i => if i.val < n then x' i else x i

/-- The cell mix of `x` and `x'` agrees with `x'` on the first ports. -/
theorem cellMix_castAdd {n : ℕ} {sort : Fin (n + 2) → σ} (x x' : F.Tup sort) :
    F.sectorEmb sort (cellMix F x x') ∘ Fin.castAdd 2 = F.sectorEmb sort x' ∘ Fin.castAdd 2 := by
  funext i
  have hi : (Fin.castAdd 2 i).val < n := i.isLt
  simp only [Function.comp_apply, sectorEmb, cellMix, hi, ite_true]

/-- The cell mix of `x` and `x'` agrees with `x` off the first ports. -/
theorem cellMix_off {n : ℕ} {sort : Fin (n + 2) → σ} (x x' : F.Tup sort) :
    EqualOffPorts (Fin.castAddEmb 2) (F.sectorEmb sort x) (F.sectorEmb sort (cellMix F x x')) := by
  intro p hp
  have hn : ¬ p.val < n := fun h => hp ⟨⟨p.val, h⟩, Fin.ext rfl⟩
  simp only [sectorEmb, cellMix, hn, ite_false]

/-- Tuples agreeing off the first slots have the same cell tuple. -/
theorem cellTup_eq_of_off {n : ℕ} {sort : Fin (n + 2) → σ} {x x₁ : F.Tup sort}
    (h : EqualOffPorts (Fin.castAddEmb 2) (F.sectorEmb sort x) (F.sectorEmb sort x₁)) :
    cellTup F sort x₁ = cellTup F sort x := by
  apply F.sectorEmb_injective (lastTwo sort)
  funext j
  rw [sectorEmb_cellTup, sectorEmb_cellTup]
  refine (h (Fin.natAdd n j) ?_).symm
  rintro ⟨i, hi⟩
  have := congrArg Fin.val hi
  simp only [Fin.coe_castAddEmb, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- A tuple that agrees with `x` off the first ports and with `x'` on them is their cell mix. -/
theorem eq_cellMix {n : ℕ} {sort : Fin (n + 2) → σ} {x x' x₁ : F.Tup sort}
    (h1 : EqualOffPorts (Fin.castAddEmb 2) (F.sectorEmb sort x) (F.sectorEmb sort x₁))
    (h2 : F.sectorEmb sort x₁ ∘ Fin.castAdd 2 = F.sectorEmb sort x' ∘ Fin.castAdd 2) : x₁ = cellMix F x x' := by
  funext i
  by_cases hi : i.val < n
  · have e := congrFun h2 ⟨i.val, hi⟩
    have hi' : (Fin.castAdd 2 (⟨i.val, hi⟩ : Fin n)) = i := Fin.ext rfl
    simp only [Function.comp_apply, hi'] at e
    rw [(sectorEmb_eq_iff F sort x₁ x' i).1 e]
    simp only [cellMix, hi, ite_true]
  · have e := h1 i (fun ⟨j, hj⟩ => hi (by rw [← hj]; exact j.isLt))
    rw [← (sectorEmb_eq_iff F sort x x₁ i).1 e]
    simp only [cellMix, hi, ite_false]

/-- Multiplying by the sector matrix evaluates at the sector embedding of the tuple. -/
theorem mul_sectorMat_apply' {N : ℕ} (sort : Fin N → σ) {α : Type} (A : Matrix α (Fin N → F.Pt) ℂ) (a : α)
    (x : F.Tup sort) : (A * F.sectorMat sort) a x = A a (F.sectorEmb sort x) := by
  simp only [Matrix.mul_apply, sectorMat, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The entry of the exchange on a sort assignment at `(x, x₁)` is the entry of the slot
    permutation matrix at the sector embeddings of `x` and `x₁`. -/
theorem exchOn_apply {m : ℕ} (v : Fin (m + 2) → σ) (π : Perm (Fin (m + 2))) (x x₁ : F.Tup v) :
    exchOn F v π x x₁ = F.fρ m π (F.sectorEmb v x) (F.sectorEmb v x₁) := by
  unfold exchOn
  rw [mul_sectorMat_apply', adj_sectorMat_mul_apply]

/-- **A permutation fixing the last two slots acts on the cable of the slots before them.** -/
theorem fρ_cellFix (n : ℕ) (π : Perm (Fin (n + 2))) (hπ : ∀ j : Fin 2, π (Fin.natAdd n j) = Fin.natAdd n j) :
    ∃ X : Matrix (Fin n → F.Pt) (Fin n → F.Pt) ℂ, F.fρ n π = localizeMatrix (Fin.castAddEmb 2) X := by
  have cell : ∀ p : Fin (n + 2), ¬ p.val < n → p = Fin.natAdd n ⟨p.val - n, by omega⟩ := fun p hp =>
    Fin.ext (by simp only [Fin.val_natAdd]; omega)
  cases n with
  | zero =>
    have h1 : π = 1 := Equiv.ext fun p => by
      rw [cell p (Nat.not_lt_zero _), hπ]
      rfl
    exact ⟨1, by rw [h1, map_one, map_one]⟩
  | succ m =>
    have hfirst : ∀ i : Fin (m + 1), ∃ i', π (Fin.castAddEmb 2 i) = Fin.castAddEmb 2 i' := by
      intro i
      by_cases h : (π (Fin.castAddEmb 2 i)).val < m + 1
      · exact ⟨⟨_, h⟩, Fin.ext rfl⟩
      · exfalso
        have e := cell _ h
        rw [← hπ] at e
        have := congrArg Fin.val (π.injective e)
        simp only [Fin.coe_castAddEmb, Fin.val_castAdd, Fin.val_natAdd] at this
        omega
    have hτ : Perm.viaEmbeddingHom (Fin.castAddEmb 2) (restrictAlong (Fin.castAddEmb 2) π hfirst) = π := by
      ext p
      by_cases hp : p.val < m + 1
      · have e : p = Fin.castAddEmb 2 ⟨p.val, hp⟩ := Fin.ext rfl
        rw [e, Perm.viaEmbeddingHom_apply, Perm.viaEmbedding_apply, restrictAlong_spec]
      · rw [Perm.viaEmbeddingHom_apply, Perm.viaEmbedding_apply_of_notMem _ _ _ (fun ⟨i, hi⟩ => hp (by
          rw [← hi]; exact i.isLt)), cell p hp, hπ]
    refine ⟨physicalExchangeRepresentation (n := m) F.fR F.fR_square F.fR_braid
      (restrictAlong (Fin.castAddEmb 2) π hfirst), (congrArg (F.fρ (m + 1)) hτ).symm.trans ?_⟩
    exact physicalExchangeRepresentation_viaEmbedding F.fR F.fR_square F.fR_braid (Fin.castAddEmb 2)
      (fun i => by simp only [Fin.coe_castAddEmb, Fin.val_castAdd, Fin.val_castSucc, Fin.val_succ]) _

/-- **The exchange of a permutation fixing the last two slots commutes with the matrices opened by the slots before
them.** -/
theorem exchOn_comm_pairOpened {n : ℕ} {sort : Fin (n + 2) → σ} (π : Perm (Fin (n + 2)))
    (hπ : ∀ j : Fin 2, π (Fin.natAdd n j) = Fin.natAdd n j)
    {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ} (hM : PairOpened sort M f) :
    (exchOn F sort π ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M = M * (exchOn F sort π ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
  obtain ⟨X, hX⟩ := fρ_cellFix F n π hπ
  have hS : ∀ x x₁ : F.Tup sort, exchOn F sort π x x₁ = (open Classical in
      if EqualOffPorts (Fin.castAddEmb 2) (F.sectorEmb sort x) (F.sectorEmb sort x₁) then
        X (F.sectorEmb sort x ∘ Fin.castAdd 2) (F.sectorEmb sort x₁ ∘ Fin.castAdd 2) else 0) := by
    intro x x₁
    rw [exchOn_apply, hX, localizeMatrix_apply]
    rfl
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single (cellMix F x x'), Finset.sum_eq_single (cellMix F x' x)]
  · rw [hS, hS, PairOpened.apply F hM, PairOpened.apply F hM, ite_eq_left (cellMix_off F x x'),
      ite_eq_left (cellMix_castAdd F x x'), cellMix_castAdd F x x', cellTup_eq_of_off F (cellMix_off F x x')]
    have hb : F.sectorEmb sort x ∘ Fin.castAdd 2 = F.sectorEmb sort (cellMix F x' x) ∘ Fin.castAdd 2 :=
      (cellMix_castAdd F x' x).symm
    have ho : EqualOffPorts (Fin.castAddEmb 2) (F.sectorEmb sort (cellMix F x' x)) (F.sectorEmb sort x') :=
      fun p hp => (cellMix_off F x' x p hp).symm
    rw [ite_eq_left hb, ite_eq_left ho, ← hb, cellTup_eq_of_off F (cellMix_off F x' x)]
    ring
  · intro x₂ _ hx₂
    rw [PairOpened.apply F hM, hS]
    by_cases hb : F.sectorEmb sort x ∘ Fin.castAdd 2 = F.sectorEmb sort x₂ ∘ Fin.castAdd 2
    · by_cases ho : EqualOffPorts (Fin.castAddEmb 2) (F.sectorEmb sort x₂) (F.sectorEmb sort x')
      · exact absurd (eq_cellMix F (fun p hp => (ho p hp).symm) hb.symm) hx₂
      · rw [ite_eq_right ho, mul_zero]
    · rw [ite_eq_right hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro x₁ _ hx₁
    rw [hS, PairOpened.apply F hM]
    by_cases ho : EqualOffPorts (Fin.castAddEmb 2) (F.sectorEmb sort x) (F.sectorEmb sort x₁)
    · by_cases hb : F.sectorEmb sort x₁ ∘ Fin.castAdd 2 = F.sectorEmb sort x' ∘ Fin.castAdd 2
      · exact absurd (eq_cellMix F ho hb) hx₁
      · rw [ite_eq_right hb, mul_zero]
    · rw [ite_eq_right ho, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Cell

section Whole

variable {r : ℕ} {m : Matrix (Fin r) (Fin r × Fin r) ℂ} {η : Matrix (Fin r) Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) (1 : Matrix (Fin r) (Fin r) ℂ)}
  {hp : (1 : Matrix (Fin r) (Fin r) ℂ) * (1 : Matrix (Fin r) (Fin r) ℂ)ᴴ ∈ regularAlg m laws}

/-- At the whole reference the compression of a bimodule matrix has that matrix. -/
theorem wmat_cmpHom_whole {D₁ D₂ : OpenedCarrierData laws std hV hp} (G : Matrix (Fin r × D₂.Y) (Fin r × D₁.Y) ℂ)
    (hG : OpenedCarrierData.IsBimMat D₁ D₂ G) : OpenedCarrierData.wmat (OpenedCarrierData.cmpHom G hG) = G := by
  show BimCat.mat (OpenedCarrierData.cmpHom G hG) = G
  rw [OpenedCarrierData.mat_cmpHom, OpenedCarrierData.W_whole, OpenedCarrierData.W_whole, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

end Whole

section Compress

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)
  {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- **The compression of a matrix commuting with a slot exchange is fixed by the slot action.** -/
theorem kronConj_cmp_of_comm (g : SlotPerm (F.slotCount sort)) {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    (hM : (F.slotExchange sort g ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M = M * (F.slotExchange sort g ⊗ₖ (1 : Matrix Ya Ya ℂ))) :
    kronConj (R.α g) (FrameBank.cmp (R := R) M) = FrameBank.cmp (R := R) M := by
  have hSι : F.slotExchange sort g * R.ι = R.ι * R.α g := by
    rw [R.α_def]
    calc F.slotExchange sort g * R.ι = F.slotExchange sort g * (R.ι * R.ιᴴ) * R.ι := by
          rw [Matrix.mul_assoc (F.slotExchange sort g) (R.ι * R.ιᴴ), Matrix.mul_assoc R.ι, R.iso, Matrix.mul_one]
      _ = R.ι * (R.ιᴴ * F.slotExchange sort g * R.ι) := by
          rw [slotExchange_range R g]; simp only [Matrix.mul_assoc]
  have hl : R.ιᴴ * F.slotExchange sort g = R.α g * R.ιᴴ := by
    rw [R.α_def, Matrix.mul_assoc, Matrix.mul_assoc, slotExchange_range R g, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  have hr : (F.slotExchange sort g)ᴴ * R.ι = R.ι * (R.α g)ᴴ := by
    have h := congrArg conjTranspose hl
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using h
  have hSS : F.slotExchange sort g * (F.slotExchange sort g)ᴴ * R.ι = R.ι := by
    rw [Matrix.mul_assoc, hr, ← Matrix.mul_assoc, hSι, Matrix.mul_assoc, R.α_unitary, Matrix.mul_one]
  have e : (F.slotExchange sort g ⊗ₖ (1 : Matrix Ya Ya ℂ)) * ((F.slotExchange sort g ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ *
      (R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ))) = R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ) := by
    rw [kronOne_adj, kronOne_mul_kronOne, kronOne_mul_kronOne, ← Matrix.mul_assoc, hSS]
  rw [← cmp_slotConj R g M]
  unfold slotConj FrameBank.cmp
  rw [hM]
  simp only [Matrix.mul_assoc]
  rw [e]

end Compress

section Cell

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {k : ℕ} (R : (F.restrictSorts e).SlotResolution old k)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, (F.restrictSorts e).Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier ((F.restrictSorts e).compMulOf old R.ι) R.unitCol
    ((F.restrictSorts e).compPass (wordCar P w) old R.ι) ((1 : Matrix (Fin k) (Fin k) ℂ) * (1 : Matrix (Fin k) (Fin k) ℂ)ᴴ))

end Cell

end SymPlGH.Evaluation.Odd.Fine
