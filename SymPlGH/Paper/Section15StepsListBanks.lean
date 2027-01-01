module

public import SymPlGH.Paper.Section15StepsStrings
public import SymPlGH.Paper.Section15StepsStringsCorner
public import SymPlGH.Even.Direct.Even.EvenRouteFrameProduct
public import SymPlGH.Evaluation.Odd.Record.Shore.ShorePositions
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreHostActual

/-!
# Section 15.11, group D5: the list maps of Steps 7a–7e are realisable

The constructions of (7a)–(7e) are made with lists of the coarse classes of columns adjoined, the list algebra
`𝒩 = F.Tup (listR k)` of the outer code family `F` at the matrices `M` of the left shore. Here they are placed on the
local palette of the cyclic presentation: the list wire on the concatenated code words of the right outer code at
its class chart (`listWord`, `listChart`), the legs `V = L1`, `Vᵛ = L_{-1}` and `A = L_0` on one left pin each at the
currents of their grades (`leftWord`).

* `bank_frameState`: a product of states of the slots is a member at the chart of the frame;
* `list_wire`, `list_mul_mem`, `list_point_mem`, `list_right_mem`: the identity, the product of `𝒩`, the place
  projection `p = γ_𝔯(e_{csup})` as a state and the right multiplication by `p` are members;
* `list_framePassage_mem`: the passage of the list wire through a wire is a member when the passages of the right
  outer code through it are;
* `list_adjRight_mem`: the right action `r(p)` of `p` on `𝒩 ⊗ Y` is a member;
* `listLv_adjRight_mem`, `listString_adjRight_mem`: the cuts `r₁(p)` on `𝒩 ⊗ Vᵛ` and `r₃(p)` on `𝒩 ⊗ Vᵛ V Vᵛ`;
* `delta_mem`: the copying `δ : A → Vᵛ ⊗ V`, `e_x ↦ ē_x ⊗ e_x`, is a member.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (frameCableWord frameCableChart emptyChart oneSlotEquiv shores_frameCableWord_succ
  currents_frameCableWord_succ frameCableChart_isometry frameCableChart_wire currentCodeMapBank_frameMul
  currentCodeMapBank_frameCable unitColumn)
open scoped Matrix Kronecker

/-! ### States of the frame -/

section FrameState

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **A product of states of the slots is a member at the chart of the frame**, when the state of every slot is a
member at the chart of its code. -/
theorem bank_frameState : ∀ {N : ℕ} {C : Fin (N + 1) → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (W : Fin (N + 1) → Word (Letter R)) (χ : ∀ i, Matrix (Fin (len (W i)) → Fin q ⊕ Fin q) (C i) ℂ)
    (c : ∀ i, Matrix (C i) Unit ℂ),
    (∀ i, c i ∈ R.currentCodeMapBank (shores (.empty : Word (Letter R))) (shores (W i))
      (currents (.empty : Word (Letter R))) (currents (W i)) (emptyChart q) (χ i)) →
    (Matrix.of fun (z : ∀ i, C i) (_ : Unit) => ∏ i, c i (z i) ()) ∈ R.currentCodeMapBank
      (shores (.empty : Word (Letter R))) (shores (frameCableWord W)) (currents (.empty : Word (Letter R)))
      (currents (frameCableWord W)) (emptyChart q) (frameCableChart W χ)
  | 0, C, _, _, W, χ, c, mem => by
    have h := R.currentCodeMapBank_recastCuts (mem 0) rfl rfl rfl rfl rfl rfl (Equiv.refl Unit)
      (oneSlotEquiv C) rfl rfl
    refine Set.mem_of_eq_of_mem ?_ h
    ext z u
    cases u
    simp [SymPlGH.Record.Direct.oneSlotEquiv]
  | _ + 1, C, _, _, W, χ, c, mem => by
    have tail := bank_frameState (fun i => W i.succ) (fun i => χ i.succ) (fun i => c i.succ) (fun i => mem i.succ)
    have pair := R.currentCodeMapBank_parallel (mem 0) tail
    have h := R.currentCodeMapBank_recastCuts (u' := shores (.empty : Word (Letter R)))
      (v' := shores (frameCableWord W)) (p' := currents (.empty : Word (Letter R)))
      (q' := currents (frameCableWord W)) (A' := emptyChart q) (B' := frameCableChart W χ) pair rfl rfl
      (funext fun j => j.elim0) (by rw [shores_frameCableWord_succ]; rfl) (funext fun j => j.elim0)
      (by rw [currents_frameCableWord_succ]; rfl) (Equiv.prodUnique Unit Unit).symm (Fin.consEquiv C).symm
      (by ext z u; exact mul_one (1 : ℂ)) rfl
    refine Set.mem_of_eq_of_mem ?_ h
    ext z u
    cases u
    simp [Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]

end FrameState

/-! ### Dropping an empty input -/

section Empty

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr}
  {a b : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → Pal.PortCurrent} {p' : Fin b → Pal.PortCurrent}
  {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ}

/-- **An empty input at the end can be dropped.** -/
theorem bank_dropEmptyRight (e : Fin 0 → Bool) (pe : Fin 0 → Pal.PortCurrent) {M : Matrix J (I × Unit) ℂ}
    (h : M ∈ Pal.currentCodeMapBank (Fin.append u e) v (Fin.append p pe) p'
      (orderedProductChart A (emptyChart q)) B) :
    M.submatrix id (Equiv.prodPUnit I).symm ∈ Pal.currentCodeMapBank u v p p' A B := by
  refine Pal.currentCodeMapBank_recastCuts h (Nat.add_zero a).symm rfl ?_ rfl ?_ rfl
    (Equiv.prodPUnit I).symm (Equiv.refl J) ?_ rfl
  · rw [← Fine.append_emptyRight e u]
    funext i
    simp only [Function.comp_apply, Fin.cast_cast]
    rfl
  · rw [← Fine.append_emptyRight pe p]
    funext i
    simp only [Function.comp_apply, Fin.cast_cast]
    rfl
  · rw [← Fine.chart_emptyRight A, Matrix.submatrix_submatrix]
    ext pins i
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.prodPUnit_apply, Equiv.prodPUnit_symm_apply]
    congr 1

end Empty

/-! ### The list maps at the local palette -/

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "OF" => outerCodeFamily _ _ M.hL M.hR

variable (D period S) in
/-- **The word of the list wire** of `N + 1` numbers of the right kind: the concatenated words of the right outer
code. -/
abbrev listWord (N : ℕ) : Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  frameCableWord fun i : Fin (N + 1) => outerCodeWord D period (listR (N + 1) i)

/-- **The chart of the list wire**: the ordered product of the class charts of the right outer code. -/
abbrev listChart (N : ℕ) :
    Matrix (Fin (len (listWord D period N)) → Fin q ⊕ Fin q) ((OF).Tup (listR (N + 1))) ℂ :=
  frameCableChart (fun i : Fin (N + 1) => outerCodeWord D period (listR (N + 1) i))
    (fun i => outerCodeChart S.charts (listR (N + 1) i))

theorem list_iso (N : ℕ) : (listChart M N)ᴴ * listChart M N = 1 := by
  convert frameCableChart_isometry (fun i : Fin (N + 1) => outerCodeWord D period (listR (N + 1) i))
    (fun i => outerCodeChart S.charts (listR (N + 1) i)) fun i => outerCodeChart_iso S.charts (listR (N + 1) i)
    using 1 <;> rfl

include xfer in
/-- **The identity of the list wire is a member.** -/
theorem list_wire (N : ℕ) :
    (1 : Matrix ((OF).Tup (listR (N + 1))) ((OF).Tup (listR (N + 1))) ℂ) ∈
      (LP).currentCodeMapBank (shores (listWord D period N)) (shores (listWord D period N))
        (currents (listWord D period N)) (currents (listWord D period N)) (listChart M N) (listChart M N) :=
  frameCableChart_wire _ _ fun _ => outerCode_wire xfer S.charts _

include xfer roots in
/-- **The product of the list algebra is a member**, from two copies of the list wire to one. -/
theorem list_mul_mem (N : ℕ) :
    (OF).frameMul (listR (N + 1)) ∈ (LP).currentCodeMapBank
      (Fin.append (shores (listWord D period N)) (shores (listWord D period N))) (shores (listWord D period N))
      (Fin.append (currents (listWord D period N)) (currents (listWord D period N)))
      (currents (listWord D period N))
      (orderedProductChart (listChart M N) (listChart M N)) (listChart M N) :=
  currentCodeMapBank_frameMul (OF) (outerCodeWord D period) (outerCodeChart S.charts)
    (outerCodeChart_iso S.charts) (outerCode_wire xfer S.charts) (outerCode_mul xfer S.charts roots)
    (outerCode_cross xfer S.charts M.hL M.hR) (listR (N + 1))

include xfer roots in
/-- **The place projection `p = γ_𝔯(e_{csup})` is a member** as a state of the list wire: the copied point of the
right outer code at the number `𝔯` and its unit at the other numbers. -/
theorem list_point_mem (N : ℕ) (r : Fin (N + 1)) :
    (Matrix.of fun z (_ : Unit) => placeOne (OF) (listR (N + 1)) r S.charts.right.referenceClass z) ∈
      (LP).currentCodeMapBank (shores (.empty : Word (Letter LP))) (shores (listWord D period N))
        (currents (.empty : Word (Letter LP))) (currents (listWord D period N)) (emptyChart q) (listChart M N) := by
  let c : ∀ _ : Fin (N + 1), Matrix (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) Unit ℂ := fun i =>
    if i = r then Matrix.of fun d _ => if d = S.charts.right.referenceClass then (1 : ℂ) else 0
    else unitColumn _
  have mem : ∀ i, c i ∈ (LP).currentCodeMapBank (shores (.empty : Word (Letter LP)))
      (shores (outerCodeWord D period (listR (N + 1) i))) (currents (.empty : Word (Letter LP)))
      (currents (outerCodeWord D period (listR (N + 1) i))) (emptyChart q) (outerCodeChart S.charts (listR (N + 1) i)) := by
    intro i
    by_cases h : i = r
    · simp only [c, h, ite_true]
      exact outerCode_pointRight xfer S.charts C finite roots
    · simp only [c, h, ite_false]
      exact outerCode_unit xfer S.charts roots true
  have h := bank_frameState _ _ c mem
  refine Set.mem_of_eq_of_mem ?_ h
  ext z u
  show placeOne (OF) (listR (N + 1)) r S.charts.right.referenceClass z = ∏ i, c i (z i) ()
  rw [Finset.prod_eq_single r (fun i _ hi => by simp only [c, hi, ite_false]; rfl) (by simp)]
  simp only [c, ite_true, placeOne, listGamma, SymPlGH.Evaluation.Odd.Codes.slotPoint]
  rfl

include xfer roots in
/-- **The right multiplication by a state of the list wire is a member**: the product of the list algebra after
the state beside the list wire. -/
theorem list_rightMul_mem (N : ℕ) (η : (OF).Tup (listR (N + 1)) → ℂ)
    (hη : (Matrix.of fun z (_ : Unit) => η z) ∈ (LP).currentCodeMapBank (shores (.empty : Word (Letter LP)))
      (shores (listWord D period N)) (currents (.empty : Word (Letter LP))) (currents (listWord D period N))
      (emptyChart q) (listChart M N)) :
    listRight (OF) (listR (N + 1)) η ∈
      (LP).currentCodeMapBank (shores (listWord D period N)) (shores (listWord D period N))
        (currents (listWord D period N)) (currents (listWord D period N)) (listChart M N) (listChart M N) := by
  have side := (LP).currentCodeMapBank_parallel (list_wire M xfer N) hη
  have prod := (LP).currentCodeMapBank_series (B := orderedProductChart (listChart M N) (listChart M N))
    (by convert orderedProductChart_isometry _ _ (list_iso M N) (list_iso M N)) side (list_mul_mem M xfer roots N)
  have dropped := bank_dropEmptyRight _ _ prod
  refine Set.mem_of_eq_of_mem ?_ dropped
  ext k' k
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [id, Equiv.prodPUnit_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero]
  rw [Fintype.sum_eq_single k (fun x hx => Finset.sum_eq_zero fun _ _ => if_neg hx)]
  simp only [ite_true]
  rfl

include xfer roots in
/-- **The right multiplication by the place projection is a member.** -/
theorem list_right_mem (N : ℕ) (r : Fin (N + 1)) :
    listRight (OF) (listR (N + 1)) (placeOne (OF) (listR (N + 1)) r S.charts.right.referenceClass) ∈
      (LP).currentCodeMapBank (shores (listWord D period N)) (shores (listWord D period N))
        (currents (listWord D period N)) (currents (listWord D period N)) (listChart M N) (listChart M N) :=
  list_rightMul_mem M xfer roots N _ (list_point_mem M xfer roots N r)

include xfer in
/-- **The passage of the list wire through a wire is a member** when the passage of the right outer code through it
is a member: the cable of the passages over the numbers of the list. -/
theorem list_framePassage_mem (N : ℕ) {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (OF).Carrier Y) {m : ℕ}
    {x : Fin m → Bool} {w : Fin m → (LP).PortCurrent} {H : Matrix (Fin m → Fin q ⊕ Fin q) Y ℂ}
    (hIso : Hᴴ * H = 1) (wireH : (1 : Matrix Y Y ℂ) ∈ (LP).currentCodeMapBank x x w w H H)
    (pass : Pc.pass true ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period true)) x)
      (Fin.append x (shores (outerCodeWord D period true))) (Fin.append (currents (outerCodeWord D period true)) w)
      (Fin.append w (currents (outerCodeWord D period true))) (orderedProductChart (outerCodeChart S.charts true) H)
      (orderedProductChart H (outerCodeChart S.charts true))) :
    (OF).framePassage Pc (listR (N + 1)) ∈ (LP).currentCodeMapBank (Fin.append (shores (listWord D period N)) x)
      (Fin.append x (shores (listWord D period N))) (Fin.append (currents (listWord D period N)) w)
      (Fin.append w (currents (listWord D period N))) (orderedProductChart (listChart M N) H)
      (orderedProductChart H (listChart M N)) :=
  currentCodeMapBank_frameCable hIso wireH (fun i : Fin (N + 1) => outerCodeWord D period (listR (N + 1) i))
    (fun i => outerCodeChart S.charts (listR (N + 1) i)) (fun _ => outerCodeChart_iso S.charts _)
    (fun _ => outerCode_wire xfer S.charts _) (fun i => Pc.pass (listR (N + 1) i)) (fun _ => pass)

include xfer conj keep in
/-- **The right action `r(η)` of the place projection on `𝒩 ⊗ Y` is a member** when the passage of the right outer
code through `Y` is: the passage of the list wire through `Y`, the right multiplication by `p` beside `Y`, and the
inverse passage. -/
theorem list_adjRight_mem (N : ℕ) (η : (OF).Tup (listR (N + 1)) → ℂ)
    (hη : listRight (OF) (listR (N + 1)) η ∈
      (LP).currentCodeMapBank (shores (listWord D period N)) (shores (listWord D period N))
        (currents (listWord D period N)) (currents (listWord D period N)) (listChart M N) (listChart M N))
    {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (OF).Carrier Y)
    {m : ℕ} {x : Fin m → Bool} {w : Fin m → (LP).PortCurrent} {H : Matrix (Fin m → Fin q ⊕ Fin q) Y ℂ}
    (hIso : Hᴴ * H = 1) (wireH : (1 : Matrix Y Y ℂ) ∈ (LP).currentCodeMapBank x x w w H H)
    (pass : Pc.pass true ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period true)) x)
      (Fin.append x (shores (outerCodeWord D period true))) (Fin.append (currents (outerCodeWord D period true)) w)
      (Fin.append w (currents (outerCodeWord D period true))) (orderedProductChart (outerCodeChart S.charts true) H)
      (orderedProductChart H (outerCodeChart S.charts true))) :
    adjRight (OF) (listR (N + 1)) Pc η ∈
      (LP).currentCodeMapBank (Fin.append (shores (listWord D period N)) x)
        (Fin.append (shores (listWord D period N)) x) (Fin.append (currents (listWord D period N)) w)
        (Fin.append (currents (listWord D period N)) w) (orderedProductChart (listChart M N) H)
        (orderedProductChart (listChart M N) H) := by
  have fp := list_framePassage_mem M xfer N Pc hIso wireH pass
  have mid := (LP).currentCodeMapBank_parallel wireH hη
  have isoHL := orderedProductChart_isometry _ _ hIso (list_iso M N)
  have one := (LP).currentCodeMapBank_series (B := orderedProductChart H (listChart M N)) (by convert isoHL) fp mid
  have two := (LP).currentCodeMapBank_series (B := orderedProductChart H (listChart M N)) (by convert isoHL) one
    (local_adjoint C conj keep fp)
  rw [adjRight_eq_conj, Matrix.mul_assoc]
  exact two

/-! ### The legs `V`, `Vᵛ`, `A` and the cuts `r₁(p)`, `r₃(p)` -/

variable (D period) in
/-- The left pin chart of a left charged letter. -/
abbrev legChart (n : ℕ) : Matrix (Fin (len (leftWord D period n)) → Fin q ⊕ Fin q) (Fin q) ℂ :=
  wordPinChart (leftWord D period n)

variable (D period) in
theorem leg_iso (n : ℕ) : (legChart D period n)ᴴ * legChart D period n = 1 :=
  wordPinChart_iso _

/-- **The identity of a left charged letter is a member** at its pin chart. -/
theorem leg_wire (Cy : FramedCyclicPresentation D period) (positive : 0 < q) (n : ℕ) :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ (LP).currentCodeMapBank (shores (leftWord D period n))
      (shores (leftWord D period n)) (currents (leftWord D period n)) (currents (leftWord D period n))
      (legChart D period n) (legChart D period n) := by
  have h := one_mem_bank_pinChart (thetaData Cy positive) (leftWord D period n) (Equiv.refl _)
  rw [Equiv.coe_refl, Matrix.submatrix_id_id] at h
  exact h

include xfer in
/-- **The passage of the right outer code through `V = L1` is a member** (06 Q172(d)). -/
theorem legL1_pass_mem :
    M.L1.pass true ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period true))
      (shores (leftWord D period 1))) (Fin.append (shores (leftWord D period 1)) (shores (outerCodeWord D period true)))
      (Fin.append (currents (outerCodeWord D period true)) (currents (leftWord D period 1)))
      (Fin.append (currents (leftWord D period 1)) (currents (outerCodeWord D period true)))
      (orderedProductChart (outerCodeChart S.charts true) (legChart D period 1))
      (orderedProductChart (legChart D period 1) (outerCodeChart S.charts true)) :=
  ChargedBase.pass_mem xfer ⟨false, 1, M.L1, leftL1_eq M⟩ true

include xfer in
/-- **The passage of the right outer code through `Vᵛ = L_{-1}` is a member** (06 Q172(d)). -/
theorem legLv_pass_mem :
    M.Lv.pass true ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period true))
      (shores (leftWord D period (period - 1))))
      (Fin.append (shores (leftWord D period (period - 1))) (shores (outerCodeWord D period true)))
      (Fin.append (currents (outerCodeWord D period true)) (currents (leftWord D period (period - 1))))
      (Fin.append (currents (leftWord D period (period - 1))) (currents (outerCodeWord D period true)))
      (orderedProductChart (outerCodeChart S.charts true) (legChart D period (period - 1)))
      (orderedProductChart (legChart D period (period - 1)) (outerCodeChart S.charts true)) :=
  ChargedBase.pass_mem xfer ⟨false, period - 1, M.Lv, leftLv_eq M⟩ true

include xfer roots conj keep in
/-- **The cut `r₁(p)`**: the right action of the place projection on `𝒩 ⊗ Vᵛ` is a member. -/
theorem listLv_adjRight_mem (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    adjRight (OF) (listR (N + 1)) M.Lv (placeOne (OF) (listR (N + 1)) r S.charts.right.referenceClass) ∈
      (LP).currentCodeMapBank (Fin.append (shores (listWord D period N)) (shores (leftWord D period (period - 1))))
        (Fin.append (shores (listWord D period N)) (shores (leftWord D period (period - 1))))
        (Fin.append (currents (listWord D period N)) (currents (leftWord D period (period - 1))))
        (Fin.append (currents (listWord D period N)) (currents (leftWord D period (period - 1))))
        (orderedProductChart (listChart M N) (legChart D period (period - 1)))
        (orderedProductChart (listChart M N) (legChart D period (period - 1))) :=
  list_adjRight_mem M xfer conj keep N _ (list_right_mem M xfer roots N r) M.Lv (leg_iso D period _)
    (leg_wire C positive _) (legLv_pass_mem M xfer)

include xfer in
/-- **The passage of the right outer code through the string `Vᵛ V Vᵛ` is a member**, letter by letter. -/
theorem legString_pass_mem (positive : 0 < q) :
    (M.Lv.tensor (M.L1.tensor M.Lv)).pass true ∈ (LP).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period true)) (Fin.append (shores (leftWord D period (period - 1)))
        (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))))))
      (Fin.append (Fin.append (shores (leftWord D period (period - 1)))
        (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1)))))
        (shores (outerCodeWord D period true)))
      (Fin.append (currents (outerCodeWord D period true)) (Fin.append (currents (leftWord D period (period - 1)))
        (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))))))
      (Fin.append (Fin.append (currents (leftWord D period (period - 1)))
        (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1)))))
        (currents (outerCodeWord D period true)))
      (orderedProductChart (outerCodeChart S.charts true)
        (orderedProductChart (legChart D period (period - 1)) (orderedProductChart (legChart D period 1) (legChart D period (period - 1)))))
      (orderedProductChart
        (orderedProductChart (legChart D period (period - 1)) (orderedProductChart (legChart D period 1) (legChart D period (period - 1))))
        (outerCodeChart S.charts true)) := by
  have inner := (LP).currentCodeMapBank_successiveCarrierPassage (outerCodeChart_iso S.charts true) (leg_iso D period 1)
    (leg_iso D period (period - 1)) (legL1_pass_mem M xfer) (legLv_pass_mem M xfer) (leg_wire C positive 1)
    (leg_wire C positive (period - 1))
  have wire2 := (LP).currentCodeMapBank_parallel (leg_wire C positive 1)
    (leg_wire C positive (period - 1))
  rw [Matrix.one_kronecker_one] at wire2
  exact (LP).currentCodeMapBank_successiveCarrierPassage (outerCodeChart_iso S.charts true) (leg_iso D period (period - 1))
    (orderedProductChart_isometry _ _ (leg_iso D period 1) (leg_iso D period (period - 1))) (legLv_pass_mem M xfer) inner
    (leg_wire C positive (period - 1)) wire2

include xfer roots conj keep in
/-- **The cut `r₃(p)`**: the right action of the place projection on `𝒩 ⊗ Vᵛ V Vᵛ` is a member. -/
theorem listString_adjRight_mem (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    adjRight (OF) (listR (N + 1)) (M.Lv.tensor (M.L1.tensor M.Lv))
        (placeOne (OF) (listR (N + 1)) r S.charts.right.referenceClass) ∈
      (LP).currentCodeMapBank
        (Fin.append (shores (listWord D period N)) (Fin.append (shores (leftWord D period (period - 1)))
          (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))))))
        (Fin.append (shores (listWord D period N)) (Fin.append (shores (leftWord D period (period - 1)))
          (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))))))
        (Fin.append (currents (listWord D period N)) (Fin.append (currents (leftWord D period (period - 1)))
          (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))))))
        (Fin.append (currents (listWord D period N)) (Fin.append (currents (leftWord D period (period - 1)))
          (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))))))
        (orderedProductChart (listChart M N)
          (orderedProductChart (legChart D period (period - 1)) (orderedProductChart (legChart D period 1) (legChart D period (period - 1)))))
        (orderedProductChart (listChart M N)
          (orderedProductChart (legChart D period (period - 1)) (orderedProductChart (legChart D period 1) (legChart D period (period - 1))))) := by
  have wire2 := (LP).currentCodeMapBank_parallel (leg_wire C positive 1)
    (leg_wire C positive (period - 1))
  rw [Matrix.one_kronecker_one] at wire2
  have wire3 := (LP).currentCodeMapBank_parallel (leg_wire C positive (period - 1)) wire2
  rw [Matrix.one_kronecker_one] at wire3
  exact list_adjRight_mem M xfer conj keep N _ (list_right_mem M xfer roots N r) _
    (orderedProductChart_isometry _ _ (leg_iso D period (period - 1))
      (orderedProductChart_isometry _ _ (leg_iso D period 1) (leg_iso D period (period - 1)))) wire3
    (legString_pass_mem M xfer positive)

/-- `baseCurrent` of the left shore at the period is the current of grade zero. -/
theorem baseCurrent_left_period : baseCurrent D period false period = baseCurrent D period false 0 := by
  simp only [baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge, Nat.cast_zero]
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr (localPalette_leftOrder_dvd D period)]

include conj keep in
/-- **The copying `δ : A → Vᵛ ⊗ V`, `e_x ↦ ē_x ⊗ e_x`, is a member**, from the left letter of grade zero to the
letters of the grades `-1` and `1`: the adjoint of their coordinate product. -/
theorem delta_mem (Cy : FramedCyclicPresentation D period) (positive : 0 < q) :
    coordinateCopy (C := Fin q) ∈ (LP).currentCodeMapBank (shores (leftWord D period 0))
      (Fin.append (shores (leftWord D period (period - 1))) (shores (leftWord D period 1)))
      (currents (leftWord D period 0))
      (Fin.append (currents (leftWord D period (period - 1))) (currents (leftWord D period 1)))
      (legChart D period 0) (orderedProductChart (legChart D period (period - 1)) (legChart D period 1)) := by
  have hp : period - 1 + 1 = period := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne period))
  have h := leftCopy_mem D period Cy positive (period - 1) 1 period hp
  have e : currents (leftWord D period period) = currents (leftWord D period 0) := by
    funext i
    show baseCurrent D period false period = baseCurrent D period false 0
    exact baseCurrent_left_period
  rw [e] at h
  have h' := local_adjoint Cy conj keep h
  rwa [Matrix.conjTranspose_conjTranspose] at h'

end SymPlGH.Paper.Section15Steps
