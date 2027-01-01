module

public import SymPlGH.Paper.ConditionFIff
public import SymPlGH.Paper.MomentLawsPrinted
public import SymPlGH.Structure.Primary.FieldSectionRays
public import SymPlGH.Structure.Primary.FieldsTwoPartRays
public import SymPlGH.Problem.Marked.MarkedBinaryPower

@[expose] public section

attribute [local simp] Function.swap

/-!
# Sections of `Ψ` (Lemma 10.4)

In the setting of Theorem 10.1, the *section of `Ψ` at `α ∈ Ξ`* is the weighted
Hadamard matrix of period `2^t` with the matrix `C`, with the functions
`x ↦ μ_{(α,x)}(d)` as weights on the left at the degree class of `d` modulo `2^t`,
and with no weights on the right. A gadget of the section is a gadget with sides
in which every inner left vertex carries a list of degrees `d₁, …, d_k` with
`d₁ + ⋯ + d_k ≡ deg v (mod 2^t)` and the weight `∏ᵢ μ_{(α,x)}(dᵢ)`, and every inner
right vertex has degree divisible by `2^t` (`sectionGadgetValues`).

* `lines_finite_of_rays`: finitely many rays of library gadgets give finitely
  many lines of their values under a linear map, up to scalars.
* `blockWeightedGadgetValue_swap`, `blockWeightedGadgetValue_smul_weights`: the
  value with the sides exchanged, and with weights scaled on their sides.
* `TwinnedHadamardBlock.sections_finite`: Lemma 10.4. For every `α`, the values
  of the gadgets of the section at `α` with two terminals on the right lie on
  finitely many lines, and each of them has torsion ratios.
-/

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TwoSorted
open scoped BigOperators Classical

/-- **Lines of library gadget values.** If the library gadgets of a palette at a
word have finitely many rays, then the nonzero multiples of the images of their
values in the algebraic numbers under a fixed linear map lie on finitely many
lines. -/
theorem lines_finite_of_rays {l r k : ℕ} {P : TwoSorted.Presentation l r} (R : ResiduePalette P)
    {word : Fin k → Bool} (finite : (ResidueBoundaryGadget.rays R word).Finite) {Y : Type}
    [AddCommGroup Y] [Module Qbar Y] (Ψ : ((Fin k → Fin l ⊕ Fin r) → Qbar) →ₗ[Qbar] Y) :
    ((fun y => Submodule.span Qbar {y}) ''
      {y | ∃ (c : Qbar) (H : ResidueBoundaryGadget R word),
        y = c • Ψ (fun x => P.field.intoQbar (H.tensor x))}).Finite := by
  let ι := P.field.intoQbar
  let Φ : Submodule P.field.K ((Fin k → Fin l ⊕ Fin r) → P.field.K) → Submodule Qbar Y := fun L =>
    if h : ∃ T, SymPlGH.projectiveRay P.field.K T = L then
      Submodule.span Qbar {Ψ fun x => ι (h.choose x)} else ⊥
  refine ((finite.image Φ).insert ⊥).subset ?_
  rintro _ ⟨y, ⟨c, H, rfl⟩, rfl⟩
  by_cases hc : c = 0
  · left
    show Submodule.span Qbar {c • _} = ⊥
    rw [hc, zero_smul]
    exact Submodule.span_singleton_eq_bot.mpr rfl
  by_cases zero : H.tensor = 0
  · left
    have : (fun x => P.field.intoQbar (H.tensor x)) = 0 := by rw [zero]; funext x; simp
    show Submodule.span Qbar {c • Ψ _} = ⊥
    rw [this, map_zero, smul_zero]
    exact Submodule.span_singleton_eq_bot.mpr rfl
  right
  refine ⟨SymPlGH.projectiveRay P.field.K H.tensor, ⟨H, zero, rfl⟩, ?_⟩
  have h : ∃ T, SymPlGH.projectiveRay P.field.K T = SymPlGH.projectiveRay P.field.K H.tensor :=
    ⟨_, rfl⟩
  simp only [Φ, dite_eq_left h]
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]
  have e := span_map_eq_of_projectiveRay_eq ι h.choose_spec
  have := congrArg (Submodule.map Ψ) e
  simp only [Submodule.map_span, Set.image_singleton] at this
  exact this

section Weighted

variable {K : Type} [Field K] {a b : ℕ} {n : ℕ} {V E : Type} [Fintype V] [Fintype E]

/-- The side `0 ↔ 1` exchanged. -/
def swapSide (s : Fin 2) : Fin 2 := if s = 0 then 1 else 0

theorem swapSide_swapSide (s : Fin 2) : swapSide (swapSide s) = s := by
  fin_cases s <;> rfl

theorem shore_swap {L R : Type} (z : L ⊕ R) : shore z.swap = swapSide (shore z) := by
  rcases z with x | y <;> rfl

/-- **Exchanging the sides**: the weighted value of a gadget is the weighted value
with the transposed matrix, the sides exchanged and the colours read swapped. -/
theorem blockWeightedGadgetValue_swap (B : Matrix (Fin a) (Fin b) K)
    (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2)
    (wt : V → Fin a ⊕ Fin b → K) (x : Fin n → Fin a ⊕ Fin b) :
    blockWeightedGadgetValue B G sort wt x =
      blockWeightedGadgetValue B.transpose G (fun u => swapSide (sort u)) (fun v u => wt v u.swap)
        (fun i => (x i).swap) := by
  unfold blockWeightedGadgetValue
  let e : {f : Fin n ⊕ V → Fin a ⊕ Fin b // ∀ v, shore (f v) = sort v} ≃
      {f : Fin n ⊕ V → Fin b ⊕ Fin a // ∀ v, shore (f v) = swapSide (sort v)} :=
    { toFun := fun f => ⟨fun v => (f.val v).swap, fun v => by rw [shore_swap, f.2 v]⟩
      invFun := fun f => ⟨fun v => (f.val v).swap, fun v => by
        rw [shore_swap, f.2 v, swapSide_swapSide]⟩
      left_inv := fun f => by ext v; simp
      right_inv := fun f => by ext v; simp }
  refine Fintype.sum_equiv e _ _ fun f => ?_
  simp only [e, Equiv.coe_fn_mk, Sum.swap_swap]
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : f.val (.inl i) = x i
    · simp [h]
    · have : ¬ (f.val (.inl i)).swap = (x i).swap := fun h' => h (Sum.swap_leftInverse.injective h')
      simp [h, this]
  · refine Finset.prod_congr rfl fun e' _ => ?_
    rcases f.val (G.src e') with p | p <;> rcases f.val (G.dst e') with q | q <;>
      simp [blockTable, Matrix.fromBlocks]

/-- **Weights scaled on their sides**: if on its side the weight of every inner
vertex `v` is `κ v` times another weight, the value is `∏ κ` times the other. -/
theorem blockWeightedGadgetValue_smul_weights {L R : Type} [Fintype L] [Fintype R]
    (B : Matrix L R K) (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2)
    (wt wt' : V → L ⊕ R → K) (κ : V → K)
    (h : ∀ v u, shore u = sort (.inr v) → wt' v u = κ v * wt v u) (x : Fin n → L ⊕ R) :
    blockWeightedGadgetValue B G sort wt' x = (∏ v, κ v) * blockWeightedGadgetValue B G sort wt x := by
  unfold blockWeightedGadgetValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have : ∏ v, wt' v (f.val (.inr v)) = (∏ v, κ v) * ∏ v, wt v (f.val (.inr v)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => h v _ (f.2 (.inr v))
  rw [this]; ring

end Weighted

namespace TwinnedHadamardBlock

open SymPlGH.Structure.Primary

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

/-- The weight of a left vertex of a section at `α` with the degrees `ds`: the
product of the moments `μ_{(α,x)}(d)`, `d ∈ ds`; on the right it is one. -/
def sectionWeight {m n : ℕ} (row : Fin T.order ≃ Fin m × Fin n) (α : Fin m) (ds : List ℕ) :
    Fin n ⊕ Fin n → Qbar
  | .inl x => (ds.map fun d => T.sideMoment 0 (row.symm (α, x)) d).prod
  | .inr _ => 1

/-- **The gadgets of the section of `Ψ` at `α`**, with the matrix `C` and the
period `p`: gadgets with sides whose inner left vertices carry lists of degrees
adding up to their degrees modulo `p`, with the moments as weights, and whose
inner right vertices have degrees divisible by `p`. -/
def sectionGadgetValues {m n : ℕ} (row : Fin T.order ≃ Fin m × Fin n)
    (Cm : Matrix (Fin n) (Fin n) Qbar) (α : Fin m) (p : ℕ) {k : ℕ} (word : Fin k → Fin 2) :
    Set ((Fin k → Fin n ⊕ Fin n) → Qbar) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin k ⊕ V) E),
    Nonempty (TerminalDrawing G) ∧ ∃ (sort : V → Fin 2) (degs : V → List ℕ),
      (∀ v, sort v = 0 → (degs v).sum % p = vertexDegree G (.inr v) % p) ∧
      (∀ v, ¬ sort v = 0 → degs v = [] ∧ p ∣ vertexDegree G (.inr v)) ∧
      f = blockWeightedGadgetValue Cm G (Sum.elim word sort) (fun v => T.sectionWeight row α (degs v))}

private theorem sum_mod_mod {g N : ℕ} (hg : g ∣ N) (ds : List ℕ) :
    (ds.map fun d => d % N % g).sum % g = ds.sum % g := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, ih, Nat.mod_mod_of_dvd _ hg, ← Nat.add_mod, Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod]

/-- **Lemma 10.4, sections of `Ψ`.** In the setting of Theorem 10.1, for every
`α ∈ Ξ` the values of the gadgets of the section of `Ψ` at `α` with two terminals
on the right lie on finitely many lines; and each of them has torsion ratios. -/
theorem sections_finite (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (outerRoots : ∀ i j, χ i j ^ oddPeriod = 1)
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (α : Fin m) :
    ((fun f => Submodule.span Qbar {f}) ''
      T.sectionGadgetValues row Cm α (2 ^ t) (fun _ : Fin 2 => 1)).Finite ∧
    ∀ f ∈ T.sectionGadgetValues row Cm α (2 ^ t) (fun _ : Fin 2 => 1), HasTorsionRatios f := by
  obtain ⟨C, A, Cf, Aread, Cread, -⟩ := exists_momentLaws ft hN oddPeriodOdd period χ Cm row column
    oddRows oddColumns oddG read outerRoots hadC innerRoots tensor
  have inj := C.intoQbar_injective
  let ι := C.field.intoQbar
  let D := C.data
  let D' := D.shoreExchanged
  have tensorF (i j : Fin T.order) :
      D.core i j = A (row i).1 (column j).1 * Cf (row i).2 (column j).2 :=
    inj (by rw [map_mul, Aread, Cread, C.core_read, tensor])
  have outerF (i j : Fin m) : A i j ^ oddPeriod = 1 :=
    inj (by rw [map_pow, map_one, Aread, outerRoots])
  have innerF (i j : Fin n) : Cf i j ^ (2 ^ t : ℕ) = 1 :=
    inj (by rw [map_pow, map_one, Cread, innerRoots])
  have nPos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact (row ⟨0, T.order_pos⟩).2.elim0
    · exact h
  have outer := outer_isHadamard_of_split D row column oddPeriodOdd T.order_pos (C.hadamard hN)
    tensorF outerF innerF
  have split' (j i : Fin T.order) : D'.core j i = (fun x y => A y x) (column j).1 (row i).1 *
      (fun x y => Cf y x) (column j).2 (row i).2 := tensorF i j
  have finite' : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D'.normalizedCompletedPalette word).Finite :=
    fun arity word => finite_unmarkedRays_transpose D.normalizedCompletedPalette (fun i => !word i)
      word (by simp) (C.finiteRays hN ft _)
  have divides' : D'.period ∣ oddPeriod * 2 ^ t := by
    show D.period ∣ _; rw [C.period_eq, period]
  have finiteR := finite_sectionRays D' (fun x y => A y x) (fun x y => Cf y x) column row α
    oddPeriodOdd split' (fun x y => outerF y x) (fun x y => innerF y x) outer.transpose divides'
    nPos finite'
  let RS := sectionPalette D' (fun x y => Cf y x) row α (2 ^ t)
  let PS := sectionPresentation D' (fun x y => Cf y x) row α
  have hg : Nat.gcd (2 ^ t) D'.gradeOrder = 2 ^ t := by
    have : D'.gradeOrder = N := by
      show Nat.gcd D.couponExponent D.period = N
      rw [C.coupon_eq, C.period_eq, Nat.gcd_self]
    rw [this, period]
    exact Nat.gcd_eq_left (dvd_mul_left _ _)
  let Φ : ((Fin 2 → Fin n ⊕ Fin n) → Qbar) →ₗ[Qbar] ((Fin 2 → Fin n ⊕ Fin n) → Qbar) :=
    LinearMap.funLeft Qbar Qbar (fun (c : Fin 2 → Fin n ⊕ Fin n) i => (c i).swap)
  let Y := {y | ∃ (c : Qbar) (H : ResidueBoundaryGadget RS (fun _ : Fin 2 => false)),
    y = c • Φ (fun x => PS.field.intoQbar (H.tensor x))}
  have rep : ∀ f ∈ T.sectionGadgetValues row Cm α (2 ^ t) (fun _ : Fin 2 => 1), f = 0 ∨ f ∈ Y := by
    rintro _ ⟨V, E, _, _, G, ⟨dr⟩, sort, degs, legal0, legal1, rfl⟩
    let sort' : V → Fin 2 := fun v => swapSide (sort v)
    have hfull : (fun u => swapSide (Sum.elim (fun _ : Fin 2 => (1 : Fin 2)) sort u)) =
        fullSort (fun _ : Fin 2 => false) sort' := by
      funext u; rcases u with i | v <;> rfl
    by_cases bip : ∀ e, fullSort (fun _ : Fin 2 => false) sort' (G.src e) ≠
        fullSort (fun _ : Fin 2 => false) sort' (G.dst e)
    · right
      have lenEq : D'.period = PS.rightFields.length := by simp [PS]
      let mk : ℕ → Fin PS.rightFields.length := fun d =>
        Fin.cast lenEq ⟨d % D'.period, Nat.mod_lt _ D'.period_pos⟩
      let markL : V → List (Fin PS.leftFields.length) := fun _ => []
      let markR : V → List (Fin PS.rightFields.length) := fun v => (degs v).map mk
      have legalL : ∀ v, sort' v = 0 →
          ((markL v).map RS.left_grade).sum % RS.leftOrder = vertexDegree G (.inr v) % RS.leftOrder := by
        intro v hv
        have h1 : ¬ sort v = 0 := by
          intro h; simp [sort', h, swapSide] at hv
        show 0 % Nat.gcd (2 ^ t) D'.gradeOrder = vertexDegree G (.inr v) % Nat.gcd (2 ^ t) D'.gradeOrder
        rw [hg, Nat.zero_mod, Nat.mod_eq_zero_of_dvd (legal1 v h1).2]
      have legalR : ∀ v, ¬ sort' v = 0 →
          ((markR v).map RS.right_grade).sum % RS.rightOrder =
            vertexDegree G (.inr v) % RS.rightOrder := by
        intro v hv
        have h0 : sort v = 0 := by
          by_contra h; simp [sort', h, swapSide] at hv
        have gN : 2 ^ t ∣ D'.period := by
          show 2 ^ t ∣ D.period; rw [C.period_eq, period]; exact dvd_mul_left _ _
        show (((degs v).map mk).map RS.right_grade).sum % RS.rightOrder = _
        rw [List.map_map]
        show ((degs v).map (fun d => (mk d).val % Nat.gcd (2 ^ t) D'.gradeOrder)).sum %
            Nat.gcd (2 ^ t) D'.gradeOrder = vertexDegree G (.inr v) % Nat.gcd (2 ^ t) D'.gradeOrder
        rw [hg]
        have : (fun d => (mk d).val % 2 ^ t) = fun d => d % D'.period % 2 ^ t := rfl
        rw [this, sum_mod_mod gN, legal0 v h0]
      let H := officialGadget RS bip dr markL markR legalL legalR
      let κ : V → Qbar := fun v => ((degs v).map fun d => (ι (C.divisor false d))⁻¹).prod
      have κne : (∏ v, κ v) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun v _ => List.prod_ne_zero (by
          simp only [List.mem_map, not_exists, not_and]
          intro d _ h
          exact inv_ne_zero ((map_ne_zero ι).2 (C.divisor_ne_zero false d)) h)
      have field (d : ℕ) (x : Fin n) :
          ι (PS.rightFields.get (mk d) x) =
            (ι (C.divisor false d))⁻¹ * T.sideMoment 0 (row.symm (α, x)) d := by
        have e := C.moment_eq false d (row.symm (α, x))
        simp only [Bool.false_eq_true, ite_false] at e
        rw [e, map_mul, inv_mul_cancel_left₀ ((map_ne_zero ι).2 (C.divisor_ne_zero false d))]
        simp only [PS, mk, List.get_ofFn]
        rfl
      refine ⟨(∏ v, κ v)⁻¹, H, ?_⟩
      funext c
      have tc := officialGadget_tensor RS bip dr markL markR legalL legalR (fun i => (c i).swap)
      have weights : ∀ v u, shore u = fullSort (fun _ : Fin 2 => false) sort' (.inr v) →
          PS.field.intoQbar (officialWeight markL markR v u) =
            κ v * T.sectionWeight row α (degs v) u.swap := by
        intro v u hu
        rcases u with y | x
        · have h1 : ¬ sort v = 0 := by
            intro h; simp [shore, sort', h, swapSide] at hu
          have hd := (legal1 v h1).1
          simp [officialWeight, markL, κ, hd, sectionWeight]
        · show ι ((markR v).map fun k => PS.rightFields.get k x).prod = _
          rw [map_list_prod, List.map_map]
          simp only [markR, List.map_map, κ, sectionWeight, Sum.swap_inr]
          rw [← List.prod_map_mul]
          congr 1
          apply List.map_congr_left
          intro d _
          exact field d x
      rw [blockWeightedGadgetValue_smul_weights _ G _ _ _ κ weights] at tc
      have hmat : (Matrix.of fun x y => PS.field.intoQbar (PS.block x y)) = Cm.transpose := by
        ext x y; exact Cread y x
      rw [hmat, ← hfull] at tc
      simp only [Φ, LinearMap.funLeft_apply, Pi.smul_apply, smul_eq_mul]
      change _ = (∏ v, κ v)⁻¹ * PS.field.intoQbar (H.tensor fun i => (c i).swap)
      rw [tc, blockWeightedGadgetValue_swap, inv_mul_cancel_left₀ κne]
    · left
      push Not at bip
      obtain ⟨e, he⟩ := bip
      refine blockWeightedGadgetValue_eq_zero _ G _ _ e ?_
      have := congrArg swapSide he
      rw [← congrFun hfull, ← congrFun hfull, swapSide_swapSide, swapSide_swapSide] at this
      exact this
  have hY := lines_finite_of_rays RS finiteR Φ
  have hY' := hY.insert ⊥
  have zeroLine : (fun f => Submodule.span Qbar {f}) (0 : (Fin 2 → Fin n ⊕ Fin n) → Qbar) = ⊥ :=
    Submodule.span_singleton_eq_bot.mpr rfl
  refine ⟨hY'.subset ?_, fun f hf => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    rcases rep f hf with zero | mem
    · left; rw [zero, zeroLine]
    · right; exact ⟨f, mem, rfl⟩
  apply SymPlGH.FiniteType.hasTorsionRatios_of_finite_powerRays
  refine hY'.subset ?_
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  rcases rep f hf with zero | ⟨c, H, rfl⟩
  · left
    have : (fun x => f x ^ (j + 1)) = 0 := by
      rw [zero]; funext x; simp
    show SymPlGH.projectiveRay Qbar (fun x => f x ^ (j + 1)) = ⊥
    rw [this]; exact zeroLine
  right
  obtain ⟨J, hJ⟩ := H.exists_tensor_power j
  refine ⟨_, ⟨c ^ (j + 1), J, ?_⟩, rfl⟩
  funext x
  simp only [Φ, LinearMap.funLeft_apply, Pi.smul_apply, smul_eq_mul, hJ, map_pow, mul_pow]
  rfl

end TwinnedHadamardBlock

end SymPlGH.Paper
