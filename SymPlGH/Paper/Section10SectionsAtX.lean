module

public import SymPlGH.Paper.SectionsPrinted

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 10.4 at a two-power label: the section of `D` at `x`

Lemma 10.4 of the paper, its second half: for every `x ∈ [n]` the values of the gadgets of the
section of `D` at `x` (the weighted Hadamard matrix of period `oddPart(period)` with the matrix
`χ` and the functions `α ↦ μ_{(α,x)}(d)` as weights on the left) with two distinct terminals on
the right lie on finitely many lines; hence each of these values is torsion. The construction is
statement (R) with `x` as the tied coordinate.

* `finite_sectionRays_coprime`: the finite rays of a section for any coprime orders of the tied
  factor and of the summed factor (the library form fixes the summed order to a power of two).
* `finite_sectionRays_atX`: the section at a two-power label, `C` tied and `χ` summed.
* `TwinnedHadamardBlock.sectionsAtX_finite`: Lemma 10.4, the section at `x`, with the torsion.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph SymPlGH.FiniteType
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators

section Rays

variable {F : ExactFieldPresentation} {l r q m n : ℕ} (D : TwinPhaseCompletionData F l r q q)
  (A : Fin m → Fin m → F.K) (C : Matrix (Fin n) (Fin n) F.K) (row column : Fin q ≃ Fin m × Fin n)
  (sector : Fin m)

/-- **Finite rays of a section, coprime orders.** The tied factor `A` has entries of order dividing
`T`, the summed factor `C` entries of order dividing `o`, `o` and `T` coprime. -/
theorem finite_sectionRays_coprime {o T : ℕ} [NeZero T] (hco : Nat.Coprime o T)
    (split : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (Aroot : ∀ a b, A a b ^ T = 1) (Croot : ∀ x y, C x y ^ o = 1)
    (outerHadamard : Matrix.IsHadamard (fun i j => F.complexEmbedding (A i j)))
    (divides : D.period ∣ T * o) (hn : 0 < n)
    (finite : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite) :
    (ResidueBoundaryGadget.rays (sectionPalette D C column sector o) (fun _ : Fin 2 => false)).Finite := by
  have : CharZero F.K := F.charZero
  have hdiv : D.gradeOrder ∣ o * T := by
    rw [mul_comm]
    exact D.gradeOrder_dvd_period.trans divides
  have hadT : (Matrix.of fun x y => F.complexEmbedding (A y x)).IsHadamard := outerHadamard.transpose
  have orth := orth_of_hadamard F.complexEmbedding (fun x y => A y x) (fun x y => Aroot y x) hadT
  have orth' := orth_of_hadamard' F.complexEmbedding (fun x y => A y x) (fun x y => Aroot y x) hadT
  have nne : (n : F.K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let Φ := sectionReadout A row sector T
  let R' := D.normalizedCompletedPalette.transpose
  have finiteT : (ResidueBoundaryGadget.unmarkedRays R' (fun _ : Fin 2 => true) :
      Set (Submodule F.K ((Fin 2 → Fin q ⊕ Fin q) → F.K))).Finite :=
    finite_unmarkedRays_transpose D.normalizedCompletedPalette (fun _ : Fin 2 => false)
      (fun _ => true) (fun _ => rfl) (finite 2 _)
  change (ResidueBoundaryGadget.rays (sectionPalette D C column sector o) (fun _ : Fin 2 => false) :
    Set (Submodule F.K ((Fin 2 → Fin n ⊕ Fin n) → F.K))).Finite
  refine (finiteT.image (fun ray : Submodule F.K ((Fin 2 → Fin q ⊕ Fin q) → F.K) => ray.map Φ)).subset ?_
  rintro _ ⟨G, live, rfl⟩
  obtain ⟨κ, hκ⟩ := section_tensor_eq D A C row column sector G hco hdiv split Aroot Croot orth orth' nne
  let N := sectionPaletteNet D C column sector G hco hdiv
  obtain ⟨G', c', hc', unmarked, hG'⟩ := sublistNetworkGadgets R' N
    ⟨(gadgetSection D C column sector G).linkSublistRows D.normalizedCompletedPresentation.transpose
      (by norm_num) (sectionNetwork_degree G.input.graph G.ports G.typed G.ordered)
      (sectionNetwork_midDegree G.input.graph G.ports G.typed G.ordered) _ _ _⟩
    (sectionPaletteNet_legal D C column sector G hco hdiv)
  let tG : (Fin 2 → Fin n ⊕ Fin n) → F.K := G.tensor
  let tN : (Fin 2 → Fin q ⊕ Fin q) → F.K := N.tensor
  let tG' : (Fin 2 → Fin q ⊕ Fin q) → F.K := G'.tensor
  have tensorEq : tG = κ • Φ tN := funext fun c => hκ c
  let c'' : F.K := c'
  have hc'' : c'' ≠ 0 := hc'
  have primeEq : tG' = c'' • tN := hG'
  have κne : κ ≠ 0 := fun zero => live (by
    change tG = 0
    rw [tensorEq, zero, zero_smul])
  have Nne : tN ≠ 0 := fun zero => live (by
    change tG = 0
    rw [tensorEq, zero, map_zero, smul_zero])
  have G'ne : tG' ≠ 0 := by
    rw [primeEq]
    exact smul_ne_zero hc'' Nne
  refine ⟨projectiveRay F.K tG', ⟨tG', ⟨G', unmarked, G'ne, rfl⟩, rfl⟩, ?_⟩
  change (projectiveRay F.K tG').map Φ = projectiveRay F.K tG
  rw [projectiveRay_map, primeEq, map_smul, projectiveRay_smul_nonzero _ _ hc'', tensorEq,
    projectiveRay_smul_nonzero _ _ κne]


end Rays

section AtX

variable {F : ExactFieldPresentation} {l r q m n : ℕ} (D : TwinPhaseCompletionData F l r q q)
  (A : Fin m → Fin m → F.K) (C : Fin n → Fin n → F.K) (row column : Fin q ≃ Fin m × Fin n)
  (x : Fin n) {oddPeriod t : ℕ}

/-- **Finite rays of the section at a two-power label `x`**: the core is `A ⊗ C` with `A` of odd
order and `C` of two-power order; the tied factor is `C` (Hadamard), the summed factor `A`. -/
theorem finite_sectionRays_atX (oddPeriodOdd : Odd oddPeriod)
    (split : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (Aroot : ∀ a b, A a b ^ oddPeriod = 1) (Croot : ∀ x y, C x y ^ (2 ^ t : ℕ) = 1)
    (innerHadamard : Matrix.IsHadamard (fun i j => F.complexEmbedding (C i j)))
    (divides : D.period ∣ oddPeriod * 2 ^ t) (hm : 0 < m)
    (finite : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite) :
    (ResidueBoundaryGadget.rays
      (sectionPalette D (Matrix.of A) (column.trans (Equiv.prodComm _ _)) x oddPeriod)
      (fun _ : Fin 2 => false)).Finite := by
  have : NeZero (2 ^ t) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hco : Nat.Coprime oddPeriod (2 ^ t) :=
    Nat.Coprime.pow_right t (Nat.coprime_two_right.mpr oddPeriodOdd)
  refine finite_sectionRays_coprime D C (Matrix.of A) (row.trans (Equiv.prodComm _ _))
    (column.trans (Equiv.prodComm _ _)) x hco (fun i j => ?_) Croot (fun a b => Aroot a b)
    innerHadamard (by rw [mul_comm]; exact divides) hm finite
  simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Matrix.of_apply]
  rw [split, mul_comm]

end AtX

end SymPlGH.Structure.Primary

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TwoSorted
open scoped BigOperators Classical

namespace TwinnedHadamardBlock

open SymPlGH.Structure.Primary

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

/-- The weight of a left vertex of the section at `x` with the degrees `ds`: the
product of the moments `μ_{(α,x)}(d)`, `d ∈ ds`; on the right it is one. -/
def sectionWeightAtX {m n : ℕ} (row : Fin T.order ≃ Fin m × Fin n) (x : Fin n) (ds : List ℕ) :
    Fin m ⊕ Fin m → Qbar
  | .inl α => (ds.map fun d => T.sideMoment 0 (row.symm (α, x)) d).prod
  | .inr _ => 1

/-- **The gadgets of the section of `Ψ` at `x`**, with the matrix `χ` and the
period `p`: gadgets with sides whose inner left vertices carry lists of degrees
adding up to their degrees modulo `p`, with the moments `α ↦ μ_{(α,x)}(d)` as weights, and
whose inner right vertices have degrees divisible by `p`. -/
def sectionGadgetValuesAtX {m n : ℕ} (row : Fin T.order ≃ Fin m × Fin n)
    (χ : Matrix (Fin m) (Fin m) Qbar) (x : Fin n) (p : ℕ) {k : ℕ} (word : Fin k → Fin 2) :
    Set ((Fin k → Fin m ⊕ Fin m) → Qbar) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin k ⊕ V) E),
    Nonempty (TerminalDrawing G) ∧ ∃ (sort : V → Fin 2) (degs : V → List ℕ),
      (∀ v, sort v = 0 → (degs v).sum % p = vertexDegree G (.inr v) % p) ∧
      (∀ v, ¬ sort v = 0 → degs v = [] ∧ p ∣ vertexDegree G (.inr v)) ∧
      f = blockWeightedGadgetValue χ G (Sum.elim word sort) (fun v => T.sectionWeightAtX row x (degs v))}

private theorem sum_mod_mod' {g N : ℕ} (hg : g ∣ N) (ds : List ℕ) :
    (ds.map fun d => d % N % g).sum % g = ds.sum % g := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, ih, Nat.mod_mod_of_dvd _ hg, ← Nat.add_mod, Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod]

/-- **Lemma 10.4, the section of `Ψ` at `x`.** In the setting of Theorem 10.1, for every
`x ∈ [n]` the values of the gadgets of the section of `Ψ` at `x` with two terminals on the
right lie on finitely many lines; and each of them has torsion ratios. -/
theorem sectionsAtX_finite (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (outerRoots : ∀ i j, χ i j ^ oddPeriod = 1)
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (x : Fin n) :
    ((fun f => Submodule.span Qbar {f}) ''
      T.sectionGadgetValuesAtX row χ x oddPeriod (fun _ : Fin 2 => 1)).Finite ∧
    ∀ f ∈ T.sectionGadgetValuesAtX row χ x oddPeriod (fun _ : Fin 2 => 1), HasTorsionRatios f := by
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
  have nPos' : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact (row ⟨0, T.order_pos⟩).2.elim0
    · exact h
  have mPos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact (row ⟨0, T.order_pos⟩).1.elim0
    · exact h
  have entryNorm : ∀ a k, ‖SymPlGH.Bridge.qbarComplexEmbedding (Cm a k)‖ = 1 := by
    intro a k
    obtain ⟨e, he, hpow⟩ := hadC.1 a k
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hpow, map_one]) he.ne'
  have inner : Matrix.IsHadamard (fun i j => C.field.complexEmbedding (Cf i j)) := by
    refine Matrix.IsHadamard.of_mul_conjTranspose (fun a k => ?_) ?_ ?_
    · obtain ⟨e, he, hpow⟩ := hadC.1 a k
      refine SymPlGH.Structure.Primary.mem_unitary_of_pow_eq_one he ?_
      change SymPlGH.Bridge.qbarComplexEmbedding (C.field.intoQbar (Cf a k)) ^ e = 1
      rw [Cread, ← map_pow, hpow, map_one]
    · have key : ∀ a b, ∑ k, C.field.complexEmbedding (Cf a k) *
          star (C.field.complexEmbedding (Cf b k)) = if a = b then (n : ℂ) else 0 := by
        intro a b
        have h := congrArg SymPlGH.Bridge.qbarComplexEmbedding (hadC.2 a b)
        rw [map_sum] at h
        have e2 : (if a = b then (n : ℂ) else 0) =
            SymPlGH.Bridge.qbarComplexEmbedding (if a = b then (n : Qbar) else 0) := by
          split_ifs <;> simp
        rw [e2, ← h]
        refine Finset.sum_congr rfl fun k _ => ?_
        change SymPlGH.Bridge.qbarComplexEmbedding (C.field.intoQbar (Cf a k)) *
          star (SymPlGH.Bridge.qbarComplexEmbedding (C.field.intoQbar (Cf b k))) = _
        rw [Cread, Cread, map_mul, map_inv₀, Complex.inv_def, Complex.normSq_eq_norm_sq,
          entryNorm b k]
        simp [Complex.star_def]
      ext a b
      change ∑ k, C.field.complexEmbedding (Cf a k) * star (C.field.complexEmbedding (Cf b k)) =
        ((Fintype.card (Fin n) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) a b
      rw [key a b, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin]
      split_ifs <;> simp
    · exact IsRegular.of_ne_zero' (by rw [Fintype.card_fin]; exact_mod_cast nPos'.ne')
  have split' (j i : Fin T.order) : D'.core j i = (fun x y => A y x) (column j).1 (row i).1 *
      (fun x y => Cf y x) (column j).2 (row i).2 := tensorF i j
  have finite' : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D'.normalizedCompletedPalette word).Finite :=
    fun arity word => finite_unmarkedRays_transpose D.normalizedCompletedPalette (fun i => !word i)
      word (by simp) (C.finiteRays hN ft _)
  have divides' : D'.period ∣ oddPeriod * 2 ^ t := by
    show D.period ∣ _; rw [C.period_eq, period]
  have finiteR := finite_sectionRays_atX D' (fun x y => A y x) (fun x y => Cf y x) column row x
    oddPeriodOdd split' (fun x y => outerF y x) (fun x y => innerF y x) inner.transpose divides'
    mPos finite'
  let RS := sectionPalette D' (Matrix.of fun x y => A y x) (row.trans (Equiv.prodComm _ _)) x
    oddPeriod
  let PS := sectionPresentation D' (Matrix.of fun x y => A y x) (row.trans (Equiv.prodComm _ _)) x
  have hg : Nat.gcd oddPeriod D'.gradeOrder = oddPeriod := by
    have : D'.gradeOrder = N := by
      show Nat.gcd D.couponExponent D.period = N
      rw [C.coupon_eq, C.period_eq, Nat.gcd_self]
    rw [this, period]
    exact Nat.gcd_eq_left (dvd_mul_right _ _)
  let Φ : ((Fin 2 → Fin m ⊕ Fin m) → Qbar) →ₗ[Qbar] ((Fin 2 → Fin m ⊕ Fin m) → Qbar) :=
    LinearMap.funLeft Qbar Qbar (fun (c : Fin 2 → Fin m ⊕ Fin m) i => (c i).swap)
  let Y := {y | ∃ (c : Qbar) (H : ResidueBoundaryGadget RS (fun _ : Fin 2 => false)),
    y = c • Φ (fun x => PS.field.intoQbar (H.tensor x))}
  have rep : ∀ f ∈ T.sectionGadgetValuesAtX row χ x oddPeriod (fun _ : Fin 2 => 1), f = 0 ∨ f ∈ Y := by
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
        show 0 % Nat.gcd oddPeriod D'.gradeOrder = vertexDegree G (.inr v) % Nat.gcd oddPeriod D'.gradeOrder
        rw [hg, Nat.zero_mod, Nat.mod_eq_zero_of_dvd (legal1 v h1).2]
      have legalR : ∀ v, ¬ sort' v = 0 →
          ((markR v).map RS.right_grade).sum % RS.rightOrder =
            vertexDegree G (.inr v) % RS.rightOrder := by
        intro v hv
        have h0 : sort v = 0 := by
          by_contra h; simp [sort', h, swapSide] at hv
        have gN : oddPeriod ∣ D'.period := by
          show oddPeriod ∣ D.period; rw [C.period_eq, period]; exact dvd_mul_right _ _
        show (((degs v).map mk).map RS.right_grade).sum % RS.rightOrder = _
        rw [List.map_map]
        show ((degs v).map (fun d => (mk d).val % Nat.gcd oddPeriod D'.gradeOrder)).sum %
            Nat.gcd oddPeriod D'.gradeOrder = vertexDegree G (.inr v) % Nat.gcd oddPeriod D'.gradeOrder
        rw [hg]
        have : (fun d => (mk d).val % oddPeriod) = fun d => d % D'.period % oddPeriod := rfl
        rw [this, sum_mod_mod' gN, legal0 v h0]
      let H := officialGadget RS bip dr markL markR legalL legalR
      let κ : V → Qbar := fun v => ((degs v).map fun d => (ι (C.divisor false d))⁻¹).prod
      have κne : (∏ v, κ v) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun v _ => List.prod_ne_zero (by
          simp only [List.mem_map, not_exists, not_and]
          intro d _ h
          exact inv_ne_zero ((map_ne_zero ι).2 (C.divisor_ne_zero false d)) h)
      have field (d : ℕ) (α : Fin m) :
          ι (PS.rightFields.get (mk d) α) =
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
            κ v * T.sectionWeightAtX row x (degs v) u.swap := by
        intro v u hu
        rcases u with y | α
        · have h1 : ¬ sort v = 0 := by
            intro h; simp [shore, sort', h, swapSide] at hu
          have hd := (legal1 v h1).1
          simp [officialWeight, markL, κ, hd, sectionWeightAtX]
        · show ι ((markR v).map fun k => PS.rightFields.get k α).prod = _
          rw [map_list_prod, List.map_map]
          simp only [markR, List.map_map, κ, sectionWeightAtX, Sum.swap_inr]
          rw [← List.prod_map_mul]
          congr 1
          apply List.map_congr_left
          intro d _
          exact field d α
      rw [blockWeightedGadgetValue_smul_weights _ G _ _ _ κ weights] at tc
      have hmat : (Matrix.of fun a b => PS.field.intoQbar (PS.block a b)) = χ.transpose := by
        ext a b; exact Aread b a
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
  have zeroLine : (fun f => Submodule.span Qbar {f}) (0 : (Fin 2 → Fin m ⊕ Fin m) → Qbar) = ⊥ :=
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
  funext z
  simp only [Φ, LinearMap.funLeft_apply, Pi.smul_apply, smul_eq_mul, hJ, map_pow, mul_pow]
  rfl

end TwinnedHadamardBlock

end SymPlGH.Paper
