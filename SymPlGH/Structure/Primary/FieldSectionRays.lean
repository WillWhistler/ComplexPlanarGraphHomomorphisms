module

public import SymPlGH.Structure.Primary.FieldSectionValue
public import SymPlGH.Structure.Primary.FieldsTwoPartRays

@[expose] public section

attribute [local simp] Function.swap

/-!
# Finite rays of a section

See Lemma 10.4. Reading the first port of the palette network of a binary section
gadget against the conjugate of a column of `A` at the odd label `sector` pins the common odd
label of all midpoints to `sector` (`sectionReadout`). The readout is then a nonzero multiple of
the tensor of the gadget (`section_tensor_eq`), so finitely many unmarked rays of the normalized
palette give finitely many rays of the section at the binary row word (`finite_sectionRays`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph SymPlGH.FiniteType
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators

section Readout

variable {F : ExactFieldPresentation} {l r q m n : ℕ} (D : TwinPhaseCompletionData F l r q q)
  (A : Fin m → Fin m → F.K) (row : Fin q ≃ Fin m × Fin n) (sector : Fin m) (T : ℕ)

/-- The common label of a colour of either shore. -/
def shoreLabel : Fin n ⊕ Fin n → Fin n := Sum.elim id id

/-- **The readout of a section network**: at row colours `x` of the section ports, the first
port of the network summed against the conjugate of the column `sector` of `A` at the
two-power label `x 0`, the second port at the odd label `sector` and the two-power label
`x 1`. -/
def sectionReadout : ((Fin 2 → Fin q ⊕ Fin q) → F.K) →ₗ[F.K] ((Fin 2 → Fin n ⊕ Fin n) → F.K) where
  toFun g c := if ∀ i, shoreSide (c i) = false then
      ∑ a0, A a0 sector ^ (T - 1) *
        g (fun i => .inr (row.symm (if i = 0 then (a0, shoreLabel (c 0)) else (sector, shoreLabel (c 1)))))
    else 0
  map_add' g g' := by
    funext c
    simp only [Pi.add_apply]
    split_ifs
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a0 _ => by ring
    · simp
  map_smul' k g := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a0 _ => by ring
    · simp

end Readout

section Identity

variable {F : ExactFieldPresentation} {l r q m n : ℕ} (D : TwinPhaseCompletionData F l r q q)
  (A : Fin m → Fin m → F.K) (C : Matrix (Fin n) (Fin n) F.K) (row column : Fin q ≃ Fin m × Fin n)
  (sector : Fin m) {o : ℕ}
  (G : ResidueBoundaryGadget (sectionPalette D C column sector o) (fun _ : Fin 2 => false))
  {T : ℕ} [NeZero T] (hco : Nat.Coprime o T) (hdiv : D.gradeOrder ∣ o * T)

/-- The section tensor is a scalar multiple of the section readout. -/
theorem section_tensor_eq
    (split : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (Aroot : ∀ a b, A a b ^ T = 1) (Croot : ∀ x y, C x y ^ o = 1)
    (orth : ∀ x x', ∑ y, A y x * A y x' ^ (T - 1) = if x = x' then (m : F.K) else 0)
    (orth' : ∀ x x', ∑ y, A y x ^ (T - 1) * A y x' = if x = x' then (m : F.K) else 0)
    (hn : (n : F.K) ≠ 0) :
    ∃ κ : F.K, ∀ c : Fin 2 → Fin n ⊕ Fin n, @id F.K (G.tensor c) =
      κ * sectionReadout A row sector T (fun xp => @id F.K
        ((sectionPaletteNet D C column sector G hco hdiv).tensor xp)) c := by
  have : CharZero F.K := F.charZero
  obtain ⟨s, hs⟩ := portValue_live D C column sector G
  let N := gadgetSection D C column sector G
  let flow := sectionFlow D C column sector G hco hdiv
  let S1 := ∑ h ∈ Finset.univ.filter (fun h => N.halfEnd h = .inl 1), (flow h).val
  let c0 : F.K := ((n : F.K) * m) ^ Fintype.card N.InnerLink * (m : F.K) ^ Fintype.card N.V
  have mPos : (m : F.K) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos sector).ne'
  have Ane : A sector sector ≠ 0 := by
    intro zero
    have := Aroot sector sector
    rw [zero, zero_pow (NeZero.ne T)] at this
    exact zero_ne_one this
  have denom : c0 * m * A sector sector ^ S1 * n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hn mPos))
      (pow_ne_zero _ mPos)) mPos) (pow_ne_zero _ Ane)) hn
  refine ⟨s / (c0 * m * A sector sector ^ S1 * n), fun c => ?_⟩
  by_cases hl : ∀ i, shoreSide (c i) = false
  · -- the colour is a row colour
    let x : Fin 2 → Fin n := fun i => shoreLabel (c i)
    have cx : c = fun i => .inl (x i) := by
      funext i
      have := hl i
      rcases hc : c i with y | y
      · simp [x, shoreLabel, hc]
      · rw [hc] at this
        cases this
    have value := tensor_eq_portValue D C column sector G x
    rw [← cx] at value
    rw [value, hs x]
    -- the readout of the network
    have readout : sectionReadout A row sector T (fun xp => @id F.K
        ((sectionPaletteNet D C column sector G hco hdiv).tensor xp)) c =
        c0 * m * A sector sector ^ S1 * (liveSum D C column sector G x * n) := by
      change (if ∀ i, shoreSide (c i) = false then _ else _) = _
      rw [ite_eq_left hl]
      simp only [sectionPaletteNet_tensor D C column sector G hco hdiv A row split Aroot Croot orth,
        Equiv.apply_symm_apply, Fin.prod_univ_two]
      simp only [ite_true, show ((1 : Fin 2) = 0) = False from by decide, ite_false]
      have p0 (a0 x0 : Fin m) : ∏ h ∈ Finset.univ.filter
          (fun h => (gadgetSection D C column sector G).halfEnd h = .inl 0),
          A a0 x0 ^ (sectionFlow D C column sector G hco hdiv h).val = A a0 x0 := by
        rw [Finset.prod_pow_eq_pow_sum, pow_eq_of_modEq (Aroot a0 x0) (b := 1), pow_one]
        push_cast [ZMod.natCast_zmod_val]
        exact sectionFlow_first D C column sector G hco hdiv
      have p1 (x0 : Fin m) : ∏ h ∈ Finset.univ.filter
          (fun h => (gadgetSection D C column sector G).halfEnd h = .inl 1),
          A sector x0 ^ (sectionFlow D C column sector G hco hdiv h).val = A sector x0 ^ S1 :=
        Finset.prod_pow_eq_pow_sum _ _ _
      simp only [p0, p1]
      rw [liveSum_eq_inner D C column sector G x]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have each (y : Fin m) : ∑ a0, A a0 sector ^ (T - 1) *
          (((n : F.K) * m) ^ Fintype.card (gadgetSection D C column sector G).InnerLink *
            (m : F.K) ^ Fintype.card (LiveRows G.input.graph G.ports) *
            (A a0 y * A sector y ^ S1 *
              sectionInner D C column sector G (shoreLabel (c 0)) (shoreLabel (c 1)) y)) =
          (∑ a0, A a0 sector ^ (T - 1) * A a0 y) *
            (((n : F.K) * m) ^ Fintype.card (gadgetSection D C column sector G).InnerLink *
              (m : F.K) ^ Fintype.card (LiveRows G.input.graph G.ports) * A sector y ^ S1 *
              sectionInner D C column sector G (shoreLabel (c 0)) (shoreLabel (c 1)) y) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a0 _ => by ring
      rw [Finset.sum_congr rfl fun y _ => each y]
      simp only [orth', ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp only [c0, x]
      ring
    rw [readout]
    have c0ne : c0 ≠ 0 := mul_ne_zero (pow_ne_zero _ (mul_ne_zero hn mPos)) (pow_ne_zero _ mPos)
    field_simp
  · have zero : @id F.K (G.tensor c) = 0 := by
      unfold id ResidueBoundaryGadget.tensor
      exact ite_eq_right hl
    rw [zero]
    change 0 = _ * (if ∀ i, shoreSide (c i) = false then _ else _)
    rw [ite_eq_right hl, mul_zero]

end Identity

section Rays

variable {F : ExactFieldPresentation} {l r q m n : ℕ} (D : TwinPhaseCompletionData F l r q q)
  (A : Fin m → Fin m → F.K) (C : Matrix (Fin n) (Fin n) F.K) (row column : Fin q ≃ Fin m × Fin n)
  (sector : Fin m) {oddPeriod t : ℕ}

/-- **Finite rays of a section** (Lemma 10.4). -/
theorem finite_sectionRays (oddPeriodOdd : Odd oddPeriod)
    (split : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (Aroot : ∀ a b, A a b ^ oddPeriod = 1) (Croot : ∀ x y, C x y ^ (2 ^ t : ℕ) = 1)
    (outerHadamard : Matrix.IsHadamard (fun i j => F.complexEmbedding (A i j)))
    (divides : D.period ∣ oddPeriod * 2 ^ t) (hn : 0 < n)
    (finite : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite) :
    (ResidueBoundaryGadget.rays (sectionPalette D C column sector (2 ^ t)) (fun _ : Fin 2 => false)).Finite := by
  have : NeZero oddPeriod := ⟨oddPeriodOdd.pos.ne'⟩
  have : CharZero F.K := F.charZero
  have hco : Nat.Coprime (2 ^ t) oddPeriod :=
    Nat.Coprime.pow_left t (Nat.coprime_two_left.mpr oddPeriodOdd)
  have hdiv : D.gradeOrder ∣ 2 ^ t * oddPeriod := by
    rw [mul_comm]
    exact D.gradeOrder_dvd_period.trans divides
  have hadT : (Matrix.of fun x y => F.complexEmbedding (A y x)).IsHadamard := outerHadamard.transpose
  have orth := orth_of_hadamard F.complexEmbedding (fun x y => A y x) (fun x y => Aroot y x) hadT
  have orth' := orth_of_hadamard' F.complexEmbedding (fun x y => A y x) (fun x y => Aroot y x) hadT
  have nne : (n : F.K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let Φ := sectionReadout A row sector oddPeriod
  let R' := D.normalizedCompletedPalette.transpose
  have finiteT : (ResidueBoundaryGadget.unmarkedRays R' (fun _ : Fin 2 => true) :
      Set (Submodule F.K ((Fin 2 → Fin q ⊕ Fin q) → F.K))).Finite :=
    finite_unmarkedRays_transpose D.normalizedCompletedPalette (fun _ : Fin 2 => false)
      (fun _ => true) (fun _ => rfl) (finite 2 _)
  change (ResidueBoundaryGadget.rays (sectionPalette D C column sector (2 ^ t)) (fun _ : Fin 2 => false) :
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

end SymPlGH.Structure.Primary
