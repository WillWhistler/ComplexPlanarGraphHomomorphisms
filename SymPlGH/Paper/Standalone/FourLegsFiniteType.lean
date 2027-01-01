module

public import SymPlGH.Paper.Standalone.ClosedValueUnits
public import SymPlGH.FiniteType.Overlap

/-!
# Four legs suffice (Corollary 30.4)

Let `Gen` be a family of signatures on a finite set `A`, closed under conjugate reflection,
whose gadget values with four legs lie on finitely many lines. Then the gadgets of `Gen` have
finite type (`gadgetsFiniteType_of_fourLegs`).

More precisely: the **closing ratio** of a nonzero gadget value `f` with at least two legs, at
two adjacent legs, is `‖f with these two legs closed‖² / ‖f‖²` (`closingRatios`, taken at every
pair of adjacent legs). These ratios form a finite set `𝒜` (`closingRatios_finite`): a closing
ratio is the cap ratio of the reduced Gram of `f` at the two legs, a gadget value with four
legs, and the cap ratio does not change when its argument is scaled. For `F` and `G` gadget
values with `w` legs, the product of `F` and the conjugate reflection of `G` on consecutive
legs is a gadget value, and so is every tensor obtained from it by closing adjacent legs, the
innermost pair first (`capFactorsIn_of_realized`); so every factor of these closings lies in
`𝒜`, and the gadget values with `w` legs lie on at most
`(1 + |𝒜| ^ w) ^ (|A| ^ (2 w))` lines (`finite_rays_of_capFactors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Standalone

open SymPlGH.Hardness.Ordinary.Residual SymPlGH.FiniteType
open scoped ComplexConjugate BigOperators

variable {A : Type} [Fintype A]

/-- The **closing ratios** of the nonzero gadget values with at least two legs, at every pair of
adjacent legs `m, m + 1`: the squared norm of the gadget value with these two legs closed,
divided by its own squared norm. -/
def closingRatios (Gen : ℕ → Set (List A → ℂ)) : Set ℝ :=
  {r | ∃ m k : ℕ, ∃ f : List A → ℂ, Gadget Gen (m + 2 + k) f ∧ nrm (m + 2 + k) f ≠ 0 ∧
    (r : ℂ) = nrm (m + k) (fun l => ∑ z : A, f (l.take m ++ z :: z :: l.drop m)) /
      nrm (m + 2 + k) f}

variable {Gen : ℕ → Set (List A → ℂ)}

theorem quadMembers_eq_gadgetArrays (hconj : ConjReflectClosed Gen) :
    quadMembers Gen = gadgetArrays Gen 4 := by
  ext F
  simp only [quadMembers, gadgetArrays, Set.mem_ofPred_eq]
  exact ⟨fun ⟨f, hf, h⟩ => ⟨f, (gadget_iff_planeGen hconj).mpr hf, h⟩,
    fun ⟨f, hf, h⟩ => ⟨f, (gadget_iff_planeGen hconj).mp hf, h⟩⟩

/-- **The closing ratios form a finite set** when the gadget values with four legs lie on
finitely many lines. -/
theorem closingRatios_finite (hconj : ConjReflectClosed Gen)
    (h4 : (projectiveRay ℂ '' gadgetArrays Gen 4).Finite) : (closingRatios Gen).Finite := by
  have rays4 : (projectiveRay ℂ '' quadMembers Gen).Finite := by
    rw [quadMembers_eq_gadgetArrays hconj]; exact h4
  have hcap : (capRatio '' quadMembers Gen).Finite :=
    finite_image_of_rays _ rays4 capRatio (fun v c hc => capRatio_smul v hc) (fun v _ h => by
      have : v = 0 := by
        have hv : v ∈ projectiveRay ℂ v := Submodule.mem_span_singleton_self v
        rw [h] at hv
        exact (Submodule.mem_bot ℂ).mp hv
      rw [this])
  refine (hcap.preimage Complex.ofReal_injective.injOn).subset ?_
  rintro r ⟨m, k, f, hf, -, hr⟩
  refine ⟨reducedGram m k f, reducedGram_mem Gen ((gadget_iff_planeGen hconj).mp hf), ?_⟩
  rw [capRatio, ← nrm_contract_eq, ← nrm_eq_trace, ← hr]

/-- The squared norm of a disk read from a tensor on the word `a ++ reverse b`. -/
theorem diskNorm_eq_nrm {m : ℕ} (X : Disk A m) (f : List A → ℂ)
    (hX : ∀ a b, X a b = f (List.ofFn a ++ (List.ofFn b).reverse)) :
    (diskNorm X : ℂ) = nrm (m + m) f := by
  unfold nrm diskNorm
  rw [lsum_append]
  push_cast
  show _ = ∑ a : Fin m → A, lsum m (fun t => f (List.ofFn a ++ t) * conj (f (List.ofFn a ++ t)))
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← lsum_reverse m]
  show _ = ∑ b : Fin m → A, f (List.ofFn a ++ (List.ofFn b).reverse) *
    conj (f (List.ofFn a ++ (List.ofFn b).reverse))
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hX, ← mul_conj_eq_normSq]

/-- Closing the last forward slot and the first reflected slot of a disk read from a tensor is
reading the tensor closed at these two adjacent legs. -/
theorem capLast_realized {m : ℕ} (X : Disk A (m + 1)) (f : List A → ℂ)
    (hX : ∀ a b, X a b = f (List.ofFn a ++ (List.ofFn b).reverse)) (a b : Fin m → A) :
    capLast X a b = ∑ z : A, f ((List.ofFn a ++ (List.ofFn b).reverse).take m ++ z :: z ::
      (List.ofFn a ++ (List.ofFn b).reverse).drop m) := by
  have hl : (List.ofFn a).length = m := List.length_ofFn
  rw [List.take_left' hl, List.drop_left' hl]
  unfold capLast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hX, List.ofFn_succ', List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- **Every closing factor lies in the closing ratios**, for a disk read from a gadget value on
the word `a ++ reverse b`: the disks after the successive closings are again read from gadget
values. -/
theorem capFactorsIn_of_realized :
    ∀ (m : ℕ) (X : Disk A m) (f : List A → ℂ), Gadget Gen (m + m) f →
      (∀ a b, X a b = f (List.ofFn a ++ (List.ofFn b).reverse)) →
        CapFactorsIn (closingRatios Gen) m X
  | 0, _, _, _, _ => trivial
  | m + 1, X, f, hf, hX => by
    have hf' : Gadget Gen (m + 2 + m) f := hf.cast (by omega)
    have hg := Gadget.contract hf'
    refine ⟨fun hX0 => ?_, capFactorsIn_of_realized m (capLast X) _ hg (capLast_realized X f hX)⟩
    have e1 : (diskNorm X : ℂ) = nrm (m + 2 + m) f := by
      rw [diskNorm_eq_nrm X f hX, show m + 1 + (m + 1) = m + 2 + m by omega]
    have e2 := diskNorm_eq_nrm (capLast X) (fun l => ∑ z : A, f (l.take m ++ z :: z :: l.drop m))
      (capLast_realized X f hX)
    refine ⟨m, m, f, hf', ?_, ?_⟩
    · rw [← e1]; exact_mod_cast hX0
    · push_cast
      rw [e1, e2]

/-- The product of a gadget value and the conjugate reflection of another, on consecutive legs,
is a gadget value; read on `a ++ reverse b` it is `F a · conj (G b)`. -/
theorem pairDisk_realized (hconj : ConjReflectClosed Gen) {w : ℕ} {F G : (Fin w → A) → ℂ}
    (hF : F ∈ gadgetArrays Gen w) (hG : G ∈ gadgetArrays Gen w) :
    ∃ h : List A → ℂ, Gadget Gen (w + w) h ∧
      ∀ a b, pairDisk F G a b = h (List.ofFn a ++ (List.ofFn b).reverse) := by
  obtain ⟨f, hf, hFf⟩ := hF
  obtain ⟨g, hg, hGg⟩ := hG
  refine ⟨_, Gadget.juxt hf (hg.conjReflect hconj), fun a b => ?_⟩
  have hl : (List.ofFn a).length = w := List.length_ofFn
  simp only [pairDisk, Standalone.conjReflect, List.take_left' hl, List.drop_left' hl,
    List.reverse_reverse, hFf, hGg]

/-- **Four legs suffice** (Corollary 30.4). Let `Gen` be a family of signatures on a finite set
`A`, closed under conjugate reflection, whose gadget values with four legs lie on finitely many
lines. Then the gadgets of `Gen` have finite type; the closing ratios of the nonzero gadget
values with at least two legs form a finite set `𝒜`; and for every `w` the nonzero gadget values
with `w` legs lie on at most `(1 + |𝒜| ^ w) ^ (|A| ^ (2 w))` lines. -/
theorem gadgetsFiniteType_of_fourLegs (hconj : ConjReflectClosed Gen)
    (h4 : (projectiveRay ℂ '' gadgetArrays Gen 4).Finite) :
    GadgetsFiniteType Gen ∧ (closingRatios Gen).Finite ∧
      ∀ w : ℕ, (projectiveRay ℂ '' {F ∈ gadgetArrays Gen w | F ≠ 0}).ncard ≤
        (1 + (closingRatios Gen).ncard ^ w) ^ (Fintype.card A ^ (2 * w)) := by
  have hA := closingRatios_finite hconj h4
  have rays : ∀ w : ℕ, (projectiveRay ℂ '' gadgetArrays Gen w).Finite ∧
      (projectiveRay ℂ '' gadgetArrays Gen w).ncard ≤
        (1 + (closingRatios Gen).ncard ^ w) ^ ((Fintype.card A ^ w) ^ 2) := fun w =>
    finite_rays_of_capFactors _ _ hA fun F hF G hG => by
      obtain ⟨h, hh, hX⟩ := pairDisk_realized hconj hF hG
      exact capFactorsIn_of_realized w _ h hh hX
  refine ⟨fun w => (rays w).1, hA, fun w => ?_⟩
  calc (projectiveRay ℂ '' {F ∈ gadgetArrays Gen w | F ≠ 0}).ncard
      ≤ (projectiveRay ℂ '' gadgetArrays Gen w).ncard :=
        Set.ncard_le_ncard (Set.image_mono fun _ hF => by exact hF.1) (rays w).1
    _ ≤ (1 + (closingRatios Gen).ncard ^ w) ^ ((Fintype.card A ^ w) ^ 2) := (rays w).2
    _ = (1 + (closingRatios Gen).ncard ^ w) ^ (Fintype.card A ^ (2 * w)) := by
        rw [← pow_mul, mul_comm w 2]

end SymPlGH.Paper.Standalone

end
