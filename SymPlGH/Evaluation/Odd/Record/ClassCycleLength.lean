module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTests

/-!
# Class-even permutations as short products of class three-cycles

See Section 15.

`exists_classThreeCycles_prod_le`: **a permutation of `n` positions preserving a class map and even on every class
is a product of at most `n` class three-cycles** (at most `|support σ|` of them, `exists_classThreeCycles_prod`).
Each step multiplies by a class three-cycle `τ` that fixes the fixed points of `σ` and one point `a` moved by `σ`
(`exists_classThreeCycle_step`): with `b = σ a` and `c = σ b`, take `τ = (a c b)` when `c ≠ a`; when `σ`
exchanges `a` and `b`, the restriction of `σ` to the class of `a` is even, so it moves a third point `d` of that
class, and `τ = (b a d)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Equiv Equiv.Perm

namespace VerificationData

variable {n : ℕ} {C : Type} [DecidableEq C] (cls : Fin n → C)

omit [DecidableEq C] in
/-- A three-cycle mapping the points of one class into that class and fixing the other points is a class
three-cycle. -/
theorem mem_classThreeCycles_of_class {τ : Perm (Fin n)} (h3 : τ.IsThreeCycle) (k : C)
    (hS : ∀ i, cls i = k ∨ τ i = i) (hT : ∀ i, cls i = k → cls (τ i) = k) : τ ∈ classThreeCycles cls := by
  refine ⟨h3, fun i hi => ?_⟩
  rcases hS i with h | h
  · exact (hT i h).trans h.symm
  · exact absurd h hi

/-- **One step of the decomposition**: for a class-even `σ` moving `a`, a class three-cycle `τ` such that `τ σ`
fixes `a` and every fixed point of `σ`. -/
theorem exists_classThreeCycle_step (σ : Perm (Fin n)) (hσ : ClassEven cls σ) {a : Fin n} (ha : σ a ≠ a) :
    ∃ τ ∈ classThreeCycles cls, (τ * σ) a = a ∧ ∀ x, σ x = x → (τ * σ) x = x := by
  obtain ⟨hcl, hsign⟩ := hσ
  obtain ⟨b, hb⟩ : ∃ b, σ a = b := ⟨_, rfl⟩
  have hba : b ≠ a := hb ▸ ha
  obtain ⟨c, hc⟩ : ∃ c, σ b = c := ⟨_, rfl⟩
  have hcb : c ≠ b := by
    intro h
    exact hba (σ.injective (by rw [hc, h, hb]))
  have hclb : cls b = cls a := by rw [← hb]; exact hcl a
  have hclc : cls c = cls a := by rw [← hc]; exact (hcl b).trans hclb
  by_cases hca : c = a
  · -- `σ` exchanges `a` and `b`: a third point `d` of the class of `a` is moved
    have hd : ∃ d, cls d = cls a ∧ σ d ≠ d ∧ d ≠ a ∧ d ≠ b := by
      by_contra hno
      push Not at hno
      have hsw : σ.subtypePerm (p := fun i => cls i = cls a) (fun i => by rw [hcl i]) =
          swap (⟨a, rfl⟩ : {i // cls i = cls a}) ⟨b, hclb⟩ := by
        refine Equiv.ext fun j => Subtype.ext ?_
        obtain ⟨i, hi⟩ := j
        rw [Perm.subtypePerm_apply]
        by_cases hia : i = a
        · subst hia
          rw [swap_apply_left]
          exact hb
        · by_cases hib : i = b
          · subst hib
            rw [show (⟨i, hi⟩ : {i // cls i = cls a}) = ⟨i, hclb⟩ from rfl, swap_apply_right]
            exact hc.trans hca
          · have hfix : σ i = i := by
              by_contra hmv
              exact hib (hno i hi hmv hia)
            rw [swap_apply_of_ne_of_ne (fun h => hia (congrArg Subtype.val h))
              (fun h => hib (congrArg Subtype.val h))]
            exact hfix
      have hs := hsign (cls a)
      rw [hsw, sign_swap (fun h => hba (congrArg Subtype.val h).symm)] at hs
      exact absurd hs (by decide)
    obtain ⟨d, hdcl, hdmv, hda, hdb⟩ := hd
    have hσb : σ b ≠ b := by rw [hc, hca]; exact Ne.symm hba
    have hτa : (swap b d * swap b a) a = d := by
      rw [Perm.mul_apply, swap_apply_right, swap_apply_left]
    have hτb : (swap b d * swap b a) b = a := by
      rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm hba) (Ne.symm hda)]
    have hτd : (swap b d * swap b a) d = b := by
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hdb hda, swap_apply_right]
    have hτo : ∀ i, i ≠ a → i ≠ b → i ≠ d → (swap b d * swap b a) i = i := by
      intro i hia hib hid
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hib hia, swap_apply_of_ne_of_ne hib hid]
    refine ⟨swap b d * swap b a, ?_, ?_, ?_⟩
    · refine mem_classThreeCycles_of_class cls
        (isThreeCycle_swap_mul_swap_same (Ne.symm hdb) hba hda) (cls a) (fun i => ?_) (fun i hi => ?_)
      · by_cases hia : i = a
        · exact Or.inl (by rw [hia])
        · by_cases hib : i = b
          · exact Or.inl (by rw [hib, hclb])
          · by_cases hid : i = d
            · exact Or.inl (by rw [hid, hdcl])
            · exact Or.inr (hτo i hia hib hid)
      · by_cases hia : i = a
        · rw [hia, hτa, hdcl]
        · by_cases hib : i = b
          · rw [hib, hτb]
          · by_cases hid : i = d
            · rw [hid, hτd, hclb]
            · rw [hτo i hia hib hid, hi]
    · rw [Perm.mul_apply, hb, hτb]
    · intro x hx
      have hxa : x ≠ a := fun h => ha (by rw [← h]; exact hx)
      have hxb : x ≠ b := fun h => hσb (by rw [← h]; exact hx)
      have hxd : x ≠ d := fun h => hdmv (by rw [← h]; exact hx)
      rw [Perm.mul_apply, hx, hτo x hxa hxb hxd]
  · -- `a`, `b`, `c` are distinct and moved by `σ`
    have hσc : σ c ≠ c := by
      intro h
      exact hcb (σ.injective (h.trans hc.symm))
    have hτa : (swap a b * swap a c) a = c := by
      rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hca hcb]
    have hτb : (swap a b * swap a c) b = a := by
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hba (Ne.symm hcb), swap_apply_right]
    have hτc : (swap a b * swap a c) c = b := by
      rw [Perm.mul_apply, swap_apply_right, swap_apply_left]
    have hτo : ∀ i, i ≠ a → i ≠ b → i ≠ c → (swap a b * swap a c) i = i := by
      intro i hia hib hic
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hia hic, swap_apply_of_ne_of_ne hia hib]
    refine ⟨swap a b * swap a c, ?_, ?_, ?_⟩
    · refine mem_classThreeCycles_of_class cls
        (isThreeCycle_swap_mul_swap_same (Ne.symm hba) (Ne.symm hca) (Ne.symm hcb)) (cls a)
        (fun i => ?_) (fun i hi => ?_)
      · by_cases hia : i = a
        · exact Or.inl (by rw [hia])
        · by_cases hib : i = b
          · exact Or.inl (by rw [hib, hclb])
          · by_cases hic : i = c
            · exact Or.inl (by rw [hic, hclc])
            · exact Or.inr (hτo i hia hib hic)
      · by_cases hia : i = a
        · rw [hia, hτa, hclc]
        · by_cases hib : i = b
          · rw [hib, hτb]
          · by_cases hic : i = c
            · rw [hic, hτc, hclb]
            · rw [hτo i hia hib hic, hi]
    · rw [Perm.mul_apply, hb, hτb]
    · intro x hx
      have hxa : x ≠ a := fun h => ha (by rw [← h]; exact hx)
      have hxb : x ≠ b := fun h => hcb (by rw [← hc, ← h, hx])
      have hxc : x ≠ c := fun h => hσc (by rw [← h]; exact hx)
      rw [Perm.mul_apply, hx, hτo x hxa hxb hxc]

/-- **A class-even permutation is a product of at most `|support σ|` class three-cycles** (Theorem 15.20). -/
theorem exists_classThreeCycles_prod :
    ∀ (k : ℕ) (σ : Perm (Fin n)), σ.supportFinset.card = k → ClassEven cls σ →
      ∃ l : List (Perm (Fin n)), l.length ≤ k ∧ (∀ g ∈ l, g ∈ classThreeCycles cls) ∧ l.prod = σ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro σ hk hσ
    by_cases h1 : σ = 1
    · exact ⟨[], Nat.zero_le _, by simp, by simp [h1]⟩
    · obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
        by_contra hno
        push Not at hno
        exact h1 (Equiv.ext hno)
      obtain ⟨τ, hτ, hτa, hτfix⟩ := exists_classThreeCycle_step cls σ hσ ha
      have hsub : (τ * σ).supportFinset ⊂ σ.supportFinset := by
        refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨a, mem_supportFinset_iff.mpr ha, ?_⟩
        · intro x hx
          rw [mem_supportFinset_iff] at hx ⊢
          exact fun h => hx (hτfix x h)
        · rw [mem_supportFinset_iff, not_not]
          exact hτa
      have hlt : (τ * σ).supportFinset.card < k := hk ▸ Finset.card_lt_card hsub
      obtain ⟨l, hl, hlmem, hlprod⟩ := ih _ hlt (τ * σ) rfl
        (classEven_mul cls (classThreeCycles_classEven cls hτ) hσ)
      refine ⟨τ⁻¹ :: l, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact classThreeCycles_inv cls hτ
        · exact hlmem g hg
      · rw [List.prod_cons, hlprod, ← mul_assoc, inv_mul_cancel, one_mul]

/-- **A class-even permutation of `n` positions is a product of at most `n` class three-cycles.** -/
theorem exists_classThreeCycles_prod_le (σ : Perm (Fin n)) (hσ : ClassEven cls σ) :
    ∃ l : List (Perm (Fin n)), l.length ≤ n ∧ (∀ g ∈ l, g ∈ classThreeCycles cls) ∧ l.prod = σ := by
  obtain ⟨l, hl, hmem, hprod⟩ := exists_classThreeCycles_prod cls _ σ rfl hσ
  refine ⟨l, hl.trans ?_, hmem, hprod⟩
  simpa using Finset.card_le_univ σ.supportFinset

end VerificationData

end SymPlGH.Evaluation.Odd.Record
