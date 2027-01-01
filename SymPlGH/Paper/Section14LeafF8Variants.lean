module

public import SymPlGH.Paper.Section14LeafF8Strands
public import SymPlGH.Even.Direct.Even.EvenTableVariants

/-!
# The two wires `D_{c₁}` and `D_{c₃}` of `F₈` (Section 14)

Section 14, the paragraph on `F₈` in the subsection on the label wires: the passage `c_u` of the wire of the square
classes through the left colour depends on `u` modulo `4`, `c₁ ≠ c₃ = c₋₁`, and the range of the squares `W^{(a)}`
carries `c_a` to `c_{a-2} = c_{-a}`. For the formal variants of the class code (`sourceVariant`, the copy `D_{c_t}`)
at every choice of the route data:

* `sourceVariant_eq_of_mod`: the variants of two sources that agree modulo `4` are equal;
* `sourceVariant_one_ne_three`: the variants of the sources `1` and `3` differ;
* `tablePerm_carrier_F8`: the letter of a carrier of half-degree one from the source `a` to `b` permutes the variants
  by sending the variant of `a` to that of `b`, which is the variant of `-a`; its dual letter sends it back.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.CopyPartition Complex SymPlGH.Record.Direct
open scoped Matrix Kronecker

theorem mul_eq_of_mod_four (t t' k d : ZMod 8) (h : t.val % 4 = t'.val % 4) (hd : d.val % 2 = 0) :
    t * k * d = t' * k * d := by
  revert t t' k d; decide

theorem natCast_val_mod_four (n : ℕ) : ((n : ZMod 8)).val % 4 = n % 4 := by
  rw [ZMod.val_natCast]; omega

section Variants

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

local notation "read" => D.presentation.field.complexEmbedding
local notation "conj" => DR.control.conjugate

include fourier in
/-- **`c_u` depends on `u` modulo `4`**: the passages of the class code through the left strand at two sources that
agree modulo `4` are equal. -/
theorem leftClassPass_eq_of_mod (t t' : NativeSourceUnit period phasePeriod) (h : t.val.val % 4 = t'.val.val % 4) :
    leftClassPass D DL DR C t = leftClassPass D DL DR C t' := by
  ext ⟨f, J'⟩ ⟨J, x⟩
  simp only [leftClassPass, codeStrandL_classCode_F8 D DL DR C fourier]
  split_ifs with hp
  · congr 2
    apply mul_eq_of_mod_four
    · rw [natCast_val_mod_four, natCast_val_mod_four, h]
    · exact (parity_sub x f).mpr hp
  · rfl

include fourier in
/-- **The variants of two sources that agree modulo `4` are equal.** -/
theorem sourceVariant_eq_of_mod (t t' : NativeSourceUnit period phasePeriod) (h : t.val.val % 4 = t'.val.val % 4) :
    sourceVariant D DL DR C t = sourceVariant D DL DR C t' :=
  Subtype.ext (leftClassPass_eq_of_mod D DL DR C fourier t t' h)

theorem e_two_ne (t : ℕ) (h1 : t % 4 = 1) : e ((t : ZMod 8) * 2) ≠ e ((3 : ZMod 8) * 2) := by
  intro h
  have := e_injective h
  have h' : ((t : ZMod 8)).val % 4 = 1 := by rw [natCast_val_mod_four]; exact h1
  revert this h'
  generalize (t : ZMod 8) = s
  revert s; decide

include fourier in
/-- **`c₁ ≠ c₃`**: the variants of a source `≡ 1` and of a source `≡ 3` modulo `4` differ. -/
theorem sourceVariant_ne (t t' : NativeSourceUnit period phasePeriod) (h1 : t.val.val % 4 = 1)
    (h3 : t'.val.val % 4 = 3) : sourceVariant D DL DR C t ≠ sourceVariant D DL DR C t' := by
  intro h
  have hv := congrArg Subtype.val h
  rw [sourceVariant_val, sourceVariant_val] at hv
  have compatible := DR.control.compatible
  obtain ⟨J₀, hJ₀⟩ := (classNum_bijective (P := D.presentation) read conj compatible fourier).2 0
  obtain ⟨J₁, hJ₁⟩ := (classNum_bijective (P := D.presentation) read conj compatible fourier).2 1
  have entry := congrFun (congrFun hv ((0 : Fin 8), J₁)) (J₀, (2 : Fin 8))
  rw [codeStrandL_classCode_F8 D DL DR C fourier, codeStrandL_classCode_F8 D DL DR C fourier, hJ₀, hJ₁] at entry
  have hpar : ((2 : Fin 8).val + (0 : Fin 8).val) % 2 = 0 := by decide
  simp only [hpar, ite_true] at entry
  have entry' := mul_left_cancel₀ (by norm_num : (1 / 4 : ℂ) ≠ 0) entry
  have e1 : ((((1 : ZMod 4).val : ℕ) : ZMod 8) - (((0 : ZMod 4).val : ℕ) : ZMod 8)) * (((2 : Fin 8).val : ZMod 8) -
      ((0 : Fin 8).val : ZMod 8)) = 2 := by decide
  rw [mul_assoc, mul_assoc, e1] at entry'
  have ht' : ((t'.val.val : ℕ) : ZMod 8) * 2 = 3 * 2 := by
    have : ((t'.val.val : ℕ) : ZMod 8).val % 4 = 3 := by rw [natCast_val_mod_four]; exact h3
    revert this; generalize ((t'.val.val : ℕ) : ZMod 8) = s; revert s; decide
  rw [ht'] at entry'
  exact e_two_ne _ h1 entry'

end Variants

section Table

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fixed : ∀ n ≤ 8, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

include fourier in
/-- **The range of the squares `W^{(a)}` carries `c_a` to `c_{-a}`** (the letter of a carrier of half-degree one from
the source `a` to `b`): it sends the variant of `a` to the variant of `b`, and `b ≡ -a` modulo `4`, so that the
variant of `b` is that of every source `≡ -a`; its dual letter sends the variant of `b` back to that of `a`. -/
theorem tablePerm_carrier_F8 (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val = 1)
    (u : NativeSourceUnit period phasePeriod) (hu : (tag.start.val.val + u.val.val) % 4 = 0) :
    tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR (.inl (.inl tag)), false)
        (sourceVariant D DL DR C tag.start) = sourceVariant D DL DR C u ∧
      tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR (.inl (.inl tag)), true)
        (sourceVariant D DL DR C tag.finish) = sourceVariant D DL DR C tag.start := by
  have h8 : 8 ∣ period := eight_dvd_of_torsion D fourier (C.torsion 1 1)
  have hab : tag.start.val.val % 4 = (tag.finish.val.val + 2) % 4 := by
    have law : tag.start.val.val % 4 = (2 * tag.power.val + tag.finish.val.val) % 4 :=
      (tag.property).of_dvd ((by norm_num : 4 ∣ 8).trans h8)
    rw [hk] at law
    omega
  have hfin : tag.finish.val.val % 4 = u.val.val % 4 := by
    have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
    have := odd_of_coprime h8' tag.start.property
    omega
  have hperm : tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR (.inl (.inl tag)), false) =
      carryVariantPerm D DL DR C fixed finite tag := by
    unfold tablePerm
    rw [keyAt_index _ _ (tableLetterIndex_injective D DL DR)]
    rfl
  have hperm' : tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR (.inl (.inl tag)), true) =
      (carryVariantPerm D DL DR C fixed finite tag)⁻¹ := by
    unfold tablePerm
    rw [keyAt_index _ _ (tableLetterIndex_injective D DL DR)]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hperm, carryVariantPerm_sourceVariant]
    exact sourceVariant_eq_of_mod D DL DR C fourier _ _ hfin
  · rw [hperm', Equiv.Perm.inv_eq_iff_eq, carryVariantPerm_sourceVariant]

end Table

end SymPlGH.Paper.LeafF8
