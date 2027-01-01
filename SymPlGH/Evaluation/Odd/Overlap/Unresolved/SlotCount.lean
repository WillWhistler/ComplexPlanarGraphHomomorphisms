module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotBasis
public import SymPlGH.Evaluation.Odd.Overlap.Programs.RecordPins

/-!
# The size of the labelled slot

Theorem 15.22.

For a site `t` of positive spin `n`, the spin space is the ordered product of the slots, so
`n = ∏ s_j` (`card_fac`). An unlabelled factor of matrix type is carried onto all operators of its
slot, of dimension `s²`; one of queer type onto `y + y' c`, of dimension `2 s²` (`finrank_unlab`).
The labelled factors have together the dimension of the labelled group. Comparing with
`∏ dim = n²` gives `s_rslot² = |D_t| · 2^{#queer}` (`card_slotBasis`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)
open Algebra.Super (IsHom evenPart oddPart gradingOp)

variable {S : SiteAlphabet} {L : ExactFieldPresentation} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {F : ∀ t, SiteFactorization C t}
  (Z : SiteSplit C F) (t : Fin S.types)

/-- The number of spin indices of the factors of a site is the product of their spins. -/
theorem card_fac_prod : Fintype.card (SpinIdx Z.S' (fac Z t)) = ∏ j : Fin Z.width, Z.S'.spin (Z.factor t j) := by
  rw [RecordPins.card_spinIdx]
  refine Fintype.prod_equiv (finCongr (by simp [fac])) _ _ fun i => ?_
  simp [fac]
  rfl

/-- The factors of a site have as many spin indices as the site. -/
theorem card_fac : Fintype.card (SpinIdx Z.S' (fac Z t)) = S.spin t := by
  have h := congrArg trace (Z.unitary t).1
  have h' := congrArg trace (Z.unitary t).2
  rw [trace_mul_comm, h'] at h
  rw [trace_one, trace_one, Fintype.card_fin] at h
  exact_mod_cast h.symm

/-- The conjugation as a linear map. -/
def cnjL : SiteMat S t →ₗ[ℂ] Matrix (SpinIdx Z.S' (fac Z t)) (SpinIdx Z.S' (fac Z t)) ℂ :=
  (cnjAlg Z t).toLinearMap

/-- The linear compression map is compression by `W`. -/
theorem cnjL_apply (x : SiteMat S t) : cnjL Z t x = cnjBy (Z.W t) x := rfl

/-- The linear compression map is injective. -/
theorem cnjL_injective : Function.Injective (cnjL Z t) := fun _ _ h => cnjBy_injective Z t h

/-- The position of the slot of a factor. -/
def spos (i : Fin (F t).m) : Fin (fac Z t).length := ⟨Z.slot t i, by simp [fac]⟩

/-- The factor word of a site has the slot factor at the position of each slot. -/
theorem stype (i : Fin (F t).m) : (fac Z t)[spos Z t i] = Z.factor t (Z.slot t i) := by
  simp [spos, fac]

/-- The graded embedding at the slot of a factor, as a linear map. -/
def ErgL (i : Fin (F t).m) :
    SiteMat Z.S' (Z.factor t (Z.slot t i)) →ₗ[ℂ] Matrix (SpinIdx Z.S' (fac Z t)) (SpinIdx Z.S' (fac Z t)) ℂ where
  toFun := Erg (fac Z t) (spos Z t i) (Z.factor t (Z.slot t i))
  map_add' := Erg_add (stype Z t i)
  map_smul' := Erg_smul (stype Z t i)

/-- The slot embedding at the position of a slot is the embedding `ErgL` of the site matrix. -/
theorem slotEmbed_spos (i : Fin (F t).m) (y : ℕ → ℕ → ℂ) :
    slotEmbed (fac Z t) (Z.slot t i) (Z.factor t (Z.slot t i)) y = ErgL Z t i (sm _ y) :=
  slotEmbed_eq_Erg (w := fac Z t) (p := spos Z t i) (stype Z t i) y

variable (hn : 0 < S.spin t)
include hn

/-- The embedding `ErgL` at a slot is injective. -/
theorem ErgL_injective (i : Fin (F t).m) : Function.Injective (ErgL Z t i) := by
  have := nonempty_spinIdx Z t hn
  intro X Y h
  exact Erg_injective (stype Z t i) h

omit hn in
/-- Each factor of a site has the dimension of its compressed image. -/
theorem finrank_carrier (i : Fin (F t).m) :
    Module.finrank ℂ ((F t).factor i).carrier =
      Module.finrank ℂ ((Subalgebra.toSubmodule ((F t).factor i).carrier).map (cnjL Z t)) :=
  (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ (cnjL_injective Z t) (Subalgebra.toSubmodule _)))

/-- **An unlabelled factor of matrix type has the dimension of the operators of its slot.** -/
theorem finrank_matrix_factor (i : Fin (F t).m) (hu : Unlab (F t) i) (hq : Z.queer t i = false) :
    Module.finrank ℂ ((F t).factor i).carrier = Z.S'.spin (Z.factor t (Z.slot t i)) ^ 2 := by
  rw [finrank_carrier Z t]
  have e : (Subalgebra.toSubmodule ((F t).factor i).carrier).map (cnjL Z t) =
      LinearMap.range (ErgL Z t i) := by
    ext M
    simp only [Submodule.mem_map, Subalgebra.mem_toSubmodule, LinearMap.mem_range]
    have hs := Z.matrix_slot t i hu hq
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : cnjBy (Z.W t) x ∈ cnjBy (Z.W t) '' ((F t).factor i).carrier := ⟨x, hx, rfl⟩
      rw [hs] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨sm _ y, by rw [cnjL_apply, ← hy, slotEmbed_spos]⟩
    · rintro ⟨X, rfl⟩
      have : ErgL Z t i X ∈ cnjBy (Z.W t) '' ((F t).factor i).carrier := by
        rw [hs]
        exact ⟨natMat X, by rw [slotEmbed_spos, sm_natMat]⟩
      obtain ⟨x, hx, hxe⟩ := this
      exact ⟨x, hx, hxe⟩
  rw [e, LinearMap.finrank_range_of_inj (ErgL_injective Z t hn i), Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self]
  ring

/-- **An unlabelled factor of queer type has twice the dimension of the operators of its slot.** -/
theorem finrank_queer_factor (i : Fin (F t).m) (hu : Unlab (F t) i) (hq : Z.queer t i = true) :
    Module.finrank ℂ ((F t).factor i).carrier = 2 * Z.S'.spin (Z.factor t (Z.slot t i)) ^ 2 := by
  rw [finrank_carrier Z t]
  let Lq : (SiteMat Z.S' (Z.factor t (Z.slot t i)) × SiteMat Z.S' (Z.factor t (Z.slot t i))) →ₗ[ℂ]
      Matrix (SpinIdx Z.S' (fac Z t)) (SpinIdx Z.S' (fac Z t)) ℂ :=
    (ErgL Z t i).comp (LinearMap.fst ℂ _ _) +
      (LinearMap.mulRight ℂ (Rr Z t (oddC Z t i))).comp ((ErgL Z t i).comp (LinearMap.snd ℂ _ _))
  have hLq : ∀ p, Lq p = ErgL Z t i p.1 + ErgL Z t i p.2 * Rr Z t (oddC Z t i) := fun _ => rfl
  have e : (Subalgebra.toSubmodule ((F t).factor i).carrier).map (cnjL Z t) = LinearMap.range Lq := by
    ext M
    simp only [Submodule.mem_map, Subalgebra.mem_toSubmodule, LinearMap.mem_range]
    have hs := Z.queer_slot t i hu hq
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : cnjBy (Z.W t) x ∈ cnjBy (Z.W t) '' ((F t).factor i).carrier := ⟨x, hx, rfl⟩
      rw [hs] at this
      obtain ⟨y, y', hy⟩ := this
      exact ⟨(sm _ y, sm _ y'), by rw [hLq, cnjL_apply, hy, slotEmbed_spos, slotEmbed_spos, Rr_oddC]⟩
    · rintro ⟨p, rfl⟩
      have : Lq p ∈ cnjBy (Z.W t) '' ((F t).factor i).carrier := by
        rw [hs]
        exact ⟨natMat p.1, natMat p.2, by rw [hLq, slotEmbed_spos, slotEmbed_spos, sm_natMat, sm_natMat,
          Rr_oddC]⟩
      obtain ⟨x, hx, hxe⟩ := this
      exact ⟨x, hx, hxe⟩
  have hinj : Function.Injective Lq := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    rw [hLq] at hp
    have hev : ∀ Y : SiteMat Z.S' (Z.factor t (Z.slot t i)),
        IsHom (PairWord.wpar (fac Z t)) 0 (ErgL Z t i Y) := by
      intro Y
      apply Erg_isHom (stype Z t i)
      intro a b _
      have ha := Z.queer_even t i hu hq a.val a.isLt
      have hb := Z.queer_even t i hu hq b.val b.isLt
      simp only [sitePar]
      rw [ha, hb, add_zero]
    have hodd : IsHom (PairWord.wpar (fac Z t)) 1 (ErgL Z t i p.2 * Rr Z t (oddC Z t i)) := by
      have := (hev p.2).mul (Erg_isHom (rtype Z t) (oddC_isHom Z t i))
      rwa [zero_add] at this
    obtain ⟨h1, h2⟩ := Algebra.Super.isHom_unique (hev p.1) hodd (Algebra.Super.isHom_zero 0)
      (Algebra.Super.isHom_zero 1) (by rw [hp, add_zero])
    have hsq := oddC_sq Z t hn ⟨hu, hq⟩
    have h2' : ErgL Z t i p.2 = 0 := by
      rw [← Matrix.mul_one (ErgL Z t i p.2), ← Rr_one Z t, ← hsq, Rr_mul, ← Matrix.mul_assoc, h2,
        Matrix.zero_mul]
    have i1 := ErgL_injective Z t hn i (h1.trans (map_zero _).symm)
    have i2 := ErgL_injective Z t hn i (h2'.trans (map_zero _).symm)
    exact Prod.ext i1 i2
  rw [e, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self]
  ring

/-- **The labelled slot has as many basis elements as its operators.** -/
theorem card_slotBasis (G : LabelledGroup (F t)) :
    Fintype.card (G.D × (QF Z t → ZMod 2)) = Z.S'.spin (Z.factor t Z.rslot) ^ 2 := by
  classical
  set s : Fin Z.width → ℕ := fun j => Z.S'.spin (Z.factor t j) with hs
  have hnprod : S.spin t = ∏ j, s j := by rw [← card_fac Z t, card_fac_prod]
  set U := Finset.univ.filter fun i => Unlab (F t) i with hU
  -- the dimensions of the factors
  have hdim := (F t).dim hn
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => HasLineCode C t ((F t).factor i)),
    ← G.card] at hdim
  have hU' : (Finset.univ.filter fun i => ¬ HasLineCode C t ((F t).factor i)) = U := by
    ext i; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
  rw [hU'] at hdim
  have hunl : ∏ i ∈ U, Module.finrank ℂ ((F t).factor i).carrier =
      (∏ i ∈ U, if Z.queer t i = true then 2 else 1) * ∏ i ∈ U, s (Z.slot t i) ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hu : Unlab (F t) i := (Finset.mem_filter.mp hi).2
    by_cases hq : Z.queer t i = true
    · rw [ite_of hq, finrank_queer_factor Z t hn i hu hq]
    · rw [ite_of_not hq, one_mul, finrank_matrix_factor Z t hn i hu (by simpa using hq)]
  have hpow : (∏ i ∈ U, if Z.queer t i = true then 2 else 1) = 2 ^ Fintype.card (QF Z t) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    exact (Fintype.card_of_subtype (U.filter fun i => Z.queer t i = true)
      (fun i => by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and])).symm
  rw [hunl, hpow] at hdim
  -- the slots
  have hslots : ∏ j, s j ^ 2 = s Z.rslot ^ 2 * ∏ i ∈ U, s (Z.slot t i) ^ 2 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ Z.rslot)]
    congr 1
    rw [← Finset.prod_image (f := fun j => s j ^ 2) (g := Z.slot t)
      (fun i hi j hj h => Z.slot_inj t i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 h)]
    symm
    apply Finset.prod_subset
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_erase.mpr ⟨Z.slot_ne t i (Finset.mem_filter.mp hi).2, Finset.mem_univ _⟩
    · intro j hj hnot
      have hr := (Finset.mem_erase.mp hj).1
      have hp := Z.pad t j hr (fun i hi e => hnot (Finset.mem_image.mpr ⟨i, by simpa [U] using hi, e⟩))
      simp [s, hp]
  have hsq : S.spin t ^ 2 = ∏ j, s j ^ 2 := by rw [hnprod, Finset.prod_pow]
  rw [hsq, hslots] at hdim
  have hP : (∏ i ∈ U, s (Z.slot t i) ^ 2) ≠ 0 := by
    have hne : (∏ j, s j) ≠ 0 := by rw [← hnprod]; exact hn.ne'
    rw [Finset.prod_ne_zero_iff] at hne ⊢
    intro i _
    exact pow_ne_zero _ (hne _ (Finset.mem_univ _))
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
  rw [← mul_assoc] at hdim
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hP) hdim

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
