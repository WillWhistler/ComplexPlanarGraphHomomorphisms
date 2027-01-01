module

public import SymPlGH.Hardness.Ordinary.Chart.LimitRows

/-!
# Comparison with the selected pump through actual approximants (Lemma 34.2)

Lemma 34.2, as
used for Lemma 36.3: if actual full-row nonnegative positive semidefinite
class binaries `D_j` tend to `D`, and a set `S` of colours has pairwise
distinct rows of `D` with `D(x, y) > 0` for one colour `x` and all `y ∈ S`,
then `|S|` is at most the ratio `2^e` of the selected pump.

* `pump_ne_zero_iff`, `pump_row_eq_iff`: the support and twin relations of
  the selected pump are the codes `F` and `E` of its separated chart.
* `pumpRatio_chart`: the ratio of the selected pump is `2^e`.
* `card_le_of_limit`: the comparison.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.NoPump

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.FiniteType
  Filter Topology
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- Every coordinate factor of the selected pump lies in `(0, 1]`. -/
theorem pump_factor_mem (C : SeparatedChart P L X) (u v : Fin L.order) (c : Fin C.e) :
    0 < (if (C.label u).2.2.1 c = (C.label v).2.2.1 c then 1 else C.ρ (C.label u).1 c) ∧
      (if (C.label u).2.2.1 c = (C.label v).2.2.1 c then 1 else C.ρ (C.label u).1 c) ≤ 1 := by
  split_ifs
  · exact ⟨one_pos, le_rfl⟩
  · exact ⟨C.ρ_pos _ _, (C.ρ_lt_one _ _).le⟩

/-- The product of the coordinate factors of the selected pump is positive. -/
theorem pump_prod_pos (C : SeparatedChart P L X) (u v : Fin L.order) :
    0 < ∏ c, (if (C.label u).2.2.1 c = (C.label v).2.2.1 c then 1 else C.ρ (C.label u).1 c) :=
  Finset.prod_pos fun c _ => (pump_factor_mem C u v c).1

/-- A product of reals in `(0, 1]` is one exactly when every factor is. -/
theorem prod_eq_one_iff_of_mem_Ioc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 < f i ∧ f i ≤ 1) : (∏ i ∈ s, f i) = 1 ↔ ∀ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s absent ih =>
    have ha := h a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 < f i ∧ f i ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => (hs i hi).1
    have le : ∏ i ∈ s, f i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => (hs i hi).1.le) (fun i hi => (hs i hi).2)
    rw [Finset.prod_insert absent, Finset.forall_mem_insert, ← ih hs]
    constructor
    · intro e
      have h1 : f a = 1 := by nlinarith [ha.1, ha.2]
      refine ⟨h1, ?_⟩
      rw [h1, one_mul] at e
      exact e
    · rintro ⟨e1, e2⟩
      rw [e1, e2, one_mul]

/-- The support of the selected pump is the code `F`. -/
theorem pump_ne_zero_iff (C : SeparatedChart P L X) (u v : Fin L.order) :
    X u v ≠ 0 ↔ (C.label u).1 = (C.label v).1 ∧ (C.label u).2.1 = (C.label v).2.1 := by
  rw [C.pump_form u v]
  constructor
  · intro h
    by_contra hn
    rw [ite_eq_right hn, mul_zero] at h
    exact h rfl
  · intro h
    rw [ite_eq_left h]
    exact (mul_pos C.scale_pos (pump_prod_pos C u v)).ne'

/-- The selected pump has constant diagonal `scale`. -/
theorem pump_diag (C : SeparatedChart P L X) (u : Fin L.order) : X u u = C.scale := by
  rw [C.pump_form u u, ite_eq_left ⟨rfl, rfl⟩]
  simp

/-- The twins of the selected pump form the code `E`. -/
theorem pump_row_eq_iff (C : SeparatedChart P L X) (u v : Fin L.order) :
    X u = X v ↔ (C.label u).1 = (C.label v).1 ∧ (C.label u).2.1 = (C.label v).2.1 ∧
      (C.label u).2.2.1 = (C.label v).2.2.1 := by
  constructor
  · intro h
    have e : X u v = C.scale := by rw [congrFun h v, pump_diag C v]
    have hne : X u v ≠ 0 := by rw [e]; exact C.scale_pos.ne'
    obtain ⟨h1, h2⟩ := (pump_ne_zero_iff C u v).mp hne
    refine ⟨h1, h2, ?_⟩
    rw [C.pump_form u v, ite_eq_left ⟨h1, h2⟩] at e
    have hp : (∏ c, (if (C.label u).2.2.1 c = (C.label v).2.2.1 c then 1 else
        C.ρ (C.label u).1 c)) = 1 := by
      have := C.scale_pos
      field_simp at e
      linarith
    have hall : ∀ c, (if (C.label u).2.2.1 c = (C.label v).2.2.1 c then 1 else
        C.ρ (C.label u).1 c) = 1 := fun c =>
      (prod_eq_one_iff_of_mem_Ioc Finset.univ _ (fun c _ => pump_factor_mem C u v c)).mp hp c
        (Finset.mem_univ c)
    funext c
    have := hall c
    by_contra hc
    rw [ite_eq_right hc] at this
    exact (C.ρ_lt_one _ c).ne this
  · rintro ⟨h1, h2, h3⟩
    funext w
    rw [C.pump_form u w, C.pump_form v w, h1, h2, h3]

/-- Cardinality of the colours with prescribed outer and residual labels. -/
theorem card_fClass (C : SeparatedChart P L X) (i : Fin C.h) (p : Fin C.s) :
    Nat.card {b : Fin L.order // (C.label b).1 = i ∧ (C.label b).2.1 = p} = C.h * 2 ^ C.e := by
  have e1 : {b : Fin L.order // (C.label b).1 = i ∧ (C.label b).2.1 = p} ≃
      Cube C.e × Fin C.h :=
    { toFun := fun b => ((C.label b).2.2.1, (C.label b).2.2.2)
      invFun := fun y => ⟨C.label.symm (i, p, y.1, y.2), by simp⟩
      left_inv := fun b => by
        apply Subtype.ext
        apply C.label.injective
        obtain ⟨b, hb1, hb2⟩ := b
        simp only [Equiv.apply_symm_apply]
        ext <;> simp [hb1, hb2]
      right_inv := fun y => by simp }
  rw [Nat.card_congr e1, Nat.card_eq_fintype_card]
  simp [Cube, ZMod.card, mul_comm]

/-- Cardinality of the colours with prescribed outer, residual and active labels. -/
theorem card_eClass (C : SeparatedChart P L X) (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) :
    Nat.card {b : Fin L.order // (C.label b).1 = i ∧ (C.label b).2.1 = p ∧
      (C.label b).2.2.1 = x} = C.h := by
  have e1 : {b : Fin L.order // (C.label b).1 = i ∧ (C.label b).2.1 = p ∧
      (C.label b).2.2.1 = x} ≃ Fin C.h :=
    { toFun := fun b => (C.label b).2.2.2
      invFun := fun a => ⟨C.label.symm (i, p, x, a), by simp⟩
      left_inv := fun b => by
        apply Subtype.ext
        apply C.label.injective
        obtain ⟨b, hb1, hb2, hb3⟩ := b
        simp only [Equiv.apply_symm_apply]
        ext <;> simp [hb1, hb2, hb3]
      right_inv := fun a => by simp }
  rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **The ratio of the selected pump** is `2^e`, `e` the active dimension of
its separated chart. -/
theorem pumpRatio_chart (I1 : ActualNonnegativeClassTheorem) (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) :
    pumpRatio X = 2 ^ C.e := by
  obtain ⟨⟨hpump, hact⟩, hfull, -⟩ := hX
  obtain ⟨E⟩ := nonnegEndpoint_of_classActual I1 hdiag nh hact hpump.1 hpump.2.1 hfull
  let a : Fin L.order := ⟨0, L.order_pos⟩
  have ht : E.t = C.h := by
    rw [← E.twin_width a, ← card_eClass C (C.label a).1 (C.label a).2.1 (C.label a).2.2.1]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun b => by
      rw [pump_row_eq_iff]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩⟩)
  have hs : E.t * 2 ^ E.e = C.h * 2 ^ C.e := by
    rw [← E.supp_width a, ← card_fClass C (C.label a).1 (C.label a).2.1]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun b => by
      rw [pump_ne_zero_iff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩,
        fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩)
  rw [ht] at hs
  have hh : 0 < C.h := by have := C.two_le_h; omega
  have he : 2 ^ E.e = 2 ^ C.e := Nat.eq_of_mul_eq_mul_left hh hs
  rw [E.ratio]
  exact_mod_cast he

/-- **(Lemma 34.2) against the maximum, with one base point.** Let actual
full-row nonnegative positive semidefinite class binaries `D_j` tend to
`D`. A set `S` of colours with pairwise distinct rows of `D` and
`D(x, y) > 0` for all `y ∈ S` has at most `2^e` elements. -/
theorem card_le_of_limit (I1 : ActualNonnegativeClassTheorem) (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) (C : SeparatedChart P L X)
    (Dj : ℕ → Matrix (Fin L.order) (Fin L.order) ℝ) (D : Matrix (Fin L.order) (Fin L.order) ℝ)
    (act : ∀ j, ClassActual P L (Dj j)) (nn : ∀ j u v, 0 ≤ Dj j u v)
    (psd : ∀ j, (Dj j).PosSemidef) (full : ∀ j, FullRow (Dj j))
    (lim : ∀ u v, Tendsto (fun j => Dj j u v) atTop (𝓝 (D u v)))
    (x : Fin L.order) (S : Finset (Fin L.order)) (hpos : ∀ y ∈ S, 0 < D x y)
    (hdist : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → D y ≠ D y') :
    S.card ≤ 2 ^ C.e := by
  classical
  have hNe : Nonempty (Fin L.order) := ⟨⟨0, L.order_pos⟩⟩
  have hratio := pumpRatio_chart I1 hdiag nh hX C
  obtain ⟨-, -, hmax⟩ := hX
  have hwit : ∀ y y', ∃ z, y ∈ S → y' ∈ S → y ≠ y' → D y z ≠ D y' z := by
    intro y y'
    by_cases h : y ∈ S ∧ y' ∈ S ∧ y ≠ y'
    · obtain ⟨z, hz⟩ := Function.ne_iff.mp (hdist y h.1 y' h.2.1 h.2.2)
      exact ⟨z, fun _ _ _ => hz⟩
    · exact ⟨y, fun hy hy' hne => absurd ⟨hy, hy', hne⟩ h⟩
  choose z hz using hwit
  have hev : ∀ᶠ k in atTop, ∀ y y', (y ∈ S → 0 < Dj k x y) ∧
      (y ∈ S → y' ∈ S → y ≠ y' → Dj k y (z y y') ≠ Dj k y' (z y y')) := by
    rw [eventually_all]; intro y
    rw [eventually_all]; intro y'
    refine Eventually.and ?_ ?_
    · by_cases h : y ∈ S
      · exact ((lim x y).eventually (lt_mem_nhds (hpos y h))).mono fun k hk _ => hk
      · exact Eventually.of_forall fun k hy => absurd hy h
    · by_cases h : y ∈ S ∧ y' ∈ S ∧ y ≠ y'
      · have hd := ((lim y (z y y')).sub (lim y' (z y y'))).eventually
          (isOpen_ne.mem_nhds (sub_ne_zero.mpr (hz y y' h.1 h.2.1 h.2.2)))
        exact hd.mono fun k hk _ _ _ => sub_ne_zero.mp hk
      · exact Eventually.of_forall fun k hy hy' hne => absurd ⟨hy, hy', hne⟩ h
  obtain ⟨k, hk⟩ := hev.exists
  obtain ⟨Ek⟩ := nonnegEndpoint_of_classActual I1 hdiag nh (act k) (nn k) (psd k) (full k)
  have hinj : Set.InjOn Ek.φ S := by
    intro y hy y' hy' hφ
    by_contra hne
    have h1 : Ek.supp.r x y := (Ek.supp_iff x y).mp ((hk y y).1 hy).ne'
    have h2 : Ek.supp.r x y' := (Ek.supp_iff x y').mp ((hk y' y').1 hy').ne'
    have h12 : Ek.supp.r y y' := Ek.supp.iseqv.trans (Ek.supp.iseqv.symm h1) h2
    have htw : Dj k y = Dj k y' := (Ek.twin_iff y y').mpr ⟨h12, hφ⟩
    exact (hk y y').2 hy hy' hne (congrFun htw _)
  have hcard : S.card ≤ 2 ^ Ek.e := by
    have := Finset.card_le_card_of_injOn Ek.φ (fun _ _ => Finset.mem_univ _) hinj
    simpa [Cube, ZMod.card] using this
  by_cases hS : S.card ≤ 1
  · exact hS.trans Nat.one_le_two_pow
  · have he : 1 ≤ Ek.e := by
      by_contra h0
      have : Ek.e = 0 := by omega
      rw [this] at hcard
      omega
    have hBpump : IsPump (Dj k) := Ek.isPump (nn k) (psd k) he
    rcases hmax (Dj k) ⟨hBpump, act k⟩ (full k) with h | ⟨h, -⟩
    · rw [Ek.ratio, hratio] at h
      have : 2 ^ Ek.e < 2 ^ C.e := by exact_mod_cast h
      omega
    · rw [Ek.ratio, hratio] at h
      have : 2 ^ Ek.e = 2 ^ C.e := by exact_mod_cast h
      omega

end SymPlGH.Hardness.Ordinary.NoPump
