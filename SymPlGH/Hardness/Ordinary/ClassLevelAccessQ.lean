module

public import SymPlGH.Hardness.Ordinary.ClassLevelAccess

/-!
# Access of class labels with complex readings

Lemmas 31.2 and 31.3 and Section 32 (the realization rule and the plane
constructions over the class interaction), Section 18. Every finite
family of adjoinable class matrices, read in `Qbar` (complex readings
allowed), together with the class interaction `H` (charge one), its
conjugate `H̄` (charge minus one) and the class identity (charge zero), is
carried by one binary palette on the class alphabet whose undirected
balanced plane graphs reduce to the public problem of the sheet
(`levelAccess_classAdjoinable`). The proof is that of
`levelAccess_exactAdjoinable` with the readings kept in `Qbar`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact SymPlGH.Hardness.Ordinary.ProductPullback
open scoped Classical ComplexConjugate

variable {q : ℕ} {P : Presentation q}

/-- **Access of finitely many adjoinable class matrices with complex
readings**, with `H`, `H̄` and the identity. -/
theorem levelAccess_classAdjoinable (L : OrdLift P) {n : ℕ}
    (R : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar) (hR : ∀ i, ClassAdjoinable L (R i)) :
    ∃ (F : ExactFieldPresentation) (b : ℕ) (M : Fin b → Matrix (Fin L.order) (Fin L.order) F.K)
      (charge : Fin b → ℤ) (one hp hm : Fin b) (lab : Fin n → Fin b),
      BinaryPaletteAccessU P F M charge ∧
      (∀ x y, M one x y = if x = y then 1 else 0) ∧ charge one = 0 ∧
      (∀ x y, F.complexEmbedding (M hp x y) = L.core x y) ∧ charge hp = 1 ∧
      (∀ x y, F.complexEmbedding (M hm x y) = conj (L.core x y)) ∧ charge hm = -1 ∧
      (∀ i x y, F.intoQbar (M (lab i) x y) = R i x y) ∧ ∀ i, charge (lab i) = 0 := by
  let Cls : Fin (n + 1) → Matrix (Fin L.order) (Fin L.order) Qbar := Fin.cons 1 R
  have hCls : ∀ j, ClassAdjoinable L (Cls j) := fun j =>
    Fin.cases classIdentity_adjoinable (fun i => hR i) j
  obtain ⟨Pal₁, ext₁, h₁⟩ := ClassPalette.exists_carries_family (fun j => classPullback L (Cls j))
    (fun j Pal hedge => ClassAdjoinable.exists_palette L (hCls j) Pal hedge)
    (initialPalette P) (initialPalette_carries_edge P)
  have edge₁ : Pal₁.Carries (edgeQbar P) := ext₁ _ (initialPalette_carries_edge P)
  have h2 : 2 ≤ L.period := L.toPeriodicLift.two_le_period
  have hpos : 0 < L.period := L.toPeriodicLift.period_pos
  obtain ⟨Pal₂, ext₂, bundle₂⟩ := Pal₁.exists_carries_edgePower edge₁ (L.period - 2)
  obtain ⟨γc, hγc⟩ := exists_qbar_reading (isAlgebraic_scale L)
  obtain ⟨Pal₃, ext₃, hp₃⟩ := Pal₂.exists_smul (ext₂ _ edge₁) γc⁻¹
  obtain ⟨Pal₄, ext₄, hm₄⟩ := Pal₃.exists_smul (ext₃ _ bundle₂) (γc⁻¹ ^ (L.period - 1))
  choose γβ hγβ using fun x => exists_qbar_reading (isAlgebraic_of_torsion (L.rowPhase_torsion x))
  obtain ⟨Pal₅, ext₅, hβ₅⟩ := Pal₄.exists_extendConstants (Finset.univ.image γβ)
  choose βK hβK using fun x => hβ₅ (γβ x) (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have cls₅ : ∀ j, Pal₅.Carries (classPullback L (Cls j)) := fun j =>
    (ext₂.trans (ext₃.trans (ext₄.trans ext₅))) _ (h₁ j)
  obtain ⟨lp, hlp, readp⟩ := (ext₄.trans ext₅) _ hp₃
  obtain ⟨lm, hlm, readm⟩ := ext₅ _ hm₄
  choose lc hlc Yc readYc valYc using fun j => Pal₅.exists_classRead (cls₅ j)
  let ι := Pal₅.F.complexEmbedding
  have ιq (k : Pal₅.F.K) : ι k = SymPlGH.Bridge.qbarComplexEmbedding (Pal₅.F.intoQbar k) := rfl
  have ιβ (x : Fin q) : ι (βK x) = L.rowPhase x := by rw [ιq, hβK, hγβ]
  have βne (x : Fin q) : βK x ≠ 0 := fun e => phase_ne_zero P L x (by rw [← ιβ, e, map_zero])
  have scale0 : L.scale ≠ 0 := L.scale_ne_zero
  have edge_c (x y : Fin q) : SymPlGH.Bridge.qbarComplexEmbedding (edgeQbar P x y) =
      L.scale * L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y) :=
    edge_entry P L x y
  have ιp (x y : Fin q) : ι (Pal₅.M lp x y) =
      L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y) := by
    rw [ιq, readp, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hγc, edge_c]
    field_simp
  have phaseInv (x : Fin q) : L.rowPhase x ^ (L.period - 1) = (L.rowPhase x)⁻¹ := by
    have h1 := phase_pow_period P L x
    rw [← Nat.sub_add_cancel hpos, pow_succ] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have core_conj (a b : Fin L.order) : L.core a b ^ (L.period - 1) = conj (L.core a b) :=
    (star_eq_pow_pred_of_torsion hpos (OrdinaryLift.core_torsion' (M := edge P) L a b)).symm
  have ιm (x y : Fin q) : ι (Pal₅.M lm x y) =
      (L.rowPhase x)⁻¹ * (L.rowPhase y)⁻¹ * conj (L.core (L.rowClass x) (L.rowClass y)) := by
    rw [ιq, readm]
    show SymPlGH.Bridge.qbarComplexEmbedding (γc⁻¹ ^ (L.period - 1) * edgeQbar P x y ^ (L.period - 2 + 1)) = _
    rw [map_mul, map_pow, map_inv₀, hγc, map_pow, edge_c, show L.period - 2 + 1 = L.period - 1 by omega, mul_pow, mul_pow, mul_pow,
      phaseInv, phaseInv, core_conj]
    have := phase_ne_zero P L x
    have := phase_ne_zero P L y
    have := pow_ne_zero (L.period - 1) scale0
    field_simp
    rw [← mul_pow, one_div_mul_cancel scale0, one_pow, one_mul]
  let amp : Fin q → Pal₅.F.Kˣ := fun x => Units.mk0 (βK x) (βne x)
  let rep := classRep P L
  let Yp : Matrix (Fin L.order) (Fin L.order) Pal₅.F.K :=
    fun a b => Pal₅.M lp (rep a) (rep b) * (βK (rep a) * βK (rep b))⁻¹
  let Ym : Matrix (Fin L.order) (Fin L.order) Pal₅.F.K :=
    fun a b => Pal₅.M lm (rep a) (rep b) * (βK (rep a) * βK (rep b))
  have ιYp (a b : Fin L.order) : ι (Yp a b) = L.core a b := by
    simp only [Yp, map_mul, map_inv₀, ιp, ιβ, rep, classRep_spec]
    have := phase_ne_zero P L (classRep P L a)
    have := phase_ne_zero P L (classRep P L b)
    field_simp
  have ιYm (a b : Fin L.order) : ι (Ym a b) = conj (L.core a b) := by
    simp only [Ym, map_mul, ιm, ιβ, rep, classRep_spec]
    have := phase_ne_zero P L (classRep P L a)
    have := phase_ne_zero P L (classRep P L b)
    field_simp
  let m := n + 1 + 1 + 1
  let Yfam : Fin m → Matrix (Fin L.order) (Fin L.order) Pal₅.F.K :=
    Fin.snoc (α := fun _ => Matrix (Fin L.order) (Fin L.order) Pal₅.F.K)
      (Fin.snoc (α := fun _ => Matrix (Fin L.order) (Fin L.order) Pal₅.F.K) Yc Yp) Ym
  let labels : Fin m → Fin Pal₅.b :=
    Fin.snoc (α := fun _ => Fin Pal₅.b) (Fin.snoc (α := fun _ => Fin Pal₅.b) lc lp) lm
  let charge : Fin m → ℤ :=
    Fin.snoc (α := fun _ => ℤ) (Fin.snoc (α := fun _ => ℤ) (fun _ => 0) 1) (-1)
  have placed (l : Fin m) : Pal₅.B (labels l) Pal₅.tag Pal₅.tag := by
    refine Fin.lastCases ?_ (fun l => Fin.lastCases ?_ (fun j => ?_) l) l
    · simpa only [labels, Fin.snoc_last] using hlm
    · simpa only [labels, Fin.snoc_castSucc, Fin.snoc_last] using hlp
    · simpa only [labels, Fin.snoc_castSucc] using hlc j
  have reads (l : Fin m) (x y : Fin q) : Pal₅.M (labels l) x y =
      ((amp x * amp y) ^ charge l : Pal₅.F.Kˣ).val * Yfam l (L.rowClass x) (L.rowClass y) := by
    refine Fin.lastCases ?_ (fun l => Fin.lastCases ?_ (fun j => ?_) l) l
    · simp only [labels, charge, Yfam, Fin.snoc_last]
      apply Pal₅.F.complexEmbedding.injective
      change ι _ = ι _
      rw [ιm, map_mul]
      simp only [zpow_neg, zpow_one, Units.val_inv_eq_inv_val, Units.val_mul, amp, Units.val_mk0,
        map_inv₀, map_mul, ιβ, Ym, rep, ιm, classRep_spec]
      have := phase_ne_zero P L x
      have := phase_ne_zero P L y
      have := phase_ne_zero P L (classRep P L (L.rowClass x))
      have := phase_ne_zero P L (classRep P L (L.rowClass y))
      field_simp
    · simp only [labels, charge, Yfam, Fin.snoc_castSucc, Fin.snoc_last]
      apply Pal₅.F.complexEmbedding.injective
      change ι _ = ι _
      rw [ιp, map_mul]
      simp only [zpow_one, Units.val_mul, amp, Units.val_mk0, map_mul, ιβ, Yp, rep, ιp,
        map_inv₀, classRep_spec]
      have := phase_ne_zero P L (classRep P L (L.rowClass x))
      have := phase_ne_zero P L (classRep P L (L.rowClass y))
      field_simp
    · simp only [labels, charge, Yfam, Fin.snoc_castSucc, zpow_zero, Units.val_one, one_mul]
      exact readYc j x y
  refine ⟨Pal₅.F, m, Yfam, charge, Fin.castSucc (Fin.castSucc 0),
    Fin.castSucc (Fin.last (n + 1)), Fin.last (n + 1 + 1),
    fun i => Fin.castSucc (Fin.castSucc i.succ),
    Pal₅.undirected_palette_access labels placed amp charge Yfam reads, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [Yfam, Fin.snoc_castSucc]
    apply Pal₅.F.intoQbar.injective
    rw [valYc]
    simp only [Cls, Fin.cons_zero, Matrix.one_apply]
    split_ifs <;> simp
  · simp [charge]
  · intro x y
    simp only [Yfam, Fin.snoc_castSucc, Fin.snoc_last]
    exact ιYp x y
  · simp [charge]
  · intro x y
    simp only [Yfam, Fin.snoc_last]
    exact ιYm x y
  · simp [charge]
  · intro i x y
    simp only [Yfam, Fin.snoc_castSucc]
    rw [valYc]
    simp only [Cls, Fin.cons_succ]
  · intro i
    simp only [charge, Fin.snoc_castSucc]

end SymPlGH.Hardness.Ordinary
