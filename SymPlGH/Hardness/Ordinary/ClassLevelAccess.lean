module

public import SymPlGH.Hardness.Ordinary.ClassLevel
public import SymPlGH.Hardness.Ordinary.ProductPullback
public import SymPlGH.Hardness.Ordinary.LevelAccess
public import SymPlGH.Structure.Sheet.Extension
public import SymPlGH.Statement.QbarComplexEmbedding
public import SymPlGH.Util.SharedFacts

/-!
# Access of the top level of the chart

Lemmas 31.2 and 31.3 and Section 32 (the realization rule and the plane
constructions over the class interaction): every finite family of exact
adjoinable class matrices, together with the class interaction `H`
(charge one), its conjugate `H̄` (charge minus one) and the class identity
(charge zero), is carried by one binary palette on the class alphabet whose
undirected balanced plane graphs reduce to the public problem of the sheet
(`levelAccess_exactAdjoinable`), and so is every finite family insertable for one
palette carrying the physical edge (`levelAccess_insertable`).

The physical edge is `c β_x β_y H(i(x), i(y))`; scaled by `c⁻¹` it is the
product-charged pullback of `H` with charge one, and the bundle of `h - 1`
parallel edges scaled by `c^{1-h}` is the pullback of `H̄` with charge
minus one. The palette carrying the family, the identity, the scaled edge
and the scaled bundle collapses to the class alphabet by
`uniformProductColourPullbackStructuredFiniteQuery`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact SymPlGH.Hardness.Ordinary.ProductPullback
open scoped Classical ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- Algebraic complex numbers are readings of `Qbar`. -/
theorem exists_qbar_reading {z : ℂ} (hz : IsAlgebraic ℚ z) :
    ∃ γ : Qbar, SymPlGH.Bridge.qbarComplexEmbedding γ = z :=
  SymPlGH.Statement.qbarEmbed_surjective_on_algebraic _ z hz

/-- The palette collapses onto the class alphabet with product charges. -/
theorem ClassPalette.undirected_palette_access (Pal : ClassPalette P) {m : ℕ}
    (labels : Fin m → Fin Pal.b) (placed : ∀ l, Pal.B (labels l) Pal.tag Pal.tag)
    (amplitude : Fin q → Pal.F.Kˣ) (charge : Fin m → ℤ)
    (Y : Fin m → Matrix (Fin L.order) (Fin L.order) Pal.F.K)
    (reads : ∀ l x y, Pal.M (labels l) x y =
      ((amplitude x * amplitude y) ^ charge l : Pal.F.Kˣ).val * Y l (L.rowClass x) (L.rowClass y)) :
    BinaryPaletteAccessU P Pal.F Y charge := by
  obtain ⟨access⟩ := Pal.access
  have domain := constantDomainStructuredFiniteQuery Pal.F.planarHomBasis Pal.M Pal.U Pal.dom Pal.B
    Pal.T labels Pal.tag placed
  have values : (fun l (i j : Pal.dom Pal.tag) => Pal.M (labels l) i.val j.val :
      Fin m → Matrix (Pal.dom Pal.tag) (Pal.dom Pal.tag) Pal.F.K) =
      binaryProductColourPullback (fun x : Pal.dom Pal.tag => L.rowClass x.val)
        (fun x => amplitude x.val) charge Y := by
    funext l i j
    exact reads l i.val j.val
  rw [values] at domain
  exact ⟨access.comp (domain.comp
    (uniformProductColourPullbackStructuredFiniteQuery Pal.F.planarHomBasis
      (fun x : Pal.dom Pal.tag => L.rowClass x.val) (fun x => amplitude x.val) charge L.rowSize
      L.rowSize_pos Pal.card_fibre Y (UndirectedPlaneValid charge)
      (fun g h => ⟨h.1, ProductPullback.incidenceChargeBalanced_of_encoded g h.1.1 charge h.2⟩)))⟩

/-- Roots of unity are algebraic. -/
alias isAlgebraic_of_torsion := SymPlGH.Shared.isAlgebraic_of_torsion

/-- The scale of the lift is algebraic. -/
theorem isAlgebraic_scale (L : OrdLift P) : IsAlgebraic ℚ L.scale := by
  let x := classRep P L ⟨0, L.order_pos⟩
  have hβ := isAlgebraic_of_torsion (L.rowPhase_torsion x)
  have hS := isAlgebraic_of_torsion (L.core_torsion (L.rowClass x) (L.rowClass x))
  have hne : L.rowPhase x * L.rowPhase x * L.core (L.rowClass x) (L.rowClass x) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (phase_ne_zero P L x) (phase_ne_zero P L x)) ?_
    intro h0
    obtain ⟨k, hk, hp⟩ := L.core_torsion (L.rowClass x) (L.rowClass x)
    rw [h0, zero_pow hk.ne'] at hp
    exact zero_ne_one hp
  have e : L.scale = P.field.complexEmbedding (edge P x x) *
      (L.rowPhase x * L.rowPhase x * L.core (L.rowClass x) (L.rowClass x))⁻¹ := by
    have hb := phase_ne_zero P L x
    have hc : L.core (L.rowClass x) (L.rowClass x) ≠ 0 := right_ne_zero_of_mul hne
    rw [edge_entry]
    field_simp
  rw [e]
  exact (P.field.isAlgebraic_complexEmbedding _).mul ((hβ.mul hβ).mul hS).inv

/-- **PaletteInsertable for a palette**: the real matrix `M` on indices is the exact reading of a class
matrix whose pullback the palette carries. -/
def PaletteInsertable (L : OrdLift P) (Pal : ClassPalette P) (M : Matrix (Fin L.order) (Fin L.order) ℝ) :
    Prop :=
  ∃ R : Matrix (Fin L.order) (Fin L.order) Qbar, Pal.Carries (classPullback L R) ∧
    ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = M a b

/-- **Access of an insertable list**: every finite family of matrices insertable for one palette
that carries the edge, with `H` (charge one), `H̄` (charge minus one) and the identity (charge
zero), is carried by a binary palette on indices with access to the problem of `P`. -/
theorem levelAccess_insertable (L : OrdLift P) (Pal : ClassPalette P)
    (hedge : Pal.Carries (edgeQbar P)) :
    LevelAccess P L.core (PaletteInsertable L Pal) := by
  intro n Ts hTs
  choose R hR readR using hTs
  let Cls : Fin (n + 1) → Matrix (Fin L.order) (Fin L.order) Qbar := Fin.cons 1 R
  obtain ⟨Pal₁, ext₁, hone⟩ := ClassAdjoinable.exists_palette L classIdentity_adjoinable Pal hedge
  have h₁ : ∀ j, Pal₁.Carries (classPullback L (Cls j)) := fun j =>
    Fin.cases hone (fun i => ext₁ _ (hR i)) j
  have edge₁ : Pal₁.Carries (edgeQbar P) := ext₁ _ hedge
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
    rw [ιq, valYc]
    simp only [Cls, Fin.cons_succ]
    exact readR i x y
  · intro i
    simp only [charge, Fin.snoc_castSucc]

/-- **The top level of the chart has access** (undirected balance): every
finite family of exact adjoinable class matrices, with `H`, `H̄` and the
identity: one palette carrying the edge carries the whole family, and the
family is insertable for it (`levelAccess_insertable`). -/
theorem levelAccess_exactAdjoinable (L : OrdLift P) :
    LevelAccess P L.core (ExactAdjoinable L) := by
  intro n Ts hTs
  choose R hR readR using hTs
  obtain ⟨Pal, ext, hPal⟩ := ClassPalette.exists_carries_family (fun i => classPullback L (R i))
    (fun i Pal hedge => ClassAdjoinable.exists_palette L (hR i) Pal hedge)
    (initialPalette P) (initialPalette_carries_edge P)
  exact levelAccess_insertable L Pal (ext _ (initialPalette_carries_edge P)) n Ts
    (fun i => ⟨R i, hPal i, readR i⟩)

end SymPlGH.Hardness.Ordinary
