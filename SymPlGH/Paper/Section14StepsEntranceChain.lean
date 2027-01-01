module

public import SymPlGH.Paper.Section14StepsEntranceFan

/-!
# The frames of the strings of the weights, and their legs (Section 14.6, Lemma 14.19; Lemma 14.19)

The string of a weight of the right side is `𝕎^{(3)∨} 𝕎^{(5)∨} ⋯ 𝕎^{(2j+1)∨} 𝕄̂_f` (`chainR`), that of the left
side `𝕎^{(1)} 𝕎^{(-1)} ⋯ 𝕎^{(3-2j)} 𝕄̂_f` (`chainL`). Every factor `𝕎^{(e)}` is framed by the frame of the
range of the squares, and the top by the frame of `𝕄̂_f`:

* `chainFrameR FW FM e k`, `chainFrameL FW FM e k`: the right-nested juxtaposition of `FW^∨` (resp. `FW`),
  `k` times, ending in `FM`;
* `chainK`: the juxtaposition of `k` maps `c` of a colour leg into the factor and of a vector `τ` on the top;
  `bank_chainKR`, `bank_chainKL`: it is realisable when `c` and `τ` are, with the input chart `chartK k`
  of `k` legs, which reads the diagonal `dgK y k` (`chartK_colour`, `chartK_out`);
* `chainK_valueR`, `chainK_valueL`: at the diagonal, for `c(·, y) = κ γ_y v_{cl y}`, the map gives
  `(κ γ_y)^k` times the vector `v_{cl y}^{⊗ k} ⊗ τ` of the string (`chainVecR`, `chainVecL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsEntranceBoxes

open Matrix SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsSquareRange
  SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl]
  {C : Matrix ι ι ℂ} (Q : SquareClasses C Cl) {top : WireType ι}

/-- **The frame of the string of a weight of the right side**: `FW^∨ ⊗ ⋯ ⊗ FW^∨ ⊗ FM`. -/
def chainFrameR (FW : ChargedWire D Cl) (FM : ChargedWire D top.X) :
    ∀ (e : ℤ) (k : ℕ), ChargedWire D (chainR Q e k top).X
  | _, 0 => FM
  | e, k + 1 => prodC FW.dual (chainFrameR FW FM (e + 2) k)

/-- **The frame of the string of a weight of the left side**: `FW ⊗ ⋯ ⊗ FW ⊗ FM`. -/
def chainFrameL (FW : ChargedWire D Cl) (FM : ChargedWire D top.X) :
    ∀ (e : ℤ) (k : ℕ), ChargedWire D (chainL Q e k top).X
  | _, 0 => FM
  | e, k + 1 => prodC FW (chainFrameL FW FM (e - 2) k)

/-- Right-nested powers of a type ending in `Unit`. -/
def IKt (I : Type) : ℕ → Type
  | 0 => Unit
  | k + 1 => I × IKt I k

instance instFintypeIKt (I : Type) [Fintype I] : ∀ k, Fintype (IKt I k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeProd _ _ _ (instFintypeIKt I k)

instance instDecEqIKt (I : Type) [DecidableEq I] : ∀ k, DecidableEq (IKt I k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => @instDecidableEqProd _ _ _ (instDecEqIKt I k)

/-- The diagonal `(y, …, y, ())`. -/
def dgK {I : Type} (y : I) : ∀ k, IKt I k
  | 0 => ()
  | k + 1 => ((y, dgK y k) : I × IKt I k)

/-- The chart of `k` legs, right-nested. -/
def chartK {I : Type} [Fintype I] (H : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ) :
    ∀ k, Matrix (Fin k → Fin l ⊕ Fin r) (IKt I k) ℂ
  | 0 => emptyPacketChart
  | k + 1 => (orderedProductChart H (chartK H k)).submatrix (fun pins => pins ∘ Fin.cast (Nat.add_comm 1 k))
      (Equiv.refl (I × IKt I k))

theorem chartK_colour {I : Type} [Fintype I] [DecidableEq I] (colour : I ↪ Fin l ⊕ Fin r) (y : I) :
    ∀ (k : ℕ) (z : IKt I k), chartK (physicalPinChart (singleHostNumbering colour)) k (fun _ => colour y) z =
      if z = dgK y k then 1 else 0
  | 0, z => by
    cases z
    rfl
  | k + 1, z => by
    obtain ⟨z1, z2⟩ := z
    change orderedProductChart _ (chartK _ k) ((fun _ => colour y) ∘ Fin.cast (Nat.add_comm 1 k)) (z1, z2) = _
    rw [show ((fun _ => colour y) ∘ Fin.cast (Nat.add_comm 1 k) : Fin (1 + k) → Fin l ⊕ Fin r) =
      Fin.append (fun _ : Fin 1 => colour y) (fun _ : Fin k => colour y) from (append_const _).symm,
      oPC_entry, chartK_colour colour y k z2, pin_const]
    change _ = if (z1, z2) = (y, dgK y k) then (1 : ℂ) else 0
    by_cases h1 : z1 = y <;> by_cases h2 : z2 = dgK y k <;> simp [h1, h2, @eq_comm _ y]

theorem chartK_out {I : Type} [Fintype I] [DecidableEq I] (colour : I ↪ Fin l ⊕ Fin r) (x : Fin l ⊕ Fin r)
    (hx : x ∉ Set.range colour) (k : ℕ) (z : IKt I (k + 1)) :
    chartK (physicalPinChart (singleHostNumbering colour)) (k + 1) (fun _ => x) z = 0 := by
  obtain ⟨z1, z2⟩ := z
  change orderedProductChart _ (chartK _ k) ((fun _ => x) ∘ Fin.cast (Nat.add_comm 1 k)) (z1, z2) = _
  rw [show ((fun _ => x) ∘ Fin.cast (Nat.add_comm 1 k) : Fin (1 + k) → Fin l ⊕ Fin r) =
    Fin.append (fun _ : Fin 1 => x) (fun _ : Fin k => x) from (append_const _).symm, oPC_entry, pin_const,
    if_neg (fun e => hx ⟨z1, e.symm⟩), zero_mul]

theorem chartK_out' {I : Type} [Fintype I] [DecidableEq I] (colour : I ↪ Fin l ⊕ Fin r) (x : Fin l ⊕ Fin r)
    (hx : x ∉ Set.range colour) {k : ℕ} (hk : 1 ≤ k) (z : IKt I k) :
    chartK (physicalPinChart (singleHostNumbering colour)) k (fun _ => x) z = 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact chartK_out colour x hx k' z

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The juxtaposition of `k` maps `c` of a colour leg with the vector `τ` of the top (right side). -/
def chainKR (c : Matrix Cl I ℂ) (τ : top.X → ℂ) : ∀ (e : ℤ) (k : ℕ), Matrix (chainR Q e k top).X (IKt I k) ℂ
  | _, 0 => Matrix.of fun z _ => τ z
  | e, k + 1 => (c ⊗ₖ chainKR c τ (e + 2) k : Matrix (Cl × (chainR Q (e + 2) k top).X) (I × IKt I k) ℂ)

/-- The juxtaposition of `k` maps `c` of a colour leg with the vector `τ` of the top (left side). -/
def chainKL (c : Matrix Cl I ℂ) (τ : top.X → ℂ) : ∀ (e : ℤ) (k : ℕ), Matrix (chainL Q e k top).X (IKt I k) ℂ
  | _, 0 => Matrix.of fun z _ => τ z
  | e, k + 1 => (c ⊗ₖ chainKL c τ (e - 2) k : Matrix (Cl × (chainL Q (e - 2) k top).X) (I × IKt I k) ℂ)

/-- **The legs of the string of a right weight are realisable.** -/
theorem bank_chainKR {sd : Bool} {cC : D.residuePalette.PortCurrent} {H : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ}
    (FW : ChargedWire D Cl) (FM : ChargedWire D top.X) {c : Matrix Cl I ℂ}
    (hc : c ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) FW.dual.word (fun _ => cC) FW.dual.cur H
      FW.dual.chart) {τ : top.X → ℂ}
    (hτ : (Matrix.of fun z (_ : Unit) => τ z) ∈ D.residuePalette.currentCodeMapBank (Fin.elim0 : Fin 0 → Bool)
      FM.word Fin.elim0 FM.cur emptyPacketChart FM.chart) :
    ∀ (e : ℤ) (k : ℕ), chainKR Q c τ e k ∈ D.residuePalette.currentCodeMapBank (fun _ : Fin k => sd)
      (chainFrameR Q FW FM e k).word (fun _ => cC) (chainFrameR Q FW FM e k).cur (chartK H k)
      (chainFrameR Q FW FM e k).chart
  | e, 0 => by
    have h := D.residuePalette.currentCodeMapBank_recastCuts hτ rfl rfl (u' := fun _ : Fin 0 => sd)
      (v' := FM.word) (p' := fun _ => cC) (q' := FM.cur) (funext fun i => i.elim0) rfl
      (funext fun i => i.elim0) rfl (Equiv.refl Unit) (Equiv.refl _) (A' := chartK H 0) (B' := FM.chart)
      (by ext; rfl) (by ext; rfl)
    exact h
  | e, k + 1 => by
    have h := D.residuePalette.currentCodeMapBank_parallel hc (bank_chainKR FW FM hc hτ (e + 2) k)
    have h2 := D.residuePalette.currentCodeMapBank_recastCuts h (Nat.add_comm k 1) rfl
      (u' := fun _ : Fin (k + 1) => sd) (v' := (chainFrameR Q FW FM e (k + 1)).word) (p' := fun _ => cC)
      (q' := (chainFrameR Q FW FM e (k + 1)).cur) (by rw [append_const]; rfl) rfl (by rw [append_const]; rfl) rfl
      (Equiv.refl _) (Equiv.refl _) (A' := chartK H (k + 1)) (B' := (chainFrameR Q FW FM e (k + 1)).chart)
      rfl (by ext; rfl)
    exact h2

/-- **The legs of the string of a left weight are realisable.** -/
theorem bank_chainKL {sd : Bool} {cC : D.residuePalette.PortCurrent} {H : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ}
    (FW : ChargedWire D Cl) (FM : ChargedWire D top.X) {c : Matrix Cl I ℂ}
    (hc : c ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) FW.word (fun _ => cC) FW.cur H FW.chart)
    {τ : top.X → ℂ}
    (hτ : (Matrix.of fun z (_ : Unit) => τ z) ∈ D.residuePalette.currentCodeMapBank (Fin.elim0 : Fin 0 → Bool)
      FM.word Fin.elim0 FM.cur emptyPacketChart FM.chart) :
    ∀ (e : ℤ) (k : ℕ), chainKL Q c τ e k ∈ D.residuePalette.currentCodeMapBank (fun _ : Fin k => sd)
      (chainFrameL Q FW FM e k).word (fun _ => cC) (chainFrameL Q FW FM e k).cur (chartK H k)
      (chainFrameL Q FW FM e k).chart
  | e, 0 => by
    have h := D.residuePalette.currentCodeMapBank_recastCuts hτ rfl rfl (u' := fun _ : Fin 0 => sd)
      (v' := FM.word) (p' := fun _ => cC) (q' := FM.cur) (funext fun i => i.elim0) rfl
      (funext fun i => i.elim0) rfl (Equiv.refl Unit) (Equiv.refl _) (A' := chartK H 0) (B' := FM.chart)
      (by ext; rfl) (by ext; rfl)
    exact h
  | e, k + 1 => by
    have h := D.residuePalette.currentCodeMapBank_parallel hc (bank_chainKL FW FM hc hτ (e - 2) k)
    have h2 := D.residuePalette.currentCodeMapBank_recastCuts h (Nat.add_comm k 1) rfl
      (u' := fun _ : Fin (k + 1) => sd) (v' := (chainFrameL Q FW FM e (k + 1)).word) (p' := fun _ => cC)
      (q' := (chainFrameL Q FW FM e (k + 1)).cur) (by rw [append_const]; rfl) rfl (by rw [append_const]; rfl) rfl
      (Equiv.refl _) (Equiv.refl _) (A' := chartK H (k + 1)) (B' := (chainFrameL Q FW FM e (k + 1)).chart)
      rfl (by ext; rfl)
    exact h2

theorem chainK_valueR (c : Matrix Cl I ℂ) (τ : top.X → ℂ) (κ : ℂ) (γ : I → ℂ) (cl : I → Cl) (v : Cl → Cl → ℂ)
    (hc : ∀ J y, c J y = κ * γ y * v (cl y) J) (y : I) :
    ∀ (e : ℤ) (k : ℕ) (ζ : (chainR Q e k top).X),
      chainKR Q c τ e k ζ (dgK y k) = (κ * γ y) ^ k * chainVecR Q (v (cl y)) τ e k ζ
  | e, 0, ζ => by simp [chainKR, chainVecR, dgK]; rfl
  | e, k + 1, ζ => by
    obtain ⟨a, ζ'⟩ := ζ
    have e1 := chainK_valueR c τ κ γ cl v hc y (e + 2) k ζ'
    have e2 := hc a y
    change c a y * chainKR Q c τ (e + 2) k ζ' (dgK y k) =
      (κ * γ y) ^ (k + 1) * (v (cl y) a * chainVecR Q (v (cl y)) τ (e + 2) k ζ')
    rw [e1, e2, pow_succ]
    ring

theorem chainK_valueL (c : Matrix Cl I ℂ) (τ : top.X → ℂ) (κ : ℂ) (γ : I → ℂ) (cl : I → Cl) (v : Cl → Cl → ℂ)
    (hc : ∀ J y, c J y = κ * γ y * v (cl y) J) (y : I) :
    ∀ (e : ℤ) (k : ℕ) (ζ : (chainL Q e k top).X),
      chainKL Q c τ e k ζ (dgK y k) = (κ * γ y) ^ k * chainVecL Q (v (cl y)) τ e k ζ
  | e, 0, ζ => by simp [chainKL, chainVecL, dgK]; rfl
  | e, k + 1, ζ => by
    obtain ⟨a, ζ'⟩ := ζ
    have e1 := chainK_valueL c τ κ γ cl v hc y (e - 2) k ζ'
    have e2 := hc a y
    change c a y * chainKL Q c τ (e - 2) k ζ' (dgK y k) =
      (κ * γ y) ^ (k + 1) * (v (cl y) a * chainVecL Q (v (cl y)) τ (e - 2) k ζ')
    rw [e1, e2, pow_succ]
    ring

theorem chainVecR_smul (v : Cl → ℂ) (w : top.X → ℂ) (a : ℂ) :
    ∀ (e : ℤ) (k : ℕ) (ζ : (chainR Q e k top).X), chainVecR Q v (a • w) e k ζ = a * chainVecR Q v w e k ζ
  | e, 0, ζ => rfl
  | e, k + 1, ζ => by
    obtain ⟨x, ζ'⟩ := ζ
    change v x * chainVecR Q v (a • w) (e + 2) k ζ' = a * (v x * chainVecR Q v w (e + 2) k ζ')
    rw [chainVecR_smul v w a (e + 2) k ζ']
    ring

theorem chainVecL_smul (v : Cl → ℂ) (w : top.X → ℂ) (a : ℂ) :
    ∀ (e : ℤ) (k : ℕ) (ζ : (chainL Q e k top).X), chainVecL Q v (a • w) e k ζ = a * chainVecL Q v w e k ζ
  | e, 0, ζ => rfl
  | e, k + 1, ζ => by
    obtain ⟨x, ζ'⟩ := ζ
    change v x * chainVecL Q v (a • w) (e - 2) k ζ' = a * (v x * chainVecL Q v w (e - 2) k ζ')
    rw [chainVecL_smul v w a (e - 2) k ζ']
    ring

section Weight

variable {D : FramedProductData P R} (S : WireSystem C) (Fr : S.Framing D) (t : S.T × Bool)

/-- **The box `w_f` is realisable**, from the legs `b` into the dual class wire and `K` into the string of the
weight (input chart `AK` reading the diagonal `dg`), with `b(·, y) = λ γ_y g_{cl y}`,
`K(·, dg y) = ρ_y h_{cl y}` and `γ_y^j ρ_y = ρ₀`. -/
theorem realisable_weightBox_of (colour : I ↪ Fin l ⊕ Fin r) (sd : Bool) {cB cC : D.residuePalette.PortCurrent}
    (b : Matrix (S.wt t).X I ℂ)
    (hb : b ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) (Fr.frameOf t).dual.word (fun _ => cB)
      (Fr.frameOf t).dual.cur (physicalPinChart (singleHostNumbering colour)) (Fr.frameOf t).dual.chart)
    (j m : ℕ) (hj : j = m + 1) (Z : WireType ι) (E : ChargedWire D Z.X) {IK : Type} [Fintype IK] [DecidableEq IK]
    (AK : Matrix (Fin j → Fin l ⊕ Fin r) IK ℂ) (dg : I → IK)
    (hdiag : ∀ y z, AK (fun _ => colour y) z = if z = dg y then 1 else 0)
    (hoff : ∀ x, x ∉ Set.range colour → ∀ z, AK (fun _ => x) z = 0) (K : Matrix Z.X IK ℂ)
    (hK : K ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) E.word (fun _ => cC) E.cur AK E.chart)
    (neutral : D.residuePalette.CurrentNeutral sd ((m + 1) • cB + (m + 1) • cC))
    (c₀ : ℂ) (hc₀ : c₀ ≠ 0) (g : Cl → (S.wt t).X → ℂ) (cl : I → Cl) (γ ρ : I → ℂ) (lb ρ₀ T : ℂ)
    (hlb : lb ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hT : T ≠ 0) (hv : Cl → Z.X → ℂ)
    (hb' : ∀ μ y, b μ y = lb * γ y * g (cl y) μ) (hK' : ∀ ζ y, K ζ (dg y) = ρ y * hv (cl y) ζ)
    (phase : ∀ y, γ y ^ j * ρ y = ρ₀) (fib : ∀ F : Cl → ℂ, ∑ y, F (cl y) = T * ∑ J, F J)
    (pf : List.replicate j t ≠ []) :
    RealisableVector (prodC (Fr.stringFrame (List.replicate j t) pf).dual E) (weightBox S t c₀ g j Z hv) := by
  subst hj
  have key : ∀ (n : ℕ) (e : n = m + 1) (pf : List.replicate n t ≠ []),
      RealisableVector (prodC (Fr.stringFrame (List.replicate n t) pf).dual E)
        (fun p => ∑ y, powVec S t (fun x => b x y) n p.1 * K p.2 (dg y)) := by
    intro n e pf
    subst e
    exact realisable_fan2 S Fr t colour sd b hb m E AK dg hdiag hoff K hK neutral pf
  have κne : lb ^ (m + 1) * ρ₀ * T / c₀ ^ (m + 1) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hlb) hρ₀) hT) (pow_ne_zero _ hc₀)
  have v := realisableVector_smul (key (m + 1) rfl pf) (lb ^ (m + 1) * ρ₀ * T / c₀ ^ (m + 1))⁻¹ (inv_ne_zero κne)
  refine Eq.mpr (congrArg (RealisableVector _) ?_) v
  funext p
  obtain ⟨μ, ζ⟩ := p
  change ∑ I, c₀ ^ (m + 1) * powVec S t (g I) (m + 1) μ * hv I ζ =
    (lb ^ (m + 1) * ρ₀ * T / c₀ ^ (m + 1))⁻¹ * ∑ y, powVec S t (fun x => b x y) (m + 1) μ * K ζ (dg y)
  have e : ∀ y, (fun x => b x y) = (lb * γ y) • g (cl y) := fun y => funext fun x => by
    rw [hb', Pi.smul_apply, smul_eq_mul]
  have main : ∀ (μ : (S.wire (List.replicate (m + 1) t)).X) (ζ : Z.X),
      ∑ I, c₀ ^ (m + 1) * powVec S t (g I) (m + 1) μ * hv I ζ =
        (lb ^ (m + 1) * ρ₀ * T / c₀ ^ (m + 1))⁻¹ * ∑ y, powVec S t (fun x => b x y) (m + 1) μ * K ζ (dg y) := by
    intro μ ζ
    have term : ∀ y, powVec S t (fun x => b x y) (m + 1) μ * K ζ (dg y) =
        (lb ^ (m + 1) * ρ₀) * (powVec S t (g (cl y)) (m + 1) μ * hv (cl y) ζ) := fun y => by
      rw [e, powVec_smul, hK', mul_pow, ← phase y]
      ring
    simp only [term]
    rw [← Finset.mul_sum, fib (fun J => powVec S t (g J) (m + 1) μ * hv J ζ)]
    field_simp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    ring
  exact main μ ζ

end Weight

section Fields

variable {D : FramedProductData P R} (S : WireSystem C) (Fr : S.Framing D) (t : S.T × Bool)

/-- **(E2)** in the form of the field of `HoldsWeights`. -/
theorem E2_field (h : ℕ) (c : ℂ) (g d : Cl → (S.wt t).X → ℂ)
    (dual : ∀ I I', ∑ ξ, g I ξ * d I' ξ = if I = I' then 1 else 0) (cl : ι → Cl) (α : ι → ℂ)
    (roots : ∀ x, α x ^ h = 1) (u : ι → (S.wt t).X → ℂ) (hu : ∀ x, u x = (c * α x) • g (cl x)) :
    ∀ j, 1 ≤ j → j ≤ h → ∀ x (μ : (S.wire (List.replicate 1 t)).X)
      (ν : (S.wire (List.replicate (prevHalf h j) t)).X),
      ∑ ξ, powVec S t (u x) j ξ * splitBox S t h c g d j (ξ, μ, ν) =
        powVec S t (u x) 1 μ * powVec S t (u x) (prevHalf h j) ν :=
  fun j hj _ x μ ν => split_entrance S t h c g d dual cl α roots u hu j hj x μ ν

/-- **(E3)** for the left side, in the form of the field of `HoldsWeights`. -/
theorem E3L_field {W : Type} (c : ℂ) (g : Cl → (S.wt t).X → ℂ) (cl : ι → Cl) (α : ι → ℂ)
    (u : ι → (S.wt t).X → ℂ) (hu : ∀ x, u x = (c * α x) • g (cl x)) (jw : W → ℕ) (rd : W → S.RL)
    (hv : ∀ w, Cl → (S.wire (S.stringL (rd w))).X → ℂ) (f : W → ι → ℂ)
    (hk : ∀ w x I, ∑ ζ, hv w I ζ * S.readL (rd w) x ζ = α x ^ jw w * f w x * if cl x = I then 1 else 0) :
    ∀ w x (μ : (S.wire (List.replicate (jw w) t)).X),
      ∑ ζ, weightBox S t c g (jw w) (S.wire (S.stringL (rd w))) (hv w) (μ, ζ) * S.readL (rd w) x ζ =
        f w x * powVec S t (u x) (jw w) μ :=
  fun w x μ => weight_entrance S t c g cl α u hu (jw w) _ (hv w) (S.readL (rd w)) (f w) (hk w) x μ

/-- **(E3)** for the right side, in the form of the field of `HoldsWeights`. -/
theorem E3R_field {W : Type} (c : ℂ) (g : Cl → (S.wt t).X → ℂ) (cl : ι → Cl) (α : ι → ℂ)
    (u : ι → (S.wt t).X → ℂ) (hu : ∀ x, u x = (c * α x) • g (cl x)) (jw : W → ℕ) (rd : W → S.RR)
    (hv : ∀ w, Cl → (S.wire (S.stringR (rd w))).X → ℂ) (f : W → ι → ℂ)
    (hk : ∀ w x I, ∑ ζ, hv w I ζ * S.readR (rd w) x ζ = α x ^ jw w * f w x * if cl x = I then 1 else 0) :
    ∀ w x (μ : (S.wire (List.replicate (jw w) t)).X),
      ∑ ζ, weightBox S t c g (jw w) (S.wire (S.stringR (rd w))) (hv w) (μ, ζ) * S.readR (rd w) x ζ =
        f w x * powVec S t (u x) (jw w) μ :=
  fun w x μ => weight_entrance S t c g cl α u hu (jw w) _ (hv w) (S.readR (rd w)) (f w) (hk w) x μ

/-- **The realisability of the boxes `s_j`** in the form of the field of `HoldsWeights`. -/
theorem realSplit_field [Nonempty (S.wt t).X] (colour : I ↪ Fin l ⊕ Fin r) (sd : Bool)
    {cA cB : D.residuePalette.PortCurrent} (a b : Matrix (S.wt t).X I ℂ)
    (ha : a ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) (Fr.frameOf t).word (fun _ => cA)
      (Fr.frameOf t).cur (physicalPinChart (singleHostNumbering colour)) (Fr.frameOf t).chart)
    (hb : b ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) (Fr.frameOf t).dual.word (fun _ => cB)
      (Fr.frameOf t).dual.cur (physicalPinChart (singleHostNumbering colour)) (Fr.frameOf t).dual.chart)
    (h m : ℕ) (hm : h = m + 1) (neutral : D.residuePalette.CurrentNeutral sd (cA + cB + (m + 1) • cB))
    (c : ℂ) (hc : c ≠ 0) (g d : Cl → (S.wt t).X → ℂ) (cl : I → Cl) (γ : I → ℂ) (la lb T : ℂ)
    (hla : la ≠ 0) (hlb : lb ≠ 0) (hT : T ≠ 0)
    (hb' : ∀ μ y, b μ y = lb * γ y * g (cl y) μ) (ha' : ∀ ξ y, a ξ y = la * star (γ y) * d (cl y) ξ)
    (unit : ∀ y, star (γ y) * γ y = 1) (roots : ∀ y, γ y ^ h = 1)
    (fib : ∀ F : Cl → ℂ, ∑ y, F (cl y) = T * ∑ J, F J) :
    ∀ j (_ : 1 ≤ j) (_ : j ≤ h) (pf1 : List.replicate j t ≠ []) (pf2 : List.replicate 1 t ≠ [])
      (pf3 : List.replicate (prevHalf h j) t ≠ []),
      RealisableVector (prodC (Fr.stringFrame (List.replicate j t) pf1)
        (prodC (Fr.stringFrame (List.replicate 1 t) pf2).dual (Fr.stringFrame (List.replicate (prevHalf h j) t) pf3).dual))
        (splitBox S t h c g d j)
  | 0, hj, _, _, _, _ => absurd hj (by omega)
  | 1, _, _, _, _, pf3 =>
    realisable_splitOne_of S Fr t colour sd a b ha hb h m hm neutral c hc g d cl γ la lb T hla hlb hT hb' ha' unit
      roots fib pf3
  | n + 2, _, _, _, _, pf3 => realisable_splitCup S Fr t n (prevHalf h (n + 2)) (prevHalf_add_two h n) pf3

end Fields

end SymPlGH.Paper.StepsEntranceBoxes
