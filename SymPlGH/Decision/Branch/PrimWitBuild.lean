module

public import SymPlGH.Decision.Branch.PrimWitFacts
public import SymPlGH.Decision.Branch.PrimMatch

/-!
# The finite tests of Lemma 45.1 hold at the outcome of the necessity

Lemma 45.1 with the period `N = Spec.tExp c` of Theorem 45.2: the choices of
the dephased datum with the split, the moment laws and the quadratic marks of the necessity
pass every finite test (`buildFacts_witIn`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.Arithmetic PlanarCounting.Statement SymPlGH.TwoSorted
open scoped ComplexConjugate

variable {F : ExactFieldPresentation} {l r q m n : ℕ} {B : Fin l → Fin r → F.K} {c : SheetCode}
  {L : List ℝ}

/-- **The finite tests of Lemma 45.1 hold at the outcome of the necessity.** -/
theorem buildFacts_witIn (hL : List.Forall₂ RealTest.Describes c.vars L)
    (memB : ∀ x y, F.complexEmbedding (B x y) ∈ genField L) (nzB : ∀ x y, B x y ≠ 0)
    (hl : 0 < l) (hr : 0 < r) (hq : 0 < q)
    (D : TwinPhaseCompletionData F l r q q) (κ : F.K)
    (cls0L : D.leftClass ⟨0, hl⟩ = ⟨0, hq⟩) (cls0R : D.rightClass ⟨0, hr⟩ = ⟨0, hq⟩)
    (rowOne : ∀ b, D.core ⟨0, hq⟩ b = 1) (colOne : ∀ a, D.core a ⟨0, hq⟩ = 1)
    (κne : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) * D.rightPhase y))
    (lrep : Fin q → Fin l) (rrep : Fin q → Fin r)
    (repL : ∀ i, D.leftClass (lrep i) = i) (repR : ∀ j, D.rightClass (rrep j) = j)
    (row col : Fin q ≃ Fin m × Fin n)
    (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oP t : ℕ) (oPodd : Odd oP)
    (tensor : ∀ i j, D.core i j = A (row i).1 (col j).1 * C (row i).2 (col j).2)
    (outer : ∀ i j, A i j ^ oP = 1) (inner : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadC : (C.map F.complexEmbedding).IsHadamard) (oddG : Odd (Nat.card G))
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oP * 2 ^ t) = 1)
    (laws : D.MomentLaws row col oddRows oddColumns oP t)
    (quadL : ∀ (d : ℕ) (b : Fin n), SymPlGH.Core.GroupCopyEasyMark (fun a : Additive G =>
      F.complexEmbedding (D.normalizedMomentAt false d (row.symm (oddRows.symm a.toMul, b))) ^ (2 ^ t)))
    (quadR : ∀ (d : ℕ) (b : Fin n), SymPlGH.Core.GroupCopyEasyMark (fun a : Additive (G →* ℂˣ) =>
      F.complexEmbedding (D.normalizedMomentAt true d (col.symm (oddColumns.symm a.toMul, b))) ^ (2 ^ t))) :
    BuildFacts B (wI hl hr hq D lrep rrep row col (c := c)) := by
  have inj : Function.Injective F.complexEmbedding := F.complexEmbedding.injective
  have hN := tExp_pos c
  have hoP : 0 < oP := oPodd.pos
  have core_eq : ∀ i j : Fin q, (wI hl hr hq D lrep rrep row col (c := c)).core B i j = D.core i j :=
    core_wI hl hr hq D κ cls0L cls0R rowOne colOne κne scaled lrep rrep repL repR row col
  have memC : ∀ i j : Fin q, F.complexEmbedding (D.core i j) ∈ genField L := fun i j => by
    have := mem_core memB hl hr hq D lrep rrep row col (c := c) i j
    rwa [core_eq] at this
  -- the split at the class `0`
  set p₀ := row ⟨0, hq⟩
  set k₀ := col ⟨0, hq⟩
  have unitAC : ∀ (α : F.K) (γ : F.K), α ^ oP = 1 → γ ^ (2 ^ t) = 1 → α * γ = 1 → α = 1 := by
    intro α γ h1 h2 h3
    have hγ : γ = α⁻¹ := by
      have hα : α ≠ 0 := by rintro rfl; simp at h3
      field_simp; rw [mul_comm]; exact h3
    have h4 : α ^ (2 ^ t) = 1 := by rw [hγ, inv_pow, inv_eq_one] at h2; exact h2
    have hc : Nat.Coprime oP (2 ^ t) := Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 oPodd)
    have := pow_eq_one_gcd (M := F.Kˣ) (x := Units.mk0 α (by rintro rfl; simp at h3))
      (a := oP) (b := 2 ^ t) (Units.ext (by simp [h1])) (Units.ext (by simp [h4]))
    rw [hc.gcd_eq_one, pow_one] at this
    exact congrArg Units.val this
  have Arow : ∀ b, A p₀.1 b = 1 := fun b => by
    have := rowOne (col.symm (b, k₀.2))
    first | rw [tensor, Equiv.apply_symm_apply] at this | (rw [tensor] at this; dsimp only at this; rw [Equiv.apply_symm_apply] at this)
    exact unitAC _ _ (outer _ _) (inner _ _) this
  have Crow : ∀ v, C p₀.2 v = 1 := fun v => by
    have := rowOne (col.symm (k₀.1, v))
    first | rw [tensor, Equiv.apply_symm_apply, Arow, one_mul] at this | (rw [tensor] at this; dsimp only at this; rw [Equiv.apply_symm_apply, Arow, one_mul] at this)
    exact this
  have Acol : ∀ a, A a k₀.1 = 1 := fun a => by
    have := colOne (row.symm (a, p₀.2))
    first | rw [tensor, Equiv.apply_symm_apply] at this | (rw [tensor] at this; dsimp only at this; rw [Equiv.apply_symm_apply] at this)
    exact unitAC _ _ (outer _ _) (inner _ _) this
  have Ccol : ∀ u, C u k₀.2 = 1 := fun u => by
    have := colOne (row.symm (p₀.1, u))
    first | rw [tensor, Equiv.apply_symm_apply, Acol, one_mul] at this | (rw [tensor] at this; dsimp only at this; rw [Equiv.apply_symm_apply, Acol, one_mul] at this)
    exact this
  have A_eq : ∀ a b, A a b = D.core (row.symm (a, p₀.2)) (col.symm (b, k₀.2)) := fun a b => by
    first | rw [tensor, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Crow, mul_one] | (rw [tensor]; dsimp only; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Crow, mul_one])
  have C_eq : ∀ u v, C u v = D.core (row.symm (p₀.1, u)) (col.symm (k₀.1, v)) := fun u v => by
    first | rw [tensor, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Arow, one_mul] | (rw [tensor]; dsimp only; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Arow, one_mul])
  have A_N : ∀ a b, A a b ^ (3 * oddN c) = 1 := fun a b => by
    have h1 := tors hL (by rw [A_eq]; exact memC _ _) hoP (outer a b)
    rw [pow_mul', odd_root c oPodd (outer a b) h1, one_pow]
  have C_N : ∀ u v, C u v ^ (2 ^ nuN c) = 1 := fun u v => by
    have h1 := tors hL (by rw [C_eq]; exact memC _ _) (by positivity) (inner u v)
    exact two_root c (inner u v) h1
  -- the tables
  have hc3 : Nat.Coprime (2 ^ nuN c) (3 * oddN c) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 ((show Odd 3 by decide).mul (odd_oddN c)))
  have eo_mod : (wI hl hr hq D lrep rrep row col (c := c)).eo ≡ 1 [MOD 3 * oddN c] := Nat.ModEq.pow_totient hc3
  have eo_dvd : 2 ^ nuN c ∣ (wI hl hr hq D lrep rrep row col (c := c)).eo :=
    dvd_pow_self _ (Nat.totient_pos.2 (show 0 < 3 * oddN c by have := oddN_pos c; omega)).ne'
  have e2_mod : (wI hl hr hq D lrep rrep row col (c := c)).e2 ≡ 1 [MOD 2 ^ nuN c] := Nat.ModEq.pow_totient hc3.symm
  have e2_dvd : 3 * oddN c ∣ (wI hl hr hq D lrep rrep row col (c := c)).e2 := dvd_pow_self _ (Nat.totient_pos.2
      (show 0 < 2 ^ nuN c by positivity)).ne'
  have oddTab_eq : ∀ a b, (wI hl hr hq D lrep rrep row col (c := c)).oddTab B a b = A a b := fun a b => by
    have hc : (wI hl hr hq D lrep rrep row col (c := c)).oddTab B a b = (wI hl hr hq D lrep rrep row col
        (c := c)).core B (row.symm (a, ⟨0, (wI hl hr hq D lrep rrep row col (c := c)).n_pos⟩))
        (col.symm (b, ⟨0, (wI hl hr hq D lrep rrep row col (c := c)).n_pos⟩)) ^
            (wI hl hr hq D lrep rrep row col (c := c)).eo := rfl
    rw [hc, core_eq, tensor, Equiv.apply_symm_apply, Equiv.apply_symm_apply, mul_pow,
      pow_eq_one_of_dvd' (C_N _ _) eo_dvd, mul_one]
    rw [SymPlGH.Decision.Branch.pow_eq_pow_of_modEq (A_N a b) eo_mod, pow_one]
  have twoTab_eq : ∀ u v, (wI hl hr hq D lrep rrep row col (c := c)).twoTab B u v = C u v := fun u v => by
    have hc : (wI hl hr hq D lrep rrep row col (c := c)).twoTab B u v = (wI hl hr hq D lrep rrep row col
        (c := c)).core B (row.symm (⟨0, (wI hl hr hq D lrep rrep row col (c := c)).m_pos⟩, u))
        (col.symm (⟨0, (wI hl hr hq D lrep rrep row col (c := c)).m_pos⟩, v)) ^
            (wI hl hr hq D lrep rrep row col (c := c)).e2 := rfl
    rw [hc, core_eq, tensor, Equiv.apply_symm_apply, Equiv.apply_symm_apply, mul_pow,
      pow_eq_one_of_dvd' (A_N _ _) e2_dvd, one_mul]
    rw [SymPlGH.Decision.Branch.pow_eq_pow_of_modEq (C_N u v) e2_mod, pow_one]
  -- characters
  have readT : ∀ a b, F.complexEmbedding ((wI hl hr hq D lrep rrep row col (c := c)).oddTab B a b) = (oddColumns b
      (oddRows a) : ℂ) := fun a b => by
    rw [oddTab_eq]; exact read a b
  have sep : ∀ g g' : G, (∀ b, (oddColumns b g : ℂ) = oddColumns b g') → g = g' := by
    intro g g' h
    refine (CommGroup.forall_apply_eq_apply_iff G (M := ℂ)).1 fun φ => ?_
    obtain ⟨b, rfl⟩ := oddColumns.surjective φ
    exact Units.ext (h b)
  have hrelL : ∀ x g a, oddRows x * oddRows g = oddRows a ↔ SRel (oddC B
      (wI hl hr hq D lrep rrep row col (c := c))) x g a := by
    intro x g a
    simp only [SRel, oddC]
    simp only [readT]
    constructor
    · intro h β; rw [← Units.val_mul, ← map_mul, h]
    · intro h
      exact sep _ _ fun b => by rw [map_mul, Units.val_mul]; exact h b
  have hrelR : ∀ x g a, oddColumns x * oddColumns g = oddColumns a ↔
      SRel (fun b α => oddC B (wI hl hr hq D lrep rrep row col (c := c)) α b) x g a := by
    intro x g a
    simp only [SRel, oddC]
    simp only [readT]
    constructor
    · intro h β; rw [← Units.val_mul, ← MonoidHom.mul_apply, h]
    · intro h
      refine MonoidHom.ext fun γ => Units.ext ?_
      obtain ⟨β, rfl⟩ := oddRows.surjective γ
      rw [MonoidHom.mul_apply, Units.val_mul]; exact h β
  -- the moments
  have hsp : ∀ side (z : Fin m × Fin n), (wI hl hr hq D lrep rrep row col (c := c)).sp side z = (if
      side then col else row).symm z := by
    intro side z; cases side <;> rfl
  have momk := mom_nm hl hr hq D κ cls0L cls0R rowOne colOne κne scaled lrep rrep row col (c := c)
  have memM := mem_mom memB hl hr hq D lrep rrep row col (c := c)
  refine
    { nz := nzB
      repL := repL
      repR := repR
      factor := fun x y => by
        simp only [scaled, repL, repR]; ring
      period_pos := hN
      phL := fun x => by
        refine tors hL (mem_xi memB hl hr hq D lrep rrep row col x) D.period_pos ?_
        rw [xi_wI hl hr hq D κ cls0L cls0R colOne κne scaled, div_pow, D.leftPhase_pow, D.leftPhase_pow,
          div_one]
      phR := fun y => by
        refine tors hL (mem_eta memB hl hr hq D lrep rrep row col y) D.period_pos ?_
        rw [eta_wI hl hr hq D κ cls0L cls0R rowOne κne scaled, div_pow, D.rightPhase_pow, D.rightPhase_pow,
          div_one]
      kRoots := fun i j => by
        show (wI hl hr hq D lrep rrep row col (c := c)).core B i j ^ (3 * oddN c * 2 ^ nuN c) = 1
        rw [three_N, core_eq]
        have h1 : D.core i j ^ (oP * 2 ^ t) = 1 := by
          first | rw [tensor, mul_pow, pow_mul, outer, one_pow, mul_comm oP, pow_mul, inner, one_pow, one_mul] | (rw [tensor]; dsimp only; rw [mul_pow, pow_mul, outer, one_pow, mul_comm oP, pow_mul, inner, one_pow, one_mul])
        rw [pow_mul', tors hL (memC i j) (by positivity) h1, one_pow]
      oddP := (show Odd 3 by decide).mul (odd_oddN c)
      wide := by have := oddN_pos c; show 1 < 3 * oddN c; omega
      parent := by
        show Spec.tExp c ∣ 3 * oddN c * 2 ^ nuN c
        rw [three_N]; exact dvd_mul_left _ _
      oddm := by
        have h := Nat.card_congr oddRows
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
        show Odd m
        rw [h]; exact oddG
      tensor := fun i j => by rw [core_eq, oddTab_eq, twoTab_eq]; exact tensor i j
      hadC := by
        have : Matrix.of ((wI hl hr hq D lrep rrep row col (c := c)).twoTab B) = C := by ext u v; simp [twoTab_eq]
        rw [this]; exact hadC
      rowsMul := fun a a' => ⟨oddRows.symm (oddRows a * oddRows a'), fun b => by
        apply inj
        rw [map_mul, readT, readT, readT, Equiv.apply_symm_apply, map_mul, Units.val_mul]⟩
      rowsDist := fun a a' h => by
        apply oddRows.injective
        exact sep _ _ fun b => by rw [← readT, ← readT, h b]
      colsDist := fun b b' h => by
        apply oddColumns.injective
        refine MonoidHom.ext fun γ => Units.ext ?_
        obtain ⟨a, rfl⟩ := oddRows.surjective γ
        rw [← readT, ← readT, h a]
      momRoots := fun side s _ i i' h1 h2 => by
        obtain ⟨k, hk, e⟩ := momk side s
        have v1 : D.normalizedMomentAt side s i ≠ 0 := fun h0 => h1 (by rw [e, h0, mul_zero])
        have v2 : D.normalizedMomentAt side s i' ≠ 0 := fun h0 => h2 (by rw [e, h0, mul_zero])
        have r1 := (roots side s i).resolve_left v1
        have r2 := (roots side s i').resolve_left v2
        have hz := ratio_tExp hL hk e (memM side s) v2 (E := oP * 2 ^ t) (by positivity) (by rw [r1, r2])
        apply pow_eq_of_ratio h2
        show ((wI hl hr hq D lrep rrep row col (c := c)).mom B side s i /
            (wI hl hr hq D lrep rrep row col (c := c)).mom B side s i') ^ (3 * oddN c * 2 ^ nuN c) = 1
        rw [three_N, pow_mul', hz, one_pow]
      rect := fun side s _ a u => by
        obtain ⟨k, hk, e⟩ := momk side s
        have nzi : ∀ i, (wI hl hr hq D lrep rrep row col
            (c := c)).mom B side s i ≠ 0 ↔ D.normalizedMomentAt side s i ≠ 0 := fun i => by
          rw [e, mul_ne_zero_iff, and_iff_right hk]
        simp only [nzi, hsp]
        exact laws.rectangle side s a u
      twoPart := fun side s _ u a a' h1 h2 => by
        obtain ⟨k, hk, e⟩ := momk side s
        have v1 : D.normalizedMomentAt side s ((wI hl hr hq D lrep rrep row col (c := c)).sp side
            (a, u)) ≠ 0 := fun h0 => h1 (by rw [e, h0, mul_zero])
        have v2 : D.normalizedMomentAt side s ((wI hl hr hq D lrep rrep row col (c := c)).sp side
            (a', u)) ≠ 0 := fun h0 => h2 (by rw [e, h0, mul_zero])
        have law := laws.twoPart side s u a a' (by rw [← hsp]; exact v1) (by rw [← hsp]; exact v2)
        rw [← hsp, ← hsp] at law
        have hz := ratio_tExp hL hk e (memM side s) v2 hoP law
        apply pow_eq_of_ratio h2
        show ((wI hl hr hq D lrep rrep row col (c := c)).mom B side s _ /
            (wI hl hr hq D lrep rrep row col (c := c)).mom B side s _) ^ (3 * oddN c) = 1
        have h3 : ((wI hl hr hq D lrep rrep row col (c := c)).mom B side s
            ((wI hl hr hq D lrep rrep row col (c := c)).sp side (a, u)) /
            (wI hl hr hq D lrep rrep row col (c := c)).mom B side s
            ((wI hl hr hq D lrep rrep row col (c := c)).sp side (a', u))) ^ oP = 1 := by
          rw [div_pow, e, e, mul_pow, mul_pow, law, div_self]
          exact mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ v2)
        rw [pow_mul', odd_root c oPodd h3 hz, one_pow]
      oddPart := fun side s _ a u u' h1 h2 => by
        obtain ⟨k, hk, e⟩ := momk side s
        have v1 : D.normalizedMomentAt side s ((wI hl hr hq D lrep rrep row col (c := c)).sp side
            (a, u)) ≠ 0 := fun h0 => h1 (by rw [e, h0, mul_zero])
        have v2 : D.normalizedMomentAt side s ((wI hl hr hq D lrep rrep row col (c := c)).sp side
            (a, u')) ≠ 0 := fun h0 => h2 (by rw [e, h0, mul_zero])
        have law := laws.oddPart side s a u u' (by rw [← hsp]; exact v1) (by rw [← hsp]; exact v2)
        rw [← hsp, ← hsp] at law
        have hz := ratio_tExp hL hk e (memM side s) v2 (by positivity) law
        apply pow_eq_of_ratio h2
        have h3 : ((wI hl hr hq D lrep rrep row col (c := c)).mom B side s
            ((wI hl hr hq D lrep rrep row col (c := c)).sp side (a, u)) /
            (wI hl hr hq D lrep rrep row col (c := c)).mom B side s
            ((wI hl hr hq D lrep rrep row col (c := c)).sp side (a, u'))) ^ (2 ^ t) = 1 := by
          rw [div_pow, e, e, mul_pow, mul_pow, law, div_self]
          exact mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ v2)
        exact two_root c h3 hz
      quadL := fun s _ u => by
        obtain ⟨k, hk, e⟩ := momk false s
        refine quadIdx_of_easyMark oddRows hrelL ?_
        exact easy_transfer hL oddRows (W := fun a => (wI hl hr hq D lrep rrep row col (c := c)).mom B false s
            (row.symm (a, u)))
          (V := fun a => D.normalizedMomentAt false s (row.symm (a, u))) hk (fun a => e _)
          (fun a => memM false s _) hoP (fun a => roots false s _) (quadL s u)
      quadR := fun s _ u => by
        obtain ⟨k, hk, e⟩ := momk true s
        refine quadIdx_of_easyMark oddColumns hrelR ?_
        exact easy_transfer hL oddColumns (W := fun a =>
            (wI hl hr hq D lrep rrep row col (c := c)).mom B true s (col.symm (a, u)))
          (V := fun a => D.normalizedMomentAt true s (col.symm (a, u))) hk (fun a => e _)
          (fun a => memM true s _) hoP (fun a => roots true s _) (quadR s u) }

end SymPlGH.Decision.Branch
