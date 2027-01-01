module

public import SymPlGH.Paper.Section14RecordStepInterface
public import SymPlGH.Decision.Even.Open.CutBigon

/-!
# The dart code after a cut, and after the unshaded bigon (Theorem 14.10)

A move of Lemma 14.5 deletes some edges; the open state after it lives on a cut (`OpenCut`) whose rotation is the
first return of the old rotation to the surviving darts. On a dart code this is `firstKept`: the first image under
the rotation, among the next ones, of a surviving dart. If the darts of a state are enumerated by a dart code, the
cut is enumerated by the restricted code (`DartCode.restrict`) with this rotation and the old pairing, and the
rotation, pairing, shores and colours of the cut are read on it (`DartCode.restrict_cut`).

The unshaded bigon at a dart `d` deletes the two edges of the bigon: the darts `d`, `F d` and their mates
(`ubKeep`, `ubCode`). The code after the move has four darts fewer (`ubCode_count`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Decision.Even.Open

/-! ## The first return of the rotation -/

/-- **The first surviving image** under `L` after `i`, looking at most `fuel + 1` steps ahead. -/
def firstKept (keep : ℕ → Bool) (L : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => L i
  | fuel + 1, i => if keep (L i) = true then L i else firstKept keep L fuel (L i)

theorem firstKept_eq (keep : ℕ → Bool) (L : ℕ → ℕ) :
    ∀ (fuel i m : ℕ), 0 < m → m ≤ fuel + 1 → keep (L^[m] i) = true →
      (∀ s, 0 < s → s < m → keep (L^[s] i) = false) → firstKept keep L fuel i = L^[m] i
  | 0, i, m, h0, hm, _, _ => by
    obtain rfl : m = 1 := by omega
    simp [firstKept]
  | fuel + 1, i, m, h0, hm, hk, hs => by
    simp only [firstKept]
    by_cases h1 : m = 1
    · subst h1
      simp only [Function.iterate_one] at hk
      simp [hk]
    · have hL : keep (L i) = false := by simpa using hs 1 (by omega) (by omega)
      simp only [hL, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      refine firstKept_eq keep L fuel (L i) m' (by omega) (by omega) ?_ fun s hs₀ hs₁ => ?_
      · rwa [Function.iterate_succ_apply] at hk
      · have := hs (s + 1) (by omega) (by omega)
        rwa [Function.iterate_succ_apply] at this

/-- An enumeration that carries a permutation to a map of the numbers carries its powers to the iterates. -/
theorem enum_pow {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) (σ : Equiv.Perm Dt) (L : ℕ → ℕ)
    (hL : ∀ x, (e (σ x)).val = L (e x)) : ∀ (k : ℕ) (x : Dt), (e ((σ ^ k) x)).val = L^[k] (e x)
  | 0, x => by simp
  | k + 1, x => by
    rw [pow_succ', Equiv.Perm.mul_apply, hL, enum_pow e σ L hL k x, Function.iterate_succ_apply']

/-- A permutation of a finite type returns every point within as many steps as there are points. -/
theorem exists_pow_return {α : Type} [Fintype α] (σ : Equiv.Perm α) (x : α) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card α ∧ (σ ^ k) x = x := by
  have hper : Function.IsPeriodicPt σ (orderOf σ) x := by
    show (⇑σ)^[orderOf σ] x = x
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  refine ⟨Function.minimalPeriod σ x, hper.minimalPeriod_pos (orderOf_pos σ),
    Function.minimalPeriod_le_card, ?_⟩
  rw [Equiv.Perm.coe_pow]
  exact Function.iterate_minimalPeriod

/-- **The cut of an enumerated state is enumerated by the restricted code**, with the first return of the rotation
and the old pairing: its rotation, pairing, shores and colours are those of the restricted code at the ranks. -/
theorem DartCode.restrict_cut {Dt : Type} [Fintype Dt] [DecidableEq Dt] {S : PermutationSystem Dt}
    {C : S.CheckerboardColouring} (K : OpenCut S C) (c : DartCode) (e : Dt ≃ Fin c.count) (keep : ℕ → Bool)
    (hflag : ∀ x : Dt, (∃ y, K.flag y = x) ↔ keep (e x) = true)
    (hret : FirstReturnOnEmbedding S.left K.map.left K.flag)
    (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0) (hR : ∀ x, (e (S.right x)).val = c.right.getD (e x) 0)
    (hS : ∀ x, C.shore x = c.shore.getD (e x) false) (hC : ∀ x, C.faceColour x = c.shaded.getD (e x) false) :
    ∃ e' : K.Dart ≃ Fin (c.restrict keep (firstKept keep c.L c.count) c.R).count,
      (∀ y, (e' y).val = rankBelow keep (e (K.flag y))) ∧
      (∀ y, (e' (K.map.left y)).val = (c.restrict keep (firstKept keep c.L c.count) c.R).left.getD (e' y) 0) ∧
      (∀ y, (e' (K.map.right y)).val = (c.restrict keep (firstKept keep c.L c.count) c.R).right.getD (e' y) 0) ∧
      (∀ y, K.colouring.shore y = (c.restrict keep (firstKept keep c.L c.count) c.R).shore.getD (e' y) false) ∧
      (∀ y, K.colouring.faceColour y =
        (c.restrict keep (firstKept keep c.L c.count) c.R).shaded.getD (e' y) false) := by
  obtain ⟨e', he'⟩ := c.restrict_enum e K.flag keep (firstKept keep c.L c.count) c.R hflag
  have hk : ∀ y, keep (e (K.flag y)) = true := fun y => (hflag _).1 ⟨y, rfl⟩
  have hcode := fun y => c.restrict_getD keep (firstKept keep c.L c.count) c.R (e (K.flag y)).isLt (hk y)
  have hLn : ∀ x, (e (S.left x)).val = c.L (e x) := hL
  refine ⟨e', he', fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · rw [he', he', (hcode y).1]
    congr 1
    obtain ⟨len, hlen, hpow, hmid⟩ := hret y
    have hcard : Fintype.card Dt = c.count := by simpa using Fintype.card_congr e
    -- the first return comes within as many steps as there are darts
    have hle : len ≤ c.count := by
      obtain ⟨k, hk₀, hkc, hkx⟩ := exists_pow_return S.left (K.flag y)
      by_contra hgt
      exact hmid k hk₀ (by omega) y hkx
    have hfk := firstKept_eq keep c.L c.count (e (K.flag y)) len hlen (by omega)
      (by rw [← enum_pow e S.left c.L hLn, hpow]; exact hk _) fun s hs₀ hs₁ => by
        rw [← enum_pow e S.left c.L hLn]
        by_contra hks
        obtain ⟨z, hz⟩ := (hflag _).2 (by simpa using hks)
        exact hmid s hs₀ hs₁ z hz.symm
    rw [hfk, ← enum_pow e S.left c.L hLn, hpow]
  · rw [he', he', K.mate, (hcode y).2.1, hR]
    rfl
  · rw [K.shore, hS, he', (hcode y).2.2.1]
  · rw [K.faceColour, hC, he', (hcode y).2.2.2]

/-- **The corner names of the cut are read on the restricted code**, at the ranks of the survivors. -/
theorem DartCode.restrict_cut_cornerNames {Dt : Type} [Fintype Dt] [DecidableEq Dt] {S : PermutationSystem Dt}
    {C : S.CheckerboardColouring} (K : OpenCut S C) (c : DartCode) (e : Dt ≃ Fin c.count) (keep : ℕ → Bool)
    (hflag : ∀ x : Dt, (∃ y, K.flag y = x) ↔ keep (e x) = true) (L : ℕ → ℕ)
    (e' : K.Dart ≃ Fin (c.restrict keep L c.R).count) (he' : ∀ y, (e' y).val = rankBelow keep (e (K.flag y)))
    (P : Dt → Prop) (cn : Dt → ℕ) (hN : ∀ x, P x → cn x = c.cornerNames.getD (e x) 0) :
    ∀ y, P (K.flag y) → cn (K.flag y) = (c.restrict keep L c.R).cornerNames.getD (e' y) 0 := by
  intro y hy
  rw [hN _ hy, he', c.restrict_cornerNames keep L c.R (e (K.flag y)).isLt ((hflag _).1 ⟨y, rfl⟩)]

/-! ## The unshaded bigon -/

/-- **The surviving darts of the unshaded bigon at `d`**: all but `d`, `F d` and their mates. -/
def ubKeep (c : DartCode) (d : ℕ) (i : ℕ) : Bool :=
  !(decide (i = d) || decide (i = c.F d) || decide (i = c.R d) || decide (i = c.R (c.F d)))

/-- **The dart code after the unshaded bigon at `d`**: the surviving darts with the first return of the rotation. -/
def ubCode (c : DartCode) (d : ℕ) : DartCode :=
  c.restrict (ubKeep c d) (firstKept (ubKeep c d) c.L c.count) c.R

theorem ubKeep_iff (c : DartCode) (d i : ℕ) :
    ubKeep c d i = true ↔ i ≠ d ∧ i ≠ c.F d ∧ i ≠ c.R d ∧ i ≠ c.R (c.F d) := by
  simp [ubKeep, and_assoc]

/-- **The darts of a bigon of an enumerated state survive the cut exactly when the code keeps them.** -/
theorem ubKeep_flag {Dt : Type} [Fintype Dt] [DecidableEq Dt] {S : PermutationSystem Dt}
    {C : S.CheckerboardColouring} {outer : Dt → Prop} {x₀ : Dt} (move : BigonAt S outer x₀) (c : DartCode)
    (e : Dt ≃ Fin c.count)
    (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0) (hR : ∀ x, (e (S.right x)).val = c.right.getD (e x) 0)
    {d : ℕ} (hd : (e x₀).val = d ∨ (e (facePerm S x₀)).val = d) (x : Dt) :
    (∃ y, (BigonAt.cut C move).flag y = x) ↔ ubKeep c d (e x) = true := by
  rw [BigonAt.cut_flag_iff C move x, ubKeep_iff]
  have hF : ∀ z, (e (facePerm S z)).val = c.F (e z) := fun z => by
    show (e (S.left (S.right z))).val = c.L (c.R (e z))
    rw [hL, hR]
    rfl
  have hRz : ∀ z, (e (S.right z)).val = c.R (e z) := hR
  have hinj : ∀ a b : Dt, a = b ↔ (e a).val = (e b).val := fun a b =>
    ⟨fun h => by rw [h], fun h => e.injective (Fin.ext h)⟩
  have hφφ : facePerm S (facePerm S x₀) = x₀ := move.1.second_to_first
  have hFF : c.F (c.F (e x₀).val) = (e x₀).val := by rw [← hF, ← hF, hφφ]
  rcases hd with rfl | rfl
  · simp only [ne_eq, hinj x, hF, hRz]
  · simp only [ne_eq, hinj x, hF, hRz, hFF]
    tauto

/-- **The state after the unshaded bigon is enumerated by `ubCode`**, at either dart of the bigon. -/
theorem ubCode_cut {Dt : Type} [Fintype Dt] [DecidableEq Dt] {S : PermutationSystem Dt}
    {C : S.CheckerboardColouring} {outer : Dt → Prop} {x₀ : Dt} (move : BigonAt S outer x₀) (c : DartCode)
    (e : Dt ≃ Fin c.count)
    (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0) (hR : ∀ x, (e (S.right x)).val = c.right.getD (e x) 0)
    (hS : ∀ x, C.shore x = c.shore.getD (e x) false) (hC : ∀ x, C.faceColour x = c.shaded.getD (e x) false)
    {d : ℕ} (hd : (e x₀).val = d ∨ (e (facePerm S x₀)).val = d) :
    ∃ e' : (BigonAt.cut C move).Dart ≃ Fin (ubCode c d).count,
      (∀ y, (e' y).val = rankBelow (ubKeep c d) (e ((BigonAt.cut C move).flag y))) ∧
      (∀ y, (e' ((BigonAt.cut C move).map.left y)).val = (ubCode c d).left.getD (e' y) 0) ∧
      (∀ y, (e' ((BigonAt.cut C move).map.right y)).val = (ubCode c d).right.getD (e' y) 0) ∧
      (∀ y, (BigonAt.cut C move).colouring.shore y = (ubCode c d).shore.getD (e' y) false) ∧
      (∀ y, (BigonAt.cut C move).colouring.faceColour y = (ubCode c d).shaded.getD (e' y) false) :=
  DartCode.restrict_cut (BigonAt.cut C move) c e (ubKeep c d) (ubKeep_flag move c e hL hR hd)
    (BigonAt.cut_left_firstReturn C move) hL hR hS hC

/-- **The unshaded bigon removes four darts.** -/
theorem ubCode_count {Dt : Type} [Fintype Dt] [DecidableEq Dt] {S : PermutationSystem Dt}
    {C : S.CheckerboardColouring} {outer : Dt → Prop} {x₀ : Dt} (move : BigonAt S outer x₀) (c : DartCode)
    (e : Dt ≃ Fin c.count)
    (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0) (hR : ∀ x, (e (S.right x)).val = c.right.getD (e x) 0)
    {d : ℕ} (hd : (e x₀).val = d ∨ (e (facePerm S x₀)).val = d) :
    (ubCode c d).count + 4 = c.count := by
  obtain ⟨e', -⟩ := c.restrict_enum e (BigonAt.cut C move).flag (ubKeep c d) (firstKept (ubKeep c d) c.L c.count) c.R
    (ubKeep_flag move c e hL hR hd)
  have h₁ := Fintype.card_congr e'
  have h₂ := Fintype.card_congr e
  have h₃ := (BigonAt.cut C move).card
  simp only [Fintype.card_fin] at h₁ h₂
  unfold ubCode
  omega

end SymPlGH.Paper.Section14Record
