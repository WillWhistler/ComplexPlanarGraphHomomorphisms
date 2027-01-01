module

public import SymPlGH.Paper.Witnesses.FaceSurgeryChords

/-!
# The faces after drawing chords in one face

Take the corner darts at strictly increasing positions `m 0 < ⋯ < m (k-1)` of
the walk around the face of `b₀`, below its length. Each chord `j ∈ J` cuts off
a cap: its backward dart followed by the walk from `dⱼ` up to the dart before
`dⱼ₊₁`. The caps are distinct faces; the rest of the old face, through
`d_{k-1}`, is one more face, the central face; and every other old face stays.
So the new rotation system has `F + |J|` faces and genus zero. Counting shows
these are all the faces, and so the central face has a corner at every chosen
vertex: the leaving chord dart where a chord leaves, otherwise the old corner
dart (Section 48: each selected pin still touches the central region).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open Equiv

variable {V E : Type} [DecidableEq E] [DecidableEq V] [Fintype V] [Fintype E]

namespace Chord

variable {G : PlanarHom.MultiGraph V E} (R : RotationRows G) (b₀ : Dart E)
variable {k : ℕ} {J : Finset ℕ} {m : ℕ → ℕ}
variable (hm : ∀ i j, i < j → j < k → m i < m j) (hlt : ∀ j, j < k → m j < Star.period R b₀)
variable (hd : ∀ i j, i < k → j < k →
  tail (G := G) (fun j => Star.walk R b₀ (m j)) i = tail (fun j => Star.walk R b₀ (m j)) j → i = j)
variable (hk : ∀ j ∈ J, j + 1 < k)

/-- The face permutation with chords. -/
abbrev ψ := (rows R (fun j => Star.walk R b₀ (m j)) hd hk).facePerm

/-- The representative of the central face. -/
def central (m : ℕ → ℕ) (k : ℕ) : Dart (E ⊕ J) := old (Star.walk R b₀ (m (k - 1)))

/-- The corner at the `j`-th chosen vertex that stays on the central face. -/
def pinDart (m : ℕ → ℕ) (J : Finset ℕ) (j : ℕ) : Dart (E ⊕ J) :=
  if h : j ∈ J then fw ⟨j, h⟩ else old (Star.walk R b₀ (m j))

omit [DecidableEq V] [Fintype V] in
theorem walk_inj_lt {a b : ℕ} (ha : a < Star.period R b₀) (hb : b < Star.period R b₀)
    (h : Star.walk R b₀ a = Star.walk R b₀ b) : a = b := by
  rwa [Star.walk_eq_walk_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

include hm hlt in
omit [DecidableEq V] [Fintype V] in
theorem walk_ne_corner (i : ℕ) (hi : i + 1 < k) (n : ℕ) (h₁ : m i < n) (h₂ : n < m (i + 1))
    (j : ℕ) (hj : j < k) : Star.walk R b₀ n ≠ Star.walk R b₀ (m j) := by
  intro h
  have hn : n < Star.period R b₀ := lt_trans h₂ (hlt _ hi)
  have e := walk_inj_lt R b₀ hn (hlt j hj) h
  subst e
  rcases lt_trichotomy j i with hji | rfl | hji
  · have := hm j i hji (by omega); omega
  · omega
  · rcases Nat.lt_or_ge (i + 1) j with h' | h'
    · have := hm (i + 1) j h' hj; omega
    · have : j = i + 1 := by omega
      subst this; omega

include hm hlt in
omit [Fintype V] in
theorem cap_iter (i : J) (t : ℕ) (ht : m i + t < m (i + 1)) :
    (ψ R b₀ hd hk ^ (t + 1)) (bw i) = old (Star.walk R b₀ (m i + t)) := by
  induction t with
  | zero => rw [zero_add, pow_one, facePerm_bw, Nat.add_zero]
  | succ t ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega), facePerm_old_of_ne _ _ hd hk _ (fun j hj => by
      rw [Star.walk_succ]; exact walk_ne_corner R b₀ hm hlt i (hk i.1 i.2) _ (by omega) ht j hj),
      Star.walk_succ]
    rfl

include hm hlt in
omit [Fintype V] in
theorem cap_close (i : J) : (ψ R b₀ hd hk ^ (m (i + 1) - m i + 1)) (bw i) = bw i := by
  have hlt' := hm i.1 (i.1 + 1) (by omega) (hk i.1 i.2)
  obtain ⟨t, ht⟩ : ∃ t, m (i + 1) - m i = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [ht, pow_succ', Perm.mul_apply, cap_iter R b₀ hm hlt hd hk i t (by omega),
    facePerm_old_of_eq _ _ hd hk _ (i.1 + 1) (hk i.1 i.2), first_succ]
  rw [Star.walk_succ, show m i + t + 1 = m (i + 1) by omega]

include hm hlt in
omit [Fintype V] in
theorem sameCycle_bw (i : J) {x : Dart (E ⊕ J)} (h : (ψ R b₀ hd hk).SameCycle (bw i) x) :
    x = bw i ∨ ∃ t, m i + t < m (i + 1) ∧ x = old (Star.walk R b₀ (m i + t)) := by
  have hlt' := hm i.1 (i.1 + 1) (by omega) (hk i.1 i.2)
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have per : Function.IsPeriodicPt (ψ R b₀ hd hk) (m (i + 1) - m i + 1) (bw i) :=
    cap_close R b₀ hm hlt hd hk i
  have hmod := per.iterate_mod_apply n
  change (ψ R b₀ hd hk ^ (n % _)) (bw i) = (ψ R b₀ hd hk ^ n) (bw i) at hmod
  rw [hn] at hmod
  have hlt2 : n % (m (i + 1) - m i + 1) < m (i + 1) - m i + 1 := Nat.mod_lt _ (by omega)
  rcases h0 : n % (m (i + 1) - m i + 1) with _ | t
  · rw [h0, pow_zero, Perm.one_apply] at hmod
    exact Or.inl hmod.symm
  · rw [h0, cap_iter R b₀ hm hlt hd hk i t (by omega)] at hmod
    exact Or.inr ⟨t, by omega, hmod.symm⟩

omit [Fintype V] [Fintype E] in
theorem old_iter (x : Dart E) (hx : R.faceOf x ≠ R.faceOf b₀) (n : ℕ) :
    (ψ R b₀ hd hk ^ n) (old x) = old ((R.facePerm ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, facePerm_old_of_ne, pow_succ', Perm.mul_apply]
    intro j _ heq
    apply hx
    rw [← Star.faceOf_pow R x (n + 1), pow_succ', Perm.mul_apply, heq]
    exact Star.faceOf_walk R b₀ _

omit [Fintype V] in
theorem old_sameCycle (x : Dart E) (hx : R.faceOf x ≠ R.faceOf b₀) {y : Dart (E ⊕ J)}
    (h : (ψ R b₀ hd hk).SameCycle (old x) y) : ∃ n : ℕ, y = old ((R.facePerm ^ n) x) := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  exact ⟨n, by rw [← hn, old_iter R b₀ hd hk x hx]⟩

/-- The faces exhibited: the old faces other than the face of `b₀`, the caps
and the central face. -/
def faceList : {c : R.Face // c ≠ R.faceOf b₀} ⊕ (J ⊕ Unit) →
    Quotient (Perm.SameCycle.setoid (ψ R b₀ hd hk))
  | .inl c => Quotient.mk _ (old c.1.out)
  | .inr (.inl i) => Quotient.mk _ (bw i)
  | .inr (.inr _) => Quotient.mk _ (central (J := J) R b₀ m k)

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem outface (c : {c : R.Face // c ≠ R.faceOf b₀}) : R.faceOf c.1.out ≠ R.faceOf b₀ := by
  change Quotient.mk _ c.1.out ≠ _
  rw [Quotient.out_eq]
  exact c.2

include hm hlt in
omit [Fintype V] in
theorem central_not_cap (i : J) :
    ¬ (ψ R b₀ hd hk).SameCycle (bw i) (central (J := J) R b₀ m k) := by
  intro h
  have hik := hk i.1 i.2
  rcases sameCycle_bw R b₀ hm hlt hd hk i h with h' | ⟨t, ht, h'⟩
  · exact old_ne_bw _ _ h'
  · have hle : m (i + 1) ≤ m (k - 1) := by
      rcases Nat.lt_or_ge (i.1 + 1) (k - 1) with h₁ | h₁
      · exact le_of_lt (hm _ _ h₁ (by omega))
      · rw [show k - 1 = i.1 + 1 by omega]
    have hL := hlt (k - 1) (by omega)
    have := walk_inj_lt R b₀ hL (by omega) (old_injective h')
    omega

omit [Fintype V] in
theorem central_not_old (c : {c : R.Face // c ≠ R.faceOf b₀}) :
    ¬ (ψ R b₀ hd hk).SameCycle (old c.1.out) (central (J := J) R b₀ m k) := by
  intro h
  obtain ⟨n, hn⟩ := old_sameCycle R b₀ hd hk _ (outface R b₀ c) h
  apply outface R b₀ c
  rw [← Star.faceOf_pow R _ n, ← old_injective hn]
  exact Star.faceOf_walk R b₀ _

include hm hlt in
omit [Fintype V] in
theorem faceList_injective : Function.Injective (faceList R b₀ hd hk) := by
  rintro (c | i | u) (c' | i' | u') h <;> have h' := Quotient.exact h
  · obtain ⟨n, hn⟩ := old_sameCycle R b₀ hd hk _ (outface R b₀ c) h'
    congr 1
    apply Subtype.ext
    rw [← Quotient.out_eq c.1, ← Quotient.out_eq c'.1]
    change R.faceOf _ = R.faceOf _
    rw [old_injective hn, Star.faceOf_pow]
  · obtain ⟨n, hn⟩ := old_sameCycle R b₀ hd hk _ (outface R b₀ c) h'
    exact absurd hn.symm (old_ne_bw _ _)
  · exact absurd h' (central_not_old R b₀ hd hk c)
  · obtain ⟨n, hn⟩ := old_sameCycle R b₀ hd hk _ (outface R b₀ c') h'.symm
    exact absurd hn.symm (old_ne_bw _ _)
  · rcases sameCycle_bw R b₀ hm hlt hd hk i h' with h'' | ⟨t, -, h''⟩
    · rw [bw_inj.mp h'']
    · exact absurd h'' (by simp [old, bw])
  · exact absurd h' (central_not_cap R b₀ hm hlt hd hk i)
  · exact absurd h'.symm (central_not_old R b₀ hd hk c')
  · exact absurd h'.symm (central_not_cap R b₀ hm hlt hd hk i')
  · rfl

include hm hlt in
omit [Fintype V] in
/-- **At least `F + |J|` faces.** -/
theorem faceCount_ge : count R.facePerm + J.card ≤ count (ψ R b₀ hd hk) := by
  have hle := Nat.card_le_card_of_injective _ (faceList_injective R b₀ hm hlt hd hk)
  have hcount : count R.facePerm = Fintype.card R.Face := Nat.card_eq_fintype_card
  have pos : 0 < Fintype.card R.Face := Fintype.card_pos_iff.mpr ⟨R.faceOf b₀⟩
  have hdom : Nat.card ({c : R.Face // c ≠ R.faceOf b₀} ⊕ (J ⊕ Unit)) =
      Fintype.card R.Face - 1 + (J.card + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_coe]
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  change _ ≤ Nat.card _
  omega

end Chord

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
theorem chordGraph_connected (G : PlanarHom.MultiGraph V E) (endpoint : ℕ → V) (J : Finset ℕ)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) :
    ∀ u v, (chordGraph G endpoint J).componentSetoid Finset.univ u v := by
  intro u v
  induction connected u v with
  | rel a b step =>
    obtain ⟨e, -, hs, hd⟩ := step
    exact Relation.EqvGen.rel _ _ ⟨.inl e, Finset.mem_univ _, hs, hd⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

namespace Chord

variable {G : PlanarHom.MultiGraph V E} (R : RotationRows G) (b₀ : Dart E)
variable {k : ℕ} {J : Finset ℕ} {m : ℕ → ℕ}
variable (hm : ∀ i j, i < j → j < k → m i < m j) (hlt : ∀ j, j < k → m j < Star.period R b₀)
variable (hd : ∀ i j, i < k → j < k →
  tail (G := G) (fun j => Star.walk R b₀ (m j)) i = tail (fun j => Star.walk R b₀ (m j)) j → i = j)
variable (hk : ∀ j ∈ J, j + 1 < k)
variable (connected : ∀ u v, G.componentSetoid Finset.univ u v)
variable (euler : Fintype.card V + count R.facePerm = Fintype.card E + 2)
include hm hlt connected euler

/-- **Chords inside one face keep genus zero** (Section 48). -/
theorem euler_rows :
    Fintype.card V + count (ψ R b₀ hd hk) = Fintype.card (E ⊕ J) + 2 := by
  have upper := card_add_faceCount_le (rows R (fun j => Star.walk R b₀ (m j)) hd hk) (old b₀)
    (chordGraph_connected G _ J connected)
  have lower := faceCount_ge R b₀ hm hlt hd hk
  rw [Fintype.card_sum, Fintype.card_coe] at upper ⊢
  change _ + count (ψ R b₀ hd hk) ≤ _ at upper
  omega

/-- **Every chosen vertex keeps a corner on the central face** (Section 48). -/
theorem pinDart_central (j : ℕ) (hj : j < k) :
    (ψ R b₀ hd hk).SameCycle (pinDart R b₀ m J j) (central (J := J) R b₀ m k) := by
  have inj := faceList_injective R b₀ hm hlt hd hk
  have hcard : Nat.card (Quotient (Perm.SameCycle.setoid (ψ R b₀ hd hk))) ≤
      Nat.card ({c : R.Face // c ≠ R.faceOf b₀} ⊕ (J ⊕ Unit)) := by
    have e := euler_rows R b₀ hm hlt hd hk connected euler
    have hcount : count R.facePerm = Fintype.card R.Face := Nat.card_eq_fintype_card
    have pos : 0 < Fintype.card R.Face := Fintype.card_pos_iff.mpr ⟨R.faceOf b₀⟩
    rw [Fintype.card_sum, Fintype.card_coe] at e
    rw [Nat.card_eq_fintype_card (α := _ ⊕ _), Fintype.card_sum, Fintype.card_sum,
        Fintype.card_unit,
      Fintype.card_coe]
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    change count (ψ R b₀ hd hk) ≤ _
    omega
  obtain ⟨s, hs⟩ := (inj.bijective_of_nat_card_le hcard).2 (Quotient.mk _ (pinDart R b₀ m J j))
  have hwalk : m j < Star.period R b₀ := hlt j hj
  rcases s with c | i | u
  · have h' : (ψ R b₀ hd hk).SameCycle (old c.1.out) (pinDart R b₀ m J j) := Quotient.exact hs
    obtain ⟨n, hn⟩ := old_sameCycle R b₀ hd hk _ (outface R b₀ c) h'
    unfold pinDart at hn
    split_ifs at hn
    · exact absurd hn (by simp [old, fw])
    · apply absurd (outface R b₀ c)
      rw [not_not, ← Star.faceOf_pow R _ n, ← old_injective hn]
      exact Star.faceOf_walk R b₀ _
  · have h' : (ψ R b₀ hd hk).SameCycle (bw i) (pinDart R b₀ m J j) := Quotient.exact hs
    rcases sameCycle_bw R b₀ hm hlt hd hk i h' with h'' | ⟨t, ht, h''⟩
    · unfold pinDart at h''
      split_ifs at h'' <;> simp [old, fw, bw] at h''
    · unfold pinDart at h''
      split_ifs at h'' with hjJ
      · exact absurd h'' (by simp [old, fw])
      · have hik := hk i.1 i.2
        have e := walk_inj_lt R b₀ hwalk (lt_trans ht (hlt _ hik)) (old_injective h'')
        have : j = i := by
          rcases lt_trichotomy j i with h₁ | h₁ | h₁
          · have := hm j i h₁ (by omega); omega
          · exact h₁
          · rcases Nat.lt_or_ge (i.1 + 1) j with h₂ | h₂
            · have := hm _ j h₂ hj; omega
            · have : j = i.1 + 1 := by omega
              subst this; omega
        exact absurd (this ▸ i.2) hjJ
  · exact (Quotient.exact hs).symm

end Chord

end SymPlGH.Paper.Witnesses
