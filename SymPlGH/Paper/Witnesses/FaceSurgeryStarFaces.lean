module

public import SymPlGH.Paper.Witnesses.FaceSurgeryStar

/-!
# The faces of a star in one face

Walk around the chosen face from a dart `b₀`, and take corner darts at strictly
increasing walk positions `m 0 < m 1 < ⋯ < m (k-1)` below the length of the face,
at distinct vertices. In the star rotation the face walk from the spoke dart
`outD i` runs along the old face from `dᵢ` up to the dart before the next corner
dart, enters the next spoke and returns to `outD i`. These `k` sectors are
pairwise distinct, and every other old face is still a face. This gives at least
`F - 1 + k` faces, enough for planarity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open Equiv

variable {V E : Type} [DecidableEq E] [DecidableEq V] [Fintype V] [Fintype E]

namespace Star

variable {k : ℕ} {G : PlanarHom.MultiGraph V E} (R : RotationRows G) (b₀ : Dart E)

/-- The walk around the face of `b₀`. -/
def walk (n : ℕ) : Dart E := (R.facePerm ^ n) b₀

/-- The length of the face of `b₀`. -/
def period : ℕ := Function.minimalPeriod R.facePerm b₀

omit [DecidableEq V] [Fintype V] in
theorem period_pos : 0 < period R b₀ :=
  Function.minimalPeriod_pos_of_mem_periodicPts (R.facePerm.injective.mem_periodicPts b₀)

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem walk_succ (n : ℕ) : R.facePerm (walk R b₀ n) = walk R b₀ (n + 1) := by
  unfold walk
  rw [pow_succ', Perm.mul_apply]

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem walk_mod (n : ℕ) : walk R b₀ (n % period R b₀) = walk R b₀ n :=
  Function.iterate_mod_minimalPeriod_eq

omit [DecidableEq V] [Fintype V] in
theorem walk_eq_walk_iff (a b : ℕ) :
    walk R b₀ a = walk R b₀ b ↔ a % period R b₀ = b % period R b₀ := by
  rw [← walk_mod R b₀ a, ← walk_mod R b₀ b]
  exact Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (Nat.mod_lt _ (period_pos R b₀)) (Nat.mod_lt _ (period_pos R b₀))

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem faceOf_pow (x : Dart E) (n : ℕ) : R.faceOf ((R.facePerm ^ n) x) = R.faceOf x :=
  Quotient.sound ⟨-(n : ℤ), by rw [zpow_neg, zpow_natCast]; exact Equiv.symm_apply_apply _ _⟩

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem faceOf_walk (n : ℕ) : R.faceOf (walk R b₀ n) = R.faceOf b₀ := faceOf_pow R b₀ n

variable (m : Fin k → ℕ)

/-- The walk position at which the sector of spoke `i` ends. -/
def target (i : Fin k) : ℕ :=
  if (i : ℕ) + 1 < k then m (finRotate k i) else m (finRotate k i) + period R b₀

variable {m} (hm : StrictMono m) (hlt : ∀ i, m i < period R b₀)
include hm hlt

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem lt_target (i : Fin k) : m i < target R b₀ m i := by
  unfold target
  split
  · rename_i h
    apply hm
    rw [Fin.lt_def, finRotate_val, ite_eq_left h]
    omega
  · have := hlt i
    omega

omit hm hlt [DecidableEq V] [Fintype V] in
theorem walk_target (i : Fin k) :
    walk R b₀ (target R b₀ m i) = walk R b₀ (m (finRotate k i)) := by
  unfold target
  split
  · rfl
  · rw [walk_eq_walk_iff, Nat.add_mod_right]

omit [DecidableEq V] [Fintype V] in
theorem walk_ne_corner (i : Fin k) (n : ℕ) (h₁ : m i < n) (h₂ : n < target R b₀ m i) (j : Fin k) :
    walk R b₀ n ≠ walk R b₀ (m j) := by
  rw [Ne, walk_eq_walk_iff, Nat.mod_eq_of_lt (hlt j)]
  intro heq
  unfold target at h₂
  have mono : ∀ a b : Fin k, m a < m b ↔ a < b := fun a b => hm.lt_iff_lt
  split at h₂
  · rename_i hk
    have hrot : ((finRotate k i : Fin k) : ℕ) = i + 1 := by rw [finRotate_val, ite_eq_left hk]
    have hn : n < period R b₀ := lt_trans h₂ (hlt _)
    rw [Nat.mod_eq_of_lt hn] at heq
    have a := (mono i j).mp (by omega)
    have b := (mono j (finRotate k i)).mp (by omega)
    rw [Fin.lt_def] at a b
    omega
  · rename_i hk
    have hrot : ((finRotate k i : Fin k) : ℕ) = 0 := by rw [finRotate_val, ite_eq_right hk]
    by_cases hn : n < period R b₀
    · rw [Nat.mod_eq_of_lt hn] at heq
      have a := (mono i j).mp (by omega)
      rw [Fin.lt_def] at a
      omega
    · have hmod : n % period R b₀ = n - period R b₀ := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := hlt (finRotate k i); omega)]
      rw [hmod] at heq
      have a : m j < m (finRotate k i) := by omega
      rw [mono, Fin.lt_def, hrot] at a
      omega

variable (hd : Function.Injective (tail (G := G) (fun i => walk R b₀ (m i))))

/-- The face permutation of the star rotation. -/
abbrev φ' := (rows R (fun i => walk R b₀ (m i)) hd).facePerm

include hd in
omit [Fintype V] in
theorem sector_iter (i : Fin k) (t : ℕ) (ht : m i + t < target R b₀ m i) :
    (φ' R b₀ hd ^ (t + 1)) (outD i) = old (walk R b₀ (m i + t)) := by
  induction t with
  | zero => rw [zero_add, pow_one, facePerm_outD, Nat.add_zero]
  | succ t ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega), facePerm_old_of_ne _ _ hd _ (fun j => by
      rw [walk_succ]; exact walk_ne_corner R b₀ hm hlt i _ (by omega) ht j), walk_succ]
    rfl

include hd in
omit [Fintype V] in
theorem sector_last (i : Fin k) :
    (φ' R b₀ hd ^ (target R b₀ m i - m i + 1)) (outD i) = inD (finRotate k i) := by
  have hlt' := lt_target R b₀ hm hlt i
  obtain ⟨t, ht⟩ : ∃ t, target R b₀ m i - m i = t + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [ht, pow_succ', Perm.mul_apply, sector_iter R b₀ hm hlt hd i t (by omega),
    facePerm_old_of_eq _ _ hd _ (finRotate k i)]
  rw [walk_succ, show m i + t + 1 = target R b₀ m i by omega, walk_target R b₀]

include hd in
omit [Fintype V] in
theorem sector_close (i : Fin k) :
    (φ' R b₀ hd ^ (target R b₀ m i - m i + 2)) (outD i) = outD i := by
  rw [pow_succ', Perm.mul_apply, sector_last R b₀ hm hlt hd, facePerm_inD, Equiv.symm_apply_apply]

include hd in
omit [Fintype V] in
theorem sector_only_outD (i : Fin k) (n : ℕ) (hn : n < target R b₀ m i - m i + 2) (j : Fin k)
    (h : (φ' R b₀ hd ^ n) (outD i) = outD j) : j = i := by
  have hlt' := lt_target R b₀ hm hlt i
  rcases n with _ | n
  · exact (outD_inj.mp h).symm
  · by_cases hn' : n + 1 = target R b₀ m i - m i + 1
    · rw [hn', sector_last R b₀ hm hlt hd] at h
      exact absurd h (inD_ne_outD _ _)
    · rw [sector_iter R b₀ hm hlt hd i n (by omega)] at h
      exact absurd h (old_ne_outD _ _)

include hd in
omit [Fintype V] in
theorem not_sameCycle_outD {i j : Fin k} (h : (φ' R b₀ hd).SameCycle (outD i) (outD j)) : j =
    i := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have per : Function.IsPeriodicPt (φ' R b₀ hd) (target R b₀ m i - m i + 2) (outD i) :=
    sector_close R b₀ hm hlt hd i
  have hmod := per.iterate_mod_apply n
  change (φ' R b₀ hd ^ (n % _)) (outD i) = (φ' R b₀ hd ^ n) (outD i) at hmod
  rw [hn] at hmod
  exact sector_only_outD R b₀ hm hlt hd i _ (Nat.mod_lt _ (by omega)) j hmod

include hd in
omit hm hlt [Fintype V] [Fintype E] in
theorem old_iter (x : Dart E) (hx : R.faceOf x ≠ R.faceOf b₀) (n : ℕ) :
    (φ' R b₀ hd ^ n) (old x) = old ((R.facePerm ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, facePerm_old_of_ne, pow_succ', Perm.mul_apply]
    intro j heq
    apply hx
    rw [← faceOf_pow R x (n + 1), pow_succ', Perm.mul_apply, heq]
    exact faceOf_walk R b₀ _

omit hm hlt [Fintype V] in
include hd in
theorem old_sameCycle (x : Dart E) (hx : R.faceOf x ≠ R.faceOf b₀) {y : Dart (E ⊕ Fin k)}
    (h : (φ' R b₀ hd).SameCycle (old x) y) : ∃ n : ℕ, y = old ((R.facePerm ^ n) x) := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  exact ⟨n, by rw [← hn, old_iter R b₀ hd x hx]⟩

include hd in
omit [Fintype V] in
/-- **At least `F - 1 + k` faces.** -/
theorem faceCount_ge : count R.facePerm - 1 + k ≤ count (φ' R b₀ hd) := by
  let f₀ := R.faceOf b₀
  let Ψ : {c : R.Face // c ≠ f₀} ⊕ Fin k → Quotient (Perm.SameCycle.setoid (φ' R b₀ hd))
    | .inl c => Quotient.mk _ (old c.1.out)
    | .inr i => Quotient.mk _ (outD i)
  have outface (c : {c : R.Face // c ≠ f₀}) : R.faceOf c.1.out ≠ f₀ := by
    change Quotient.mk _ c.1.out ≠ f₀
    rw [Quotient.out_eq]
    exact c.2
  have hΨ : Function.Injective Ψ := by
    rintro (c | i) (c' | i') h
    · have h' : (φ' R b₀ hd).SameCycle (old c.1.out) (old c'.1.out) := Quotient.exact h
      obtain ⟨n, hn⟩ := old_sameCycle R b₀ hd _ (outface c) h'
      have hn' := old_injective hn
      congr 1
      apply Subtype.ext
      rw [← Quotient.out_eq c.1, ← Quotient.out_eq c'.1]
      change R.faceOf _ = R.faceOf _
      rw [hn', faceOf_pow]
    · have h' : (φ' R b₀ hd).SameCycle (old c.1.out) (outD i') := Quotient.exact h
      obtain ⟨n, hn⟩ := old_sameCycle R b₀ hd _ (outface c) h'
      exact absurd hn.symm (old_ne_outD _ _)
    · have h' : (φ' R b₀ hd).SameCycle (old c'.1.out) (outD i) := (Quotient.exact h).symm
      obtain ⟨n, hn⟩ := old_sameCycle R b₀ hd _ (outface c') h'
      exact absurd hn.symm (old_ne_outD _ _)
    · have h' : (φ' R b₀ hd).SameCycle (outD i) (outD i') := Quotient.exact h
      rw [not_sameCycle_outD R b₀ hm hlt hd h']
  have hle := Nat.card_le_card_of_injective Ψ hΨ
  have hcount : count R.facePerm = Fintype.card R.Face := Nat.card_eq_fintype_card
  have hdom : Nat.card ({c : R.Face // c ≠ f₀} ⊕ Fin k) = Fintype.card R.Face - 1 + k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [hcount, ← hdom]
  exact hle

end Star

/-! ### Connectivity and planarity -/

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
theorem starGraph_connected {k : ℕ} (G : PlanarHom.MultiGraph V E) (spoke : Fin k → V) (hk : 0 < k)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) :
    ∀ u v, (starGraph G spoke).componentSetoid Finset.univ u v := by
  have lift : ∀ u v, G.componentSetoid Finset.univ u v →
      (starGraph G spoke).componentSetoid Finset.univ (some u) (some v) := by
    intro u v h
    induction h with
    | rel a b step =>
      obtain ⟨e, -, hs, hd⟩ := step
      exact Relation.EqvGen.rel _ _ ⟨.inl e, Finset.mem_univ _, by simp [starGraph, hs],
        by simp [starGraph, hd]⟩
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have centre : ∀ u, (starGraph G spoke).componentSetoid Finset.univ u none := by
    rintro (_ | u)
    · exact Relation.EqvGen.refl _
    · let i : Fin k := ⟨0, hk⟩
      have spokeEdge : (starGraph G spoke).componentSetoid Finset.univ none (some (spoke i)) :=
        Relation.EqvGen.rel _ _ ⟨.inr i, Finset.mem_univ _, rfl, rfl⟩
      exact Relation.EqvGen.trans _ _ _ (lift u (spoke i) (connected _ _))
        (Relation.EqvGen.symm _ _ spokeEdge)
  intro u v
  exact Relation.EqvGen.trans _ _ _ (centre u) (Relation.EqvGen.symm _ _ (centre v))

/-- **A star in one face keeps a connected genus-zero map planar** (Section 48, pins on one face).
Let `G` be connected with a genus-zero rotation system `R`, and
take `k ≥ 1` darts on the face of `b₀`, at strictly increasing positions
`m 0 < ⋯ < m (k-1)` of the walk around that face, with distinct tails. Then `G`
plus a new vertex joined by one spoke to each of these tails is planar. -/
theorem starGraph_planar_of_walk {k : ℕ} {G : PlanarHom.MultiGraph V E} (R : RotationRows G)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (euler : Fintype.card V + count R.facePerm = Fintype.card E + 2)
    (b₀ : Dart E) (hk : 0 < k) (m : Fin k → ℕ) (hm : StrictMono m)
    (hlt : ∀ i, m i < Star.period R b₀)
    (hd : Function.Injective (Star.tail (G := G) (fun i => Star.walk R b₀ (m i)))) :
    (starGraph G (Star.tail (G := G) (fun i => Star.walk R b₀ (m i)))).Planar := by
  apply planar_of_faceCount_ge (Star.rows R _ hd) (Star.outD ⟨0, hk⟩)
    (starGraph_connected G _ hk connected)
  have faces := Star.faceCount_ge R b₀ hm hlt hd
  have pos : 0 < count R.facePerm := by
    have : Nonempty (Quotient (Perm.SameCycle.setoid R.facePerm)) := ⟨Quotient.mk _ b₀⟩
    exact Nat.card_pos
  rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
  change _ ≤ _ + count (Star.φ' R b₀ hd)
  omega

end SymPlGH.Paper.Witnesses
