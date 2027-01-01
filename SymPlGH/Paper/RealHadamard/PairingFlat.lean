module

public import SymPlGH.Paper.RealHadamard.PairingDegreeTwo
public import SymPlGH.Paper.RealHadamard.EulerRun

/-!
# The cluster pairing along a recorded run

The pairing of Section 49 read along a list of steps of the Euler reduction in the
names of the original graph. Each present vertex represents a cluster of original vertices,
those with that representative. Parallel pairs and isolated vertices are passed. At a
degree-two step at `z` with neighbours `u`, `v`, if the indices of `u` and `v` agree the
reading goes on; otherwise the whole cluster of `z` is recoloured, pairing the colours of
positive two-edge product with those of negative product in increasing order. A colouring
passing every test is fixed.

For a legal list of steps removing every vertex, this is a cluster pairing of the Hadamard
colourings of `G` with `q^(r+c)` fixed points (`FlatState.LegalRun.is_cluster_pairing`).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ} {V E : Type} [DecidableEq V] [DecidableEq E]

/-- Give the whole cluster of `z`, the original vertices with representative `z`, the index
`c`. -/
def recolourCluster (S : FlatState V E) (z : V) (c : Fin q) (a : V → Fin q) : V → Fin q :=
  fun x => if S.rep x = z then c else a x

/-- **The cluster pairing along a list of steps**, from the state `S`. At the first
degree-two step whose two neighbours have different indices, the cluster of the eliminated
vertex is recoloured by `colourPairing` of the two-edge products; a colouring passing every
test is fixed. -/
def flatPairing (H : Matrix (Fin q) (Fin q) ℤ) (side : V → Bool) :
    FlatState V E → List (EulerStep V E) → (V → Fin q) → V → Fin q
  | _, [], a => a
  | S, .degreeTwo z u v e₁ e₂ :: ss, a =>
      if a u = a v then flatPairing H side (S.next (.degreeTwo z u v e₁ e₂)) ss a
      else recolourCluster S z (colourPairing (pairValues H side z u v a) (a z)) a
  | S, s :: ss, a => flatPairing H side (S.next s) ss a

/-- The indices of `a` are constant on the clusters of `S`. -/
def Monochrome (S : FlatState V E) (a : V → Fin q) : Prop := ∀ x, a x = a (S.rep x)

/-- The invariants of a replay: present vertices represent themselves, representatives are
idempotent, and the remaining edge occurrences join present vertices on opposite shores. -/
structure FlatInv (G : MultiGraph V E) (side : V → Bool) (S : FlatState V E) : Prop where
  rep_alive : ∀ y ∈ S.alive, S.rep y = y
  rep_rep : ∀ x, S.rep (S.rep x) = S.rep x
  src_alive : ∀ e, e ∉ S.gone → S.src G e ∈ S.alive
  dst_alive : ∀ e, e ∉ S.gone → S.dst G e ∈ S.alive
  proper : ∀ e, e ∉ S.gone → side (S.src G e) ≠ side (S.dst G e)

section Invariants

variable {G : MultiGraph V E} {side : V → Bool}

omit [DecidableEq V] [DecidableEq E] in
theorem flatInv_initial [Fintype V] (hside : G.ProperSide side) :
    FlatInv G side (FlatState.initial : FlatState V E) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => Finset.mem_univ _, fun _ _ => Finset.mem_univ _,
    fun e _ => hside e⟩

omit [DecidableEq V] [DecidableEq E] in
theorem FlatInv.side_eq {S : FlatState V E} (hI : FlatInv G side S) {e : E} {z u : V}
    (he : e ∉ S.gone) (h : S.Joins G e z u) : side u ≠ side z := by
  have := hI.proper e he
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at this
  · exact this.symm
  · exact this

theorem FlatInv.next {S : FlatState V E} (hI : FlatInv G side S) {s : EulerStep V E}
    (hL : S.Legal G s) : FlatInv G side (S.next s) := by
  cases s with
  | parallel e f =>
    exact ⟨hI.rep_alive, hI.rep_rep,
      fun x hx => hI.src_alive x fun h => hx (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem h)),
      fun x hx => hI.dst_alive x fun h => hx (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem h)),
      fun x hx => hI.proper x fun h => hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
  | isolated z =>
    obtain ⟨_, hz⟩ := hL
    refine ⟨fun y hy => hI.rep_alive y (Finset.mem_of_mem_erase hy), hI.rep_rep,
      fun x hx => Finset.mem_erase.mpr ⟨(hz x hx).1, hI.src_alive x hx⟩,
      fun x hx => Finset.mem_erase.mpr ⟨(hz x hx).2, hI.dst_alive x hx⟩, hI.proper⟩
  | degreeTwo z u v e₁ e₂ =>
    obtain ⟨hzA, huA, hvA, he₁, he₂, hj₁, hj₂, hinc, hu, hv, huv⟩ := hL
    have hsuv : side u = side v := by
      have h1 := hI.side_eq he₁ hj₁
      have h2 := hI.side_eq he₂ hj₂
      revert h1 h2
      cases side u <;> cases side v <;> cases side z <;> simp
    have hrv : S.rep v = v := hI.rep_alive v hvA
    have hru : S.rep u = u := hI.rep_alive u huA
    -- the new representative of a present endpoint
    have hgone : ∀ x, x ∉ (S.next (.degreeTwo z u v e₁ e₂)).gone → x ∉ S.gone ∧ x ≠ e₁ ∧ x ≠
        e₂ := by
      intro x hx
      simp only [FlatState.next, Finset.mem_insert, not_or] at hx
      exact ⟨hx.2.2, hx.1, hx.2.1⟩
    have hnz : ∀ x, x ∉ S.gone → x ≠ e₁ → x ≠ e₂ → S.src G x ≠ z ∧ S.dst G x ≠ z := by
      intro x hx h1 h2
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases hinc x hx (Or.inl h) with h' | h' <;> contradiction
      · rcases hinc x hx (Or.inr h) with h' | h' <;> contradiction
    have hcur : ∀ y, y ∈ S.alive → y ≠ z →
        (if y = v then u else y) ∈ (S.next (.degreeTwo z u v e₁ e₂)).alive := by
      intro y hy hyz
      simp only [FlatState.next]
      split_ifs with h
      · exact Finset.mem_erase.mpr ⟨huv, Finset.mem_erase.mpr ⟨hu, huA⟩⟩
      · exact Finset.mem_erase.mpr ⟨h, Finset.mem_erase.mpr ⟨hyz, hy⟩⟩
    refine ⟨fun y hy => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [FlatState.next, Finset.mem_erase] at hy ⊢
      rw [hI.rep_alive y hy.2.2, ite_eq_right hy.1]
    · simp only [FlatState.next]
      by_cases h : S.rep x = v
      · rw [ite_eq_left h, ite_eq_right (by rw [hru]; exact huv), hru]
      · rw [ite_eq_right h, hI.rep_rep, ite_eq_right h]
    · obtain ⟨hx1, hx2, hx3⟩ := hgone x hx
      exact hcur _ (hI.src_alive x hx1) (hnz x hx1 hx2 hx3).1
    · obtain ⟨hx1, hx2, hx3⟩ := hgone x hx
      exact hcur _ (hI.dst_alive x hx1) (hnz x hx1 hx2 hx3).2
    · obtain ⟨hx1, _, _⟩ := hgone x hx
      have hp := hI.proper x hx1
      change side (if S.src G x = v then u else S.src G x) ≠
        side (if S.dst G x = v then u else S.dst G x)
      split_ifs with h1 h2 h2
      · rw [h1, h2] at hp; exact absurd rfl hp
      · rw [hsuv, ← h1]; exact hp
      · rw [hsuv, ← h2]; exact hp
      · exact hp

end Invariants

section Products

variable [Fintype E] {G : MultiGraph V E} {side : V → Bool}

omit [DecidableEq V] in
theorem flatProduct_initial [Fintype V] (a : V → Fin q) :
    flatProduct G H side (FlatState.initial : FlatState V E) a = sidedWeight G H side a := by
  simp [flatProduct, sidedWeight, FlatState.initial, FlatState.src, FlatState.dst]

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem sidedFactor_of_flatJoins {S : FlatState V E} (hI : FlatInv G side S) (a : V → Fin q)
    {e : E} (he : e ∉ S.gone) {x y : V} (h : S.Joins G e x y) :
    sidedFactor H side a (S.src G e) (S.dst G e) = sidedFactor H side a x y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · have hp := hI.proper e he
    rw [h1, h2] at hp ⊢
    exact sidedFactor_comm a hp.symm

omit [DecidableEq V] in
theorem flatProduct_empty {S : FlatState V E} (hI : FlatInv G side S) (hS : S.alive = ∅)
    (a : V → Fin q) : flatProduct G H side S a = 1 := by
  unfold flatProduct
  rw [Finset.filter_false_of_mem fun e _ he => by
    simpa [hS] using hI.src_alive e he]
  rfl

theorem flatProduct_parallel (hH : IsRealHadamard H) {S : FlatState V E} (hI : FlatInv G side S)
    {e f : E} (hL : S.Legal G (.parallel e f)) (a : V → Fin q) :
    flatProduct G H side S a = flatProduct G H side (S.next (.parallel e f)) a := by
  obtain ⟨he, hf, hef, hj⟩ := hL
  unfold flatProduct
  have hset : Finset.univ.filter (fun x => x ∉ S.gone) =
      insert e (insert f (Finset.univ.filter fun x => x ∉ (S.next (.parallel e f)).gone)) := by
    ext x
    simp only [FlatState.next, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      not_or]
    constructor
    · intro hx
      by_cases h1 : x = e
      · exact Or.inl h1
      · by_cases h2 : x = f
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h1, h2, hx⟩)
    · rintro (rfl | rfl | ⟨_, _, hx⟩)
      · exact he
      · exact hf
      · exact hx
  have hef' : e ∉ insert f (Finset.univ.filter fun x => x ∉ (S.next (.parallel e f)).gone) := by
    simp [FlatState.next, hef]
  have hf' : f ∉ Finset.univ.filter fun x => x ∉ (S.next (.parallel e f)).gone := by
    simp [FlatState.next]
  rw [hset, Finset.prod_insert hef', Finset.prod_insert hf', ← mul_assoc,
    sidedFactor_of_flatJoins hI a hf hj]
  have h1 : sidedFactor H side a (S.src G e) (S.dst G e) *
      sidedFactor H side a (S.src G e) (S.dst G e) = 1 := by
    unfold sidedFactor
    split_ifs <;> exact hH.mul_self _ _
  rw [h1, one_mul]
  rfl

/-- The product over the remaining edge occurrences other than `e₁`, `e₂`. -/
def flatRest (G : MultiGraph V E) (H : Matrix (Fin q) (Fin q) ℤ) (side : V → Bool)
    (S : FlatState V E) (e₁ e₂ : E) (a : V → Fin q) : ℤ :=
  ∏ e ∈ ((Finset.univ.filter (fun e => e ∉ S.gone)).erase e₁).erase e₂,
    sidedFactor H side a (S.src G e) (S.dst G e)

variable {S : FlatState V E} {z u v : V} {e₁ e₂ : E}

omit [DecidableEq V] in
theorem flatProduct_eq_pair_mul_rest (hI : FlatInv G side S)
    (hL : S.Legal G (.degreeTwo z u v e₁ e₂)) (a : V → Fin q) :
    flatProduct G H side S a = pairFactor H side z u v a * flatRest G H side S e₁ e₂ a := by
  obtain ⟨_, _, _, he₁, he₂, hj₁, hj₂, _, hu, hv, huv⟩ := hL
  have hne : e₁ ≠ e₂ := by
    rintro rfl
    rcases hj₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hj₂ with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact huv (b1.symm.trans b2)
    · exact hv (a2.symm.trans a1)
    · exact hu (a1.symm.trans a2)
    · exact huv (a1.symm.trans a2)
  unfold flatProduct flatRest pairFactor
  have hm₁ : e₁ ∈ Finset.univ.filter (fun e => e ∉ S.gone) := by simp [he₁]
  have hm₂ : e₂ ∈ (Finset.univ.filter (fun e => e ∉ S.gone)).erase e₁ := by
    simp [he₂, Ne.symm hne]
  rw [← Finset.mul_prod_erase _ _ hm₁, ← Finset.mul_prod_erase _ _ hm₂, ← mul_assoc,
    sidedFactor_of_flatJoins hI a he₁ hj₁, sidedFactor_of_flatJoins hI a he₂ hj₂]

theorem flatRest_recolour (hI : FlatInv G side S) (hL : S.Legal G (.degreeTwo z u v e₁ e₂))
    (c : Fin q) (a : V → Fin q) :
    flatRest G H side S e₁ e₂ (recolourCluster S z c a) = flatRest G H side S e₁ e₂ a := by
  obtain ⟨_, _, _, _, _, _, _, hinc, _, _, _⟩ := hL
  unfold flatRest
  refine Finset.prod_congr rfl fun e he => ?_
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨h2, h1, hg⟩ := he
  have hs : S.src G e ≠ z := fun h => by rcases hinc e hg (Or.inl h) with h' | h' <;> contradiction
  have hd : S.dst G e ≠ z := fun h => by rcases hinc e hg (Or.inr h) with h' | h' <;> contradiction
  refine sidedFactor_congr rfl ?_ ?_
  · simp only [recolourCluster, hI.rep_alive _ (hI.src_alive e hg), hs, ite_false]
  · simp only [recolourCluster, hI.rep_alive _ (hI.dst_alive e hg), hd, ite_false]

theorem flatRest_merge (hI : FlatInv G side S) (hL : S.Legal G (.degreeTwo z u v e₁ e₂))
    (a : V → Fin q) (hauv : a u = a v) :
    flatRest G H side S e₁ e₂ a = flatProduct G H side (S.next (.degreeTwo z u v e₁ e₂)) a := by
  obtain ⟨_, huA, hvA, he₁, he₂, hj₁, hj₂, _, _, _, _⟩ := hL
  have hsuv : side u = side v := by
    have h1 := hI.side_eq he₁ hj₁
    have h2 := hI.side_eq he₂ hj₂
    revert h1 h2
    cases side u <;> cases side v <;> cases side z <;> simp
  unfold flatRest flatProduct
  have hset : ((Finset.univ.filter (fun e => e ∉ S.gone)).erase e₁).erase e₂ =
      Finset.univ.filter (fun e => e ∉ (S.next (.degreeTwo z u v e₁ e₂)).gone) := by
    ext x
    simp only [FlatState.next, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, not_or]
    tauto
  rw [hset]
  refine Finset.prod_congr rfl fun e _ => ?_
  have key : ∀ y : V, side (if y = v then u else y) = side y ∧
      a (if y = v then u else y) = a y := by
    intro y
    split_ifs with h
    · subst h; exact ⟨hsuv, hauv⟩
    · exact ⟨rfl, rfl⟩
  change sidedFactor H side a (S.src G e) (S.dst G e) = sidedFactor H side a
    (if S.src G e = v then u else S.src G e) (if S.dst G e = v then u else S.dst G e)
  exact (sidedFactor_congr (key _).1.symm (key _).2.symm (key _).2.symm)

end Products

section Pairing

variable [Fintype E] {G : MultiGraph V E} {side : V → Bool}

omit [Fintype E] in
theorem monochrome_next_degreeTwo {S : FlatState V E} (_hI : FlatInv G side S) {z u v : V}
    {e₁ e₂ : E} (_hL : S.Legal G (.degreeTwo z u v e₁ e₂)) {a : V → Fin q}
    (ha : Monochrome S a) (hauv : a u = a v) :
    Monochrome (S.next (.degreeTwo z u v e₁ e₂)) a := by
  intro x
  change a x = a (if S.rep x = v then u else S.rep x)
  split_ifs with h
  · rw [ha x, h, hauv]
  · exact ha x

omit [Fintype E] in
theorem monochrome_of_next_degreeTwo {S : FlatState V E} (hI : FlatInv G side S) {z u v : V}
    {e₁ e₂ : E} (hL : S.Legal G (.degreeTwo z u v e₁ e₂)) {b : V → Fin q}
    (hb : Monochrome (S.next (.degreeTwo z u v e₁ e₂)) b) : Monochrome S b ∧ b u = b v := by
  have hrv : S.rep v = v := hI.rep_alive v hL.2.2.1
  have hbv : b v = b u := by
    have := hb v
    change b v = b (if S.rep v = v then u else S.rep v) at this
    rwa [ite_eq_left hrv] at this
  refine ⟨fun x => ?_, hbv.symm⟩
  have := hb x
  change b x = b (if S.rep x = v then u else S.rep x) at this
  split_ifs at this with h
  · rw [this, h, hbv]
  · exact this

/-- The properties of the pairing along the remaining steps, on monochrome colourings. -/
def PairingProps (G : MultiGraph V E) (H : Matrix (Fin q) (Fin q) ℤ) (side : V → Bool)
    (S : FlatState V E) (ι : (V → Fin q) → V → Fin q) : Prop :=
  ∀ a, Monochrome S a →
    Monochrome S (ι a) ∧ ι (ι a) = a ∧
      (ι a ≠ a → flatProduct G H side S (ι a) = - flatProduct G H side S a) ∧
      (ι a = a → flatProduct G H side S a = 1) ∧
      (∀ x y, ι a x ≠ a x → ι a y ≠ a y → a x = a y ∧ ι a x = ι a y)

theorem pairingProps_degreeTwo_ne (hH : IsRealHadamard H) {S : FlatState V E}
    (hI : FlatInv G side S) {z u v : V} {e₁ e₂ : E} (hL : S.Legal G (.degreeTwo z u v e₁ e₂))
    {a : V → Fin q} (ha : Monochrome S a) (hauv : a u ≠ a v) :
    let b := recolourCluster S z (colourPairing (pairValues H side z u v a) (a z)) a
    Monochrome S b ∧ b u = a u ∧ b v = a v ∧ b ≠ a ∧
      recolourCluster S z (colourPairing (pairValues H side z u v b) (b z)) b = a ∧
      flatProduct G H side S b = - flatProduct G H side S a ∧
      (∀ x y, b x ≠ a x → b y ≠ a y → a x = a y ∧ b x = b y) := by
  intro b
  have hL0 := hL
  obtain ⟨hzA, huA, hvA, _, _, _, _, _, hu, hv, _⟩ := hL0
  have hrz : S.rep z = z := hI.rep_alive z hzA
  have hru : S.rep u = u := hI.rep_alive u huA
  have hrv : S.rep v = v := hI.rep_alive v hvA
  set c := colourPairing (pairValues H side z u v a) (a z) with hc
  have hbu : b u = a u := by simp only [b, recolourCluster, hru, hu, ite_false]
  have hbv : b v = a v := by simp only [b, recolourCluster, hrv, hv, ite_false]
  have hbz : b z = c := by
    simp only [b, recolourCluster, hrz, ite_true]
    exact hc.symm
  have hpm := fun c => pairFactor_pm (side := side) (z := z) (u := u) (v := v) hH
    (Function.update a z c)
  have hsum := sum_pairFactor_update (side := side) hH hu hv a hauv
  have hneg := colourPairing_neg_value (pairValues H side z u v a) hpm hsum (a z)
  have hpv : pairValues H side z u v b = pairValues H side z u v a := by
    funext d
    simp only [pairValues, pairFactor, sidedFactor, Function.update_self,
      Function.update_of_ne hu, Function.update_of_ne hv, hbu, hbv]
  have hcne : c ≠ a z := by
    intro h
    rw [← hc, h] at hneg
    rcases hpm (a z) with h3 | h3 <;> simp only [pairValues] at hneg <;> rw [h3] at hneg <;>
      norm_num at hneg
  refine ⟨fun x => ?_, hbu, hbv, fun h => hcne (by rw [← hbz, h]), ?_, ?_, ?_⟩
  · simp only [b, recolourCluster]
    split_ifs with h1 h2 h2
    · rfl
    · rw [hI.rep_rep, h1] at h2; exact absurd rfl h2
    · rw [hI.rep_rep] at h2; exact absurd h2 h1
    · exact ha x
  · rw [hpv, hbz, hc, colourPairing_involutive (pairValues H side z u v a) hpm hsum]
    funext x
    simp only [b, recolourCluster]
    split_ifs with h
    · rw [ha x, h]
    · rfl
  · rw [flatProduct_eq_pair_mul_rest hI hL, flatProduct_eq_pair_mul_rest hI hL,
      flatRest_recolour hI hL, ← pairValues_self H side b, hpv, hbz, hneg, pairValues_self,
      neg_mul]
  · intro x y hx hy
    have hx' : S.rep x = z := by
      by_contra h
      exact hx (by simp only [b, recolourCluster, h, ite_false])
    have hy' : S.rep y = z := by
      by_contra h
      exact hy (by simp only [b, recolourCluster, h, ite_false])
    refine ⟨by rw [ha x, ha y, hx', hy'], ?_⟩
    simp only [b, recolourCluster, hx', hy', ite_true]

theorem pairingProps_flatPairing (hH : IsRealHadamard H) :
    ∀ (ss : List (EulerStep V E)) (S : FlatState V E), FlatInv G side S →
      FlatState.LegalRun G S ss → (S.run ss).alive = ∅ →
      PairingProps G H side S (flatPairing H side S ss) := by
  intro ss
  induction ss with
  | nil =>
    intro S hI _ hS a _
    refine ⟨‹_›, rfl, fun h => absurd rfl h, fun _ => flatProduct_empty hI hS a,
      fun x _ hx => absurd rfl hx⟩
  | cons s ss ih =>
    intro S hI hL hS a ha
    have hI' := hI.next hL.1
    have ih' := ih (S.next s) hI' hL.2 hS
    cases s with
    | parallel e f =>
      have hp := flatProduct_parallel (H := H) hH hI hL.1
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih' a ha
      exact ⟨h1, h2, fun h => by rw [hp, hp]; exact h3 h, fun h => by rw [hp]; exact h4 h, h5⟩
    | isolated z =>
      exact ih' a ha
    | degreeTwo z u v e₁ e₂ =>
      by_cases hauv : a u = a v
      · have hF : ∀ b : V → Fin q, b u = b v →
            flatPairing H side S (.degreeTwo z u v e₁ e₂ :: ss) b =
              flatPairing H side (S.next (.degreeTwo z u v e₁ e₂)) ss b := fun b hb =>
          ite_eq_left hb
        have hmono := monochrome_next_degreeTwo hI hL.1 ha hauv
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih' a hmono
        obtain ⟨hb1, hbuv⟩ := monochrome_of_next_degreeTwo hI hL.1 h1
        have hW : ∀ b : V → Fin q, b u = b v → flatProduct G H side S b =
            flatProduct G H side (S.next (.degreeTwo z u v e₁ e₂)) b := fun b hb => by
          rw [flatProduct_eq_pair_mul_rest hI hL.1, pairFactor_eq_one hH b hb, one_mul,
            flatRest_merge hI hL.1 b hb]
        rw [hF a hauv]
        refine ⟨hb1, by rw [hF _ hbuv, h2], fun h => ?_, fun h => ?_, h5⟩
        · rw [hW _ hbuv, hW a hauv]; exact h3 h
        · rw [hW a hauv]; exact h4 h
      · have hF : flatPairing H side S (.degreeTwo z u v e₁ e₂ :: ss) a =
            recolourCluster S z (colourPairing (pairValues H side z u v a) (a z)) a :=
          ite_eq_right hauv
        obtain ⟨hb1, hbu, hbv, hne, hinv, hneg, hcl⟩ :=
          pairingProps_degreeTwo_ne (H := H) hH hI hL.1 ha hauv
        have hbuv : ¬ (recolourCluster S z (colourPairing (pairValues H side z u v a) (a z)) a) u =
            (recolourCluster S z (colourPairing (pairValues H side z u v a) (a z)) a) v := by
          rw [hbu, hbv]; exact hauv
        rw [hF]
        refine ⟨hb1, ?_, fun _ => hneg, fun h => absurd h hne, hcl⟩
        rw [show flatPairing H side S (.degreeTwo z u v e₁ e₂ :: ss)
            (recolourCluster S z (colourPairing (pairValues H side z u v a) (a z)) a) =
            recolourCluster S z (colourPairing (pairValues H side z u v
              (recolourCluster S z (colourPairing (pairValues H side z u v a) (a z)) a))
              ((recolourCluster S z (colourPairing (pairValues H side z u v a) (a z)) a) z))
              (recolourCluster S z (colourPairing (pairValues H side z u v a) (a z)) a) from
          ite_eq_right hbuv]
        exact hinv

/-- **The cluster pairing along a recorded run.** For a legal list of steps removing every
vertex and a proper shore assignment, `flatPairing` is a cluster pairing of the Hadamard
colourings of `G` with `q^(r+c)` fixed points, `r` and `c` the numbers of degree-two and
isolated steps. -/
theorem FlatState.LegalRun.is_cluster_pairing [Fintype V] (hH : IsRealHadamard H)
    {ss : List (EulerStep V E)} (h : FlatState.LegalRun G FlatState.initial ss)
    (hempty : (FlatState.initial.run ss : FlatState V E).alive = ∅)
    (hside : G.ProperSide side) :
    IsClusterPairing G H side (flatPairing H side FlatState.initial ss)
      (q ^ (FlatState.merges ss + FlatState.isolates ss)) := by
  have hP := pairingProps_flatPairing (G := G) (side := side) (H := H) hH ss _
    (flatInv_initial hside) h hempty
  have hmono : ∀ a : V → Fin q, Monochrome (FlatState.initial : FlatState V E) a :=
    fun a x => rfl
  have hinv : Function.Involutive (flatPairing H side (FlatState.initial : FlatState V E) ss) :=
    fun a => (hP a (hmono a)).2.1
  have hneg : ∀ a, flatPairing H side FlatState.initial ss a ≠ a →
      sidedWeight G H side (flatPairing H side FlatState.initial ss a) =
        - sidedWeight G H side a := fun a ha => by
    rw [← flatProduct_initial, ← flatProduct_initial]
    exact (hP a (hmono a)).2.2.1 ha
  have hfix : ∀ a, flatPairing H side FlatState.initial ss a = a →
      sidedWeight G H side a = 1 := fun a ha => by
    rw [← flatProduct_initial]
    exact (hP a (hmono a)).2.2.2.1 ha
  refine ⟨hinv, hneg, hfix, fun a => (hP a (hmono a)).2.2.2.2, ?_⟩
  classical
  have hsum := sum_eq_card_fixed (sidedWeight G H side) _ hinv hneg fun a ha _ => hfix a ha
  have hval := (h.euler_reduction hempty).sidedValue_eq hH side hside
  have hcard : Nat.card {a // sidedWeight G H side a ≠ 0 ∧
      flatPairing H side FlatState.initial ss a = a} =
      Nat.card {a // flatPairing H side FlatState.initial ss a = a} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun a =>
      ⟨fun h => h.2, fun h => ⟨sidedWeight_ne_zero hH G side a, h⟩⟩)
  rw [← hcard]
  have h2 : ((Nat.card {a // sidedWeight G H side a ≠ 0 ∧
      flatPairing H side FlatState.initial ss a = a} : ℕ) : ℤ) =
      ((q ^ (FlatState.merges ss + FlatState.isolates ss) : ℕ) : ℤ) := by
    rw [← hsum]
    push_cast
    exact hval
  exact_mod_cast h2

end Pairing

end SymPlGH.Paper.RealHadamard
