module

public import SymPlGH.Paper.RealHadamard.PairingRank
public import SymPlGH.Paper.Example.IntrinsicComponents

/-!
# The fixed points of the pairing for real Hadamard matrices

Lemma 49.4(ii). Let `H` be a real Hadamard matrix of order `q`, and `ss` a run of the three
rules on a multigraph `G` (a legal list of steps removing every vertex) with `r` applications
of Rule 3 and `c` of Rule 2. The pairing `runPairing H G ss` of the colourings of the twinned
double flips the twin bit of a vertex of odd degree if there is one, and otherwise keeps the
shores and the twin bits and recolours along the run (`flatPairing`).

* `card_properSide_eq_pow`: a bipartite multigraph has `2^cc(G)` proper shore assignments,
  one naming of the sides for each connected component (`properSideEquiv`).
* `retiring ss`: the vertices at which the run retires a set, one for each application of
  Rule 2 or Rule 3; `retiredAt ss x` is the one retiring the set of `x`. There are `r + c`
  of them (`length_retiring`), and every vertex lies in one retired set.
* `runPairing_fixedPoints` (Lemma 49.4(ii)): if `G` is bipartite and every degree is even,
  the nonzero fixed points of the pairing correspond to the choices of a twin bit for each
  vertex, of a naming of the sides for each connected component (the shore of a chosen
  vertex of the component), and of an index for each retired set; there are
  `2^(|V|+cc(G)) q^(r+c)` of them. Otherwise there is no nonzero fixed point.
* `EulerReduction.exists_twinPairing_components`: the same count for any run of the Euler
  reduction.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

/-! ### Connected components and the namings of the sides -/

section Components

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The connected components of `G`, each given by its set of vertices. -/
abbrev Component (G : MultiGraph V E) : Type :=
  {k : Finset V // k ∈ Finset.univ.image (componentLabel G)}

/-- `cc(G)`, the number of connected components of `G`; an isolated vertex is one. -/
noncomputable def numComponents (G : MultiGraph V E) : ℕ :=
  (Finset.univ.image (componentLabel G)).card

omit [Fintype E] in
theorem card_component (G : MultiGraph V E) : Fintype.card (Component G) = numComponents G :=
  Fintype.card_coe _

/-- The component of a vertex. -/
noncomputable def componentOf (G : MultiGraph V E) (v : V) : Component G :=
  ⟨componentLabel G v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩

/-- A chosen vertex of each component. -/
noncomputable def root {G : MultiGraph V E} (k : Component G) : V :=
  (Finset.mem_image.mp k.2).choose

omit [Fintype E] in
theorem componentLabel_root {G : MultiGraph V E} (k : Component G) :
    componentLabel G (root k) = k.1 :=
  (Finset.mem_image.mp k.2).choose_spec.2

omit [Fintype E] in
theorem componentOf_root {G : MultiGraph V E} (k : Component G) : componentOf G (root k) = k :=
  Subtype.ext (componentLabel_root k)

omit [DecidableEq V] [Fintype E] in
theorem reach_of_componentLabel_eq {G : MultiGraph V E} {u v : V}
    (h : componentLabel G u = componentLabel G v) : Relation.ReflTransGen G.EdgeStep u v := by
  have hv : v ∈ componentLabel G v := mem_componentLabel.mpr .refl
  rw [← h] at hv
  exact mem_componentLabel.mp hv

omit [Fintype E] in
theorem reach_root {G : MultiGraph V E} (v : V) :
    Relation.ReflTransGen G.EdgeStep (root (componentOf G v)) v :=
  reach_of_componentLabel_eq (componentLabel_root (componentOf G v))

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Two proper shore assignments differ by a constant along every path. -/
theorem xor_eq_of_reach {G : MultiGraph V E} {s s₀ : V → Bool} (hs : G.ProperSide s)
    (h₀ : G.ProperSide s₀) {u v : V} (h : Relation.ReflTransGen G.EdgeStep u v) :
    xor (s u) (s₀ u) = xor (s v) (s₀ v) := by
  induction h with
  | refl => rfl
  | @tail b c _ hstep ih =>
    rw [ih]
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hstep
    · have a := hs e
      have a₀ := h₀ e
      rw [h1, h2] at a a₀
      revert a a₀
      cases s b <;> cases s c <;> cases s₀ b <;> cases s₀ c <;> decide
    · have a := hs e
      have a₀ := h₀ e
      rw [h1, h2] at a a₀
      revert a a₀
      cases s b <;> cases s c <;> cases s₀ b <;> cases s₀ c <;> decide

omit [Fintype E] in
/-- **The namings of the sides.** For a proper shore assignment `s₀`, the proper shore
assignments correspond to the choices of a side for the chosen vertex of each component. -/
noncomputable def properSideEquiv {G : MultiGraph V E} {s₀ : V → Bool} (h₀ : G.ProperSide s₀) :
    {s // G.ProperSide s} ≃ (Component G → Bool) where
  toFun s k := s.1 (root k)
  invFun t := ⟨fun v => xor (s₀ v) (xor (s₀ (root (componentOf G v))) (t (componentOf G v))),
    fun e => by
      dsimp only
      have hk : componentOf G (G.src e) = componentOf G (G.dst e) :=
        Subtype.ext (componentLabel_edge G e)
      rw [hk]
      have := h₀ e
      revert this
      cases s₀ (G.src e) <;> cases s₀ (G.dst e) <;>
        cases s₀ (root (componentOf G (G.dst e))) <;> cases t (componentOf G (G.dst e)) <;> decide⟩
  left_inv s := by
    apply Subtype.ext
    funext v
    have hx := xor_eq_of_reach s.2 h₀ (reach_root (G := G) v)
    show xor (s₀ v) (xor (s₀ (root (componentOf G v))) (s.1 (root (componentOf G v)))) = s.1 v
    revert hx
    cases s.1 v <;> cases s₀ v <;> cases s.1 (root (componentOf G v)) <;>
      cases s₀ (root (componentOf G v)) <;> decide
  right_inv t := by
    funext k
    simp only [componentOf_root]
    cases s₀ (root k) <;> cases t k <;> decide

omit [Fintype E] in
/-- **A bipartite multigraph has `2^cc(G)` proper shore assignments.** -/
theorem card_properSide_eq_pow {G : MultiGraph V E} (hbip : Bipartite G) :
    Nat.card {s // G.ProperSide s} = 2 ^ numComponents G := by
  obtain ⟨s₀, h₀⟩ := hbip
  rw [Nat.card_congr (properSideEquiv h₀), Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.card_eq_fintype_card, card_component]

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem card_properSide_eq_zero {G : MultiGraph V E} (hbip : ¬ Bipartite G) :
    Nat.card {s // G.ProperSide s} = 0 := by
  rw [Nat.card_eq_zero]
  exact .inl ⟨fun s => hbip ⟨s.1, s.2⟩⟩

omit [Fintype E] in
open Classical in
/-- The number of proper shore assignments: `2^cc(G)` if `G` is bipartite, `0` otherwise. -/
theorem card_properSide {G : MultiGraph V E} :
    Nat.card {s // G.ProperSide s} = if Bipartite G then 2 ^ numComponents G else 0 := by
  split_ifs with h
  · exact card_properSide_eq_pow h
  · exact card_properSide_eq_zero h

end Components

/-! ### The retired sets of a run -/

section Retired

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : MultiGraph V E}

/-- The vertices at which a list of steps retires a set, in the order of the steps: the
isolated vertex of each application of Rule 2 and the vertex of degree two of each
application of Rule 3. -/
def retiring : List (EulerStep V E) → List V
  | [] => []
  | .parallel _ _ :: ss => retiring ss
  | .isolated z :: ss => z :: retiring ss
  | .degreeTwo z _ _ _ _ :: ss => z :: retiring ss

/-- The vertex at which the set of the current vertex `y` is retired along the steps: Rule 3
at `z` with the neighbours `u`, `v` retires the set of `z` and merges the set of `v` into
that of `u`. -/
def retiredAt : List (EulerStep V E) → V → V
  | [], y => y
  | .parallel _ _ :: ss, y => retiredAt ss y
  | .isolated z :: ss, y => if y = z then z else retiredAt ss y
  | .degreeTwo z u v _ _ :: ss, y => if y = z then z else retiredAt ss (if y = v then u else y)

omit [DecidableEq V] [DecidableEq E] in
theorem length_retiring : ∀ ss : List (EulerStep V E),
    (retiring ss).length = FlatState.merges ss + FlatState.isolates ss
  | [] => rfl
  | .parallel _ _ :: ss => by
    simp only [retiring, FlatState.merges, FlatState.isolates, List.map_cons, List.sum_cons,
      EulerStep.merges, EulerStep.isolates, zero_add]
    exact length_retiring ss
  | .isolated _ :: ss => by
    simp only [retiring, FlatState.merges, FlatState.isolates, List.map_cons, List.sum_cons,
      EulerStep.merges, EulerStep.isolates, List.length_cons, zero_add]
    rw [length_retiring ss, FlatState.merges, FlatState.isolates]
    omega
  | .degreeTwo _ _ _ _ _ :: ss => by
    simp only [retiring, FlatState.merges, FlatState.isolates, List.map_cons, List.sum_cons,
      EulerStep.merges, EulerStep.isolates, List.length_cons, zero_add]
    rw [length_retiring ss, FlatState.merges, FlatState.isolates]
    omega

/-- The retiring vertices are present when they are retired, and the set retired at such a
vertex is its own. -/
theorem retiring_spec : ∀ (ss : List (EulerStep V E)) (S : FlatState V E),
    FlatState.LegalRun G S ss → ∀ z ∈ retiring ss, z ∈ S.alive ∧ retiredAt ss z = z
  | [], _, _, z, hz => absurd hz List.not_mem_nil
  | .parallel e f :: ss, S, hL, z, hz => retiring_spec ss _ hL.2 z hz
  | .isolated z₀ :: ss, S, hL, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hL.1.1, by simp [retiredAt]⟩
    · obtain ⟨ha, hr⟩ := retiring_spec ss _ hL.2 z hz
      have ha' : z ∈ S.alive.erase z₀ := ha
      have hne : z ≠ z₀ := Finset.ne_of_mem_erase ha'
      exact ⟨Finset.mem_of_mem_erase ha', by simp [retiredAt, hne, hr]⟩
  | .degreeTwo z₀ u v e₁ e₂ :: ss, S, hL, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hL.1.1, by simp [retiredAt]⟩
    · obtain ⟨ha, hr⟩ := retiring_spec ss _ hL.2 z hz
      have ha' : z ∈ (S.alive.erase z₀).erase v := ha
      have hnv : z ≠ v := Finset.ne_of_mem_erase ha'
      have hnz : z ≠ z₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha')
      exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha'),
        by simp [retiredAt, hnv, hnz, hr]⟩

theorem nodup_retiring : ∀ (ss : List (EulerStep V E)) (S : FlatState V E),
    FlatState.LegalRun G S ss → (retiring ss).Nodup
  | [], _, _ => List.nodup_nil
  | .parallel e f :: ss, S, hL => nodup_retiring ss _ hL.2
  | .isolated z₀ :: ss, S, hL => by
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_retiring ss _ hL.2⟩
    have ha : z₀ ∈ S.alive.erase z₀ := (retiring_spec ss _ hL.2 z₀ h).1
    simp at ha
  | .degreeTwo z₀ u v e₁ e₂ :: ss, S, hL => by
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_retiring ss _ hL.2⟩
    have ha : z₀ ∈ (S.alive.erase z₀).erase v := (retiring_spec ss _ hL.2 z₀ h).1
    simp at ha

/-- Every present vertex lies in one retired set. -/
theorem retiredAt_mem : ∀ (ss : List (EulerStep V E)) (S : FlatState V E),
    FlatState.LegalRun G S ss → (S.run ss).alive = ∅ → ∀ y ∈ S.alive, retiredAt ss y ∈ retiring ss
  | [], S, _, hS, y, hy => by
    change S.alive = ∅ at hS
    simp [hS] at hy
  | .parallel e f :: ss, S, hL, hS, y, hy => retiredAt_mem ss _ hL.2 hS y hy
  | .isolated z₀ :: ss, S, hL, hS, y, hy => by
    by_cases h : y = z₀
    · subst h; simp [retiredAt, retiring]
    · have := retiredAt_mem ss _ hL.2 hS y (Finset.mem_erase.mpr ⟨h, hy⟩)
      simp [retiredAt, retiring, h, this]
  | .degreeTwo z₀ u v e₁ e₂ :: ss, S, hL, hS, y, hy => by
    obtain ⟨_, huA, _, _, _, _, _, _, huz, _, huv⟩ := hL.1
    by_cases h : y = z₀
    · subst h; simp [retiredAt, retiring]
    · have hy' : (if y = v then u else y) ∈ (S.next (.degreeTwo z₀ u v e₁ e₂)).alive := by
        show _ ∈ (S.alive.erase z₀).erase v
        split_ifs with hv
        · exact Finset.mem_erase.mpr ⟨huv, Finset.mem_erase.mpr ⟨huz, huA⟩⟩
        · exact Finset.mem_erase.mpr ⟨hv, Finset.mem_erase.mpr ⟨h, hy⟩⟩
      have := retiredAt_mem ss _ hL.2 hS _ hy'
      simp only [retiredAt, retiring, h, ite_false]
      exact List.mem_cons_of_mem _ this

/-- **The tests of a run pass exactly when each retired set has one index.** -/
theorem allPass_iff {q : ℕ} : ∀ (ss : List (EulerStep V E)) (S : FlatState V E),
    FlatState.LegalRun G S ss → (S.run ss).alive = ∅ → ∀ a : V → Fin q,
      (AllPass S ss a ↔ ∀ y ∈ S.alive, a y = a (retiredAt ss y))
  | [], S, _, hS, a => by
    change S.alive = ∅ at hS
    simp [AllPass, hS]
  | .parallel e f :: ss, S, hL, hS, a => allPass_iff ss _ hL.2 hS a
  | .isolated z₀ :: ss, S, hL, hS, a => by
    rw [show AllPass S (.isolated z₀ :: ss) a = AllPass (S.next (.isolated z₀)) ss a from rfl,
      allPass_iff ss _ hL.2 hS a]
    constructor
    · intro h y hy
      by_cases hz : y = z₀
      · subst hz; simp [retiredAt]
      · simp only [retiredAt, hz, ite_false]
        exact h y (Finset.mem_erase.mpr ⟨hz, hy⟩)
    · intro h y hy
      have hy' : y ∈ S.alive.erase z₀ := hy
      have := h y (Finset.mem_of_mem_erase hy')
      simp only [retiredAt, Finset.ne_of_mem_erase hy', ite_false] at this
      exact this
  | .degreeTwo z₀ u v e₁ e₂ :: ss, S, hL, hS, a => by
    obtain ⟨_, huA, hvA, _, _, _, _, _, huz, hvz, huv⟩ := hL.1
    have hu' : u ∈ (S.next (.degreeTwo z₀ u v e₁ e₂)).alive :=
      Finset.mem_erase.mpr ⟨huv, Finset.mem_erase.mpr ⟨huz, huA⟩⟩
    rw [show AllPass S (.degreeTwo z₀ u v e₁ e₂ :: ss) a =
        (a u = a v ∧ AllPass (S.next (.degreeTwo z₀ u v e₁ e₂)) ss a) from rfl,
      allPass_iff ss _ hL.2 hS a]
    constructor
    · rintro ⟨huv', h⟩ y hy
      by_cases hz : y = z₀
      · subst hz; simp [retiredAt]
      · by_cases hv : y = v
        · subst hv
          simp only [retiredAt, hz, ite_false, ite_true]
          rw [← huv']
          exact h u hu'
        · simp only [retiredAt, hz, hv, ite_false]
          exact h y (Finset.mem_erase.mpr ⟨hv, Finset.mem_erase.mpr ⟨hz, hy⟩⟩)
    · intro h
      have h1 := h u huA
      have h2 := h v hvA
      simp only [retiredAt, huz, hvz, huv, ite_false, ite_true] at h1 h2
      refine ⟨h1.trans h2.symm, fun y hy => ?_⟩
      have hy' : y ∈ (S.alive.erase z₀).erase v := hy
      have hnv := Finset.ne_of_mem_erase hy'
      have hnz := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy')
      have := h y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy'))
      simp only [retiredAt, hnz, hnv, ite_false] at this
      exact this

end Retired

/-! ### The pairing along a run and its fixed points -/

section Fixed

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **The pairing `ι` of Section 49 along a run `ss`**: flip the twin bit of a vertex of odd
degree if there is one; otherwise keep the shores and the twin bits and recolour the indices
along the run at the first failing test. -/
noncomputable def runPairing (H : Matrix (Fin q) (Fin q) ℤ) (G : MultiGraph V E)
    (ss : List (EulerStep V E)) : (V → Colour q) → V → Colour q :=
  twinPairingOf G (fun s => flatPairing H s FlatState.initial ss) (oddVertex G)

/-- The vertices at which the run retires a set. -/
def retired (ss : List (EulerStep V E)) : Finset V := (retiring ss).toFinset

/-- The nonzero fixed points of the pairing. -/
abbrev FixedPoints (G : MultiGraph V E) (H : Matrix (Fin q) (Fin q) ℤ)
    (ss : List (EulerStep V E)) : Type :=
  {σ : V → Colour q // colourWeight G H σ ≠ 0 ∧ runPairing H G ss σ = σ}

omit [DecidableEq E] in
theorem oddVertex_eq_none {G : MultiGraph V E} (heven : ∀ v, Even (degree G v)) :
    oddVertex G = none := by
  unfold oddVertex
  split_ifs with h'
  · obtain ⟨v, hv⟩ := h'
    exact absurd (heven v) hv
  · rfl

theorem runPairing_eq_self_iff (hH : IsRealHadamard H) {G : MultiGraph V E}
    {ss : List (EulerStep V E)} (h : FlatState.LegalRun G FlatState.initial ss)
    (hempty : (FlatState.initial.run ss : FlatState V E).alive = ∅)
    (heven : ∀ v, Even (degree G v)) {σ : V → Colour q} (hs : G.ProperSide (shores σ)) :
    runPairing H G ss σ = σ ↔ ∀ y, indices σ y = indices σ (retiredAt ss y) := by
  have hι : runPairing H G ss σ = fun v =>
      ((σ v).1, flatPairing H (shores σ) FlatState.initial ss (indices σ) v, (σ v).2.2) := by
    unfold runPairing
    rw [oddVertex_eq_none heven]
    funext v
    simp only [twinPairingOf, hs, ↓reduceIte]
  have hfix : flatPairing H (shores σ) FlatState.initial ss (indices σ) = indices σ ↔
      ∀ y, indices σ y = indices σ (retiredAt ss y) := by
    rw [flatPairing_eq_self_iff hH ss _ (flatInv_initial hs) h hempty _ (fun _ => rfl),
      allPass_iff ss _ h hempty]
    exact ⟨fun h y => h y (Finset.mem_univ y), fun h y _ => h y⟩
  rw [hι, ← hfix]
  constructor
  · intro e
    funext v
    exact congrArg (fun τ : V → Colour q => (τ v).2.1) e
  · intro e
    funext v
    rw [e]
    rfl

open Classical in
/-- **Lemma 49.4(ii).** Let `H` be a real Hadamard matrix of order `q` and `ss` a run of the
three rules on `G`, with `r` applications of Rule 3 and `c` of Rule 2. If `G` is bipartite and
every degree is even, the nonzero fixed points of the pairing correspond to the choices of a
twin bit (a sign) for each vertex, of a naming of the sides for each connected component (the
shore of its chosen vertex), and of an index for each retired set; every vertex lies in one
retired set and takes its index; there are `2^(|V|+cc(G)) q^(r+c)` of them. Otherwise the
pairing has no nonzero fixed point. -/
theorem runPairing_fixedPoints (hH : IsRealHadamard H) {G : MultiGraph V E}
    {ss : List (EulerStep V E)} (h : FlatState.LegalRun G FlatState.initial ss)
    (hempty : (FlatState.initial.run ss : FlatState V E).alive = ∅) :
    (∀ x, retiredAt ss x ∈ retired ss) ∧
    (retired ss).card = FlatState.merges ss + FlatState.isolates ss ∧
    (Bipartite G ∧ (∀ v, Even (degree G v)) →
      ∃ e : FixedPoints G H ss ≃ (V → Bool) × (Component G → Bool) × (retired ss → Fin q),
        ∀ σ : FixedPoints G H ss, (e σ).1 = bits σ.1 ∧ (∀ k, (e σ).2.1 k = shores σ.1 (root k)) ∧
          (∀ z, (e σ).2.2 z = indices σ.1 z.1) ∧ ∀ x, indices σ.1 x = indices σ.1 (retiredAt ss x)) ∧
    (¬ (Bipartite G ∧ ∀ v, Even (degree G v)) → IsEmpty (FixedPoints G H ss)) ∧
    Nat.card (FixedPoints G H ss) = if Bipartite G ∧ ∀ v, Even (degree G v) then
      2 ^ (Fintype.card V + numComponents G) * q ^ (FlatState.merges ss + FlatState.isolates ss)
    else 0 := by
  classical
  have hmem : ∀ x, retiredAt ss x ∈ retired ss := fun x => by
    unfold retired
    exact List.mem_toFinset.mpr (retiredAt_mem ss _ h hempty x (Finset.mem_univ x))
  have hself : ∀ z ∈ retired ss, retiredAt ss z = z := fun z hz =>
    (retiring_spec ss _ h z (List.mem_toFinset.mp hz)).2
  have hcard : (retired ss).card = FlatState.merges ss + FlatState.isolates ss := by
    unfold retired
    rw [List.toFinset_card_of_nodup (nodup_retiring ss _ h), length_retiring]
  have hproper : ∀ σ : FixedPoints G H ss, G.ProperSide (shores σ.1) := fun σ => by
    by_contra hs
    exact σ.2.1 (colourWeight_eq_zero hs)
  have hpos : Bipartite G ∧ (∀ v, Even (degree G v)) →
      ∃ e : FixedPoints G H ss ≃ (V → Bool) × (Component G → Bool) × (retired ss → Fin q),
        ∀ σ : FixedPoints G H ss, (e σ).1 = bits σ.1 ∧ (∀ k, (e σ).2.1 k = shores σ.1 (root k)) ∧
          (∀ z, (e σ).2.2 z = indices σ.1 z.1) ∧
          ∀ x, indices σ.1 x = indices σ.1 (retiredAt ss x) := by
    rintro ⟨⟨s₀, h₀⟩, heven⟩
    have hfixed : ∀ σ : FixedPoints G H ss, ∀ x, indices σ.1 x = indices σ.1 (retiredAt ss x) :=
      fun σ => (runPairing_eq_self_iff hH h hempty heven (hproper σ)).mp σ.2.2
    let P := properSideEquiv h₀
    let inv : (V → Bool) × (Component G → Bool) × (retired ss → Fin q) → V → Colour q :=
      fun p v => ((P.symm p.2.1).1 v, p.2.2 ⟨retiredAt ss v, hmem v⟩, p.1 v)
    have hinvS : ∀ p, shores (inv p) = (P.symm p.2.1).1 := fun _ => rfl
    have hinvI : ∀ p v, indices (inv p) v = p.2.2 ⟨retiredAt ss v, hmem v⟩ := fun _ _ => rfl
    have hinvF : ∀ p, colourWeight G H (inv p) ≠ 0 ∧ runPairing H G ss (inv p) = inv p := by
      intro p
      have hs : G.ProperSide (shores (inv p)) := by rw [hinvS]; exact (P.symm p.2.1).2
      refine ⟨?_, (runPairing_eq_self_iff hH h hempty heven hs).mpr fun y => ?_⟩
      · rw [colourWeight_eq_sidedWeight heven hs]
        exact sidedWeight_ne_zero hH G _ _
      · rw [hinvI, hinvI]
        exact congrArg p.2.2 (Subtype.ext (hself _ (hmem y)).symm)
    refine ⟨{ toFun := fun σ => (bits σ.1, P ⟨shores σ.1, hproper σ⟩, fun z => indices σ.1 z.1)
              invFun := fun p => ⟨inv p, hinvF p⟩
              left_inv := fun σ => ?_
              right_inv := fun p => ?_ }, fun σ => ⟨rfl, fun k => rfl, fun z => rfl, hfixed σ⟩⟩
    · apply Subtype.ext
      funext v
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · show (P.symm (P ⟨shores σ.1, hproper σ⟩)).1 v = (σ.1 v).1
        rw [Equiv.symm_apply_apply]
        rfl
      · show indices σ.1 (retiredAt ss v) = indices σ.1 v
        exact (hfixed σ v).symm
    · obtain ⟨b, t, c⟩ := p
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show P ⟨shores (inv (b, t, c)), _⟩ = t
        have : (⟨shores (inv (b, t, c)), hproper ⟨inv (b, t, c), hinvF (b, t, c)⟩⟩ :
            {s // G.ProperSide s}) = P.symm t := Subtype.ext (hinvS _)
        rw [this, Equiv.apply_symm_apply]
      · funext z
        show c ⟨retiredAt ss z.1, hmem z.1⟩ = c z
        congr 1
        exact Subtype.ext (hself z.1 z.2)
  have hneg : ¬ (Bipartite G ∧ ∀ v, Even (degree G v)) → IsEmpty (FixedPoints G H ss) := by
    intro hn
    refine ⟨fun σ => ?_⟩
    by_cases heven : ∀ v, Even (degree G v)
    · exact hn ⟨⟨_, hproper σ⟩, heven⟩
    · have hsome : ∃ v, ¬ Even (degree G v) := not_forall.mp heven
      obtain ⟨v₀, hv₀⟩ : ∃ v₀, oddVertex G = some v₀ := by
        unfold oddVertex
        exact ⟨_, dite_eq_left_of_eq_true (eq_true hsome)⟩
      have hR : runPairing H G ss = twinPairingOf G (fun s => flatPairing H s FlatState.initial ss)
          (some v₀) := by
        unfold runPairing; rw [hv₀]
      obtain ⟨τ, -, e⟩ := σ
      rw [hR] at e
      have := congrArg (fun τ' : V → Colour q => (τ' v₀).2.2) e
      simp only [twinPairingOf, Function.update_self, flipBit] at this
      cases hb : (τ v₀).2.2 <;> simp [hb] at this
  refine ⟨hmem, hcard, hpos, hneg, ?_⟩
  split_ifs with hc
  · obtain ⟨e, -⟩ := hpos hc
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_eq_fintype_card (α := V),
      Nat.card_eq_fintype_card (α := Component G), card_component,
      Nat.card_eq_fintype_card (α := retired ss), Fintype.card_coe, hcard,
      Nat.card_eq_fintype_card (α := Fin q), Fintype.card_fin, pow_add]
    ring
  · have := hneg hc
    exact Nat.card_of_isEmpty

end Fixed

open Classical in
/-- **Lemma 49.4(ii), the count, for any run of the Euler reduction.** For a run of the
three rules on `G` with `r` applications of Rule 3 and `c` of Rule 2 there is a
sign-reversing involution on the colourings of the twinned double, recolouring whole
clusters, with `2^(|V|+cc(G)) q^(r+c)` nonzero fixed points if `G` is bipartite and every
degree is even, and none otherwise. -/
theorem _root_.SymPlGH.Paper.Example.EulerReduction.exists_twinPairing_components {q : ℕ}
    {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H) {V E : Type} [Fintype V]
    [DecidableEq V] [Fintype E] {G : MultiGraph V E} {r c : ℕ} (hrun : EulerReduction G r c) :
    ∃ ι, IsTwinPairing G H ι (if Bipartite G ∧ ∀ v, Even (degree G v) then
      2 ^ (Fintype.card V + numComponents G) * q ^ (r + c) else 0) := by
  obtain ⟨ι, hι⟩ := hrun.exists_twinPairing hH (H := H)
  refine ⟨ι, ?_⟩
  convert hι using 1
  rw [card_properSide]
  by_cases hb : Bipartite G <;> by_cases he : ∀ v, Even (degree G v) <;> simp [hb, he, pow_add, mul_assoc]

end SymPlGH.Paper.RealHadamard
