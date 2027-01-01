module

public import SymPlGH.Paper.RealHadamard.PairingFlat


/-!
# Pairing the colourings of the twinned double

For a real Hadamard matrix `H` of order `q` and a run of the Euler reduction on a
multigraph `G`, with `r` degree-two eliminations and `c` isolated vertices summed,
there is a sign-reversing involution on the colourings of the twinned double `M(H)`
(Section 49):

* if some vertex has odd degree, flip the twin bit of one fixed such vertex;
* otherwise keep the shores and the twin bits, and follow the run: at the first
  degree-two elimination whose two neighbour clusters have different Hadamard
  indices, recolour the whole cluster of the eliminated vertex, pairing the
  colours of positive two-edge product with those of negative product.

The involution changes the Hadamard indices of one monochromatic set of vertices to
one new index. Its nonzero fixed points have weight one, and there are
`2^n · #(proper shore assignments) · q^(r+c)` of them when all degrees are even,
none otherwise. Hence `Z_{M(H)}(G)` is the number of nonzero fixed points, which
recovers the count of the Euler reduction directly.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

/-- **The cluster pairing along a run of the Euler reduction.** For every proper
shore assignment there is a cluster pairing of the Hadamard colourings with
`q^(r+c)` fixed points. -/
theorem _root_.SymPlGH.Paper.Example.EulerReduction.exists_clusterPairing (hH : IsRealHadamard H)
    {V E : Type}
    {G : MultiGraph V E} {r c : ℕ} (hrun : EulerReduction G r c) :
    ∀ [Fintype V] [DecidableEq V] [Fintype E] (side : V → Bool), G.ProperSide side →
      ∃ ι, IsClusterPairing G H side ι (q ^ (r + c)) := by
  induction hrun with
  | empty G hV =>
    intro _ _ _ side _
    have := hV
    have : IsEmpty _ := (⟨fun e => hV.false (G.src e)⟩ : IsEmpty _)
    refine ⟨id, fun _ => rfl, fun a ha => absurd rfl ha, fun a _ => ?_,
      fun a x => (hV.false x).elim, ?_⟩
    · simp [sidedWeight]
    · rw [add_zero, pow_zero, Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext (funext fun x => (hV.false x).elim)⟩,
        ⟨⟨fun x => (hV.false x).elim, rfl⟩⟩⟩
  | parallel G e f hef hsame _ ih =>
    intro _ _ _ side hside
    classical
    obtain ⟨ι, hι⟩ := ih side fun x => hside x.1
    exact ⟨ι, hι.parallel hH hside hef hsame⟩
  | isolated G z hz _ ih =>
    intro _ _ _ side hside
    classical
    obtain ⟨ι', hι'⟩ := ih (fun x => side x.1) fun e => hside e
    exact ⟨_, hι'.isolated hz (by ring)⟩
  | degreeTwo G z u v e₁ e₂ h₁ h₂ hinc hu hv huv _ ih =>
    intro _ _ _ side hside
    classical
    obtain ⟨ι', hι'⟩ := ih (fun x => side x.1) (properSide_mergeAt hside h₁ h₂ hinc hu huv)
    exact ⟨_, hι'.degreeTwo hH hside h₁ h₂ hinc hu hv huv (by ring)⟩

section Colourings

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The entry of the twinned double `M(H)` at two colours. -/
def twinEntry (H : Matrix (Fin q) (Fin q) ℤ) (x y : Colour q) : ℤ := twinnedDouble H x y

/-- The weight of a colouring of the twinned double: one matrix factor per edge
occurrence. -/
def colourWeight (G : MultiGraph V E) (H : Matrix (Fin q) (Fin q) ℤ) (σ : V → Colour q) : ℤ :=
  ∏ e, twinEntry H (σ (G.src e)) (σ (G.dst e))

/-- The shores of a colouring. -/
def shores (σ : V → Colour q) : V → Bool := fun v => (σ v).1

/-- The Hadamard indices of a colouring. -/
def indices (σ : V → Colour q) : V → Fin q := fun v => (σ v).2.1

/-- The twin bits of a colouring. -/
def bits (σ : V → Colour q) : V → Bool := fun v => (σ v).2.2

/-- A sign-reversing involution on the colourings of the twinned double with `n`
nonzero fixed points: it keeps the shores, keeps the twin bits when all degrees
are even, changes the Hadamard indices of one monochromatic set of vertices to one
new index, reverses the sign of the weight off its fixed points, and its nonzero
fixed points have weight one. Since nonzero weights are reversed or fixed, it is
an involution on the nonzero colourings. -/
structure IsTwinPairing (G : MultiGraph V E) (H : Matrix (Fin q) (Fin q) ℤ)
    (ι : (V → Colour q) → V → Colour q) (n : ℕ) : Prop where
  involutive : Function.Involutive ι
  shores_eq : ∀ σ, shores (ι σ) = shores σ
  bits_eq : (∀ v, Even (degree G v)) → ∀ σ, bits (ι σ) = bits σ
  cluster : ∀ σ x y, indices (ι σ) x ≠ indices σ x → indices (ι σ) y ≠ indices σ y →
    indices σ x = indices σ y ∧ indices (ι σ) x = indices (ι σ) y
  neg : ∀ σ, ι σ ≠ σ → colourWeight G H (ι σ) = - colourWeight G H σ
  fixed : ∀ σ, ι σ = σ → colourWeight G H σ ≠ 0 → colourWeight G H σ = 1
  card_fixed : Nat.card {σ // colourWeight G H σ ≠ 0 ∧ ι σ = σ} = n

omit [Fintype V] [DecidableEq V] in
theorem colourWeight_eq_zero {G : MultiGraph V E} {σ : V → Colour q}
    (h : ¬ G.ProperSide (shores σ)) : colourWeight G H σ = 0 := by
  simp only [MultiGraph.ProperSide, not_forall, not_not] at h
  obtain ⟨e, he⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
  exact ite_eq_left he

theorem bitSign_eq_one (G : MultiGraph V E) (heven : ∀ v, Even (degree G v)) (b : V → Bool) :
    ∏ e, ((-1 : ℤ) ^ ((b (G.src e)).toNat + (b (G.dst e)).toNat)) = 1 := by
  simp only [pow_add, Finset.prod_mul_distrib]
  rw [prod_comp_endpoint G.src (fun v => (-1 : ℤ) ^ (b v).toNat),
    prod_comp_endpoint G.dst (fun v => (-1 : ℤ) ^ (b v).toNat), ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun v _ => ?_
  have h : (-1 : ℤ) ^ degree G v = 1 := (heven v).neg_one_pow
  unfold degree at h
  rw [← pow_add, ← pow_mul, mul_comm, pow_mul, h, one_pow]

theorem colourWeight_eq_sidedWeight {G : MultiGraph V E} (heven : ∀ v, Even (degree G v))
    {σ : V → Colour q} (h : G.ProperSide (shores σ)) :
    colourWeight G H σ = sidedWeight G H (shores σ) (indices σ) := by
  have hpt : colourWeight G H σ =
      (∏ e, ((-1 : ℤ) ^ (((bits σ) (G.src e)).toNat + ((bits σ) (G.dst e)).toNat))) *
        sidedWeight G H (shores σ) (indices σ) := by
    unfold colourWeight sidedWeight
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    exact ite_eq_right (h e)
  rw [hpt, bitSign_eq_one G heven, one_mul]

/-- Flip the twin bit of a colour. -/
def flipBit (x : Colour q) : Colour q := (x.1, x.2.1, !x.2.2)

theorem twinEntry_flipBit_left (x y : Colour q) :
    twinEntry H (flipBit x) y = - twinEntry H x y := by
  unfold twinEntry twinnedDouble flipBit
  split_ifs <;> cases x.2.2 <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_true,
    Bool.toNat_false, neg_zero] <;> ring

theorem twinEntry_flipBit_right (x y : Colour q) :
    twinEntry H x (flipBit y) = - twinEntry H x y := by
  unfold twinEntry twinnedDouble flipBit
  split_ifs <;> cases y.2.2 <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_true,
    Bool.toNat_false, neg_zero] <;> ring

omit [Fintype V] in
theorem colourWeight_flip (G : MultiGraph V E) {v₀ : V} (hodd : ¬ Even (degree G v₀))
    (σ : V → Colour q) :
    colourWeight G H (Function.update σ v₀ (flipBit (σ v₀))) = - colourWeight G H σ := by
  have hpt : ∀ e, twinEntry H (Function.update σ v₀ (flipBit (σ v₀)) (G.src e))
      (Function.update σ v₀ (flipBit (σ v₀)) (G.dst e)) =
      (if G.src e = v₀ then -1 else 1) * (if G.dst e = v₀ then -1 else 1) *
        twinEntry H (σ (G.src e)) (σ (G.dst e)) := by
    intro e
    by_cases hs : G.src e = v₀ <;> by_cases hd : G.dst e = v₀
    · rw [hs, hd]; simp [twinEntry_flipBit_left, twinEntry_flipBit_right]
    · rw [hs, Function.update_of_ne hd]; simp [hd, twinEntry_flipBit_left]
    · rw [hd, Function.update_of_ne hs]; simp [hs, twinEntry_flipBit_right]
    · rw [Function.update_of_ne hs, Function.update_of_ne hd]; simp [hs, hd]
  unfold colourWeight
  rw [Finset.prod_congr rfl fun e _ => hpt e, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_ite, Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, mul_one]
  rw [← pow_add]
  have : (Finset.univ.filter fun e => G.src e = v₀).card +
      (Finset.univ.filter fun e => G.dst e = v₀).card = degree G v₀ := rfl
  rw [this, (Nat.not_even_iff_odd.mp hodd).neg_one_pow, neg_one_mul]

/-- The pairing of the colourings of the twinned double built from Hadamard pairings `κ s`
for the shore assignments `s` and an optional vertex `odd`: with `odd = some v₀`, flip the
twin bit of `v₀`; otherwise keep the shores and the twin bits and apply `κ s` to the Hadamard
indices when the shore assignment `s` is proper. -/
def twinPairingOf (G : MultiGraph V E) (κ : (V → Bool) → (V → Fin q) → V → Fin q) :
    Option V → (V → Colour q) → V → Colour q
  | some v₀ => fun σ => Function.update σ v₀ (flipBit (σ v₀))
  | none => fun σ v =>
      ((σ v).1, (if G.ProperSide (shores σ) then κ (shores σ) else id) (indices σ) v, (σ v).2.2)

/-- **The twin pairing from cluster pairings.** If `κ s` is a cluster pairing with `n` fixed
points for every proper shore assignment `s`, and `odd` names a vertex of odd degree when
there is one, `twinPairingOf G κ odd` is a sign-reversing involution on the nonzero
colourings of the twinned double, recolouring whole clusters, with
`2^|V| · #(proper shore assignments) · n` nonzero fixed points if all degrees are even and
none otherwise. -/
theorem isTwinPairing_twinPairingOf (hH : IsRealHadamard H) {G : MultiGraph V E}
    {κ : (V → Bool) → (V → Fin q) → V → Fin q} {n : ℕ}
    {odd : Option V} (hκ : odd = none → ∀ s, G.ProperSide s → IsClusterPairing G H s (κ s) n)
    (hsome : ∀ v₀, odd = some v₀ → ¬ Even (degree G v₀))
    (hnone : odd = none → ∀ v, Even (degree G v)) :
    IsTwinPairing G H (twinPairingOf G κ odd) (if ∀ v, Even (degree G v) then
      2 ^ Fintype.card V * Nat.card {s // G.ProperSide s} * n else 0) := by
  classical
  cases odd with
  | none =>
    have heven := hnone rfl
    have hκ := hκ rfl
    rw [ite_eq_left heven]
    let κ' : (V → Bool) → (V → Fin q) → V → Fin q := fun s =>
      if G.ProperSide s then κ s else id
    have hκ' : ∀ s, Function.Involutive (κ' s) := by
      intro s
      by_cases hs : G.ProperSide s
      · simp only [κ', ite_eq_left hs]; exact (hκ s hs).involutive
      · simp only [κ', ite_eq_right hs]; exact fun _ => rfl
    have hι : twinPairingOf G κ none = fun σ v =>
        ((σ v).1, κ' (shores σ) (indices σ) v, (σ v).2.2) := rfl
    rw [hι]
    set ι : (V → Colour q) → V → Colour q := fun σ v =>
      ((σ v).1, κ' (shores σ) (indices σ) v, (σ v).2.2) with hιdef
    have hsh : ∀ σ, shores (ι σ) = shores σ := fun σ => rfl
    have hid : ∀ σ, indices (ι σ) = κ' (shores σ) (indices σ) := fun σ => rfl
    have hext : ∀ σ τ : V → Colour q, shores σ = shores τ → indices σ = indices τ →
        bits σ = bits τ → σ = τ := by
      intro σ τ h1 h2 h3
      funext v
      exact Prod.ext (congrFun h1 v) (Prod.ext (congrFun h2 v) (congrFun h3 v))
    have hfixeq : ∀ σ, ι σ = σ ↔ κ' (shores σ) (indices σ) = indices σ := by
      intro σ
      constructor
      · intro h; rw [← hid, h]
      · intro h; exact hext _ _ rfl (by rw [hid, h]) rfl
    have hW : ∀ σ, G.ProperSide (shores σ) →
        colourWeight G H σ = sidedWeight G H (shores σ) (indices σ) := fun σ hs =>
      colourWeight_eq_sidedWeight heven hs
    refine ⟨fun σ => ?_, hsh, fun _ _ => rfl, fun σ x y hx hy => ?_, fun σ hσ => ?_,
      fun σ hσ hw => ?_, ?_⟩
    · exact hext _ _ rfl (by rw [hid, hid, hsh, hκ']) rfl
    · by_cases hs : G.ProperSide (shores σ)
      · rw [hid] at hx hy ⊢
        simp only [κ', ite_eq_left hs] at hx hy ⊢
        exact (hκ _ hs).cluster _ x y hx hy
      · rw [hid] at hx
        simp only [κ', ite_eq_right hs] at hx
        exact absurd rfl hx
    · by_cases hs : G.ProperSide (shores σ)
      · rw [hW _ (by rw [hsh]; exact hs), hW σ hs, hsh, hid]
        simp only [κ', ite_eq_left hs]
        refine (hκ _ hs).neg _ fun h => hσ ?_
        rw [hfixeq]
        simp only [κ', ite_eq_left hs]
        exact h
      · exact absurd ((hfixeq σ).mpr (by simp only [κ', ite_eq_right hs]; rfl)) hσ
    · have hs : G.ProperSide (shores σ) := by
        by_contra hs
        exact hw (colourWeight_eq_zero hs)
      rw [hW σ hs]
      have h := (hfixeq σ).mp hσ
      simp only [κ', ite_eq_left hs] at h
      exact (hκ _ hs).fixed _ h
    · let e : {σ // colourWeight G H σ ≠ 0 ∧ ι σ = σ} ≃
          Σ s : {s // G.ProperSide s}, {a // κ s.1 a = a} × (V → Bool) :=
        { toFun := fun σ =>
            have hs : G.ProperSide (shores σ.1) := by
              by_contra hs
              exact σ.2.1 (colourWeight_eq_zero hs)
            ⟨⟨shores σ.1, hs⟩, ⟨indices σ.1, by
              have h := (hfixeq σ.1).mp σ.2.2
              simp only [κ', ite_eq_left hs] at h
              exact h⟩, bits σ.1⟩
          invFun := fun p => ⟨fun v => (p.1.1 v, p.2.1.1 v, p.2.2 v), by
            refine ⟨?_, ?_⟩
            · rw [hW (fun v => (p.1.1 v, p.2.1.1 v, p.2.2 v)) p.1.2]
              exact sidedWeight_ne_zero hH G _ _
            · rw [hfixeq]
              show κ' p.1.1 p.2.1.1 = p.2.1.1
              simp only [κ', ite_eq_left p.1.2]
              exact p.2.1.2⟩
          left_inv := fun σ => rfl
          right_inv := fun p => rfl }
      rw [Nat.card_congr e, Nat.card_sigma]
      simp_rw [Nat.card_prod, fun s : {s // G.ProperSide s} => (hκ s.1 s.2).card_fixed,
        Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      ring
  | some v₀ =>
    have hv₀ := hsome v₀ rfl
    rw [ite_eq_right fun h => hv₀ (h v₀)]
    have hι : twinPairingOf G κ (some v₀) = fun σ => Function.update σ v₀ (flipBit (σ v₀)) :=
      rfl
    rw [hι]
    set ι : (V → Colour q) → V → Colour q := fun σ => Function.update σ v₀ (flipBit (σ v₀))
      with hιdef
    have hne : ∀ σ, ι σ ≠ σ := by
      intro σ h
      have := congrArg (fun τ => (τ v₀).2.2) h
      simp only [ι, Function.update_self, flipBit] at this
      cases hb : (σ v₀).2.2 <;> simp [hb] at this
    have hsame : ∀ σ x, x ≠ v₀ → ι σ x = σ x := fun σ x hx => Function.update_of_ne hx _ _
    have hv : ∀ σ, ι σ v₀ = flipBit (σ v₀) := fun σ => Function.update_self _ _ _
    refine ⟨fun σ => ?_, fun σ => ?_, fun h => absurd (h v₀) hv₀, fun σ x y hx => ?_,
      fun σ _ => colourWeight_flip G hv₀ σ, fun σ hσ => absurd hσ (hne σ), ?_⟩
    · funext x
      by_cases hx : x = v₀
      · subst hx
        rw [hv, hv]
        simp [flipBit]
      · rw [hsame _ x hx, hsame _ x hx]
    · funext x
      by_cases hx : x = v₀
      · subst hx
        simp only [shores, hv, flipBit]
      · simp only [shores, hsame σ x hx]
    · exfalso
      apply hx
      by_cases hx' : x = v₀
      · subst hx'
        simp only [indices, hv, flipBit]
      · simp only [indices, hsame σ x hx']
    · rw [Nat.card_eq_zero]
      left
      exact ⟨fun σ => hne σ.1 σ.2.2⟩

/-- The first argument of `twinPairingOf` from a vertex of odd degree, if there is one. -/
noncomputable def oddVertex (G : MultiGraph V E) : Option V :=
  open Classical in if h : ∃ v, ¬ Even (degree G v) then some h.choose else none

theorem oddVertex_some {G : MultiGraph V E} {v₀ : V} (h : oddVertex G = some v₀) :
    ¬ Even (degree G v₀) := by
  unfold oddVertex at h
  split_ifs at h with h'
  · cases h; exact h'.choose_spec

theorem oddVertex_none {G : MultiGraph V E} (h : oddVertex G = none) : ∀ v, Even (degree G v) := by
  unfold oddVertex at h
  split_ifs at h with h'
  push Not at h'
  exact h'

/-- **Pairing without a pinned evaluator.** For a real Hadamard matrix `H` of order `q` and a
run of the Euler reduction on `G`, with `r` degree-two eliminations and `c` isolated vertices
summed, there is a sign-reversing involution on the nonzero colourings of the twinned double
`M(H)`, recolouring whole clusters, whose fixed points number
`2^n · #(proper shore assignments) · q^(r+c)` if all degrees are even and none otherwise
(Section 49). -/
theorem _root_.SymPlGH.Paper.Example.EulerReduction.exists_twinPairing (hH : IsRealHadamard H)
    {G : MultiGraph V E} {r c : ℕ} (hrun : EulerReduction G r c) :
    ∃ ι, IsTwinPairing G H ι (if ∀ v, Even (degree G v) then
      2 ^ Fintype.card V * Nat.card {s // G.ProperSide s} * q ^ (r + c) else 0) := by
  classical
  choose ιs hιs using fun (s : V → Bool) (hs : G.ProperSide s) =>
    hrun.exists_clusterPairing hH s hs
  refine ⟨twinPairingOf G (fun s => if hs : G.ProperSide s then ιs s hs else id) (oddVertex G),
    isTwinPairing_twinPairingOf hH (fun _ s hs => ?_) (fun v₀ h => oddVertex_some h)
      oddVertex_none⟩
  simp only [dite_eq_left hs]
  exact hιs s hs

/-- **The twin pairing along a recorded run.** For a legal list of steps of the Euler
reduction removing every vertex, the pairing that flips the bit of a vertex of odd degree if
there is one and otherwise applies `flatPairing` on each proper shore assignment is a
sign-reversing involution on the nonzero colourings of the twinned double, recolouring whole
clusters, with `2^|V| · #(proper shore assignments) · q^(r+c)` nonzero fixed points if all
degrees are even and none otherwise. -/
theorem FlatState.LegalRun.is_twin_pairing [DecidableEq E] (hH : IsRealHadamard H)
    {G : MultiGraph V E} {ss : List (EulerStep V E)} (h : FlatState.LegalRun G FlatState.initial ss)
    (hempty : (FlatState.initial.run ss : FlatState V E).alive = ∅) :
    IsTwinPairing G H (twinPairingOf G (fun s => flatPairing H s FlatState.initial ss)
        (oddVertex G))
      (if ∀ v, Even (degree G v) then 2 ^ Fintype.card V * Nat.card {s // G.ProperSide s} *
        q ^ (FlatState.merges ss + FlatState.isolates ss) else 0) :=
  isTwinPairing_twinPairingOf hH (fun _ _ hs => h.is_cluster_pairing hH hempty hs)
    (fun _ h => oddVertex_some h) oddVertex_none

/-- The partition function of the twinned double is the number of nonzero fixed
points of any such pairing. -/
theorem IsTwinPairing.partitionFunction_eq {G : MultiGraph V E} {ι : (V → Colour q) → _}
    {n : ℕ} (h : IsTwinPairing G H ι n) : partitionFunction G (twinnedDouble H) = n := by
  rw [← h.card_fixed]
  exact sum_eq_card_fixed (colourWeight G H) ι h.involutive h.neg h.fixed

/-- A connected nonempty bipartite multigraph has exactly two proper shore
assignments. -/
theorem card_properSide_eq_two [Nonempty V] {G : MultiGraph V E} (hconn : G.Preconnected)
    (hbip : Bipartite G) : Nat.card {s // G.ProperSide s} = 2 := by
  classical
  obtain ⟨s, hs⟩ := hbip
  have hcompl : G.ProperSide fun v => !s v := by
    intro e h
    exact hs e (by simpa using h)
  have hne : s ≠ fun v => !s v := by
    intro h
    obtain ⟨v⟩ := ‹Nonempty V›
    have := congrFun h v
    cases hv : s v <;> simp [hv] at this
  have hset : (Finset.univ.filter fun side : V → Bool => G.ProperSide side) =
      {s, fun v => !s v} := by
    ext side
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      exact hs.eq_or_compl_of_preconnected h hconn
    · rintro (rfl | rfl)
      · exact hs
      · exact hcompl
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset, Finset.card_pair hne]

/-- On a connected nonempty bipartite multigraph with all degrees even, the pairing
has `2^(n+1) q^(r+c)` nonzero fixed points, and this is `Z_{M(H)}(G)`: the count of
the Euler reduction, obtained from the fixed points. -/
theorem _root_.SymPlGH.Paper.Example.EulerReduction.twinPairing_connected [Nonempty V]
    (hH : IsRealHadamard H)
    {G : MultiGraph V E} (hconn : G.Preconnected) (hbip : Bipartite G)
    (heven : ∀ v, Even (degree G v)) {r c : ℕ} (hrun : EulerReduction G r c) :
    ∃ ι, IsTwinPairing G H ι (2 ^ (Fintype.card V + 1) * q ^ (r + c)) ∧
      partitionFunction G (twinnedDouble H) = 2 ^ (Fintype.card V + 1) * (q : ℤ) ^ (r + c) := by
  obtain ⟨ι, hι⟩ := hrun.exists_twinPairing hH (H := H)
  rw [ite_eq_left heven, card_properSide_eq_two hconn hbip] at hι
  have hn : 2 ^ Fintype.card V * 2 * q ^ (r + c) = 2 ^ (Fintype.card V + 1) * q ^ (r + c) := by
    ring
  rw [hn] at hι
  refine ⟨ι, hι, ?_⟩
  rw [hι.partitionFunction_eq]
  push_cast
  rfl

end Colourings

end SymPlGH.Paper.RealHadamard
