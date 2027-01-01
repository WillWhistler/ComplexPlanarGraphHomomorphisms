module

public import SymPlGH.Paper.RealHadamard.PairingRankProgram
public import SymPlGH.Paper.RealHadamard.EulerRunProgram
public import SymPlGH.Paper.Witnesses.Defs

/-!
# Pairing without a pinned evaluator, as a direct pairing

For a real Hadamard matrix `H` of order `q`, the witnesses of the twinned double `M(H)` on a
plane graph code are its colourings of nonzero weight, positive for weight `1` and negative
for weight `-1`. The pairing of Section 49 is a direct pairing of these witnesses in the
sense of the witness appendix (Section 48): the partner map, the rank of a fixed point and
the fixed point of a rank are computed in polynomial time, along the greedy run of the Euler
reduction (`realHadamardDirectPairing`).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.Witnesses

noncomputable section

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

/-- The encoding of graph codes: the vertex count in unary and the edge list. -/
abbrev graphInputEncoding : BitEncoding (ℕ × List (ℕ × ℕ)) :=
  prodBitEncoding unaryNatBitEncoding (listBitEncoding
      (prodBitEncoding natBitEncoding natBitEncoding))

/-- The encoding of coded colourings. -/
abbrev colouringEncoding : BitEncoding (List ColourCode) := listBitEncoding colourCodeEncoding

/-- The graph code of an input. -/
def graphOf (x : ℕ × List (ℕ × ℕ)) : GraphCode := ⟨x.1, x.2⟩

/-- The graph code is valid and plane. -/
def IsPlaneCode (g : GraphCode) : Prop := ∃ h : g.Valid, (g.toGraph h).IsPlane

open Classical in
/-- The coded colourings of weight `sign` of the twinned double on a plane graph code, none on
other graph codes. -/
def signedG (H : Matrix (Fin q) (Fin q) ℤ) (sign : ℤ) (g : GraphCode) : Finset (List ColourCode) :=
  if h : IsPlaneCode g then
    (Finset.univ.filter fun σ : Fin g.vertices → Colour q =>
      colourWeight (g.toGraph h.1) H σ = sign).image colouringCode
  else ∅

/-- The positive witnesses: coded colourings of weight `1`. -/
def posColourings (H : Matrix (Fin q) (Fin q) ℤ) (x : ℕ × List (ℕ × ℕ)) :
    Finset (List ColourCode) := signedG H 1 (graphOf x)

/-- The negative witnesses: coded colourings of weight `-1`. -/
def negColourings (H : Matrix (Fin q) (Fin q) ℤ) (x : ℕ × List (ℕ × ℕ)) :
    Finset (List ColourCode) := signedG H (-1) (graphOf x)

/-- The greedy run as a function of the vertex count and the edge list. -/
def greedyRunFn (n : ℕ) (edges : List (ℕ × ℕ)) : List StepCode := greedyRunProgram.run (n, edges)

theorem colourWeight_mem {n : ℕ} {E : Type} [Fintype E] (G : MultiGraph (Fin n) E)
    (hH : IsRealHadamard H) (σ : Fin n → Colour q) :
    colourWeight G H σ = 1 ∨ colourWeight G H σ = 0 ∨ colourWeight G H σ = -1 := by
  classical
  unfold colourWeight
  induction (Finset.univ : Finset E) using Finset.induction_on with
  | empty => simp
  | insert e s he ih =>
    rw [Finset.prod_insert he]
    have hx : twinEntry H (σ (G.src e)) (σ (G.dst e)) = 1 ∨
        twinEntry H (σ (G.src e)) (σ (G.dst e)) = 0 ∨
        twinEntry H (σ (G.src e)) (σ (G.dst e)) = -1 := by
      unfold twinEntry twinnedDouble
      split_ifs
      · exact Or.inr (Or.inl rfl)
      · rcases hH.entry (σ (G.src e)).2.1 (σ (G.dst e)).2.1 with h | h <;>
          rcases neg_one_pow_eq_or ℤ ((σ (G.src e)).2.2.toNat + (σ (G.dst e)).2.2.toNat) with
            h' | h' <;> simp [h, h']
      · rcases hH.entry (σ (G.dst e)).2.1 (σ (G.src e)).2.1 with h | h <;>
          rcases neg_one_pow_eq_or ℤ ((σ (G.src e)).2.2.toNat + (σ (G.dst e)).2.2.toNat) with
            h' | h' <;> simp [h, h']
    rcases hx with h | h | h <;> rcases ih with h' | h' | h' <;> simp [h, h']

/-! ### The pairing on one plane graph code -/

section Plane

variable (g : GraphCode) (hg : g.Valid)

theorem shores_proper_of_weight {σ : Fin g.vertices → Colour q}
    (hw : colourWeight (g.toGraph hg) H σ ≠ 0) : (g.toGraph hg).ProperSide (shores σ) := by
  by_contra h
  exact hw (colourWeight_eq_zero h)

variable {ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length))}
  (hp : (g.toGraph hg).IsPlane)
  (hL : FlatState.LegalRun (g.toGraph hg) FlatState.initial ss)
  (hempty : ∀ side : Fin g.vertices → Bool, (g.toGraph hg).ProperSide side →
    (∀ v, Even (degree (g.toGraph hg) v)) → (FlatState.initial.run ss : FlatState _ _).alive = ∅)

include hL hempty in
theorem exists_isTwinPairing (hH : IsRealHadamard H) :
    ∃ k, IsTwinPairing (g.toGraph hg) H
      (twinPairingOf (g.toGraph hg) (fun s => flatPairing H s FlatState.initial ss)
        (firstOddFin g.vertices g.edges)) k :=
  ⟨_, isTwinPairing_twinPairingOf hH (fun hnone s hs => hL.is_cluster_pairing hH
      (hempty s hs (firstOddFin_none g hg hnone)) hs)
    (fun _ h => firstOddFin_some g hg h) (firstOddFin_none g hg)⟩

include hL hempty in
/-- The fixed points of nonzero weight are the colourings with no vertex of odd degree and
indices passing every test. -/
theorem pairing_fixed_iff (σ : Fin g.vertices → Colour q)
    (hw : colourWeight (g.toGraph hg) H σ ≠ 0) (hH : IsRealHadamard H) :
    twinPairingOf (g.toGraph hg) (fun s => flatPairing H s FlatState.initial ss)
        (firstOddFin g.vertices g.edges) σ = σ ↔
      firstOddFin g.vertices g.edges = none ∧ AllPass FlatState.initial ss (indices σ) := by
  have hσ := shores_proper_of_weight g hg hw
  cases h : firstOddFin g.vertices g.edges with
  | some v₀ =>
    simp only [reduceCtorEq, false_and, iff_false]
    intro heq
    have := congrArg (fun τ => (τ v₀).2.2) heq
    simp only [twinPairingOf, Function.update_self, flipBit] at this
    cases hb : (σ v₀).2.2 <;> simp [hb] at this
  | none =>
    have heven := firstOddFin_none g hg h
    have hiff := flatPairing_eq_self_iff (G := g.toGraph hg) (side := shores σ)
      hH ss _ (flatInv_initial hσ) hL (hempty _ hσ heven) (indices σ) (fun _ => rfl)
    simp only [true_and]
    rw [← hiff]
    constructor
    · intro heq
      funext y
      have := congrArg (fun τ => (τ y).2.1) heq
      simp only [twinPairingOf, ite_eq_left hσ] at this
      exact this
    · intro heq
      funext y
      simp only [twinPairingOf, ite_eq_left hσ]
      exact Prod.ext rfl (Prod.ext (congrFun heq y) rfl)

end Plane

/-! ### Counting -/

open Classical in
theorem sum_colourWeight {n : ℕ} {E : Type} [Fintype E] (G : MultiGraph (Fin n) E)
    (hH : IsRealHadamard H) :
    ∑ σ : Fin n → Colour q, colourWeight G H σ =
      ((Finset.univ.filter fun σ => colourWeight G H σ = 1).card : ℤ) -
        (Finset.univ.filter fun σ => colourWeight G H σ = -1).card := by
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases colourWeight_mem G hH σ with h | h | h <;> simp [h]

section Plane2

variable (g : GraphCode) (hx : IsPlaneCode g)

open Classical in
theorem card_signedG (sign : ℤ) :
    (signedG H sign g).card = (Finset.univ.filter fun σ : Fin g.vertices → Colour q =>
      colourWeight (g.toGraph hx.1) H σ = sign).card := by
  unfold signedG
  rw [dite_eq_left hx, Finset.card_image_of_injective _ colouringCode_injective]

theorem mem_signedG {sign : ℤ} {w : List ColourCode} :
    w ∈ signedG H sign g ↔ ∃ σ : Fin g.vertices → Colour q,
      colourWeight (g.toGraph hx.1) H σ = sign ∧ colouringCode σ = w := by
  unfold signedG
  rw [dite_eq_left hx]
  simp

theorem imbalance_eq_card (hH : IsRealHadamard H) {ι : (Fin g.vertices → Colour q) → _} {k : ℕ}
    (hT : IsTwinPairing (g.toGraph hx.1) H ι k) :
    imbalance (signedG H 1 g) (signedG H (-1) g) =
      (Nat.card {σ // colourWeight (g.toGraph hx.1) H σ ≠ 0 ∧ ι σ = σ} : ℤ) := by
  classical
  unfold imbalance
  rw [card_signedG g hx, card_signedG g hx, ← sum_colourWeight _ hH]
  exact sum_eq_card_fixed _ ι hT.involutive hT.neg hT.fixed

end Plane2

theorem not_mem_signedG {g : GraphCode} (hx : ¬ IsPlaneCode g) {sign : ℤ} {w : List ColourCode} :
    w ∉ signedG H sign g := by
  unfold signedG
  rw [dite_eq_right hx]
  exact Finset.notMem_empty w

/-! ### The facts on one plane graph code -/

section Facts

variable (g : GraphCode) (hx : IsPlaneCode g)

/-- The rank of a coded colouring along the greedy run. -/
def rankOf (g : GraphCode) (w : List ColourCode) : ℕ :=
  rankFn q greedyRunProgram.run (g.vertices, g.edges) w

/-- The fixed point of a rank along the greedy run. -/
def unrankOf (q : ℕ) (g : GraphCode) (M : ℕ) : List ColourCode :=
  unrankFn q greedyRunProgram.run (g.vertices, g.edges) M

/-- The product of the radices of the fixed points. -/
def radixProd (q : ℕ) (g : GraphCode) : ℕ :=
  (rankRadices q g.vertices (shoreLabelsCode g.vertices g.edges)
      (greedyRunFn g.vertices g.edges)).prod

/-- What the pairing gives on one plane graph code. -/
def PlaneFacts (H : Matrix (Fin q) (Fin q) ℤ) : Prop :=
  ∃ ι : (Fin g.vertices → Colour q) → Fin g.vertices → Colour q,
    (∃ k, IsTwinPairing (g.toGraph hx.1) H ι k) ∧
    (∀ σ, colourWeight (g.toGraph hx.1) H σ ≠ 0 →
      partnerCode H greedyRunFn (g.vertices, g.edges) (colouringCode σ) = colouringCode (ι σ)) ∧
    (∀ σ, colourWeight (g.toGraph hx.1) H σ ≠ 0 → ι σ = σ →
      unrankOf q g (rankOf (q := q) g (colouringCode σ)) = colouringCode σ ∧
        rankOf (q := q) g (colouringCode σ) < radixProd q g) ∧
    (∀ M, M < radixProd q g →
      (∃ σ, colourWeight (g.toGraph hx.1) H σ ≠ 0 ∧ ι σ = σ) →
      ∃ σ, colourWeight (g.toGraph hx.1) H σ ≠ 0 ∧ ι σ = σ ∧
        unrankOf q g M = colouringCode σ ∧ rankOf (q := q) g (colouringCode σ) = M)

theorem plane_facts (hH : IsRealHadamard H) : PlaneFacts g hx H := by
  have hg := hx.1
  have hp := hx.2
  obtain ⟨ss, hcode, hL, halive⟩ := greedyRun_spec (g := g) (hg := hg)
  have hcode' : greedyRunFn g.vertices g.edges = ss.map EulerStep.code := by
    rw [greedyRunFn, greedyRunProgram_run]; exact hcode
  have hempty : ∀ side : Fin g.vertices → Bool, (g.toGraph hg).ProperSide side →
      (∀ v, Even (degree (g.toGraph hg) v)) →
        (FlatState.initial.run ss : FlatState _ _).alive = ∅ := fun side hs he =>
    halive side hp hs he
  have hrunE : (fun x : ℕ × List (ℕ × ℕ) => greedyRunFn x.1 x.2) = greedyRunProgram.run := rfl
  refine ⟨twinPairingOf (g.toGraph hg) (fun s => flatPairing H s FlatState.initial ss)
      (firstOddFin g.vertices g.edges), exists_isTwinPairing g hg hL hempty hH,
    fun σ hw => ?_, fun σ hw hfix => ?_, fun M hM hex => ?_⟩
  · exact partnerCode_eq g hg hcode' hL σ (shores_proper_of_weight g hg hw)
  · obtain ⟨hnone, hP⟩ := (pairing_fixed_iff g hg hL hempty σ hw hH).mp hfix
    have hσ := shores_proper_of_weight g hg hw
    have heven := firstOddFin_none g hg hnone
    unfold rankOf unrankOf radixProd
    rw [← hrunE, rankFn_eq _ _ _ _ (by simp [colouringCode]), unrankFn_eq]
    refine ⟨unrankCode_rankCode g hg (run := greedyRunFn) hcode' hL (hempty _ hσ heven) σ hσ hP,
      ?_⟩
    have hv := rankDigits_valid g hg (ss := ss) σ
    have hlt := mixedValue_lt _ hv
    rw [List.map_fst_zip (by
      rw [length_rankRadices, length_rankDigits _ _ _ _ (by simp [colouringCode])])] at hlt
    unfold rankCode
    rw [hcode']
    exact hlt
  · obtain ⟨σ₀, hw₀, hfix₀⟩ := hex
    obtain ⟨hnone, _⟩ := (pairing_fixed_iff g hg hL hempty σ₀ hw₀ hH).mp hfix₀
    have hσ₀ := shores_proper_of_weight g hg hw₀
    have heven := firstOddFin_none g hg hnone
    unfold radixProd at hM
    rw [hcode'] at hM
    obtain ⟨σ, hσ, hP, hun, hrk⟩ := exists_unrankCode g hg (run := greedyRunFn)
      hcode' hL (hempty _ hσ₀ heven) ⟨_, hσ₀⟩ hM
    have hw : colourWeight (g.toGraph hg) H σ ≠ 0 := by
      rw [colourWeight_eq_sidedWeight heven hσ]
      exact sidedWeight_ne_zero hH _ _ _
    refine ⟨σ, hw, (pairing_fixed_iff g hg hL hempty σ hw hH).mpr ⟨hnone, hP⟩, ?_, ?_⟩
    · unfold unrankOf; rw [← hrunE, unrankFn_eq]; exact hun
    · unfold rankOf; rw [← hrunE, rankFn_eq _ _ _ _ (by simp [colouringCode])]; exact hrk

theorem card_fixed_eq_prod {ι : (Fin g.vertices → Colour q) → Fin g.vertices → Colour q}
    (h4 : ∀ σ, colourWeight (g.toGraph hx.1) H σ ≠ 0 → ι σ = σ →
      unrankOf q g (rankOf (q := q) g (colouringCode σ)) = colouringCode σ ∧
        rankOf (q := q) g (colouringCode σ) < radixProd q g)
    (h5 : ∀ M, M < radixProd q g →
      (∃ σ, colourWeight (g.toGraph hx.1) H σ ≠ 0 ∧ ι σ = σ) →
      ∃ σ, colourWeight (g.toGraph hx.1) H σ ≠ 0 ∧ ι σ = σ ∧
        unrankOf q g M = colouringCode σ ∧ rankOf (q := q) g (colouringCode σ) = M)
    (hex : ∃ σ, colourWeight (g.toGraph hx.1) H σ ≠ 0 ∧ ι σ = σ) :
    Nat.card {σ // colourWeight (g.toGraph hx.1) H σ ≠ 0 ∧ ι σ = σ} = radixProd q g := by
  let f : {σ // colourWeight (g.toGraph hx.1) H σ ≠ 0 ∧ ι σ = σ} → Fin (radixProd q g) := fun σ =>
    ⟨rankOf (q := q) g (colouringCode σ.1), (h4 σ.1 σ.2.1 σ.2.2).2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun σ τ h => Subtype.ext (colouringCode_injective ?_), fun M => ?_⟩
    · have h' := congrArg (fun m : Fin (radixProd q g) => unrankOf q g m.val) h
      simp only [f] at h'
      rwa [(h4 σ.1 σ.2.1 σ.2.2).1, (h4 τ.1 τ.2.1 τ.2.2).1] at h'
    · obtain ⟨σ, hw, hfix, _, hrk⟩ := h5 M.val M.2 hex
      exact ⟨⟨σ, hw, hfix⟩, Fin.ext hrk⟩
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

end Facts

/-! ### The fields of the direct pairing, on one graph code -/

section Fields

variable (hH : IsRealHadamard H) (g : GraphCode)

theorem weight_ne_zero_of_mem {hx : IsPlaneCode g} {w : List ColourCode}
    (hw : w ∈ signedG H 1 g ∪ signedG H (-1) g) :
    ∃ σ : Fin g.vertices → Colour q, (colourWeight (g.toGraph hx.1) H σ = 1 ∨
      colourWeight (g.toGraph hx.1) H σ = -1) ∧ colouringCode σ = w := by
  rcases Finset.mem_union.mp hw with hw | hw
  · obtain ⟨σ, h, rfl⟩ := (mem_signedG g hx).mp hw
    exact ⟨σ, Or.inl h, rfl⟩
  · obtain ⟨σ, h, rfl⟩ := (mem_signedG g hx).mp hw
    exact ⟨σ, Or.inr h, rfl⟩

include hH in
theorem field_partner_mem (w : List ColourCode) (hw : w ∈ signedG H 1 g ∪ signedG H (-1) g) :
    partnerCode H greedyRunFn (g.vertices, g.edges) w ∈ signedG H 1 g ∪ signedG H (-1) g := by
  by_cases hx : IsPlaneCode g
  · obtain ⟨ι, ⟨k, hT⟩, hpart, -, -⟩ := plane_facts g hx hH
    obtain ⟨σ, hσw, rfl⟩ := weight_ne_zero_of_mem g (hx := hx) hw
    have hw0 : colourWeight (g.toGraph hx.1) H σ ≠ 0 := by
      rcases hσw with h | h <;> rw [h] <;> decide
    rw [hpart σ hw0, Finset.mem_union, mem_signedG g hx, mem_signedG g hx]
    by_cases hfix : ι σ = σ
    · rw [hfix]
      rcases hσw with h | h
      · exact Or.inl ⟨σ, h, rfl⟩
      · exact Or.inr ⟨σ, h, rfl⟩
    · have hneg := hT.neg σ hfix
      rcases hσw with h | h
      · exact Or.inr ⟨ι σ, by rw [hneg, h], rfl⟩
      · exact Or.inl ⟨ι σ, by rw [hneg, h]; rfl, rfl⟩
  · rcases Finset.mem_union.mp hw with hw | hw <;> exact absurd hw (not_mem_signedG hx)

include hH in
theorem field_partner_partner (w : List ColourCode) (hw : w ∈ signedG H 1 g ∪ signedG H (-1) g) :
    partnerCode H greedyRunFn (g.vertices, g.edges)
      (partnerCode H greedyRunFn (g.vertices, g.edges) w) = w := by
  by_cases hx : IsPlaneCode g
  · obtain ⟨ι, ⟨k, hT⟩, hpart, -, -⟩ := plane_facts g hx hH
    obtain ⟨σ, hσw, rfl⟩ := weight_ne_zero_of_mem g (hx := hx) hw
    have hw0 : colourWeight (g.toGraph hx.1) H σ ≠ 0 := by
      rcases hσw with h | h <;> rw [h] <;> decide
    have hw1 : colourWeight (g.toGraph hx.1) H (ι σ) ≠ 0 := by
      by_cases hfix : ι σ = σ
      · rwa [hfix]
      · rw [hT.neg σ hfix]; exact neg_ne_zero.mpr hw0
    rw [hpart σ hw0, hpart (ι σ) hw1, hT.involutive σ]
  · rcases Finset.mem_union.mp hw with hw | hw <;> exact absurd hw (not_mem_signedG hx)

include hH in
theorem field_partner_sign {sign : ℤ} (hs : sign = 1 ∨ sign = -1) (w : List ColourCode)
    (hw : w ∈ signedG H sign g) (hne : partnerCode H greedyRunFn (g.vertices, g.edges) w ≠ w) :
    partnerCode H greedyRunFn (g.vertices, g.edges) w ∈ signedG H (-sign) g := by
  by_cases hx : IsPlaneCode g
  · obtain ⟨ι, ⟨k, hT⟩, hpart, -, -⟩ := plane_facts g hx hH
    obtain ⟨σ, h, rfl⟩ := (mem_signedG g hx).mp hw
    have hw0 : colourWeight (g.toGraph hx.1) H σ ≠ 0 := by
      rw [h]; rcases hs with rfl | rfl <;> decide
    rw [hpart σ hw0] at hne ⊢
    have hfix : ι σ ≠ σ := fun h' => hne (by rw [h'])
    exact (mem_signedG g hx).mpr ⟨ι σ, by rw [hT.neg σ hfix, h], rfl⟩
  · exact absurd hw (not_mem_signedG hx)

include hH in
theorem field_fixed (w : List ColourCode) (hw : w ∈ signedG H 1 g ∪ signedG H (-1) g)
    (hfixw : partnerCode H greedyRunFn (g.vertices, g.edges) w = w) :
    w ∈ signedG H 1 g ∧ 0 < imbalance (signedG H 1 g) (signedG H (-1) g) ∧
      rankOf (q := q) g w < (imbalance (signedG H 1 g) (signedG H (-1) g)).natAbs ∧
      unrankOf q g (rankOf (q := q) g w) = w := by
  by_cases hx : IsPlaneCode g
  · obtain ⟨ι, ⟨k, hT⟩, hpart, h4, h5⟩ := plane_facts g hx hH
    obtain ⟨σ, hσw, rfl⟩ := weight_ne_zero_of_mem g (hx := hx) hw
    have hw0 : colourWeight (g.toGraph hx.1) H σ ≠ 0 := by
      rcases hσw with h | h <;> rw [h] <;> decide
    rw [hpart σ hw0] at hfixw
    have hfix := colouringCode_injective hfixw
    have hw1 := hT.fixed σ hfix hw0
    rw [imbalance_eq_card g hx hH hT, Int.natAbs_natCast,
      card_fixed_eq_prod g hx h4 h5 ⟨σ, hw0, hfix⟩]
    refine ⟨(mem_signedG g hx).mpr ⟨σ, hw1, rfl⟩, ?_, (h4 σ hw0 hfix).2, (h4 σ hw0 hfix).1⟩
    have := (h4 σ hw0 hfix).2
    exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) this
  · rcases Finset.mem_union.mp hw with hw | hw <;> exact absurd hw (not_mem_signedG hx)

include hH in
theorem field_unrank_mem (r : ℕ) (hr : r < (imbalance (signedG H 1 g) (signedG H (-1) g)).natAbs) :
    unrankOf q g r ∈ signedG H 1 g ∪ signedG H (-1) g ∧
      partnerCode H greedyRunFn (g.vertices, g.edges) (unrankOf q g r) = unrankOf q g r ∧
      rankOf (q := q) g (unrankOf q g r) = r := by
  by_cases hx : IsPlaneCode g
  · obtain ⟨ι, ⟨k, hT⟩, hpart, h4, h5⟩ := plane_facts g hx hH
    rw [imbalance_eq_card g hx hH hT, Int.natAbs_natCast] at hr
    have hex : ∃ σ, colourWeight (g.toGraph hx.1) H σ ≠ 0 ∧ ι σ = σ := by
      have hpos : 0 < Nat.card {σ // colourWeight (g.toGraph hx.1) H σ ≠ 0 ∧ ι σ = σ} := by
        omega
      obtain ⟨⟨σ, hσ⟩⟩ := (Nat.card_pos_iff.mp hpos).1
      exact ⟨σ, hσ⟩
    rw [card_fixed_eq_prod g hx h4 h5 hex] at hr
    obtain ⟨σ, hw0, hfix, hun, hrk⟩ := h5 r hr hex
    have hw1 := hT.fixed σ hfix hw0
    rw [hun]
    exact ⟨Finset.mem_union_left _ ((mem_signedG g hx).mpr ⟨σ, hw1, rfl⟩),
      by rw [hpart σ hw0, hfix], hrk⟩
  · exfalso
    have h0 : imbalance (signedG H 1 g) (signedG H (-1) g) = 0 := by
      unfold imbalance signedG
      rw [dite_eq_right hx, dite_eq_right hx]
      rfl
    rw [h0] at hr
    exact Nat.not_lt_zero _ hr

end Fields

/-- **Pairing without a pinned evaluator** (Section 49). For a real Hadamard matrix `H`,
the colourings of nonzero weight of the twinned double `M(H)` on plane graph codes, signed by
their weight, have a direct pairing: the partner map of the cluster pairing along the greedy
run of the Euler reduction, and the ranks of its fixed points in mixed radix, all computed in
polynomial time. -/
def realHadamardDirectPairing (hH : IsRealHadamard H) :
    DirectPairing graphInputEncoding colouringEncoding (posColourings H) (negColourings H) where
  partner p := partnerCode H greedyRunFn p.1 p.2
  rank p := rankFn q greedyRunProgram.run p.1 p.2
  unrank p := unrankFn q greedyRunProgram.run p.1 p.2
  partner_polytime := (partnerProgram H greedyRunProgram).polytime
  rank_polytime := (rankProgram q greedyRunProgram).polytime
  unrank_polytime := (unrankProgram q greedyRunProgram).polytime
  partner_mem x w hw := field_partner_mem hH (graphOf x) w hw
  partner_partner x w hw := field_partner_partner hH (graphOf x) w hw
  partner_pos x w hw hne := field_partner_sign hH (graphOf x) (Or.inl rfl) w hw hne
  partner_neg x w hw hne := field_partner_sign hH (graphOf x) (Or.inr rfl) w hw hne
  fixed_pos x w hw hfix := (field_fixed hH (graphOf x) w (Finset.mem_union_left _ hw) hfix).2.1
  fixed_neg x w hw hfix := by
    have h := (field_fixed hH (graphOf x) w (Finset.mem_union_right _ hw) hfix).1
    exfalso
    obtain ⟨σ, h1, rfl⟩ := (mem_signedG (graphOf x) (by
      by_contra hx; exact not_mem_signedG hx h)).mp h
    obtain ⟨σ', h2, h3⟩ := (mem_signedG (graphOf x) (by
      by_contra hx; exact not_mem_signedG hx hw)).mp hw
    rw [colouringCode_injective h3] at h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  rank_lt x w hw hfix := (field_fixed hH (graphOf x) w hw hfix).2.2.1
  unrank_rank x w hw hfix := (field_fixed hH (graphOf x) w hw hfix).2.2.2
  unrank_mem x r hr := field_unrank_mem hH (graphOf x) r hr

end

end SymPlGH.Paper.RealHadamard
