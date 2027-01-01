module

public import SymPlGH.Hardness.Sorted.ThreadSortedGadget
public import SymPlGH.Hardness.Sorted.MomentNative
public import SymPlGH.Structure.Primary.SheetRays

/-!
# Thread: the physical table of a sorted gadget is its class-level table

Section 28 and Theorem 29.2.
Let the sorted edge be `B = κ · (phase · core · phase)` (the twin-phase
lift `D`). The physical table `t x y` of a sorted gadget, read through the
complex embedding, is `κ^{|E|}` times a nonzero constant times the
class-level table `classTable` of its network (`SortedGadget.net`) at the
classes of `x` and `y`, with the core as edge table, the row weights of the
old rows and the column fields (`physical_eq_classTable`).

Steps. The double table is `κ` times the native table
(`typed_doubleTable_eq`); the native edge from the row shore is
`(a x / a y) · core`, from the column shore `(a x / a y)⁻¹ · core`
(`nativeTable_eq_amplitude_mul_core`), so the native value is a charged
lift; the moment pullback with the terminals pinned
(`sum_pinned_eq_moments`) gives the class sum with the native moment of
the charge at every private vertex, and the terminals, of charge `h`
divisible by the period, contribute their classes; the charge of a row is
its degree and the charge of a column minus its degree
(`netCharge_sorted`), so the moments are `W / w 1` times the row weights
and `W / w 0` times the column fields of the network.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Thread

open Finset PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData PlanarCounting.Statement
open SymPlGH.Hardness.Sorted.Pump
open scoped BigOperators Classical

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

/-- A sum over colourings of a sum type splits into the two parts. -/
theorem sum_sumArrow {I V C : Type} [Fintype I] [Fintype V] [Fintype C]
    (Φ : (I ⊕ V → C) → ℂ) :
    ∑ σ, Φ σ = ∑ a : I → C, ∑ f : V → C, Φ (Sum.elim a f) := by
  rw [← (Equiv.sumArrowEquivProdArrow I V C).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over colourings of a sum type splits into the two parts, for any `Fintype` instance. -/
theorem sum_sumArrow' {I V C : Type} [Fintype I] [Fintype V] [Fintype C]
    {inst : Fintype (I ⊕ V → C)} (Φ : (I ⊕ V → C) → ℂ) :
    @Finset.sum _ _ _ (@Finset.univ _ inst) Φ = ∑ a : I → C, ∑ f : V → C, Φ (Sum.elim a f) := by
  obtain rfl : inst = Pi.instFintype := Subsingleton.elim _ _
  exact sum_sumArrow Φ

/-- Summing against the indicator of a fixed colouring evaluates at it. -/
theorem sum_indicator_pin {I C : Type} [Fintype I] [Fintype C] [DecidableEq C] {inst : Fintype (I → C)} (x : I → C)
    (Φ : (I → C) → ℂ) :
    @Finset.sum _ _ _ (@Finset.univ _ inst) (fun a => (∏ i, if a i = x i then (1 : ℂ) else 0) * Φ a) =
      Φ x := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro a _ hax
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ x i := by
      by_contra hcon
      push Not at hcon
      exact hax (funext hcon)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
  · simp

/-- **The moment pullback with pinned terminals.** -/
theorem sum_pinned_eq_moments {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (I ⊕ V) E) (charge : E → ℤ) (side : V → Fin 2)
    (Y : E → Matrix (Fin q) (Fin q) ℂ) (x : I → Fin (l + r))
    (hx : ∀ i, (D.period : ℤ) ∣ netCharge G.src G.dst charge (.inl i)) :
    (∑ f : V → Fin (l + r), (∏ v, if nativeColourTag (f v) = side v then (1 : ℂ) else 0) *
        ∏ e, ((nativeAmplitude D (Sum.elim x f (G.src e)) /
            nativeAmplitude D (Sum.elim x f (G.dst e))) ^ charge e : ℂˣ).val *
          Y e (D.quotientClass (Sum.elim x f (G.src e)))
            (D.quotientClass (Sum.elim x f (G.dst e)))) =
      ∑ τ : V → Fin q, (∏ e, Y e (Sum.elim (D.quotientClass ∘ x) τ (G.src e))
          (Sum.elim (D.quotientClass ∘ x) τ (G.dst e))) *
        ∏ v, nativeMoment D (side v) (netCharge G.src G.dst charge (.inr v)) (τ v) := by
  let wt : I ⊕ V → Fin (l + r) → ℂ := Sum.elim (fun i c => if c = x i then 1 else 0)
    (fun v c => if nativeColourTag c = side v then 1 else 0)
  have main := chargedLift_eq_moments_weighted G.src G.dst charge D.quotientClass
    (nativeAmplitude D) Y wt
  -- the physical side
  have physStep : ∀ (a : I → Fin (l + r)) (f : V → Fin (l + r)),
      (∏ e, ((nativeAmplitude D (Sum.elim a f (G.src e)) /
          nativeAmplitude D (Sum.elim a f (G.dst e))) ^ charge e : ℂˣ).val *
        Y e (D.quotientClass (Sum.elim a f (G.src e)))
          (D.quotientClass (Sum.elim a f (G.dst e)))) * ∏ w, wt w (Sum.elim a f w) =
      (∏ i, if a i = x i then (1 : ℂ) else 0) *
        ((∏ v, if nativeColourTag (f v) = side v then (1 : ℂ) else 0) *
          ∏ e, ((nativeAmplitude D (Sum.elim a f (G.src e)) /
            nativeAmplitude D (Sum.elim a f (G.dst e))) ^ charge e : ℂˣ).val *
            Y e (D.quotientClass (Sum.elim a f (G.src e)))
              (D.quotientClass (Sum.elim a f (G.dst e)))) := by
    intro a f
    rw [Fintype.prod_sum_type]
    simp only [wt, Sum.elim_inl, Sum.elim_inr]
    ring
  have physSide := sum_sumArrow' (inst := inferInstance) (fun σ : I ⊕ V → Fin (l + r) =>
    (∏ e, ((nativeAmplitude D (σ (G.src e)) / nativeAmplitude D (σ (G.dst e))) ^ charge e :
      ℂˣ).val * Y e (D.quotientClass (σ (G.src e))) (D.quotientClass (σ (G.dst e)))) *
      ∏ w, wt w (σ w))
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ => physStep a f] at physSide
  simp only [← Finset.mul_sum] at physSide
  rw [sum_indicator_pin x] at physSide
  -- the class side
  have hpinM : ∀ (i : I) (c : Fin q), (∑ y : Fin (l + r), if D.quotientClass y = c then
      wt (.inl i) y * ((nativeAmplitude D y ^ netCharge G.src G.dst charge (.inl i) : ℂˣ) : ℂ)
        else 0) = if c = D.quotientClass (x i) then 1 else 0 := by
    intro i c
    rw [Finset.sum_eq_single (x i)]
    · obtain ⟨m, hm⟩ := hx i
      simp only [wt, Sum.elim_inl, ↓reduceIte, one_mul]
      rw [hm, zpow_mul, zpow_natCast, nativeAmplitude_pow_period, one_zpow]
      by_cases hc : D.quotientClass (x i) = c
      · simp [hc]
      · simp [hc, Ne.symm hc]
    · intro y _ hy
      simp [wt, hy]
    · simp
  have classStep : ∀ (a : I → Fin q) (τ : V → Fin q),
      (∏ e, Y e (Sum.elim a τ (G.src e)) (Sum.elim a τ (G.dst e))) *
        ∏ w, (∑ y : Fin (l + r), if D.quotientClass y = Sum.elim a τ w then
          wt w y * ((nativeAmplitude D y ^ netCharge G.src G.dst charge w : ℂˣ) : ℂ) else 0) =
      (∏ i, if a i = D.quotientClass (x i) then (1 : ℂ) else 0) *
        ((∏ e, Y e (Sum.elim a τ (G.src e)) (Sum.elim a τ (G.dst e))) *
          ∏ v, nativeMoment D (side v) (netCharge G.src G.dst charge (.inr v)) (τ v)) := by
    intro a τ
    rw [Fintype.prod_sum_type]
    have e1 : (∏ i : I, ∑ y : Fin (l + r), if D.quotientClass y = Sum.elim a τ (.inl i) then
        wt (.inl i) y * ((nativeAmplitude D y ^ netCharge G.src G.dst charge (.inl i) : ℂˣ) : ℂ)
          else 0) = ∏ i, if a i = D.quotientClass (x i) then (1 : ℂ) else 0 :=
      Finset.prod_congr rfl fun i _ => hpinM i (a i)
    have e2 : (∏ v : V, ∑ y : Fin (l + r), if D.quotientClass y = Sum.elim a τ (.inr v) then
        wt (.inr v) y * ((nativeAmplitude D y ^ netCharge G.src G.dst charge (.inr v) : ℂˣ) : ℂ)
          else 0) = ∏ v, nativeMoment D (side v) (netCharge G.src G.dst charge (.inr v)) (τ v) :=
      Finset.prod_congr rfl fun v _ => rfl
    exact (congrArg (fun z => (∏ e, Y e (Sum.elim a τ (G.src e)) (Sum.elim a τ (G.dst e))) * z)
      (congrArg₂ (· * ·) e1 e2)).trans (by ring)
  have classSide := sum_sumArrow' (inst := inferInstance) (fun τ : I ⊕ V → Fin q =>
    (∏ e, Y e (τ (G.src e)) (τ (G.dst e))) *
      ∏ w, (∑ y : Fin (l + r), if D.quotientClass y = τ w then
        wt w y * ((nativeAmplitude D y ^ netCharge G.src G.dst charge w : ℂˣ) : ℂ) else 0))
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun τ _ => classStep a τ] at classSide
  simp only [← Finset.mul_sum] at classSide
  rw [sum_indicator_pin (fun i => D.quotientClass (x i))] at classSide
  refine physSide.symm.trans (Eq.trans ?_ classSide)
  convert main using 2
  all_goals congr!

namespace SortedGadget

variable (S : SortedGadget)

/-- The charge of an edge: `+1` from the row shore, `-1` from the column shore. -/
def edgeCharge (ε : S.E) : ℤ := if S.shoreAt (S.graph.src ε) = 0 then 1 else -1

/-- The class table of an edge read from its source to its target. -/
def edgeCore (ε : S.E) : Matrix (Fin q) (Fin q) ℂ :=
  fun a b => F.complexEmbedding (D.orientedCore (S.shoreAt (S.graph.src ε)) a b)

/-- In `Fin 2`, the element different from `a` is `1 - a`. -/
theorem fin2_one_sub {a b : Fin 2} (hab : a ≠ b) : b = 1 - a := by
  revert a b; decide

/-- The degree of a vertex counts the edges leaving it and the edges entering it. -/
theorem degree_eq (u : Fin 2 ⊕ S.V) : S.graph.degree u =
    (univ.filter fun ε => S.graph.src ε = u).card + (univ.filter fun ε => S.graph.dst ε = u).card := by
  unfold PlanarHom.MultiGraph.degree
  congr

/-- The net charge of a vertex is its degree, with the sign of its shore. -/
theorem netCharge_sorted (u : Fin 2 ⊕ S.V) :
    netCharge S.graph.src S.graph.dst S.edgeCharge u =
      (if S.shoreAt u = 0 then 1 else -1) * (S.graph.degree u : ℤ) := by
  set sg : ℤ := if S.shoreAt u = 0 then 1 else -1 with hsg
  have hdst : ∀ ε, S.graph.dst ε = u → S.edgeCharge ε = -sg := by
    intro ε hd
    have hc : S.shoreAt (S.graph.src ε) ≠ S.shoreAt (S.graph.dst ε) := S.cross ε
    rw [hd] at hc
    unfold edgeCharge
    rw [hsg]
    by_cases hu : S.shoreAt u = 0
    · have : S.shoreAt (S.graph.src ε) ≠ 0 := hu ▸ hc
      simp [hu, this]
    · have := fin2_other (Ne.symm hc) hu
      simp [hu, this]
  have hsrc : ∀ ε, S.graph.src ε = u → S.edgeCharge ε = sg := by
    intro ε hs
    unfold edgeCharge
    rw [hsg, hs]
  unfold netCharge
  rw [S.degree_eq u, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [sub_eq_add_neg, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1
  · refine Finset.sum_congr rfl fun ε _ => ?_
    by_cases hs : S.graph.src ε = u
    · simp [hs, hsrc ε hs]
    · simp [hs]
  · refine Finset.sum_congr rfl fun ε _ => ?_
    by_cases hd : S.graph.dst ε = u
    · simp [hd, hdst ε hd]
    · simp [hd]

/-- The number of edges incident to a vertex is its degree. -/
theorem card_eq_degree (u : Fin 2 ⊕ S.V) (P : S.E → Prop) [DecidablePred P]
    (hP : ∀ ε, P ε ↔ S.graph.src ε = u ∨ S.graph.dst ε = u) :
    (univ.filter P).card = S.graph.degree u := by
  have hset : univ.filter P =
      univ.filter (fun ε => S.graph.src ε = u) ∪ univ.filter (fun ε => S.graph.dst ε = u) := by
    ext ε
    simp [hP]
  have hdisj : Disjoint (univ.filter (fun ε => S.graph.src ε = u))
      (univ.filter (fun ε => S.graph.dst ε = u)) := by
    rw [Finset.disjoint_filter]
    intro ε _ hs hd
    apply S.cross ε
    rw [hs, hd]
  rw [hset, Finset.card_union_of_disjoint hdisj, S.degree_eq u]

/-- A row-shore vertex is the row `t` exactly when it is the image of `t`. -/
theorem toRow_eq_iff (x : Fin 2 ⊕ S.V) (hx : S.shoreAt x = 0) (t : Fin 2 ⊕ GRows S.sort) :
    S.toRow x hx = t ↔ x = Sum.map id Subtype.val t := by
  rcases x with i | v <;> rcases t with j | ⟨w, hw⟩
  · simp [toRow]
  · simp [toRow]
  · simp [toRow]
  · simp only [toRow, Sum.inr.injEq, Sum.map_inr]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- A column-shore vertex is the column `c` exactly when it is `c`. -/
theorem toCol_eq_iff (x : Fin 2 ⊕ S.V) (hx : S.shoreAt x ≠ 0) (c : GCols S.sort) :
    S.toCol x hx = c ↔ x = .inr c.1 := by
  rcases x with i | v
  · exact absurd rfl hx
  · rcases c with ⟨w, hw⟩
    simp only [toCol, Sum.inr.injEq]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Rows lie on shore zero. -/
theorem shoreAt_row (t : Fin 2 ⊕ GRows S.sort) : S.shoreAt (Sum.map id Subtype.val t) = 0 := by
  rcases t with i | ⟨v, hv⟩
  · rfl
  · exact hv

/-- The row degree is the graph degree. -/
theorem rowDeg_eq_degree (t : Fin 2 ⊕ GRows S.sort) :
    S.rowDeg t = S.graph.degree (Sum.map id Subtype.val t) := by
  unfold rowDeg
  refine S.card_eq_degree _ _ fun ε => ?_
  unfold rowEnd
  have hX := S.shoreAt_row t
  by_cases h : S.shoreAt (S.graph.src ε) = 0
  · simp only [h, ↓reduceDIte, toRow_eq_iff]
    have h' := S.dst_shore' h
    refine ⟨Or.inl, fun hh => hh.elim id fun hd => ?_⟩
    rw [hd] at h'
    exact absurd hX h'
  · simp only [h, ↓reduceDIte, toRow_eq_iff]
    refine ⟨Or.inr, fun hh => hh.elim (fun hs => ?_) id⟩
    rw [hs] at h
    exact absurd hX h

/-- The column degree is the graph degree. -/
theorem colDeg_eq_degree (c : GCols S.sort) : S.colDeg c = S.graph.degree (.inr c.1) := by
  unfold colDeg
  refine S.card_eq_degree _ _ fun ε => ?_
  unfold colEnd
  have hX : S.shoreAt (.inr c.1) ≠ 0 := c.2
  by_cases h : S.shoreAt (S.graph.src ε) = 0
  · simp only [h, ↓reduceDIte, toCol_eq_iff]
    refine ⟨Or.inr, fun hh => hh.elim (fun hs => ?_) id⟩
    rw [hs] at h
    exact absurd h hX
  · simp only [h, ↓reduceDIte, toCol_eq_iff]
    have h' := S.dst_shore h
    refine ⟨Or.inl, fun hh => hh.elim id fun hd => ?_⟩
    rw [hd] at h'
    exact absurd h' hX

/-- **The native typed value as a charged lift.** -/
theorem typed_native_eq_charged (x : Fin 2 → Fin (l + r)) (hx : ∀ i, nativeColourTag (x i) = 0) :
    F.complexEmbedding (typedBoundaryGraphValue S.graph (fun _ => Matrix.of D.nativeTable)
        nativeColourTag (Sum.elim (fun _ => 0) S.sort) x) =
      ∑ f : S.V → Fin (l + r), (∏ v, if nativeColourTag (f v) = S.sort v then (1 : ℂ) else 0) *
        ∏ ε, ((nativeAmplitude D (Sum.elim x f (S.graph.src ε)) /
            nativeAmplitude D (Sum.elim x f (S.graph.dst ε))) ^ S.edgeCharge ε : ℂˣ).val *
          S.edgeCore D ε (D.quotientClass (Sum.elim x f (S.graph.src ε)))
            (D.quotientClass (Sum.elim x f (S.graph.dst ε))) := by
  have fits : ∀ i, nativeColourTag (x i) = Sum.elim (fun _ => (0 : Fin 2)) S.sort (.inl i) := hx
  rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, map_prod, map_prod]
  by_cases good : ∀ v, nativeColourTag (f v) = S.sort v
  · have htag : ∀ u, nativeColourTag (Sum.elim x f u) = S.shoreAt u := by
      intro u
      rcases u with i | v
      · exact hx i
      · exact good v
    congr 1
    · refine Finset.prod_congr rfl fun v _ => ?_
      simp [good v]
    · refine Finset.prod_congr rfl fun ε _ => ?_
      have m1 : Sum.elim x f (S.graph.src ε) ∈ crossDomains l r (S.shoreAt (S.graph.src ε)) :=
        (nativeColourTag_eq_iff _ _).mp (htag _)
      have m2 : Sum.elim x f (S.graph.dst ε) ∈ crossDomains l r (1 - S.shoreAt (S.graph.src ε)) := by
        have hc : S.shoreAt (S.graph.src ε) ≠ S.shoreAt (S.graph.dst ε) := S.cross ε
        rw [← fin2_one_sub hc]
        exact (nativeColourTag_eq_iff _ _).mp (htag _)
      have := nativeTable_eq_amplitude_mul_core D (S.shoreAt (S.graph.src ε)) ⟨_, m1⟩ ⟨_, m2⟩
      simp only [Matrix.of_apply]
      rw [this]
      rfl
  · obtain ⟨v, hv⟩ := not_forall.mp good
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]),
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul, zero_mul]

/-- **The class sum of the moments is the class-level table of the
network**, up to the widths. -/
theorem classSum_eq_classTable (w : Fin 2 → ℕ) (hw0 : (w 0 : ℂ) ≠ 0) (hw1 : (w 1 : ℂ) ≠ 0)
    (p : Fin 2 → Fin q) :
    (∑ τ : S.V → Fin q, (∏ ε, S.edgeCore D ε (Sum.elim p τ (S.graph.src ε))
        (Sum.elim p τ (S.graph.dst ε))) *
      ∏ v, nativeMoment D (S.sort v) (netCharge S.graph.src S.graph.dst S.edgeCharge (.inr v))
        (τ v)) =
      ((w 0 : ℂ) ^ Fintype.card (GRows S.sort) * (w 1 : ℂ) ^ Fintype.card (GCols S.sort)) *
        (S.net (phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0).classTable
          (K := fun a b => F.complexEmbedding (D.core a b))
          (fun v => (S.oldRows (phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0).weight
            (S.rowEq (.inr v)).val)
          (S.colWeight (phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0) (p 0) (p 1) := by
  set W : ℂ := ((w 0 * w 1 : ℕ) : ℂ) with hW
  have hWne : W ≠ 0 := by rw [hW]; push_cast; exact mul_ne_zero hw0 hw1
  have hp : p = ![p 0, p 1] := by funext i; fin_cases i <;> rfl
  -- edges
  have hedge : ∀ (τ : S.V → Fin q) (ε : S.E),
      S.edgeCore D ε (Sum.elim p τ (S.graph.src ε)) (Sum.elim p τ (S.graph.dst ε)) =
        F.complexEmbedding (D.core ((S.net (phaseMoment D w) W 0).rowCol τ (p 0) (p 1)
          ((S.net (phaseMoment D w) W 0).rowEnd ε)) (τ ((S.net (phaseMoment D w) W 0).colEnd ε).1)) := by
    intro τ ε
    have hrc : ∀ t : Fin 2 ⊕ GRows S.sort, Sum.elim p τ (Sum.map id Subtype.val t) =
        (S.net (phaseMoment D w) W 0).rowCol τ (p 0) (p 1) t := by
      intro t
      rcases t with i | v
      · change p i = ![p 0, p 1] i
        rw [← hp]
      · rfl
    rcases S.ends ε with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · have h0 : S.shoreAt (Sum.map id Subtype.val (S.rowEnd ε)) = 0 := S.shoreAt_row _
      simp only [edgeCore, hs, hd, hrc, TwinPhaseCompletionData.orientedCore, h0, ↓reduceIte]
      rfl
    · have h1 : S.shoreAt (.inr (S.colEnd ε).1) ≠ 0 := (S.colEnd ε).2
      simp only [edgeCore, hs, hd, hrc, TwinPhaseCompletionData.orientedCore, h1, ↓reduceIte]
      rfl
  -- vertices
  have hrow : ∀ (v : GRows S.sort) (c : Fin q),
      nativeMoment D (S.sort v.1) (netCharge S.graph.src S.graph.dst S.edgeCharge (.inr v.1)) c =
        (w 0 : ℂ) * (S.oldRows (phaseMoment D w) W 0).weight (S.rowEq (.inr v)).val c := by
    intro v c
    rw [S.oldRows_weight (phaseMoment D w) W 0 _ (S.rowEq (.inr v)).isLt]
    simp only [Fin.eta, Equiv.symm_apply_apply, phaseMoment]
    rw [S.netCharge_sorted, S.rowDeg_eq_degree]
    have hv : S.shoreAt (.inr v.1) = 0 := v.2
    have hv' : S.sort v.1 = 0 := v.2
    simp only [hv, hv', ↓reduceIte, one_mul, Sum.map_inr]
    rw [hW]
    push_cast
    field_simp
  have hcol : ∀ (c : GCols S.sort) (x : Fin q),
      nativeMoment D (S.sort c.1) (netCharge S.graph.src S.graph.dst S.edgeCharge (.inr c.1)) x =
        (w 1 : ℂ) * S.colWeight (phaseMoment D w) W 0 c x := by
    intro c x
    simp only [colWeight, phaseMoment]
    rw [S.netCharge_sorted, S.colDeg_eq_degree]
    have hc : S.shoreAt (.inr c.1) ≠ 0 := c.2
    have hc1 : S.sort c.1 = 1 := by
      have := c.2
      revert this
      generalize S.sort c.1 = z
      revert z
      decide
    simp only [hc, ↓reduceIte, hc1]
    rw [hW]
    push_cast
    field_simp
    simp
  unfold GadgetNet.classTable
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => S.sort v = 0)]
  simp only [hedge]
  rw [Finset.prod_congr rfl fun v _ => hrow v (τ v.1),
    Finset.prod_congr rfl fun c _ => hcol c (τ c.1)]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have key : ∀ (E a R b C : ℂ), E * ((a * R) * (b * C)) = a * b * ((R * C) * E) := by
    intros; ring
  exact key _ _ _ _ _

end SortedGadget

variable {B : Fin l → Fin r → F.K} {κ : F.K}

/-- **The physical table of a sorted gadget is its class-level table**
(Section 28, Theorem 29.2): through the complex embedding, `t x y` is
`κ^{|E|} · w₀^{#rows} · w₁^{#columns}` times the class table of the
network of the gadget at the classes of `x` and `y`, with the core as edge
table and the normalized phase moments of the charges as row weights and
column fields, when the terminals have degree `h` divisible by the period. -/
theorem physical_eq_classTable
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)) (S : SortedGadget) (w : Fin 2 → ℕ) (hw0 : (w 0 : ℂ) ≠ 0)
    (hw1 : (w 1 : ℂ) ≠ 0) {h : ℕ} (hdeg : ∀ i, S.graph.degree (.inl i) = h) (hp : D.period ∣ h)
    (x y : Fin l) :
    F.complexEmbedding (typedBoundaryGraphValue S.graph (fun _ => doubleTable (Matrix.of B))
        shoreOf (Sum.elim (fun _ => 0) S.sort) ![Sum.inl x, Sum.inl y]) =
      F.complexEmbedding κ ^ Fintype.card S.E *
        (((w 0 : ℂ) ^ Fintype.card (GRows S.sort) * (w 1 : ℂ) ^ Fintype.card (GCols S.sort)) *
          (S.net (phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0).classTable
            (K := fun a b => F.complexEmbedding (D.core a b))
            (fun v => (S.oldRows (phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0).weight
              (S.rowEq (.inr v)).val)
            (S.colWeight (phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0)
            (D.leftClass x) (D.leftClass y)) := by
  let xx : Fin 2 → Fin (l + r) := ![Fin.castAdd r x, Fin.castAdd r y]
  have hpins : (![Sum.inl x, Sum.inl y] : Fin 2 → Fin l ⊕ Fin r) = finSumFinEquiv.symm ∘ xx := by
    funext i
    fin_cases i <;> simp [xx, finSumFinEquiv_symm_apply_castAdd]
  have hxx : ∀ i, nativeColourTag (xx i) = 0 := by
    intro i
    fin_cases i <;> simp [xx]
  rw [hpins, D.typed_doubleTable_eq κ scaled, map_mul, map_pow,
    S.typed_native_eq_charged D xx hxx]
  congr 1
  have hcharge : ∀ i, (D.period : ℤ) ∣ netCharge S.graph.src S.graph.dst S.edgeCharge (.inl i) := by
    intro i
    rw [S.netCharge_sorted, hdeg]
    simp only [SortedGadget.shoreAt, Sum.elim_inl, ↓reduceIte, one_mul]
    exact Int.natCast_dvd_natCast.mpr hp
  rw [sum_pinned_eq_moments D S.graph S.edgeCharge S.sort (S.edgeCore D) xx hcharge]
  have hcls : D.quotientClass ∘ xx = ![D.leftClass x, D.leftClass y] := by
    funext i
    fin_cases i <;> simp [xx, TwinPhaseCompletionData.quotientClass, phasedBlockClass,
      finSumFinEquiv_symm_apply_castAdd]
  rw [hcls]
  exact S.classSum_eq_classTable D w hw0 hw1 ![D.leftClass x, D.leftClass y]

end SymPlGH.Hardness.Sorted.Thread
