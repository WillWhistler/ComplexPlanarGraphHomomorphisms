module

public import SymPlGH.Hardness.Ordinary.Coupon.Cap

/-!
# Realized blobs of the gadget graph

See Lemma 38.3. The coupon is assembled from the gadget
graph `G` of the selected pump by merging vertices along edges. At every
stage a set `S` of vertices has been merged into a *blob*, a set `I` of edges
inside it has been closed, and the blob is realized by an approximable graded
tensor whose marks are listed by a *layout*: the free ends of the remaining
edges at the vertices of the blob (`Slot.leg`), outer readers (`Slot.tag`,
read through outer labels, with a value that is a function of the outer
labels of the vertices) and the terminals of `G` (`Slot.term`). The value of
a blob (`blobVal`) is the class sum over the colours `κ` of the vertices of
`S` (the others pinned to a fixed class) of the vertex weights, the cores of
the closed edges and the factors of the slots: `S(κ(src e), x)` at the free
end of `e` at its source, `[x = κ(dst e)]` at its target, `[O(x) = φ(O ∘ κ)]`
at a reader and `[x = κ(t)]` at a terminal.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH PlanarHom
open scoped BigOperators ComplexConjugate

/-- A mark of a blob. -/
inductive Slot (V E : Type) (h : ℕ)
  | leg (d : E × Bool)
  | tag (φ : (Fin 2 ⊕ V → Fin h) → Fin h)
  | term (i : Fin 2)

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)

namespace Slot

/-- The exponent of a slot. -/
def exp (L : OrdLift P) : Slot V E C.h → ℕ
  | leg (_, true) => 1
  | leg (_, false) => L.period - 1
  | tag _ => 0
  | term _ => 0

/-- The factor of a slot at the colour `x`. -/
def val (s : Slot V E C.h) (κ : Fin 2 ⊕ V → Fin L.order) (x : Fin L.order) : ℂ :=
  match s with
  | leg (e, true) => L.core (κ (G.src e)) x
  | leg (e, false) => if x = κ (G.dst e) then 1 else 0
  | tag φ => if outer C x = φ (fun v => outer C (κ v)) then 1 else 0
  | term i => if x = κ (.inl i) then 1 else 0

end Slot

/-- The product of the slot factors along a layout. -/
def slotsVal (κ : Fin 2 ⊕ V → Fin L.order) : List (Slot V E C.h) → List (Fin L.order) → ℂ
  | s :: ss, x :: xs => Slot.val C G s κ x * slotsVal κ ss xs
  | _, _ => 1

/-- The weight of a vertex: the moment of its degree at an inner vertex, one
at a terminal. -/
def vtxWeight (v : Fin 2 ⊕ V) (c : Fin L.order) : ℂ :=
  match v with
  | .inl _ => 1
  | .inr _ => classMoment L (G.degree v) c

/-- **The value of a blob.** -/
def blobVal (S : Finset (Fin 2 ⊕ V)) (I : Finset E) (lay : List (Slot V E C.h))
    (xs : List (Fin L.order)) : ℂ :=
  ∑ κ : Fin 2 ⊕ V → Fin L.order,
    (∏ v, if v ∈ S then vtxWeight G v (κ v) else if κ v = c0 L then 1 else 0) *
      (∏ e ∈ I, L.core (κ (G.src e)) (κ (G.dst e))) * slotsVal C G κ lay xs

/-- The vertices a slot reads. -/
def Slot.Supp (S : Finset (Fin 2 ⊕ V)) : Slot V E C.h → Prop
  | leg (e, true) => G.src e ∈ S
  | leg (e, false) => G.dst e ∈ S
  | tag φ => ∀ ω ω' : Fin 2 ⊕ V → Fin C.h, (∀ v ∈ S, ω v = ω' v) → φ ω = φ ω'
  | term i => (.inl i : Fin 2 ⊕ V) ∈ S

/-- **A realized blob**: an approximable graded tensor equal to a nonzero
multiple of the value of the blob, whose slots read only vertices of the
blob and whose closed edges lie inside it. -/
def Realized (S : Finset (Fin 2 ⊕ V)) (I : Finset E) (lay : List (Slot V E C.h)) : Prop :=
  (∀ s ∈ lay, Slot.Supp C G S s) ∧ (∀ e ∈ I, G.src e ∈ S ∧ G.dst e ∈ S) ∧
    ∃ g ∈ GList P L lay.length (fun j => Slot.exp C L (lay.getD j (Slot.term 0))),
      ∃ c : ℂ, c ≠ 0 ∧ ∀ xs, xs.length = lay.length → g xs = c * blobVal C G S I lay xs

/-- The value of a concatenated layout is the product of the values. -/
theorem slotsVal_append (κ : Fin 2 ⊕ V → Fin L.order) (L1 L2 : List (Slot V E C.h))
    (xs1 xs2 : List (Fin L.order)) (h : L1.length = xs1.length) :
    slotsVal C G κ (L1 ++ L2) (xs1 ++ xs2) = slotsVal C G κ L1 xs1 * slotsVal C G κ L2 xs2 := by
  induction L1 generalizing xs1 with
  | nil =>
    rw [List.length_eq_zero_iff.mp h.symm]
    simp [slotsVal]
  | cons s L1 ih =>
    rcases xs1 with _ | ⟨x, xs1⟩
    · simp at h
    · simp only [List.cons_append, slotsVal]
      rw [ih xs1 (by simpa using h)]
      ring

/-- The value of a layout is invariant under rotating the layout and the list together. -/
theorem slotsVal_rotate_one (κ : Fin 2 ⊕ V → Fin L.order) (lay : List (Slot V E C.h))
    (xs : List (Fin L.order)) (h : lay.length = xs.length) :
    slotsVal C G κ (lay.rotate 1) (xs.rotate 1) = slotsVal C G κ lay xs := by
  rcases lay with _ | ⟨s, lay⟩
  · simp [slotsVal]
  · rcases xs with _ | ⟨x, xs⟩
    · simp at h
    · rw [List.rotate_cons_succ, List.rotate_zero, List.rotate_cons_succ, List.rotate_zero,
        slotsVal_append C G κ lay [s] xs [x] (by simpa using h)]
      simp only [slotsVal, mul_one]
      ring

/-- The value of a layout is invariant under every common rotation. -/
theorem slotsVal_rotate (κ : Fin 2 ⊕ V → Fin L.order) (lay : List (Slot V E C.h))
    (xs : List (Fin L.order)) (h : lay.length = xs.length) :
    ∀ j, slotsVal C G κ (lay.rotate j) (xs.rotate j) = slotsVal C G κ lay xs
  | 0 => by simp
  | j + 1 => by
    rw [← List.rotate_rotate, ← List.rotate_rotate (l := xs),
      slotsVal_rotate_one C G κ _ _ (by simp [h]), slotsVal_rotate κ lay xs h j]

/-- The value of a blob is invariant under every common rotation of layout and list. -/
theorem blobVal_rotate (S : Finset (Fin 2 ⊕ V)) (I : Finset E) (lay : List (Slot V E C.h))
    (xs : List (Fin L.order)) (h : lay.length = xs.length) (j : ℕ) :
    blobVal C G S I (lay.rotate j) (xs.rotate j) = blobVal C G S I lay xs := by
  unfold blobVal
  simp only [slotsVal_rotate C G _ lay xs h j]

/-- **A realized blob read from any cut of its boundary.** -/
theorem Realized.rotate {S : Finset (Fin 2 ⊕ V)} {I : Finset E} {lay : List (Slot V E C.h)}
    (hR : Realized C G S I lay) (j : ℕ) : Realized C G S I (lay.rotate j) := by
  obtain ⟨hsupp, hI, g, hg, c, hc, hval⟩ := hR
  refine ⟨fun s hs => hsupp s (List.mem_rotate.mp hs), hI, ?_⟩
  rcases Nat.eq_zero_or_pos lay.length with h0 | hpos
  · rw [List.length_eq_zero_iff.mp h0]
    exact ⟨g, by simpa [List.length_eq_zero_iff.mp h0] using hg, c, hc, fun xs hxs => by
      rw [hval xs (by simpa [h0] using hxs), List.length_eq_zero_iff.mp h0]; simp⟩
  set n := lay.length
  set j' := j % n
  have hj' : j' < n := Nat.mod_lt _ hpos
  have hr := GList.rotateBy hg (j := n - j') (by omega)
  have hrot : lay.rotate j = lay.rotate j' := by rw [List.rotate_mod]
  rw [hrot]
  refine ⟨_, GList.congr_exp (GList.cast hr (List.length_rotate _ _).symm) fun i hi => ?_, c, hc,
    fun xs hxs => ?_⟩
  · congr 1
    rw [show i + n - (n - j') = i + j' by omega]
    have hi' : i < (lay.rotate j').length := by simpa using hi
    rw [List.getD_eq_getElem _ _ hi', List.getElem_rotate,
      List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
  · have hl : xs.length = n := by rw [hxs, List.length_rotate]
    rw [hval _ (by rw [List.length_rotate, hl])]
    congr 1
    have e := blobVal_rotate C G S I lay (xs.rotate (n - j')) (by rw [List.length_rotate, hl]) j'
    have e2 : (xs.rotate (n - j')).rotate j' = xs := by
      rw [List.rotate_rotate, show n - j' + j' = n by omega, ← hl, List.rotate_length]
    rw [e2] at e
    exact e.symm

/-- The value of a slot supported on `S` depends only on the labelling on `S`. -/
theorem Slot.val_congr {S : Finset (Fin 2 ⊕ V)} {s : Slot V E C.h} (hs : Slot.Supp C G S s)
    {κ κ' : Fin 2 ⊕ V → Fin L.order} (h : ∀ v ∈ S, κ v = κ' v) (x : Fin L.order) :
    Slot.val C G s κ x = Slot.val C G s κ' x := by
  rcases s with ⟨e, _ | _⟩ | φ | i
  · simp only [Slot.val]; rw [h _ hs]
  · simp only [Slot.val]; rw [h _ hs]
  · simp only [Slot.val]
    rw [hs (fun v => outer C (κ v)) (fun v => outer C (κ' v)) (fun v hv => by rw [h v hv])]
  · simp only [Slot.val]; rw [h _ hs]

/-- The value of a layout supported on `S` depends only on the labelling on `S`. -/
theorem slotsVal_congr {S : Finset (Fin 2 ⊕ V)} {lay : List (Slot V E C.h)}
    (hs : ∀ s ∈ lay, Slot.Supp C G S s)
    {κ κ' : Fin 2 ⊕ V → Fin L.order} (h : ∀ v ∈ S, κ v = κ' v) (xs : List (Fin L.order)) :
    slotsVal C G κ lay xs = slotsVal C G κ' lay xs := by
  induction lay generalizing xs with
  | nil => rfl
  | cons s lay ih =>
    rcases xs with _ | ⟨x, xs⟩
    · rfl
    · simp only [slotsVal]
      rw [Slot.val_congr C G (hs s (by simp)) h x, ih (fun s' hs' => hs s' (by simp [hs'])) xs]

/-- The colouring pinned to the fixed class off a set of vertices. -/
def pinTo (S : Finset (Fin 2 ⊕ V)) (κ : Fin 2 ⊕ V → Fin L.order) : Fin 2 ⊕ V → Fin L.order :=
  fun v => if v ∈ S then κ v else c0 L

/-- A nonzero pinned weight fixes every vertex outside `S` at the base colour. -/
theorem pinWeight_ne_zero {S : Finset (Fin 2 ⊕ V)} {κ : Fin 2 ⊕ V → Fin L.order}
    (h : (∏ v, if v ∈ S then vtxWeight G v (κ v) else if κ v = c0 L then (1 : ℂ) else 0) ≠ 0) :
    ∀ v ∉ S, κ v = c0 L := by
  intro v hv
  by_contra hne
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv, hne])

/-- The value of two disjoint blobs side by side is the product of their values. -/
theorem blobVal_mul {S1 S2 : Finset (Fin 2 ⊕ V)} {I1 I2 : Finset E} {L1 L2 : List (Slot V E C.h)}
    (hd : Disjoint S1 S2) (hs1 : ∀ s ∈ L1, Slot.Supp C G S1 s) (hs2 : ∀ s ∈ L2, Slot.Supp C G S2 s)
    (hI1 : ∀ e ∈ I1, G.src e ∈ S1 ∧ G.dst e ∈ S1) (hI2 : ∀ e ∈ I2, G.src e ∈ S2 ∧ G.dst e ∈ S2)
    (xs1 xs2 : List (Fin L.order)) (hl : L1.length = xs1.length) :
    blobVal C G S1 I1 L1 xs1 * blobVal C G S2 I2 L2 xs2 =
      blobVal C G (S1 ∪ S2) (I1 ∪ I2) (L1 ++ L2) (xs1 ++ xs2) := by
  classical
  set pw : (Fin 2 ⊕ V → Fin L.order) × (Fin 2 ⊕ V → Fin L.order) → Fin 2 ⊕ V → Fin L.order :=
    fun p v => if v ∈ S1 then p.1 v else p.2 v
  set W : Finset (Fin 2 ⊕ V) → (Fin 2 ⊕ V → Fin L.order) → ℂ := fun S κ =>
    ∏ v, if v ∈ S then vtxWeight G v (κ v) else if κ v = c0 L then 1 else 0
  have hdI : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact Finset.disjoint_left.mp hd (hI1 e h1).1 (hI2 e h2).1
  -- the value of a pinned pair
  have key : ∀ p : (Fin 2 ⊕ V → Fin L.order) × (Fin 2 ⊕ V → Fin L.order),
      (∀ v ∉ S1, p.1 v = c0 L) → (∀ v ∉ S2, p.2 v = c0 L) →
      (W S1 p.1 * (∏ e ∈ I1, L.core (p.1 (G.src e)) (p.1 (G.dst e))) * slotsVal C G p.1 L1 xs1) *
        (W S2 p.2 * (∏ e ∈ I2, L.core (p.2 (G.src e)) (p.2 (G.dst e))) * slotsVal C G p.2 L2 xs2) =
      W (S1 ∪ S2) (pw p) * (∏ e ∈ I1 ∪ I2, L.core (pw p (G.src e)) (pw p (G.dst e))) *
        slotsVal C G (pw p) (L1 ++ L2) (xs1 ++ xs2) := by
    intro p h1 h2
    have a1 : ∀ v ∈ S1, pw p v = p.1 v := fun v hv => by simp [pw, hv]
    have a2 : ∀ v ∈ S2, pw p v = p.2 v := fun v hv => by
      have : v ∉ S1 := fun h => Finset.disjoint_left.mp hd h hv
      simp [pw, this]
    have hW : W S1 p.1 * W S2 p.2 = W (S1 ∪ S2) (pw p) := by
      simp only [W, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases v1 : v ∈ S1
      · have v2 : v ∉ S2 := fun h => Finset.disjoint_left.mp hd v1 h
        simp [v1, v2, h2 v v2, a1 v v1]
      · by_cases v2 : v ∈ S2
        · simp [v1, v2, h1 v v1, a2 v v2]
        · simp [v1, v2, h1 v v1, h2 v v2, pw]
    have hC : (∏ e ∈ I1, L.core (p.1 (G.src e)) (p.1 (G.dst e))) *
        (∏ e ∈ I2, L.core (p.2 (G.src e)) (p.2 (G.dst e))) =
        ∏ e ∈ I1 ∪ I2, L.core (pw p (G.src e)) (pw p (G.dst e)) := by
      rw [Finset.prod_union hdI]
      congr 1
      · exact Finset.prod_congr rfl fun e he => by rw [a1 _ (hI1 e he).1, a1 _ (hI1 e he).2]
      · exact Finset.prod_congr rfl fun e he => by rw [a2 _ (hI2 e he).1, a2 _ (hI2 e he).2]
    have hS : slotsVal C G p.1 L1 xs1 * slotsVal C G p.2 L2 xs2 =
        slotsVal C G (pw p) (L1 ++ L2) (xs1 ++ xs2) := by
      rw [slotsVal_append C G _ L1 L2 xs1 xs2 hl,
        slotsVal_congr C G hs1 (fun v hv => (a1 v hv).symm) xs1,
        slotsVal_congr C G hs2 (fun v hv => (a2 v hv).symm) xs2]
    rw [← hW, ← hC, ← hS]
    ring
  unfold blobVal
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun p _ _ => pw p) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro p _ hp p' _ hp' heq
    have hp1 := pinWeight_ne_zero G (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp)))
    have hp2 := pinWeight_ne_zero G (left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hp)))
    have hq1 := pinWeight_ne_zero G (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp')))
    have hq2 := pinWeight_ne_zero G (left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hp')))
    have e1 : p.1 = p'.1 := funext fun v => by
      by_cases v1 : v ∈ S1
      · have := congrFun heq v; simpa [pw, v1] using this
      · rw [hp1 v v1, hq1 v v1]
    have e2 : p.2 = p'.2 := funext fun v => by
      by_cases v2 : v ∈ S2
      · have v1 : v ∉ S1 := fun h => Finset.disjoint_left.mp hd h v2
        have := congrFun heq v; simpa [pw, v1] using this
      · rw [hp2 v v2, hq2 v v2]
    exact Prod.ext e1 e2
  · intro κ _ hκ
    have hpin := pinWeight_ne_zero G (left_ne_zero_of_mul (left_ne_zero_of_mul hκ))
    refine ⟨(pinTo S1 κ, pinTo S2 κ), Finset.mem_univ _, ?_, ?_⟩
    · have hpw : pw (pinTo S1 κ, pinTo S2 κ) = κ := funext fun v => by
        by_cases v1 : v ∈ S1
        · simp [pw, pinTo, v1]
        · by_cases v2 : v ∈ S2
          · simp [pw, pinTo, v1, v2]
          · simp [pw, pinTo, v1, v2, hpin v (by simp [v1, v2])]
      rw [key _ (fun v hv => by simp [pinTo, hv]) (fun v hv => by simp [pinTo, hv]), hpw]
      exact hκ
    · funext v
      by_cases v1 : v ∈ S1
      · simp [pw, pinTo, v1]
      · by_cases v2 : v ∈ S2
        · simp [pw, pinTo, v1, v2]
        · simp [pw, pinTo, v1, v2, hpin v (by simp [v1, v2])]
  · intro p _ hp
    have hp1 := pinWeight_ne_zero G (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp)))
    have hp2 := pinWeight_ne_zero G (left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hp)))
    exact key p hp1 hp2

/-- Reading an appended list below the length of the first part reads the first part. -/
theorem getD_append_lt {α : Type} (l1 l2 : List α) (d : α) {j : ℕ} (h : j < l1.length) :
    (l1 ++ l2).getD j d = l1.getD j d := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h,
    List.getElem_append_left h]

/-- Reading an appended list at or beyond the length of the first part reads the second part at the
    shifted index. -/
theorem getD_append_ge {α : Type} (l1 l2 : List α) (d : α) {j : ℕ} (h : l1.length ≤ j) :
    (l1 ++ l2).getD j d = l2.getD (j - l1.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- **Disjoint blobs side by side.** -/
theorem Realized.juxt {S1 S2 : Finset (Fin 2 ⊕ V)} {I1 I2 : Finset E} {L1 L2 : List (Slot V E C.h)}
    (h1 : Realized C G S1 I1 L1) (h2 : Realized C G S2 I2 L2) (hd : Disjoint S1 S2) :
    Realized C G (S1 ∪ S2) (I1 ∪ I2) (L1 ++ L2) := by
  obtain ⟨hs1, hI1, g1, hg1, c1, hc1, hv1⟩ := h1
  obtain ⟨hs2, hI2, g2, hg2, c2, hc2, hv2⟩ := h2
  refine ⟨fun s hs => ?_, fun e he => ?_, ?_⟩
  · rcases List.mem_append.mp hs with h | h
    · rcases s with ⟨e, _ | _⟩ | φ | i
      · exact Finset.mem_union_left _ (hs1 _ h)
      · exact Finset.mem_union_left _ (hs1 _ h)
      · exact fun ω ω' hω => hs1 _ h ω ω' fun v hv => hω v (Finset.mem_union_left _ hv)
      · exact Finset.mem_union_left _ (hs1 _ h)
    · rcases s with ⟨e, _ | _⟩ | φ | i
      · exact Finset.mem_union_right _ (hs2 _ h)
      · exact Finset.mem_union_right _ (hs2 _ h)
      · exact fun ω ω' hω => hs2 _ h ω ω' fun v hv => hω v (Finset.mem_union_right _ hv)
      · exact Finset.mem_union_right _ (hs2 _ h)
  · rcases Finset.mem_union.mp he with h | h
    · exact ⟨Finset.mem_union_left _ (hI1 e h).1, Finset.mem_union_left _ (hI1 e h).2⟩
    · exact ⟨Finset.mem_union_right _ (hI2 e h).1, Finset.mem_union_right _ (hI2 e h).2⟩
  · refine ⟨_, GList.congr_exp (GList.cast (GList.juxt hg1 hg2) (by simp)) fun j hj => ?_,
      c1 * c2, mul_ne_zero hc1 hc2, fun xs hxs => ?_⟩
    · congr 1
      split_ifs with h
      · rw [getD_append_lt _ _ _ h]
      · rw [getD_append_ge _ _ _ (by omega)]
    · have hx1 : (xs.take L1.length).length = L1.length := by simp at hxs ⊢; omega
      have hx2 : (xs.drop L1.length).length = L2.length := by simp at hxs ⊢; omega
      rw [hv1 _ hx1, hv2 _ hx2]
      rw [show c1 * blobVal C G S1 I1 L1 (xs.take L1.length) * (c2 * blobVal C G S2 I2 L2
          (xs.drop L1.length)) = c1 * c2 * (blobVal C G S1 I1 L1 (xs.take L1.length) *
          blobVal C G S2 I2 L2 (xs.drop L1.length)) by ring]
      rw [blobVal_mul C G hd hs1 hs2 hI1 hI2 _ _ hx1.symm, List.take_append_drop]

/-- The factor of the two free ends of an edge, in either order. -/
theorem sum_pair_legs (κ : Fin 2 ⊕ V → Fin L.order) (e : E) (b : Bool) :
    ∑ z, Slot.val C G (Slot.leg (e, b)) κ z * Slot.val C G (Slot.leg (e, !b)) κ z =
      L.core (κ (G.src e)) (κ (G.dst e)) := by
  cases b
  · simp only [Slot.val, Bool.not_false]
    rw [Finset.sum_eq_single (κ (G.dst e)) (fun z _ hz => by simp [hz]) (by simp)]
    simp
  · simp only [Slot.val, Bool.not_true]
    rw [Finset.sum_eq_single (κ (G.dst e)) (fun z _ hz => by simp [hz]) (by simp)]
    simp

/-- **Closing an edge whose two free ends are adjacent.** -/
theorem Realized.cap_adj {S : Finset (Fin 2 ⊕ V)} {I : Finset E} {X1 X2 : List (Slot V E C.h)}
    {e : E} {b : Bool} (hR : Realized C G S I (X1 ++ [Slot.leg (e, b), Slot.leg (e, !b)] ++ X2))
    (he : e ∉ I) : Realized C G S (insert e I) (X1 ++ X2) := by
  obtain ⟨hs, hI, g, hg, c, hc, hv⟩ := hR
  have hsrc : G.src e ∈ S ∧ G.dst e ∈ S := by
    have h1 := hs (Slot.leg (e, b)) (by simp)
    have h2 := hs (Slot.leg (e, !b)) (by simp)
    cases b
    · exact ⟨h2, h1⟩
    · exact ⟨h1, h2⟩
  refine ⟨fun s h => hs s (by simp at h ⊢; (first | (clear * -; tauto) | tauto)), fun e' he' => ?_, ?_⟩
  · rcases Finset.mem_insert.mp he' with rfl | h
    · exact hsrc
    · exact hI e' h
  have hp := L.toPeriodicLift.two_le_period
  have hc0 := GList.contract0 (m := X1.length) (k := X2.length) (GList.cast hg (by simp; omega)) (by
    rw [getD_append_lt _ _ _ (by simp), getD_append_ge _ _ _ (by simp),
      getD_append_lt _ _ _ (by simp), getD_append_ge _ _ _ (by simp)]
    simp only [Nat.sub_self, List.getD_cons_zero, show X1.length + 1 - X1.length = 1 by omega,
      List.getD_cons_succ]
    have e1 : L.period - 1 + 1 = L.period := by omega
    have e2 : 1 + (L.period - 1) = L.period := by omega
    cases b <;> simp only [Slot.exp, Bool.not_false, Bool.not_true, e1, e2, Nat.mod_self])
  refine ⟨_, GList.congr_exp (GList.cast hc0 (by simp)) fun j hj => ?_, c * L.rowSize,
    mul_ne_zero hc (by exact_mod_cast L.rowSize_pos.ne'), fun xs hxs => ?_⟩
  · congr 1
    have l1 : (X1 ++ [Slot.leg (e, b), Slot.leg (e, !b)]).length = X1.length + 2 := by simp
    split_ifs with h
    · rw [getD_append_lt _ _ _ (by rw [l1]; omega), getD_append_lt _ _ _ h, getD_append_lt _ _ _ h]
    · rw [getD_append_ge _ _ _ (by rw [l1]; omega), getD_append_ge X1 X2 _ (show X1.length ≤ j by omega),
        l1, show j + 2 - (X1.length + 2) = j - X1.length by omega]
  · set xs1 := xs.take X1.length
    set xs2 := xs.drop X1.length
    have h1 : xs1.length = X1.length := by simp [xs1] at hxs ⊢; omega
    have e1 : ∀ z, xs1 ++ z :: z :: xs2 = xs1 ++ [z, z] ++ xs2 := by
      intro z; simp
    simp only [e1]
    rw [Finset.mul_sum]
    simp only [fun z => hv (xs1 ++ [z, z] ++ xs2) (by simp [h1, xs2]; simp at hxs; omega)]
    simp only [blobVal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.prod_insert he]
    have hsplit : ∀ z, slotsVal C G κ (X1 ++ [Slot.leg (e, b), Slot.leg (e, !b)] ++ X2)
        (xs1 ++ [z, z] ++ xs2) = slotsVal C G κ X1 xs1 *
          (Slot.val C G (Slot.leg (e, b)) κ z * Slot.val C G (Slot.leg (e, !b)) κ z) *
          slotsVal C G κ X2 xs2 := by
      intro z
      rw [slotsVal_append C G κ _ X2 _ xs2 (by simp [h1]),
        slotsVal_append C G κ X1 _ xs1 _ h1.symm]
      simp [slotsVal]
    simp only [hsplit]
    have hx : xs = xs1 ++ xs2 := (List.take_append_drop _ _).symm
    conv_rhs => rw [hx]
    rw [slotsVal_append C G κ X1 X2 xs1 xs2 h1.symm]
    set A := (∏ v, if v ∈ S then vtxWeight G v (κ v) else if κ v = c0 L then (1 : ℂ) else 0) *
      ∏ e ∈ I, L.core (κ (G.src e)) (κ (G.dst e))
    have hA : (∏ v, if v ∈ S then vtxWeight G v (κ v) else if κ v = c0 L then (1 : ℂ) else 0) *
        (L.core (κ (G.src e)) (κ (G.dst e)) * ∏ e ∈ I, L.core (κ (G.src e)) (κ (G.dst e))) =
        A * L.core (κ (G.src e)) (κ (G.dst e)) := by simp only [A]; ring
    rw [hA, ← sum_pair_legs C G κ e b, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring

/-- The value of a layout of tag slots is the tag indicator of the tags read from the outer
    classes. -/
theorem slotsVal_tags (κ : Fin 2 ⊕ V → Fin L.order) (φs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h))
    (d : (Fin 2 ⊕ V → Fin C.h) → Fin C.h) (T : List (Fin L.order)) (h : T.length = φs.length) :
    slotsVal C G κ (φs.map Slot.tag) T =
      tagInd C T (fun i => (φs.getD i d) (fun v => outer C (κ v))) := by
  induction φs generalizing T with
  | nil =>
    have : T = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst this; rfl
  | cons φ φs ih =>
    rcases T with _ | ⟨t, T⟩
    · simp at h
    · simp only [List.map_cons, slotsVal, tagInd, Slot.val]
      rw [ih T (by simpa using h)]
      simp

/-- The translation of a reader by the closing of an edge. -/
def translate (e : E) (φ : (Fin 2 ⊕ V → Fin C.h) → Fin C.h) : (Fin 2 ⊕ V → Fin C.h) → Fin C.h :=
  fun ω => C.mul (ω (G.dst e)) (ω (G.src e)) (φ ω)

/-- Reading a threefold concatenation in the first part reads the first part. -/
theorem getD3_lt {α : Type} (A B C' : List α) (d : α) {i : ℕ} (h : i < A.length) :
    (A ++ B ++ C').getD i d = A.getD i d := by
  rw [getD_append_lt _ _ _ (by simp; omega), getD_append_lt _ _ _ h]

/-- Reading a threefold concatenation in the middle part reads the middle part. -/
theorem getD3_mid {α : Type} (A B C' : List α) (d : α) {i : ℕ} (h1 : A.length ≤ i)
    (h2 : i < A.length + B.length) : (A ++ B ++ C').getD i d = B.getD (i - A.length) d := by
  rw [getD_append_lt _ _ _ (by simp; omega), getD_append_ge _ _ _ h1]

/-- Reading a threefold concatenation in the last part reads the last part. -/
theorem getD3_ge {α : Type} (A B C' : List α) (d : α) {i : ℕ} (h : A.length + B.length ≤ i) :
    (A ++ B ++ C').getD i d = C'.getD (i - A.length - B.length) d := by
  rw [getD_append_ge _ _ _ (by simp; omega)]
  simp only [List.length_append]
  congr 1
  omega

/-- **Closing an edge across a block of readers** (source end first): every
reader of the block is translated, and two readers of the source and the
target of the edge appear. -/
theorem Realized.capLoop (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    {S : Finset (Fin 2 ⊕ V)} {I : Finset E} {pre post : List (Slot V E C.h)}
    {φs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h)} {e : E}
    (hR : Realized C G S I (pre ++ [Slot.leg (e, true)] ++ φs.map Slot.tag ++ [Slot.leg (e, false)] ++ post))
    (he : e ∉ I) :
    Realized C G S (insert e I) (pre ++ (φs.map (translate C G e)).map Slot.tag ++
      [Slot.tag (fun ω => ω (G.src e)), Slot.tag (fun ω => ω (G.dst e))] ++ post) := by
  obtain ⟨hs, hI, g, hg, c, hc, hv⟩ := hR
  have hsrc : G.src e ∈ S := hs (Slot.leg (e, true)) (by simp)
  have hdst : G.dst e ∈ S := hs (Slot.leg (e, false)) (by simp)
  set n1 := pre.length
  set k := φs.length
  set n2 := post.length
  set lay := pre ++ [Slot.leg (e, true)] ++ φs.map Slot.tag ++ [Slot.leg (e, false)] ++ post
  have hlen : lay.length = n1 + 1 + k + 1 + n2 := by simp [lay, n1, k, n2]; omega
  have hp := L.toPeriodicLift.two_le_period
  -- the slots at the special positions
  have gy : lay.getD n1 (Slot.term 0) = Slot.leg (e, true) := by
    simp only [lay, List.append_assoc]
    rw [getD_append_ge _ _ _ le_rfl, Nat.sub_self]; rfl
  have gt : ∀ i < k, lay.getD (n1 + 1 + i) (Slot.term 0) = Slot.tag (φs.getD i (fun ω => ω (G.src e))) := by
    intro i hi
    simp only [lay, List.append_assoc]
    rw [getD_append_ge _ _ _ (by omega), show n1 + 1 + i - pre.length = 1 + i by simp [n1]; omega]
    rw [getD_append_ge _ _ _ (by simp), getD_append_lt _ _ _ (by simp; omega)]
    simp only [List.length_singleton, show 1 + i - 1 = i by omega]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
    simp
  have gb : lay.getD (n1 + 1 + k) (Slot.term 0) = Slot.leg (e, false) := by
    simp only [lay, List.append_assoc]
    rw [getD_append_ge _ _ _ (by omega), show n1 + 1 + k - pre.length = 1 + k by simp [n1]; omega]
    rw [getD_append_ge _ _ _ (by simp), getD_append_ge _ _ _ (by simp; omega)]
    simp [k]
  set W : (Fin 2 ⊕ V → Fin L.order) → ℂ := fun κ =>
    (∏ v, if v ∈ S then vtxWeight G v (κ v) else if κ v = c0 L then 1 else 0) *
      ∏ e ∈ I, L.core (κ (G.src e)) (κ (G.dst e))
  set d0 : (Fin 2 ⊕ V → Fin C.h) → Fin C.h := fun ω => ω (G.src e)
  obtain ⟨g', hg', hv'⟩ := Coupon.capLoop C hdiag hO (K := Fin 2 ⊕ V → Fin L.order)
    (n1 := n1) (k := k) (n2 := n2) (GList.cast hg hlen)
    (by rw [gy]; rfl) (fun i hi => by rw [gt i hi]; rfl)
    (by rw [gb]; rfl)
    (fun κ p q => c * W κ * slotsVal C G κ pre p * slotsVal C G κ post q)
    (fun κ => κ (G.src e)) (fun κ => κ (G.dst e))
    (fun κ i => (φs.getD i d0) (fun v => outer C (κ v)))
    (fun p T yb q y hp hT hq => by
      rw [hv _ (by simp [lay, hp, hT, hq]; omega), blobVal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ => ?_
      have hsplit : slotsVal C G κ lay (p ++ [y] ++ T ++ [yb] ++ q) =
          slotsVal C G κ pre p * L.core (κ (G.src e)) y *
            tagInd C T (fun i => (φs.getD i d0) (fun v => outer C (κ v))) *
            (if yb = κ (G.dst e) then 1 else 0) * slotsVal C G κ post q := by
        simp only [lay, List.append_assoc]
        rw [slotsVal_append C G κ pre _ p _ (by simp [n1, hp]),
          slotsVal_append C G κ [Slot.leg (e, true)] _ [y] _ rfl,
          slotsVal_append C G κ (φs.map Slot.tag) _ T _ (by simp [k, hT]),
          slotsVal_append C G κ [Slot.leg (e, false)] _ [yb] _ rfl,
          slotsVal_tags C G κ φs d0 T (by simp [k, hT])]
        simp only [slotsVal, Slot.val, mul_one]
        ring
      rw [hsplit]
      simp only [W]
      ring)
  set newLay := pre ++ (φs.map (translate C G e)).map Slot.tag ++
      [Slot.tag (fun ω => ω (G.src e)), Slot.tag (fun ω => ω (G.dst e))] ++ post
  have hnl : newLay.length = n1 + (k + 1) + (n2 + 1) := by simp [newLay, n1, k, n2]; omega
  have hregroup : newLay = pre ++ ((φs.map (translate C G e) ++ [d0]).map Slot.tag) ++
      ([Slot.tag (fun ω => ω (G.dst e))] ++ post) := by simp [newLay, d0]
  refine ⟨fun s hs' => ?_, fun e' he' => ?_, ?_⟩
  · simp only [newLay, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hs'
    rcases hs' with ((h | ⟨φ', ⟨φ, hφ, rfl⟩, rfl⟩) | (rfl | rfl)) | h
    · exact hs s (by simp [lay, h])
    · intro ω ω' hω
      have hφs : Slot.Supp C G S (Slot.tag φ) := hs _ (by
        simp only [lay, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨φ, hφ, rfl⟩)))
      simp only [translate]
      rw [hω _ hsrc, hω _ hdst, hφs ω ω' hω]
    · exact fun ω ω' hω => hω _ hsrc
    · exact fun ω ω' hω => hω _ hdst
    · exact hs s (by simp [lay, h])
  · rcases Finset.mem_insert.mp he' with rfl | h
    · exact ⟨hsrc, hdst⟩
    · exact hI e' h
  refine ⟨g', GList.congr_exp (GList.cast hg' hnl.symm) fun i hi => ?_,
    c * passageConst C ^ (k + 1) * L.rowSize, ?_, fun xs hxs => ?_⟩
  · congr 1
    set M : List (Slot V E C.h) := (φs.map (translate C G e)).map Slot.tag ++
      [Slot.tag (fun ω => ω (G.src e)), Slot.tag (fun ω => ω (G.dst e))]
    have hML : M.length = k + 2 := by simp [M, k]
    have hnew : newLay = pre ++ M ++ post := by simp [newLay, M]
    have hlay2 : lay = pre ++ ([Slot.leg (e, true)] ++ φs.map Slot.tag ++ [Slot.leg (e, false)]) ++ post := by
      simp [lay]
    have hL2 : ([Slot.leg (e, true)] ++ φs.map Slot.tag ++ [Slot.leg (e, false)]).length = k + 2 := by
      simp [k]
    rw [hnew, hlay2]
    have hpl : pre.length = n1 := rfl
    split_ifs with h1 h2
    · rw [getD3_lt _ _ _ _ (by omega), getD3_lt _ _ _ _ (by omega)]
    · rw [getD3_mid _ _ _ _ (by omega) (by rw [hML]; omega)]
      have hj : i - pre.length < M.length := by rw [hML]; omega
      rw [List.getD_eq_getElem _ _ hj]
      have hm := List.getElem_mem hj
      simp only [M, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨_, _, h⟩ | h | h <;> first | (rw [h]; rfl) | (rw [← h]; rfl)
    · rw [getD3_ge _ _ _ _ (by rw [hL2]; omega), getD3_ge _ _ _ _ (by rw [hML]; omega), hL2, hML]
  · exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ (passageConst_ne_zero C)))
      (by exact_mod_cast L.rowSize_pos.ne')
  · have hxl : xs.length = n1 + (k + 1) + (n2 + 1) := by rw [hxs, hnl]
    set p := xs.take n1
    set T := (xs.drop n1).take (k + 1)
    set q' := xs.drop (n1 + (k + 1))
    have hpl : p.length = n1 := by simp [p]; omega
    have hTl : T.length = k + 1 := by simp [T]; omega
    have hql : q'.length = n2 + 1 := by simp [q']; omega
    have hxs' : xs = p ++ T ++ q' := by
      simp only [p, T, q', List.append_assoc]
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
    obtain ⟨r, rest, hq⟩ : ∃ r rest, q' = r :: rest := by
      rcases q' with _ | ⟨r, rest⟩
      · simp at hql
      · exact ⟨r, rest, rfl⟩
    rw [hxs', hv' p T q' hpl hTl hql, blobVal, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.prod_insert he, hregroup,
      slotsVal_append C G κ _ _ _ _ (by simp [hpl, hTl, n1, k]),
      slotsVal_append C G κ _ _ _ _ (by simp [hpl, n1]),
      slotsVal_tags C G κ _ d0 T (by simp [hTl, k]), hq]
    simp only [List.singleton_append, slotsVal, Slot.val, List.getD_cons_zero, List.drop_succ_cons,
      List.drop_zero]
    rw [tagInd_congr C T
      (f := fun i => ((φs.map (translate C G e) ++ [d0]).getD i d0) (fun v => outer C (κ v)))
      (g := fun i => if i < k then C.mul (outer C (κ (G.dst e)))
        (outer C (κ (G.src e))) ((φs.getD i d0) (fun v => outer C (κ v))) else outer C (κ (G.src e)))
      (fun i hi => by
        by_cases hik : i < k
        · rw [iteT hik, getD_append_lt _ _ _ (by simp [k] at hik ⊢; omega)]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
            List.getD_eq_getElem _ _ (by omega)]
          rfl
        · have : i = k := by omega
          subst this
          rw [iteF (lt_irrefl _), getD_append_ge _ _ _ (by simp [k])]
          simp [k, d0])]
    simp only [W]
    ring

/-- The value of a layout is invariant under reversing the layout and the list. -/
theorem slotsVal_reverse (κ : Fin 2 ⊕ V → Fin L.order) (lay : List (Slot V E C.h))
    (xs : List (Fin L.order)) (h : lay.length = xs.length) :
    slotsVal C G κ lay.reverse xs.reverse = slotsVal C G κ lay xs := by
  induction lay generalizing xs with
  | nil => simp [slotsVal]
  | cons s lay ih =>
    rcases xs with _ | ⟨x, xs⟩
    · simp at h
    · rw [List.reverse_cons, List.reverse_cons,
        slotsVal_append C G κ _ _ _ _ (by simpa using h), ih xs (by simpa using h)]
      simp only [slotsVal, mul_one]
      ring

/-- **A realized blob read in the reverse order** (the mirror image). -/
theorem Realized.reverse {S : Finset (Fin 2 ⊕ V)} {I : Finset E} {lay : List (Slot V E C.h)}
    (hR : Realized C G S I lay) : Realized C G S I lay.reverse := by
  obtain ⟨hs, hI, g, hg, c, hc, hv⟩ := hR
  refine ⟨fun s h => hs s (List.mem_reverse.mp h), hI, _,
    GList.congr_exp (GList.cast (GList.reverse hg) List.length_reverse.symm) fun j hj => ?_,
    c, hc, fun xs hxs => ?_⟩
  · congr 1
    simp only [List.length_reverse] at hj
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_reverse]
  · have hl : xs.reverse.length = lay.length := by simpa using hxs
    rw [hv _ hl, blobVal, blobVal]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun κ _ => ?_
    have hxl : xs.length = lay.length := by simpa using hxs
    have := slotsVal_reverse C G κ lay xs.reverse (by simp [hxl])
    rw [List.reverse_reverse] at this
    rw [← this]

/-- **Closing an edge across a block of readers** (target end first). -/
theorem Realized.cap_loop_rev (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    {S : Finset (Fin 2 ⊕ V)} {I : Finset E} {pre post : List (Slot V E C.h)}
    {φs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h)} {e : E}
    (hR : Realized C G S I (pre ++ [Slot.leg (e, false)] ++ φs.map Slot.tag ++ [Slot.leg (e, true)] ++ post))
    (he : e ∉ I) :
    Realized C G S (insert e I) (pre ++
      [Slot.tag (fun ω => ω (G.dst e)), Slot.tag (fun ω => ω (G.src e))] ++
      (φs.map (translate C G e)).map Slot.tag ++ post) := by
  have h1 := hR.reverse
  have e1 : (pre ++ [Slot.leg (e, false)] ++ φs.map Slot.tag ++ [Slot.leg (e, true)] ++ post).reverse =
      post.reverse ++ [Slot.leg (e, true)] ++ φs.reverse.map Slot.tag ++ [Slot.leg (e, false)] ++
        pre.reverse := by simp
  rw [e1] at h1
  have h2 := (h1.capLoop C G hdiag hO he).reverse
  have e2 : (post.reverse ++ (φs.reverse.map (translate C G e)).map Slot.tag ++
      [Slot.tag (fun ω => ω (G.src e)), Slot.tag (fun ω => ω (G.dst e))] ++ pre.reverse).reverse =
      pre ++ [Slot.tag (fun ω => ω (G.dst e)), Slot.tag (fun ω => ω (G.src e))] ++
        (φs.map (translate C G e)).map Slot.tag ++ post := by simp
  rwa [e2] at h2

end SymPlGH.Hardness.Ordinary.Coupon
