module

public import SymPlGH.Hardness.Ordinary.Coupon.Blob

/-!
# The vertex stars

Lemma 38.3 (the gadget graph of the selected pump read
at its vertices) and C2(a) (the outer reader at a vertex).

A vertex `v` of the gadget graph is realized as a star: the vertex as a mark,
an edge `S` to a free end at every incidence where `v` is the source, an
identity path `S S̄` to a free end at every incidence where `v` is the target
(its value is a nonzero multiple of `[V = y]`, by the Hadamard rows of the
core), and an `O`-leg (outer reader) wherever a reader is wanted
(`starVal`, `starG_mem`, `starVal_eq`). An inner vertex is then summed with its
moment, a terminal stays a mark (`vertex_realized`, `terminal_realized`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH PlanarHom
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

namespace GList

/-- The value of the identity path `S S̄`. -/
def idPathConst (L : OrdLift P) : ℂ := (L.rowSize : ℂ) * L.order

/-- **The identity path** `S S̄`: a nonzero multiple of the identity, with
exponents `1` and `period - 1`. -/
theorem id_path :
    (fun l : List (Fin L.order) => idPathConst L *
        (if l.getD 0 (c0 L) = l.getD 1 (c0 L) then 1 else 0)) ∈
      GList P L 2 (fun j => if j = 0 then 1 else L.period - 1) := by
  have s1 := juxt (edge (P := P) (L := L)) (conjEdge (P := P) (L := L))
  have hp := L.toPeriodicLift.two_le_period
  have s2 := contract0 (m := 1) (k := 1) s1 (by
    simp only [show (1 : ℕ) < 2 by omega, show ¬ (1 + 1 < 2) by omega, ↓reduceIte]
    rw [show 1 + (L.period - 1) = L.period by omega, Nat.mod_self])
  refine congr_exp (congr s2 fun l hl => ?_) fun j hj => ?_
  · match l, hl with
    | [a, b], _ =>
      simp only [bin, List.take, List.drop, List.cons_append, List.nil_append, List.getD_cons_zero,
        List.getD_cons_succ, idPathConst]
      have hh := L.hadamard
      have e := congrFun (congrFun hh a) b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at e
      have e' : ∑ z, L.core a z * conj (L.core z b) =
          if a = b then (L.order : ℂ) else 0 := by
        rw [show (∑ z, L.core a z * conj (L.core z b)) = ∑ z, L.core a z * star (L.core b z) from
          Finset.sum_congr rfl fun z _ => by rw [core_symm z b]; rfl, e]
        split_ifs <;> simp
      rw [e']
      split_ifs <;> ring
  · interval_cases j <;> simp

end GList

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)

/-- The pendant of a star at the vertex colour `V0` and the free colour `y`. -/
def pendVal (s : Slot V E C.h) (V0 y : Fin L.order) : ℂ :=
  match s with
  | Slot.leg (_, true) => L.core V0 y
  | Slot.leg (_, false) => GList.idPathConst L * (if V0 = y then 1 else 0)
  | Slot.tag _ => GList.oIndF C V0 y
  | Slot.term _ => 1

/-- The exponent a pendant adds at the vertex. -/
def Slot.centerExp : Slot V E C.h → ℕ
  | Slot.leg _ => 1
  | _ => 0

/-- The star value: the vertex colour first, then the free colours. -/
def starVal : List (Slot V E C.h) → Fin L.order → List (Fin L.order) → ℂ
  | s :: ss, V0, y :: ys => pendVal C s V0 y * starVal ss V0 ys
  | _, _, _ => 1

/-- With an approximable O-indicator, every non-terminal slot gives a graded pendant binary. -/
theorem pend_mem (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    (s : Slot V E C.h) (hs : ∀ i, s ≠ Slot.term i) :
    (fun l : List (Fin L.order) => pendVal C s (l.getD 0 (c0 L)) (l.getD 1 (c0 L))) ∈
      GList P L 2 (fun j => if j = 0 then Slot.centerExp C s else Slot.exp C L s) := by
  rcases s with ⟨e, _ | _⟩ | φ | i
  · refine GList.congr_exp (GList.congr GList.id_path fun l _ => by simp [pendVal]) fun j hj => ?_
    interval_cases j <;> simp [Slot.centerExp, Slot.exp]
  · refine GList.congr_exp (GList.congr (GList.edge (P := P) (L := L)) fun l _ => by
      simp [pendVal, GList.bin]) fun j hj => ?_
    interval_cases j <;> simp [Slot.centerExp, Slot.exp]
  · refine GList.congr_exp (GList.congr (GList.even_bin hO) fun l _ => by
      simp [pendVal, GList.bin]) fun j hj => ?_
    interval_cases j <;> simp [Slot.centerExp, Slot.exp]
  · exact absurd rfl (hs i)

/-- **The star of a vertex** on the word `[V] ++ items`. -/
theorem starG_mem (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    (items : List (Slot V E C.h)) (h : ∀ s ∈ items, ∀ i, s ≠ Slot.term i) :
    (fun l : List (Fin L.order) => starVal C items (l.getD 0 (c0 L)) (l.drop 1)) ∈
      GList P L (items.length + 1) (fun j => if j = 0 then (items.map (Slot.centerExp C)).sum
        else Slot.exp C L (items.getD (j - 1) (Slot.term 0))) := by
  induction items with
  | nil =>
    have h1 : (fun _ : List (Fin L.order) => (1 : ℂ)) ∈ GList P L 1 (fun _ => 0) :=
      GList.of_actual (ex := fun _ => 0) (gradedActual_one 1)
    refine GList.congr_exp (GList.congr h1 fun l _ => ?_) fun j hj => ?_
    · rfl
    · have : j = 0 := by simpa using hj
      subst this; rfl
  | cons s ss ih =>
    have ih' := ih (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
    obtain ⟨g', hg', hv'⟩ := GList.insertAfter (m := 0) (k := ss.length)
      (GList.cast ih' (Nat.add_comm _ _)) (pend_mem C hO s (h s List.mem_cons_self))
    refine GList.congr_exp (GList.congr (GList.cast hg' (by simp only [List.length_cons]; omega))
      fun l hl => ?_) fun j hj => ?_
    · rcases l with _ | ⟨V0, _ | ⟨y, ys⟩⟩
      · simp at hl
      · simp at hl
      · have hv := hv' [] ys V0 y rfl (by simpa using hl)
        simp only [List.nil_append, List.cons_append] at hv
        rw [hv]
        simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, starVal,
          List.getD_cons_succ]
        ring
    · congr 1
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [lt_irrefl, ↓reduceIte, List.map_cons, List.sum_cons]
        ring
      · by_cases hj1 : j = 1
        · subst hj1
          simp
        · have e1 : ¬ j < 0 := by omega
          have e2 : j ≠ 0 := by omega
          simp only [e1, e2, hj1, ↓reduceIte]
          rw [show j - 1 = (j - 1 - 1) + 1 by omega]
          rfl

/-- An item of the star of `v`: a free end of an edge at `v`, or a reader of `v`. -/
def StarItem (v : Fin 2 ⊕ V) (s : Slot V E C.h) : Prop :=
  (∃ e, s = Slot.leg (e, true) ∧ G.src e = v) ∨ (∃ e, s = Slot.leg (e, false) ∧ G.dst e = v) ∨
    s = Slot.tag (fun ω => ω v)

/-- The number of target ends among the items. -/
def dstCount : List (Slot V E C.h) → ℕ
  | Slot.leg (_, false) :: ss => dstCount ss + 1
  | _ :: ss => dstCount ss
  | [] => 0

/-- The colouring with `v ↦ c` and the fixed class elsewhere. -/
def single (v : Fin 2 ⊕ V) (c : Fin L.order) : Fin 2 ⊕ V → Fin L.order :=
  Function.update (fun _ => c0 L) v c

/-- The value of a star is a power of the identity-path constant times the value of its items at
    the single colouring. -/
theorem starVal_eq (v : Fin 2 ⊕ V) (items : List (Slot V E C.h)) (h : ∀ s ∈ items, StarItem C G v s)
    (c : Fin L.order) (xs : List (Fin L.order)) (hl : xs.length = items.length) :
    starVal C items c xs = GList.idPathConst L ^ dstCount C items * slotsVal C G (single v c) items xs := by
  induction items generalizing xs with
  | nil => simp [starVal, slotsVal, dstCount]
  | cons s ss ih =>
    rcases xs with _ | ⟨x, xs⟩
    · simp at hl
    · have ih' := ih (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) xs (by simpa using hl)
      simp only [starVal, slotsVal, ih']
      rcases h s List.mem_cons_self with ⟨e, rfl, he⟩ | ⟨e, rfl, he⟩ | rfl
      · simp only [pendVal, Slot.val, dstCount, he, single, Function.update_self]
        ring
      · simp only [pendVal, Slot.val, dstCount, he, single, Function.update_self, pow_succ]
        by_cases hx : c = x
        · subst hx; simp; ring
        · simp [hx, Ne.symm hx]
      · simp only [pendVal, Slot.val, dstCount, single, Function.update_self, GList.oIndF]
        by_cases hx : outer C c = outer C x
        · simp [hx]
        · simp [hx, Ne.symm hx]

/-- Summing over labellings that are free at `v` and fixed elsewhere reduces to a sum over the
    label at `v`. -/
theorem sum_single (v : Fin 2 ⊕ V) (f : Fin L.order → ℂ) (F : (Fin 2 ⊕ V → Fin L.order) → ℂ) :
    ∑ κ : Fin 2 ⊕ V → Fin L.order,
        (∏ u, if u ∈ ({v} : Finset (Fin 2 ⊕ V)) then f (κ u) else if κ u = c0 L then (1 : ℂ) else 0) * F κ =
      ∑ c, f c * F (single v c) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun κ => κ v)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (single v c)]
  · have : ∀ u, u ≠ v → single v c u = c0 L := fun u hu => by simp [single, hu]
    rw [Finset.prod_eq_single v (fun u _ hu => by simp [hu, this u hu]) (by simp)]
    simp [single]
  · intro κ hκ hne
    obtain ⟨u, hu⟩ : ∃ u, κ u ≠ single v c u := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    have hκv : κ v = c := (Finset.mem_filter.mp hκ).2
    have huv : u ≠ v := fun h => hu (by subst h; simp [single, hκv])
    rw [Finset.prod_eq_zero (Finset.mem_univ u) (by simp [huv, show κ u ≠ c0 L by
      intro h; apply hu; simp [single, huv, h]]), zero_mul]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [single]⟩) h

/-- Star items are not terminal slots. -/
theorem items_noTerm {v : Fin 2 ⊕ V} {items : List (Slot V E C.h)} (h : ∀ s ∈ items, StarItem C G v s) :
    ∀ s ∈ items, ∀ i, s ≠ Slot.term i := by
  intro s hs i heq
  rcases h s hs with ⟨e, h1, _⟩ | ⟨e, h1, _⟩ | h1 <;> rw [heq] at h1 <;> cases h1

/-- Star items of `v` are supported on `{v}`. -/
theorem items_supp {v : Fin 2 ⊕ V} {items : List (Slot V E C.h)} (h : ∀ s ∈ items, StarItem C G v s) :
    ∀ s ∈ items, Slot.Supp C G {v} s := by
  intro s hs
  rcases h s hs with ⟨e, rfl, he⟩ | ⟨e, rfl, he⟩ | rfl
  · simp [Slot.Supp, he]
  · simp [Slot.Supp, he]
  · intro ω ω' hω; exact hω v (by simp)

/-- The identity-path constant is nonzero. -/
theorem idPathConst_ne_zero : GList.idPathConst L ≠ 0 := by
  unfold GList.idPathConst
  exact mul_ne_zero (by exact_mod_cast L.rowSize_pos.ne') (by exact_mod_cast L.order_pos.ne')

/-- **An inner vertex as a blob.** -/
theorem vertex_realized (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    (w : V) (items : List (Slot V E C.h)) (h : ∀ s ∈ items, StarItem C G (.inr w) s)
    (hdeg : (items.map (Slot.centerExp C)).sum = G.degree (.inr w)) :
    Realized C G {.inr w} ∅ items := by
  refine ⟨items_supp C G h, by simp, ?_⟩
  have st := starG_mem C hO items (items_noTerm C G h)
  have h1 : (fun _ : List (Fin L.order) => (1 : ℂ)) ∈ GList P L 1 (fun _ => 0) :=
    GList.of_actual (ex := fun _ => 0) (gradedActual_one 1)
  have s2 := GList.rotateBy (GList.juxt st h1) (j := 1) (by omega)
  have s3 := GList.cap (GList.cast s2 (show items.length + 1 + 1 = 2 + items.length by omega))
  refine ⟨_, GList.congr_exp s3 fun j hj => ?_, GList.idPathConst L ^ dstCount C items,
    pow_ne_zero _ (idPathConst_ne_zero), fun xs hxs => ?_⟩
  · congr 1
    set n := items.length
    rw [show j + 2 + (n + 1 + 1) - 1 = (j + 1) + (n + 1 + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show j + 1 < n + 1 + 1 by omega)]
    simp only [show j + 1 < n + 1 by omega, ↓reduceIte, show j + 1 ≠ 0 by omega,
      show j + 1 - 1 = j by omega]
  · set n := items.length
    have m0 : (0 + (n + 1 + 1) - 1) % (n + 1 + 1) = n + 1 := by
      rw [show 0 + (n + 1 + 1) - 1 = n + 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have m1 : (1 + (n + 1 + 1) - 1) % (n + 1 + 1) = 0 := by
      rw [show 1 + (n + 1 + 1) - 1 = 0 + (n + 1 + 1) by omega, Nat.add_mod_right, Nat.zero_mod]
    simp only [m0, m1, lt_irrefl, ↓reduceIte, show (0 : ℕ) < n + 1 by omega, hdeg]
    have e : ∀ z : Fin L.order, List.take (n + 1) ((z :: z :: xs).rotate 1) = z :: xs := by
      intro z
      rw [List.rotate_cons_succ, List.rotate_zero, List.take_append_of_le_length (by simp [hxs])]
      exact List.take_of_length_le (by simp [hxs])
    simp only [e, List.getD_cons_zero, List.drop_one, List.tail_cons, mul_one, zero_add]
    unfold blobVal
    simp only [Finset.prod_empty, mul_one]
    have hw : ∀ κ : Fin 2 ⊕ V → Fin L.order,
        (∏ u, if u ∈ ({.inr w} : Finset (Fin 2 ⊕ V)) then vtxWeight G u (κ u)
          else if κ u = c0 L then (1 : ℂ) else 0) =
        ∏ u, if u ∈ ({.inr w} : Finset (Fin 2 ⊕ V)) then vtxWeight G (.inr w) (κ u)
          else if κ u = c0 L then (1 : ℂ) else 0 := fun κ =>
      Finset.prod_congr rfl fun u _ => by
        by_cases hu : u = .inr w
        · subst hu; rfl
        · simp [hu]
    simp only [hw]
    rw [sum_single, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [starVal_eq C G (.inr w) items h c xs hxs]
    simp only [vtxWeight]
    ring

/-- **A terminal as a blob**: the star of the terminal with the vertex colour
kept as the terminal mark. -/
theorem terminal_realized (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    (i : Fin 2) (items : List (Slot V E C.h)) (h : ∀ s ∈ items, StarItem C G (.inl i) s)
    (hdeg : (items.map (Slot.centerExp C)).sum = G.degree (.inl i))
    (hper : G.degree (.inl i) = L.period) :
    Realized C G {.inl i} ∅ (Slot.term i :: items) := by
  refine ⟨?_, by simp, ?_⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · simp [Slot.Supp]
    · exact items_supp C G h s hs
  have st := starG_mem C hO items (items_noTerm C G h)
  refine ⟨_, GList.congr_exp (GList.cast st (by simp)) fun j hj => ?_, GList.idPathConst L ^ dstCount C items,
    pow_ne_zero _ (idPathConst_ne_zero), fun xs hxs => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [hdeg, hper, Slot.exp]
    · simp only [show j ≠ 0 by omega, ↓reduceIte]
      rw [show j = (j - 1) + 1 by omega, List.getD_cons_succ]
      rfl
  · rcases xs with _ | ⟨x, xs⟩
    · simp at hxs
    · simp only [List.length_cons, add_left_inj] at hxs
      simp only [List.getD_cons_zero, List.drop_one, List.tail_cons]
      unfold blobVal
      simp only [Finset.prod_empty, mul_one, slotsVal, Slot.val]
      have hw : ∀ κ : Fin 2 ⊕ V → Fin L.order,
          (∏ u, if u ∈ ({.inl i} : Finset (Fin 2 ⊕ V)) then vtxWeight G u (κ u)
            else if κ u = c0 L then (1 : ℂ) else 0) =
          ∏ u, if u ∈ ({.inl i} : Finset (Fin 2 ⊕ V)) then (fun _ => (1 : ℂ)) (κ u)
            else if κ u = c0 L then (1 : ℂ) else 0 := fun κ =>
        Finset.prod_congr rfl fun u _ => by
          by_cases hu : u = .inl i
          · subst hu; rfl
          · simp [hu]
      simp only [hw]
      have key := sum_single (L := L) (.inl i) (fun _ => (1 : ℂ))
        (fun κ => (if x = κ (.inl i) then (1 : ℂ) else 0) * slotsVal C G κ items xs)
      rw [key, starVal_eq C G (.inl i) items h x xs hxs]
      rw [Finset.sum_eq_single x (fun c _ hc => by simp [single, Ne.symm hc]) (by simp)]
      simp [single]


end SymPlGH.Hardness.Ordinary.Coupon
