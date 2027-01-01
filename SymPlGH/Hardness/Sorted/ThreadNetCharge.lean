module

public import SymPlGH.Hardness.Sorted.ThreadNetValue

/-!
# Thread: the charges of the threaded gadget

Lemma 29.3 and Theorem 29.2. With charge `+1` on the
`K`-edges of sign `+`, `-1` on those of sign `-` (the reflected conjugate,
one edge for the bundle), both oriented from the row to the column, and
charge `0` on the ties, the net charge of a row is the signed number of
its `K`-edges (`rowCharge`), that of a part minus its signed degree
(`Part.charge`).

* `rowCharge_step`: **a stage keeps the charge of every row**: the two
  thread rows receive edges of opposite signs, and the edges `f, t` move
  between parts. So every old row keeps its charge in `G`, and every
  thread row has charge `0` (`History.rowCharge_eq`).
* `History.part_charge`: **every empty part has charge `0`** (two edges of
  each sign), and every trunk keeps the charge and the field of its column
  in `G` (exactly; Lemma 29.3 keeps the degree modulo the period).
* `ThreadNet.chargeDivergence_eq`: the charge of a vertex of the network
  graph, by its role.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Thread

open Finset SymPlGH.Hardness.Sorted.Channel PlanarHom
open scoped BigOperators

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K}

/-- The charge of an edge seen from its row: `+1` for sign `+`, `-1` for `-`. -/
def edgeSign (x : Edge) : ℤ := if x.2 then 1 else -1

/-- The signed degree of a part (minus its charge). -/
def Part.charge (p : Part ι κ) : ℤ := (p.edgesOf.map edgeSign).sum

/-- The charge of the row `r` in a network. -/
def rowCharge (N : List (Part ι κ)) (r : ℕ) : ℤ :=
  (N.map fun p => (p.edgesOf.map fun x => if x.1 = r then edgeSign x else 0).sum).sum

/-- The row charge is invariant under permuting the parts. -/
theorem rowCharge_perm {N N' : List (Part ι κ)} (hN : N.Perm N') (r : ℕ) :
    rowCharge N r = rowCharge N' r :=
  (hN.map _).sum_eq

/-- The row charge of `p :: N` is the charge of `p` at the row plus that of `N`. -/
theorem rowCharge_cons (p : Part ι κ) (N : List (Part ι κ)) (r : ℕ) :
    rowCharge (p :: N) r = (p.edgesOf.map fun x => if x.1 = r then edgeSign x else 0).sum +
      rowCharge N r := by
  simp [rowCharge]

/-- The signed charges of the two signs of an edge cancel at every row. -/
theorem pair_cancel (x : ℕ) (r : ℕ) (s : Bool) :
    (if (r, s).1 = x then edgeSign (r, s) else 0) + (if (r, !s).1 = x then edgeSign (r, !s) else 0) = 0 := by
  by_cases hr : r = x <;> cases s <;> simp [hr, edgeSign]

/-- The two edge signs cancel. -/
theorem sign_cancel (s : Bool) : edgeSign (0, s) + edgeSign (0, !s) = 0 := by
  cases s <;> simp [edgeSign]

/-- **A stage keeps the charge of every row.** -/
theorem rowCharge_step {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ} (hs : Step N N' f t r r')
    (x : ℕ) : rowCharge N' x = rowCharge N x := by
  have hr := pair_cancel x r t.2
  have hr' := pair_cancel x r' f.2
  cases hs with
  | trunk hN hf ht =>
    rename_i rest col fld es
    rw [rowCharge_perm hN, rowCharge_cons, rowCharge_cons, rowCharge_cons]
    have hp : es.Perm (f :: t :: (es.erase f).erase t) :=
      (List.perm_cons_erase hf).trans (List.Perm.cons f (List.perm_cons_erase ht))
    simp only [Part.edgesOf]
    rw [(hp.map _).sum_eq]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hr hr' ⊢
    linear_combination hr + hr'
  | empty hN hp hcol =>
    rename_i rest p col o₁ o₂
    rw [rowCharge_perm hN, rowCharge_cons, rowCharge_cons, rowCharge_cons]
    have hval : (p.edgesOf.map fun x => if x.1 = x then edgeSign x else 0).sum =
        (p.edgesOf.map fun x => if x.1 = x then edgeSign x else 0).sum := rfl
    obtain ⟨col', h | h | h | h⟩ := hp <;> subst h <;>
      simp only [Part.edgesOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hr hr' ⊢ <;>
      linear_combination hr + hr'

/-- **Every empty part has charge `0`, every trunk keeps its column.** -/
theorem part_step {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ} (hs : Step N N' f t r r')
    (P : Part ι κ → Prop) (hP : ∀ p ∈ N, (∃ col fz e₁ e₂ e₃ e₄, p = .empty col fz e₁ e₂ e₃ e₄ ∧
      p.charge = 0) ∨ (∃ col fld es, p = .trunk col fld es ∧ ∃ es₀, P (.trunk col fld es₀) ∧
        (Part.trunk col fld es₀ : Part ι κ).charge = p.charge)) :
    ∀ p ∈ N', (∃ col fz e₁ e₂ e₃ e₄, p = .empty col fz e₁ e₂ e₃ e₄ ∧ p.charge = 0) ∨
      (∃ col fld es, p = .trunk col fld es ∧ ∃ es₀, P (.trunk col fld es₀) ∧
        (Part.trunk col fld es₀ : Part ι κ).charge = p.charge) := by
  have hL : ∀ col fz, (Part.empty col fz t (r, !t.2) (r', !f.2) f : Part ι κ).charge = 0 := by
    intro col fz
    have h1 := sign_cancel t.2
    have h2 := sign_cancel f.2
    simp only [Part.charge, Part.edgesOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      edgeSign] at h1 h2 ⊢
    linear_combination h1 + h2
  cases hs with
  | trunk hN hf ht =>
    rename_i rest col fld es
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · right
      obtain h | ⟨col', fld', es', he, es₀, hP₀, hc⟩ := hP _ (hN.symm.subset List.mem_cons_self)
      · obtain ⟨_, _, _, _, _, _, he, _⟩ := h; cases he
      · cases he
        refine ⟨col, fld, _, rfl, es₀, hP₀, ?_⟩
        rw [hc]
        have hp : es.Perm (f :: t :: (es.erase f).erase t) :=
          (List.perm_cons_erase hf).trans (List.Perm.cons f (List.perm_cons_erase ht))
        simp only [Part.charge, Part.edgesOf]
        rw [(hp.map _).sum_eq]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, edgeSign]
        ring
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl ⟨_, _, _, _, _, _, rfl, hL _ _⟩
    · exact hP p (hN.symm.subset (List.mem_cons_of_mem _ hp))
  | empty hN hpair hcol =>
    rename_i rest p₀ col o₁ o₂
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · left
      refine ⟨_, _, _, _, _, _, rfl, ?_⟩
      obtain h | ⟨col', fld', es', he, -⟩ := hP _ (hN.symm.subset List.mem_cons_self)
      · obtain ⟨_, _, _, _, _, _, -, hc⟩ := h
        rw [← hc]
        obtain ⟨col', h | h | h | h⟩ := hpair <;> subst h <;>
          simp only [Part.charge, Part.edgesOf, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, edgeSign] <;> ring
      · obtain ⟨_, _, _, _, _, he'⟩ := hcol
        rw [he'] at he; cases he
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl ⟨_, _, _, _, _, _, rfl, hL _ _⟩
    · exact hP p (hN.symm.subset (List.mem_cons_of_mem _ hp))

namespace History

variable {h base : ℕ} (H : History κ R h base)

/-- The row charge does not change along the stages. -/
theorem rowCharge_eq (x : ℕ) : rowCharge (H.N h) x = rowCharge (H.N 0) x := by
  suffices ∀ m ≤ h, rowCharge (H.N m) x = rowCharge (H.N 0) x from this h le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih => rw [rowCharge_step (H.step m hm), ih (Nat.le_of_succ_le hm)]

/-- **The thread rows have charge `0`.** -/
theorem rowCharge_thread (hT : Threaded H) {x : ℕ} (hx : base ≤ x) : rowCharge (H.N h) x = 0 := by
  rw [H.rowCharge_eq]
  unfold rowCharge
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  refine List.sum_eq_zero fun w hw => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
  have : y.1 < base := by
    apply hT.old p hp
    cases p with
    | trunk => exact List.mem_map.mpr ⟨y, hy, rfl⟩
    | empty => simp only [Part.edgesOf] at hy; simp only [rowsOf]; aesop
  rw [ite_eq_right]; omega

/-- **The parts of the threaded network**: empty parts of charge `0`, and
trunks with the field and the charge of a trunk of `G`. -/
theorem part_charge (h0 : ∀ p ∈ H.N 0, ∃ col fld es, p = .trunk col fld es) :
    ∀ p ∈ H.N h, (∃ col fz e₁ e₂ e₃ e₄, p = .empty col fz e₁ e₂ e₃ e₄ ∧ p.charge = 0) ∨
      (∃ col fld es, p = .trunk col fld es ∧ ∃ es₀, Part.trunk col fld es₀ ∈ H.N 0 ∧
        (Part.trunk col fld es₀ : Part ι κ).charge = p.charge) := by
  suffices ∀ m ≤ h, ∀ p ∈ H.N m, (∃ col fz e₁ e₂ e₃ e₄, p = .empty col fz e₁ e₂ e₃ e₄ ∧ p.charge = 0) ∨
      (∃ col fld es, p = .trunk col fld es ∧ ∃ es₀, Part.trunk col fld es₀ ∈ H.N 0 ∧
        (Part.trunk col fld es₀ : Part ι κ).charge = p.charge) from this h le_rfl
  intro m hm
  induction m with
  | zero =>
    intro p hp
    obtain ⟨col, fld, es, rfl⟩ := h0 p hp
    exact Or.inr ⟨col, fld, es, rfl, es, hp, rfl⟩
  | succ m ih => exact part_step (H.step m hm) (· ∈ H.N 0) (ih (Nat.le_of_succ_le hm))

end History

/-! ### The charges of the network graph -/

/-- `ofAdd` of a list sum is the product of the `ofAdd`s. -/
theorem ofAdd_list_sum' {α : Type} (L : List α) (φ : α → ℤ) :
    Multiplicative.ofAdd (L.map φ).sum = (L.map fun x => Multiplicative.ofAdd (φ x)).prod := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [ih, ofAdd_add]

/-- The row charge is the sum over parts of their signed edge counts at the row. -/
theorem rowCharge_eq_sum (N : List (Part ι κ)) (r : ℕ) :
    rowCharge N r = ∑ i : Fin N.length,
      (N[i].edgesOf.map fun x => if x.1 = r then edgeSign x else 0).sum := by
  unfold rowCharge
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

namespace ThreadNet

variable {O : OldRows ι} {h : ℕ} [Fintype κ] [DecidableEq κ] {H : History κ R h O.base}
  {π : Fin 4 ≃ Fin 4} (Γ : ThreadNet O H π)

/-- The `K`-edges, summed. -/
theorem k_sum (φ : Fin (H.N h).length × Edge → ℤ) :
    ∑ ε ∈ univ.filter (fun ε => Γ.kind ε = 0 ∨ Γ.kind ε = 1),
        φ (Γ.kPart ε, (rowNat (Γ.kRow ε), decide (Γ.kind ε = 0))) =
      ∑ i : Fin (H.N h).length, ((H.N h)[i].edgesOf.map fun x => φ (i, x)).sum := by
  have := Γ.k_edges (Multiplicative ℤ) fun x => Multiplicative.ofAdd (φ x)
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_sum, ofAdd_sum, this]
  refine Fintype.prod_congr _ _ fun i => ?_
  rw [ofAdd_list_sum']

variable {b : ℕ} (tk : Fin 4 → Fin b) (charge : Fin b → ℤ)

/-- With charges `1, -1` on the `K`-labels, the charge of a `K`-edge is its edge sign. -/
theorem charge_K (chK : charge (tk 0) = 1) (chC : charge (tk 1) = -1) (ε : Γ.E)
    (hε : Γ.kind ε = 0 ∨ Γ.kind ε = 1) :
    charge (tk (Γ.kind ε)) = edgeSign (rowNat (Γ.kRow ε), decide (Γ.kind ε = 0)) := by
  rcases hε with hε | hε <;> simp [hε, chK, chC, edgeSign]

/-- With charge-zero tie labels, a sum over edges reduces to the `K`-edges. -/
theorem sum_K (chT : charge (tk 2) = 0) (chB : charge (tk 3) = 0) (F : Γ.E → ℤ → ℤ)
    (hF : ∀ ε, F ε 0 = 0) :
    ∑ ε, F ε (charge (tk (Γ.kind ε))) =
      ∑ ε ∈ univ.filter (fun ε => Γ.kind ε = 0 ∨ Γ.kind ε = 1), F ε (charge (tk (Γ.kind ε))) := by
  rw [Finset.sum_filter]
  refine Fintype.sum_congr _ _ fun ε => ?_
  split_ifs with h01
  · rfl
  · have key : ∀ x : Fin 4, ¬ (x = 0 ∨ x = 1) → x = 2 ∨ x = 3 := by decide
    rcases key _ h01 with h2 | h3
    · rw [h2, chT, hF]
    · rw [h3, chB, hF]

/-- **The charge of a row** of the network graph: its charge in the
network. -/
theorem chargeDivergence_row (chK : charge (tk 0) = 1) (chC : charge (tk 1) = -1)
    (chT : charge (tk 2) = 0) (chB : charge (tk 3) = 0) (v : Fin 4 ⊕ Γ.W) (q : RowIx O.base h)
    (hv : Γ.role v = .inl q) :
    MultiGraph.chargeDivergence Γ.graph (fun ε => charge (tk (Γ.kind ε))) v =
      rowCharge (H.N h) (rowNat q) := by
  rw [MultiGraph.chargeDivergence_eq_sub]
  trans (∑ ε, (if Γ.graph.src ε = v then charge (tk (Γ.kind ε)) else 0)) -
    ∑ ε, (if Γ.graph.dst ε = v then charge (tk (Γ.kind ε)) else 0)
  · congr 1 <;> exact Fintype.sum_congr _ _ fun ε => by split_ifs <;> rfl
  rw [Γ.sum_K tk charge chT chB (fun ε n => if Γ.graph.src ε = v then n else 0) (fun _ => by simp),
    Γ.sum_K tk charge chT chB (fun ε n => if Γ.graph.dst ε = v then n else 0) (fun _ => by simp)]
  have h2 : ∑ ε ∈ univ.filter (fun ε => Γ.kind ε = 0 ∨ Γ.kind ε = 1),
      (if Γ.graph.dst ε = v then charge (tk (Γ.kind ε)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun ε hε => ?_
    rw [ite_eq_right]
    intro hd
    have := Γ.k_dst ε (Finset.mem_filter.mp hε).2
    rw [hd, hv] at this
    cases this
  have h1 : ∑ ε ∈ univ.filter (fun ε => Γ.kind ε = 0 ∨ Γ.kind ε = 1),
      (if Γ.graph.src ε = v then charge (tk (Γ.kind ε)) else 0) =
      ∑ ε ∈ univ.filter (fun ε => Γ.kind ε = 0 ∨ Γ.kind ε = 1),
        (fun x : Fin (H.N h).length × Edge => if x.2.1 = rowNat q then edgeSign x.2 else 0)
          (Γ.kPart ε, (rowNat (Γ.kRow ε), decide (Γ.kind ε = 0))) := by
    refine Finset.sum_congr rfl fun ε hε => ?_
    have hk := (Finset.mem_filter.mp hε).2
    have hs := Γ.k_src ε hk
    simp only
    rw [Γ.charge_K tk charge chK chC ε hk]
    have : Γ.graph.src ε = v ↔ rowNat (Γ.kRow ε) = rowNat q := by
      rw [rowNat_injective.eq_iff]
      constructor
      · intro hc
        have := congrArg Γ.role hc
        rw [hs, hv] at this
        exact Sum.inl.inj this
      · intro hc
        apply Γ.role.injective
        rw [hs, hv, hc]
    by_cases hc : Γ.graph.src ε = v
    · rw [ite_eq_left hc, ite_eq_left (this.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (this.mpr h'))]
  rw [h1, h2, sub_zero]
  refine (Γ.k_sum (fun x : Fin (H.N h).length × Edge =>
    if x.2.1 = rowNat q then edgeSign x.2 else 0)).trans ?_
  rw [rowCharge_eq_sum]

/-- **The charge of a part** of the network graph: minus its signed
degree. -/
theorem chargeDivergence_part (chK : charge (tk 0) = 1) (chC : charge (tk 1) = -1)
    (chT : charge (tk 2) = 0) (chB : charge (tk 3) = 0) (v : Fin 4 ⊕ Γ.W) (i : Fin (H.N h).length)
    (hv : Γ.role v = .inr i) :
    MultiGraph.chargeDivergence Γ.graph (fun ε => charge (tk (Γ.kind ε))) v =
      -((H.N h)[i]).charge := by
  rw [MultiGraph.chargeDivergence_eq_sub]
  trans (∑ ε, (if Γ.graph.src ε = v then charge (tk (Γ.kind ε)) else 0)) -
    ∑ ε, (if Γ.graph.dst ε = v then charge (tk (Γ.kind ε)) else 0)
  · congr 1 <;> exact Fintype.sum_congr _ _ fun ε => by split_ifs <;> rfl
  rw [Γ.sum_K tk charge chT chB (fun ε n => if Γ.graph.src ε = v then n else 0) (fun _ => by simp),
    Γ.sum_K tk charge chT chB (fun ε n => if Γ.graph.dst ε = v then n else 0) (fun _ => by simp)]
  have h1 : ∑ ε ∈ univ.filter (fun ε => Γ.kind ε = 0 ∨ Γ.kind ε = 1),
      (if Γ.graph.src ε = v then charge (tk (Γ.kind ε)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun ε hε => ?_
    rw [ite_eq_right]
    intro hd
    have := Γ.k_src ε (Finset.mem_filter.mp hε).2
    rw [hd, hv] at this
    cases this
  have h2 : ∑ ε ∈ univ.filter (fun ε => Γ.kind ε = 0 ∨ Γ.kind ε = 1),
      (if Γ.graph.dst ε = v then charge (tk (Γ.kind ε)) else 0) =
      ∑ ε ∈ univ.filter (fun ε => Γ.kind ε = 0 ∨ Γ.kind ε = 1),
        (fun x : Fin (H.N h).length × Edge => if x.1 = i then edgeSign x.2 else 0)
          (Γ.kPart ε, (rowNat (Γ.kRow ε), decide (Γ.kind ε = 0))) := by
    refine Finset.sum_congr rfl fun ε hε => ?_
    have hk := (Finset.mem_filter.mp hε).2
    have hd := Γ.k_dst ε hk
    simp only
    rw [Γ.charge_K tk charge chK chC ε hk]
    have : Γ.graph.dst ε = v ↔ Γ.kPart ε = i := by
      constructor
      · intro hc
        have := congrArg Γ.role hc
        rw [hd, hv] at this
        exact Sum.inr.inj this
      · intro hc
        apply Γ.role.injective
        rw [hd, hv, hc]
    by_cases hc : Γ.graph.dst ε = v
    · rw [ite_eq_left hc, ite_eq_left (this.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (this.mpr h'))]
  rw [h1, h2, zero_sub]
  congr 1
  refine (Γ.k_sum (fun x : Fin (H.N h).length × Edge => if x.1 = i then edgeSign x.2 else 0)).trans ?_
  rw [Finset.sum_eq_single i]
  · simp [Part.charge]
  · intro j _ hj
    simp [hj]
  · simp

end ThreadNet

end SymPlGH.Hardness.Sorted.Thread
