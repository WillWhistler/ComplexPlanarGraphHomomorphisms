module

public import SymPlGH.Hardness.Sorted.ThreadNetRows
public import SymPlGH.Hardness.Sorted.AtomCompile

/-!
# Thread: the value of the threaded gadget as a typed graph sum

Theorem 29.2. The threaded gadget `G^ω` without its
apex is a multigraph on the four ports and the private vertices, with four
kinds of edges: `K`-edges of sign `+` (kind `0`, table `K`, from the row to
the column), of sign `-` (kind `1`, table `conj K`, one edge for the bundle
of a signed edge of Section 51), column ties (kind `2`, table `[cls c = cls c']`) and block ties
(kind `3`, table `blockTie`). `ThreadNet` records how its vertices and edges
are those of the network `H.N h` of the threaded tensor:

* `role`: the vertices are the old rows (all of them, isolated ones
  included), the thread rows `ρ_0, …, ρ_h` and the parts of `H.N h`; the
  ports are `r₁, ρ_0, r₂, ρ_h` in the order `π`;
* the `K`-edges, read at their column ends, are exactly the edges of the
  parts (`k_edges`);
* the column ties join parts of one column and connect all parts of every
  column; every column has a part;
* the block ties are `ρ_m — λ_m`, one for every `m ≤ h`.

`ThreadNet.value`: with the private weights `w₀` times the normalized
weights (row weights of the inner old rows, fields of the trunks, `1`
elsewhere), the weighted typed value summed over the coordinates `u` of the
ports pinned at `(l, x_p, u_p)` is `w₀ ^ |V|` times the compressed threaded
tensor `compT`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Thread

open Finset SymPlGH.Hardness.Sorted.Channel PlanarHom
open SymPlGH.Hardness.Sorted.Pump (typedWeightedValue blockTie)
open scoped BigOperators ComplexConjugate

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K} (O : OldRows ι) {h : ℕ}
  [Fintype κ] [DecidableEq κ]

/-- **The threaded gadget as a network graph** (Theorem 29.2): the
multigraph of `G^ω` without the apex, its vertices and edges read as the
rows, the parts and the edges of the network `H.N h`. The port `p` is the
row `canonRow O h (π p)`. -/
structure ThreadNet (H : History κ R h O.base) (π : Fin 4 ≃ Fin 4) where
  W : Type
  E : Type
  [fintypeW : Fintype W]
  [decEqW : DecidableEq W]
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  graph : MultiGraph (Fin 4 ⊕ W) E
  kind : E → Fin 4
  role : Fin 4 ⊕ W ≃ RowIx O.base h ⊕ Fin (H.N h).length
  role_port : ∀ p, role (.inl p) = .inl (canonRow O h (π p))
  kRow : E → RowIx O.base h
  kPart : E → Fin (H.N h).length
  k_src : ∀ ε, kind ε = 0 ∨ kind ε = 1 → role (graph.src ε) = .inl (kRow ε)
  k_dst : ∀ ε, kind ε = 0 ∨ kind ε = 1 → role (graph.dst ε) = .inr (kPart ε)
  k_edges : ∀ (M : Type) [CommMonoid M] (φ : Fin (H.N h).length × Edge → M),
    ∏ ε ∈ univ.filter (fun ε => kind ε = 0 ∨ kind ε = 1),
        φ (kPart ε, (rowNat (kRow ε), decide (kind ε = 0))) =
      ∏ i : Fin (H.N h).length, ((H.N h)[i].edgesOf.map fun x => φ (i, x)).prod
  tA : E → Fin (H.N h).length
  tB : E → Fin (H.N h).length
  t_src : ∀ ε, kind ε = 2 → role (graph.src ε) = .inr (tA ε)
  t_dst : ∀ ε, kind ε = 2 → role (graph.dst ε) = .inr (tB ε)
  t_col : ∀ ε, kind ε = 2 → (H.N h)[tA ε].colOf = (H.N h)[tB ε].colOf
  t_conn : ∀ i j : Fin (H.N h).length, (H.N h)[i].colOf = (H.N h)[j].colOf →
    Relation.EqvGen (fun i j => ∃ ε, kind ε = 2 ∧ tA ε = i ∧ tB ε = j) i j
  col_used : ∀ q : κ, ∃ i : Fin (H.N h).length, (H.N h)[i].colOf = q
  bt : Fin (h + 1) → E
  bt_kind : ∀ m, kind (bt m) = 3
  bt_inj : Function.Injective bt
  bt_surj : ∀ ε, kind ε = 3 → ∃ m, bt m = ε
  bt_ends : ∀ m, (role (graph.src (bt m)) = .inl (.inr m) ∧
      role (graph.dst (bt m)) = .inl (rowOfNat O.base h (H.hub' m))) ∨
    (role (graph.src (bt m)) = .inl (rowOfNat O.base h (H.hub' m)) ∧
      role (graph.dst (bt m)) = .inl (.inr m))
  threaded : Threaded H

attribute [instance] ThreadNet.fintypeW ThreadNet.decEqW ThreadNet.fintypeE ThreadNet.decEqE

/-- The normalized weight of a vertex, by its role. -/
def wNorm (H : History κ R h O.base) : RowIx O.base h ⊕ Fin (H.N h).length → ι → ℂ :=
  Sum.elim (rowW O) fun i => (H.N h)[i].fldOf

variable {O}

namespace ThreadNet

variable {H : History κ R h O.base} {π : Fin 4 ≃ Fin 4} (Γ : ThreadNet O H π)

include Γ in
/-- The rows of the parts are rows of the gadget. -/
theorem rows_lt : ∀ p ∈ H.N h, ∀ r ∈ rowsOf p, r < O.base + h + 1 := by
  intro p hp r hr
  obtain ⟨i₀, hi', hget⟩ := List.getElem_of_mem hp
  let i : Fin (H.N h).length := ⟨i₀, hi'⟩
  have hr' : ∃ s, (r, s) ∈ (H.N h)[i].edgesOf := by
    change ∃ s, (r, s) ∈ (H.N h)[i₀].edgesOf
    rw [hget]
    cases p with
    | trunk col fld es =>
      simp only [rowsOf, List.mem_map] at hr
      obtain ⟨x, hx, rfl⟩ := hr
      exact ⟨x.2, by simpa [Part.edgesOf] using hx⟩
    | empty col fz e₁ e₂ e₃ e₄ =>
      simp only [rowsOf, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨e₁.2, by simp [Part.edgesOf]⟩
      · exact ⟨e₂.2, by simp [Part.edgesOf]⟩
      · exact ⟨e₃.2, by simp [Part.edgesOf]⟩
      · exact ⟨e₄.2, by simp [Part.edgesOf]⟩
  obtain ⟨s, hs⟩ := hr'
  by_contra hlt
  have key := Γ.k_edges ℂ fun x => if x.2.1 < O.base + h + 1 then (1 : ℂ) else 0
  have hL : ∏ ε ∈ univ.filter (fun ε => Γ.kind ε = 0 ∨ Γ.kind ε = 1),
      (if rowNat (Γ.kRow ε) < O.base + h + 1 then (1 : ℂ) else 0) = 1 := by
    refine Finset.prod_eq_one fun ε _ => ?_
    rw [ite_eq_left]
    cases Γ.kRow ε with
    | inl q => simp only [rowNat]; omega
    | inr m => simp only [rowNat]; have := m.isLt; omega
  have hR : ∏ i : Fin (H.N h).length, ((H.N h)[i].edgesOf.map
      fun x => if (i, x).2.1 < O.base + h + 1 then (1 : ℂ) else 0).prod = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (List.prod_eq_zero (List.mem_map.mpr ⟨(r, s), hs, by simp [hlt]⟩))
  simp only at key hL
  rw [hL, hR] at key
  exact one_ne_zero key

/-! ### The edges -/

variable {b : ℕ} (tables : Fin b → Matrix ι ι ℂ) (tk : Fin 4 → Fin b)

/-- The colouring of the vertices by the colours `g` of the rows and `c`
of the parts. -/
def colouring (g : RowIx O.base h → ι) (c : Fin (H.N h).length → ι) : Fin 4 ⊕ Γ.W → ι :=
  fun v => Sum.elim g c (Γ.role v)

/-- The factor of an edge. -/
def edgeVal (g : RowIx O.base h → ι) (c : Fin (H.N h).length → ι) (ε : Γ.E) : ℂ :=
  tables (tk (Γ.kind ε)) (Γ.colouring g c (Γ.graph.src ε)) (Γ.colouring g c (Γ.graph.dst ε))

/-- The product over the `K`-edges is the product over the parts of their `K`-edge values. -/
theorem prod_K (htK : tables (tk 0) = K) (htC : tables (tk 1) = fun i j => conj (K i j))
    (g : RowIx O.base h → ι) (c : Fin (H.N h).length → ι) :
    ∏ ε ∈ univ.filter (fun ε => Γ.kind ε = 0 ∨ Γ.kind ε = 1), Γ.edgeVal tables tk g c ε =
      ∏ i : Fin (H.N h).length, ((H.N h)[i].edgesOf.map (kev K (rowFun O g) (c i))).prod := by
  have hε : ∀ ε ∈ univ.filter (fun ε => Γ.kind ε = 0 ∨ Γ.kind ε = 1),
      Γ.edgeVal tables tk g c ε =
        (fun x : Fin (H.N h).length × Edge => kev K (rowFun O g) (c x.1) x.2)
          (Γ.kPart ε, (rowNat (Γ.kRow ε), decide (Γ.kind ε = 0))) := by
    intro ε hmem
    have hk := (Finset.mem_filter.mp hmem).2
    simp only [edgeVal, colouring, Γ.k_src ε hk, Γ.k_dst ε hk, Sum.elim_inl, Sum.elim_inr, kev,
      rowFun, rowOfNat_rowNat]
    rcases hk with hk | hk
    · simp [hk, htK, sgn]
    · simp [hk, htC, sgn]
  rw [Finset.prod_congr rfl hε]
  exact Γ.k_edges ℂ (fun x : Fin (H.N h).length × Edge => kev K (rowFun O g) (c x.1) x.2)

/-- The product over the class ties is the indicator that parts of the same column have the same
    class. -/
theorem prod_T (htT : tables (tk 2) = fun i j => if R.cls i = R.cls j then 1 else 0)
    (g : RowIx O.base h → ι) (c : Fin (H.N h).length → ι) :
    ∏ ε ∈ univ.filter (fun ε => Γ.kind ε = 2), Γ.edgeVal tables tk g c ε =
      if ∀ i j : Fin (H.N h).length, (H.N h)[i].colOf = (H.N h)[j].colOf →
        R.cls (c i) = R.cls (c j) then 1 else 0 := by
  rw [Finset.prod_subtype (p := fun ε => Γ.kind ε = 2) _ (fun ε => by simp)]
  have hτ : ∀ τ : {ε // Γ.kind ε = 2}, Γ.edgeVal tables tk g c τ.1 =
      if R.cls (c (Γ.tA τ.1)) = R.cls (c (Γ.tB τ.1)) then 1 else 0 := by
    intro τ
    simp only [edgeVal, colouring, Γ.t_src τ.1 τ.2, Γ.t_dst τ.1 τ.2, Sum.elim_inr, τ.2, htT]
  rw [Fintype.prod_congr _ _ hτ]
  refine prod_ties_eq R (fun i => (H.N h)[i].colOf) (fun τ : {ε // Γ.kind ε = 2} => Γ.tA τ.1)
    (fun τ : {ε // Γ.kind ε = 2} => Γ.tB τ.1) (fun τ => Γ.t_col τ.1 τ.2) (fun i j hij => ?_) c
  refine Relation.EqvGen.mono (fun i j hr => ?_) i j (Γ.t_conn i j hij)
  obtain ⟨ε, hε, rfl, rfl⟩ := hr
  exact ⟨⟨ε, hε⟩, rfl, rfl⟩

/-- The product over the block ties is the product of the hub ties. -/
theorem prod_B (htB : tables (tk 3) = blockTie lab)
    (g : RowIx O.base h → ι) (c : Fin (H.N h).length → ι) :
    ∏ ε ∈ univ.filter (fun ε => Γ.kind ε = 3), Γ.edgeVal tables tk g c ε =
      ∏ m : Fin (h + 1), tie (lab (g (.inr m))).1 (lab (g (rowOfNat O.base h (H.hub' m)))).1 := by
  symm
  refine Finset.prod_nbij Γ.bt (fun m _ => by simp [Γ.bt_kind]) (fun m _ m' _ hm => Γ.bt_inj hm)
    (fun ε hε => ?_) (fun m _ => ?_)
  · obtain ⟨m, hm⟩ := Γ.bt_surj ε (Finset.mem_filter.mp hε).2
    exact ⟨m, Finset.mem_univ _, hm⟩
  · simp only [edgeVal, colouring, Γ.bt_kind, htB, blockTie, tie]
    rcases Γ.bt_ends m with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · simp [h1, h2, eq_comm]

/-- The product over the edges of the threaded gadget factors into its `K`-edges, their conjugates,
    the class ties and the hub ties. -/
theorem prod_edges (htK : tables (tk 0) = K) (htC : tables (tk 1) = fun i j => conj (K i j))
    (htT : tables (tk 2) = fun i j => if R.cls i = R.cls j then 1 else 0)
    (htB : tables (tk 3) = blockTie lab) (g : RowIx O.base h → ι) (c : Fin (H.N h).length → ι) :
    ∏ ε, Γ.edgeVal tables tk g c ε =
      (∏ i : Fin (H.N h).length, ((H.N h)[i].edgesOf.map (kev K (rowFun O g) (c i))).prod) *
        ((if ∀ i j : Fin (H.N h).length, (H.N h)[i].colOf = (H.N h)[j].colOf →
          R.cls (c i) = R.cls (c j) then 1 else 0) *
        ∏ m : Fin (h + 1), tie (lab (g (.inr m))).1 (lab (g (rowOfNat O.base h (H.hub' m)))).1) := by
  rw [← Γ.prod_K tables tk htK htC, ← Γ.prod_T tables tk htT, ← Γ.prod_B tables tk htB,
    ← Finset.prod_filter_mul_prod_filter_not univ (fun ε => Γ.kind ε = 0 ∨ Γ.kind ε = 1)]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not (univ.filter fun ε => ¬ (Γ.kind ε = 0 ∨ Γ.kind ε = 1))
    (fun ε => Γ.kind ε = 2), Finset.filter_filter, Finset.filter_filter]
  congr 1
  · congr 1
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h2; rw [h2]; exact ⟨by decide, rfl⟩
  · congr 1
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h01, h2⟩
      have key : ∀ x : Fin 4, x ≠ 0 → x ≠ 1 → x ≠ 2 → x = 3 := by decide
      exact key _ (fun h => h01 (Or.inl h)) (fun h => h01 (Or.inr h)) h2
    · intro h3; rw [h3]; exact ⟨by decide, by decide⟩

/-! ### The value -/

/-- Summing the indicator of `z = lab⁻¹ (L, j)` over `j` gives the indicator that `z` has label
    `L`. -/
theorem sum_pin (z : ι) (L : Lab k e) :
    ∑ j : Fin a, (if z = lab.symm (L, j) then (1 : ℂ) else 0) = if (lab z).1 = L then 1 else 0 := by
  have : ∀ j : Fin a, (z = lab.symm (L, j)) ↔ (lab z).2 = j ∧ (lab z).1 = L := by
    intro j
    rw [Equiv.eq_symm_apply]
    constructor
    · intro h; rw [h]; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; exact Prod.ext h2 h1
  simp_rw [this, ite_and]
  rw [Finset.sum_ite_eq]
  simp

/-- The row weight at a canonical row is one. -/
theorem rowW_canon (q : Fin 4) (c : ι) : rowW O (canonRow O h q) c = 1 := by
  fin_cases q <;> simp [canonRow, rowW]

/-- A sum over colourings of the gadget is a sum over row and column colourings. -/
theorem sum_colourings [inst : Fintype (Fin 4 ⊕ Γ.W → ι)] (F : (Fin 4 ⊕ Γ.W → ι) → ℂ) :
    ∑ f ∈ @Finset.univ _ inst, F f = ∑ g : RowIx O.base h → ι, ∑ c : Fin (H.N h).length → ι, F (Γ.colouring g c) := by
  rw [show @Finset.univ _ inst = Finset.univ from by congr 1]
  let e : (RowIx O.base h ⊕ Fin (H.N h).length → ι) ≃ (Fin 4 ⊕ Γ.W → ι) :=
    Equiv.arrowCongr Γ.role.symm (Equiv.refl ι)
  rw [← Equiv.sum_comp e F, ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ ι).symm,
    Fintype.sum_prod_type]
  rfl

/-- **The value of the threaded gadget** (for Theorem 29.2): the weighted
typed value of the network graph, summed over the coordinates of the
pinned ports, is `w₀ ^ |V|` times the compressed threaded tensor, when
every private vertex carries `w₀` times its normalized weight. -/
theorem value (htK : tables (tk 0) = K) (htC : tables (tk 1) = fun i j => conj (K i j))
    (htT : tables (tk 2) = fun i j => if R.cls i = R.cls j then 1 else 0)
    (htB : tables (tk 3) = blockTie lab) {S : Type} (tag : ι → S) (s₀ : S)
    (htag : ∀ c, tag c = s₀) (wt : Γ.W → ι → ℂ) (w₀ : ℂ)
    (hwt : ∀ w c, wt w c = w₀ * wNorm O H (Γ.role (.inr w)) c) (l : Fin k)
    (lb : Fin 4 → (Fin e → Bool)) :
    ∑ u : Fin 4 → Fin a, typedWeightedValue Γ.graph (fun ε => tables (tk (Γ.kind ε))) tag
        (fun _ => s₀) wt (fun p => lab.symm ((l, lb (π p)), u p)) =
      w₀ ^ Fintype.card Γ.W * compT H (outerW R O (lb 0) (lb 2)) (outerLo R O l (lb 0) (lb 2))
        (outerCl R O (lb 0) (lb 2)) (l, lb 1) (l, lb 3) := by
  rw [compT_eq_rows O H Γ.threaded Γ.rows_lt Γ.col_used l lb, Finset.mul_sum]
  unfold typedWeightedValue
  simp only [htag, implies_true, ↓reduceIte, one_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  refine (Γ.sum_colourings (inst := _) _).trans ?_
  refine Fintype.sum_congr _ _ fun g => ?_
  beta_reduce
  -- the pins
  have hpin : ∀ c : Fin (H.N h).length → ι, ∑ u : Fin 4 → Fin a,
      ∏ p, (if Γ.colouring g c (.inl p) = lab.symm ((l, lb (π p)), u p) then (1 : ℂ) else 0) =
      if PortLab O (lab := lab) l lb g then 1 else 0 := by
    intro c
    rw [← Fintype.prod_sum (fun p j => if Γ.colouring g c (.inl p) = lab.symm ((l, lb (π p)), j)
      then (1 : ℂ) else 0)]
    simp_rw [sum_pin]
    simp only [colouring, Γ.role_port, Sum.elim_inl]
    rw [Equiv.prod_comp π (fun q => if (lab (g (canonRow O h q))).1 = (l, lb q) then (1 : ℂ) else 0),
      Finset.prod_boole]
    simp [PortLab]
  -- the weights
  have hw : ∀ c : Fin (H.N h).length → ι, ∏ v : Γ.W, wt v (Γ.colouring g c (.inr v)) =
      w₀ ^ Fintype.card Γ.W * ((∏ q, rowW O q (g q)) *
        ∏ i : Fin (H.N h).length, (H.N h)[i].fldOf (c i)) := by
    intro c
    simp_rw [hwt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    have := Equiv.prod_comp Γ.role (fun q => wNorm O H q (Sum.elim g c q))
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type] at this
    simp only [wNorm, Γ.role_port, Sum.elim_inl, Sum.elim_inr, rowW_canon, Finset.prod_const_one,
      one_mul] at this
    rw [← this]
    rfl
  rw [rowVal, partSum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun c => ?_
  trans ((∑ u : Fin 4 → Fin a, ∏ p, (if Γ.colouring g c (.inl p) = lab.symm ((l, lb (π p)), u p)
      then (1 : ℂ) else 0)) * ∏ v, wt v (Γ.colouring g c (.inr v))) * ∏ ε, Γ.edgeVal tables tk g c ε
  · congr
    funext u
    exact Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl
  rw [hpin, hw, Γ.prod_edges tables tk htK htC htT htB g c, Finset.prod_mul_distrib]
  ring

end ThreadNet

end SymPlGH.Hardness.Sorted.Thread
