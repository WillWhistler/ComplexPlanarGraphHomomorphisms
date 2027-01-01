module

public import SymPlGH.Paper.SmallGadgets.Defs
public import SymPlGH.Statement.PlaneGraphInjectiveSubgraph

/-!
# Splitting a gadget at the component of its first terminal

Let `G` be a gadget and `p` a set of vertices closed under the edges of `G`
(an edge has both ends in `p` or both outside). The vertices in `p`, with the
edges at them, form a gadget whose terminals are the terminals of `G` in `p`,
in their order (`partGraph`); it has the restricted drawing
(`TerminalDrawing.part`), and the value of `G` is the product of the values
of the part in `p` and of the part outside `p`, each read on its own terminals
(`gadgetValue_eq_part_mul`).

For `p` the component of the first terminal the first part is connected
(`isConnectedGraph_rootPart`). By induction on the number of terminals:

* if the values of the connected gadgets with at most `n` terminals are
  torsion, so are the values of all gadgets with `n` terminals
  (`isTorsion_of_connected`);
* if for every `k ≤ n` the values of the connected gadgets with `k` terminals
  lie on finitely many lines, so do the values of all gadgets with `n`
  terminals (`hasFiniteLines_of_connected`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement
open scoped Classical

/-- **Finitely many lines**: finitely many functions have every function of
the family as a scalar multiple. -/
def HasFiniteLines {ι : Type} (P : (ι → Qbar) → Prop) : Prop :=
  ∃ S : Finset (ι → Qbar), ∀ f, P f → ∃ g ∈ S, ∃ c : Qbar, f = c • g

theorem finiteType_iff_hasFiniteLines {C : Type} [Fintype C] (M : C → C → Qbar) :
    FiniteType M ↔ ∀ n, HasFiniteLines (IsGadgetValue M n) := Iff.rfl

/-- Two instances of finiteness give the same universal finite set. -/
theorem univ_congr' {α : Type} (i j : Fintype α) : @Finset.univ α i = @Finset.univ α j := by
  rw [Subsingleton.elim i j]

theorem HasFiniteLines.mono {ι : Type} {P Q : (ι → Qbar) → Prop} (h : HasFiniteLines Q)
    (hPQ : ∀ f, P f → Q f) : HasFiniteLines P := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, fun f hf => hS f (hPQ f hf)⟩

/-! ### The part of a gadget in a closed set of vertices -/

section Part

variable {n : ℕ} {V E : Type} (p : Fin n ⊕ V → Prop)

/-- The terminals in `p`. -/
def partTerminals : Finset (Fin n) := Finset.univ.filter fun i => p (.inl i)

theorem mem_partTerminals (i : Fin n) : i ∈ partTerminals p ↔ p (.inl i) := by
  simp [partTerminals]

/-- The vertex of the part that a vertex in `p` becomes: a terminal becomes
the terminal of the same rank among the terminals in `p`. -/
def partVertex : (u : Fin n ⊕ V) → p u → Fin (partTerminals p).card ⊕ {v : V // p (.inr v)}
  | .inl i, h => .inl (((partTerminals p).orderIsoOfFin rfl).symm ⟨i, (mem_partTerminals p i).2 h⟩)
  | .inr v, h => .inr ⟨v, h⟩

/-- The vertices of the part as vertices of the gadget. -/
def partEmbed : Fin (partTerminals p).card ⊕ {v : V // p (.inr v)} → Fin n ⊕ V :=
  Sum.map ((partTerminals p).orderEmbOfFin rfl) Subtype.val

theorem partEmbed_partVertex (u : Fin n ⊕ V) (h : p u) : partEmbed p (partVertex p u h) = u := by
  rcases u with i | v
  · simp only [partVertex, partEmbed, Sum.map_inl, Sum.inl.injEq]
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  · rfl

theorem partEmbed_injective : Function.Injective (partEmbed (V := V) p) :=
  Sum.map_injective.2 ⟨((partTerminals p).orderEmbOfFin rfl).injective, Subtype.val_injective⟩

theorem partVertex_surjective (w : Fin (partTerminals p).card ⊕ {v : V // p (.inr v)}) :
    ∃ u h, partVertex p u h = w := by
  rcases w with k | ⟨v, hv⟩
  · have hk : (partTerminals p).orderEmbOfFin rfl k ∈ partTerminals p :=
      Finset.orderEmbOfFin_mem _ _ k
    refine ⟨.inl ((partTerminals p).orderEmbOfFin rfl k), (mem_partTerminals p _).1 hk, ?_⟩
    simp only [partVertex, Sum.inl.injEq]
    rw [OrderIso.symm_apply_eq]
    exact Subtype.ext (Finset.coe_orderIsoOfFin_apply _ _ k).symm
  · exact ⟨.inr v, hv, rfl⟩

variable (G : MultiGraph (Fin n ⊕ V) E) (hp : ∀ e, p (G.src e) ↔ p (G.dst e))

/-- **The part of a gadget in a closed set of vertices**: the vertices in `p`
and the edges at them; its terminals are the terminals of the gadget in `p`,
in their order. -/
def partGraph :
    MultiGraph (Fin (partTerminals p).card ⊕ {v : V // p (.inr v)}) {e : E // p (G.src e)} where
  src e := partVertex p (G.src e.1) e.2
  dst e := partVertex p (G.dst e.1) ((hp e.1).1 e.2)

/-- The part keeps the restricted drawing. -/
def TerminalDrawing.part (d : TerminalDrawing G) : TerminalDrawing (partGraph p G hp) where
  drawing := d.drawing.of_injectiveGraphMap (partEmbed p) Subtype.val (partEmbed_injective p)
    Subtype.val_injective (fun _ => (partEmbed_partVertex p _ _).symm)
    (fun _ => (partEmbed_partVertex p _ _).symm)
  terminal_axis _ := d.terminal_axis _
  terminal_order := d.terminal_order.comp ((partTerminals p).orderEmbOfFin rfl).strictMono
  inner_above v := d.inner_above v.1
  curve_above e t ht := d.curve_above e.1 t ht

theorem nonempty_terminalDrawing_part (h : Nonempty (TerminalDrawing G)) :
    Nonempty (TerminalDrawing (partGraph p G hp)) :=
  h.map (TerminalDrawing.part p G hp)

/-- The complement of a closed set is closed. -/
theorem compl_closed (hp : ∀ e, p (G.src e) ↔ p (G.dst e)) :
    ∀ e, (fun u => ¬ p u) (G.src e) ↔ (fun u => ¬ p u) (G.dst e) :=
  fun e => not_congr (hp e)

theorem elim_partVertex {X : Type} (x : Fin n → X) (σ : V → X) (u : Fin n ⊕ V) (h : p u) :
    Sum.elim (x ∘ (partTerminals p).orderEmbOfFin rfl) (fun v : {v : V // p (.inr v)} => σ v.1)
      (partVertex p u h) = Sum.elim x σ u := by
  rcases u with i | v
  · simp only [partVertex, Sum.elim_inl, Function.comp_apply]
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  · rfl

variable {X : Type} [Fintype X] [Fintype V] [Fintype E] (M : X → X → Qbar)

/-- **The value of a gadget is the product of the values of its two parts**,
in a closed set of vertices and outside it, each read on its own terminals. -/
theorem gadgetValue_eq_part_mul (x : Fin n → X) :
    gadgetValue M G x =
      gadgetValue M (partGraph p G hp) (x ∘ (partTerminals p).orderEmbOfFin rfl) *
        gadgetValue M (partGraph (fun u => ¬ p u) G (compl_closed p G hp))
          (x ∘ (partTerminals (fun u => ¬ p u)).orderEmbOfFin rfl) := by
  let q : V → Prop := fun v => p (.inr v)
  let e := Equiv.piEquivPiSubtypeProd q (fun _ => X)
  have comb_in (σ1 : {v // q v} → X) (σ2 : {v // ¬ q v} → X) (v : V) (hv : q v) :
      e.symm (σ1, σ2) v = σ1 ⟨v, hv⟩ := by
    simp [e, Equiv.piEquivPiSubtypeProd, hv]
  have comb_out (σ1 : {v // q v} → X) (σ2 : {v // ¬ q v} → X) (v : V) (hv : ¬ q v) :
      e.symm (σ1, σ2) v = σ2 ⟨v, hv⟩ := by
    simp [e, Equiv.piEquivPiSubtypeProd, hv]
  have key_in (σ1 : {v // q v} → X) (σ2 : {v // ¬ q v} → X) (u : Fin n ⊕ V) (h : p u) :
      Sum.elim x (e.symm (σ1, σ2)) u =
        Sum.elim (x ∘ (partTerminals p).orderEmbOfFin rfl) σ1 (partVertex p u h) := by
    have := elim_partVertex p x (e.symm (σ1, σ2)) u h
    rw [← this]
    rcases u with i | v
    · rfl
    · simp only [partVertex, Sum.elim_inr]
      exact comb_in σ1 σ2 v h
  have key_out (σ1 : {v // q v} → X) (σ2 : {v // ¬ q v} → X) (u : Fin n ⊕ V) (h : ¬ p u) :
      Sum.elim x (e.symm (σ1, σ2)) u =
        Sum.elim (x ∘ (partTerminals (fun u => ¬ p u)).orderEmbOfFin rfl) σ2
          (partVertex (fun u => ¬ p u) u h) := by
    have := elim_partVertex (fun u => ¬ p u) x (e.symm (σ1, σ2)) u h
    rw [← this]
    rcases u with i | v
    · rfl
    · simp only [partVertex, Sum.elim_inr]
      exact comb_out σ1 σ2 v h
  simp only [gadgetValue]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr (univ_congr' _ _) fun σ1 _ =>
    Finset.sum_congr (univ_congr' _ _) fun σ2 _ => ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun e => p (G.src e))]
  congr 1
  · refine Finset.prod_congr rfl fun f _ => ?_
    rw [key_in σ1 σ2 _ f.2, key_in σ1 σ2 _ ((hp f.1).1 f.2)]
    rfl
  · refine Fintype.prod_equiv (Equiv.refl _) _ _ fun f => ?_
    have hd : ¬ p (G.dst f.1) := fun h => f.2 ((hp f.1).2 h)
    rw [key_out σ1 σ2 _ f.2, key_out σ1 σ2 _ hd]
    rfl

end Part

/-! ### The component of the first terminal -/

section Root

variable {n : ℕ} {V E : Type} (G : MultiGraph (Fin n ⊕ V) E)

/-- The relation of one edge, from its source to its target. -/
abbrev EdgeStep {W F : Type} (H : MultiGraph W F) : W → W → Prop :=
  fun a b => ∃ e, H.src e = a ∧ H.dst e = b

/-- The vertices joined to `r` by a chain of edges. -/
def JoinedTo (r : Fin n ⊕ V) : Fin n ⊕ V → Prop := fun u => Relation.EqvGen (EdgeStep G) r u

theorem joinedTo_closed (r : Fin n ⊕ V) : ∀ e, JoinedTo G r (G.src e) ↔ JoinedTo G r (G.dst e) :=
  fun e => ⟨fun h => h.trans _ _ _ (.rel _ _ ⟨e, rfl, rfl⟩),
    fun h => h.trans _ _ _ (.symm _ _ (.rel _ _ ⟨e, rfl, rfl⟩))⟩

/-- A closed set of vertices is a union of components. -/
theorem iff_of_eqvGen (p : Fin n ⊕ V → Prop) (hp : ∀ e, p (G.src e) ↔ p (G.dst e))
    {a b : Fin n ⊕ V} (h : Relation.EqvGen (EdgeStep G) a b) : p a ↔ p b := by
  induction h with
  | rel a b hab => obtain ⟨e, rfl, rfl⟩ := hab; exact hp e
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- Chains through vertices in a closed set survive in the part. -/
theorem eqvGen_partVertex (p : Fin n ⊕ V → Prop) (hp : ∀ e, p (G.src e) ↔ p (G.dst e))
    {u u' : Fin n ⊕ V} (h : Relation.EqvGen (EdgeStep G) u u') :
    ∀ (hu : p u) (hu' : p u'),
      Relation.EqvGen (EdgeStep (partGraph p G hp)) (partVertex p u hu) (partVertex p u' hu') := by
  induction h with
  | rel a b hab =>
    intro ha hb
    obtain ⟨e, rfl, rfl⟩ := hab
    exact .rel _ _ ⟨⟨e, ha⟩, rfl, rfl⟩
  | refl a => intro _ _; exact .refl _
  | symm a b _ ih => intro ha hb; exact .symm _ _ (ih hb ha)
  | trans a b c hab _ ih1 ih2 =>
    intro ha hc
    have hb : p b := (iff_of_eqvGen G p hp hab).1 ha
    exact .trans _ _ _ (ih1 ha hb) (ih2 hb hc)

/-- **The component of a vertex is connected.** -/
theorem isConnectedGraph_joinedTo (r : Fin n ⊕ V) :
    IsConnectedGraph (partGraph (JoinedTo G r) G (joinedTo_closed G r)) := by
  have base : ∀ w, Relation.EqvGen (EdgeStep (partGraph (JoinedTo G r) G (joinedTo_closed G r)))
      (partVertex (JoinedTo G r) r (.refl _)) w := by
    intro w
    obtain ⟨u, hu, rfl⟩ := partVertex_surjective (JoinedTo G r) w
    exact eqvGen_partVertex G _ _ hu _ _
  exact fun u v => (base u).symm _ _ |>.trans _ _ _ (base v)

end Root

/-! ### Roots of unity -/

section Roots

theorem isRootOfUnity_one : IsRootOfUnity (1 : Qbar) := ⟨1, one_pos, one_pow 1⟩

theorem IsRootOfUnity.mul' {z w : Qbar} (hz : IsRootOfUnity z) (hw : IsRootOfUnity w) :
    IsRootOfUnity (z * w) := by
  obtain ⟨a, ha, hza⟩ := hz
  obtain ⟨b, hb, hwb⟩ := hw
  refine ⟨a * b, Nat.mul_pos ha hb, ?_⟩
  rw [mul_pow, pow_mul, hza, one_pow, mul_comm a b, pow_mul, hwb, one_pow, one_mul]

theorem IsRootOfUnity.inv' {z : Qbar} (hz : IsRootOfUnity z) : IsRootOfUnity z⁻¹ := by
  obtain ⟨a, ha, hza⟩ := hz
  exact ⟨a, ha, by rw [inv_pow, hza, inv_one]⟩

theorem IsRootOfUnity.div' {z w : Qbar} (hz : IsRootOfUnity z) (hw : IsRootOfUnity w) :
    IsRootOfUnity (z / w) := by
  rw [div_eq_mul_inv]
  exact hz.mul' hw.inv'

theorem isRootOfUnity_iff_isOfFinOrder {z : Qbar} : IsRootOfUnity z ↔ IsOfFinOrder z :=
  ⟨fun ⟨n, hn, h⟩ => isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩,
    fun h => isOfFinOrder_iff_pow_eq_one.1 h⟩

/-- A function on a set with at most one point is torsion. -/
theorem isTorsion_of_subsingleton {I : Type} [Subsingleton I] (f : I → Qbar) : IsTorsion f := by
  intro i j _ hj
  rw [Subsingleton.elim i j, div_self hj]
  exact isRootOfUnity_one

/-- A scalar multiple of a torsion function is torsion. -/
theorem IsTorsion.smul {I : Type} {f : I → Qbar} (hf : IsTorsion f) (c : Qbar) :
    IsTorsion (c • f) := by
  intro i j hi hj
  simp only [Pi.smul_apply, smul_eq_mul] at hi hj ⊢
  have hc : c ≠ 0 := left_ne_zero_of_mul hi
  rw [mul_div_mul_left _ _ hc]
  exact hf i j (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj)

/-- A product of torsion functions of two lists of arguments is torsion. -/
theorem IsTorsion.mul_comp {I A B : Type} {g : A → Qbar} {h : B → Qbar} (hg : IsTorsion g)
    (hh : IsTorsion h) (a : I → A) (b : I → B) : IsTorsion fun x => g (a x) * h (b x) := by
  intro x y hx hy
  have e : g (a x) * h (b x) / (g (a y) * h (b y)) = (g (a x) / g (a y)) * (h (b x) / h (b y)) := by
    rw [mul_div_mul_comm]
  rw [e]
  exact (hg _ _ (left_ne_zero_of_mul hx) (left_ne_zero_of_mul hy)).mul'
    (hh _ _ (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy))

end Roots

/-! ### Splitting off the component of the first terminal -/

section First

variable {X : Type} [Fintype X] (M : X → X → Qbar)

/-- **Every gadget is a connected gadget containing its first terminal next to
a gadget on the other terminals**: its value is the product of the value of a
connected gadget, read on the terminals in a set `s` containing the first, and
of the value of a gadget, read on the terminals in a set `t` not containing
the first. -/
theorem exists_split {n : ℕ} (f : (Fin (n + 1) → X) → Qbar) (hf : IsGadgetValue M (n + 1) f) :
    ∃ s t : Finset (Fin (n + 1)), 0 ∈ s ∧ 0 ∉ t ∧
      ∃ (g : (Fin s.card → X) → Qbar) (h : (Fin t.card → X) → Qbar),
        IsConnectedGadgetValue M s.card g ∧ IsGadgetValue M t.card h ∧
          f = fun x => g (x ∘ s.orderEmbOfFin rfl) * h (x ∘ t.orderEmbOfFin rfl) := by
  obtain ⟨V, E, _, _, G, hd, rfl⟩ := hf
  let p := JoinedTo G (.inl 0)
  have hp := joinedTo_closed G (.inl 0)
  refine ⟨partTerminals p, partTerminals (fun u => ¬ p u), (mem_partTerminals p 0).2 (.refl _),
    fun h => (mem_partTerminals (fun u => ¬ p u) 0).1 h (.refl _), _, _,
    ⟨_, _, inferInstance, inferInstance, partGraph p G hp, nonempty_terminalDrawing_part p G hp hd,
      isConnectedGraph_joinedTo G _, rfl⟩,
    ⟨_, _, inferInstance, inferInstance, partGraph (fun u => ¬ p u) G (compl_closed p G hp),
      nonempty_terminalDrawing_part _ G _ hd, rfl⟩, ?_⟩
  funext x
  exact gadgetValue_eq_part_mul p G hp M x

theorem card_lt_of_zero_not_mem {n : ℕ} {t : Finset (Fin (n + 1))} (ht : 0 ∉ t) :
    t.card < n + 1 := by
  have : t ⊆ Finset.univ.erase 0 := fun i hi => Finset.mem_erase.2 ⟨fun h => ht (h ▸ hi), by simp⟩
  have := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  omega

theorem card_le_of_fin {n : ℕ} (s : Finset (Fin n)) : s.card ≤ n := by
  simpa using Finset.card_le_univ s

/-- **Torsion at connected gadgets is torsion at all gadgets**: if the values
of the connected gadgets with `k` terminals are torsion for `1 ≤ k ≤ n`, then
the value of every gadget with `n` terminals is torsion. -/
theorem isTorsion_of_connected (n : ℕ)
    (hc : ∀ k, 1 ≤ k → k ≤ n → ∀ f, IsConnectedGadgetValue M k f → IsTorsion f) :
    ∀ f, IsGadgetValue M n f → IsTorsion f := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf
  rcases n with _ | n
  · exact isTorsion_of_subsingleton f
  · obtain ⟨s, t, hs, ht, g, h, hg, hh, rfl⟩ := exists_split M f hf
    have hs1 : 1 ≤ s.card := Finset.card_pos.2 ⟨0, hs⟩
    have ht1 := card_lt_of_zero_not_mem ht
    exact (hc _ hs1 (card_le_of_fin s) g hg).mul_comp
      (ih _ ht1 (fun k hk hk' => hc k hk (by omega)) h hh) _ _

/-- **Finitely many lines at connected gadgets give finitely many lines at
all gadgets**: if for `1 ≤ k ≤ n` the values of the connected gadgets with `k`
terminals lie on finitely many lines, so do the values of the gadgets with
`n` terminals. -/
theorem hasFiniteLines_of_connected (n : ℕ)
    (hc : ∀ k, 1 ≤ k → k ≤ n → HasFiniteLines (IsConnectedGadgetValue M k)) :
    HasFiniteLines (IsGadgetValue M n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · refine ⟨{fun _ => 1}, fun f _ => ⟨_, Finset.mem_singleton_self _, f default, ?_⟩⟩
    funext x
    simp [Subsingleton.elim x default]
  · have h1 : ∀ k, ∃ S : Finset ((Fin k → X) → Qbar), 1 ≤ k → k ≤ n + 1 →
        ∀ g, IsConnectedGadgetValue M k g → ∃ F ∈ S, ∃ c : Qbar, g = c • F := by
      intro k
      by_cases hk : 1 ≤ k ∧ k ≤ n + 1
      · obtain ⟨S, hS⟩ := hc k hk.1 hk.2
        exact ⟨S, fun _ _ => hS⟩
      · exact ⟨∅, fun a b => absurd ⟨a, b⟩ hk⟩
    have h2 : ∀ k, ∃ S : Finset ((Fin k → X) → Qbar), k < n + 1 →
        ∀ g, IsGadgetValue M k g → ∃ F ∈ S, ∃ c : Qbar, g = c • F := by
      intro k
      by_cases hk : k < n + 1
      · obtain ⟨S, hS⟩ := ih k hk fun j hj hj' => hc j hj (by omega)
        exact ⟨S, fun _ => hS⟩
      · exact ⟨∅, fun a => absurd a hk⟩
    choose S1 hS1 using h1
    choose S2 hS2 using h2
    refine ⟨Finset.univ.biUnion fun s : Finset (Fin (n + 1)) =>
      Finset.univ.biUnion fun t : Finset (Fin (n + 1)) =>
        (S1 s.card ×ˢ S2 t.card).image fun FH =>
          fun x => FH.1 (x ∘ s.orderEmbOfFin rfl) * FH.2 (x ∘ t.orderEmbOfFin rfl), ?_⟩
    intro f hf
    obtain ⟨s, t, hs, ht, g, h, hg, hh, rfl⟩ := exists_split M f hf
    obtain ⟨F, hF, c1, rfl⟩ := hS1 s.card (Finset.card_pos.2 ⟨0, hs⟩) (card_le_of_fin s) g hg
    obtain ⟨H, hH, c2, rfl⟩ := hS2 t.card (card_lt_of_zero_not_mem ht) h hh
    refine ⟨_, Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨t,
      Finset.mem_univ _, Finset.mem_image.2 ⟨(F, H), Finset.mem_product.2 ⟨hF, hH⟩, rfl⟩⟩⟩,
      c1 * c2, ?_⟩
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end First

end SymPlGH.Classification
