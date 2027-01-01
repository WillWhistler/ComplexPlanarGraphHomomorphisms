module

public import SymPlGH.Problem.HolantNetworkSlots
public import SymPlGH.Problem.DrawnTemplateValue
public import SymPlGH.Problem.Balanced.BalancedColourPullback

/-!
# Undirected charge tallies of the compiled gate network

The undirected tally of a vertex is the total charge of the edge occurrences
at it, a loop counted twice (`listTally` on an edge word, `graphTally` on a
graph). The tally of the compiled network at a vertex is the sum over the
gates of the tallies of their template vertices printed there
(`listTally_compile`, `listTally_template`). For the gate network of a code,
with templates of zero tally at private vertices and tally `κ` at every port,
`κ` depending only on the side, the tally at the variable of a Holant edge is
the sum of the two side values (`listTally_network`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open SymPlGH.OrderedGateFamily SymPlGH.FlattenBlocks SymPlGH.Statement
open scoped Classical BigOperators

variable {b : ℕ}

/-- The undirected tally of an edge word at the vertex number `v`. -/
def listTally (charge : Fin b → ℤ) (edges : List (ℕ × (ℕ × ℕ))) (v : ℕ) : ℤ :=
  (edges.map fun e =>
    (if e.1 = v then encodedEdgeCharge charge e else 0) +
      (if e.2.1 = v then encodedEdgeCharge charge e else 0)).sum

/-- The undirected tally of a graph at a vertex. -/
def graphTally {V E : Type} [Fintype E] (G : MultiGraph V E) (wt : E → ℤ) (x : V) : ℤ :=
  ∑ e, ((if G.src e = x then wt e else 0) + (if G.dst e = x then wt e else 0))

/-- Reindexing a graph keeps the tally at corresponding vertices. -/
theorem graphTally_reindex {V E W F : Type} [Fintype E] [Fintype F] (G : MultiGraph V E) (wt : E → ℤ)
    (v : V ≃ W) (e : E ≃ F) (x : V) :
    graphTally (G.reindex v e) (wt ∘ e.symm) (v x) = graphTally G wt x := by
  unfold graphTally
  refine (Fintype.sum_equiv e.symm _ _ (fun f => ?_)).symm.symm
  simp [MultiGraph.reindex, v.injective.eq_iff]

/-- After adding port stems of weight `t`, the tally at each new stem vertex is `t`. -/
theorem graphTally_stem_new {n : ℕ} {V E : Type} [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (wt : E → ℤ) (t : ℤ) (i : Fin n) :
    graphTally (portStemGraph G) (Sum.elim wt fun _ => t) (.inl i) = t := by
  unfold graphTally
  rw [Fintype.sum_sum_type]
  simp [portStemGraph, Finset.sum_ite_eq']

/-- After adding port stems of weight `t`, the tally at an old boundary vertex is its old tally
    plus `t`. -/
theorem graphTally_stem_old {n : ℕ} {V E : Type} [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (wt : E → ℤ) (t : ℤ) (i : Fin n) :
    graphTally (portStemGraph G) (Sum.elim wt fun _ => t) (.inr (.inl i)) = graphTally G wt (.inl i) + t := by
  unfold graphTally
  rw [Fintype.sum_sum_type]
  simp [portStemGraph, Finset.sum_ite_eq']
  convert rfl

/-- Adding port stems does not change the tally at a private vertex. -/
theorem graphTally_stem_private {n : ℕ} {V E : Type} [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (wt : E → ℤ) (t : ℤ) (x : V) :
    graphTally (portStemGraph G) (Sum.elim wt fun _ => t) (.inr (.inr x)) = graphTally G wt (.inr x) := by
  unfold graphTally
  rw [Fintype.sum_sum_type]
  simp [portStemGraph]
  convert rfl

/-- The tally of a drawn template at its vertices. -/
abbrev templateTally {n : ℕ} (charge : Fin b → ℤ) (D : DrawnTemplate b n) :
    Fin n ⊕ Fin D.privateCount → ℤ :=
  graphTally D.graph fun j => charge (D.label j)

/-- The tally of a concatenation is the sum of the tallies. -/
theorem listTally_append (charge : Fin b → ℤ) (xs ys : List (ℕ × (ℕ × ℕ))) (v : ℕ) :
    listTally charge (xs ++ ys) v = listTally charge xs v + listTally charge ys v := by
  simp [listTally]

/-- The tally of a flattened family is the sum of the tallies. -/
theorem listTally_flatten_ofFn (charge : Fin b → ℤ) {m : ℕ} (f : Fin m → List (ℕ × (ℕ × ℕ))) (v : ℕ) :
    listTally charge (List.ofFn f).flatten v = ∑ g, listTally charge (f g) v := by
  induction m with
  | zero => simp [listTally]
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, listTally_append, ih, Fin.sum_univ_succ]

/-- The tally of a printed template occurrence. -/
theorem listTally_template {n : ℕ} (charge : Fin b → ℤ) (D : DrawnTemplate b n) (offset : ℕ)
    (ports : List ℕ) (v : ℕ) :
    listTally charge (D.template.edges.map (remapEdge D.template offset ports)) v =
      ∑ x, if Sum.elim (fun i : Fin n => ports.getD i.val 0) (fun p => offset + p.val) x = v then
        templateTally charge D x else 0 := by
  let φ := Sum.elim (fun i : Fin n => ports.getD i.val 0) (fun p : Fin D.privateCount => offset + p.val)
  have hedges : D.template.edges = List.ofFn fun j => ((finSumFinEquiv (D.graph.src j)).val,
      (finSumFinEquiv (D.graph.dst j)).val, (D.label j).val) := rfl
  rw [hedges, List.map_ofFn]
  unfold listTally
  rw [List.map_ofFn, List.sum_ofFn]
  have hcharge (j : Fin D.edgeCount) (x y : ℕ) :
      encodedEdgeCharge charge (x, y, (D.label j).val) = charge (D.label j) := by
    simp [encodedEdgeCharge, (D.label j).isLt]
  have key : ∀ (y : Fin n ⊕ Fin D.privateCount) (c : ℤ),
      (∑ a, if φ a = v then (if y = a then c else 0) else 0) = if φ y = v then c else 0 := by
    intro y c
    rw [Finset.sum_eq_single y]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  simp only [Function.comp_apply, remapEdge, DrawnTemplate.remapVertex_finSum, hcharge]
  unfold templateTally graphTally
  simp only [Finset.sum_add_distrib]
  have split : ∀ (f g : Fin n ⊕ Fin D.privateCount → ℤ),
      (∑ x, if φ x = v then f x + g x else 0) =
        (∑ x, if φ x = v then f x else 0) + ∑ x, if φ x = v then g x else 0 := by
    intro f g
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have pull : ∀ y : Fin D.edgeCount → Fin n ⊕ Fin D.privateCount,
      (∑ x, if φ x = v then ∑ j, (if y j = x then charge (D.label j) else 0) else 0) =
        ∑ j, if φ (y j) = v then charge (D.label j) else 0 := by
    intro y
    calc _ = ∑ x, ∑ j, (if φ x = v then (if y j = x then charge (D.label j) else 0) else 0) :=
          Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      _ = ∑ j, ∑ x, (if φ x = v then (if y j = x then charge (D.label j) else 0) else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => key (y j) _
  change _ = ∑ x, if φ x = v then _ else 0
  rw [split, pull D.graph.src, pull D.graph.dst]

/-- The tally of a remapped template at a vertex is the sum of the template tallies over the
    template vertices that are remapped to it. -/
theorem listTally_template_eq {n : ℕ} (charge : Fin b → ℤ) (t : Template) (D : DrawnTemplate b n)
    (ht : t = D.template) (offset : ℕ) (ports : List ℕ) (v : ℕ) :
    listTally charge (t.edges.map (remapEdge t offset ports)) v =
      ∑ x, if Sum.elim (fun i : Fin n => ports.getD i.val 0) (fun p => offset + p.val) x = v then
        templateTally charge D x else 0 := by
  subst ht; exact listTally_template charge D offset ports v

/-- The tally of the compiled network at a vertex is the tally of the base edges plus the tallies
    of the edges of all gates. -/
theorem listTally_compile (charge : Fin b → ℤ) (ts : List Template) (base : MixedCode) (gates : List Gate)
    (v : ℕ) :
    listTally charge (compile ts ⟨base, gates⟩).edges v =
      listTally charge base.edges v + ∑ g, listTally charge (gateEdges ts base.vertices gates g) v := by
  rw [compile_edges_eq, listTally_append, listTally_flatten_ofFn]

variable {L Rn : ℕ} {arL : Fin L → ℕ} {arR : Fin Rn → ℕ}
variable (TL : (i : Fin L) → DrawnTemplate b (arL i)) (TR : (i : Fin Rn) → DrawnTemplate b (arR i))
variable (code : RawCode) (fits : Fits arL arR code)
variable (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1)
variable (rightCount : ∀ x : Fin code.edgeCount, (sidePorts code.right).count x = 1)

/-- A gate is a left gate exactly when its index is below the number of left templates. -/
theorem gateIndex_lt_iff (g : Fin (net L 0 [] code).gates.length) :
    (gateIndex (family arL arR TL TR) (net L 0 [] code) (valid TL TR 0 [] code fits (by simp)) g).val < L ↔
      gateSide 0 [] code g = false := by
  have hl := gates_length (L := L) 0 [] code
  change (net L 0 [] code).gates[g].1 < L ↔ _
  simp only [gateSide, decide_eq_false_iff_not, not_le]
  by_cases h : g.val < code.left.length
  · rw [show (net L 0 [] code).gates[g] = (net L 0 [] code).gates[g.val] from rfl,
      gate_left (L := L) 0 [] code g.val h]
    simp only [rowGate, zero_add, h, iff_true]
    obtain ⟨hlab, _⟩ := fits.1 _ (List.getElem_mem h)
    exact hlab
  · have hr : g.val - code.left.length < code.right.length := by have := g.isLt; omega
    have key := gate_right (L := L) 0 [] code (g.val - code.left.length) hr (by have := g.isLt; omega)
    have key2 : (net L 0 [] code).gates[g.val] = rowGate L 0 code.right[g.val - code.left.length] := by
      convert key using 2; omega
    rw [show (net L 0 [] code).gates[g] = (net L 0 [] code).gates[g.val] from rfl, key2]
    simp only [rowGate, h, iff_false, not_lt]
    omega

include fits leftCount rightCount in
/-- **The tallies of the compiled gate network of a code.** -/
theorem listTally_network (charge : Fin b → ℤ) (κ : Bool → ℤ)
    (hfam : ∀ k : Fin (L + Rn), (∀ p, templateTally charge (family arL arR TL TR k).2 (.inr p) = 0) ∧
      ∀ i, templateTally charge (family arL arR TL TR k).2 (.inl i) = if k.val < L then κ false else κ true)
    (v : ℕ) :
    listTally charge (compile (templates (family arL arR TL TR)) (net L 0 [] code)).edges v =
      if v < code.edgeCount then κ false + κ true else 0 := by
  let T := family arL arR TL TR
  let w := net L 0 [] code
  let hv := valid TL TR 0 [] code fits (by simp)
  change listTally charge (compile (templates T) ⟨w.base, w.gates⟩).edges v = _
  rw [listTally_compile]
  have hbase : listTally charge w.base.edges v = 0 := by simp [listTally, w, network]
  rw [hbase, zero_add]
  have hgate (g : Fin w.gates.length) : listTally charge (gateEdges (templates T) w.base.vertices w.gates g) v =
      ∑ i : Fin (arity T w hv g), if (slotDart TL TR 0 [] code fits (by simp) ⟨g, i⟩).1.val = v then
        κ (gateSide 0 [] code g) else 0 := by
    unfold gateEdges
    rw [listTally_template_eq charge _ (T (gateIndex T w hv g)).2 (gateTemplate_eq T w hv g),
      Fintype.sum_sum_type]
    have priv : (∑ p : Fin (T (gateIndex T w hv g)).2.privateCount,
        (if Sum.elim (fun i : Fin (arity T w hv g) => w.gates[g].2.getD i.val 0)
          (fun p => w.base.vertices + offset (privateWidth (templates T) w.gates) g + p.val) (.inr p) = v then
          templateTally charge (T (gateIndex T w hv g)).2 (.inr p) else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro p _
      rw [(hfam _).1 p]; simp
    rw [priv, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hfam _).2 i]
    have hport : w.gates[g].2.getD i.val 0 = (slotDart TL TR 0 [] code fits (by simp) ⟨g, i⟩).1.val := by
      have := printedPorts_eq TL TR 0 [] code fits (by simp) g i
      simp only [zero_add] at this
      exact this
    simp only [Sum.elim_inl, hport]
    congr 1
    by_cases hs : gateSide 0 [] code g = false
    · have hlt := (gateIndex_lt_iff TL TR code fits g).mpr hs
      simp only [hs]
      exact ite_eq_left_iff.mpr fun h => absurd hlt h
    · have hn : ¬ (gateIndex T w hv g).val < L := fun h => hs ((gateIndex_lt_iff TL TR code fits g).mp h)
      simp only [Bool.not_eq_false] at hs
      simp only [hs]
      exact ite_eq_right_iff.mpr fun h => absurd h hn
  simp only [hgate]
  rw [← Fintype.sum_sigma (fun s : Slots TL TR 0 [] code fits (by simp) =>
    if (slotDart TL TR 0 [] code fits (by simp) s).1.val = v then κ (gateSide 0 [] code s.1) else 0)]
  refine (Fintype.sum_equiv (slotEquiv TL TR 0 [] code fits (by simp) leftCount rightCount)
    _ (fun d : Dart code => if d.1.val = v then κ d.2 else 0) (fun s => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  by_cases hv' : v < code.edgeCount
  · simp only [hv', ↓reduceIte]
    rw [Finset.sum_eq_single ⟨v, hv'⟩]
    · simp [add_comm]
    · intro e _ he
      have : e.val ≠ v := fun h => he (Fin.ext h)
      simp [this]
    · simp
  · simp only [hv', ↓reduceIte]
    apply Finset.sum_eq_zero; intro e _
    have : e.val ≠ v := fun h => hv' (h ▸ e.isLt)
    simp [this]

end SymPlGH.HolantNetwork
