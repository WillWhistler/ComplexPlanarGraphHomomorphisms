module

public import SymPlGH.Hardness.Ordinary.UndirectedBalance
public import SymPlGH.Problem.PromiseCore

/-!
# The undirected balance as a charge promise

The undirected balance of the ordinary sheet (`UndirectedPlaneValid`: at
every vertex the charges of the incident occurrences sum to zero, a loop
counted twice) satisfies the closure properties of a `ChargePromise`. A
two-terminal template carries a charge `n` when its undirected tally is `n`
at both terminals and zero inside (`CarriesU`): it then replaces an edge of
charge `n`, whose two ends each see `n`. The allowed cycle words are the
neutral ones, since a cycle word of charge `n` tallies `2n` at its corners.

* `tallyU`, `tallyU_insertFamily`, `tallyU_incidenceEquiv`: the undirected
  tally of a multigraph and of an insertion of two-terminal gadgets.
* `undirectedPromise`: the instance; `undirectedPromise_valid`.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open scoped Classical BigOperators

variable {V E : Type*} [Fintype E]

def PromiseUndirected.chargeAt (x v : V) (n : ℤ) : ℤ :=
  if x = v then n else 0
open PromiseUndirected

/-- The undirected tally: the charge of every occurrence at each of its ends. -/
def tallyU (G : MultiGraph V E) (charge : E → ℤ) (v : V) : ℤ :=
  ∑ e, (chargeAt (G.src e) v (charge e) + chargeAt (G.dst e) v (charge e))

/-- The undirected tally at a vertex is the sum of the charges at the edge ends incident to it, a
    loop counted twice. -/
theorem tallyU_eq_add (G : MultiGraph V E) (charge : E → ℤ) (v : V) :
    tallyU G charge v =
      ∑ e, ((if G.src e = v then charge e else 0) + (if G.dst e = v then charge e else 0)) := rfl

private theorem sum_chargeAt_image {X Y : Type*} [Fintype X] (f : X → Y)
    (x : X) (y : Y) (n : ℤ) :
    (∑ w : X, if f w = y then chargeAt x w n else 0) = chargeAt (f x) y n := by
  rw [Finset.sum_eq_single x]
  · simp [chargeAt]
  · intro w _ distinct
    simp [chargeAt, Ne.symm distinct]
  · simp

/-- Identifying vertices sums their tallies. -/
theorem tallyU_map {W : Type*} [Fintype V] (G : MultiGraph V E) (charge : E → ℤ) (f : V → W) (w : W) :
    tallyU (⟨f ∘ G.src, f ∘ G.dst⟩ : MultiGraph W E) charge w =
      ∑ v : V, if f v = w then tallyU G charge v else 0 := by
  unfold tallyU
  simp only [Function.comp_apply]
  calc
    _ = ∑ e : E, ∑ v : V,
        if f v = w then chargeAt (G.src e) v (charge e) +
          chargeAt (G.dst e) v (charge e) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      have split (a b : ℤ) (v : V) :
          (if f v = w then a + b else 0) =
            (if f v = w then a else 0) + (if f v = w then b else 0) := by
        by_cases same : f v = w <;> simp [same]
      simp_rw [split, Finset.sum_add_distrib, sum_chargeAt_image]
    _ = ∑ v : V, ∑ e : E,
        if f v = w then chargeAt (G.src e) v (charge e) +
          chargeAt (G.dst e) v (charge e) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases same : f v = w <;> simp [same]

/-- The two contributions of the replaced edge, one at each end. -/
def terminalChargeU {W : Type*} (q : ℤ) : Bool ⊕ W → ℤ :=
  Sum.elim (fun _ => q) (fun _ => 0)

/-- Inserting a family of balanced two-terminal gadgets keeps the undirected tallies of the old
    vertices and gives zero at the new ones. -/
theorem tallyU_insertFamily {W F : E → Type*} [∀ e, Fintype (W e)]
    [∀ e, Fintype (F e)] (G : MultiGraph V E) (K : ∀ e, TwoTerminal (W e) (F e))
    (charge : E → ℤ) (inside : ∀ e, F e → ℤ)
    (boundary : ∀ e (v : Bool ⊕ W e), tallyU (K e) (inside e) v = terminalChargeU (charge e) v)
    (w : V ⊕ Σ e, W e) :
    tallyU (G.insertFamily K) (fun e => inside e.1 e.2) w = w.elim (tallyU G charge) (fun _ => 0) := by
  have occurrence (e : E) :
      (∑ f : F e,
        (chargeAt (G.insertFamilyVertex e ((K e).src f)) w (inside e f) +
         chargeAt (G.insertFamilyVertex e ((K e).dst f)) w (inside e f))) =
      chargeAt (Sum.inl (G.src e)) w (charge e) +
        chargeAt (Sum.inl (G.dst e)) w (charge e) := by
    have expanded := tallyU_map (K e) (inside e) (G.insertFamilyVertex e) w
    conv_lhs at expanded => simp only [tallyU, Function.comp_apply]
    rw [expanded, Fintype.sum_sum_type]
    simp only [boundary, insertFamilyVertex, Fintype.sum_bool, ite_self,
      Finset.sum_const_zero, add_zero, chargeAt, terminalChargeU, Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> omega
  unfold tallyU
  rw [Fintype.sum_sigma]
  simp only [insertFamily, occurrence]
  cases w <;> simp [chargeAt]

/-- An incidence equivalence of multigraphs preserves undirected tallies of compatible charges. -/
theorem tallyU_incidenceEquiv {V' E' : Type*} [Fintype E']
    {G : MultiGraph V E} {H : MultiGraph V' E'} (e : IncidenceEquiv G H)
    (charge : E → ℤ) (charge' : E' → ℤ) (read : ∀ i, charge' (e.edge i) = charge i)
    (v : V) : tallyU H charge' (e.vertex v) = tallyU G charge v := by
  unfold tallyU
  symm
  apply Fintype.sum_equiv e.edge
  intro i
  simp only [e.src_eq, e.dst_eq, e.vertex.apply_eq_iff_eq, read, chargeAt]

end PlanarHom.MultiGraph

namespace SymPlGH.Hardness.Ordinary

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.EdgeSubstitution PlanarHom.FixedGadgetNetwork PlanarHom.FiniteLabelLookupMachines
open scoped Classical BigOperators

variable {b : ℕ}

/-- The undirected balance read on the multigraph of a valid code. -/
theorem undirectedChargeBalanced_iff_tallyU (g : MixedCode) (valid : g.Valid b 0)
    (charge : Fin b → ℤ) :
    UndirectedChargeBalanced charge g.edges ↔
      ∀ v, tallyU (g.toMultiGraph valid) (fun e => encodedEdgeCharge charge (g.edges.get e)) v = 0 := by
  have atVertex (v : Fin g.vertices) :
      undirectedTally charge g.edges v.val =
        tallyU (g.toMultiGraph valid) (fun e => encodedEdgeCharge charge (g.edges.get e)) v := by
    have word : g.edges = List.ofFn (fun e : Fin g.edges.length => g.edges[e.val]) :=
      List.ofFn_getElem.symm
    unfold undirectedTally
    rw [tallyU_eq_add]
    conv_lhs => rw [word, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Function.comp_apply, toMultiGraph, Fin.ext_iff, List.get_eq_getElem]
  constructor
  · intro balanced v
    rw [← atVertex]
    exact balanced v.val
  · intro balanced v
    by_cases old : v < g.vertices
    · have := balanced ⟨v, old⟩
      rw [← atVertex] at this
      exact this
    · unfold undirectedTally
      have zero : ∀ e ∈ g.edges, ((if e.1 = v then encodedEdgeCharge charge e else 0) +
          (if e.2.1 = v then encodedEdgeCharge charge e else 0)) = 0 := by
        intro e he
        have bounds := valid.1 e he
        have src : e.1 ≠ v := fun eq => old (eq ▸ bounds.1)
        have dst : e.2.1 ≠ v := fun eq => old (eq ▸ bounds.2.1)
        rw [ite_eq_right src, ite_eq_right dst, add_zero]
      rw [List.map_congr_left zero]
      simp

/-- A template carries the charge `n` when its undirected tally is `n` at
both terminals and zero at every private vertex. -/
def CarriesU {bt : ℕ} (t : Template) (hb : t.boundary = 2) (ht : t.code.Valid bt 0)
    (charge : Fin bt → ℤ) (n : ℤ) : Prop :=
  ∀ v, tallyU (t.edgeGadget hb ht) (fun e => encodedEdgeCharge charge (t.edges.get e)) v =
    terminalChargeU n v

/-- A coloured two-terminal graph whose undirected tally is the terminal charge carries that
    charge. -/
theorem ofColoredTwoTerminal_carriesU {p e : ℕ}
    (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin b) (charge : Fin b → ℤ) (n : ℤ)
    (balance : ∀ v, tallyU G (charge ∘ label) v = terminalChargeU n v) :
    CarriesU (ofColoredTwoTerminal G label) rfl (ofColoredTwoTerminal_valid G label) charge n := by
  let T := ofColoredTwoTerminal G label
  let numbered := coloredEdgeTemplateIncidence (ut := 0) G label
  have read (i : Fin e) : encodedEdgeCharge charge (T.edges.get (numbered.edge i)) =
      charge (label i) := by
    have labelRead : (T.edges.get (numbered.edge i)).2.2 = (label i).val := by
      simp [T, numbered, coloredEdgeTemplateIncidence, IncidenceEquiv.trans,
        ofColoredTwoTerminal, ofColoredFinGraph, ofColoredFinGraphIncidenceEquiv,
        reindexEquiv, List.get_eq_getElem]
      rfl
    unfold encodedEdgeCharge
    rw [labelRead]
    exact dite_eq_left (label i).isLt
  intro w
  obtain ⟨v, rfl⟩ := numbered.vertex.surjective w
  change tallyU (T.edgeGadget rfl (ofColoredTwoTerminal_valid G label))
    (fun i => encodedEdgeCharge charge (T.edges.get i)) (numbered.vertex v) =
      terminalChargeU n (numbered.vertex v)
  rw [tallyU_incidenceEquiv numbered (charge ∘ label) _ read, balance v]
  have fixed : numbered.vertex v = v := by
    change (T.terminalVertices rfl).symm ((T.terminalVertices rfl) v) = v
    exact (T.terminalVertices rfl).symm_apply_apply v
  exact congrArg (terminalChargeU n) fixed.symm

/-- A coloured two-terminal graph with charge-zero labels carries charge zero. -/
theorem carriesU_neutral {p e : ℕ} (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin b)
    (charge : Fin b → ℤ) (neutral : ∀ i, charge (label i) = 0) :
    CarriesU (ofColoredTwoTerminal G label) rfl (ofColoredTwoTerminal_valid G label) charge 0 := by
  apply ofColoredTwoTerminal_carriesU G label charge 0
  intro v
  simp only [tallyU_eq_add, Function.comp_apply, neutral, ite_self, add_zero, Finset.sum_const_zero]
  rcases v with u | w <;> rfl

/-- A single edge labelled `j` carries the charge of `j`. -/
theorem carriesU_single (charge : Fin b → ℤ) (j : Fin b) :
    CarriesU (ofColoredTwoTerminal singleFinEdge (fun _ => j)) rfl
      (ofColoredTwoTerminal_valid singleFinEdge (fun _ => j)) charge (charge j) := by
  apply ofColoredTwoTerminal_carriesU singleFinEdge (fun _ => j) charge (charge j)
  rintro (p | absurd)
  · cases p <;> simp [tallyU_eq_add, singleFinEdge, terminalChargeU]
  · exact absurd.elim0

/-- Substituting templates that carry the source charges preserves undirected plane validity. -/
theorem undirectedPlaneValid_substitute {bt : ℕ} (ts : List Template)
    (ht : ∀ t ∈ ts, t.code.Valid bt 0) (hb : ∀ t ∈ ts, t.boundary = 2)
    (sourceCharge : Fin ts.length → ℤ) (charge : Fin bt → ℤ)
    (plane : ∀ t (mem : t ∈ ts), TwoTerminal.PlanarEdgeGadget (t.edgeGadget (hb t mem) (ht t mem)))
    (boundary : ∀ l : Fin ts.length,
      CarriesU (ts.get l) (hb _ (List.get_mem _ l)) (ht _ (List.get_mem _ l)) charge (sourceCharge l))
    (g : MixedCode) (hg : UndirectedPlaneValid sourceCharge g) :
    UndirectedPlaneValid charge (EdgeSubstitution.substitute ts g) := by
  obtain ⟨planar, balance⟩ := hg
  have valid := planar.1
  refine ⟨substitute_planarValid ts ht hb plane g planar, ?_⟩
  let incidence := substitutionIncidence ts ht hb g valid
  let original := g.toMultiGraph valid
  let gadgets := selectedGadget ts ht hb g valid
  let inside (e : Fin g.edges.length) (f : Fin (selected ts g e).edges.length) :=
    encodedEdgeCharge charge ((selected ts g e).edges.get f)
  let old_charge (e : Fin g.edges.length) := encodedEdgeCharge sourceCharge (g.edges.get e)
  have carries (e : Fin g.edges.length) :
      CarriesU (selected ts g e) (hb _ (selected_mem ts g valid e))
        (ht _ (selected_mem ts g valid e)) charge (old_charge e) := by
    let l : Fin ts.length := ⟨(g.edges.get e).2.2, (valid.1 _ (List.get_mem _ _)).2.2⟩
    have selection : selected ts g e = ts.get l := by
      unfold selected gateTemplate gate
      exact List.getD_eq_getElem _ _ l.isLt
    have portCharge : old_charge e = sourceCharge l := by
      exact dite_eq_left l.isLt
    have transport (t : Template) (mem : t ∈ ts) (eq : t = ts.get l) :
        CarriesU t (hb t mem) (ht t mem) charge (sourceCharge l) := by
      subst t
      exact boundary l
    rw [portCharge]
    exact transport _ (selected_mem ts g valid e) selection
  have edgeRead (a : Σ e : Fin g.edges.length, Fin (selected ts g e).edges.length) :
      encodedEdgeCharge charge ((EdgeSubstitution.substitute ts g).edges.get (incidence.edge a)) =
        inside a.1 a.2 := by
    change encodedEdgeCharge charge ((EdgeSubstitution.substitute ts g).edges.get
      (substitutionEdges ts g a)) = _
    rw [get_substitutionEdges]
    rfl
  rw [undirectedChargeBalanced_iff_tallyU _ (substitute_valid ts ht hb g valid)]
  intro v
  obtain ⟨w, rfl⟩ := incidence.vertex.surjective v
  rw [tallyU_incidenceEquiv incidence _ _ edgeRead]
  change tallyU (original.insertFamily gadgets) (fun a => inside a.1 a.2) w = 0
  rw [tallyU_insertFamily original gadgets old_charge inside (fun e v => (carries e) v)]
  cases w with
  | inl v => exact (undirectedChargeBalanced_iff_tallyU g valid sourceCharge).mp balance v
  | inr _ => rfl

/-- Relabelling a valid graph along a map of labels preserves undirected plane validity. -/
theorem undirectedPlaneValid_relabelBinary {a : ℕ} (ρ : Fin a → Fin b) (charge : Fin b → ℤ) {g : MixedCode}
    (h : UndirectedPlaneValid (charge ∘ ρ) g) :
    UndirectedPlaneValid charge (g.relabelBinary (finTable ρ)) := by
  obtain ⟨planar, balance⟩ := h
  refine ⟨relabelBinary_planar (finTable ρ) planar (lookup_finTable_lt ρ), fun v => ?_⟩
  have read : ∀ e ∈ g.edges, encodedEdgeCharge charge (e.1, e.2.1, lookup (finTable ρ) e.2.2) =
      encodedEdgeCharge (charge ∘ ρ) e := by
    intro e he
    have bound := (planar.1.1 e he).2.2
    let label : Fin a := ⟨e.2.2, bound⟩
    have eq : lookup (finTable ρ) e.2.2 = (ρ label).val := lookup_finTable ρ label
    simp only [Function.comp_apply, encodedEdgeCharge, eq, dite_eq_left bound,
      dite_eq_left (ρ label).isLt]
    rfl
  have := balance v
  unfold undirectedTally at this ⊢
  simp only [relabelBinary, List.map_map]
  refine Eq.trans ?_ this
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply, read e he]

private theorem sum_repeatSelected_of_zero {A : Type} (test : A → Bool) (weight : A → ℤ) (n : ℕ)
    (xs : List A) (neutral : ∀ x ∈ xs, test x = true → weight x = 0) :
    ((repeatSelected test n xs).map weight).sum = (xs.map weight).sum := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    have smaller := ih fun y hy => neutral y (List.mem_cons_of_mem _ hy)
    cases chosen : test x with
    | false => simp [repeatSelected_cons, chosen, smaller]
    | true =>
      have zero := neutral x List.mem_cons_self chosen
      simp [repeatSelected_cons, chosen, smaller, zero]

/-- Replacing a charge-zero label by parallel copies preserves undirected plane validity. -/
theorem undirectedPlaneValid_parallel_neutral {charge : Fin b → ℤ} {g : MixedCode}
    (h : UndirectedPlaneValid charge g) (selected : Fin b) (neutral : charge selected = 0)
    (copies : ℕ) : UndirectedPlaneValid charge (g.parallelLabel selected.val copies) := by
  obtain ⟨planar, balance⟩ := h
  refine ⟨planar.parallelLabel selected.val copies, fun v => ?_⟩
  have := balance v
  unfold undirectedTally at this ⊢
  refine Eq.trans ?_ this
  apply sum_repeatSelected_of_zero
  intro e _ hsel
  have label : e.2.2 = selected.val := of_decide_eq_true hsel
  have read : encodedEdgeCharge charge e = 0 := by
    simp only [encodedEdgeCharge, label, dite_eq_left selected.isLt, neutral]
  simp only [read, ite_self, add_zero]

/-- A cofacial value of neutral labels and neutral cycle words gives a
template carrying charge zero. -/
theorem exists_carriesUTemplate_of_placedBinaryValue {C K : Type} [Fintype C] [Field K] {t : ℕ}
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ)
    (sides : Fin t → Fin 3 → Fin b) (neutralSides : ∀ l i, charge (sides l i) = 0)
    (A : Matrix C C K)
    (placed : SymPlGH.MixedTriangles.PlacedBinaryValue {X | ∃ l, charge l = 0 ∧ M l = X}
      (Set.range (SymPlGH.MixedTriangles.Code.cycleTable M sides)) A) :
    ∃ (T : Template) (ht : T.code.Valid b 0) (hb : T.boundary = 2) (c : Kˣ),
      TwoTerminal.PlanarEdgeGadget (T.edgeGadget hb ht) ∧
      CarriesU T hb ht charge 0 ∧ A = (c : K) • templateInteraction T M Fin.elim0 := by
  obtain ⟨a, u, B, U, binary, ternary, g, pin, valid, D, c, outer, table⟩ := placed
  choose label neutral binaryRead using binary
  choose which ternaryRead using ternary
  let word (r : Fin u) := sides (which r)
  have binaryEq : B = M ∘ label := (funext binaryRead).symm
  have ternaryEq : U = SymPlGH.MixedTriangles.Code.cycleTable M word := (funext ternaryRead).symm
  let G := SymPlGH.MixedTriangles.expandedTwoTerminal (g.src valid) (g.dst valid) (g.ports valid) pin
  let weight := g.expandedOccurrenceLabel valid label word
  let vertex := Fintype.equivFin {v : Fin g.vertices // v ∉ Set.range pin}
  let edge := Fintype.equivFin
    (SymPlGH.MixedTriangles.IncidenceEdge (Fin g.binary.length) (Fin g.triangles.length))
  let H := G.reindexInternal vertex edge
  let colours := weight ∘ edge.symm
  let T := ofColoredTwoTerminal H colours
  have plane : TwoTerminal.PlanarEdgeGadget G :=
    SymPlGH.MixedTriangles.expandedTwoTerminal_planar _ _ _ _ D outer
  have placedH := G.reindexInternal_planar vertex edge plane
  have zero (i) : charge (colours i) = 0 := by
    change charge (g.expandedOccurrenceLabel valid label word (edge.symm i)) = 0
    rcases edge.symm i with x | p
    · exact neutral _
    · exact neutralSides _ _
  refine ⟨T, ofColoredTwoTerminal_valid H colours, rfl, c,
    ofColoredTwoTerminal_planar H colours placedH, carriesU_neutral H colours charge zero, ?_⟩
  rw [table, binaryEq, ternaryEq, templateInteraction_colored]
  have same := TwoTerminal.coloredSignature_reindexInternal G vertex edge (M ∘ weight) (fun _ => 1)
  have formula :
      TwoTerminal.coloredSignature H (fun j => M (colours j)) (fun _ => 1) =
        TwoTerminal.coloredSignature G (M ∘ weight) (fun _ => 1) := same
  rw [formula]
  congr 1
  ext x y
  exact g.pinnedValue_eq_expandedSignature valid label word M pin x y

/-- **The undirected balance is a charge promise.** -/
def undirectedPromise : ChargePromise where
  valid charge g := UndirectedPlaneValid charge g
  planar h := h.1
  relabel ρ charge _ h := undirectedPlaneValid_relabelBinary ρ charge h
  parallel_neutral h selected neutral copies := undirectedPlaneValid_parallel_neutral h selected neutral copies
  Carries t hb ht charge n := CarriesU t hb ht charge n
  substitute ts ht hb sourceCharge charge plane boundary g hg :=
    undirectedPlaneValid_substitute ts ht hb sourceCharge charge plane boundary g hg
  carries_single charge j := carriesU_single charge j
  carries_neutral G label charge neutral := carriesU_neutral G label charge neutral
  SidesOK w := ∀ l i, w l i = 0
  placedTemplate M charge sides neutralSides A placed :=
    exists_carriesUTemplate_of_placedBinaryValue M charge sides neutralSides A placed

end SymPlGH.Hardness.Ordinary
