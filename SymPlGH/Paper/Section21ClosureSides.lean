module

public import SymPlGH.Paper.IsingTorus.Torus
public import SymPlGH.Structure.Tools.Specialization
public import SymPlGH.Problem.Actual.ActualTypedBinaryComposition
public import SymPlGH.Problem.Actual.ActualCrossTranspose
public import SymPlGH.Problem.Actual.ActualCrossConstant
public import SymPlGH.Problem.Marked.MarkedBoundaryReadout
public import PlanarHom.PlanarHeterogeneousGadgetInsertion
public import PlanarHom.PlanarCofacialAugmentation
public import PlanarHom.FisherLeafAttachments

/-!
# Lemma 21.1 for the gadgets with sides of a block

Situation (a) of Section 21: the binary gadget values between the two sides of a block. A gadget
with sides is a plane two-terminal graph with a side at every vertex and every edge between the
two sides. Its value with a binary on every edge and a weight at every vertex is a polynomial in
the entries of these tensors, of degree one in each.

* `slot_closure`: the slot argument of the proof of Lemma 21.1: a value that is a polynomial in
  the entries of the tensors in its slots, and a limit when every slot holds a scalar multiple of
  a gadget value, is a limit when every slot holds a limit.
* `substitute`: the gadget `H e` put in every edge `e` of `G`; it is a plane two-terminal graph
  (`planarEdgeGadget_substitute`) with the value of `G` with the values of the `H e` on its edges
  (`edgeValue_substitute`).
* `withPendantLeaves`: a pendant edge at every vertex (`planarEdgeGadget_withPendantLeaves`,
  `edgeValue_withPendantLeaves`).
* `unaryCone`: the gadget values with one terminal on a side, and their scalar multiples.
* `limits_of_sides`: **Lemma 21.1, first assertion, in situation (a).**
* `closure_of_sides_gadget_values`: **Lemma 21.1 in situation (a)**, both assertions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.SidesClosure

open SymPlGH MvPolynomial PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal SymPlGH.Structure.Tools
open scoped BigOperators Classical

/-! ### The slot argument -/

section Slots

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {J : ι → Type*} {L : Type*}

/-- The value at the slot contents `x` of a polynomial `P` in the entries of the slots. -/
def slotValue (P : L → MvPolynomial (Σ i, J i) K) (x : ∀ i, J i → K) : L → K :=
  fun l => eval (fun v => x v.1 v.2) (P l)

/-- **The slot argument.** If the value is a limit whenever every slot holds a member of `S i`,
it is a limit whenever every slot holds a member of the closure of `S i`. -/
theorem slot_closure (P : L → MvPolynomial (Σ i, J i) K) (S : ∀ i, Set (J i → K))
    (T : Set (L → K)) (base : ∀ x : ∀ i, J i → K, (∀ i, x i ∈ S i) → slotValue P x ∈ polynomialClosure T)
    (x : ∀ i, J i → K) (hx : ∀ i, x i ∈ polynomialClosure (S i)) :
    slotValue P x ∈ polynomialClosure T := by
  suffices h : ∀ s : Finset ι, ∀ x : ∀ i, J i → K, (∀ i ∈ s, x i ∈ polynomialClosure (S i)) →
      (∀ i ∉ s, x i ∈ S i) → slotValue P x ∈ polynomialClosure T from
    h Finset.univ x (fun i _ => hx i) (fun i hi => (hi (Finset.mem_univ i)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun x _ hS => base x fun i => hS i (Finset.notMem_empty i)
  | insert j s hj ih =>
    intro x hin hout
    -- the value as a polynomial in the entries of the slot `j`, the others fixed
    let g : (Σ i, J i) → MvPolynomial (J j) K := fun v =>
      if h : v.1 = j then X (cast (congrArg J h) v.2) else C (x v.1 v.2)
    let Q : L → MvPolynomial (J j) K := fun l => bind₁ g (P l)
    have read (y : J j → K) : polynomialTupleMap Q y = slotValue P (Function.update x j y) := by
      funext l
      simp only [polynomialTupleMap, Q, slotValue]
      change eval₂Hom (RingHom.id K) y (bind₁ g (P l)) = eval₂Hom (RingHom.id K) _ (P l)
      rw [eval₂Hom_bind₁]
      refine congrArg (fun f => eval₂Hom (RingHom.id K) f (P l)) (funext fun v => ?_)
      obtain ⟨i, c⟩ := v
      by_cases h : i = j
      · subst h
        simp [g]
      · simp [g, h, Function.update_of_ne h]
    have inS : polynomialTupleMap Q '' S j ⊆ polynomialClosure T := by
      rintro _ ⟨y, hy, rfl⟩
      rw [read]
      refine ih _ (fun i hi => ?_) (fun i hi => ?_)
      · have hij : i ≠ j := fun e => hj (e ▸ hi)
        rw [Function.update_of_ne hij]
        exact hin i (Finset.mem_insert_of_mem hi)
      · by_cases hij : i = j
        · subst hij
          simpa using hy
        · rw [Function.update_of_ne hij]
          exact hout i (by simp [hij, hi])
    have := polynomialTupleMap_closure_image Q (S j) ⟨x j, hin j (Finset.mem_insert_self j s), rfl⟩
    rw [read, Function.update_eq_self] at this
    have := polynomialClosure_mono inS this
    rwa [polynomialClosure_idempotent] at this

end Slots

/-! ### Gadgets in the edges of a gadget -/

section Substitute

variable {V E : Type} {W F : E → Type}

/-- The value of a two-terminal graph with a matrix on every edge and a weight at every private
vertex. -/
def edgeValue {C K : Type} [Fintype C] [CommRing K] [Fintype V] [Fintype E]
    (G : TwoTerminal V E) (ω : V → C → K) (M : E → C → C → K) (x y : C) : K :=
  ∑ a : V → C, (∏ v, ω v (a v)) * ∏ e, M e (extend x y a (G.src e)) (extend x y a (G.dst e))

/-- The vertex `z` of the gadget in the edge `e`, read in the substituted graph. -/
def placeVertex (G : TwoTerminal V E) (e : E) : Bool ⊕ W e → Bool ⊕ (V ⊕ Σ e, W e)
  | .inl false => Sum.map id Sum.inl (G.src e)
  | .inl true => Sum.map id Sum.inl (G.dst e)
  | .inr w => .inr (.inr ⟨e, w⟩)

/-- **The gadget `H e` put in every edge `e` of `G`.** -/
def substitute (G : TwoTerminal V E) (H : ∀ e, TwoTerminal (W e) (F e)) :
    TwoTerminal (V ⊕ Σ e, W e) (Σ e, F e) where
  src p := placeVertex G p.1 ((H p.1).src p.2)
  dst p := placeVertex G p.1 ((H p.1).dst p.2)

/-- The colour of a placed vertex. -/
theorem extend_placeVertex {C : Type} (G : TwoTerminal V E) (x y : C) (a : V → C)
    (b : (Σ e, W e) → C) (e : E) (z : Bool ⊕ W e) :
    extend x y (Sum.elim a b) (placeVertex G e z) =
      extend (extend x y a (G.src e)) (extend x y a (G.dst e)) (fun w => b ⟨e, w⟩) z := by
  rcases z with (_ | _) | w
  · show extend x y (Sum.elim a b) (Sum.map id Sum.inl (G.src e)) = extend x y a (G.src e)
    rcases G.src e with (_ | _) | v <;> rfl
  · show extend x y (Sum.elim a b) (Sum.map id Sum.inl (G.dst e)) = extend x y a (G.dst e)
    rcases G.dst e with (_ | _) | v <;> rfl
  · rfl

/-- The vertex relabelling between the insertion into `G` with its terminal edge and the
substituted graph with its terminal edge. -/
def substituteVertexEquiv (W : E → Type) :
    (Bool ⊕ V) ⊕ (Σ x : E ⊕ Unit, Sum.elim W (fun _ => Empty) x) ≃ Bool ⊕ (V ⊕ Σ e, W e) where
  toFun
    | .inl (.inl b) => .inl b
    | .inl (.inr v) => .inr (.inl v)
    | .inr ⟨.inl e, w⟩ => .inr (.inr ⟨e, w⟩)
    | .inr ⟨.inr _, w⟩ => (w : Empty).elim
  invFun
    | .inl b => .inl (.inl b)
    | .inr (.inl v) => .inl (.inr v)
    | .inr (.inr ⟨e, w⟩) => .inr ⟨.inl e, w⟩
  left_inv := by
    rintro ((_ | _) | ⟨_ | _, w⟩)
    · rfl
    · rfl
    · rfl
    · exact (w : Empty).elim
  right_inv := by
    rintro (_ | _ | ⟨_, _⟩) <;> rfl

/-- The edge relabelling between the insertion into `G` with its terminal edge and the
substituted graph with its terminal edge. -/
def substituteEdgeEquiv (F : E → Type) :
    (Σ x : E ⊕ Unit, Sum.elim F (fun _ => PUnit) x) ≃ (Σ e, F e) ⊕ Unit where
  toFun
    | ⟨.inl e, f⟩ => .inl ⟨e, f⟩
    | ⟨.inr _, _⟩ => .inr ()
  invFun
    | .inl ⟨e, f⟩ => ⟨.inl e, f⟩
    | .inr _ => ⟨.inr (), PUnit.unit⟩
  left_inv := by
    rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by
    rintro (⟨_, _⟩ | _) <;> rfl

/-- The gadgets of the edges together with a single edge for the terminal edge. -/
def withTerminalEdge (H : ∀ e, TwoTerminal (W e) (F e)) :
    ∀ x : E ⊕ Unit, TwoTerminal (Sum.elim W (fun _ => Empty) x) (Sum.elim F (fun _ => PUnit) x)
  | .inl e => H e
  | .inr _ => singleEdge

theorem substituteVertexEquiv_place (G : TwoTerminal V E) (e : E) (z : Bool ⊕ W e) :
    substituteVertexEquiv (V := V) W
        ((G.withEdge (Sum.inl false) (Sum.inl true)).insertFamilyVertex (W := Sum.elim W (fun _ => Empty))
          (Sum.inl e) z) = placeVertex G e z := by
  rcases z with (_ | _) | w
  · show substituteVertexEquiv W (Sum.inl (G.src e)) = Sum.map id Sum.inl (G.src e)
    rcases G.src e with (_ | _) | v <;> rfl
  · show substituteVertexEquiv W (Sum.inl (G.dst e)) = Sum.map id Sum.inl (G.dst e)
    rcases G.dst e with (_ | _) | v <;> rfl
  · rfl

/-- The substituted graph is a plane two-terminal graph. -/
theorem planarEdgeGadget_substitute [Finite V] [Finite E] [∀ e, Finite (W e)] [∀ e, Finite (F e)]
    (G : TwoTerminal V E) (H : ∀ e, TwoTerminal (W e) (F e)) (hG : PlanarEdgeGadget G)
    (hH : ∀ e, PlanarEdgeGadget (H e)) : PlanarEdgeGadget (substitute G H) := by
  apply planarEdgeGadget_of_withEdge_planar
  obtain ⟨d, hd⟩ := hG
  have p0 : (G.withEdge (Sum.inl false) (Sum.inl true)).Planar := hd.withEdge_planar (by simp)
  have : ∀ x : E ⊕ Unit, Finite (Sum.elim W (fun _ => Empty) x) := by
    rintro (e | u) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have : ∀ x : E ⊕ Unit, Finite (Sum.elim F (fun _ => PUnit) x) := by
    rintro (e | u) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have hH' : ∀ x, PlanarEdgeGadget (withTerminalEdge H x) := by
    rintro (e | u)
    · exact hH e
    · exact TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget
  have p1 := p0.insertFamily (withTerminalEdge H) hH'
  let i : IncidenceEquiv ((G.withEdge (Sum.inl false) (Sum.inl true)).insertFamily (withTerminalEdge H))
      ((substitute G H).withEdge (Sum.inl false) (Sum.inl true)) :=
    { vertex := substituteVertexEquiv W
      edge := substituteEdgeEquiv F
      src_eq := by
        rintro ⟨e | u, f⟩
        · exact (substituteVertexEquiv_place G e ((H e).src f)).symm
        · rfl
      dst_eq := by
        rintro ⟨e | u, f⟩
        · exact (substituteVertexEquiv_place G e ((H e).dst f)).symm
        · rfl }
  exact i.planar_iff.mp p1

theorem sum_sumArrow_elim {α β γ M : Type} [AddCommMonoid M] {_ : Fintype (α ⊕ β → γ)} [Fintype (α → γ)]
    [Fintype (β → γ)] (f : (α ⊕ β → γ) → M) :
    ∑ c, f c = ∑ a : α → γ, ∑ b : β → γ, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β γ) _ _ (fun c => by
    congr 1
    funext u
    cases u <;> rfl)

theorem sum_sigmaArrow {γ M : Type} [AddCommMonoid M] {_ : Fintype ((Σ e, W e) → γ)}
    [Fintype (∀ e, W e → γ)] (g : ((Σ e, W e) → γ) → M) :
    ∑ b, g b = ∑ β : ∀ e, W e → γ, g (fun p => β p.1 p.2) :=
  Fintype.sum_equiv (Equiv.piCurry (fun e (_ : W e) => γ)) _ _ (fun _ => rfl)

variable {C K : Type} [Fintype C] [CommRing K] [Fintype V] [Fintype E] [∀ e, Fintype (W e)]
  [∀ e, Fintype (F e)]

/-- The value of the substituted graph is the value of `G` with the values of the gadgets on
its edges. -/
theorem edgeValue_substitute (G : TwoTerminal V E) (H : ∀ e, TwoTerminal (W e) (F e))
    (ω : V → C → K) (ωH : ∀ e, W e → C → K) (N : C → C → K) (x y : C) :
    edgeValue (substitute G H) (Sum.elim ω (fun p => ωH p.1 p.2)) (fun _ => N) x y =
      edgeValue G ω (fun e => edgeValue (H e) (ωH e) (fun _ => N)) x y := by
  unfold edgeValue
  rw [sum_sumArrow_elim]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_sigmaArrow, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Fintype.prod_sum_type, Fintype.prod_sigma, Sum.elim_inl, Sum.elim_inr, substitute]
  have read (e : E) (z : Bool ⊕ W e) :
      extend x y (Sum.elim a (fun p => β p.1 p.2)) (placeVertex G e z) =
        extend (extend x y a (G.src e)) (extend x y a (G.dst e)) (β e) z :=
    extend_placeVertex G x y a (fun p => β p.1 p.2) e z
  simp only [read, Finset.prod_mul_distrib]
  ring

end Substitute

/-! ### A pendant edge at every vertex -/

section Leaves

variable {V E : Type}

/-- A pendant edge from every vertex `u` (terminals included) to a new private vertex, the leaf
`inr (inr u)`. -/
def withPendantLeaves (G : TwoTerminal V E) : TwoTerminal (V ⊕ (Bool ⊕ V)) (E ⊕ (Bool ⊕ V)) where
  src := Sum.elim (fun e => Sum.map id Sum.inl (G.src e)) (fun u => Sum.map id Sum.inl u)
  dst := Sum.elim (fun e => Sum.map id Sum.inl (G.dst e)) (fun u => Sum.inr (Sum.inr u))

/-- The edge relabelling between the leaves added to `G` with its terminal edge and the graph
with leaves with its terminal edge. -/
def leavesEdgeEquiv (E L : Type) : (E ⊕ Unit) ⊕ L ≃ (E ⊕ L) ⊕ Unit where
  toFun
    | .inl (.inl e) => .inl (.inl e)
    | .inl (.inr _) => .inr ()
    | .inr u => .inl (.inr u)
  invFun
    | .inl (.inl e) => .inl (.inl e)
    | .inl (.inr u) => .inr u
    | .inr _ => .inl (.inr ())
  left_inv := by rintro ((_ | _) | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

theorem sumAssoc_inl (u : Bool ⊕ V) {L : Type} :
    Equiv.sumAssoc Bool V L (Sum.inl u) = Sum.map id Sum.inl u := by
  rcases u with b | v <;> rfl

/-- The graph with leaves is a plane two-terminal graph. -/
theorem planarEdgeGadget_withPendantLeaves [Fintype V] [Finite E] (G : TwoTerminal V E)
    (hG : PlanarEdgeGadget G) : PlanarEdgeGadget (withPendantLeaves G) := by
  apply planarEdgeGadget_of_withEdge_planar
  obtain ⟨d, hd⟩ := hG
  have p0 : (G.withEdge (Sum.inl false) (Sum.inl true)).Planar := hd.withEdge_planar (by simp)
  have p1 := p0.addLeaves (I := Bool ⊕ V) id (fun _ => true)
  let i : IncidenceEquiv ((G.withEdge (Sum.inl false) (Sum.inl true)).addLeaves (I := Bool ⊕ V) id
      (fun _ => true)) ((withPendantLeaves G).withEdge (Sum.inl false) (Sum.inl true)) :=
    { vertex := Equiv.sumAssoc Bool V (Bool ⊕ V)
      edge := leavesEdgeEquiv E (Bool ⊕ V)
      src_eq := by
        rintro ((e | _) | u)
        · exact (sumAssoc_inl (G.src e)).symm
        · rfl
        · exact (sumAssoc_inl u).symm
      dst_eq := by
        rintro ((e | _) | u)
        · exact (sumAssoc_inl (G.dst e)).symm
        · rfl
        · rfl }
  exact i.planar_iff.mp p1

variable {C K : Type} [Fintype C] [CommRing K] [Fintype V] [Fintype E]

/-- The value of a two-terminal graph with a weight at every vertex, terminals included. -/
def fullValue (G : TwoTerminal V E) (ω : Bool ⊕ V → C → K) (M : E → C → C → K) (x y : C) : K :=
  ∑ a : V → C, (∏ u, ω u (extend x y a u)) * ∏ e, M e (extend x y a (G.src e)) (extend x y a (G.dst e))

/-- The value of the graph with leaves: the leaf of `u` with the weight `ωL u` and the matrix
`U u` on its pendant edge gives the weight `z ↦ ∑ y', ωL u y' U u z y'` at `u`. -/
theorem edgeValue_withPendantLeaves (G : TwoTerminal V E) (ωV : V → C → K) (ωL : Bool ⊕ V → C → K)
    (M : E → C → C → K) (U : Bool ⊕ V → C → C → K) (x y : C) :
    edgeValue (withPendantLeaves G) (Sum.elim ωV ωL) (Sum.elim M U) x y =
      fullValue G (fun u z => Sum.elim (fun _ _ => 1) ωV u z * ∑ y', ωL u y' * U u z y') M x y := by
  unfold edgeValue fullValue
  rw [sum_sumArrow_elim]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hm (b : Bool ⊕ V → C) (u : Bool ⊕ V) :
      extend x y (Sum.elim a b) (Sum.map id Sum.inl u) = extend x y a u := by
    rcases u with (_ | _) | v <;> rfl
  have h1 (b : Bool ⊕ V → C) : ∏ w : V ⊕ (Bool ⊕ V), Sum.elim ωV ωL w (Sum.elim a b w) =
      (∏ v, ωV v (a v)) * ∏ u, ωL u (b u) := Fintype.prod_sum_type _
  have h2 (b : Bool ⊕ V → C) : ∏ k : E ⊕ (Bool ⊕ V), Sum.elim M U k
      (extend x y (Sum.elim a b) ((withPendantLeaves G).src k))
      (extend x y (Sum.elim a b) ((withPendantLeaves G).dst k)) =
      (∏ e, M e (extend x y a (G.src e)) (extend x y a (G.dst e))) *
        ∏ u, U u (extend x y a u) (b u) := by
    rw [Fintype.prod_sum_type]
    simp only [withPendantLeaves, Sum.elim_inl, Sum.elim_inr, hm]
    rfl
  have h3 : ∏ u : Bool ⊕ V, (Sum.elim (fun _ _ => (1 : K)) ωV u (extend x y a u) *
      ∑ y', ωL u y' * U u (extend x y a u) y') =
      (∏ v, ωV v (a v)) * ∏ u : Bool ⊕ V, ∑ y', ωL u y' * U u (extend x y a u) y' := by
    rw [Finset.prod_mul_distrib, Fintype.prod_sum_type (fun u => Sum.elim (fun _ _ => (1 : K)) ωV u
      (extend x y a u))]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul]
    rfl
  simp_rw [h1, h2]
  rw [h3, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

end Leaves

/-! ### Situation (a): the gadgets with sides of a block -/

section Block

open PlanarCounting.Statement SymPlGH.TypedPendant SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData PlanarHom.PrescribedDomains

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

theorem actualBinaryValue_eq_edgeValue {s t : Fin 2} (A : ActualBipartiteBinary s t) (x y : Fin (l+r)) :
    D.actualBinaryValue A x y = edgeValue A.graph
      (fun i => PrescribedDomains.indicator (R := F.K) (Dom (A.privateTag i))) (fun _ i j => D.nativeTable i j) x y := by
  unfold actualBinaryValue nativeBinaryValue
  simp only [PlanarHom.TypedGadgetAppend.coloredDomainInteraction, edgeValue]
  exact Finset.sum_congr (by ext a; simp only [Finset.mem_univ]) (fun _ _ => rfl)

theorem actualBinaryValue_ofFinite_eq {V E : Type} [Fintype V] [Fintype E] {s t : Fin 2}
    (A : TwoTerminal V E) (tag : V → Fin 2) (plane : A.PlanarEdgeGadget)
    (cross : ∀ e, extend s t tag (A.src e) ≠ extend s t tag (A.dst e)) (x y : Fin (l+r)) :
    D.actualBinaryValue (ActualBipartiteBinary.ofFinite A tag plane cross) x y =
      edgeValue A (fun v => PrescribedDomains.indicator (R := F.K) (Dom (tag v))) (fun _ i j => D.nativeTable i j) x y := by
  rw [actualBinaryValue_eq_edgeValue]
  exact weightedBinaryInteraction_reindex A (Fintype.equivFin V) (Fintype.equivFin E)
    (fun v => PrescribedDomains.indicator (R := F.K) (Dom (tag v))) (Matrix.of D.nativeTable) x y

variable {K : Type} [Field K] (σ : Qbar →+* K)

/-- **The gadget values with one terminal** on the side `s`, with their scalar multiples: the
values `x ↦ ∑_y A(x, y)` of the binary gadgets `A` from the side `s` to the other side with the
second terminal summed over its side. -/
def unaryCone (s : Fin 2) : Set (Dom s → K) :=
  Set.range fun p : K × ActualBipartiteBinary s (1 - s) => fun x =>
    p.1 * ∑ y : Dom (1 - s), σ (F.intoQbar (D.actualBinaryValue p.2 x.val y.val))

/-- A tensor on a side, extended by zero to all colours. -/
def onSideOf {s : Fin 2} (w : Dom s → K) (z : Fin (l+r)) : K :=
  if h : z ∈ Dom s then w ⟨z, h⟩ else 0

/-- A binary between two sides, extended by zero to all pairs of colours. -/
def onSides {s t : Fin 2} (w : Dom s × Dom t → K) (z z' : Fin (l+r)) : K :=
  if h : z ∈ Dom s ∧ z' ∈ Dom t then w (⟨z, h.1⟩, ⟨z', h.2⟩) else 0

/-- **The value of a gadget with sides** `G` (terminals on the sides `s` and `t`, a side `tag v`
at every private vertex) with the binary `w e` on every edge `e` and the weight `ω u` at every
vertex `u`, terminals included: the private vertices take the colours of their sides. -/
def sidesValue {s t : Fin 2} {V E : Type} [Fintype V] [Fintype E] (G : TwoTerminal V E)
    (tag : V → Fin 2)
    (w : ∀ e, Dom (extend s t tag (G.src e)) × Dom (extend s t tag (G.dst e)) → K)
    (ω : ∀ u, Dom (extend s t tag u) → K) (xy : Dom s × Dom t) : K :=
  ∑ a : V → Fin (l+r), (∏ v, PrescribedDomains.indicator (R := K) (Dom (tag v)) (a v)) *
    ((∏ u, onSideOf (ω u) (extend xy.1.val xy.2.val a u)) *
      ∏ e, onSides (w e) (extend xy.1.val xy.2.val a (G.src e)) (extend xy.1.val xy.2.val a (G.dst e)))

theorem sum_indicator_mul {n : ℕ} {R : Type} [CommRing R] (S : Set (Fin n)) (f : Fin n → R) :
    ∑ z, PrescribedDomains.indicator (R := R) S z * f z = ∑ z : S, f z.val := by
  classical
  calc ∑ z, PrescribedDomains.indicator (R := R) S z * f z = ∑ z ∈ Finset.univ.filter (· ∈ S), f z := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun z _ => by
          by_cases h : z ∈ S <;> simp [PrescribedDomains.indicator, h]
    _ = ∑ z : S, f z.val := Finset.sum_subtype _ (by simp) _

theorem extend_map_inl {α V L : Type} (s t : α) (tag : V → α) (g : L → α) (u : Bool ⊕ V) :
    extend s t (Sum.elim tag g) (Sum.map id Sum.inl u) = extend s t tag u := by
  rcases u with (_ | _) | v <;> rfl

theorem extend_mem_of_indicator {V : Type} [Fintype V] {s t : Fin 2} (tag : V → Fin 2)
    (xy : Dom s × Dom t) (a : V → Fin (l+r)) (live : ∀ v, a v ∈ Dom (tag v)) (u : Bool ⊕ V) :
    extend xy.1.val xy.2.val a u ∈ Dom (extend s t tag u) := by
  rcases u with (_ | _) | v
  · exact xy.1.property
  · exact xy.2.property
  · exact live v

/-- **The base case of the slot argument**: with a scalar multiple of a binary gadget value on
every edge and of a gadget value with one terminal at every vertex, the value of a gadget with
sides is a scalar multiple of a binary gadget value. The gadget is `G` with a pendant edge at
every vertex and the gadgets put in all edges. -/
theorem sidesValue_mem_gadgetCone {s t : Fin 2} {V E : Type} [Fintype V] [Fintype E]
    (G : TwoTerminal V E) (plane : PlanarEdgeGadget G) (tag : V → Fin 2)
    (B : ∀ e, ActualBipartiteBinary (extend s t tag (G.src e)) (extend s t tag (G.dst e)))
    (cB : E → K) (A : ∀ u, ActualBipartiteBinary (extend s t tag u) (1 - extend s t tag u))
    (cA : Bool ⊕ V → K) :
    sidesValue G tag
      (fun e xy => cB e * σ (F.intoQbar (D.actualBinaryValue (B e) xy.1.val xy.2.val)))
      (fun u x => cA u * ∑ y : Dom (1 - extend s t tag u),
        σ (F.intoQbar (D.actualBinaryValue (A u) x.val y.val))) ∈ gadgetCone D σ s t := by
  let tag1 : V ⊕ (Bool ⊕ V) → Fin 2 := Sum.elim tag (fun u => 1 - extend s t tag u)
  let gad : E ⊕ (Bool ⊕ V) → Σ st : Fin 2 × Fin 2, ActualBipartiteBinary st.1 st.2 :=
    Sum.elim (fun e => ⟨(extend s t tag (G.src e), extend s t tag (G.dst e)), B e⟩)
      (fun u => ⟨(extend s t tag u, 1 - extend s t tag u), A u⟩)
  let H : ∀ i, TwoTerminal (Fin (gad i).2.privateVertices) (Fin (gad i).2.edges) :=
    fun i => (gad i).2.graph
  let G2 := substitute (withPendantLeaves G) H
  let tag2 : (V ⊕ (Bool ⊕ V)) ⊕ (Σ i, Fin (gad i).2.privateVertices) → Fin 2 :=
    Sum.elim tag1 (fun p => (gad p.1).2.privateTag p.2)
  have plane2 : PlanarEdgeGadget G2 :=
    planarEdgeGadget_substitute _ H (planarEdgeGadget_withPendantLeaves G plane) (fun i => (gad i).2.plane)
  have cross2 : ∀ p, extend s t tag2 (G2.src p) ≠ extend s t tag2 (G2.dst p) := by
    rintro ⟨i, f⟩
    change extend s t (Sum.elim tag1 _) (placeVertex (W := fun i => Fin (gad i).2.privateVertices) (withPendantLeaves G) i ((H i).src f)) ≠
      extend s t (Sum.elim tag1 _) (placeVertex (W := fun i => Fin (gad i).2.privateVertices) (withPendantLeaves G) i ((H i).dst f))
    rw [extend_placeVertex, extend_placeVertex]
    rcases i with e | u
    · simp only [withPendantLeaves, Sum.elim_inl]
      rw [extend_map_inl, extend_map_inl]
      exact (B e).cross f
    · simp only [withPendantLeaves, Sum.elim_inr]
      rw [extend_map_inl]
      exact (A u).cross f
  let final : ActualBipartiteBinary s t := ActualBipartiteBinary.ofFinite G2 tag2 plane2 cross2
  let φ : F.K →+* K := σ.comp F.intoQbar
  -- the value of the final gadget
  have value (x y : Fin (l+r)) : D.actualBinaryValue final x y =
      fullValue G (fun u z => Sum.elim (fun _ _ => 1) (fun v => PrescribedDomains.indicator (R := F.K) (Dom (tag v))) u z *
        ∑ y', PrescribedDomains.indicator (R := F.K) (Dom (1 - extend s t tag u)) y' * D.actualBinaryValue (A u) z y')
        (fun e i j => D.actualBinaryValue (B e) i j) x y := by
    rw [actualBinaryValue_ofFinite_eq]
    have w2 : (fun v => PrescribedDomains.indicator (R := F.K) (Dom (tag2 v))) =
        Sum.elim (fun v => PrescribedDomains.indicator (R := F.K) (Dom (tag1 v)))
          (fun p => (fun i (w : Fin (gad i).2.privateVertices) =>
            PrescribedDomains.indicator (R := F.K) (Dom ((gad i).2.privateTag w))) p.1 p.2) := by
      funext v
      rcases v with v | v <;> rfl
    rw [w2, show G2 = substitute (withPendantLeaves G) H from rfl]
    have hs := edgeValue_substitute (K := F.K) (withPendantLeaves G) H
      (fun v => PrescribedDomains.indicator (R := F.K) (Dom (tag1 v)))
      (fun i w => PrescribedDomains.indicator (R := F.K) (Dom ((gad i).2.privateTag w)))
      (fun i j => D.nativeTable i j) x y
    refine Eq.trans ?_ (hs.trans ?_)
    · rfl
    have inner : (fun i => edgeValue (H i) (fun w => PrescribedDomains.indicator (R := F.K) (Dom ((gad i).2.privateTag w)))
        (fun _ i j => D.nativeTable i j)) =
        Sum.elim (fun e => fun i j => D.actualBinaryValue (B e) i j)
          (fun u => fun i j => D.actualBinaryValue (A u) i j) := by
      funext i x y
      rcases i with e | u
      · exact (actualBinaryValue_eq_edgeValue D (B e) x y).symm
      · exact (actualBinaryValue_eq_edgeValue D (A u) x y).symm
    have w1 : (fun v => PrescribedDomains.indicator (R := F.K) (Dom (tag1 v))) =
        Sum.elim (fun v => PrescribedDomains.indicator (R := F.K) (Dom (tag v)))
          (fun u => PrescribedDomains.indicator (R := F.K) (Dom (1 - extend s t tag u))) := by
      funext v
      rcases v with v | v <;> rfl
    rw [inner, w1, edgeValue_withPendantLeaves]
  refine ⟨⟨(∏ e, cB e) * ∏ u, cA u, final⟩, funext fun xy => ?_⟩
  change (∏ e, cB e) * (∏ u, cA u) * φ (D.actualBinaryValue final xy.1.val xy.2.val) = _
  rw [value]
  unfold fullValue sidesValue
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases live : ∀ v, a v ∈ Dom (tag v)
  · have mem := extend_mem_of_indicator tag xy a live
    have ind1 : ∏ v, PrescribedDomains.indicator (R := K) (Dom (tag v)) (a v) = 1 :=
      Finset.prod_eq_one fun v _ => by simp [PrescribedDomains.indicator, live v]
    have side (u : Bool ⊕ V) : onSideOf (fun x : Dom (extend s t tag u) => cA u * ∑ y : Dom (1 - extend s t tag u),
        σ (F.intoQbar (D.actualBinaryValue (A u) x.val y.val))) (extend xy.1.val xy.2.val a u) =
        cA u * φ (∑ y', PrescribedDomains.indicator (R := F.K) (Dom (1 - extend s t tag u)) y' *
          D.actualBinaryValue (A u) (extend xy.1.val xy.2.val a u) y') := by
      rw [sum_indicator_mul, map_sum]
      simp [onSideOf, mem u, φ]
    have weight (u : Bool ⊕ V) : φ (Sum.elim (fun _ _ => 1) (fun v => PrescribedDomains.indicator (R := F.K) (Dom (tag v))) u
        (extend xy.1.val xy.2.val a u) * ∑ y', PrescribedDomains.indicator (R := F.K) (Dom (1 - extend s t tag u)) y' *
          D.actualBinaryValue (A u) (extend xy.1.val xy.2.val a u) y') =
        φ (∑ y', PrescribedDomains.indicator (R := F.K) (Dom (1 - extend s t tag u)) y' *
          D.actualBinaryValue (A u) (extend xy.1.val xy.2.val a u) y') := by
      rcases u with b | v
      · simp
      · have hv : extend xy.1.val xy.2.val a (Sum.inr v) = a v := rfl
        simp [PrescribedDomains.indicator, hv, live v]
    have edge (e : E) : onSides (fun xy' : Dom (extend s t tag (G.src e)) × Dom (extend s t tag (G.dst e)) =>
        cB e * σ (F.intoQbar (D.actualBinaryValue (B e) xy'.1.val xy'.2.val)))
        (extend xy.1.val xy.2.val a (G.src e)) (extend xy.1.val xy.2.val a (G.dst e)) =
        cB e * φ (D.actualBinaryValue (B e) (extend xy.1.val xy.2.val a (G.src e))
          (extend xy.1.val xy.2.val a (G.dst e))) := by
      simp [onSides, mem (G.src e), mem (G.dst e), φ]
    have wone : ∏ u, φ (Sum.elim (fun _ _ => (1 : F.K))
        (fun v => PrescribedDomains.indicator (R := F.K) (Dom (tag v))) u (extend xy.1.val xy.2.val a u)) = 1 := by
      refine Finset.prod_eq_one fun u _ => ?_
      rcases u with b | v
      · simp
      · have hv : extend xy.1.val xy.2.val a (Sum.inr v) = a v := rfl
        simp [PrescribedDomains.indicator, hv, live v]
    simp only [ind1, one_mul, side, edge, map_mul, map_prod, Finset.prod_mul_distrib, wone]
    ring
  · push Not at live
    obtain ⟨v, hv⟩ := live
    have ind0 : ∏ v, PrescribedDomains.indicator (R := K) (Dom (tag v)) (a v) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [PrescribedDomains.indicator, hv])
    have w0 : ∏ u, Sum.elim (fun _ _ => (1 : F.K)) (fun v => PrescribedDomains.indicator (R := F.K) (Dom (tag v))) u
        (extend xy.1.val xy.2.val a u) * ∑ y', PrescribedDomains.indicator (R := F.K) (Dom (1 - extend s t tag u)) y' *
          D.actualBinaryValue (A u) (extend xy.1.val xy.2.val a u) y' = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (Sum.inr v)) (by
        have hv' : extend xy.1.val xy.2.val a (Sum.inr v) = a v := rfl
        simp [PrescribedDomains.indicator, hv', hv])
    rw [ind0, w0]
    simp

/-- The slot polynomial of the value of a gadget with sides. -/
def sidesSlotType {s t : Fin 2} {V E : Type} (G : TwoTerminal V E) (tag : V → Fin 2) :
    E ⊕ (Bool ⊕ V) → Type :=
  Sum.elim (fun e => Dom (extend s t tag (G.src e)) × Dom (extend s t tag (G.dst e)))
    (fun u => Dom (extend s t tag u))

/-- The value of a gadget with sides as a polynomial in the entries of the tensors in its slots. -/
def sidesPolynomial {s t : Fin 2} {V E : Type} [Fintype V] [Fintype E] (G : TwoTerminal V E)
    (tag : V → Fin 2) (xy : Dom s × Dom t) :
    MvPolynomial (Σ i, sidesSlotType (l := l) (r := r) (s := s) (t := t) G tag i) K :=
  ∑ a : V → Fin (l+r), MvPolynomial.C (∏ v, PrescribedDomains.indicator (R := K) (Dom (tag v)) (a v)) *
    ((∏ u, (if h : extend xy.1.val xy.2.val a u ∈ Dom (extend s t tag u) then
        X ⟨Sum.inr u, ⟨_, h⟩⟩ else 0)) *
      ∏ e, (if h : extend xy.1.val xy.2.val a (G.src e) ∈ Dom (extend s t tag (G.src e)) ∧
          extend xy.1.val xy.2.val a (G.dst e) ∈ Dom (extend s t tag (G.dst e)) then
        X ⟨Sum.inl e, (⟨_, h.1⟩, ⟨_, h.2⟩)⟩ else 0))

theorem slotValue_sidesPolynomial {s t : Fin 2} {V E : Type} [Fintype V] [Fintype E]
    (G : TwoTerminal V E) (tag : V → Fin 2) (x : ∀ i, sidesSlotType (l := l) (r := r) (s := s) (t := t) G tag i → K) :
    slotValue (sidesPolynomial (l := l) (r := r) (K := K) G tag) x =
      sidesValue G tag (fun e => x (Sum.inl e)) (fun u => x (Sum.inr u)) := by
  funext xy
  simp only [slotValue, sidesPolynomial, sidesValue, map_sum, map_mul, map_prod, eval_C]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  · refine Finset.prod_congr rfl fun u _ => ?_
    unfold onSideOf
    split_ifs <;> simp
  · refine Finset.prod_congr rfl fun e _ => ?_
    unfold onSides
    split_ifs <;> simp

/-- **Lemma 21.1, first assertion, in situation (a).** Let `G` be a gadget with sides of the
block: a plane two-terminal graph with its terminals on the sides `s` and `t`, a side `tag v` at
every private vertex and every edge between the two sides. If every edge `e` carries a limit of
binary gadget values of its own kind (from the side of its first end to the side of its second
end) and every vertex `u`, terminals included, a limit of gadget values with one terminal on its
side, then the value of `G` is a limit of binary gadget values from `s` to `t`. -/
theorem limits_of_sides {s t : Fin 2} {V E : Type} [Fintype V] [Fintype E]
    (G : TwoTerminal V E) (plane : PlanarEdgeGadget G) (tag : V → Fin 2)
    (w : ∀ e, Dom (extend s t tag (G.src e)) × Dom (extend s t tag (G.dst e)) → K)
    (hw : ∀ e, w e ∈ polynomialClosure
      (gadgetCone D σ (extend s t tag (G.src e)) (extend s t tag (G.dst e))))
    (ω : ∀ u, Dom (extend s t tag u) → K)
    (hω : ∀ u, ω u ∈ polynomialClosure (unaryCone D σ (extend s t tag u))) :
    sidesValue G tag w ω ∈ polynomialClosure (gadgetCone D σ s t) := by
  let S : ∀ i, Set (sidesSlotType (l := l) (r := r) (s := s) (t := t) G tag i → K) := fun i =>
    match i with
    | .inl e => gadgetCone D σ (extend s t tag (G.src e)) (extend s t tag (G.dst e))
    | .inr u => unaryCone D σ (extend s t tag u)
  let x : ∀ i, sidesSlotType (l := l) (r := r) (s := s) (t := t) G tag i → K := fun i =>
    match i with
    | .inl e => w e
    | .inr u => ω u
  have key := slot_closure (sidesPolynomial (l := l) (r := r) (K := K) G tag) S (gadgetCone D σ s t) ?_ x
    (fun i => match i with
      | .inl e => hw e
      | .inr u => hω u)
  · rwa [slotValue_sidesPolynomial] at key
  · intro x' hx'
    rw [slotValue_sidesPolynomial]
    choose pB hB using fun e => hx' (Sum.inl e)
    choose pA hA using fun u => hx' (Sum.inr u)
    have eB : (fun e => x' (Sum.inl e)) = fun e xy =>
        (pB e).1 * σ (F.intoQbar (D.actualBinaryValue (pB e).2 xy.1.val xy.2.val)) :=
      funext fun e => (hB e).symm
    have eA : (fun u => x' (Sum.inr u)) = fun u x =>
        (pA u).1 * ∑ y : Dom (1 - extend s t tag u),
          σ (F.intoQbar (D.actualBinaryValue (pA u).2 x.val y.val)) :=
      funext fun u => (hA u).symm
    rw [eB, eA]
    exact subset_polynomialClosure _
      (sidesValue_mem_gadgetCone D σ G plane tag (fun e => (pB e).2) (fun e => (pB e).1)
        (fun u => (pA u).2) (fun u => (pA u).1))


/-- The limits of binary gadget values between two sides are closed under the entrywise
product. -/
theorem gadgetLimits_mul {s t : Fin 2} {A B : Dom s × Dom t → K}
    (hA : A ∈ polynomialClosure (gadgetCone D σ s t)) (hB : B ∈ polynomialClosure (gadgetCone D σ s t)) :
    A * B ∈ polynomialClosure (gadgetCone D σ s t) := by
  let op : (Dom s × Dom t → K) → (Dom s × Dom t → K) → Dom s × Dom t → K := fun u v => u * v
  have hleft : ∀ v, ∃ P : Dom s × Dom t → MvPolynomial (Dom s × Dom t) K, ∀ u,
      op u v = polynomialTupleMap P u := fun v =>
    ⟨fun p => MvPolynomial.C (v p) * X p, fun u => by
      funext p; simp [op, polynomialTupleMap, mul_comm]⟩
  have hright : ∀ u, ∃ P : Dom s × Dom t → MvPolynomial (Dom s × Dom t) K, ∀ v,
      op u v = polynomialTupleMap P v := fun u =>
    ⟨fun p => MvPolynomial.C (u p) * X p, fun v => by funext p; simp [op, polynomialTupleMap]⟩
  exact polynomialClosure_binop_mem op hleft hright
    (fun _ hu _ hv => gadgetCone_mul D σ hu hv) hA hB

/-- The gadget values with one terminal are closed under the entrywise product: the product
`u u'` is the column sum of the value of one edge carrying the gadget of `u'` with the weight `u`
at its first end. -/
theorem unaryCone_mul {s : Fin 2} {u u' : Dom s → K} (hu : u ∈ unaryCone D σ s)
    (hu' : u' ∈ unaryCone D σ s) : u * u' ∈ unaryCone D σ s := by
  have different : s ≠ 1 - s := by fin_cases s <;> decide
  by_cases live : Nonempty (Dom s)
  · obtain ⟨⟨c, A⟩, rfl⟩ := hu
    obtain ⟨⟨c', A'⟩, rfl⟩ := hu'
    -- the edge from the first terminal (side `s`) to the second (side `1 - s`)
    let G0 : TwoTerminal Empty PUnit := singleEdge
    let tag : Empty → Fin 2 := Empty.elim
    have plane : PlanarEdgeGadget G0 := TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget
    have ss : 1 - (1 - s) = s := by fin_cases s <;> rfl
    let k : K := (Fintype.card (Dom (1 - (1 - s))) : K) * σ (F.intoQbar (Fintype.card (Dom s) : F.K))
    have card0 : ∀ n : ℕ, 0 < n → (n : K) ≠ 0 := fun n pos => by
      have := (map_ne_zero σ).mpr (Nat.cast_ne_zero.mpr pos.ne' : (n : Qbar) ≠ 0)
      simpa only [map_natCast] using this
    have hk : k ≠ 0 := by
      have pos : 0 < Fintype.card (Dom s) := Fintype.card_pos_iff.mpr live
      have pos' : 0 < Fintype.card (Dom (1 - (1 - s))) := by rw [ss]; exact pos
      refine mul_ne_zero (card0 _ pos') ?_
      rw [map_natCast, map_natCast]
      exact card0 _ pos
    let Bf : ∀ e, ActualBipartiteBinary (extend s (1 - s) tag (G0.src e)) (extend s (1 - s) tag (G0.dst e)) :=
      fun _ => A'
    let Af : ∀ v : Bool ⊕ Empty, ActualBipartiteBinary (extend s (1 - s) tag v) (1 - extend s (1 - s) tag v)
      | .inl false => A
      | .inl true => by
          change ActualBipartiteBinary (1 - s) (1 - (1 - s))
          exact isolatedCrossScalar (1 - s) (1 - (1 - s)) s
    let cf : Bool ⊕ Empty → K
      | .inl false => c
      | .inl true => 1
    obtain ⟨⟨c'', B''⟩, hB⟩ := sidesValue_mem_gadgetCone D σ G0 plane tag Bf (fun _ => c') Af cf
    refine ⟨⟨k⁻¹ * c'', B''⟩, funext fun x => ?_⟩
    have read : ∀ y : Dom (1 - s), c'' * σ (F.intoQbar (D.actualBinaryValue B'' x.val y.val)) =
        sidesValue G0 tag (fun e xy => c' * σ (F.intoQbar (D.actualBinaryValue (Bf e) xy.1.val xy.2.val)))
          (fun v z => cf v * ∑ y : Dom (1 - extend s (1 - s) tag v),
            σ (F.intoQbar (D.actualBinaryValue (Af v) z.val y.val))) (x, y) :=
      fun y => congrFun hB (x, y)
    have sv : ∀ (w : ∀ e, Dom (extend s (1 - s) tag (G0.src e)) × Dom (extend s (1 - s) tag (G0.dst e)) → K)
        (ω : ∀ v, Dom (extend s (1 - s) tag v) → K) (y : Dom (1 - s)),
        sidesValue G0 tag w ω (x, y) = ω (Sum.inl false) x * ω (Sum.inl true) y * w PUnit.unit (x, y) := by
      intro w ω y
      unfold sidesValue
      rw [Fintype.sum_unique]
      simp only [Fintype.prod_empty, one_mul, Fintype.prod_sum_type, Fintype.prod_bool,
        Fintype.prod_unique, mul_one]
      have h0 : onSideOf (ω (Sum.inl false)) (extend x.val y.val (default : Empty → Fin (l+r)) (Sum.inl false)) =
          ω (Sum.inl false) x := dif_pos x.property
      have h1 : onSideOf (ω (Sum.inl true)) (extend x.val y.val (default : Empty → Fin (l+r)) (Sum.inl true)) =
          ω (Sum.inl true) y := dif_pos y.property
      have h2 : onSides (w PUnit.unit) (extend x.val y.val (default : Empty → Fin (l+r)) (G0.src PUnit.unit))
          (extend x.val y.val (default : Empty → Fin (l+r)) (G0.dst PUnit.unit)) = w PUnit.unit (x, y) :=
        dif_pos ⟨x.property, y.property⟩
      rw [h0, h1, h2]
      ring
    have iso : ∀ y : Dom (1 - s), (∑ z : Dom (1 - (1 - s)), σ (F.intoQbar (D.actualBinaryValue
        (isolatedCrossScalar (1 - s) (1 - (1 - s)) s) y.val z.val))) = k := by
      intro y
      simp only [D.actualBinaryValue_isolatedCrossScalar, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, k]
    change k⁻¹ * c'' * ∑ y : Dom (1 - s), σ (F.intoQbar (D.actualBinaryValue B'' x.val y.val)) =
      (c * ∑ y : Dom (1 - s), σ (F.intoQbar (D.actualBinaryValue A x.val y.val))) *
        (c' * ∑ y : Dom (1 - s), σ (F.intoQbar (D.actualBinaryValue A' x.val y.val)))
    rw [mul_assoc, Finset.mul_sum]
    have term : ∀ y : Dom (1 - s), c'' * σ (F.intoQbar (D.actualBinaryValue B'' x.val y.val)) =
        k * (c * ∑ y : Dom (1 - s), σ (F.intoQbar (D.actualBinaryValue A x.val y.val))) *
          (c' * σ (F.intoQbar (D.actualBinaryValue A' x.val y.val))) := by
      intro y
      rw [read y, sv]
      change (c * ∑ y : Dom (1 - s), σ (F.intoQbar (D.actualBinaryValue A x.val y.val))) *
        (1 * ∑ z : Dom (1 - (1 - s)), σ (F.intoQbar (D.actualBinaryValue
          (isolatedCrossScalar (1 - s) (1 - (1 - s)) s) y.val z.val))) *
        (c' * σ (F.intoQbar (D.actualBinaryValue A' x.val y.val))) = _
      rw [iso y]
      ring
    simp only [term]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    field_simp
  · refine ⟨⟨0, ActualBipartiteBinary.primitive different⟩, funext fun x => (live ⟨x⟩).elim⟩


/-- The limits of gadget values with one terminal are closed under the entrywise product. -/
theorem unaryLimits_mul {s : Fin 2} {u u' : Dom s → K}
    (hu : u ∈ polynomialClosure (unaryCone D σ s)) (hu' : u' ∈ polynomialClosure (unaryCone D σ s)) :
    u * u' ∈ polynomialClosure (unaryCone D σ s) := by
  let op : (Dom s → K) → (Dom s → K) → Dom s → K := fun u v => u * v
  have hleft : ∀ v, ∃ P : Dom s → MvPolynomial (Dom s) K, ∀ u,
      op u v = polynomialTupleMap P u := fun v =>
    ⟨fun p => MvPolynomial.C (v p) * X p, fun u => by
      funext p; simp [op, polynomialTupleMap, mul_comm]⟩
  have hright : ∀ u, ∃ P : Dom s → MvPolynomial (Dom s) K, ∀ v,
      op u v = polynomialTupleMap P v := fun u =>
    ⟨fun p => MvPolynomial.C (u p) * X p, fun v => by funext p; simp [op, polynomialTupleMap]⟩
  exact polynomialClosure_binop_mem op hleft hright
    (fun _ hu _ hv => unaryCone_mul D σ hu hv) hu hu'

/-- The positive entrywise powers of a member of a set closed under the entrywise product, and
then the closure of these powers, lie in the closure. -/
theorem closure_of_specialization_of_mul {I : Type} [Fintype I] {T : Set (I → K)}
    (mul : ∀ A B, A ∈ polynomialClosure T → B ∈ polynomialClosure T → A * B ∈ polynomialClosure T)
    {A A' : I → K} (hA : A ∈ polynomialClosure T) (special : IsZeroPreservingSpecialization A A') :
    A' ∈ polynomialClosure T := by
  have powers : ∀ n : ℕ, (fun i => A i ^ (n + 1)) ∈ polynomialClosure T := by
    intro n
    induction n with
    | zero => simpa using hA
    | succ n ih =>
      have := mul _ _ ih hA
      convert this using 1
      funext i
      simp [pow_succ]
  have sub : positiveHadamardPowers A ⊆ polynomialClosure T := by
    rintro _ ⟨n, rfl⟩
    exact powers n
  have := polynomialClosure_mono sub (mem_polynomialClosure_of_specialization _ _ special)
  rwa [polynomialClosure_idempotent] at this

/-- **Lemma 21.1 in situation (a)**, the binary gadget values between the two sides of a block.
(1) The value of a gadget with sides whose edges carry limits of binary gadget values of their
kinds and whose vertices carry limits of gadget values with one terminal on their sides is a limit
of binary gadget values (`limits_of_sides`). (2) If `F` is a limit of binary gadget values from
`s` to `t`, so is every `F'` obtained from `F` multiplicatively; (3) the same for the gadget
values with one terminal. The entries of `F'` are any members of `K`. -/
theorem closure_of_sides_gadget_values_core :
    (∀ {s t : Fin 2} {V E : Type} [Fintype V] [Fintype E] (G : TwoTerminal V E),
      PlanarEdgeGadget G → ∀ (tag : V → Fin 2)
      (w : ∀ e, Dom (extend s t tag (G.src e)) × Dom (extend s t tag (G.dst e)) → K),
      (∀ e, w e ∈ polynomialClosure
        (gadgetCone D σ (extend s t tag (G.src e)) (extend s t tag (G.dst e)))) →
      ∀ ω : ∀ u, Dom (extend s t tag u) → K,
      (∀ u, ω u ∈ polynomialClosure (unaryCone D σ (extend s t tag u))) →
      sidesValue G tag w ω ∈ polynomialClosure (gadgetCone D σ s t)) ∧
    (∀ {s t : Fin 2} (A A' : Dom s × Dom t → K), A ∈ polynomialClosure (gadgetCone D σ s t) →
      IsZeroPreservingSpecialization A A' → A' ∈ polynomialClosure (gadgetCone D σ s t)) ∧
    (∀ {s : Fin 2} (u u' : Dom s → K), u ∈ polynomialClosure (unaryCone D σ s) →
      IsZeroPreservingSpecialization u u' → u' ∈ polynomialClosure (unaryCone D σ s)) :=
  ⟨fun G plane tag w hw ω hω => limits_of_sides D σ G plane tag w hw ω hω,
    fun _ _ hA special => closure_of_specialization_of_mul
      (fun _ _ hA hB => gadgetLimits_mul D σ hA hB) hA special,
    fun _ _ hu special => closure_of_specialization_of_mul
      (fun _ _ hA hB => unaryLimits_mul D σ hA hB) hu special⟩

end Block

end SymPlGH.Paper.SidesClosure
