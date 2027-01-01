module

public import SymPlGH.Paper.Section14PlusExprsPortShape
public import SymPlGH.Paper.Section14RecordFormCodesTargetsGrow

/-!
# The local tensors in the ports along the steps of the run (Section 14.10, Lemma 14.43, (C1))

The number of local tensors in the port of a node (`exprsPortLocals`) is read along the list, so appending nodes does
not change it at the earlier nodes (`exprsPortLocals_append_lt`), and at a node it is read off the node and the
earlier nodes (`exprsPortLocals_of_getElem`). A node `a` of a list is *bounded* (`PortBound`) when it lies in the list and has at
most one local tensor in its port; bounded nodes stay bounded when nodes are appended.

A block of nodes appended at the end of a list has bounded ports (`PortBlock`) when every node to which a map of the
block is applied and the first map of every composite of the block are bounded in the extended list; a list whose
nodes form such a block (`ExprsPortInv`) has the shape `ExprsPortShape`. A step that appends such a block grows the
expressions with bounded ports (`PortGrow`); such steps compose (`PortGrow.trans`) and keep `ExprsPortInv`. A block
without applications and composites has bounded ports (`PortBlock.of_free`). So the rotations of a content, the cups
and the closings grow the expressions with bounded ports, and so does the juxtaposition of two nodes with their forms,
whose composite composes the gathering map, a fixed map of the kit, with the tensor product of the two maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Reading the local tensors along the list -/

theorem portLocalsFrom_append : ∀ (acc : List ℕ) (xs ys : List ENode),
    portLocalsFrom acc (xs ++ ys) = portLocalsFrom (portLocalsFrom acc xs) ys
  | _, [], _ => rfl
  | acc, x :: xs, ys => portLocalsFrom_append (acc ++ [ENode.portLocals (fun j => acc.getD j 0) x]) xs ys

theorem portLocalsFrom_length : ∀ (acc : List ℕ) (xs : List ENode),
    (portLocalsFrom acc xs).length = acc.length + xs.length
  | acc, [] => by simp [portLocalsFrom]
  | acc, x :: xs => by
      rw [portLocalsFrom, portLocalsFrom_length]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem portLocalsFrom_prefix : ∀ (acc : List ℕ) (xs : List ENode), ∃ t, portLocalsFrom acc xs = acc ++ t
  | acc, [] => ⟨[], by simp [portLocalsFrom]⟩
  | acc, x :: xs => by
      obtain ⟨t, ht⟩ := portLocalsFrom_prefix (acc ++ [ENode.portLocals (fun j => acc.getD j 0) x]) xs
      exact ⟨_ :: t, by rw [portLocalsFrom, ht, List.append_assoc]; rfl⟩

/-- **Appending nodes keeps the local tensors in the ports of the earlier nodes.** -/
theorem exprsPortLocals_append_lt {es : List ENode} (l : List ENode) {i : ℕ} (hi : i < es.length) :
    exprsPortLocals (es ++ l) i = exprsPortLocals es i := by
  unfold exprsPortLocals
  rw [portLocalsFrom_append]
  obtain ⟨t, ht⟩ := portLocalsFrom_prefix (portLocalsFrom [] es) l
  have hl : (portLocalsFrom [] es).length = es.length := by simp [portLocalsFrom_length]
  rw [ht, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

/-- A node beyond the list has no local tensor in its port. -/
theorem exprsPortLocals_of_le {es : List ENode} {i : ℕ} (hi : es.length ≤ i) : exprsPortLocals es i = 0 := by
  unfold exprsPortLocals
  have hl : (portLocalsFrom [] es).length = es.length := by simp [portLocalsFrom_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem exprsPortLocals_snoc (es : List ENode) (e : ENode) :
    exprsPortLocals (es ++ [e]) es.length = e.portLocals (exprsPortLocals es) := by
  unfold exprsPortLocals
  rw [portLocalsFrom_append]
  have hl : (portLocalsFrom [] es).length = es.length := by simp [portLocalsFrom_length]
  simp only [portLocalsFrom]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
  rfl

/-- **The local tensors in the port of a node are read off the node and the earlier nodes.** -/
theorem exprsPortLocals_of_getElem {es : List ENode} {i : ℕ} {e : ENode} (h : es[i]? = some e) :
    exprsPortLocals es i = e.portLocals (fun j => if j < i then exprsPortLocals es j else 0) := by
  have hi : i < es.length := (List.getElem?_eq_some_iff.mp h).1
  have hsplit : es = (es.take i ++ [e]) ++ es.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, ← (List.getElem?_eq_some_iff.mp h).2, List.cons_getElem_drop_succ,
      List.take_append_drop]
  have htl : (es.take i).length = i := by simp; omega
  have h1 : exprsPortLocals es i = exprsPortLocals (es.take i ++ [e]) i := by
    conv_lhs => rw [hsplit]
    exact exprsPortLocals_append_lt _ (by simp; omega)
  have hs := exprsPortLocals_snoc (es.take i) e
  rw [htl] at hs
  rw [h1, hs]
  congr 1
  funext j
  split_ifs with hj
  · have : exprsPortLocals es j = exprsPortLocals (es.take i ++ es.drop i) j := by rw [List.take_append_drop]
    rw [this, exprsPortLocals_append_lt _ (by omega)]
  · exact exprsPortLocals_of_le (by omega)

/-- **The local tensors in the port of a node of an appended block**, read off the block. -/
theorem exprsPortLocals_block (es l : List ENode) (k : ℕ) :
    exprsPortLocals (es ++ l) (es.length + k) =
      (l[k]?.map fun e => e.portLocals (fun j => if j < es.length + k then exprsPortLocals (es ++ l) j else 0)).getD 0 := by
  rcases hk : l[k]? with _ | e
  · exact exprsPortLocals_of_le (by have := List.getElem?_eq_none_iff.mp hk; simp; omega)
  · have : (es ++ l)[es.length + k]? = some e := by rw [List.getElem?_append_right (by omega)]; simpa using hk
    simpa using exprsPortLocals_of_getElem this

theorem exprsPortLocals_block_zero (es l : List ENode) :
    exprsPortLocals (es ++ l) es.length =
      (l[0]?.map fun e => e.portLocals (fun j => if j < es.length then exprsPortLocals (es ++ l) j else 0)).getD 0 := by
  simpa using exprsPortLocals_block es l 0

/-! ## Bounded nodes and blocks -/

/-- **A bounded node** of a list: it lies in the list and has at most one local tensor in its port. -/
def PortBound (es : List ENode) (a : ℕ) : Prop := a < es.length ∧ exprsPortLocals es a ≤ 1

theorem PortBound.append {es : List ENode} {a : ℕ} (h : PortBound es a) (l : List ENode) : PortBound (es ++ l) a :=
  ⟨by have := h.1; rw [List.length_append]; omega, by rw [exprsPortLocals_append_lt l h.1]; exact h.2⟩

/-- **A bounded node of an appended block**, read off the block. -/
theorem portBound_block {es l : List ENode} {k : ℕ} {e : ENode} (hk : l[k]? = some e)
    (h : e.portLocals (fun j => if j < es.length + k then exprsPortLocals (es ++ l) j else 0) ≤ 1) :
    PortBound (es ++ l) (es.length + k) := by
  refine ⟨?_, ?_⟩
  · have := (List.getElem?_eq_some_iff.mp hk).1; rw [List.length_append]; omega
  · rw [exprsPortLocals_block, hk]; exact h

/-- A node that is an application or a composite: it puts the local tensor in the port of its first node into a
construction (C1). -/
def ENode.isC1 : ENode → Bool
  | .apply _ _ => true
  | .mcomp _ _ => true
  | _ => false

/-- **A block with bounded ports**, appended to the list `es`: every node to which a map of the block is applied, and
the first map of every composite of the block, is bounded in the extended list. -/
structure PortBlock (es l : List ENode) : Prop where
  applies : ∀ (j m a : ℕ), l[j]? = some (ENode.apply m a) → PortBound (es ++ l) a
  comps : ∀ (j a b : ℕ), l[j]? = some (ENode.mcomp a b) → PortBound (es ++ l) a

/-- **A block without applications and composites has bounded ports.** -/
theorem PortBlock.of_free (es : List ENode) {l : List ENode} (h : ∀ e ∈ l, e.isC1 = false) : PortBlock es l where
  applies j m a hj := by have := h _ (List.mem_of_getElem? hj); simp [ENode.isC1] at this
  comps j a b hj := by have := h _ (List.mem_of_getElem? hj); simp [ENode.isC1] at this

theorem PortBlock.nil (es : List ENode) : PortBlock es [] := PortBlock.of_free es (by simp)

theorem PortBlock.append {es xs ys : List ENode} (hx : PortBlock es xs) (hy : PortBlock (es ++ xs) ys) :
    PortBlock es (xs ++ ys) where
  applies j m a hj := by
    rcases Nat.lt_or_ge j xs.length with h | h
    · rw [List.getElem?_append_left h] at hj
      rw [← List.append_assoc]; exact (hx.applies j m a hj).append ys
    · rw [List.getElem?_append_right h] at hj
      rw [← List.append_assoc]; exact hy.applies _ m a hj
  comps j a b hj := by
    rcases Nat.lt_or_ge j xs.length with h | h
    · rw [List.getElem?_append_left h] at hj
      rw [← List.append_assoc]; exact (hx.comps j a b hj).append ys
    · rw [List.getElem?_append_right h] at hj
      rw [← List.append_assoc]; exact hy.comps _ a b hj

/-- **The expressions have bounded ports**: every node to which a map is applied, and the first map of every
composite, is bounded. -/
def ExprsPortInv (es : List ENode) : Prop := PortBlock [] es

theorem ExprsPortInv.nil : ExprsPortInv [] := PortBlock.nil []

theorem ExprsPortInv.append {es l : List ENode} (h : ExprsPortInv es) (hl : PortBlock es l) : ExprsPortInv (es ++ l) := by
  have := PortBlock.append h (by simpa using hl)
  simpa [ExprsPortInv] using this

/-- **Expressions with bounded ports have the shape for the local tensors in the ports** (Lemma 14.43, (C1)). -/
theorem ExprsPortInv.shape {es : List ENode} (h : ExprsPortInv es) : ExprsPortShape es where
  applies m a hm := by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    have := h.applies j m a (by simpa using hj)
    simpa using this.2
  comps a b hm := by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    have := h.comps j a b (by simpa using hj)
    simpa using this.2

/-! ## Growing the expressions with bounded ports -/

/-- **The expressions of `r'` grow those of `r` with bounded ports**: they are those of `r` followed by a block with
bounded ports. -/
def PortGrow (r r' : Record) : Prop := ∃ l, r'.exprs = r.exprs ++ l ∧ PortBlock r.exprs l

namespace PortGrow

variable {r₁ r₂ r₃ : Record}

theorem refl (r : Record) : PortGrow r r := ⟨[], by simp, PortBlock.nil _⟩

theorem of_exprs (h : r₂.exprs = r₁.exprs) : PortGrow r₁ r₂ := ⟨[], by simp [h], PortBlock.nil _⟩

theorem trans (h₁ : PortGrow r₁ r₂) (h₂ : PortGrow r₂ r₃) : PortGrow r₁ r₃ := by
  obtain ⟨l₁, e₁, s₁⟩ := h₁
  obtain ⟨l₂, e₂, s₂⟩ := h₂
  refine ⟨l₁ ++ l₂, by rw [e₂, e₁, List.append_assoc], s₁.append ?_⟩
  rw [e₁] at s₂
  exact s₂

/-- The last step first. -/
theorem back (h₂ : PortGrow r₂ r₃) (h₁ : PortGrow r₁ r₂) : PortGrow r₁ r₃ := h₁.trans h₂

theorem congr_left (h : r₂.exprs = r₁.exprs) (g : PortGrow r₂ r₃) : PortGrow r₁ r₃ := (of_exprs h).trans g

theorem congr_right (h : r₃.exprs = r₂.exprs) (g : PortGrow r₁ r₂) : PortGrow r₁ r₃ := g.trans (of_exprs h)

theorem pushExprs (r : Record) {l : List ENode} (h : PortBlock r.exprs l) : PortGrow r (r.pushExprs l) :=
  ⟨l, by rw [Record.pushExprs_eq], h⟩

theorem pushFree (r : Record) {l : List ENode} (h : ∀ e ∈ l, e.isC1 = false) : PortGrow r (r.pushExprs l) :=
  pushExprs r (PortBlock.of_free _ h)

theorem of_append {l : List ENode} (he : r₂.exprs = r₁.exprs ++ l) (h : ∀ e ∈ l, e.isC1 = false) :
    PortGrow r₁ r₂ := ⟨l, he, PortBlock.of_free _ h⟩

/-- **Growing with bounded ports keeps bounded ports.** -/
theorem inv (g : PortGrow r₁ r₂) (h : ExprsPortInv r₁.exprs) : ExprsPortInv r₂.exprs := by
  obtain ⟨l, e, s⟩ := g
  rw [e]; exact h.append s

end PortGrow

theorem foldl_portGrow {α : Type} (f : Record → α → Record) (hf : ∀ s a, PortGrow s (f s a)) :
    ∀ (l : List α) (s : Record), PortGrow s (l.foldl f s)
  | [], s => PortGrow.refl s
  | a :: l, s => (hf s a).trans (foldl_portGrow f hf l _)

/-! ## Plain steps -/

/-- The nodes of a rotation have no application and no composite. -/
theorem rotateNodes_free {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (r : Record) (f : BVForm) (p k : ℕ) :
    ∀ e ∈ rotateNodes ops r f p k, e.isC1 = false := by
  intro e he
  simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h
  · cases hf : f.right <;> simp [rotSideNode, hf] at h <;> subst h <;> rfl
  · cases hf : f.left <;> simp [rotSideNode, hf] at h <;> subst h <;> rfl
  all_goals subst h; rfl

theorem rotateNodes_take_free {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (r : Record) (f : BVForm) (p k t : ℕ) :
    ∀ e ∈ (rotateNodes ops r f p k).take t, e.isC1 = false :=
  fun e he => rotateNodes_free ops r f p k e (List.mem_of_mem_take he)

/-- **The nodes of a juxtaposition have bounded ports** when the gathering map before them is a fixed map of the
kit: the composite composes the gathering map with the tensor product of the two maps. -/
theorem juxtNodes_portBlock (es : List ENode) (f₁ f₂ : BVForm) (t : ℕ) (s g : List ℕ) (ci : ℕ) :
    PortBlock es ([.fixedMap t s g] ++ juxtNodes (es.length + 1) f₁ f₂ es.length ci) where
  applies j m a hj := by
    rcases j with _ | _ | _ | _ | _ | j <;> simp [juxtNodes] at hj
  comps j a b hj := by
    rcases j with _ | _ | _ | _ | _ | j <;> simp [juxtNodes] at hj
    obtain ⟨rfl, -⟩ := hj
    exact portBound_block (k := 0) (by rfl) (by simp [ENode.portLocals])

end SymPlGH.Paper.Section14Record
