module

public import SymPlGH.Paper.Section14RecordStepInterface
public import SymPlGH.Paper.Section14RecordEntrance

/-!
# The values of the expression trees of the faces of `D₀` (Lemma 14.21)

The contents of the faces of the record of `D₀` are written from expression trees (`ETree.emit`). Here:

* the value of an expression tree (`ETree.efVal`), its operations on the values of its subtrees;
* the value of the root of a tree written inside the expressions of a record, whose leaves refer to no node, is the
  value of the tree (`nodeValue_emit`);
* the value of a juxtaposition of a list of trees, each juxtaposed with the content so far, reads its index list in
  consecutive pieces, one for each tree (`valT_foldl_juxt`, `prodChunks`);
* the fixed scalars multiply the value (`valT_withScalars`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner

/-! ## The value of a tree -/

/-- **The value of an expression tree**: the value of its root node on the values of its subtrees. -/
def ETree.efVal (K : RecordKit) (ws : WordProgram) : ETree → NVal
  | .node e => e.value K ws fun _ => NVal.unit
  | .rot t k => NVal.rotateOut k (t.efVal K ws)
  | .juxt a b => (a.efVal K ws).tensor (b.efVal K ws)
  | .close t i p => NVal.closeOut K.A.dim i (ws.word p).length (t.efVal K ws)
  | .scalar c t => NVal.smul (K.const c) (t.efVal K ws)

/-- **The leaves of a tree refer to no node.** -/
def ETree.Plain : ETree → Prop
  | .node e => e.refs = []
  | .rot t _ => t.Plain
  | .juxt a b => a.Plain ∧ b.Plain
  | .close t _ _ => t.Plain
  | .scalar _ t => t.Plain

section Steps

variable (K : RecordKit) (ws : WordProgram)

theorem valT_node (e : ENode) : (ETree.node e).efVal K ws = e.value K ws fun _ => NVal.unit := rfl

theorem valT_rot (t : ETree) (k : ℕ) : (ETree.rot t k).efVal K ws = NVal.rotateOut k (t.efVal K ws) := rfl

theorem valT_juxt (a b : ETree) : (ETree.juxt a b).efVal K ws = (a.efVal K ws).tensor (b.efVal K ws) := rfl

theorem valT_close (t : ETree) (i p : ℕ) :
    (ETree.close t i p).efVal K ws = NVal.closeOut K.A.dim i (ws.word p).length (t.efVal K ws) := rfl

theorem valT_scalar (c : ℕ) (t : ETree) :
    (ETree.scalar c t).efVal K ws = NVal.smul (K.const c) (t.efVal K ws) := rfl

end Steps

/-! ## The values written node after node -/

theorem efValuesFrom_append (K : RecordKit) (ws : WordProgram) : ∀ (acc : List NVal) (a b : List ENode),
    valuesFrom K ws acc (a ++ b) = valuesFrom K ws (valuesFrom K ws acc a) b
  | _, [], _ => rfl
  | acc, e :: a, b => efValuesFrom_append K ws _ a b

theorem efValuesFrom_prefix (K : RecordKit) (ws : WordProgram) : ∀ (acc : List NVal) (es : List ENode),
    ∃ more, valuesFrom K ws acc es = acc ++ more ∧ more.length = es.length
  | acc, [] => ⟨[], by simp [valuesFrom]⟩
  | acc, e :: rest => by
    obtain ⟨more, h, hl⟩ := efValuesFrom_prefix K ws (acc ++ [e.value K ws fun j => acc.getD j NVal.unit]) rest
    exact ⟨_ :: more, by rw [valuesFrom, h, List.append_assoc, List.singleton_append], by simp [hl]⟩

theorem efLength_valuesFrom (K : RecordKit) (ws : WordProgram) (es : List ENode) :
    (valuesFrom K ws [] es).length = es.length := by
  obtain ⟨more, h, hl⟩ := efValuesFrom_prefix K ws [] es
  rw [h]; simpa using hl

/-- The values of the nodes of a prefix do not change when nodes are written after it. -/
theorem efValuesFrom_getD (K : RecordKit) (ws : WordProgram) (a b : List ENode) {i : ℕ} (hi : i < a.length) :
    (valuesFrom K ws [] (a ++ b)).getD i NVal.unit = (valuesFrom K ws [] a).getD i NVal.unit := by
  rw [efValuesFrom_append]
  obtain ⟨more, h, -⟩ := efValuesFrom_prefix K ws (valuesFrom K ws [] a) b
  rw [h]
  have hl : i < (valuesFrom K ws [] a).length := by rw [efLength_valuesFrom]; exact hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

/-- The value of a node written last: its operation on the values of the nodes before it. -/
theorem efValuesFrom_last (K : RecordKit) (ws : WordProgram) (a : List ENode) (e : ENode) :
    (valuesFrom K ws [] (a ++ [e])).getD a.length NVal.unit =
      e.value K ws fun j => (valuesFrom K ws [] a).getD j NVal.unit := by
  rw [efValuesFrom_append]
  have hl : (valuesFrom K ws [] a).length = a.length := efLength_valuesFrom K ws a
  rw [← hl]
  simp [valuesFrom, List.getD_eq_getElem?_getD]

theorem value_of_refs_nil (K : RecordKit) (ws : WordProgram) (env : ℕ → NVal) (e : ENode) (h : e.refs = []) :
    e.value K ws env = e.value K ws fun _ => NVal.unit := by
  cases e <;> simp_all [ENode.refs, ENode.value]

theorem efRoot_emit : ∀ (t : ETree) (base : ℕ), (t.emit base).2 + 1 = base + (t.emit base).1.length
  | .node _, _ => rfl
  | .rot t _, base => by
    have := efRoot_emit t base
    simp only [ETree.emit, List.length_append, List.length_singleton]; omega
  | .juxt a b, base => by
    have := efRoot_emit b (base + (a.emit base).1.length)
    simp only [ETree.emit, List.length_append, List.length_singleton]; omega
  | .close t _ _, base => by
    have := efRoot_emit t base
    simp only [ETree.emit, List.length_append, List.length_singleton]; omega
  | .scalar _ t, base => by
    have := efRoot_emit t base
    simp only [ETree.emit, List.length_append, List.length_singleton]; omega

/-- **The value of the root of a tree written after a prefix** is the value of the tree. -/
theorem efValues_emit (K : RecordKit) (ws : WordProgram) : ∀ (t : ETree) (pre : List ENode), t.Plain →
    (valuesFrom K ws [] (pre ++ (t.emit pre.length).1)).getD (t.emit pre.length).2 NVal.unit = t.efVal K ws
  | .node e, pre, h => by
    simp only [ETree.emit]
    rw [efValuesFrom_last, value_of_refs_nil K ws _ e h]
    rfl
  | .rot t k, pre, h => by
    have ih := efValues_emit K ws t pre h
    have hr := efRoot_emit t pre.length
    simp only [ETree.emit]
    rw [← List.append_assoc, show pre.length + (t.emit pre.length).1.length = (pre ++ (t.emit pre.length).1).length
      by simp, efValuesFrom_last]
    simp only [ENode.value]
    rw [ih]; rfl
  | .close t i p, pre, h => by
    have ih := efValues_emit K ws t pre h
    simp only [ETree.emit]
    rw [← List.append_assoc, show pre.length + (t.emit pre.length).1.length = (pre ++ (t.emit pre.length).1).length
      by simp, efValuesFrom_last]
    simp only [ENode.value]
    rw [ih]; rfl
  | .scalar c t, pre, h => by
    have ih := efValues_emit K ws t pre h
    simp only [ETree.emit]
    rw [← List.append_assoc, show pre.length + (t.emit pre.length).1.length = (pre ++ (t.emit pre.length).1).length
      by simp, efValuesFrom_last]
    simp only [ENode.value]
    rw [ih]; rfl
  | .juxt a b, pre, h => by
    have iha := efValues_emit K ws a pre h.1
    have hra := efRoot_emit a pre.length
    have ihb := efValues_emit K ws b (pre ++ (a.emit pre.length).1) h.2
    simp only [List.length_append] at ihb
    simp only [ETree.emit]
    rw [← List.append_assoc, ← List.append_assoc,
      show pre.length + (a.emit pre.length).1.length + (b.emit (pre.length + (a.emit pre.length).1.length)).1.length
        = (pre ++ (a.emit pre.length).1 ++ (b.emit (pre.length + (a.emit pre.length).1.length)).1).length by
        simp [Nat.add_assoc],
      efValuesFrom_last]
    simp only [ENode.value]
    have hb := efRoot_emit b (pre.length + (a.emit pre.length).1.length)
    rw [ihb, efValuesFrom_getD K ws _ _ (by simp; omega), iha]
    rfl

/-- **The value of the root of a tree written inside the expressions**, whose leaves refer to no node, is the value
of the tree. -/
theorem nodeValue_emit (K : RecordKit) (r : Record) (pre post : List ENode) (t : ETree)
    (hes : r.exprs = pre ++ (t.emit pre.length).1 ++ post) (hp : t.Plain) :
    nodeValue K r (t.emit pre.length).2 = t.efVal K r.program := by
  unfold nodeValue
  have hr := efRoot_emit t pre.length
  rw [hes, efValuesFrom_getD K _ _ _ (by simp; omega), efValues_emit K _ t pre hp]

/-! ## Juxtapositions and scalars -/

section Lists

variable (K : RecordKit) (ws : WordProgram)

/-- **A product read in consecutive pieces**: each value at the next piece of the index list, of the length of its
output. -/
def prodChunks : List NVal → List ℕ → ℂ
  | [], _ => 1
  | v :: vs, l => v.f (l.take v.tgt.length) [] * prodChunks vs (l.drop v.tgt.length)

theorem tensor_f_nil (a b : NVal) (ha : a.src = []) (l : List ℕ) :
    (a.tensor b).f l [] = a.f (l.take a.tgt.length) [] * b.f (l.drop a.tgt.length) [] := by
  simp [NVal.tensor, ha]

theorem tensor_src (a b : NVal) : (a.tensor b).src = a.src ++ b.src := rfl

theorem tensor_tgt (a b : NVal) : (a.tensor b).tgt = a.tgt ++ b.tgt := rfl

/-- **The juxtaposition of a list of trees** reads its index list in pieces. -/
theorem valT_foldl_juxt : ∀ (ts : List ETree) (t : ETree), (t.efVal K ws).src = [] →
    (∀ u ∈ ts, (u.efVal K ws).src = []) → ∀ l : List ℕ,
    l.length ≤ ((t :: ts).map fun u => (u.efVal K ws).tgt.length).sum →
    ((ts.foldl ETree.juxt t).efVal K ws).f l [] = prodChunks ((t :: ts).map fun u => u.efVal K ws) l
  | [], t, _, _, l, hl => by simp at hl; simp [prodChunks, List.take_of_length_le hl]
  | u :: ts, t, ht, hu, l, hl => by
    rw [List.foldl_cons, valT_foldl_juxt ts (t.juxt u) (by rw [valT_juxt, tensor_src, ht, hu u (by simp)]; rfl)
      (fun u' hu' => hu u' (by simp [hu'])) l (by
        simp only [List.map_cons, List.sum_cons, valT_juxt, tensor_tgt, List.length_append] at hl ⊢; omega)]
    simp only [List.map_cons, prodChunks, valT_juxt, tensor_tgt, List.length_append]
    rw [tensor_f_nil _ _ ht, List.take_take, Nat.min_eq_left (by omega), List.drop_take, ← List.drop_drop, mul_assoc]
    congr 2
    rw [show (t.efVal K ws).tgt.length + (u.efVal K ws).tgt.length - (t.efVal K ws).tgt.length =
      (u.efVal K ws).tgt.length by omega]

theorem valT_withScalars : ∀ (cs : List ℕ) (t : ETree) (l i : List ℕ),
    ((withScalars t cs).efVal K ws).f l i = (cs.map K.const).prod * (t.efVal K ws).f l i
  | [], t, l, i => by simp [withScalars]
  | c :: cs, t, l, i => by
    have := valT_withScalars cs (ETree.scalar c t) l i
    unfold withScalars at this ⊢
    rw [List.foldl_cons, this, valT_scalar]
    simp only [NVal.smul, List.map_cons, List.prod_cons]
    ring

theorem plain_foldl_juxt : ∀ (ts : List ETree) (t : ETree), t.Plain → (∀ u ∈ ts, u.Plain) →
    (ts.foldl ETree.juxt t).Plain
  | [], _, ht, _ => ht
  | u :: ts, t, ht, hu => plain_foldl_juxt ts _ ⟨ht, hu u (by simp)⟩ fun u' hu' => hu u' (by simp [hu'])

theorem plain_withScalars : ∀ (cs : List ℕ) (t : ETree), t.Plain → (withScalars t cs).Plain
  | [], _, ht => ht
  | c :: cs, t, ht => by
    unfold withScalars
    rw [List.foldl_cons]
    exact plain_withScalars cs (ETree.scalar c t) ht

end Lists

end SymPlGH.Paper.Section14Record
