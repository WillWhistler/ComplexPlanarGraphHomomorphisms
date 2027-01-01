module

public import SymPlGH.Paper.Section14RecordEntranceForms
public import SymPlGH.Paper.Section14RecordEntranceRunInvSteps

/-!
# The maps of the forms of `D₀` are referred to by no node (Lemma 14.21, proof of Lemma 14.23, `Boxes`)

Along the writing of the record `entranceWithForms` the references stay free of repetitions, and the maps and nodes
of the live forms (those of the step in progress and of the finished faces) are distinct and referred to by no node
(`Record.Live`): every step refers only to the map and the node of the forms it consumes, and to its own new nodes,
and returns a form whose map and node are new and referred to by no node. So the maps of the stored forms are
referred to by no node and are no content of a face, and the forms have distinct nodes and distinct maps
(`entranceWithForms_mapsFree`, `entranceWithForms_formsNodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-- **The live nodes `L` of a record**: the references are free of repetitions, the nodes of `L` are distinct and
referred to by no node. -/
def Record.Live (r : Record) (L : List ℕ) : Prop := r.RefsFree L ∧ L.Nodup

theorem Record.Live.lt {r : Record} {L : List ℕ} (h : r.Live L) {c : ℕ} (hc : c ∈ L) : c < r.exprs.length :=
  (h.1.2.2 c hc).1

/-- **Appending nodes keeps the live nodes**: the appended nodes refer, each node at most once, to the consumed live
nodes `used` or to appended nodes; the two new live nodes are appended nodes referred to by no node. -/
theorem Record.Live.push {r : Record} {old used : List ℕ} (h : r.Live (old ++ used)) (es : List ENode)
    (hes : (es.flatMap ENode.refs).Nodup)
    (hin : ∀ c ∈ es.flatMap ENode.refs, c ∈ used ∨ (r.exprs.length ≤ c ∧ c < r.exprs.length + es.length))
    {a b : ℕ} (hab : a ≠ b)
    (ha : r.exprs.length ≤ a ∧ a < r.exprs.length + es.length ∧ a ∉ es.flatMap ENode.refs)
    (hb : r.exprs.length ≤ b ∧ b < r.exprs.length + es.length ∧ b ∉ es.flatMap ENode.refs) :
    (r.pushExprs es).Live (old ++ [a, b]) := by
  have hnd := h.2
  rw [List.nodup_append] at hnd
  obtain ⟨hold, -, hdis⟩ := hnd
  refine ⟨h.1.pushExprs es used (fun c hc => List.mem_append_right _ hc) hes hin _ fun c hc => ?_, ?_⟩
  · rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl ⟨List.mem_append_left _ hc, fun hu => hdis c hc c hu rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr ha
      · exact Or.inr hb
  · rw [List.nodup_append]
    refine ⟨hold, by simp [hab], fun c hc d hd hcd => ?_⟩
    have hlt := h.lt (List.mem_append_left _ hc)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega

theorem rotSideNode_refs {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (s : Bool) (Q : Word) (p : ℕ) (o : Option ℕ) :
    (rotSideNode ops s Q p o).refs = [] := by
  cases o <;> rfl

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (base₀ : ℕ)

theorem boxStep_live {old : List ℕ} {R L : Option ℕ} (tag t : ℕ) (g : List ℕ) (r : Record) (h : r.Live old) :
    (boxStep banks base₀ R L tag t g r).1.Live
      (old ++ [(boxStep banks base₀ R L tag t g r).2.map, (boxStep banks base₀ R L tag t g r).2.node]) := by
  show (r.pushExprs [.fixedMap tag (bankNodes banks base₀ R L) g, .fixed t [] g]).Live
    (old ++ [r.exprs.length, r.exprs.length + 1])
  refine Record.Live.push (used := []) (by rw [List.append_nil]; exact h) _ (by simp [ENode.refs])
    (by simp [ENode.refs]) (by omega) ⟨le_rfl, by simp, by simp [ENode.refs]⟩ ⟨by omega, by simp, by simp [ENode.refs]⟩

theorem cupStep_live {old : List ℕ} (p : ℕ) (r : Record) (h : r.Live old) :
    (cupStep p r).1.Live (old ++ [(cupStep p r).2.map, (cupStep p r).2.node]) := by
  show (r.pushExprs [.cup p, .cup p]).Live (old ++ [r.exprs.length, r.exprs.length + 1])
  refine Record.Live.push (used := []) (by rw [List.append_nil]; exact h) _ (by simp [ENode.refs])
    (by simp [ENode.refs]) (by omega) ⟨le_rfl, by simp, by simp [ENode.refs]⟩ ⟨by omega, by simp, by simp [ENode.refs]⟩

theorem closeStep_live {old : List ℕ} (i p : ℕ) {rf : Record × BVForm} (h : rf.1.Live (old ++ [rf.2.map, rf.2.node])) :
    (closeStep i p rf).1.Live (old ++ [(closeStep i p rf).2.map, (closeStep i p rf).2.node]) := by
  have hm := h.lt (by simp : rf.2.map ∈ old ++ [rf.2.map, rf.2.node])
  have hn := h.lt (by simp : rf.2.node ∈ old ++ [rf.2.map, rf.2.node])
  have hmn : rf.2.map ≠ rf.2.node := by
    have := h.2; rw [List.nodup_append] at this; simpa using this.2.1
  show (rf.1.pushExprs [.close rf.2.map i p, .close rf.2.node i p]).Live
    (old ++ [rf.1.exprs.length, rf.1.exprs.length + 1])
  have he : [ENode.close rf.2.map i p, .close rf.2.node i p].flatMap ENode.refs = [rf.2.map, rf.2.node] := rfl
  refine Record.Live.push h _ (by rw [he]; simp [hmn]) (by rw [he]; intro c hc; exact Or.inl hc) (by omega)
    ⟨le_rfl, by simp, by rw [he]; simp; omega⟩ ⟨by omega, by simp, by rw [he]; simp; omega⟩

theorem scalarStep_live {old : List ℕ} (c : ℕ) {rf : Record × BVForm} (h : rf.1.Live (old ++ [rf.2.map, rf.2.node])) :
    (scalarStep c rf).1.Live (old ++ [(scalarStep c rf).2.map, (scalarStep c rf).2.node]) := by
  have hm := h.lt (by simp : rf.2.map ∈ old ++ [rf.2.map, rf.2.node])
  have hn := h.lt (by simp : rf.2.node ∈ old ++ [rf.2.map, rf.2.node])
  have hmn : rf.2.map ≠ rf.2.node := by
    have := h.2; rw [List.nodup_append] at this; simpa using this.2.1
  show (rf.1.pushExprs [.scalar c rf.2.map, .scalar c rf.2.node]).Live
    (old ++ [rf.1.exprs.length, rf.1.exprs.length + 1])
  have he : [ENode.scalar c rf.2.map, .scalar c rf.2.node].flatMap ENode.refs = [rf.2.map, rf.2.node] := rfl
  refine Record.Live.push h _ (by rw [he]; simp [hmn]) (by rw [he]; intro c hc; exact Or.inl hc) (by omega)
    ⟨le_rfl, by simp, by rw [he]; simp; omega⟩ ⟨by omega, by simp, by rw [he]; simp; omega⟩

theorem rotStep_live {old : List ℕ} (p k : ℕ) {rf : Record × BVForm} (h : rf.1.Live (old ++ [rf.2.map, rf.2.node])) :
    (rotStep ops p k rf).1.Live (old ++ [(rotStep ops p k rf).2.map, (rotStep ops p k rf).2.node]) := by
  have hm := h.lt (by simp : rf.2.map ∈ old ++ [rf.2.map, rf.2.node])
  have hn := h.lt (by simp : rf.2.node ∈ old ++ [rf.2.map, rf.2.node])
  have hmn : rf.2.map ≠ rf.2.node := by
    have := h.2; rw [List.nodup_append] at this; simpa using this.2.1
  show (rf.1.pushExprs (rotateNodes ops rf.1 rf.2 p k)).Live (old ++ [rf.1.exprs.length + 3, rf.1.exprs.length + 4])
  have he : (rotateNodes ops rf.1 rf.2 p k).flatMap ENode.refs =
      [rf.1.exprs.length, rf.1.exprs.length + 1, rf.2.map, rf.1.exprs.length + 2, rf.2.node] := by
    simp only [rotateNodes, List.flatMap_cons, List.flatMap_nil, rotSideNode_refs]
    rfl
  have hl : (rotateNodes ops rf.1 rf.2 p k).length = 5 := rfl
  refine Record.Live.push h _ (by rw [he]; simp; omega) (by
      rw [he, hl]; intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega) (by omega)
    ⟨by omega, by rw [hl]; omega, by rw [he]; simp; omega⟩ ⟨by omega, by rw [hl]; omega, by rw [he]; simp; omega⟩

theorem juxtStep_live {old : List ℕ} (f₁ : BVForm) {rf : Record × BVForm}
    (h : rf.1.Live ((old ++ [f₁.map, f₁.node]) ++ [rf.2.map, rf.2.node])) :
    (juxtStep banks base₀ ops f₁ rf).1.Live
      (old ++ [(juxtStep banks base₀ ops f₁ rf).2.map, (juxtStep banks base₀ ops f₁ rf).2.node]) := by
  have l1 := h.lt (by simp : f₁.map ∈ (old ++ [f₁.map, f₁.node]) ++ [rf.2.map, rf.2.node])
  have l2 := h.lt (by simp : f₁.node ∈ (old ++ [f₁.map, f₁.node]) ++ [rf.2.map, rf.2.node])
  have l3 := h.lt (by simp : rf.2.map ∈ (old ++ [f₁.map, f₁.node]) ++ [rf.2.map, rf.2.node])
  have l4 := h.lt (by simp : rf.2.node ∈ (old ++ [f₁.map, f₁.node]) ++ [rf.2.map, rf.2.node])
  have hnd := h.2
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hnd
  rw [List.nodup_append] at hnd
  obtain ⟨-, h4, -⟩ := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, c1, -⟩ := h4
  have h' : rf.1.Live (old ++ [f₁.map, f₁.node, rf.2.map, rf.2.node]) := by simpa using h
  set n := rf.1.exprs.length with hn
  set e₀ : ENode := .fixedMap (ops.gatherTag f₁.right f₁.left rf.2.right rf.2.left)
    (bankNodes banks base₀ (ops.gatherR f₁.right f₁.left rf.2.right rf.2.left)
      (ops.gatherL f₁.right f₁.left rf.2.right rf.2.left))
    (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ rf.2.right rf.2.left)
  set r₁ := rf.1.pushExpr e₀ with hr₁
  have hn1 : r₁.exprs.length = n + 1 := by simp [r₁, n]
  set es := juxtNodes r₁.exprs.length f₁ rf.2 n (ops.gatherConst f₁.right f₁.left rf.2.right rf.2.left) with hes
  show (r₁.pushExprs es).Live (old ++ [r₁.exprs.length + 2, r₁.exprs.length + 3])
  have hold : ∀ c ∈ old, c < n := fun c hc => h'.lt (List.mem_append_left _ hc)
  have h1 : r₁.Live (old ++ [f₁.map, f₁.node, rf.2.map, rf.2.node, n]) := by
    refine ⟨h'.1.pushExprs [e₀] [] (by simp) (by simp [e₀, ENode.refs]) (by simp [e₀, ENode.refs]) _
      (fun c hc => ?_), ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨List.mem_append_left _ hc, by simp⟩
      · exact Or.inl ⟨by simp, by simp⟩
      · exact Or.inl ⟨by simp, by simp⟩
      · exact Or.inl ⟨by simp, by simp⟩
      · exact Or.inl ⟨by simp, by simp⟩
      · exact Or.inr ⟨by rw [hn], by simp [hn], by simp [e₀, ENode.refs]⟩
    · have hnd := h'.2
      rw [List.nodup_append] at hnd ⊢
      refine ⟨hnd.1, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨⟨a1, a2, a3, by omega⟩, ⟨b1, b2, by omega⟩, ⟨c1, by omega⟩, by omega, not_false, List.nodup_nil⟩
      · intro a ha b hb hab
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        have := hold a ha
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact hnd.2.2 a ha _ (by simp) hab
        · exact hnd.2.2 a ha _ (by simp) hab
        · exact hnd.2.2 a ha _ (by simp) hab
        · exact hnd.2.2 a ha _ (by simp) hab
        · omega
  have he : es.flatMap ENode.refs = [f₁.map, rf.2.map, n, r₁.exprs.length, r₁.exprs.length + 1, f₁.node, rf.2.node] := by
    simp [es, juxtNodes, ENode.refs]
  have hl : es.length = 4 := rfl
  refine Record.Live.push h1 es (by rw [he]; simp; omega) (by
      rw [he, hl]; intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega) (by omega)
    ⟨by omega, by rw [hl]; omega, by rw [he]; simp; omega⟩ ⟨by omega, by rw [hl]; omega, by rw [he]; simp; omega⟩

end Steps

end SymPlGH.Paper.Section14Record
