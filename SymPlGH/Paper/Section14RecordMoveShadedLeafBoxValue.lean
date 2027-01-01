module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafOneBox
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDetached
public import SymPlGH.Paper.Section14RecordMoveShadedFacesValue
public import SymPlGH.Paper.Section14RecordPushExprs
public import SymPlGH.Paper.Section14RecordMoveM2InvWords

/-!
# The value of the box of a closed tree (Lemma 14.22, proof of Lemma 14.23)

The box of a closed tree written on a record (`slBoxStep`) is the map `φ_ψ` of the kit on the displacement wire `N`
applied to the base vector of `N`, times the fixed scalar of `N` (`slBox_value`). By the box test of Lemma 14.22 on
records, at every index list of the legs of the tree read in the opposite order it is the value of the closed tree
(`slBox_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {Gen : NVal → Prop}

theorem slBoxStep_record (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) Gen) (scale : ℕ → ℕ)
    (s : Bool) (t : RTree) (N : ℕ) (r₁ : Record) :
    (slBoxStep ops scale s t N r₁).1.program = r₁.program ++ [.letter (K.wire N).1 (K.wire N).2] ∧
      (slBoxStep ops scale s t N r₁).1.exprs = r₁.exprs ++
        [.fixed (ops.baseTag N) [] [r₁.program.length], .detached t N, .scalar (scale N) (r₁.exprs.length + 1),
          .apply (r₁.exprs.length + 2) r₁.exprs.length] ∧
      (slBoxStep ops scale s t N r₁).2.node = r₁.exprs.length + 3 := by
  refine ⟨?_, ?_, rfl⟩
  · simp only [slBoxStep, Record.pushExprs_program]
  · simp only [slBoxStep, Record.pushExprs_exprs]

/-- **The box of a closed tree is the scaled map applied to the base vector**, on a program extending one below
which the tree's nodes lie. -/
theorem slBox_value (hK : K.DetachedLocal) (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) Gen)
    (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r₁ : Record) {ws more : WordProgram}
    (hws : r₁.program = ws ++ more) (hB : Backward ws) (hb : t.NodesBelow ws.length)
    (hbank : K.bank s (K.wire N)) (hsrc : (K.detached t ws N).src = [K.wire N]) (o : List ℕ) :
    (nodeValue K (slBoxStep ops scale s t N r₁).1 (slBoxStep ops scale s t N r₁).2.node).f o [] =
      K.const (scale N) * (NVal.comp K.A.dim (K.base N) (K.detached t ws N)).f o [] := by
  obtain ⟨hp, he, hn⟩ := slBoxStep_record ops scale s t N r₁
  set rb := (slBoxStep ops scale s t N r₁).1 with hrb
  set n := r₁.exprs.length with hn'
  have g : ∀ j (x : ENode), (r₁.exprs ++ [.fixed (ops.baseTag N) [] [r₁.program.length], .detached t N,
      .scalar (scale N) (n + 1), .apply (n + 2) n])[n + j]? = some x →
      rb.exprs[n + j]? = some x := fun j x h => by rw [he]; exact h
  have g0 : rb.exprs[n]? = some (.fixed (ops.baseTag N) [] [r₁.program.length]) := by
    have := g 0 (.fixed (ops.baseTag N) [] [r₁.program.length]) (by simp [hn']); simpa using this
  have g1 : rb.exprs[n + 1]? = some (.detached t N) := g 1 _ (by simp [hn'])
  have g2 : rb.exprs[n + 2]? = some (.scalar (scale N) (n + 1)) := g 2 _ (by simp [hn'])
  have g3 : rb.exprs[n + 3]? = some (.apply (n + 2) n) := g 3 _ (by simp [hn'])
  have v0 : nodeValue K rb n = K.fixedVal (ops.baseTag N) [] [K.wire N] := by
    rw [nodeValue_of_getElem? K rb g0]
    simp only [ENode.value, RecordKit.fixedVal, legWord, List.flatMap_nil, List.flatMap_cons, List.append_nil]
    rw [hp]
    have : (r₁.program ++ [WordNode.letter (K.wire N).1 (K.wire N).2]).word r₁.program.length = [K.wire N] := by
      rw [word_snoc_read]; rfl
    rw [this]
  have v1 : nodeValue K rb (n + 1) = K.detached t ws N := by
    rw [nodeValue_of_getElem? K rb g1]
    simp only [ENode.value]
    rw [hp, hws, List.append_assoc, hK t ws _ N hB hb]
  have v2 : nodeValue K rb (n + 2) = NVal.smul (K.const (scale N)) (K.detached t ws N) := by
    rw [nodeValue_of_getElem? K rb g2]
    simp only [ENode.value, if_pos (show n + 1 < n + 2 by omega), v1]
  rw [hn, nodeValue_of_getElem? K rb g3]
  simp only [ENode.value, if_pos (show n + 2 < n + 3 by omega), if_pos (show n < n + 3 by omega), v0, v2]
  have hbt := ops.base_tgt s N hbank
  simp only [NVal.comp, NVal.smul, RecordKit.fixedVal, hsrc, hbt, if_true]
  rw [← sumOver_mul_left]
  refine sumOver_congr K.A.dim _ fun m hm => ?_
  have hf := ops.base_fixed s N hbank m [] hm List.Forall₂.nil
  simp only [RecordKit.fixedVal] at hf
  rw [hf]
  ring

/-- **The box of a closed tree in normal form has the value of the tree** (Lemma 14.22 on records): for a closed tree
on a backward program whose nodes have nonempty words, in normal form below the program, with fitting readout leaves
and distinct keys, whose tree of the diagram has no leaves, is well formed of the side `s` with the listed readouts and
distinct legs, the box written for the wire `N` that the test returns has, at every index list of its legs that reads
its word, read in the opposite order, the value of the closed tree. -/
theorem slBox_closed (hK : K.DetachedLocal) {decs : Bool → List ℕ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) Gen)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (g : DartCode) (s : Bool) (t : RTree) {ws : WordProgram} (nm : Naming) (hB : Backward ws)
    (hw : ∀ p < ws.length, ws.word p ≠ []) (hn : t.VertexNormal) (hb : t.NodesBelow ws.length)
    (hf : t.ReadoutsFit ws) (hk : t.keys.Nodup) (hl : (t.toCTree ws nm).leaves = [])
    (hwf : (t.toCTree ws nm).WF (Kt.strand s) letters) (hd : (t.toCTree ws nm).DecsIn (decs s))
    (hnd : (t.toCTree ws nm).legs.Nodup) {N : ℕ} (hN : test (s, t, ws) = some N) (r₁ : Record) {more : WordProgram}
    (hws : r₁.program = ws ++ more) (ℓ : ℕ → ℕ)
    (hv : Valid Kt.dim ((t.toCTree ws nm).word (Kt.strand s)) ((t.toCTree ws nm).legs.map ℓ)) :
    (nodeValue K (slBoxStep ops scale s t N r₁).1 (slBoxStep ops scale s t N r₁).2.node).f
        (((t.toCTree ws nm).legs.map ℓ).reverse) [] = closedTreeValue Kt s ws nm t ℓ := by
  have hrun := runInv_oneBox K g hB hw hn hb hf hk
  have hmem := oneBox_mem_trees g ws t
  obtain ⟨hbank, hsrc, -⟩ := hBF s t (oneBoxRecord g ws t) nm hrun hmem hl hwf hd N hN
  rw [slBox_value hK ops scale s t N r₁ hws hB hb hbank hsrc]
  exact (hT s t (oneBoxRecord g ws t) nm hrun hmem hl hwf hd hnd).2 N hN ℓ hv

end SymPlGH.Paper.Section14Record
