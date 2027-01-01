module

public import SymPlGH.Problem.HolantNetworkHost
public import SymPlGH.Geometry.PlaneRowsStar
public import PlanarHom.GraphComponentConnectivity
public import PlanarHom.GraphComponentDecomposition

/-!
# The gate network of a code with a free root

The free root is base vertex `0`; it is joined by an edge of a given label to
the first variable of every component of the code (`rootEdges`), the
components being the parts of the graph on the Holant edges that joins the
edges at consecutive ports of a row (`variableGraph`). The compiled network is
plane for a plane code (`rootNetwork_planarValid`): its attached graph is the
attached graph without the root edges with one vertex without edges joined to
one vertex of each component (`StarInsertion.starGraph_planar`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open SymPlGH.OrderedGateFamily SymPlGH.Statement PlanarHom.GraphComponentCode
open scoped Classical

/-- The graph on the Holant edges of a code joining the edges at consecutive
ports of every row. -/
def variableGraph (code : RawCode) : MixedCode where
  vertices := code.edgeCount
  edges := (code.left ++ code.right).flatMap fun row =>
    (row.ports.zip row.ports.tail).map fun p => (p.1.val, p.2.val, 0)
  unaries := []

/-- One edge of label `tie` from the root to the variable `tgt part` of every part. -/
def rootEdgesBy (tie : ℕ) (tgt : List ℕ → ℕ) (code : RawCode) : List (ℕ × ℕ × ℕ) :=
  (parts (variableGraph code)).map fun part => (0, 1 + tgt part, tie)

/-- One edge of label `tie` from the root to the first variable of every part. -/
abbrev rootEdges (tie : ℕ) (code : RawCode) : List (ℕ × ℕ × ℕ) := rootEdgesBy tie (fun part => part.headD 0) code

/-- The gate network with the free root `0` and its ties to the targets `tgt`. -/
abbrev rootNetworkBy (L tie : ℕ) (tgt : List ℕ → ℕ) (code : RawCode) : Network :=
  network L 1 (rootEdgesBy tie tgt code) code

/-- The gate network with the free root `0` and its ties. -/
abbrev rootNetwork (L tie : ℕ) (code : RawCode) : Network := rootNetworkBy L tie (fun part => part.headD 0) code

/-- The variable graph is valid. -/
theorem variableGraph_valid (code : RawCode) : (variableGraph code).Valid 1 0 := by
  refine ⟨fun e he => ?_, by simp [variableGraph]⟩
  simp only [variableGraph, List.mem_flatMap, List.mem_map] at he
  obtain ⟨row, _, p, hp, rfl⟩ := he
  exact ⟨p.1.isLt, p.2.isLt, Nat.one_pos⟩

/-- The index of the part containing a Holant edge. -/
def partIndex (code : RawCode) (e : ℕ) : ℕ :=
  if h : ∃ j : Fin (parts (variableGraph code)).length, e ∈ (parts (variableGraph code))[j] then
    (Classical.choose h).val else 0

/-- The part index of an edge in the `j`-th part is `j`. -/
theorem partIndex_of_mem (code : RawCode) (j : Fin (parts (variableGraph code)).length) (e : ℕ)
    (he : e ∈ (parts (variableGraph code))[j]) : partIndex code e = j := by
  have h : ∃ j : Fin (parts (variableGraph code)).length, e ∈ (parts (variableGraph code))[j] := ⟨j, he⟩
  rw [partIndex, dite_eq_left_of_eq_true (eq_true h)]
  have spec := Classical.choose_spec h
  have same := part_eq_of_common (variableGraph code) _ _ (List.getElem_mem _) (List.getElem_mem _) e spec he
  exact (List.Nodup.getElem_inj_iff (parts_nodup _)).mp same

/-- The head lies in its part. -/
theorem head_mem_part (code : RawCode) (j : Fin (parts (variableGraph code)).length) :
    (parts (variableGraph code))[j].headD 0 ∈ (parts (variableGraph code))[j] := by
  have hne := parts_nonempty (variableGraph code) _ (List.getElem_mem j.isLt)
  rcases h : (parts (variableGraph code))[j] with _ | ⟨x, xs⟩
  · exact absurd h hne
  · simp

/-- The head of each part of the variable graph is a vertex. -/
theorem head_lt (code : RawCode) (j : Fin (parts (variableGraph code)).length) :
    (parts (variableGraph code))[j].headD 0 < code.edgeCount :=
  part_vertex_lt (variableGraph code) _ (List.getElem_mem _) _ (head_mem_part code j)

/-- A choice of one variable in every part. -/
def TargetIn (code : RawCode) (tgt : List ℕ → ℕ) : Prop :=
  ∀ j : Fin (parts (variableGraph code)).length, tgt (parts (variableGraph code))[j] ∈ (parts (variableGraph code))[j]

/-- Taking the head of each part (default `0`) is a target choice for `code`. -/
theorem head_target (code : RawCode) : TargetIn code (fun part => part.headD 0) := head_mem_part code

/-- The target of each part is a vertex. -/
theorem target_lt {code : RawCode} {tgt : List ℕ → ℕ} (htgt : TargetIn code tgt)
    (j : Fin (parts (variableGraph code)).length) : tgt (parts (variableGraph code))[j] < code.edgeCount :=
  part_vertex_lt (variableGraph code) _ (List.getElem_mem _) _ (htgt j)

/-- For a target choice, the part index of the target of the `j`-th part of the variable graph is
    `j`. -/
theorem partIndex_target {code : RawCode} {tgt : List ℕ → ℕ} (htgt : TargetIn code tgt)
    (j : Fin (parts (variableGraph code)).length) : partIndex code (tgt (parts (variableGraph code))[j]) = j :=
  partIndex_of_mem code j _ (htgt j)

/-- Two edges joined in the variable graph lie in one part. -/
theorem partIndex_edge (code : RawCode) (x y : ℕ) (h : (x, y, 0) ∈ (variableGraph code).edges) :
    partIndex code x = partIndex code y := by
  obtain ⟨xs, hxs, hx, hy⟩ := parts_endpoint_together (variableGraph code) (variableGraph_valid code) _ h
  obtain ⟨j, hjl, hj⟩ := List.getElem_of_mem hxs
  rw [partIndex_of_mem code ⟨j, hjl⟩ x (by simpa [← hj] using hx),
    partIndex_of_mem code ⟨j, hjl⟩ y (by simpa [← hj] using hy)]

/-- All edges of a row lie in one part. -/
theorem partIndex_row (code : RawCode) (row : Row code.edgeCount) (hrow : row ∈ code.left ++ code.right)
    (i j : ℕ) (hi : i < row.ports.length) (hj : j < row.ports.length) :
    partIndex code row.ports[i] = partIndex code row.ports[j] := by
  have step : ∀ k (hk : k + 1 < row.ports.length),
      partIndex code row.ports[k] = partIndex code row.ports[k + 1] := by
    intro k hk
    apply partIndex_edge
    simp only [variableGraph, List.mem_flatMap, List.mem_map]
    refine ⟨row, hrow, (row.ports[k], row.ports[k + 1]), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp; omega, by simp [List.getElem_zip, List.getElem_tail]⟩
  have toZero : ∀ k (hk : k < row.ports.length), partIndex code row.ports[k] = partIndex code row.ports[0] := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [← step k hk, ih (by omega)]
  rw [toZero i hi, toZero j hj]

/-- The sources of attached gate edges are the printed ports or private vertices of the gate. -/
theorem attached_src_gate {b m : ℕ} (T : Fin m → Σ n, DrawnTemplate b n) (w : Network)
    (valid : w.Valid (templates T) b 0) (g : Fin w.gates.length) (ε : Fin (T (gateIndex T w valid g)).2.edgeCount) :
    (attached T w valid).src (.inr ⟨g, ε⟩) =
      Sum.elim (Sum.inl ∘ printedPorts T w valid g) (fun p => .inr ⟨g, p⟩)
        ((T (gateIndex T w valid g)).2.graph.src ε) := rfl

/-- The targets of attached gate edges are the printed ports or private vertices of the gate. -/
theorem attached_dst_gate {b m : ℕ} (T : Fin m → Σ n, DrawnTemplate b n) (w : Network)
    (valid : w.Valid (templates T) b 0) (g : Fin w.gates.length) (ε : Fin (T (gateIndex T w valid g)).2.edgeCount) :
    (attached T w valid).dst (.inr ⟨g, ε⟩) =
      Sum.elim (Sum.inl ∘ printedPorts T w valid g) (fun p => .inr ⟨g, p⟩)
        ((T (gateIndex T w valid g)).2.graph.dst ε) := rfl

/-! ### Planarity of the network with the root -/

section Planar

variable {b L Rn : ℕ} {arL : Fin L → ℕ} {arR : Fin Rn → ℕ}
variable (TL : (i : Fin L) → DrawnTemplate b (arL i)) (TR : (i : Fin Rn) → DrawnTemplate b (arR i))
variable (code : RawCode) (fits : Fits arL arR code)
variable (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1)
variable (rightCount : ∀ x : Fin code.edgeCount, (sidePorts code.right).count x = 1)
/-- Every root edge has both endpoints below `1 + edgeCount` and label below `b`. -/
theorem rootEdgesBy_valid (tie : ℕ) (htie : tie < b) {tgt : List ℕ → ℕ} (htgt : TargetIn code tgt) :
    ∀ x ∈ rootEdgesBy tie tgt code,
    x.1 < 1 + code.edgeCount ∧ x.2.1 < 1 + code.edgeCount ∧ x.2.2 < b := by
  intro x hx
  simp only [rootEdgesBy, List.mem_map] at hx
  obtain ⟨part, hp, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  exact ⟨by omega, by have := target_lt htgt ⟨j, hj⟩; simp at this ⊢; omega, htie⟩

/-- The root edges are valid. -/
theorem rootEdges_valid (tie : ℕ) (htie : tie < b) : ∀ x ∈ rootEdges tie code,
    x.1 < 1 + code.edgeCount ∧ x.2.1 < 1 + code.edgeCount ∧ x.2.2 < b :=
  rootEdgesBy_valid code tie htie (head_target code)

/-- The index of a gate is below the number of left templates exactly when the gate is on the left
    side. -/
theorem gateIndex_lt_iff' (shift : ℕ) (extra : List (ℕ × ℕ × ℕ))
    (extraValid : ∀ x ∈ extra, x.1 < shift + code.edgeCount ∧ x.2.1 < shift + code.edgeCount ∧ x.2.2 < b)
    (g : Fin (net L shift extra code).gates.length) :
    (gateIndex (family arL arR TL TR) (net L shift extra code) (valid TL TR shift extra code fits extraValid) g).val < L ↔
      gateSide shift extra code g = false := by
  have hl := gates_length (L := L) shift extra code
  change (net L shift extra code).gates[g].1 < L ↔ _
  simp only [gateSide, decide_eq_false_iff_not, not_le]
  by_cases h : g.val < code.left.length
  · rw [show (net L shift extra code).gates[g] = (net L shift extra code).gates[g.val] from rfl,
      gate_left (L := L) shift extra code g.val h]
    simp only [rowGate, zero_add, h, iff_true]
    obtain ⟨hlab, _⟩ := fits.1 _ (List.getElem_mem h)
    exact hlab
  · have hr : g.val - code.left.length < code.right.length := by have := g.isLt; omega
    have key := gate_right (L := L) shift extra code (g.val - code.left.length) hr (by have := g.isLt; omega)
    have key2 : (net L shift extra code).gates[g.val] = rowGate L shift code.right[g.val - code.left.length] := by
      convert key using 2; omega
    rw [show (net L shift extra code).gates[g] = (net L shift extra code).gates[g.val] from rfl, key2]
    simp only [rowGate, h, iff_false, not_lt]
    omega

/-- The validity of the network with one free root and no extra edges. -/
abbrev valid0' := valid TL TR 1 [] code fits (by simp)

variable {tgt : List ℕ → ℕ} (htgt : TargetIn code tgt)

/-- The roots' targets: the chosen variable of every part. -/
def rootTargetBy (j : Fin (parts (variableGraph code)).length) :
    Fin (net L 1 [] code).base.vertices ⊕ Σ g, Fin (family arL arR TL TR
      (gateIndex (family arL arR TL TR) (net L 1 [] code) (valid0' TL TR code fits) g)).2.privateCount :=
  .inl ⟨1 + tgt (parts (variableGraph code))[j], by
    show 1 + _ < 1 + code.edgeCount
    have := target_lt htgt j; omega⟩

variable (tie : ℕ) (htie : tie < b)

/-- The validity of the network with root edges chosen by `tie` and `tgt`. -/
abbrev valid1By := valid TL TR 1 (rootEdgesBy tie tgt code) code fits (rootEdgesBy_valid code tie htie htgt)

/-- The attached graph with the root is the attached graph without it, joined
at the root. -/
def rootAttachedEquiv :
    IncidenceEquiv (StarInsertion.starGraph (attached (family arL arR TL TR) (net L 1 [] code)
        (valid0' TL TR code fits)) (.inl ⟨0, by simp [network]⟩) (rootTargetBy TL TR code fits htgt))
      (attached (family arL arR TL TR) (net L 1 (rootEdgesBy tie tgt code) code)
        (valid1By TL TR code fits htgt tie htie)) where
  vertex := Equiv.refl _
  edge := {
    toFun := fun x => match x with
      | .inl (.inl z) => z.elim0
      | .inl (.inr s) => .inr s
      | .inr j => .inl ⟨j.val, by simp [network, rootEdgesBy]⟩
    invFun := fun y => match y with
      | .inl j => .inr ⟨j.val, by have := j.isLt; simpa [network, rootEdgesBy] using this⟩
      | .inr s => .inl (.inr s)
    left_inv := by rintro ((z | s) | j); exact z.elim0; rfl; rfl
    right_inv := by rintro (j | s) <;> rfl }
  src_eq := by
    rintro ((z | s) | j)
    · exact z.elim0
    · rfl
    · change Sum.inl _ = Sum.inl _
      apply congrArg Sum.inl; apply Fin.ext
      simp [MixedCode.toMultiGraph, network, rootEdgesBy]
  dst_eq := by
    rintro ((z | s) | j)
    · exact z.elim0
    · rfl
    · change Sum.inl _ = Sum.inl _
      apply congrArg Sum.inl; apply Fin.ext
      simp [MixedCode.toMultiGraph, network, rootEdgesBy]

/-- The row of every gate of the network is a left or right row of the code. -/
theorem gateRow_mem (shift : ℕ) (extra : List (ℕ × ℕ × ℕ)) (g : Fin (net L shift extra code).gates.length) :
    gateRow shift extra code g ∈ code.left ++ code.right := by
  unfold gateRow
  split_ifs with h
  · exact List.mem_append_left _ (List.getElem_mem _)
  · exact List.mem_append_right _ (List.getElem_mem _)

/-- Component labels on the attached graph without the root edges. -/
def rootLabel : (Fin (net L 1 [] code).base.vertices ⊕ Σ g, Fin (family arL arR TL TR
    (gateIndex (family arL arR TL TR) (net L 1 [] code) (valid0' TL TR code fits) g)).2.privateCount) → ℕ
  | .inl v => partIndex code (v.val - 1)
  | .inr ⟨g, _⟩ => if h : 0 < (gateRow 1 [] code g).ports.length then
      partIndex code (gateRow 1 [] code g).ports[0] else 0

include htie fits leftCount rightCount htgt in
/-- **The compiled network with the free root tied to any chosen variable of
every part is plane.** -/
theorem rootNetworkBy_planarValid (plane : code.IsPlane)
    (hdeg : ∀ k : Fin (L + Rn), k.val < L → ∀ p : Fin (family arL arR TL TR k).1,
      ∃ ε, (family arL arR TL TR k).2.graph.src ε = .inl p ∨ (family arL arR TL TR k).2.graph.dst ε = .inl p) :
    (compile (templates (family arL arR TL TR)) (rootNetworkBy L tie tgt code)).PlanarValid b 0 := by
  let T := family arL arR TL TR
  have v0 := valid0' TL TR code fits
  have P0 := network_planarValid code leftCount rightCount L TL TR 1 fits plane
  rw [planarValid_iff _ (compiled_valid T (net L 1 [] code) v0)] at P0
  have A0 := (compileIncidenceEquiv T (net L 1 [] code) v0).planar_iff.mpr P0
  have pp : ∀ g (i : Fin (arity T (net L 1 [] code) v0 g)),
      (printedPorts T (net L 1 [] code) v0 g i).val = 1 + (slotEdge TL TR 1 [] code fits (by simp) g i).val :=
    fun g i => printedPorts_eq TL TR 1 [] code fits (by simp) g i
  have star := StarInsertion.starGraph_planar _ A0 (.inl ⟨0, by simp [network]⟩) (rootTargetBy TL TR code fits htgt)
    (by
      rintro (z | ⟨g, ε⟩)
      · exact z.elim0
      · constructor
        · rw [attached_src_gate]
          rcases (T _).2.graph.src ε with i | q
          · intro h; have := congrArg Fin.val (Sum.inl_injective h); simp [pp] at this
          · exact Sum.inr_ne_inl
        · rw [attached_dst_gate]
          rcases (T _).2.graph.dst ε with i | q
          · intro h; have := congrArg Fin.val (Sum.inl_injective h); simp [pp] at this
          · exact Sum.inr_ne_inl)
    (fun j h => by have := congrArg Fin.val (Sum.inl_injective h); simp at this)
    (by
      intro j k h
      have h' := congrArg Fin.val (Sum.inl_injective h)
      simp only [Nat.add_left_cancel_iff] at h'
      have := partIndex_target htgt j
      rw [h', partIndex_target htgt k] at this
      exact Fin.ext this.symm)
    (by
      intro j
      let hj := tgt (parts (variableGraph code))[j]
      let s := (slotEquiv TL TR 1 [] code fits (by simp) leftCount rightCount).symm (⟨hj, target_lt htgt j⟩, false)
      have hs : slotDart TL TR 1 [] code fits (by simp) s = (⟨hj, target_lt htgt j⟩, false) :=
        (slotEquiv TL TR 1 [] code fits (by simp) leftCount rightCount).apply_symm_apply _
      have side : gateSide 1 [] code s.1 = false := congrArg Prod.snd hs
      obtain ⟨ε, hε⟩ := hdeg _ ((gateIndex_lt_iff' TL TR code fits 1 [] (by simp) s.1).mpr side) s.2
      have hp : printedPorts T (net L 1 [] code) v0 s.1 s.2 = ⟨1 + hj, by
          show 1 + hj < 1 + code.edgeCount; have := target_lt htgt j; omega⟩ := by
        apply Fin.ext; rw [pp]; exact congrArg (fun x => 1 + x.1.val) hs
      refine ⟨.inr ⟨s.1, ε⟩, ?_⟩
      rcases hε with h | h
      · left
        rw [attached_src_gate]
        rw [h]; simp only [Sum.elim_inl, Function.comp_apply, hp]; rfl
      · right
        rw [attached_dst_gate]
        rw [h]; simp only [Sum.elim_inl, Function.comp_apply, hp]; rfl)
    (rootLabel TL TR code fits)
    (by
      rintro (z | ⟨g, ε⟩)
      · exact z.elim0
      have key : ∀ x : Fin (arity T (net L 1 [] code) v0 g) ⊕ Fin (T (gateIndex T _ v0 g)).2.privateCount,
          rootLabel TL TR code fits (Sum.elim (Sum.inl ∘ printedPorts T _ v0 g)
            (fun p => (.inr ⟨g, p⟩ : Fin (net L 1 [] code).base.vertices ⊕ Σ g, Fin (T (gateIndex T _ v0 g)).2.privateCount)) x) =
            if h : 0 < (gateRow 1 [] code g).ports.length then
              partIndex code (gateRow 1 [] code g).ports[0] else 0 := by
        rintro (i | q)
        · have ar := arity_eq TL TR 1 [] code fits (by simp) g
          have hi : i.val < (gateRow 1 [] code g).ports.length := ar ▸ i.isLt
          simp only [Sum.elim_inl, Function.comp_apply, rootLabel, pp, Nat.add_sub_cancel_left]
          rw [dite_eq_left_of_eq_true (eq_true (by omega : 0 < (gateRow 1 [] code g).ports.length))]
          simp only [slotEdge, List.get_eq_getElem, Fin.val_cast]
          exact partIndex_row code _ (gateRow_mem code 1 [] g) _ _ hi _
        · rfl
      rw [attached_src_gate, attached_dst_gate, key, key])
    (fun j => by
      simp only [rootTargetBy, rootLabel, Nat.add_sub_cancel_left]
      exact partIndex_target htgt j)
  have A1 := (rootAttachedEquiv TL TR code fits htgt tie htie).planar_iff.mp star
  rw [planarValid_iff _ (compiled_valid T _ (valid1By TL TR code fits htgt tie htie))]
  exact (compileIncidenceEquiv T _ (valid1By TL TR code fits htgt tie htie)).planar_iff.mp A1

include htie fits leftCount rightCount in
/-- **The compiled network with the free root is plane.** -/
theorem rootNetwork_planarValid (plane : code.IsPlane)
    (hdeg : ∀ k : Fin (L + Rn), k.val < L → ∀ p : Fin (family arL arR TL TR k).1,
      ∃ ε, (family arL arR TL TR k).2.graph.src ε = .inl p ∨ (family arL arR TL TR k).2.graph.dst ε = .inl p) :
    (compile (templates (family arL arR TL TR)) (rootNetwork L tie code)).PlanarValid b 0 :=
  rootNetworkBy_planarValid TL TR code fits leftCount rightCount (head_target code) tie htie plane hdeg

end Planar

end SymPlGH.HolantNetwork
