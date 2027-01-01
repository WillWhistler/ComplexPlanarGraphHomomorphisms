module

public import SymPlGH.Problem.GateChords
public import SymPlGH.Problem.CableRibbonFace
public import SymPlGH.Problem.CablePairPlane
public import SymPlGH.Geometry.PlaneTwoRoot
public import SymPlGH.Geometry.PlaneEdgeMoves

/-!
# The gate network with two roots at consecutive ports is plane with its roots on one face

See Section 37. Let
the root `0` be tied to the variable `tgt₀ P` and the root `1` to the variable
`tgt₁ P` of every part `P` of a plane code, the two variables being consecutive
ports of one left row (`pairRootNetwork_pairCofacial`). Then the compiled gate
network is plane with its two roots on one face. Argument:

* at the row of every part, a chord joins the two ports along the boundary arc
  of the disc of its template (`OrderedGateFamily.attached_chords_planar`);
* the two roots have no edges, so an edge between them keeps the graph plane
  (`EdgeMoves.withEdge_isolated_planar`);
* the parts are separated by their labels, so the ties of the root `0` to one
  end and of the root `1` to the other end of every chord keep the graph plane
  (`TwoRoot.twoRootGraph_planar`); deleting the chords and the edge between the
  roots leaves the compiled network.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork SymPlGH.OrderedGateFamily SymPlGH.Statement SymPlGH.Bridge Fisher
open PlanarHom.GraphComponentCode SymPlGH.TwoRoot SymPlGH.EdgeMoves
open scoped Classical

variable {d b : ℕ} (pal : Presentation d) {F : PlanarCounting.Statement.ExactFieldPresentation}
variable {C : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ C}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, BinaryDrawing ι M colour (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, BinaryDrawing ι M colour (pal.palette.right.get i))
variable (tie bt₀ bt₁ : Fin b)

/-- The part of a left row, read at its first port. -/
def rowPart (code : RawCode) (r : ℕ) : ℕ :=
  if h : r < code.left.length then
    (if h' : 0 < code.left[r].ports.length then partIndex code code.left[r].ports[0] else 0)
  else 0

/-- The part of a row is the part of each of its ports. -/
theorem rowPart_eq (code : RawCode) (r : ℕ) (hr : r < code.left.length) (p : ℕ)
    (hp : p < code.left[r].ports.length) : rowPart code r = partIndex code code.left[r].ports[p] := by
  have h0 : 0 < code.left[r].ports.length := by omega
  unfold rowPart
  simp only [hr, h0, ↓reduceDIte]
  exact partIndex_row code _ (List.mem_append_left _ (List.getElem_mem hr)) _ _ (by omega) hp

/-- **The compiled gate network with two roots tied to consecutive ports of one
left row in every part is plane, with the two roots on one face.** -/
theorem pairRootNetwork_pairCofacial (code : RawCode) (well : code.WellFormed pal.palette)
    (plane : code.IsPlane) {tgt₀ tgt₁ : List ℕ → ℕ} (h₀ : TargetIn code tgt₀) (h₁ : TargetIn code tgt₁)
    (row at₀ : Fin (parts (variableGraph code)).length → ℕ) (hrow : ∀ j, row j < code.left.length)
    (hat : ∀ j, at₀ j + 1 < (code.left[row j]'(hrow j)).ports.length)
    (hfst : ∀ j, ((code.left[row j]'(hrow j)).ports[at₀ j]'(by have := hat j; omega)).val =
      tgt₀ (parts (variableGraph code))[j])
    (hsnd : ∀ j, ((code.left[row j]'(hrow j)).ports[at₀ j + 1]'(hat j)).val =
      tgt₁ (parts (variableGraph code))[j])
    (hne : ∀ j : Fin (parts (variableGraph code)).length, tgt₀ (parts (variableGraph code))[j] ≠ tgt₁ (parts (variableGraph code))[j]) :
    MixedRootedPair.PairCofacial b ((0, 1), compile (templates (drawnFamily pal.palette drawLeft drawRight tie))
      (pairRootNetworkBy pal.palette.left.length bt₀.val bt₁.val tgt₀ tgt₁ code)) := by
  let L := pal.palette.left.length
  let TL := leftTemplate pal.palette drawLeft tie
  let TR := rightTemplate pal.palette drawRight
  let fits := fits_of_wellFormed pal.palette code well
  let c := (parts (variableGraph code)).length
  let extra := pairRootEdgesBy bt₀.val bt₁.val tgt₀ tgt₁ code
  have extraValid := pairRootEdgesBy_valid code bt₀.val bt₁.val bt₀.isLt bt₁.isLt h₀ h₁
  have validE : (network L 2 extra code).Valid (templates (Tf L TL TR)) b 0 :=
    network_valid TL TR 2 extra code fits extraValid
  have hextra : extra.length = c + c := by simp [extra, pairRootEdgesBy, c]
  let v0 := valid0 code L TL TR 2 fits
  obtain ⟨D⟩ := exists_hostDrawing_of_rotation (Tf L TL TR) (net0 code L 2) v0
    (spokeRows code well.2.2.1 well.2.2.2 L TL TR 2 fits)
    (spokeRows_plane code well.2.2.1 well.2.2.2 L TL TR 2 fits plane) (fun g => rfl)
  -- the gates of the chosen rows and the chord positions
  have hgl : ∀ j, row j < (net0 code L 2).gates.length := fun j => by
    rw [gates_length]; have := hrow j; omega
  let gate : Fin c → Fin (net0 code L 2).gates.length := fun j => ⟨row j, hgl j⟩
  have growEq : ∀ j, gateRow 2 [] code (gate j) = code.left[row j]'(hrow j) := fun j => by
    simp [gateRow, gate, hrow j]
  have harity : ∀ j, arity (Tf L TL TR) (net0 code L 2) v0 (gate j) =
      (code.left[row j]'(hrow j)).ports.length := fun j => by
    rw [arity_eq TL TR 2 [] code fits (by simp) (gate j), growEq]
  let pos : ∀ j, Fin (arity (Tf L TL TR) (net0 code L 2) v0 (gate j) - 1) := fun j =>
    ⟨at₀ j, by rw [harity]; have := hat j; omega⟩
  have pp : ∀ g i, (printedPorts (Tf L TL TR) (net0 code L 2) v0 g i).val =
      2 + (slotEdge TL TR 2 [] code fits (by simp) g i).val :=
    fun g i => printedPorts_eq TL TR 2 [] code fits (by simp) g i
  have port : ∀ j (k : Fin (arity (Tf L TL TR) (net0 code L 2) v0 (gate j)))
      (hk : k.val < (code.left[row j]'(hrow j)).ports.length),
      (printedPorts (Tf L TL TR) (net0 code L 2) v0 (gate j) k).val =
        2 + ((code.left[row j]'(hrow j)).ports[k.val]).val := by
    intro j k hk
    rw [pp]
    unfold slotEdge
    simp only [List.get_eq_getElem, Fin.val_cast]
    congr 2
    simp only [growEq]
  have srcj : ∀ j, (printedPorts (Tf L TL TR) (net0 code L 2) v0 (gate j) (pathSource (pos j))).val =
      2 + tgt₀ (parts (variableGraph code))[j] := by
    intro j
    rw [port j _ (by simp [pathSource, pos]; have := hat j; omega), ← hfst j]
    rfl
  have dstj : ∀ j, (printedPorts (Tf L TL TR) (net0 code L 2) v0 (gate j) (pathTarget (pos j))).val =
      2 + tgt₁ (parts (variableGraph code))[j] := by
    intro j
    rw [port j _ (by simp [pathTarget, pos]; have := hat j; omega), ← hsnd j]
    rfl
  have hpart : ∀ j, rowPart code (row j) = j.val := fun j => by
    rw [rowPart_eq code (row j) (hrow j) (at₀ j) (by have := hat j; omega), hfst j]
    exact partIndex_target h₀ j
  have hgate : Function.Injective gate := fun j k h => by
    have e := congrArg (fun g : Fin (net0 code L 2).gates.length => rowPart code g.val) h
    simp only [gate, hpart] at e
    exact Fin.ext e
  -- the attached graph with the chords and an edge between the roots
  let G1 := SymPlGH.OrderedGateFamily.attachedGraph ((net0 code L 2).base.toMultiGraph v0.1).src
    ((net0 code L 2).base.toMultiGraph v0.1).dst (printedPorts (Tf L TL TR) (net0 code L 2) v0)
    (chordsInner (Tf L TL TR) (net0 code L 2) v0 gate pos)
  have P1 : G1.Planar := attached_chords_planar _ _ _ gate pos hgate D
  let r0 : Fin (net0 code L 2).base.vertices := ⟨0, by simp [network]⟩
  let r1 : Fin (net0 code L 2).base.vertices := ⟨1, by simp [network]; omega⟩
  have hnone : ∀ z : Fin (net0 code L 2).base.edges.length, False := fun z => by
    have := z.isLt; simp [network] at this
  have elimGe : ∀ g (y : Fin (arity (Tf L TL TR) (net0 code L 2) v0 g) ⊕
      Fin ((Tf L TL TR) (gateIndex (Tf L TL TR) (net0 code L 2) v0 g)).2.privateCount) x,
      Sum.elim (Sum.inl ∘ printedPorts (Tf L TL TR) (net0 code L 2) v0 g)
        (fun p => (.inr ⟨g, p⟩ : Fin (net0 code L 2).base.vertices ⊕ Σ g,
          Fin ((Tf L TL TR) (gateIndex (Tf L TL TR) (net0 code L 2) v0 g)).2.privateCount)) y = .inl x →
        2 ≤ x.val := by
    rintro g (i | q) x h
    · simp only [Sum.elim_inl, Function.comp_apply, Sum.inl.injEq] at h
      rw [← h, pp]; omega
    · simp at h
  have srcGe : ∀ e x, G1.src e = .inl x → 2 ≤ x.val := by
    rintro (z | ⟨g, ε⟩) x h
    · exact (hnone z).elim
    · exact elimGe g _ x h
  have dstGe : ∀ e x, G1.dst e = .inl x → 2 ≤ x.val := by
    rintro (z | ⟨g, ε⟩) x h
    · exact (hnone z).elim
    · exact elimGe g _ x h
  have P2 : (G1.withEdge (.inl r0) (.inl r1)).Planar :=
    withEdge_isolated_planar G1 P1 _ _ (by simp [r0, r1])
      (fun e => ⟨fun h => by have := srcGe e _ h; simp [r0] at this,
        fun h => by have := dstGe e _ h; simp [r0] at this⟩)
      (fun e => ⟨fun h => by have := srcGe e _ h; simp [r1] at this,
        fun h => by have := dstGe e _ h; simp [r1] at this⟩)
  -- labels: `c` at the roots, the part elsewhere
  let G := G1.withEdge (.inl r0) (.inl r1)
  let rowLab : Fin (net0 code L 2).gates.length → ℕ := fun g =>
    if h : 0 < (gateRow (L := L) 2 [] code g).ports.length then
      partIndex code (gateRow (L := L) 2 [] code g).ports[0] else 0
  let lab : Fin (net0 code L 2).base.vertices ⊕ (Σ g, Fin ((Tf L TL TR)
      (gateIndex (Tf L TL TR) (net0 code L 2) v0 g)).2.privateCount) → ℕ :=
    Sum.elim (fun v => if v.val < 2 then c else partIndex code (v.val - 2)) (fun x => rowLab x.1)
  have key : ∀ g (y : Fin (arity (Tf L TL TR) (net0 code L 2) v0 g) ⊕
      Fin ((Tf L TL TR) (gateIndex (Tf L TL TR) (net0 code L 2) v0 g)).2.privateCount),
      lab (Sum.elim (Sum.inl ∘ printedPorts (Tf L TL TR) (net0 code L 2) v0 g)
        (fun p => (.inr ⟨g, p⟩ : Fin (net0 code L 2).base.vertices ⊕ Σ g,
          Fin ((Tf L TL TR) (gateIndex (Tf L TL TR) (net0 code L 2) v0 g)).2.privateCount)) y) = rowLab g := by
    rintro g (i | q)
    · have ar := arity_eq TL TR 2 [] code fits (by simp) g
      have hi : i.val < (gateRow (L := L) 2 [] code g).ports.length := ar ▸ i.isLt
      have h2 : ¬ ((printedPorts (Tf L TL TR) (net0 code L 2) v0 g i).val < 2) := by rw [pp]; omega
      simp only [Sum.elim_inl, Function.comp_apply, lab, h2, ↓reduceIte, rowLab]
      rw [pp, Nat.add_sub_cancel_left, dite_eq_left_of_eq_true (eq_true (by omega))]
      simp only [slotEdge, List.get_eq_getElem, Fin.val_cast]
      exact partIndex_row code _ (gateRow_mem code 2 [] g) _ _ hi _
    · rfl
  have hlab : ∀ e, lab (G.src e) = lab (G.dst e) := by
    rintro ((z | ⟨g, ε⟩) | u)
    · exact (hnone z).elim
    · exact (key g _).trans (key g _).symm
    · simp [G, MultiGraph.withEdge, lab, r0, r1]
  let χ : Fin c → (Fin (net0 code L 2).base.edges.length ⊕ Σ g, (Fin ((Tf L TL TR)
      (gateIndex (Tf L TL TR) (net0 code L 2) v0 g)).2.edgeCount ⊕ {j : Fin c // gate j = g})) ⊕ Unit :=
    fun j => .inl (.inr ⟨gate j, .inr ⟨j, rfl⟩⟩)
  have srcχ : ∀ j, G.src (χ j) = .inl (printedPorts (Tf L TL TR) (net0 code L 2) v0 (gate j) (pathSource (pos j))) :=
    fun j => rfl
  have dstχ : ∀ j, G.dst (χ j) = .inl (printedPorts (Tf L TL TR) (net0 code L 2) v0 (gate j) (pathTarget (pos j))) :=
    fun j => rfl
  have hζ : lab (G.src (.inr ())) = c := by simp [G, MultiGraph.withEdge, lab, r0]
  have hχ : ∀ j, lab (G.src (χ j)) = j := by
    intro j
    have h2 : ¬ ((printedPorts (Tf L TL TR) (net0 code L 2) v0 (gate j) (pathSource (pos j))).val < 2) := by
      rw [srcj]; omega
    rw [srcχ]
    simp only [lab, Sum.elim_inl, h2, ↓reduceIte]
    rw [srcj, Nat.add_sub_cancel_left]
    exact partIndex_target h₀ j
  have hloop : ∀ j, G.src (χ j) ≠ G.dst (χ j) := by
    intro j h
    rw [srcχ, dstχ] at h
    have := congrArg Fin.val (Sum.inl_injective h)
    rw [srcj, dstj] at this
    exact hne j (by omega)
  have hroots : G.src (.inr ()) ≠ G.dst (.inr ()) := by simp [G, MultiGraph.withEdge, r0, r1]
  have T2 := twoRootGraph_planar G P2 (.inr ()) χ lab hlab hζ hχ hloop hroots
  -- the compiled network with an edge between its roots embeds into this graph
  let netE := network L 2 extra code
  have ex0 : ∀ k (hk : k < c), extra[k]'(by omega) = (0, 2 + tgt₀ (parts (variableGraph code))[k], bt₀.val) := by
    intro k hk
    simp only [extra, pairRootEdgesBy]
    rw [List.getElem_append_left (by simpa [c] using hk)]
    simp
  have ex1 : ∀ k (hk1 : c ≤ k) (hk2 : k < c + c),
      extra[k]'(by omega) = (1, 2 + tgt₁ (parts (variableGraph code))[(⟨k - c, by omega⟩ : Fin c)], bt₁.val) := by
    intro k hk1 hk2
    simp only [extra, pairRootEdgesBy]
    rw [List.getElem_append_right (by simpa [c] using hk1)]
    simp [c]
  have kext : ∀ k : Fin netE.base.edges.length, k.val < extra.length := fun k => k.isLt
  have klt : ∀ k : Fin netE.base.edges.length, k.val < c + c := fun k => by
    have := k.isLt; change k.val < extra.length at this; omega
  let em : (Fin netE.base.edges.length ⊕ Σ g : Fin netE.gates.length,
      Fin ((Tf L TL TR) (gateIndex (Tf L TL TR) netE validE g)).2.edgeCount) ⊕ Unit →
      ((Fin (net0 code L 2).base.edges.length ⊕ Σ g, (Fin ((Tf L TL TR)
        (gateIndex (Tf L TL TR) (net0 code L 2) v0 g)).2.edgeCount ⊕ {j : Fin c // gate j = g})) ⊕ Unit) ⊕
        (Fin c ⊕ Fin c) :=
    Sum.elim (Sum.elim
      (fun k => if h : k.val < c then .inr (.inl ⟨k.val, h⟩)
        else .inr (.inr ⟨k.val - c, by have := klt k; omega⟩))
      (fun x => .inl (.inl (.inr ⟨x.1, .inl x.2⟩))))
      (fun _ => .inl (.inr ()))
  have hem : Function.Injective em := by
    rintro ((k | ⟨g, ε⟩) | u) ((k' | ⟨g', ε'⟩) | u') h <;>
      simp only [em, Sum.elim_inl, Sum.elim_inr] at h
    · split_ifs at h with c1 c2 c2
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at h
        exact congrArg _ (congrArg _ (Fin.ext h))
      · simp at h
      · simp at h
      · simp only [Sum.inr.injEq, Fin.mk.injEq] at h
        exact congrArg _ (congrArg _ (Fin.ext (by omega)))
    · split_ifs at h
    · split_ifs at h
    · split_ifs at h
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at h
      cases h
      rfl
    · simp at h
    · split_ifs at h
    · simp at h
    · rfl
  let S := (attached (Tf L TL TR) netE validE).withEdge (.inl r0) (.inl r1)
  have Sp : S.Planar := by
    refine planar_of_embedding S _ id Function.injective_id em hem ?_ ?_ T2
    · rintro ((k | ⟨g, ε⟩) | u)
      · simp only [em, Sum.elim_inl]
        split_ifs with hk
        · apply congrArg Sum.inl
          apply Fin.ext
          change 0 = (extra[k.val]'(kext k)).1
          rw [ex0 k.val hk]
        · apply congrArg Sum.inl
          apply Fin.ext
          change 1 = (extra[k.val]'(kext k)).1
          rw [ex1 k.val (by omega) (klt k)]
      · rfl
      · rfl
    · rintro ((k | ⟨g, ε⟩) | u)
      · simp only [em, Sum.elim_inl]
        split_ifs with hk
        · apply congrArg Sum.inl
          apply Fin.ext
          change (printedPorts (Tf L TL TR) (net0 code L 2) v0 (gate ⟨k.val, hk⟩)
            (pathSource (pos ⟨k.val, hk⟩))).val = (extra[k.val]'(kext k)).2.1
          rw [srcj, ex0 k.val hk]; rfl
        · apply congrArg Sum.inl
          apply Fin.ext
          change (printedPorts (Tf L TL TR) (net0 code L 2) v0 (gate ⟨k.val - c, by have := klt k; omega⟩)
            (pathTarget (pos ⟨k.val - c, by have := klt k; omega⟩))).val = (extra[k.val]'(kext k)).2.1
          rw [dstj, ex1 k.val (by omega) (klt k)]
      · rfl
      · rfl
  -- the compiled network
  have hv := compiled_valid (Tf L TL TR) netE validE
  have hV : 2 ≤ (compile (templates (Tf L TL TR)) netE).vertices := by
    rw [compile_vertices]
    exact le_trans (show 2 ≤ 2 + code.edgeCount by omega) (Nat.le_add_right _ _)
  refine ⟨hv, lt_of_lt_of_le (by norm_num) hV, lt_of_lt_of_le (by norm_num) hV, zero_ne_one, ?_⟩
  refine (exists_cofacialDrawing_iff_withEdge_planar _ _ (by simp)).mpr ?_
  have P := (incidenceEquivWithEdge (compileIncidenceEquiv (Tf L TL TR) netE validE)
    (.inl r0) (.inl r1)).planar_iff.mp Sp
  have e0 : attachedVertexEquiv (Tf L TL TR) netE validE (.inl r0) = ⟨0, by omega⟩ :=
    Fin.ext (attachedVertexEquiv_base _ _ _ _)
  have e1 : attachedVertexEquiv (Tf L TL TR) netE validE (.inl r1) = ⟨1, by omega⟩ :=
    Fin.ext (attachedVertexEquiv_base _ _ _ _)
  change ((compile (templates (Tf L TL TR)) netE).toMultiGraph hv).withEdge
    (attachedVertexEquiv (Tf L TL TR) netE validE (.inl r0))
    (attachedVertexEquiv (Tf L TL TR) netE validE (.inl r1)) |>.Planar at P
  rw [e0, e1] at P
  exact P

end SymPlGH.HolantNetwork
