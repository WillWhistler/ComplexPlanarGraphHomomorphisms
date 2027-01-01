module

public import SymPlGH.Problem.HolantRootedCompileOn
public import SymPlGH.Problem.HolantDrawnBalance

/-!
# The rooted planar compiler with undirected charge balance

The tally of a compiled gate network with shifted variables and extra base
edges is the tally of the extra edges plus, at every variable, the port
tallies of its two gates (`listTally_shiftedNetwork`). In the rooted compiled
graph the root edges and the rims carry the block tie; when its charge is
zero, the drawings' tallies give zero tally at every vertex, as in the
unrooted compiler (`rootedHolantCompileOn_undirected`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork SymPlGH.OrderedGateFamily SymPlGH.FlattenBlocks SymPlGH.Statement
open SymPlGH.Bridge PlanarCounting.Statement SymPlGH.MixedRootedClass SymPlGH.Hardness.Ordinary
open scoped Classical

section Shifted

variable {b L Rn : ℕ} {arL : Fin L → ℕ} {arR : Fin Rn → ℕ}
variable (TL : (i : Fin L) → DrawnTemplate b (arL i)) (TR : (i : Fin Rn) → DrawnTemplate b (arR i))
variable (shift : ℕ) (extra : List (ℕ × ℕ × ℕ)) (code : RawCode) (fits : Fits arL arR code)
variable (extraValid : ∀ x ∈ extra, x.1 < shift + code.edgeCount ∧ x.2.1 < shift + code.edgeCount ∧ x.2.2 < b)
variable (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1)
variable (rightCount : ∀ x : Fin code.edgeCount, (sidePorts code.right).count x = 1)

include fits extraValid leftCount rightCount in
/-- **The tallies of a compiled gate network with shifted variables and extra edges.** -/
theorem listTally_shiftedNetwork (charge : Fin b → ℤ) (κ : Bool → ℤ)
    (hfam : ∀ k : Fin (L + Rn), (∀ p, templateTally charge (family arL arR TL TR k).2 (.inr p) = 0) ∧
      ∀ i, templateTally charge (family arL arR TL TR k).2 (.inl i) = if k.val < L then κ false else κ true)
    (v : ℕ) :
    listTally charge (compile (templates (family arL arR TL TR)) (net L shift extra code)).edges v =
      listTally charge extra v + if shift ≤ v ∧ v - shift < code.edgeCount then κ false + κ true else 0 := by
  let T := family arL arR TL TR
  let w := net L shift extra code
  let hv := valid TL TR shift extra code fits extraValid
  change listTally charge (compile (templates T) ⟨w.base, w.gates⟩).edges v = _
  rw [listTally_compile]
  have hbase : listTally charge w.base.edges v = listTally charge extra v := rfl
  rw [hbase]
  congr 1
  have hgate (g : Fin w.gates.length) : listTally charge (gateEdges (templates T) w.base.vertices w.gates g) v =
      ∑ i : Fin (arity T w hv g), if shift + (slotDart TL TR shift extra code fits extraValid ⟨g, i⟩).1.val = v then
        κ (gateSide shift extra code g) else 0 := by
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
    have hport : w.gates[g].2.getD i.val 0 = shift + (slotDart TL TR shift extra code fits extraValid ⟨g, i⟩).1.val :=
      printedPorts_eq TL TR shift extra code fits extraValid g i
    simp only [Sum.elim_inl, hport]
    congr 1
    by_cases hs : gateSide shift extra code g = false
    · have hlt := (gateIndex_lt_iff' TL TR code fits shift extra extraValid g).mpr hs
      simp only [hs]
      exact ite_eq_left_iff.mpr fun h => absurd hlt h
    · have hn : ¬ (gateIndex T w hv g).val < L :=
        fun h => hs ((gateIndex_lt_iff' TL TR code fits shift extra extraValid g).mp h)
      simp only [Bool.not_eq_false] at hs
      simp only [hs]
      exact ite_eq_right_iff.mpr fun h => absurd h hn
  simp only [hgate]
  rw [← Fintype.sum_sigma (fun s : Slots TL TR shift extra code fits extraValid =>
    if shift + (slotDart TL TR shift extra code fits extraValid s).1.val = v then
      κ (gateSide shift extra code s.1) else 0)]
  refine (Fintype.sum_equiv (slotEquiv TL TR shift extra code fits extraValid leftCount rightCount)
    _ (fun d : Dart code => if shift + d.1.val = v then κ d.2 else 0) (fun s => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  by_cases hv' : shift ≤ v ∧ v - shift < code.edgeCount
  · simp only [hv', and_self, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨v - shift, hv'.2⟩]
    · have : shift + (v - shift) = v := by omega
      simp [this, add_comm]
    · intro e _ he
      have : shift + e.val ≠ v := fun h => he (Fin.ext (by simp; omega))
      simp [this]
    · simp
  · simp only [hv', ↓reduceIte]
    apply Finset.sum_eq_zero; intro e _
    have : shift + e.val ≠ v := fun h => hv' ⟨by omega, by have := e.isLt; omega⟩
    simp [this]

end Shifted

/-- The tally of a rim graph whose rim edges have charge zero. -/
theorem graphTally_rim {n : ℕ} {V E : Type} [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E)
    (wt : E → ℤ) (x : Fin n ⊕ V) :
    graphTally (rimGraph G) (Sum.elim wt fun _ => 0) x = graphTally G wt x := by
  unfold graphTally
  rw [Fintype.sum_sum_type]
  simp [rimUpTo]
  convert rfl

variable {d b : ℕ} (pal : Presentation d) {F : ExactFieldPresentation}
variable {C Bk : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ C}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, BinaryDrawing ι M colour (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, BinaryDrawing ι M colour (pal.palette.right.get i))
variable (tie bt : Fin b) (charge : Fin b → ℤ)
variable (leftPrivate : ∀ i v, graphTally (drawLeft i).graph (fun e => charge ((drawLeft i).kind e)) (.inr v) = 0)
variable (leftPort : ∀ i p,
  graphTally (drawLeft i).graph (fun e => charge ((drawLeft i).kind e)) (.inl p) + charge tie = 0)
variable (rightPrivate : ∀ i v, graphTally (drawRight i).graph (fun e => charge ((drawRight i).kind e)) (.inr v) = 0)
variable (rightPort : ∀ i p,
  graphTally (drawRight i).graph (fun e => charge ((drawRight i).kind e)) (.inl p) + charge tie = 0)
variable (btZero : charge bt = 0)

include leftPrivate leftPort rightPrivate rightPort btZero in
/-- **The rooted compiled graph has zero undirected tally at every vertex.** -/
theorem rootedGraph_tally (code : RawCode) (well : code.WellFormed pal.palette) (v : ℕ) :
    listTally charge (rootedGraph pal.palette drawLeft drawRight tie bt code).edges v = 0 := by
  have hfam : ∀ k : Fin (pal.palette.left.length + pal.palette.right.length),
      (∀ p, templateTally charge (rootedFamily pal.palette drawLeft drawRight tie bt k).2 (.inr p) = 0) ∧
      ∀ i, templateTally charge (rootedFamily pal.palette drawLeft drawRight tie bt k).2 (.inl i) =
        if k.val < pal.palette.left.length then charge tie else -charge tie := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [show rootedFamily pal.palette drawLeft drawRight tie bt (Fin.castAdd _ i) =
          ⟨_, rootedLeftTemplate pal.palette drawLeft tie bt i⟩ from family_left _ _ i]
      simp only [Fin.val_castAdd, i.isLt, ↓reduceIte]
      let D := drawLeft i
      let n := (pal.palette.left.get i).arity
      let lab : D.E ⊕ Fin (n - 1) → Fin b := Sum.elim D.kind fun _ => bt
      let e := (Equiv.refl (Fin n)).sumCongr (Fintype.equivFin (Fin n ⊕ D.V))
      have tl := templateTally_ofDrawing charge (portStemGraph (rimGraph D.graph)) D.drawing.rim.portStems
        (Sum.elim lab fun _ => tie)
      have wt : (fun e : (D.E ⊕ Fin (n - 1)) ⊕ Fin n => charge (Sum.elim lab (fun _ => tie) e)) =
          Sum.elim (Sum.elim (fun e => charge (D.kind e)) fun _ => 0) (fun _ => charge tie) := by
        funext x; rcases x with (x | x) | x
        · rfl
        · exact btZero
        · rfl
      change (∀ p, templateTally charge (DrawnTemplate.ofDrawing (portStemGraph (rimGraph D.graph))
          D.drawing.rim.portStems (Sum.elim lab fun _ => tie)) (.inr p) = 0) ∧
        ∀ q, templateTally charge (DrawnTemplate.ofDrawing (portStemGraph (rimGraph D.graph))
          D.drawing.rim.portStems (Sum.elim lab fun _ => tie)) (.inl q) = charge tie
      have aux : ∀ y, templateTally charge (DrawnTemplate.ofDrawing (portStemGraph (rimGraph D.graph))
          D.drawing.rim.portStems (Sum.elim lab fun _ => tie)) (e (.inr y)) = 0 := by
        intro y
        rw [tl, wt]
        rcases y with q | v
        · rw [graphTally_stem_old, graphTally_rim, leftPort]
        · rw [graphTally_stem_private, graphTally_rim, leftPrivate]
      refine ⟨fun p => ?_, fun q => ?_⟩
      · have := aux ((Fintype.equivFin _).symm p)
        refine (congrArg (templateTally charge _) ?_).trans this
        exact congrArg Sum.inr ((Fintype.equivFin _).apply_symm_apply p).symm
      · have := tl (.inl q)
        rw [wt, graphTally_stem_new] at this
        exact this
    · rw [show rootedFamily pal.palette drawLeft drawRight tie bt (Fin.natAdd _ j) =
          ⟨_, rootedRightTemplate pal.palette drawRight bt j⟩ from family_right _ _ j]
      simp only [Fin.val_natAdd]
      have hn : ¬ pal.palette.left.length + j.val < pal.palette.left.length := by omega
      simp only [hn, ↓reduceIte]
      let D := drawRight j
      let n := (pal.palette.right.get j).arity
      let lab : D.E ⊕ Fin (n - 1) → Fin b := Sum.elim D.kind fun _ => bt
      have tl := templateTally_ofDrawing charge (rimGraph D.graph) D.drawing.rim lab
      have wt : (fun e : D.E ⊕ Fin (n - 1) => charge (lab e)) =
          Sum.elim (fun e => charge (D.kind e)) fun _ => 0 := by
        funext x; rcases x with x | x
        · rfl
        · exact btZero
      change (∀ p, templateTally charge (DrawnTemplate.ofDrawing (rimGraph D.graph) D.drawing.rim lab) (.inr p) = 0) ∧
        ∀ q, templateTally charge (DrawnTemplate.ofDrawing (rimGraph D.graph) D.drawing.rim lab) (.inl q) =
          -charge tie
      refine ⟨fun p => ?_, fun q => ?_⟩
      · have := tl (.inr ((Fintype.equivFin _).symm p))
        rw [wt, graphTally_rim, rightPrivate] at this
        refine (congrArg (templateTally charge _) ?_).trans this
        exact congrArg Sum.inr ((Fintype.equivFin _).apply_symm_apply p).symm
      · have := tl (.inl q)
        rw [wt, graphTally_rim] at this
        have h2 : graphTally D.graph (fun e => charge (D.kind e)) (.inl q) + charge tie = 0 := rightPort j q
        change templateTally charge (DrawnTemplate.ofDrawing (rimGraph D.graph) D.drawing.rim lab) (.inl q) = _ at this
        rw [this]
        omega
  have := listTally_shiftedNetwork (rootedLeftTemplate pal.palette drawLeft tie bt)
    (rootedRightTemplate pal.palette drawRight bt) 1 (rootEdges bt.val code) code
    (fits_of_wellFormed pal.palette code well) (rootEdges_valid code bt.val bt.isLt) well.2.2.1 well.2.2.2 charge
    (fun s => if s then -charge tie else charge tie) (fun k => hfam k) v
  rw [this]
  have hroot : listTally charge (rootEdges bt.val code) v = 0 := by
    unfold listTally rootEdges rootEdgesBy
    apply List.sum_eq_zero
    intro x hx
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨part, _, rfl⟩ := hx
    simp [encodedEdgeCharge, btZero]
  rw [hroot, zero_add]
  simp

include leftPrivate leftPort rightPrivate rightPort btZero in
/-- **The rooted planar compiler to plane graphs with undirected charge balance.** -/
theorem rootedHolantCompileOn_undirected (blockOf : C → Bk)
    (hbt : ∀ x y, M bt x y = if blockOf x = blockOf y then 1 else 0)
    (blockLocal : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin d,
      (∃ p q, blockOf (colour (x p)) ≠ blockOf (colour (x q))) → σ.table x = 0)
    (hconnL : ∀ i, PortConnected (drawLeft i).graph) (hconnR : ∀ i, PortConnected (drawRight i).graph)
    (tieId : M tie = 1) :
    RootedHolantCompileOn (UndirectedTallyPlaneValid charge) pal F M ι colour blockOf :=
  rooted_holant_compile_on pal drawLeft drawRight tie bt _
    (fun code well plane => ⟨rootedGraph_planarValid pal.palette drawLeft drawRight tie bt code well plane,
      rootedGraph_tally pal drawLeft drawRight tie bt charge leftPrivate leftPort rightPrivate rightPort btZero
        code well⟩)
    blockOf hbt blockLocal hconnL hconnR tieId

end SymPlGH.HolantNetwork
