module

public import SymPlGH.Problem.CableBaseRootedCompile
public import SymPlGH.Problem.HolantRootedBalance

/-!
# Undirected balance of the rooted compiled graph of width `w`

A drawing is balanced when its private vertices have undirected tally zero
and its ports tally `-charge tie` (`DrawingBalanced`). For balanced drawings
and a block tie of charge zero, the rooted compiled graph with the block on
one strand has zero undirected tally at every vertex
(`baseCableGraph_tally`), so the rooted compilation holds for undirected
plane validity (`rootedBaseCableCompileOn_undirected`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open SymPlGH.OrderedGateFamily SymPlGH.HolantNetwork SymPlGH.Statement PlanarCounting.Statement
open SymPlGH.MixedRootedClass SymPlGH.Hardness.Ordinary SymPlGH.FlattenBlocks
open scoped Classical

/-- A drawing whose private vertices have tally zero and whose ports tally `-t`. -/
def DrawingBalanced {b n : ℕ} {V E : Type} [Fintype E] (charge : Fin b → ℤ) (t : ℤ)
    (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) (kind : E → Fin b) : Prop :=
  (∀ v, graphTally G (fun e => charge (kind e)) (.inr v) = 0) ∧
    ∀ p, graphTally G (fun e => charge (kind e)) (.inl p) + t = 0

/-- A drawing of width `w` is balanced. -/
def CableDrawing.Balanced {A K C : Type} [CommSemiring A] [CommSemiring K] [Fintype C] {d b w : ℕ}
    {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d ≃ (Fin w → C)} {side : Bool} {σ : Statement.Signature A d}
    (D : CableDrawing w ι M colour side σ) (charge : Fin b → ℤ) (t : ℤ) : Prop :=
  @DrawingBalanced b _ D.V D.E D.fintypeE charge t D.graph D.kind

/-- Casting a drawing keeps it balanced. -/
theorem castDrawing_balanced {A K' C : Type} [CommSemiring A] [CommSemiring K'] [Fintype C] {d' b : ℕ}
    {ι : A →+* K'} {M : Fin b → Matrix C C K'} {colour : Fin d' ≃ C} {σ τ : Statement.Signature A d'} (h : σ = τ)
    (D : BinaryDrawing ι M colour σ) (charge : Fin b → ℤ) (t : ℤ) (hD : DrawingBalanced charge t D.graph D.kind) :
    DrawingBalanced charge t (castDrawing h D).graph (castDrawing h D).kind := by
  subst h
  exact hD

section Family

variable {A K C : Type} [CommSemiring A] [Field K] [Fintype C] {d b : ℕ}
variable {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d ≃ C} (pal : Palette A d)
variable (drawLeft : ∀ i : Fin pal.left.length, BinaryDrawing ι M colour (pal.left.get i))
variable (drawRight : ∀ i : Fin pal.right.length, BinaryDrawing ι M colour (pal.right.get i))
variable (tie : Fin b) (charge : Fin b → ℤ)

/-- **The tallies of the drawn templates**: zero at private vertices,
`charge tie` at the ports of a stemmed left drawing and `-charge tie` at the
ports of a right drawing. -/
theorem drawnFamily_tallies
    (balL : ∀ i, DrawingBalanced charge (charge tie) (drawLeft i).graph (drawLeft i).kind)
    (balR : ∀ i, DrawingBalanced charge (charge tie) (drawRight i).graph (drawRight i).kind) :
    ∀ k : Fin (pal.left.length + pal.right.length),
      (∀ p, templateTally charge (drawnFamily pal drawLeft drawRight tie k).2 (.inr p) = 0) ∧
      ∀ i, templateTally charge (drawnFamily pal drawLeft drawRight tie k).2 (.inl i) =
        if k.val < pal.left.length then charge tie else -charge tie := by
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [show drawnFamily pal drawLeft drawRight tie (Fin.castAdd _ i) =
        ⟨_, leftTemplate pal drawLeft tie i⟩ from family_left _ _ i]
    simp only [Fin.val_castAdd, i.isLt, ↓reduceIte]
    let D := drawLeft i
    let e := (Equiv.refl (Fin (pal.left.get i).arity)).sumCongr
      (Fintype.equivFin (Fin (pal.left.get i).arity ⊕ D.V))
    have tl := templateTally_ofDrawing charge (portStemGraph D.graph) D.drawing.portStems
      (Sum.elim D.kind fun _ => tie)
    have wt : (fun e : D.E ⊕ Fin (pal.left.get i).arity => charge (Sum.elim D.kind (fun _ => tie) e)) =
        Sum.elim (fun e => charge (D.kind e)) (fun _ => charge tie) := by
      funext x; rcases x <;> rfl
    change (∀ p, templateTally charge (DrawnTemplate.ofDrawing (portStemGraph D.graph) D.drawing.portStems
        (Sum.elim D.kind fun _ => tie)) (.inr p) = 0) ∧
      ∀ q, templateTally charge (DrawnTemplate.ofDrawing (portStemGraph D.graph) D.drawing.portStems
        (Sum.elim D.kind fun _ => tie)) (.inl q) = charge tie
    have aux : ∀ y, templateTally charge (DrawnTemplate.ofDrawing (portStemGraph D.graph) D.drawing.portStems
        (Sum.elim D.kind fun _ => tie)) (e (.inr y)) = 0 := by
      intro y
      rw [tl, wt]
      rcases y with q | v
      · rw [graphTally_stem_old, (balL i).2]
      · rw [graphTally_stem_private, (balL i).1]
    refine ⟨fun p => ?_, fun q => ?_⟩
    · have := aux ((Fintype.equivFin _).symm p)
      refine (congrArg (templateTally charge _) ?_).trans this
      exact congrArg Sum.inr ((Fintype.equivFin _).apply_symm_apply p).symm
    · have := tl (.inl q)
      rw [wt, graphTally_stem_new] at this
      exact this
  · rw [show drawnFamily pal drawLeft drawRight tie (Fin.natAdd _ j) =
        ⟨_, rightTemplate pal drawRight j⟩ from family_right _ _ j]
    simp only [Fin.val_natAdd]
    have hn : ¬ pal.left.length + j.val < pal.left.length := by omega
    simp only [hn, ↓reduceIte]
    let D := drawRight j
    have tl := templateTally_ofDrawing charge D.graph D.drawing D.kind
    change (∀ p, templateTally charge (DrawnTemplate.ofDrawing D.graph D.drawing D.kind) (.inr p) = 0) ∧
      ∀ q, templateTally charge (DrawnTemplate.ofDrawing D.graph D.drawing D.kind) (.inl q) = -charge tie
    refine ⟨fun p => ?_, fun q => ?_⟩
    · have := tl (.inr ((Fintype.equivFin _).symm p))
      rw [(balR j).1] at this
      refine (congrArg (templateTally charge _) ?_).trans this
      exact congrArg Sum.inr ((Fintype.equivFin _).apply_symm_apply p).symm
    · have := tl (.inl q)
      have h2 : graphTally D.graph (fun e => charge (D.kind e)) (.inl q) + charge tie = 0 := (balR j).2 q
      change templateTally charge (DrawnTemplate.ofDrawing D.graph D.drawing D.kind) (.inl q) = _ at this
      rw [this]
      omega

end Family

variable {d b w : ℕ} (pal : Presentation d) {F : ExactFieldPresentation}
variable {C Bk : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ (Fin w → C)}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing w ι M colour false (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing w ι M colour true (pal.palette.right.get i))
variable (tie bt : Fin b) (s₀ : Fin w) (charge : Fin b → ℤ)
variable (balL : ∀ i, (drawLeft i).Balanced charge (charge tie))
variable (balR : ∀ i, (drawRight i).Balanced charge (charge tie))
variable (btZero : charge bt = 0)

include balL balR btZero in
/-- **The rooted compiled graph of width `w` is balanced.** -/
theorem baseCableGraph_tally (code : RawCode) (well : code.WellFormed pal.palette) (v : ℕ) :
    listTally charge (baseCableGraph pal drawLeft drawRight tie bt s₀ code).edges v = 0 := by
  have cwell := cable_wellFormed colour pal.palette code well
  have htgt := cableTarget_in code well.2.2.1 s₀
  have hfam := drawnFamily_tallies (cablePresentation pal w C colour).palette (cableLeft pal drawLeft)
    (cableRight pal drawRight) tie charge (fun i => castDrawing_balanced _ _ charge _ (balL _))
    (fun i => castDrawing_balanced _ _ charge _ (balR _))
  have := listTally_shiftedNetwork (leftTemplate (cablePresentation pal w C colour).palette (cableLeft pal drawLeft) tie)
    (rightTemplate (cablePresentation pal w C colour).palette (cableRight pal drawRight)) 1
    (rootEdgesBy bt.val (cableTarget w s₀) (cableCode w code)) (cableCode w code)
    (fits_of_wellFormed _ _ cwell) (rootEdgesBy_valid _ bt.val bt.isLt htgt) cwell.2.2.1 cwell.2.2.2 charge
    (fun s => if s then -charge tie else charge tie) (fun k => hfam k) v
  refine this.trans ?_
  have hroot : listTally charge (rootEdgesBy bt.val (cableTarget w s₀) (cableCode w code)) v = 0 := by
    unfold listTally rootEdgesBy
    apply List.sum_eq_zero
    intro x hx
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨part, _, rfl⟩ := hx
    simp [encodedEdgeCharge, btZero]
  rw [hroot, zero_add]
  simp

variable (blockOf : C → Bk) (hbt : ∀ x y, M bt x y = if blockOf x = blockOf y then 1 else 0)
variable (blockLocal : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin d,
  (∃ p p', blockOf (colour (x p) s₀) ≠ blockOf (colour (x p') s₀)) → σ.table x = 0)
variable (connL : ∀ i, DrawingConn (drawLeft i).graph) (connR : ∀ i, DrawingConn (drawRight i).graph)

include balL balR btZero hbt blockLocal connL connR in
/-- **The rooted compilation of width `w` with the block on the strand `s₀`,
to plane graphs with undirected charge balance.** -/
theorem rootedBaseCableCompileOn_undirected (hw : 0 < w) (tieId : M tie = 1) :
    RootedHolantCompileOn (UndirectedPlaneValid charge) pal F M ι (fun x => colour x s₀) blockOf :=
  rooted_base_cable_compile_on pal drawLeft drawRight tie bt s₀ _
    (fun code well plane => ⟨baseCableGraph_planarValid pal drawLeft drawRight tie bt s₀ hw code well plane,
      fun v => baseCableGraph_tally pal drawLeft drawRight tie bt s₀ charge balL balR btZero code well v⟩)
    blockOf hbt blockLocal connL connR hw tieId

end SymPlGH.Cable
