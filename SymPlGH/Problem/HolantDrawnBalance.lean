module

public import SymPlGH.Problem.HolantDrawnCompile
public import SymPlGH.Problem.HolantNetworkBalance

/-!
# The planar compiler with undirected charge balance

If every drawing has zero undirected tally at its private vertices and
tally `-charge tie` at its ports, the compiled graph of every code has zero
undirected tally at every vertex: at the variable of a Holant edge the left
stem contributes `charge tie` and the right port `-charge tie`; at an old left
port the stem and the drawing cancel. The planar compiler therefore reduces to
plane graphs with undirected charge balance (`holantCompileOn_undirected`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork SymPlGH.OrderedGateFamily SymPlGH.Statement
open SymPlGH.Reduction.Exact SymPlGH.Bridge PlanarCounting.Statement
open scoped Classical

/-- Plane validity with zero undirected tally at every vertex. -/
def UndirectedTallyPlaneValid {b : ℕ} (charge : Fin b → ℤ) (g : MixedCode) : Prop :=
  g.PlanarValid b 0 ∧ ∀ v, listTally charge g.edges v = 0

/-- The template tally of the drawn template of a drawing, at the renumbered vertex `x`, is the
    graph tally of the labelled charges at `x`. -/
theorem templateTally_ofDrawing {b n : ℕ} {V E : Type} [Fintype V] [Fintype E] (charge : Fin b → ℤ)
    (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) (D : OrderedBoundaryDrawing G) (label : E → Fin b)
    (x : Fin n ⊕ V) :
    templateTally charge (DrawnTemplate.ofDrawing G D label)
        (((Equiv.refl (Fin n)).sumCongr (Fintype.equivFin V)) x) =
      graphTally G (fun e => charge (label e)) x :=
  graphTally_reindex G (fun e => charge (label e)) _ (Fintype.equivFin E) x

variable {d b : ℕ} (pal : Presentation d) {F : ExactFieldPresentation}
variable {C : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ C}
variable {ι : pal.K →+* F.K} (r : F.K →ₗ[ℚ] pal.K) (left : ∀ x, r (ι x) = x)
variable (drawLeft : ∀ i : Fin pal.palette.left.length, BinaryDrawing ι M colour (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, BinaryDrawing ι M colour (pal.palette.right.get i))
variable (tie : Fin b) (charge : Fin b → ℤ)

include left in
/-- **The planar compiler to plane graphs with undirected charge balance.** -/
theorem holantCompileOn_undirected (tieId : M tie = 1)
    (leftPrivate : ∀ i v, graphTally (drawLeft i).graph (fun e => charge ((drawLeft i).kind e)) (.inr v) = 0)
    (leftPort : ∀ i p,
      graphTally (drawLeft i).graph (fun e => charge ((drawLeft i).kind e)) (.inl p) + charge tie = 0)
    (rightPrivate : ∀ i v, graphTally (drawRight i).graph (fun e => charge ((drawRight i).kind e)) (.inr v) = 0)
    (rightPort : ∀ i p,
      graphTally (drawRight i).graph (fun e => charge ((drawRight i).kind e)) (.inl p) + charge tie = 0) :
    Nonempty (StructuredFiniteQuery (planeInputBitEncoding pal)
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (UndirectedTallyPlaneValid charge))
      (valueBitEncoding pal) (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (planarHolantTarget pal)
      (fun g : {g // UndirectedTallyPlaneValid charge g} =>
        totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)) := by
  refine holantCompileOn_of_planar pal r left drawLeft drawRight tie _ tieId
    (fun code well _ planar => ⟨planar, fun v => ?_⟩)
  have hfam : ∀ k : Fin (pal.palette.left.length + pal.palette.right.length),
      (∀ p, templateTally charge (drawnFamily pal.palette drawLeft drawRight tie k).2 (.inr p) = 0) ∧
      ∀ i, templateTally charge (drawnFamily pal.palette drawLeft drawRight tie k).2 (.inl i) =
        if k.val < pal.palette.left.length then charge tie else -charge tie := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [show drawnFamily pal.palette drawLeft drawRight tie (Fin.castAdd _ i) =
          ⟨_, leftTemplate pal.palette drawLeft tie i⟩ from family_left _ _ i]
      simp only [Fin.val_castAdd, i.isLt, ↓reduceIte]
      let D := drawLeft i
      let e := (Equiv.refl (Fin (pal.palette.left.get i).arity)).sumCongr
        (Fintype.equivFin (Fin (pal.palette.left.get i).arity ⊕ D.V))
      have tl := templateTally_ofDrawing charge (portStemGraph D.graph) D.drawing.portStems
        (Sum.elim D.kind fun _ => tie)
      have wt : (fun e : D.E ⊕ Fin (pal.palette.left.get i).arity => charge (Sum.elim D.kind (fun _ => tie) e)) =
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
        · rw [graphTally_stem_old, leftPort]
        · rw [graphTally_stem_private, leftPrivate]
      refine ⟨fun p => ?_, fun q => ?_⟩
      · have := aux ((Fintype.equivFin _).symm p)
        refine (congrArg (templateTally charge _) ?_).trans this
        exact congrArg Sum.inr ((Fintype.equivFin _).apply_symm_apply p).symm
      · have := tl (.inl q)
        rw [wt, graphTally_stem_new] at this
        exact this
    · rw [show drawnFamily pal.palette drawLeft drawRight tie (Fin.natAdd _ j) =
          ⟨_, rightTemplate pal.palette drawRight j⟩ from family_right _ _ j]
      simp only [Fin.val_natAdd]
      have hn : ¬ pal.palette.left.length + j.val < pal.palette.left.length := by omega
      simp only [hn, ↓reduceIte]
      let D := drawRight j
      let e := (Equiv.refl (Fin (pal.palette.right.get j).arity)).sumCongr (Fintype.equivFin D.V)
      have tl := templateTally_ofDrawing charge D.graph D.drawing D.kind
      change (∀ p, templateTally charge (DrawnTemplate.ofDrawing D.graph D.drawing D.kind) (.inr p) = 0) ∧
        ∀ q, templateTally charge (DrawnTemplate.ofDrawing D.graph D.drawing D.kind) (.inl q) = -charge tie
      refine ⟨fun p => ?_, fun q => ?_⟩
      · have := tl (.inr ((Fintype.equivFin _).symm p))
        rw [rightPrivate] at this
        refine (congrArg (templateTally charge _) ?_).trans this
        exact congrArg Sum.inr ((Fintype.equivFin _).apply_symm_apply p).symm
      · have := tl (.inl q)
        have h2 : graphTally D.graph (fun e => charge (D.kind e)) (.inl q) + charge tie = 0 := rightPort j q
        change templateTally charge (DrawnTemplate.ofDrawing D.graph D.drawing D.kind) (.inl q) = _ at this
        rw [this]
        omega
  have := listTally_network (leftTemplate pal.palette drawLeft tie) (rightTemplate pal.palette drawRight) code
    (fits_of_wellFormed pal.palette code well) well.2.2.1 well.2.2.2 charge
    (fun s => if s then -charge tie else charge tie) (fun k => hfam k) v
  rw [this]
  by_cases hv : v < code.edgeCount <;> simp [hv]

end SymPlGH.HolantNetwork
