module

public import SymPlGH.Source.Permutation.PermutationParallelPetalSide

/-!
# The selector has a move on every rooted plane checkerboard map

Euler's identity supplies a two-dart orbit off the root orbits.
A degenerate choice is a parallel petal in the map or its face
dual. Its side away from the exterior is a bounded leaf face or
a smaller rooted map whose moves keep their original flags.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Equiv Equiv.Perm Permutation

universe u
variable {D : Type u} (S : PermutationSystem D)

/-- Exchange the roles of the vertex and face rotations. -/
def faceDual : PermutationSystem D where
  left := S.left * S.right
  right := S.right

/-- The face permutation of the face dual is the original left permutation. -/
theorem faceDual_face (inv : Function.Involutive S.right) :
    S.faceDual.left * S.faceDual.right = S.left := by
  ext d
  exact congrArg S.left (inv d)

/-- Face-dual connectivity is ordinary connectivity. -/
theorem faceDual_connected_iff (inv : Function.Involutive S.right) (x y : D) :
    S.faceDual.Connected x y ↔ S.Connected x y := by
  constructor
  · apply eqvGen_map_of_rel (id : D → D)
    intro a b step
    rcases step with face | edge
    · exact Relation.EqvGen.trans _ (S.right a) _
        (Relation.EqvGen.rel _ _ (Or.inr rfl)) (Relation.EqvGen.rel _ _ (Or.inl face))
    · exact Relation.EqvGen.rel _ _ (Or.inr edge)
  · apply eqvGen_map_of_rel (id : D → D)
    intro a b step
    rcases step with vertex | edge
    · refine Relation.EqvGen.trans _ (S.right a) _
        (Relation.EqvGen.rel _ _ (Or.inr rfl)) (Relation.EqvGen.rel _ _ (Or.inl ?_))
      change S.left (S.right (S.right a)) = b
      rw [inv a]
      exact vertex
    · exact Relation.EqvGen.rel _ _ (Or.inr edge)

/-- The face dual has as many components as the original system. -/
theorem faceDual_componentCount (inv : Function.Involutive S.right) :
    S.faceDual.componentCount = S.componentCount :=
  Nat.card_congr (Quotient.congr (Equiv.refl D) (S.faceDual_connected_iff inv))

/-- The checkerboard interchanges the two alternating colours. -/
def CheckerboardColouring.faceDual {S : PermutationSystem D} (C : S.CheckerboardColouring) :
    S.faceDual.CheckerboardColouring where
  shore := C.faceColour
  faceColour := C.shore
  pairInvolutive := C.pairInvolutive
  shoreAtVertex := C.colourAtFace
  shoreAcrossEdge := C.colourAcrossEdge
  colourAtFace d := by rw [S.faceDual_face C.pairInvolutive, C.shoreAtVertex]
  colourAcrossEdge := C.shoreAcrossEdge

/-- If the face dual of a checkerboard-coloured system has a checkerboard move at `outer`, then so
    does the system. -/
theorem hasCheckerboardMove_of_dual (C : S.CheckerboardColouring) (outer : D)
    (dual : S.faceDual.HasCheckerboardMove outer) : S.HasCheckerboardMove outer := by
  have inv := C.pairInvolutive
  obtain ⟨d, two | bigon | leaf⟩ := dual
  · exact ⟨d, Or.inr (Or.inl two)⟩
  · refine ⟨d, Or.inl ?_⟩
    unfold BigonMove at bigon
    rw [S.faceDual_face inv] at bigon
    exact bigon
  · obtain ⟨double, faceOutside, opposite, vertexOutside⟩ := leaf
    rw [S.faceDual_face inv] at vertexOutside
    change S.left (S.right (S.right d)) = S.right ((S.left * S.right) d) at opposite
    rw [inv d] at opposite
    have back : S.left (S.left d) = d :=
      (congrArg S.left opposite).trans double.second_to_first
    have move : S.LeafMove outer d := by
      refine ⟨⟨(not_fixed_of_colour_flip C.faceColour C.colour_at_next_vertex d).symm, rfl, back⟩,
        vertexOutside, ?_, faceOutside⟩
      calc
        (S.left * S.right) d = S.right (S.right ((S.left * S.right) d)) := (inv _).symm
        _ = S.right (S.left d) := congrArg S.right opposite.symm
    exact ⟨d, Or.inr (Or.inr move)⟩

variable [Fintype D] [DecidableEq D]

/-- The face dual has the same planar Euler measure. -/
theorem faceDual_planarEulerMeasure (inv : Function.Involutive S.right) :
    S.faceDual.planarEulerMeasure = S.planarEulerMeasure := by
  unfold planarEulerMeasure eulerPotential
  rw [S.faceDual_face inv, S.faceDual_componentCount inv]
  change (2 : ℤ) * S.componentCount - orbitCount (S.left * S.right) - orbitCount S.left +
      (Fintype.card D / 2 : ℕ) = _
  omega

/-- The three ordered two-edge moves suffice on every connected
even bipartite plane map with an exterior root dart. -/
theorem exists_checkerboardMove (C : S.CheckerboardColouring) (root : D)
    (connected : S.componentCount = 1) (plane : S.planarEulerMeasure = 0) :
    S.HasCheckerboardMove root := by
  let predicate (n : ℕ) : Prop :=
    ∀ (E : Type u) [Fintype E] [DecidableEq E]
      (T : PermutationSystem E) (A : T.CheckerboardColouring) (outer : E),
      Fintype.card E = n → T.componentCount = 1 → T.planarEulerMeasure = 0 →
        T.HasCheckerboardMove outer
  have inductionProof (n : ℕ) : predicate n := by
    induction n using Nat.strong_induction_on with
    | ind n earlier =>
      intro E entries equality T A outer size conn pl
      have fromVertex (U : PermutationSystem E) (colour : U.CheckerboardColouring)
          (planar : U.planarEulerMeasure = 0) (d : E)
          (two : TwoDartCycle U.left d) (away : ¬ U.left.SameCycle d outer) :
          U.HasCheckerboardMove outer := by
        by_cases parallel : U.left.SameCycle (U.right d) (U.right (U.left d))
        · let split := U.splitParallelPetal d
          let dest := Equiv.swap d (U.left d) outer
          have pick :
              (∃ e, U.LeafMove outer e) ∨
                ∃ (F : Type u) (cardF : Fintype F) (eqF : DecidableEq F)
                  (V : PermutationSystem F) (newRoot : F),
                  @Fintype.card F cardF < Fintype.card E ∧ Nonempty V.CheckerboardColouring ∧
                    V.componentCount = 1 ∧ @planarEulerMeasure F cardF eqF V = 0 ∧
                    Nonempty (CheckerboardMoveEmbedding V newRoot U outer) := by
            by_cases first : split.Connected (U.right d) dest
            · have separate := (U.splitParallelPetal_plane_components colour planar d two parallel).2.2
              have second : ¬split.Connected (U.right (U.left d)) dest := fun link =>
                separate (Relation.EqvGen.trans _ _ _ first (Relation.EqvGen.symm _ _ link))
              apply splitParallelPetal_leaf_or_smaller colour planar outer (U.left d) (TwoDartCycle.next two)
                (fun same => away (sameCycle_apply_left.mp same))
              · rw [two.second_to_first]
                exact parallel.symm
              · rw [splitParallelPetal_other_end d two, two.second_to_first, Equiv.swap_comm (U.left d) d]
                exact second
            · exact splitParallelPetal_leaf_or_smaller colour planar outer d two away parallel first
          rcases pick with ⟨e, leaf⟩ | ⟨F, cardF, eqF, V, newRoot, small, ⟨Vcolour⟩, Vconn, Vplane, ⟨embed⟩⟩
          · exact ⟨e, Or.inr (Or.inr leaf)⟩
          · let _ : Fintype F := cardF
            let _ : DecidableEq F := eqF
            have earlier' : Fintype.card F < n := small.trans_le size.le
            exact embed.lifts_move (earlier _ earlier' F V Vcolour newRoot rfl Vconn Vplane)
        · exact ⟨d, Or.inl ⟨two,away,parallel⟩⟩
      rcases A.exists_twoDartCycle_away outer conn pl with ⟨d,two,away⟩ | ⟨d,two,away⟩
      · exact fromVertex T A pl d two away
      · exact T.hasCheckerboardMove_of_dual A outer
          (fromVertex T.faceDual A.faceDual ((T.faceDual_planarEulerMeasure A.pairInvolutive).trans pl) d two away)
  exact inductionProof _ D S C root rfl connected plane

end SymPlGH.Source.PermutationSystem
