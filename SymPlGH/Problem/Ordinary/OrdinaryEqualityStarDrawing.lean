module

public import SymPlGH.Problem.CopyVertexGraph
public import SymPlGH.Problem.Ordered.OrderedEdgeCuts

/-!
# Subdivision of the literal ordered COPY star

Each edge is divided once, at its original halfway point.
The exposed vertices keep their actual order, and the two
pieces of each spoke retain their original endpoint labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval

def equalityStarCuts (n : ℕ) : OrderedEdgeCuts (Fin n) where
  count _ := 1
  time _ := {
    toFun i := ⟨(i.val : ℝ) / 2, by
      constructor
      · positivity
      · have upper : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
        linarith⟩
    inj' := by
      intro i j same
      have h := congrArg Subtype.val same
      apply Fin.ext
      exact_mod_cast (show (i.val : ℝ) = j.val by linarith)
    map_rel_iff' := by
      intro i j
      change (i.val : ℝ) / 2 ≤ (j.val : ℝ) / 2 ↔ i.val ≤ j.val
      rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)]
      exact Nat.cast_le }
  start _ := Subtype.ext (by change ((↑(0 : Fin 3) : ℕ) : ℝ) / 2 = ((0 : I) : ℝ); norm_num)
  finish _ := Subtype.ext (by change (2:ℝ) / 2 = 1; norm_num)

def OrdinaryEqualityStarDrawing.cutIndex (n : ℕ) : Fin n ≃ (equalityStarCuts n).Cut where
  toFun i := ⟨i, (0 : Fin 1)⟩
  invFun i := i.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i,j⟩
    have h : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
    cases h
    rfl
open OrdinaryEqualityStarDrawing

def OrdinaryEqualityStarDrawing.starVertexEquiv (n : ℕ) :
    (Fin n ⊕ (Unit ⊕ Fin n)) ≃ ((Fin n ⊕ Unit) ⊕ (equalityStarCuts n).Cut) :=
  ((Equiv.refl (Fin n)).sumCongr ((Equiv.refl Unit).sumCongr (cutIndex n))).trans
    (Equiv.sumAssoc (Fin n) Unit _).symm

def starPieceEquiv (n : ℕ) : (Fin n × Fin 2) ≃ (equalityStarCuts n).Piece :=
  (Equiv.sigmaEquivProd _ _).symm

/-- The old exposed port first meets its own midpoint, then
the original common vertex. -/
def equalityStarGraph (n : ℕ) : MultiGraph (Fin n ⊕ (Unit ⊕ Fin n)) (Fin n × Fin 2) :=
  ((equalityStarCuts n).graph (copyVertexGraph n)).reindex (starVertexEquiv n).symm (starPieceEquiv n).symm

/-- The first edge of spoke `i` of the equality star starts at boundary vertex `i`. -/
@[simp] theorem equalityStarGraph_src_first (n : ℕ) (i : Fin n) :
    (equalityStarGraph n).src (i,0) = Sum.inl i := rfl

/-- The first edge of spoke `i` of the equality star ends at the spoke's middle vertex. -/
@[simp] theorem equalityStarGraph_dst_first (n : ℕ) (i : Fin n) :
    (equalityStarGraph n).dst (i,0) = Sum.inr (Sum.inr i) := rfl

/-- The second edge of spoke `i` of the equality star starts at the spoke's middle vertex. -/
@[simp] theorem equalityStarGraph_src_second (n : ℕ) (i : Fin n) :
    (equalityStarGraph n).src (i,1) = Sum.inr (Sum.inr i) := rfl

/-- The second edge of every spoke of the equality star ends at the centre. -/
@[simp] theorem equalityStarGraph_dst_second (n : ℕ) (i : Fin n) :
    (equalityStarGraph n).dst (i,1) = Sum.inr (Sum.inl ()) := rfl

/-- The numbered subdivision retains the original exposed
order and lies strictly above the axis elsewhere. -/
def equalityStarOrderedDrawing (n : ℕ) : OrderedBoundaryDrawing (equalityStarGraph n) := by
  let C := equalityStarCuts n
  let old := copyVertexOrderedDrawing n
  let draw := (C.drawing old.drawing).transport
    ((C.graph (copyVertexGraph n)).reindexEquiv (starVertexEquiv n).symm (starPieceEquiv n).symm)
  refine ⟨draw, ?_, ?_, ?_, ?_⟩
  · intro i
    exact old.boundaryAxis i
  · intro i j hij
    exact old.boundaryOrder hij
  · rintro (u | i)
    · exact old.privateVertices u
    · change 0 < ((C.drawing old.drawing).point (Sum.inr (cutIndex n i))).2
      rw [C.drawing_point_cut]
      exact old.privateCurves i _ (C.cutTime_inside (cutIndex n i))
  · intro e time inside
    change 0 < ((C.drawing old.drawing).curve (starPieceEquiv n e) time).2
    rw [C.drawing_curve]
    exact old.privateCurves _ _ (C.parameter_inside (starPieceEquiv n e) time inside)

end SymPlGH
