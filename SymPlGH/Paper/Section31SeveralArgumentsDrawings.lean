module

public import SymPlGH.Problem.HolantDrawnCompile
public import SymPlGH.Problem.Ordered.OrderedGraphPrimitives
public import SymPlGH.Hardness.Ordinary.Channel.UniversalAtoms
public import SymPlGH.Hardness.Sorted.PumpCompile

/-!
# Drawings without edges, and the equalities drawn with the identity (Section 31.6)

The gadgets used to read a plane Holant input on the colours of a part:

* `edgelessGraph`, `edgelessOrderedDrawing`: terminals and inner vertices
  without edges, drawn with the terminals in order on the axis;
* `RawDrawing`: a plane gadget over binary labels with its terminals on the
  outer face in order, and the signature it draws (`RawDrawing.sig`,
  `RawDrawing.toBinaryDrawing`);
* the values: an edgeless gadget is the number of colours to the number of
  its inner vertices (`edgeless_value`); the equality star and the edge with
  an identity label are equalities (`star_value_one`, `edge_value_one`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph SymPlGH unitInterval
open scoped Classical Matrix BigOperators

/-- Terminals and inner vertices without edges. -/
def edgelessGraph (n k : ℕ) : MultiGraph (Fin n ⊕ Fin k) Empty where
  src := Empty.elim
  dst := Empty.elim

/-- The points of the edgeless gadget: terminals on the axis, inner vertices
above it. -/
def edgelessPoint {n k : ℕ} (a : Fin n ⊕ Fin k) : Plane :=
  Sum.elim (fun i => ((i.val : ℝ), 0)) (fun v => ((v.val : ℝ), 1)) a

/-- The plane drawing of the edgeless gadget. -/
def edgelessDrawing (n k : ℕ) : PlaneDrawing (edgelessGraph n k) where
  point := edgelessPoint
  point_injective := by
    rintro (i | v) (j | w) eq
    · have scalar : (i.val : ℝ) = (j.val : ℝ) := congrArg Prod.fst eq
      exact congrArg Sum.inl (Fin.ext (by exact_mod_cast scalar))
    · have h : (0 : ℝ) = 1 := congrArg Prod.snd eq
      exact absurd h zero_ne_one
    · have h : (1 : ℝ) = 0 := congrArg Prod.snd eq
      exact absurd h one_ne_zero
    · have scalar : (v.val : ℝ) = (w.val : ℝ) := congrArg Prod.fst eq
      exact congrArg Sum.inr (Fin.ext (by exact_mod_cast scalar))
  curve e := e.elim
  curve_zero e := e.elim
  curve_one e := e.elim
  interior_injective e := e.elim
  interior_avoids e := e.elim

/-- The ordered boundary drawing of the edgeless gadget. -/
def edgelessOrderedDrawing (n k : ℕ) : OrderedBoundaryDrawing (edgelessGraph n k) where
  drawing := edgelessDrawing n k
  boundaryAxis _ := rfl
  boundaryOrder i j h := by
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from h)
  privateVertices _ := by
    change (0 : ℝ) < 1
    exact one_pos
  privateCurves e := e.elim

/-- The value of an edgeless gadget: the number of colours to the number of
its inner vertices. -/
theorem edgeless_value {C K : Type} [Fintype C] [CommSemiring K] {n k : ℕ} (W : Empty → Matrix C C K)
    (pins : Fin n → C) :
    boundaryGraphValue (edgelessGraph n k) W (fun _ => 1) pins = (Fintype.card C : K) ^ k := by
  unfold boundaryGraphValue
  simp

/-- A plane gadget over binary labels `Fin b`, with `n` terminals on its outer
face in order. -/
structure RawDrawing (b n : ℕ) where
  V : Type
  E : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  graph : MultiGraph (Fin n ⊕ V) E
  drawing : OrderedBoundaryDrawing graph
  kind : E → Fin b

attribute [instance] RawDrawing.fintypeV RawDrawing.fintypeE

namespace RawDrawing

variable {b n d : ℕ} {C K : Type} [Fintype C] [Field K]

/-- The value of a gadget at its terminals. -/
def value (D : RawDrawing b n) (M : Fin b → Matrix C C K) (pins : Fin n → C) : K :=
  boundaryGraphValue D.graph (fun ε => M (D.kind ε)) (fun _ => 1) pins

/-- The signature drawn by a gadget on the colours numbered by `colour`. -/
def sig (D : RawDrawing b n) (M : Fin b → Matrix C C K) (colour : Fin d ≃ C) :
    SymPlGH.Statement.Signature K d :=
  ⟨n, fun x => D.value M (colour ∘ x)⟩

/-- A gadget draws its signature. -/
def toBinaryDrawing (D : RawDrawing b n) (M : Fin b → Matrix C C K) (colour : Fin d ≃ C) :
    HolantNetwork.BinaryDrawing (RingHom.id K) M colour (D.sig M colour) where
  V := D.V
  E := D.E
  graph := D.graph
  drawing := D.drawing
  kind := D.kind
  value _ := rfl

/-- A gadget with its terminals counted by an equal number. -/
def cast (D : RawDrawing b n) {m : ℕ} (h : n = m) : RawDrawing b m := h ▸ D

theorem cast_value (D : RawDrawing b n) {m : ℕ} (h : n = m) (M : Fin b → Matrix C C K)
    (pins : Fin m → C) : (D.cast h).value M pins = D.value M (pins ∘ Fin.cast h) := by
  subst h
  rfl

/-- The edgeless gadget with `k` inner vertices. -/
def edgeless (b n k : ℕ) : RawDrawing b n where
  V := Fin k
  E := Empty
  graph := edgelessGraph n k
  drawing := edgelessOrderedDrawing n k
  kind := Empty.elim

theorem edgeless_value' (k : ℕ) (M : Fin b → Matrix C C K) (pins : Fin n → C) :
    (edgeless b n k).value M pins = (Fintype.card C : K) ^ k :=
  SymPlGH.edgeless_value _ pins

/-- The equality star with all edges of the label `l`. -/
def star (n : ℕ) (l : Fin b) : RawDrawing b n where
  V := Unit ⊕ Fin n
  E := Fin n × Fin 2
  graph := equalityStarGraph n
  drawing := equalityStarOrderedDrawing n
  kind := fun _ => l

/-- The equality star at an identity label is the equality. -/
theorem star_value_one (n : ℕ) (hn : 0 < n) (l : Fin b) (M : Fin b → Matrix C C K)
    (hd : ∀ x, M l x x = 1) (ho : ∀ x y, x ≠ y → M l x y = 0) (pins : Fin n → C) :
    (star n l).value M pins = if ∀ i j, pins i = pins j then 1 else 0 := by
  have h := SymPlGH.Hardness.Ordinary.Channel.starValue_one M n l
    (fun x y => by
      by_cases hxy : x = y
      · subst hxy; simp [hd]
      · simp [ho x y hxy, hxy]) pins
  change SymPlGH.Hardness.Ordinary.Channel.starValue M n l pins = _
  rw [h]
  split_ifs with hall
  · rw [Finset.sum_eq_single (pins ⟨0, hn⟩)]
    · exact Finset.prod_eq_one fun i _ => by simp [hall i ⟨0, hn⟩]
    · intro c _ hc
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp [Ne.symm hc])
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hall
    obtain ⟨i, j, hij⟩ := hall
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hi : pins i = c
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (by
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        exact fun hj => hij (hi.trans hj.symm))
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- One edge of the label `l` between the two terminals. -/
def edge (l : Fin b) : RawDrawing b 2 where
  V := Empty
  E := Unit
  graph := boundaryEdgeGraph
  drawing := boundaryEdgeOrderedDrawing
  kind := fun _ => l

theorem edge_value (l : Fin b) (M : Fin b → Matrix C C K) (pins : Fin 2 → C) :
    (edge l).value M pins = M l (pins 0) (pins 1) := by
  change boundaryGraphValue boundaryEdgeGraph (fun _ => M l) (fun _ => 1) pins = _
  unfold boundaryGraphValue
  rw [Fintype.sum_unique]
  simp [boundaryEdgeGraph]

end RawDrawing

end SymPlGH
