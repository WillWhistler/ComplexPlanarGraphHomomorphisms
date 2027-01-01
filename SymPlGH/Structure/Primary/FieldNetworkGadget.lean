module

public import SymPlGH.Structure.Primary.FieldNetwork
public import SymPlGH.Geometry.PlaneRows
public import PlanarHom.PlaneDrawingSelectiveReverse
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.TwoTerminalSeriesStrip
public import PlanarHom.PlanarFaces

/-!
# The field network of a planar edge gadget

Lemma 10.3 for binary networks. A two-terminal graph with a plane drawing whose
terminals lie on the outer face (`PlanarEdgeGadget`) is a plane network of `L` with two
ports; subdividing its edges, orienting each half-edge from its midpoint, and joining the two
terminals to an apex through the outer face gives a planar graph
(`apexGraph_planar_of_gadget`), hence plane rows (`exists_planeRows`) and a field network
with two ports (`FieldNetwork.ofGadget`). With two ports every row at the apex lists the two
apex darts in cyclic order.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationContour

/-- The port of a terminal. -/
def terminalPort (b : Bool) : Fin 2 := if b then 1 else 0

/-- The old vertex of a vertex of a two-terminal graph. -/
def gadgetOld {I : Type} : Bool ⊕ I → Fin 2 ⊕ I := Sum.map terminalPort id

section Planarity

variable {I E : Type} (H : TwoTerminal I E)

/-- The subdivision of a two-terminal graph, with its terminals kept as terminals. -/
def subdividedGadget : TwoTerminal (I ⊕ E) (E × Bool) :=
  H.subdivide.reindex (Equiv.sumAssoc Bool I E) (Equiv.refl _)

/-- The subdivided gadget is a planar edge gadget. -/
theorem subdividedGadget_planar (plane : TwoTerminal.PlanarEdgeGadget H) :
    TwoTerminal.PlanarEdgeGadget (subdividedGadget H) := by
  obtain ⟨d, outer⟩ := plane
  let i := H.subdivide.reindexEquiv (Equiv.sumAssoc Bool I E) (Equiv.refl _)
  refine ⟨d.subdivide.transport i, ?_⟩
  have := (d.subdivide.outerCofacial_transport_iff i (.inl (.inl false)) (.inl (.inl true))).mpr
    ((PlaneDrawing.outerCofacial_subdivide_iff d _ _).mpr outer)
  exact this

/-- The path through the apex between the two terminals. -/
abbrev apexPath : TwoTerminal (Unit ⊕ (Empty ⊕ Empty)) (Unit ⊕ Unit) :=
  TwoTerminal.singleEdge.series TwoTerminal.singleEdge

/-- The subdivided gadget with the apex path through its outer face. -/
abbrev apexGadget : TwoTerminal ((I ⊕ E) ⊕ (Unit ⊕ (Empty ⊕ Empty))) ((E × Bool) ⊕ (Unit ⊕ Unit)) :=
  (subdividedGadget H).parallel apexPath

/-- The apex gadget is planar. -/
theorem apexGadget_planar [Finite I] [Finite E] (plane : TwoTerminal.PlanarEdgeGadget H) :
    (apexGadget H).Planar :=
  (TwoTerminal.PlanarEdgeGadget.parallel (subdividedGadget_planar H plane)
    (TwoTerminal.PlanarEdgeGadget.series TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget
      TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget)).planar

/-- The half-edges from a terminal to a midpoint and the apex edge from the first terminal
are reversed. -/
def apexFlip : (E × Bool) ⊕ (Unit ⊕ Unit) → Bool :=
  Sum.elim (fun p => !p.2) (Sum.elim (fun _ => true) (fun _ => false))

/-- The vertices of the apex gadget as vertices of the apex graph. -/
def apexVertexEquiv :
    (Bool ⊕ ((I ⊕ E) ⊕ (Unit ⊕ (Empty ⊕ Empty)))) ≃ Option (Fin 2 ⊕ (I ⊕ E)) where
  toFun
    | .inl b => some (.inl (terminalPort b))
    | .inr (.inl w) => some (.inr w)
    | .inr (.inr _) => none
  invFun
    | none => .inr (.inr (.inl ()))
    | some (.inl k) => .inl (k = 1)
    | some (.inr w) => .inr (.inl w)
  left_inv := by
    rintro (b | (w | (u | (x | x))))
    · cases b <;> rfl
    · rfl
    · rfl
    · exact x.elim
    · exact x.elim
  right_inv := by
    rintro (_ | (k | w))
    · rfl
    · fin_cases k <;> rfl
    · rfl

/-- The edges of the apex gadget as edges of the apex graph. -/
def apexEdgeEquiv {X : Type} : (X ⊕ (Unit ⊕ Unit)) ≃ (Fin 2 ⊕ X) where
  toFun
    | .inl p => .inr p
    | .inr (.inl _) => .inl 0
    | .inr (.inr _) => .inl 1
  invFun
    | .inr p => .inl p
    | .inl k => if k = 0 then .inr (.inl ()) else .inr (.inr ())
  left_inv := by
    rintro (p | (u | u))
    · rfl
    · rfl
    · rfl
  right_inv := by
    rintro (k | p)
    · fin_cases k <;> rfl
    · rfl

/-- The old vertex of a half-edge of the subdivided gadget: the source (`false`) or the target
(`true`) of its edge. -/
def gadgetHalfOld (p : E × Bool) : Fin 2 ⊕ I := gadgetOld (if p.2 then H.dst p.1 else H.src p.1)

/-- The reoriented apex gadget is the apex graph of the subdivided network. -/
def apexIncidence :
    IncidenceEquiv ((apexGadget H).reverseWhere (apexFlip (E := E)))
      (apexGraph (halfSrc (V := I) (Prod.fst : E × Bool → E)) (halfDst (M := E) (gadgetHalfOld H))) where
  vertex := apexVertexEquiv
  edge := apexEdgeEquiv
  src_eq := by
    rintro (⟨e, b⟩ | (u | u))
    · cases b
      · change some _ = apexVertexEquiv (TwoTerminal.parallelLeft (Equiv.sumAssoc Bool I E (Sum.inr e)))
        rfl
      · change some _ = apexVertexEquiv (TwoTerminal.parallelLeft (Equiv.sumAssoc Bool I E (Sum.inr e)))
        rfl
    · rfl
    · rfl
  dst_eq := by
    rintro (⟨e, b⟩ | (u | u))
    · cases b
      · change some (oldVertex (gadgetOld (H.src e))) =
          apexVertexEquiv (TwoTerminal.parallelLeft (Equiv.sumAssoc Bool I E (Sum.inl (H.src e))))
        rcases H.src e with (_ | _) | w <;> rfl
      · change some (oldVertex (gadgetOld (H.dst e))) =
          apexVertexEquiv (TwoTerminal.parallelLeft (Equiv.sumAssoc Bool I E (Sum.inl (H.dst e))))
        rcases H.dst e with (_ | _) | w <;> rfl
    · rfl
    · rfl

/-- The apex graph of a gadget is planar. -/
theorem apexGraph_planar_of_gadget [Finite I] [Finite E] (plane : TwoTerminal.PlanarEdgeGadget H) :
    (apexGraph (halfSrc (V := I) (Prod.fst : E × Bool → E)) (halfDst (M := E) (gadgetHalfOld H))).Planar :=
  (apexIncidence H).planar_iff.mp ((apexGadget_planar H plane).reverseWhere _)

end Planarity

section Bipartite

variable {V M X : Type}

/-- The old vertices among the vertices of a bipartite two-terminal graph. -/
def rowLift : Fin 2 ⊕ V → Bool ⊕ (V ⊕ M)
  | .inl k => .inl (k = 1)
  | .inr v => .inr (.inl v)

/-- **The apex graph of a bipartite planar edge gadget.** A planar edge gadget whose edges join
an old vertex (a terminal or a private old vertex) to a midpoint, in either direction as
recorded by `flipT`, with an apex joined to the two terminals through the outer face and all
edges directed from the midpoint, is planar. -/
theorem apexGraph_planar_of_bipartite [Finite V] [Finite M] [Finite X] (T : TwoTerminal (V ⊕ M) X)
    (mid : X → M) (old : X → Fin 2 ⊕ V) (flipT : X → Bool)
    (hsrc : ∀ x, (if flipT x then T.dst x else T.src x) = rowLift (old x))
    (hdst : ∀ x, (if flipT x then T.src x else T.dst x) = .inr (.inr (mid x)))
    (plane : TwoTerminal.PlanarEdgeGadget T) :
    (apexGraph (halfSrc (V := V) mid) (halfDst (M := M) old)).Planar := by
  let Q := T.parallel apexPath
  let flip : X ⊕ (Unit ⊕ Unit) → Bool :=
    Sum.elim (fun x => !flipT x) (Sum.elim (fun _ => true) (fun _ => false))
  have planeQ : Q.Planar := (TwoTerminal.PlanarEdgeGadget.parallel plane
    (TwoTerminal.PlanarEdgeGadget.series TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget
      TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget)).planar
  have qsrc (x : X) : (Q.reverseWhere flip).src (.inl x) =
      TwoTerminal.parallelLeft (if flipT x then T.src x else T.dst x) := by
    change (if !flipT x then _ else _) = _
    cases flipT x <;> rfl
  have qdst (x : X) : (Q.reverseWhere flip).dst (.inl x) =
      TwoTerminal.parallelLeft (if flipT x then T.dst x else T.src x) := by
    change (if !flipT x then _ else _) = _
    cases flipT x <;> rfl
  let i : IncidenceEquiv (Q.reverseWhere flip) (apexGraph (halfSrc (V := V) mid) (halfDst (M := M) old)) :=
    { vertex := apexVertexEquiv
      edge := apexEdgeEquiv
      src_eq := by
        rintro (x | (u | u))
        · change some (halfSrc mid x) = apexVertexEquiv ((Q.reverseWhere flip).src (.inl x))
          rw [qsrc, hdst]
          rfl
        · rfl
        · rfl
      dst_eq := by
        rintro (x | (u | u))
        · change some (halfDst old x) = apexVertexEquiv ((Q.reverseWhere flip).dst (.inl x))
          rw [qdst, hsrc]
          show some (oldVertex (old x)) = _
          generalize old x = w
          rcases w with k | v
          · fin_cases k <;> rfl
          · rfl
        · rfl
        · rfl }
  exact i.planar_iff.mp (planeQ.reverseWhere flip)

end Bipartite

/-- A nodup list with exactly two members is a rotation of the list of the two. -/
theorem isRotated_of_two {α : Type} {l : List α} {a b : α} (nodup : l.Nodup) (hab : a ≠ b)
    (mem : ∀ x, x ∈ l ↔ x = a ∨ x = b) : l ~r [a, b] := by
  have perm : l.Perm [a, b] :=
    (List.perm_ext_iff_of_nodup nodup (by simp [hab])).mpr fun x => by simp [mem x]
  have length := perm.length_eq
  match l, length with
  | [x, y], _ =>
    have hx := (mem x).mp (by simp)
    have hy := (mem y).mp (by simp)
    have hxy : x ≠ y := by simpa using nodup
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact List.IsRotated.refl _
    · exact ⟨1, rfl⟩
    · exact absurd rfl hxy

section Rows

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
  (H : TwoTerminal I E) (plane : TwoTerminal.PlanarEdgeGadget H)

/-- Plane rows of the subdivided gadget with its apex. -/
def gadgetRows : RotationRows (apexGraph (halfSrc (V := I) (Prod.fst : E × Bool → E)) (halfDst (M := E) (gadgetHalfOld H))) :=
  Classical.choose (exists_planeRows _ (apexGraph_planar_of_gadget H plane))

omit [DecidableEq I] in
/-- The gadget rows form a plane rotation system. -/
theorem gadgetRows_plane : (rotationSystem (gadgetRows H plane)).planarEulerMeasure = 0 :=
  Classical.choose_spec (exists_planeRows _ (apexGraph_planar_of_gadget H plane))

omit [DecidableEq I] in
/-- The apex row is a rotation of the terminal list. -/
theorem gadgetRows_apex :
    (gadgetRows H plane).row none ~r List.ofFn (fun i => ((Sum.inl i : Fin 2 ⊕ (E × Bool)), true)) := by
  refine isRotated_of_two ((gadgetRows H plane).nodup none) (by simp) fun d => ?_
  rw [(gadgetRows H plane).mem]
  rcases d with ⟨(k | p), (_ | _)⟩
  · simp [MultiGraph.dartPair, apexGraph]
  · fin_cases k <;> simp [MultiGraph.dartPair, apexGraph]
  · simp [MultiGraph.dartPair, apexGraph]
  · simp [MultiGraph.dartPair, apexGraph]

end Rows

/-- **The field network of a planar edge gadget.** -/
abbrev FieldNetwork.ofGadget {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    (H : TwoTerminal I E) (plane : TwoTerminal.PlanarEdgeGadget H) :
    FieldNetwork 2 where
  V := I
  M := E
  H := E × Bool
  mid := Prod.fst
  old := gadgetHalfOld H
  rows := gadgetRows H plane
  plane := gadgetRows_plane H plane
  apexRow := gadgetRows_apex H plane

end SymPlGH.Structure.Primary
