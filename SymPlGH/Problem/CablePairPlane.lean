module

public import SymPlGH.Problem.CablePairRooted
public import SymPlGH.Problem.Rooted.RootedPairQuery

/-!
# Plane statements for the compiler with two roots

Section 32 and Lemma 37.2.
Pinning a cabled variable of width two on both strands uses two roots, tied to
the two strands of one cabled edge of every component, and probes glued at
both roots. These are the plane statements used, about the compiled graphs and
plane drawings of `PlanarHom.MultiGraph`.

* `PairCofacial b p`: the code is valid, its two roots are distinct and lie on
  one face of some plane drawing.
* `CableRibbonFace`: in the compiled cable of width two of a plane code, the two
  strands `(e, 0)` and `(e, 1)` of every edge `e` lie on one face. The face is
  the one between the two strands of the ribbon of `e`, bounded by the two
  strand paths and by the boundary arcs between the consecutive ports
  `(e, 0)`, `(e, 1)` of the two drawings at the ends of `e`.
* `PairCableCofacial`: the compiled cable of width two with the root `0` tied
  to the strand `0` and the root `1` tied to the strand `1` of one edge of every
  component is plane, with the two roots on one face. With every component
  drawn with its ribbon face outside, the roots and the components form a
  subdivided `K_{2,c}`; the first root joins the components without closing a
  cycle, and each further tie of the second root splits the common face once.
* `PairGlueCofacial`: gluing a probe whose roots lie on one face to a host
  whose roots lie on one face, by two bridges between corresponding roots,
  keeps the roots of the host on one face. The probe is drawn inside the face
  of the host roots with the face of its own roots outside; the bridges are two
  disjoint arcs of the annulus between them; the cycle they close passes
  through both host roots, which therefore lie on both faces it bounds.

Smallest instances: for `PairGlueCofacial`, a host and a probe that are single
edges between their roots give a four-cycle with the host roots adjacent. For
`CableRibbonFace` and `PairCableCofacial`, one cabled edge (a binary left row
and the identity on the right on the same two edges), a cabled triangle (three
binary left rows in a cycle, each edge closed by an identity), and two disjoint
cabled triangles; on two disjoint triangles, roots tied from the two outer
sides of the chosen ribbons are not plane, roots tied inside the ribbons are.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedRootedPair

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Statement SymPlGH.Cable

/-- **Two roots on one face**: the code is valid, its roots are distinct
vertices, and they lie on one face of a plane drawing. -/
def PairCofacial (b : ℕ) (p : (ℕ × ℕ) × MixedCode) : Prop :=
  ∃ (h : p.2.Valid b 0) (h₀ : p.1.1 < p.2.vertices) (h₁ : p.1.2 < p.2.vertices),
    p.1.1 ≠ p.1.2 ∧ ∃ dr : PlaneDrawing (p.2.toMultiGraph h), dr.Cofacial ⟨p.1.1, h₀⟩ ⟨p.1.2, h₁⟩

/-- A cofacial pair is a valid pair. -/
theorem PairCofacial.pairValid {b : ℕ} {p : (ℕ × ℕ) × MixedCode} (h : PairCofacial b p) : pairValid b p := by
  obtain ⟨hv, h₀, h₁, -, -⟩ := h
  exact ⟨hv, h₀, h₁⟩

/-- The code of a cofacial pair is planar and valid. -/
theorem PairCofacial.planarValid {b : ℕ} {p : (ℕ × ℕ) × MixedCode} (h : PairCofacial b p) :
    p.2.PlanarValid b 0 := by
  obtain ⟨hv, -, -, -, dr, -⟩ := h
  exact (p.2.planarValid_iff hv).mpr ⟨dr⟩

/-- **Gluing at two cofacial roots keeps the roots cofacial.** -/
def PairGlueCofacial : Prop :=
  ∀ {b : ℕ} (bridge₀ bridge₁ : Fin b) (host : (ℕ × ℕ) × MixedCode) (probe : PairProbe b),
    PairCofacial b host → PairCofacial b ((probe.root₀.val, probe.root₁.val), probe.code) →
      PairCofacial b (host.1, attachPair probe.code probe.root₀ probe.root₁ bridge₀ bridge₁ host)

/-- **The ribbon face of a cabled edge**: in the compiled cable of width two
of a plane code over drawings that join their ports, the two strands of every
edge lie on one face. -/
def CableRibbonFace : Prop :=
  ∀ {d b : ℕ} (pal : Presentation d) {F : PlanarCounting.Statement.ExactFieldPresentation}
    {C : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ (Fin 2 → C)} {ι : pal.K →+* F.K}
    (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing 2 ι M colour false (pal.palette.left.get i))
    (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing 2 ι M colour true (pal.palette.right.get i))
    (tie : Fin b), (∀ i, DrawingConn (drawLeft i).graph) → (∀ i, DrawingConn (drawRight i).graph) →
    ∀ input : PlaneInput pal, ∀ e : Fin input.val.edgeCount,
      ∃ (hv : (cableGraph pal drawLeft drawRight tie input.val).Valid b 0)
        (h₀ : (cableEdge e (0 : Fin 2)).val < (cableGraph pal drawLeft drawRight tie input.val).vertices)
        (h₁ : (cableEdge e (1 : Fin 2)).val < (cableGraph pal drawLeft drawRight tie input.val).vertices),
        ∃ dr : PlaneDrawing ((cableGraph pal drawLeft drawRight tie input.val).toMultiGraph hv),
          dr.Cofacial ⟨_, h₀⟩ ⟨_, h₁⟩

/-- **The compiled cable with two roots is plane, with its roots on one
face**, the root `0` tied to the strand `0` and the root `1` to the strand `1`
of one edge of every component. -/
def PairCableCofacial : Prop :=
  ∀ {d b : ℕ} (pal : Presentation d) {F : PlanarCounting.Statement.ExactFieldPresentation}
    {C : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ (Fin 2 → C)} {ι : pal.K →+* F.K}
    (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing 2 ι M colour false (pal.palette.left.get i))
    (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing 2 ι M colour true (pal.palette.right.get i))
    (tie bt₀ bt₁ : Fin b), (∀ i, DrawingConn (drawLeft i).graph) → (∀ i, DrawingConn (drawRight i).graph) →
    ∀ input : PlaneInput pal,
      PairCofacial b ((0, 1), pairCableGraph pal drawLeft drawRight tie bt₀ bt₁ 0 1 input.val)

end SymPlGH.MixedRootedPair
