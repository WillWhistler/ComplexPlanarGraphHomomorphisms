module

public import SymPlGH.Even.Direct.Cut.CutGraphCap

/-!
# A fusion and the cap of a loop keep the reading of the nodes

Lemma 14.23 (the snake of the elimination), Lemmas 14.23 and 14.34
(Section 12).

A fusion of two nodes along a ribbon rotates both, places the second after the variables of the first, rotates the
product and caps the ribbon; the cap of a loop rotates the node and caps. Read at the frames pulled back through the
cap, the nodes give the node after the step at the frames themselves (`simAt_fuseC`, `simAt_capLoopC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Ports

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco) (p :
    MacroState)

/-- **The ports of a state for the caps of the elimination** (Lemma 14.34): runs of one letter; at
every port of a vertex
the two ends of a letter of its ribbon are read alike, and the entering flags of the two ends of a segment are
opposite. -/
structure PortsOK : Prop where
  unit : ∀ q, ∀ s ∈ Dd.portSegs p q, (Dd.prog p).len s.1 = 1
  sym : ∀ q vk, portVertex p q = some vk → ∀ i < portLen p q,
    readAt NT Dd p (q.1, !q.2) (portLen p q - 1 - i) = readAt NT Dd p q i
  ent : ∀ q vk, portVertex p q = some vk → ∀ i < portLen p q,
    (Dd.entOf p (q.1, !q.2)).getD (portLen p q - 1 - i) false = !(Dd.entOf p q).getD i false

end Ports

/-- Iterated rotation of a node with words keeps the variable kinds. -/
theorem varKinds_rotKW {L : ExactFieldPresentation} {R : RecordDatum L} (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ)
    (addr : ℕ → ℕ) : ∀ (k : ℕ) (x : List (ℕ × Bool) × NodeW R),
      CExpr.varKinds (rotKW segs e0 addr k x).2.1 = CExpr.varKinds x.2.1
  | 0, _ => rfl
  | _ + 1, ([], _) => rfl
  | k + 1, (q :: row, c) => by
      rw [rotKW, varKinds_rotKW segs e0 addr k]
      exact varKinds_rotNode e0 addr q row c.1

section Steps

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G) (v : CEnd → CutValG G)

/-- **A fusion keeps the reading of the nodes** (Lemma 14.23): the two nodes read at the frames pulled back
through the cap of the fusion, the second at the variables placed after those of the first, give the fused node at
the frames themselves. -/
theorem simAt_fuseC (e0 : ℕ) (addr : ℕ → ℕ) (hOK : PortsOK NT Dd p) (hPL : PortLetters Dd p v) (e : ℕ) (b : Bool)
    {x y : List (ℕ × Bool) × NodeC R} (hex : (e, b) ∈ x.1) (hey : (e, !b) ∈ y.1)
    (hrx : ∀ q ∈ x.1, ∃ vk, portVertex p q = some vk) (hry : ∀ q ∈ y.1, ∃ vk, portVertex p q = some vk)
    {o : ℕ} {Z : ℕ → G}
    (hag : CapAgreeRG (Dd.entOf p) (Dd.resetFlags NT p) G (e, !b)
      (rotKW (Dd.segsOf p) e0 addr ((rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b) + 1) (projW x)).1.length - 1)
        ((rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b) + 1) (projW x)).1 ++
          (rotKW (Dd.segsOf p) e0 addr (y.1.idxOf (e, !b)) (projW y)).1,
          tensorW (rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b) + 1) (projW x)).2
            (rotKW (Dd.segsOf p) e0 addr (y.1.idxOf (e, !b)) (projW y)).2)).2)
    (hx : SimAt X NT Dd hpos transportLabel coreOf rail p leaf v x.1 x.2.1 x.2.2.1 x.2.2.2 o
      (capPb (lo leaf o) (capPairs (Dd.entOf p) (e, !b)
        (rotKW (Dd.segsOf p) e0 addr ((rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b) + 1) (projW x)).1.length - 1)
          ((rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b) + 1) (projW x)).1 ++
            (rotKW (Dd.segsOf p) e0 addr (y.1.idxOf (e, !b)) (projW y)).1,
            tensorW (rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b) + 1) (projW x)).2
              (rotKW (Dd.segsOf p) e0 addr (y.1.idxOf (e, !b)) (projW y)).2)).2) Z))
    (hy : SimAt X NT Dd hpos transportLabel coreOf rail p leaf v y.1 y.2.1 y.2.2.1 y.2.2.2
      (o + (CExpr.varKinds x.2.1.1).length)
      (capPb (lo leaf o) (capPairs (Dd.entOf p) (e, !b)
        (rotKW (Dd.segsOf p) e0 addr ((rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b) + 1) (projW x)).1.length - 1)
          ((rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b) + 1) (projW x)).1 ++
            (rotKW (Dd.segsOf p) e0 addr (y.1.idxOf (e, !b)) (projW y)).1,
            tensorW (rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b) + 1) (projW x)).2
              (rotKW (Dd.segsOf p) e0 addr (y.1.idxOf (e, !b)) (projW y)).2)).2) Z)) :
    SimAt X NT Dd hpos transportLabel coreOf rail p leaf v (fuseC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x y).1
      (fuseC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x y).2.1
      (fuseC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x y).2.2.1
      (fuseC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x y).2.2.2 o Z := by
  obtain ⟨rx, xW, xI, xK⟩ := x
  obtain ⟨ry, yW, yI, yK⟩ := y
  dsimp only at hex hey hrx hry hag hx hy ⊢
  simp only [projW] at hag hx hy
  -- the rotated nodes
  have hrx' : ∀ q ∈ rx.rotate (rx.idxOf (e, b) + 1), ∃ vk, portVertex p q = some vk :=
    fun q hq => hrx q (List.mem_rotate.mp hq)
  have hry' : ∀ q ∈ ry.rotate (ry.idxOf (e, !b)), ∃ vk, portVertex p q = some vk :=
    fun q hq => hry q (List.mem_rotate.mp hq)
  simp only [fuseC, fuseNodesW, fuseNodesKt, rotKW_fst, rotKKt_fst] at hag hx hy ⊢
  set Z0 := capPb (lo leaf o) (capPairs (Dd.entOf p) (e, !b)
    (rotKW (Dd.segsOf p) e0 addr ((rx.rotate (rx.idxOf (e, b) + 1)).length - 1)
      (rx.rotate (rx.idxOf (e, b) + 1) ++ ry.rotate (ry.idxOf (e, !b)),
        tensorW (rotKW (Dd.segsOf p) e0 addr (rx.idxOf (e, b) + 1) (rx, xW)).2
          (rotKW (Dd.segsOf p) e0 addr (ry.idxOf (e, !b)) (ry, yW)).2)).2) Z with hZ0
  have h1 := simAt_rotKW X NT Dd hpos transportLabel coreOf rail p leaf v e0 addr hPL (rx.idxOf (e, b) + 1) rx xW xI xK
    hrx hx
  have h2 := simAt_rotKW X NT Dd hpos transportLabel coreOf rail p leaf v e0 addr hPL (ry.idxOf (e, !b)) ry yW yI yK
    hry hy
  rw [rotKW_fst] at h1 h2
  rw [← varKinds_rotKW (Dd.segsOf p) e0 addr (rx.idxOf (e, b) + 1) (rx, xW)] at h2
  have h3 := simAt_tensorW X NT Dd hpos transportLabel coreOf rail p leaf v h1 h2
  have h4 := simAt_rotKW X NT Dd hpos transportLabel coreOf rail p leaf v e0 addr hPL
    ((rx.rotate (rx.idxOf (e, b) + 1)).length - 1) _ _ _ _
    (fun q hq => (List.mem_append.mp hq).elim (hrx' q) (hry' q)) h3
  rw [rotKW_fst, fuse_row hex hey] at h4
  rw [fuse_row hex hey]
  obtain ⟨vk0, hq0⟩ := hrx (e, b) hex
  obtain ⟨vk1, hq1⟩ := hry (e, !b) hey
  exact simAt_capNodeW X NT Dd hpos transportLabel coreOf rail p leaf v e0 addr hPL (q0 := (e, b)) (p' := (e, !b))
    (by simp) hq0 hq1 (hOK.unit _) (hOK.unit _) (fun i hi => hOK.sym (e, b) vk0 hq0 i hi)
    (fun i hi => hOK.ent (e, b) vk0 hq0 i hi) hag h4

/-- **The cap of a loop keeps the reading of a node** (Lemma 14.23): the node read at the frames pulled back
through the cap gives the capped node at the frames themselves. -/
theorem simAt_capLoopC (e0 : ℕ) (addr : ℕ → ℕ) (hOK : PortsOK NT Dd p) (hPL : PortLetters Dd p v) (e : ℕ) (b : Bool)
    {x : List (ℕ × Bool) × NodeC R} {rest : List (ℕ × Bool)}
    (hrot : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest)
    (hrx : ∀ q ∈ x.1, ∃ vk, portVertex p q = some vk) {o : ℕ} {Z : ℕ → G}
    (hag : CapAgreeRG (Dd.entOf p) (Dd.resetFlags NT p) G (e, !b)
      (rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b)) (projW x)).2)
    (hx : SimAt X NT Dd hpos transportLabel coreOf rail p leaf v x.1 x.2.1 x.2.2.1 x.2.2.2 o
      (capPb (lo leaf o) (capPairs (Dd.entOf p) (e, !b)
        (rotKW (Dd.segsOf p) e0 addr (x.1.idxOf (e, b)) (projW x)).2) Z)) :
    SimAt X NT Dd hpos transportLabel coreOf rail p leaf v
      (capLoopC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x).1
      (capLoopC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x).2.1
      (capLoopC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x).2.2.1
      (capLoopC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x).2.2.2 o Z := by
  obtain ⟨rx, xW, xI, xK⟩ := x
  dsimp only at hrot hrx hag hx ⊢
  simp only [projW] at hag hx
  have h1 := simAt_rotKW X NT Dd hpos transportLabel coreOf rail p leaf v e0 addr hPL (rx.idxOf (e, b)) rx xW xI xK
    hrx hx
  simp only [capLoopC, capLoopW, capLoopKt, rotKW_fst, rotKKt_fst] at h1 ⊢
  rw [hrot] at h1 ⊢
  have hm0 : (e, b) ∈ rx := List.mem_rotate.mp (by rw [hrot]; exact List.mem_cons_self)
  have hm1 : (e, !b) ∈ rx := List.mem_rotate.mp (by rw [hrot]; simp)
  obtain ⟨vk0, hq0⟩ := hrx (e, b) hm0
  obtain ⟨vk1, hq1⟩ := hrx (e, !b) hm1
  exact simAt_capNodeW X NT Dd hpos transportLabel coreOf rail p leaf v e0 addr hPL (q0 := (e, b)) (p' := (e, !b))
    (by simp) hq0 hq1 (hOK.unit _) (hOK.unit _) (fun i hi => hOK.sym (e, b) vk0 hq0 i hi)
    (fun i hi => hOK.ent (e, b) vk0 hq0 i hi) hag h1

end Steps

end CutGraph

end SymPlGH.Record.Direct
