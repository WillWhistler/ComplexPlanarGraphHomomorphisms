module

public import SymPlGH.Decision.Even.Open.StateVisitStep
public import SymPlGH.Decision.Even.Open.StateWBNorm

/-!
# A host visit on a state without marks, read by names (proof of Theorem 14.10, `The diagram`)

The facts that relate a state `t` (without marks or ghosts) to the state `t'` after a host visit of the stack `ps` on
the stem of the corner `q`, across the host listed by `L`, with the sides `fsd` of the visits of its fringes and `csd`
of its corners, none at a root whose tree is the empty COPY vertex (`VisitFacts`): the facts of the visit itself
(those of `VisitData`, the host a black face listed as a cycle of the face walk); the same map, colouring, corner
names, letters and pieces; the vertex trees with the strips of the visits (the stack taken off the leg of `q`,
`OState.visTree`); the fringes replayed; the white corners read as after the visit (`OState.visSeg`); the new legs of
the visits; and every region map read by names, on the new legs, as the old map on the old legs times the cups between
consecutive visits read in the face (`faceGapCups`). The first visit enters at the first sides of the stack or at
fresh legs, and the last leaves at its second sides or at fresh legs; the old legs are read with the sides of the
stack renamed to those (`renameLegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The value of the cups of a list at an assignment of the legs. -/
def joinsVal (cs : List (List ℕ × List ℕ)) (ℓ : ℕ → ℕ) : ℂ := (cs.map fun p => joinVal p.1 p.2 ℓ).prod

/-- **The legs `A` renamed to `B`**, position by position; other legs are kept. -/
def renameLegs (A B : List ℕ) (n : ℕ) : ℕ := if n ∈ A then B.getD (A.idxOf n) n else n

/-- **The visits of a host in host order, each with its edge**: along each edge `e` the sides of the visits of its
fringes, then those of the corner at its end when it is visited. -/
def hostTagged (S : PermutationSystem D) (L : List D) (fsd : D → List (List ℕ × List ℕ))
    (csd : D → Option (List ℕ × List ℕ)) : List (D × (List ℕ × List ℕ)) :=
  L.flatMap fun e => (fsd e ++ (csd (S.right e)).toList).map (e, ·)

/-- The cups between consecutive tagged visits: the second side of each joined to the first side of the next
(reversed), with the edge of the next. -/
def visitGapCups : List (D × (List ℕ × List ℕ)) → List (D × (List ℕ × List ℕ))
  | [] => []
  | [_] => []
  | a :: b :: l => (b.1, (a.2.2, b.2.1.reverse)) :: visitGapCups (b :: l)

/-- **The cups of a white face** listed by `Lw`: those between consecutive visits whose later visit lies on an edge
across which the face lies. -/
def faceGapCups (S : PermutationSystem D) (tg : List (D × (List ℕ × List ℕ))) (Lw : List D) :
    List (List ℕ × List ℕ) :=
  ((visitGapCups tg).filter fun c => Lw.any fun w => decide (S.right w = c.1)).map Prod.snd

/-- The entering side of the first visit. -/
def firstSide (tg : List (D × (List ℕ × List ℕ))) : List ℕ := (tg.head?.map fun h => h.2.1).getD []

/-- The leaving side of the last visit. -/
def lastSide (tg : List (D × (List ℕ × List ℕ))) : List ℕ := (tg.getLast?.map fun h => h.2.2).getD []

/-- The renaming of the old legs: the two sides of the stack to the outer sides of the first and last visits. -/
def visitRen (ps : StripStack) (tg : List (D × (List ℕ × List ℕ))) : ℕ → ℕ :=
  renameLegs (stackFirst ps ++ stackSecond ps) (firstSide tg ++ lastSide tg)

/-- **The state `t'` is the host visit of `t`, read by names.** -/
structure VisitFacts (dim : ℕ → ℕ) (t t' : OState D) (pl : VisitPlan D) : Prop where
  memQ : pl.q ∈ pl.dsQ
  blackQ : t.black pl.q = true
  shoreQ : t.C.shore pl.q = true
  hostCycle : IsCycleList (facePerm t.S) pl.L
  hostBlack : ∀ e ∈ pl.L, t.C.faceColour e = true
  last : pl.L.getLast? = some (t.S.right pl.q)
  fsd_len : ∀ e ∈ pl.L, (pl.fsd e).length = (t.fringes e).length
  fsd_off : ∀ e, e ∉ pl.L → pl.fsd e = []
  csd_some : ∀ d, (pl.csd d).isSome = true ↔
    t.S.left d ∈ pl.L ∧ d ≠ pl.q ∧ ¬ ∃ v ∈ t.verts, v.root = d ∧ v.tree = .copy .nil
  ne : t.visitList pl.L pl.fsd pl.csd ≠ []
  ends : (firstSide (hostTagged t.S pl.L pl.fsd pl.csd) = stackFirst pl.ps ∨
      ∀ n ∈ firstSide (hostTagged t.S pl.L pl.fsd pl.csd), n ∉ t.legs) ∧
    (lastSide (hostTagged t.S pl.L pl.fsd pl.csd) = stackSecond pl.ps ∨
      ∀ n ∈ lastSide (hostTagged t.S pl.L pl.fsd pl.csd), n ∉ t.legs) ∧
    (firstSide (hostTagged t.S pl.L pl.fsd pl.csd)).length = (stackFirst pl.ps).length ∧
    (lastSide (hostTagged t.S pl.L pl.fsd pl.csd)).length = (stackSecond pl.ps).length
  nodup : (visitLegs (visitNames (t.visitList pl.L pl.fsd pl.csd))).Nodup
  fresh : ∀ n ∈ visitLegs (visitNames (t.visitList pl.L pl.fsd pl.csd)), n ∉ t.legs
  sides : ∀ h ∈ t.visitList pl.L pl.fsd pl.csd,
    h.2.1.map t.ltr = WordNode.dualWord (stackWord pl.ps) ∧ h.2.2.map t.ltr = stackWord pl.ps
  segOld : ∀ u, t.black u = false →
    t.seg u = t.visX (stackVisit pl.q pl.ps) u ++ t.visCore pl.q pl.ps u ++ t.visY (stackVisit pl.q pl.ps) u
  base : t'.base = t.base
  cname : t'.cname = t.cname
  ltr : t'.ltr = t.ltr
  pieces : t'.pieces = t.pieces
  verts_old : t.verts = pl.pre ++ ⟨pl.vQ, pl.dsQ, pl.T₀.substAt (t.cname pl.q) (stackOn pl.ps (.leaf (t.cname pl.q)))⟩ ::
    pl.post
  verts : t'.verts.Perm ((pl.pre ++ ⟨pl.vQ, pl.dsQ, pl.T₀⟩ :: pl.post).map fun v =>
    (⟨v.root, v.ds, t.visTree (stackWord pl.ps) pl.csd v⟩ : VRec D))
  fringes : ∀ e, t'.fringes e = replayFringes (stackWord pl.ps) (t.fringes e) (pl.fsd e)
  seg : ∀ u, t.black u = false → t'.seg u = t.visSeg pl.q pl.ps pl.csd u
  legs : t'.legs.Perm (t.legs.map (visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd)) ++
    visitLegs (visitNames (t.visitList pl.L pl.fsd pl.csd)))
  corners : t'.corners.Perm t.corners
  white : ∀ L ∈ t'.whites.map (·.ds) ++ facePieces t'.pieces, ∀ w ∈ L, t'.C.faceColour w = false
  whites : ∃ ws : List (WRec D), ws.Perm t'.whites ∧ List.Forall₂ (fun w w' : WRec D => w.ds = w'.ds ∧
    ∀ ℓ : ℕ → ℕ, Valid dim ((itemLegs (t'.deco.reading w.ds)).map (fun n => t.ltr n)) ((itemLegs (t'.deco.reading w.ds)).map ℓ) →
      w'.R ((itemLegs (t'.deco.reading w.ds)).map ℓ) =
        w.R ((itemLegs (t.deco.reading w.ds)).map (ℓ ∘ visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd))) *
          joinsVal (faceGapCups t.S (hostTagged t.S pl.L pl.fsd pl.csd) w.ds) ℓ) t.whites ws
  outer : ∀ ℓ : ℕ → ℕ, Valid dim ((itemLegs t'.frame.outerReading).map t.ltr) ((itemLegs t'.frame.outerReading).map ℓ) →
    t'.outerMap ((itemLegs t'.frame.outerReading).map ℓ) =
      t.outerMap ((itemLegs t.frame.outerReading).map (ℓ ∘ visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd))) *
        joinsVal ((facePieces t.pieces).flatMap (faceGapCups t.S (hostTagged t.S pl.L pl.fsd pl.csd))) ℓ

end SymPlGH.Decision.Even.Open
