module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyOrigins
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteExteriorNumbers

/-!
# Attach the original root to its named checkerboard body

The only new shared name is the root input. The first work pair
is the common cut. Every original tail coupon keeps its marks
and its local vertex and edge numbers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator NativeRailPiece
open SymPlGH.TwoSorted.NativeSeamRosterNames SymPlGH.Record.CheckerboardBodyWire

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

/-- The native seam graph of the site. -/
def siteNative (n : ℕ) :=
  NativeSeamGraph.ofOrderedPieces (role (n := n)) (shoreSide ∘ rootedNumber side n) (pieces D)

/-- The root gadget. -/
abbrev rootAtom (n : ℕ) := (D.rootAt n).gadget
/-- The root coupon. -/
abbrev rootCoupon (n : ℕ) : CheckerboardSiteCoupon n := .inl 0

/-- The root gadget inside the site. -/
def rootCopy (n : ℕ) :
    FieldedIncidenceEquiv (rootAtom D n).input ((siteNative D n).input (rootCoupon n)) :=
  sameLocalInput (congrArg Prod.fst (physicalRead_root D n).symm)

theorem rootCopy_port (n : ℕ) (i : Fin 3) :
    (rootCopy D n).incidence.vertex ((rootAtom D n).ports i) = (siteNative D n).ports (rootCoupon n) i :=
  sameRead_port D (rootAtom D n) (rootCoupon n) (physicalRead_root D n) (Equiv.refl (Fin 3)) (fun _ => rfl) i

/-- The private vertices of the root in the site. -/
def rootPrivate (n : ℕ) : (rootAtom D n).PrivateVertex ≃ (siteNative D n).Private (rootCoupon n) :=
  privatePortEquiv (rootAtom D n).ports ((siteNative D n).ports (rootCoupon n))
    (rootCopy D n).incidence.vertex (Equiv.refl (Fin 3)) (rootCopy_port D n)

/-- The address of a body vertex in the site. -/
def rootedBodyAddress (n : ℕ) : BodyVertex D n ↪ (siteNative D n).Vertex where
  toFun
    | .inl w => .inl (some w)
    | .inr ⟨c,v⟩ => .inr ⟨.inr c,v⟩
  inj' := by
    rintro (v | ⟨c,v⟩) (w | ⟨d,w⟩) same
    · exact congrArg Sum.inl (Option.some.inj (Sum.inl.inj same))
    · cases same
    · cases same
    · have core := Sum.inr.inj same
      have index := Sum.inr.inj (congrArg Sigma.fst core)
      subst d
      have atPrivate : v = w := eq_of_heq (Sigma.ext_iff.mp core).2
      rw [atPrivate]

/-- The rooted body address of a local vertex of a body coupon is that vertex of the corresponding
    site coupon. -/
theorem rootedBodyAddress_local (n : ℕ) (c : BodyCoupon n) (v : (bodyNative D n).Local c) :
    rootedBodyAddress D n (localAddress D n c v) = (siteNative D n).vertex (.inr c) v := by
  obtain ⟨i|w,rfl⟩ := (orderedPortVertexEquiv ((bodyNative D n).ports c)).surjective v
  · rw [orderedPortVertexEquiv_port,localAddress,NativeSeamGraph.vertex_port]
    have read := (siteNative D n).vertex_port (.inr c) i
    refine Eq.trans ?_ read.symm
    exact congrArg Sum.inl (bodyWireEquiv_some n (bodyRole c i))
  · rw [orderedPortVertexEquiv_private,localAddress,NativeSeamGraph.vertex_private]
    exact ((siteNative D n).vertex_private (.inr c) w).symm

/-- The vertices of the root seam piece. -/
abbrev RootVertex (n : ℕ) := (rootAtom D n).SeamPieceVertex (a := 1) (b := 2)

/-- The address of a root vertex in the site. -/
def rootAddress (n : ℕ) : RootVertex D n ↪ (siteNative D n).Vertex where
  toFun
    | .inl _ => .inl none
    | .inr (.inl j) => .inl (some (work 0 j))
    | .inr (.inr v) => .inr ⟨rootCoupon n,rootPrivate D n v⟩
  inj' := by
    rintro (i|(i|i)) (j|(j|j)) equal
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · cases equal
    · cases equal
    · cases equal
    · have workEqual := Option.some.inj (Sum.inl.inj equal)
      have indices : ((0 : Fin (n+1)),i) = (0,j) := Sum.inl.inj (Sum.inr.inj workEqual)
      exact congrArg (Sum.inr ∘ Sum.inl) (congrArg Prod.snd indices)
    · cases equal
    · cases equal
    · cases equal
    · have privateEqual := eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj equal)).2
      exact congrArg (Sum.inr ∘ Sum.inr) ((rootPrivate D n).injective privateEqual)

/-- The root address of a root vertex is its copy in the root coupon of the site. -/
theorem rootAddress_local (n : ℕ) (v : RootVertex D n) :
    rootAddress D n v =
      (siteNative D n).vertex (rootCoupon n)
        ((rootCopy D n).incidence.vertex ((rootAtom D n).seamPieceNumber v)) := by
  rcases v with i | (j | p)
  · have read := (rootAtom D n).seamPieceNumber_kept (a := 1) (b := 2) i
    rw [read,rootCopy_port]
    refine Eq.trans ?_ ((siteNative D n).vertex_port (rootCoupon n) (show Port (rootCoupon n) from Fin.castAdd 2 i)).symm
    fin_cases i
    rfl
  · have read := (rootAtom D n).seamPieceNumber_shared (a := 1) (b := 2) j
    rw [read,rootCopy_port]
    refine Eq.trans ?_ ((siteNative D n).vertex_port (rootCoupon n) (show Port (rootCoupon n) from Fin.natAdd 1 j)).symm
    fin_cases j <;> rfl
  · rw [(rootAtom D n).seamPieceNumber_private (a := 1) (b := 2)]
    exact ((siteNative D n).vertex_private (rootCoupon n) (rootPrivate D n p)).symm

/-- The edges of the root and the body are the edges of the site. -/
def rootedEdges (n : ℕ) :
    (rootAtom D n).OldEdge ⊕ (bodyNative D n).Edge ≃ (siteNative D n).Edge :=
  (((rootCopy D n).incidence.edge.trans
    (Equiv.uniqueSigma (fun i : Fin 1 => (siteNative D n).LocalEdge (.inl i))).symm).sumCongr (Equiv.refl _)).trans
      (Equiv.sumSigmaDistrib (siteNative D n).LocalEdge).symm

/-- The series composition of the root and the body. -/
abbrev actualRootedSite (n : ℕ) := (D.rootAt n).series (actualBody D n)

end SymPlGH.Record.CheckerboardSiteCoupon
