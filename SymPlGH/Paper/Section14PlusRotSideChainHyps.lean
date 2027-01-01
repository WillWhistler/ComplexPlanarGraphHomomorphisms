module

public import SymPlGH.Paper.Section14PlusRotDenShapes
public import SymPlGH.Paper.Section14PlusSideChainMoves
public import SymPlGH.Paper.Section14PlusValueFacts

/-!
# The hypotheses of the chain of a side of a rotated form (Lemma 14.43 with Lemma 14.36)

A side of the map of a rotated form is, in the expansion, the transport of a current past the ports `Q = q₀ … q_{n-1}`
with its two current legs bent and the readers of the currents `M_m` after the ports (`bendE`, `transF`), and, in the
regrouped disc, the chain of the blocks of its ports with the readers of the duals `M_m^∨` at the inclusions
(`rotChainE`). Their summed terms at the unit agree (`RotSideChainH`) under the hypotheses `RotSideHyps`:

* `legs`: at the node the legs of the local tensors are a reader at the source of each inclusion and identities
  elsewhere;
* `listOne`: the inclusions and their adjoints at wires spelled as dual currents, with the list `1` prescribed, are
  free;
* `mate`: the name is carried across the cap of a bank current, the slot of a reader of `N` before the cap being the
  slot of a reader of `N^∨` before it (the readers of the two orientations have the same slots);
* `bimod`: the reader laws of the data (`PTData.ReaderLaws`: the product law of the passages, the readers
  right-linear and commuting with the left action, Lemmas 13.19 and 13.25);
* `trans_perm`, `trans_leftComm`, `cup_perm`, `cup_leftComm`: the transport tables and the cups of bank currents keep
  the permutations of their words and commute with the left action;
* `pieces`, `val`, `port`, `port0`: the pieces denote values on strings of the datum with the dimensions `dimE`, the
  values of the summed terms are read from those of the datum, and the value of a block of a port (or of the empty
  port) is that of the transport past the port with its current legs bent (Lemma 14.43, 'The map of a form').
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter) {d : ℕ}

/-- The reader of a current `N` before the cap of `N` against its dual. -/
def capReadT (N : ℕ) : CExpr P.R.signature :=
  .comp (.tensor (.identity (Cat.leafAddr ws (N, true), false)) (.read (P.X.letterOf (N, false))))
    (.cap (Cat.leafAddr ws (N, false), false))

/-- The reader of the dual current `N^∨` before the cap of `N` against its dual. -/
def capReadD (N : ℕ) : CExpr P.R.signature :=
  .comp (.tensor (.read (P.X.letterOf (N, true))) (.identity (Cat.leafAddr ws (N, false), false)))
    (.cap (Cat.leafAddr ws (N, false), false))

/-- The piece of a local tensor `k` of the node `i` at the counter `j`, with its legs. -/
def occPiece (i j : ℕ) (k : Fin P.R.signature.coupons) (u v : Word) : Piece P :=
  ⟨.local, Cat.wrapOcc ws (leg i j) k u v, u, v⟩

/-- **The hypotheses of the chain of a side** at the node `i`, for the data `Dt` of the summed terms, the list `1` with
code `listOne`, and the dimensions `dimE` of the letters. -/
structure RotSideHyps (Dt : PTData P.R.signature d) (listOne : Fin d) (dimE : ℕ → ℕ) (i : ℕ) : Prop where
  legs : ∀ j o a, leg i j o a =
    if j < 2 ∧ o = 0 then .read (P.X.letterOf a) else .identity (Cat.leafAddr ws a, false)
  listOne : ∀ (s : Bool) (c : Letter) (N : ℕ) (k : Fin P.R.signature.coupons), Cat.wl c = [(N, true)] →
    (Cat.inclusion s c = some k ∨ Cat.inclusionAdj s c = some k) → ∀ ρ : Dt.H,
      Dt.den ρ (Expr.coupon k) (fun j => if j = 0 then some (Dt.occMove ρ listOne) else none) =
        Dt.den ρ (Expr.coupon k) noCodes
  mate : ∀ N, Cat.bank N → ∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) (κ : PlusVarKey),
    Dt.denC P.X (Cat.plusProgram ws) ρ (capReadT Cat ws N) α [κ] =
      Dt.denC P.X (Cat.plusProgram ws) ρ (capReadD Cat ws N) α [κ]
  bimod : Dt.ReaderLaws
  trans_perm : ∀ (a : ℕ × Bool) (M : ℕ) (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
    Cat.bank M → CExpr.expandVars P.X (Cat.plusProgram ws) (.table Cat.transLabel
      (Cat.transAddr ws a.1 a.2 (M, false) true, false)
      (Cat.transAddr ws a.1 a.2 (Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false) false, false)) =
        some (⟨u, v, e⟩, ps) →
      wordPerm Dt.σ u = wordPerm Dt.σ v
  trans_leftComm : ∀ (a : ℕ × Bool) (M : ℕ) (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v)
    (ps : List ℕ), Cat.bank M → CExpr.expandVars P.X (Cat.plusProgram ws) (.table Cat.transLabel
      (Cat.transAddr ws a.1 a.2 (M, false) true, false)
      (Cat.transAddr ws a.1 a.2 (Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false) false, false)) =
        some (⟨u, v, e⟩, ps) → ∀ ρ : Dt.H, DenLeftComm Dt.laws (Dt.den ρ e noCodes)
  cup_perm : ∀ M, Cat.bank M →
    wordPerm Dt.σ [P.X.letterOf (M, false), P.X.letterOf (M, true)] = 1
  cup_leftComm : ∀ M, Cat.bank M → ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
    CExpr.expandVars P.X (Cat.plusProgram ws) (.cup (Cat.leafAddr ws (M, false), false)) = some (⟨u, v, e⟩, ps) →
      ∀ ρ : Dt.H, DenLeftComm Dt.laws (Dt.den ρ e noCodes)
  pieces : PieceHyps Cat ws dimE
  val : ∀ {u v : List (Fin P.R.letters)} (e e' : Expr P.R.signature u v),
    Expr.value P.R.letterDim P.R.signatureMat e = Expr.value P.R.letterDim P.R.signatureMat e' →
      Expr.value Dt.dim Dt.mat e = Expr.value Dt.dim Dt.mat e'
  port : ∀ (s : Bool) (ji ja : ℕ) (c c' : Letter) (k k' : Fin P.R.signature.coupons) (q : ℕ × Bool) (A B : ℕ),
    Cat.inclusion s c = some k → Cat.inclusionAdj s c' = some k' → Cat.wl c = [(A, true)] →
    Cat.wl c' = [(B, true)] → Cat.bank B → A = Cat.trW (portWordAt (Cat.plusProgram ws) q) B →
    ∀ (u v u' v' : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (e' : Expr P.R.signature u' v')
      (ps ps' : List ℕ),
      CExpr.expandVars P.X (Cat.plusProgram ws) (bendE Cat ws [q] A B (Cat.transB ws q B)) = some (⟨u, v, e⟩, ps) →
      CExpr.expandVars P.X (Cat.plusProgram ws) (rotBlockE Cat ws s (occPiece Cat ws leg i ji k (Cat.wl c)
          (colourPair Cat s)) (occPiece Cat ws leg i ja k' (colourPair Cat s) (Cat.wl c')) q) =
        some (⟨u', v', e'⟩, ps') →
      u = u' ∧ v = v' ∧ HEq (Expr.value P.R.letterDim P.R.signatureMat e) (Expr.value P.R.letterDim P.R.signatureMat e')
  port0 : ∀ (s : Bool) (ji ja : ℕ) (c c' : Letter) (k k' : Fin P.R.signature.coupons) (M : ℕ),
    Cat.inclusion s c = some k → Cat.inclusionAdj s c' = some k' → Cat.wl c = [(M, true)] →
    Cat.wl c' = [(M, true)] → Cat.bank M →
    ∀ (u v u' v' : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (e' : Expr P.R.signature u' v')
      (ps ps' : List ℕ),
      CExpr.expandVars P.X (Cat.plusProgram ws) (bendE Cat ws [] M M (.identity (Cat.leafAddr ws (M, false), false))) =
        some (⟨u, v, e⟩, ps) →
      CExpr.expandVars P.X (Cat.plusProgram ws) (rotBlockE Cat ws s (occPiece Cat ws leg i ji k (Cat.wl c)
          (colourPair Cat s)) (occPiece Cat ws leg i ja k' (colourPair Cat s) (Cat.wl c'))
          (Cat.emptyAddr ws, false)) = some (⟨u', v', e'⟩, ps') →
      u = u' ∧ v = v' ∧ HEq (Expr.value P.R.letterDim P.R.signatureMat e) (Expr.value P.R.letterDim P.R.signatureMat e')

/-- **A side of the expansion is the chain of its side in the disc** (Lemma 14.43 with Lemma 14.36), under
`RotSideHyps`: for a side at the position `isR` of the node `i` that is a map `β` (`SideSpec`), applied at the wire
`(N, true)` with the target `(M, true)`, the current `M` transported past the ports `Q = dualPorts (ports c₁)` being
`N`, with the seams `ss` of the position, at every lift and every valuation giving the local tensors of the
inclusions and the seams the list `1` or nothing (and nothing to the reader of the inclusion past no port), where both
expand, the summed term at the unit of the transport past the ports with its two current legs bent and the readers
after the ports (keyed by `transFKeys`) is that of the chain of the side (keyed by `rotChainKeys`). -/
def RotSideChainH (Dt : PTData P.R.signature d) (K : RecordKit) (jA jI : Bool → ℕ → ℕ) (listOne : Fin d)
    (dimE : ℕ → ℕ) : Prop :=
  ∀ (i : ℕ) (isR : Bool) (c₁ : List Item) (uS uT : Word) (sp : RotSide P) (ss : List (Option (RotSide P)))
    (N M : ℕ) (oO : Option (RotSide P)) (sp' : List (Option (RotSide P) × Option (RotSide P))),
    RotSideHyps Cat ws leg Dt listOne dimE i →
    c₁.all (itemIsNode ws) = true →
    SideSpec Cat ws leg K i (if isR then 0 else 1) (if isR then 3 else 2)
      (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) uS uT (some sp) →
    sp.incl.src = [(N, true)] → sp.adj.tgt = [(M, true)] →
    Cat.trF ws (dualPorts (Cat.ports ws c₁)) M = N →
    seamsOf Cat ws leg cands i (if isR then some sp else oO) (if isR then oO else some sp) (rotPorts Cat ws c₁) 1
        ((rotPorts Cat ws c₁).length - 1) = some sp' →
    ss = sp'.map (if isR then Prod.fst else Prod.snd) →
    ∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)),
      (∀ i' j', α (.rot i' j' none) = none ∨ α (.rot i' j' none) = some listOne) →
      (Cat.ports ws c₁ = [] → α (.rot i (if isR then 0 else 1) (some (0, 0))) = none) →
      ∀ x y : DenMat Dt,
      Dt.denC P.X (Cat.plusProgram ws) ρ
          (bendE Cat ws (dualPorts (Cat.ports ws c₁)) N M (Cat.transF ws (dualPorts (Cat.ports ws c₁)) M)) α
          (transFKeys i isR 0 (dualPorts (Cat.ports ws c₁)).length) = some x →
      Dt.denC P.X (Cat.plusProgram ws) ρ (rotChainE Cat ws sp.side sp.incl ss sp.adj (rotPorts Cat ws c₁)) α
          (rotChainKeys leg i isR (Cat.ports ws c₁).length (rotPorts Cat ws c₁).length jA jI (some sp)) = some y →
      x = y

end SymPlGH.Paper.Section14Composite
