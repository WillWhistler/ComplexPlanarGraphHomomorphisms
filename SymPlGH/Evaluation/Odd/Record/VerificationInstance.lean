module

public import SymPlGH.Evaluation.Odd.Record.VerificationLinear
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelection
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTwists
public import SymPlGH.Evaluation.Odd.Record.GapMembers

/-!
# The verification data of the odd record from its generators

Lemma 15.17 (the verification category of the record and its simple
components), Theorem 13.32 (the super fibre), Theorem 15.20 (tree
states and their block densities), Theorem 15.1 and Lemma 15.24 (the component `e`).

`VerificationInput` collects the data of the record's verification category, uncut and shared by all
components: the pieces over the letters with their spin spaces, the neutral projections of their types and
the supplied passages (unitary on the neutral ranges, uncut), the readers of the pieces, the available
supports, the block spinors with the uncut states of the fresh keys (the coupon states and caps with the trivial twist
and parity zero, Theorem 15.20), the block index of every vertex of a tree state and of every cap of a cap system at
every
available support, and the tree and cup density states with their scalars at every available support; with
the laws the text proves of them (bimodule maps, compressed, the structure maps passing the physical letters, the root
passing the ranges of the letter algebras). The generators read at an available support `z` (`gensAt`) are the
structure maps and these states, one index set and one value map for all supports, with their fibre readings at `z`:
the block density of a fresh key at `z`, the scaled density of the product of the block spinors of a tree or cap
system, every vertex and cap with its block index at `z` (Theorem 15.20, Lemma 15.24).

A component (`VerificationInput.IsSupport`) is a self-adjoint central idempotent passing the ranges of the letter
algebras (Lemma 15.17); the component of the reading has in addition `ζ_α(e) = 1` (`VerificationInput.IsComponent`). At
an available support the facts `ComponentFacts` are stated: the same relations of the two readings on the diagrams of
the pieces live at the support (Section 15); the tree and cup densities, their scalars (nonnegative
elements of the record field) and the blocks lying on the pieces (Section 15); the cut neutral maps as
spans of diagrams (Section 15). An opened map passes the letter algebras (`RecordDatum.LetterNatural`, Lemma 15.16:
the symmetry by cabling is natural) when it commutes with the half-braidings of the letter algebras.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open RecordDatum
open scoped Kronecker

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The data of the record's verification category, uncut**, with the laws the text proves of it
(for Theorem 15.20). -/
structure VerificationInput where
  pieces : ℕ
  base : Fin pieces → Fin R.letters
  spin : Fin pieces → ℕ
  /-- The spin spaces are nonzero (for Theorem 15.20). -/
  spin_pos : ∀ a, 0 < spin a
  parity : Fin pieces → ℕ → ZMod 2
  base_onto : ∀ a : Fin R.letters, ∃ p, base p = a
  pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin pieces
  base_pieceAt : ∀ a i, base (pieceAt a i) = a
  pieceAt_bijective : ∀ a : Fin R.letters, 0 < R.readerCount a → Function.Bijective fun i : Fin (R.readerCount a) =>
    (⟨pieceAt a (some i), base_pieceAt a (some i)⟩ : {p : Fin pieces // base p = a})
  proj : R.LetterProjections base
  proj_bimod : ∀ a, R.OBimod laws (proj a)
  proj_idem : ∀ a, ocomp laws (proj a) (proj a) = proj a
  proj_adj : ∀ a, oadj laws (proj a) = proj a
  proj_mul : ∀ a, ocomp laws (projWord laws proj [a])
      (ocomp laws (letterMul laws a) (projWord laws proj [a, a])) =
    ocomp laws (letterMul laws a) (projWord laws proj [a, a])
  /-- The neutral projection leaves the copairing of the letter algebra invariant (Lemma 15.17). -/
  proj_copair : ∀ a, ocomp laws (otensor laws (proj a) (oid laws [base a, R.dual (base a)]))
      (ocomp laws (oadj laws (letterMul laws (base := base) a)) (ocup laws (base a))) =
    ocomp laws (otensor laws (oid laws [base a, R.dual (base a)]) (proj a))
      (ocomp laws (oadj laws (letterMul laws (base := base) a)) (ocup laws (base a)))
  /-- The readers of the pieces (Lemma 15.17). -/
  reader : R.PieceReaders base
  reader_left : ∀ a, R.LeftLinear (reader a)
  reader_pieceAt : ∀ (a : Fin R.letters) (i : Fin (R.readerCount a)),
    reader (pieceAt a (some i)) =
      ocast R (congrArg (fun x => [x]) (base_pieceAt a (some i))).symm
        (congrArg (fun x => [x]) (base_pieceAt a (some i))).symm (oreader laws a i)
  /-- The unit of the letter algebra of a piece, its reader bent by the cup, is neutral (Lemma 15.17). -/
  proj_unit : ∀ a, ocomp laws (proj a) (pieceCup laws reader a) = pieceCup laws reader a
  /-- The supports of the verification components (for Theorem 15.20): self-adjoint central idempotents. -/
  avail : Set (R.Reg → L.K)
  avail_central : ∀ z ∈ avail, R.IsCentral z ∧ R.prod z z = z ∧ R.star z = z
  avail_ne_zero : ∀ z ∈ avail, z ≠ 0
  /-- There are finitely many available supports (for Theorem 15.20). -/
  avail_finite : avail.Finite
  /-- The slot permutations move the available supports among themselves (Lemma 15.17: slot arrows act by such
  bijections). -/
  avail_slot : ∀ (g : R.Perms), ∀ z ∈ avail, R.slotAction g *ᵥ z ∈ avail
  /-- The supplied passages, uncut, unitary on the neutral ranges (Lemmas 15.16 and 15.24). -/
  pass : R.Passages base
  pass_bimod : ∀ a b, R.OBimod laws (pass a b)
  pass_proj : ∀ a b, pass a b = ocomp laws (pass a b) (otensor laws (proj a) (oid laws [b]))
  pass_unitary_left : ∀ a b, ocomp laws (oadj laws (pass a b)) (pass a b) = otensor laws (proj a) (oid laws [b])
  pass_unitary_right : ∀ a b, ocomp laws (pass a b) (oadj laws (pass a b)) = otensor laws (oid laws [b]) (proj a)
  /-- The supplied passages pass the cups of the physical letters (for Theorem 15.20). -/
  pass_cup : ∀ a c, ocomp laws (passLetter laws pass c [a]) (otensor laws (proj a) (ocup laws (base c))) =
    otensor laws (ocup laws (base c)) (proj a)
  /-- The supplied passages pass the neutral projection of the passed letter algebra (for Theorem 15.20). -/
  pass_projSlot : ∀ a c, ocomp laws (passLetter laws pass c [a]) (otensor laws (proj a) (proj c)) =
    ocomp laws (otensor laws (proj c) (proj a)) (passLetter laws pass c [a])
  root_star : R.star R.root = R.root
  blockCount : ℕ
  blockSites : Fin blockCount → List (Fin pieces)
  blockCoeff : Fin blockCount → List ℕ → ℂ
  blockTree : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) → avail →
    (Fin (R.signature.output k).length → Option (Fin pieces × R.Perms × ZMod 2)) → Fin blockCount
  blockCap : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) → avail →
    (Fin (R.signature.input k).length → Option (Fin pieces × R.Perms × ZMod 2)) → Fin blockCount
  /-- **The block index of every vertex of every tree state at every available support** (Theorem 15.20 and
  Lemma 15.24): the vertex `n` of `t` with the labels `ℓ` on the word of pieces `U` has the block
  `treeIdx z U t ℓ n`. -/
  treeIdx : avail → List (Fin pieces) → ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w),
    Expr.Labels R.Perms R.readerCount t → ℕ → Fin blockCount
  /-- **The block index of every cap of every cap system at every available support**. -/
  capIdx : avail → List (Fin pieces) → ∀ {w : List (Fin R.letters)} (c : Expr R.signature w []),
    Expr.Labels R.Perms R.readerCount c → ℕ → Fin blockCount
  /-- **The uncut state of every fresh key** (for Theorem 15.20), one for all components: the
  compressed coupon state, the
  compressed cap. -/
  freshVal : (q : FreshKeyOf R base) → R.OMap [] (R.jflat base q.sites)
  /-- At every component the fresh block of a fresh key lies on the word of the key. -/
  fresh_sites : ∀ (z : avail) (q : FreshKeyOf R base), blockSites (freshBlockOf blockTree blockCap z q) = q.sites
  treeVal : ∀ (U : List (Fin pieces)) (t : Expr R.signature [] (U.map base)),
    Expr.Labels R.Perms R.readerCount t → R.OMap [] (R.jflat base U)
  /-- The scalar of a tree state at every available support. -/
  treeScalar : avail → ∀ (U : List (Fin pieces)) (t : Expr R.signature [] (U.map base)),
    Expr.Labels R.Perms R.readerCount t → ℂ
  capVal : ∀ (U : List (Fin pieces)) (c : Expr R.signature (U.map base) []),
    Expr.Labels R.Perms R.readerCount c → R.OMap [] (R.jflat base U)
  /-- The scalar of a cap system at every available support. -/
  capScalar : avail → ∀ (U : List (Fin pieces)) (c : Expr R.signature (U.map base) []),
    Expr.Labels R.Perms R.readerCount c → ℂ
  fresh_bimod : ∀ q, R.OBimod laws (freshVal q)
  tree_bimod : ∀ U t ℓ, R.OBimod laws (treeVal U t ℓ)
  cap_bimod : ∀ U c ℓ, R.OBimod laws (capVal U c ℓ)
  fresh_compressed : ∀ q, R.Compressed laws proj (U := []) (freshVal q)
  tree_compressed : ∀ U t ℓ, R.Compressed laws proj (U := []) (treeVal U t ℓ)
  cap_compressed : ∀ U c ℓ, R.Compressed laws proj (U := []) (capVal U c ℓ)
  natural_mul : ∀ a, R.PassNatural laws pass (compress laws proj (letterMul laws a))
  natural_unit : ∀ a, R.PassNatural laws pass (compress laws proj (U := []) (V := [a]) (letterUnit laws a))
  natural_symm : ∀ a c, R.PassNatural laws pass (compress laws proj (RecordDatum.symm laws pass a c))

namespace RecordDatum

variable {R}

end RecordDatum

namespace VerificationInput

variable {R laws} (I : VerificationInput R laws)

/-- **A verification support**: a self-adjoint central idempotent passing the ranges of the letter algebras
(Section 15). -/
def IsSupport (e : R.Reg → L.K) : Prop :=
  R.IsCentral e ∧ R.prod e e = e ∧ R.star e = e ∧
    ∀ U : List (Fin I.pieces), PassesOn (R.leftMul e) (wordPassage (R.refPassage laws) (R.jflat I.base U))
      (atUnit (R.regAlgebra laws) (projWord laws I.proj U))

/-- **The verification component of the reading**: a verification support with `ζ_α(e) = 1` (Section 15). -/
def IsComponent (e : R.Reg → L.K) : Prop := I.IsSupport e ∧ ∑ i, R.reading i * e i = 1

/-- The tree states without grows over words of pieces, with labels. -/
abbrev TreeKey :=
  Σ U : List (Fin I.pieces), Σ t : {t : Expr R.signature [] (U.map I.base) // Bend.IsFlatTreeState t},
  Expr.Labels R.Perms R.readerCount t.1

/-- The cap systems over words of pieces, with labels. -/
abbrev CapKey := Σ U : List (Fin I.pieces), Σ c : {c : Expr R.signature (U.map I.base) [] // IsCapSystem c},
  Expr.Labels R.Perms R.readerCount c.1

/-- **The piece moved by a slot permutation**: the piece of the reader slot `g(i)` of the letter of a piece of
slot `i`; a piece of a letter without readers is kept. -/
def pieceTw (g : R.Perms) (p : Fin I.pieces) : Fin I.pieces :=
  if h : ∃ i, I.pieceAt (I.base p) (some i) = p then
    I.pieceAt (I.base p) (some (R.readerAct g (I.base p) h.choose))
  else p

/-- The pieces at the slots of a letter are injective in the slot. -/
theorem pieceAt_inj {a : Fin R.letters} {i j : Fin (R.readerCount a)}
    (h : I.pieceAt a (some j) = I.pieceAt a (some i)) : j = i :=
  (I.pieceAt_bijective a i.pos).1 (Subtype.ext h)

/-- The piece of the reader slot `i` moves to the piece of the slot `g(i)`. -/
theorem pieceTw_pieceAt (g : R.Perms) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    I.pieceTw g (I.pieceAt a (some i)) = I.pieceAt a (some (R.readerAct g a i)) := by
  have key : ∀ (a' : Fin R.letters) (e : a' = a) (j : Fin (R.readerCount a')),
      I.pieceAt a' (some j) = I.pieceAt a (some i) →
        I.pieceAt a' (some (R.readerAct g a' j)) = I.pieceAt a (some (R.readerAct g a i)) := by
    intro a' e j hj
    subst e
    rw [I.pieceAt_inj hj]
  have hex : ∃ j, I.pieceAt (I.base (I.pieceAt a (some i))) (some j) = I.pieceAt a (some i) :=
    ⟨(I.base_pieceAt a (some i)).symm ▸ i, by
      have : ∀ (a' : Fin R.letters) (e : a = a'), I.pieceAt a' (some (e ▸ i)) = I.pieceAt a (some i) := by
        intro a' e; subst e; rfl
      exact this _ (I.base_pieceAt a (some i)).symm⟩
  unfold pieceTw
  rw [dite_eq_left hex]
  exact key _ (I.base_pieceAt a (some i)) _ hex.choose_spec

/-- Slot permutations move pieces as a group action. -/
theorem pieceTw_mul (h g : R.Perms) (p : Fin I.pieces) :
    I.pieceTw h (I.pieceTw g p) = I.pieceTw (h * g) p := by
  by_cases hp : ∃ i, I.pieceAt (I.base p) (some i) = p
  · obtain ⟨i, hi⟩ := hp
    have key : I.pieceTw h (I.pieceTw g (I.pieceAt (I.base p) (some i))) =
        I.pieceTw (h * g) (I.pieceAt (I.base p) (some i)) := by
      rw [I.pieceTw_pieceAt, I.pieceTw_pieceAt, I.pieceTw_pieceAt, RecordDatum.readerAct_mul]
    rw [hi] at key
    exact key
  · have e : ∀ k : R.Perms, I.pieceTw k p = p := fun k => by unfold pieceTw; rw [dite_eq_right hp]
    rw [e, e, e]

/-- **The block spinor of a block is homogeneous** for the parities of the pieces. -/
def BlockHomogeneous (b : Fin I.blockCount) : Prop :=
  Spinor.Homogeneous I.parity (spin := I.spin) (U := I.blockSites b) fun s => I.blockCoeff b (wordIdxNats s)

/-- **The block list of a tree state on a word of pieces read at the component `z`** (Theorem 15.20, Lemma 15.24):
every vertex with its block index at `z` and its positions. -/
def treeBlocksAt (z : I.avail) (U : List (Fin I.pieces)) (t : Expr R.signature [] (U.map I.base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) : List (Fin I.blockCount × List ℕ) :=
  treeBlockListP R.slotAct (fun n _ => I.treeIdx z U t ℓ n) t ℓ

/-- **The block list of a cap system on a word of pieces read at the component `z`**: every cap with its block index
at `z` and its positions. -/
def capBlocksAt (z : I.avail) (U : List (Fin I.pieces)) (c : Expr R.signature (U.map I.base) [])
    (ℓ : Expr.Labels R.Perms R.readerCount c) : List (Fin I.blockCount × List ℕ) :=
  capBlockListTwP (fun n _ => I.capIdx z U c ℓ n) c ℓ

/-- The product of the block spinors of a tree state read at the component `z`. -/
def treeSpinorAt (z : I.avail) (U : List (Fin I.pieces)) (t : Expr R.signature [] (U.map I.base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) : Spinor I.spin U :=
  fun s => blockProductC I.parity I.blockCoeff U (I.treeBlocksAt z U t ℓ) (wordIdxNats s)

/-- The product of the block spinors of a cap system read at the component `z`. -/
def capSpinorAt (z : I.avail) (U : List (Fin I.pieces)) (c : Expr R.signature (U.map I.base) [])
    (ℓ : Expr.Labels R.Perms R.readerCount c) : Spinor I.spin U :=
  fun s => blockProductC I.parity I.blockCoeff U (I.capBlocksAt z U c ℓ) (wordIdxNats s)

/-- The density of the spinor of a block, on a word of pieces equal to its sites. -/
def blockDensityOn (b : Fin I.blockCount) : ∀ {U : List (Fin I.pieces)}, I.blockSites b = U →
    SiteMatrix ℂ (pieceSites I.spin I.parity) [] U
  | _, rfl => spinorDensity (I.blockSites b) fun s => I.blockCoeff b (wordIdxNats s)

/-- The generator keys: the fresh keys, the tree keys and the cap keys. -/
abbrev GenKey := FreshKeyOf R I.base ⊕ I.TreeKey ⊕ I.CapKey

/-- The word of pieces of a generator key. -/
def genTgt : I.GenKey → List (Fin I.pieces) :=
  Sum.elim (fun q => q.sites) (Sum.elim (fun x => x.1) fun x => x.1)

/-- **The uncut value of a generator**, one for all components. -/
def genVal (k : I.GenKey) : R.OMap (R.jflat I.base []) (R.jflat I.base (I.genTgt k)) :=
  Sum.rec (motive := fun k => R.OMap (R.jflat I.base []) (R.jflat I.base (I.genTgt k))) (fun q => I.freshVal q)
    (fun y => Sum.rec (motive := fun y => R.OMap (R.jflat I.base []) (R.jflat I.base (I.genTgt (Sum.inr y))))
      (fun x => I.treeVal x.1 x.2.1.1 x.2.2) (fun x => I.capVal x.1 x.2.1.1 x.2.2) y) k

/-- **The fibre reading of a generator at the component `z`** (Theorem 15.20 and Lemma 15.24): the block
density of a fresh key at `z`, the scaled density of the product of the block spinors of a tree state or a cap system,
every vertex and cap with its block index at `z`. -/
def wvalAt (z : I.avail) : (k : I.GenKey) → SiteMatrix ℂ (pieceSites I.spin I.parity) [] (I.genTgt k)
  | .inl q => I.blockDensityOn (freshBlockOf I.blockTree I.blockCap z q) (I.fresh_sites z q)
  | .inr (.inl x) => I.treeScalar z x.1 x.2.1.1 x.2.2 • spinorDensity x.1 (I.treeSpinorAt z x.1 x.2.1.1 x.2.2)
  | .inr (.inr x) => I.capScalar z x.1 x.2.1.1 x.2.2 • spinorDensity x.1 (I.capSpinorAt z x.1 x.2.1.1 x.2.2)

/-- **The generators of the verification category, uncut**: the structure maps and the fresh, tree and cup states,
one index set and one value map for all components; their physical readings. The fibre values are those of a
component (`gensAt`); here they are zero. -/
def gens : VGens R where
  pieces := I.pieces
  base := I.base
  spin := I.spin
  parity := I.parity
  proj := I.proj
  pass := I.pass
  idx := I.GenKey
  src := fun _ => []
  tgt := I.genTgt
  val := I.genVal
  wval := fun _ => 0

/-- **The generators of the verification category read at the component `z`**: the uncut generators with their fibre
readings at `z`. -/
def gensAt (z : I.avail) : VGens R := { I.gens with wval := I.wvalAt z }

/-- The generators satisfy the generator laws. -/
theorem gens_laws : I.gens.Laws laws where
  proj_bimod := I.proj_bimod
  proj_idem := I.proj_idem
  proj_adj := I.proj_adj
  proj_mul := I.proj_mul
  proj_copair := I.proj_copair
  pass_bimod := I.pass_bimod
  val_bimod := fun k => match k with
    | .inl q => I.fresh_bimod q
    | .inr (.inl _) => I.tree_bimod _ _ _
    | .inr (.inr _) => I.cap_bimod _ _ _
  val_compressed := fun k => match k with
    | .inl q => I.fresh_compressed q
    | .inr (.inl _) => I.tree_compressed _ _ _
    | .inr (.inr _) => I.cap_compressed _ _ _

omit I in
/-- **An atom of a diagram**: a structure map or a generator, not a composite, tensor product or adjoint. -/
def _root_.SymPlGH.Evaluation.Odd.Record.VDiag.IsAtom {G : VGens R} :
    ∀ {U V : List (Fin G.pieces)}, VDiag G U V → Prop
  | _, _, .comp _ _ => False
  | _, _, .tensor _ _ => False
  | _, _, .adj _ => False
  | _, _, _ => True

/-- The density of a tree state compressed to the selected pieces, cut by `e`. -/
def treeDensity (e : R.Reg → L.K) (U : List (Fin I.pieces)) (t : Expr R.signature [] (U.map I.base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) : R.OMap (U.map I.base) (U.map I.base) :=
  ocomp laws (pieceProj laws I.reader e U)
    (ocomp laws (ocut R e (ocomp laws (termOf R laws t ℓ) (oadj laws (termOf R laws t ℓ))))
      (pieceProj laws I.reader e U))

/-- The density of a cap system compressed to the selected pieces, cut by `e`. -/
def capDensity (e : R.Reg → L.K) (U : List (Fin I.pieces)) (c : Expr R.signature (U.map I.base) [])
    (ℓ : Expr.Labels R.Perms R.readerCount c) : R.OMap (U.map I.base) (U.map I.base) :=
  ocomp laws (pieceProj laws I.reader e U)
    (ocomp laws (ocut R e (ocomp laws (oadj laws (termOf R laws c ℓ)) (termOf R laws c ℓ)))
      (pieceProj laws I.reader e U))

/-- **The facts at an available support** (Theorem 13.32 with Lemmas 15.17 and 15.24 and
Theorem 15.20 and Lemma 15.24). The
two readings have the same relations on the diagrams of the pieces live at the support, those whose letter algebra the
support does not cut to zero (Lemma 15.17: on every verifying component under its supports). -/
structure ComponentFacts (z : I.avail) : Prop where
  same : SameRelationsOn laws (G := I.gensAt z) z.1 fun p => ocut R z.1 (I.proj p) ≠ 0
  tree_act : ∀ U t, Bend.IsFlatTreeState t → ∀ ℓ,
    act laws I.pass U (ocut R z.1 (I.treeVal U t ℓ)) = I.treeDensity z.1 U t ℓ
  /-- The scalar of a tree state is a nonnegative element of the record field (Section 15). -/
  tree_scalar : ∀ U t, Bend.IsFlatTreeState t → ∀ ℓ, ∃ c : L.K,
    (∃ lam : ℝ, 0 ≤ lam ∧ L.complexEmbedding c = lam) ∧ I.treeScalar z U t ℓ = L.complexEmbedding c
  /-- The blocks of a tree state lie on its pieces. -/
  tree_fit : ∀ U t, Bend.IsFlatTreeState t → ∀ ℓ, ∀ kp ∈ I.treeBlocksAt z U t ℓ,
    kp.2.map (fun q => U[q]?) = (I.blockSites kp.1).map some
  tree_homog : ∀ U t, Bend.IsFlatTreeState t → ∀ ℓ, Spinor.Homogeneous I.parity (I.treeSpinorAt z U t ℓ)
  cap_act : ∀ U c, IsCapSystem c → ∀ ℓ,
    act laws I.pass U (ocut R z.1 (I.capVal U c ℓ)) = I.capDensity z.1 U c ℓ
  /-- The scalar of a cap system is a nonnegative element of the record field. -/
  cap_scalar : ∀ U c, IsCapSystem c → ∀ ℓ, ∃ a : L.K,
    (∃ lam : ℝ, 0 ≤ lam ∧ L.complexEmbedding a = lam) ∧ I.capScalar z U c ℓ = L.complexEmbedding a
  /-- The blocks of a cap system lie on its pieces. -/
  cap_fit : ∀ U c, IsCapSystem c → ∀ ℓ, ∀ kp ∈ I.capBlocksAt z U c ℓ,
    kp.2.map (fun q => U[q]?) = (I.blockSites kp.1).map some
  cap_homog : ∀ U c, IsCapSystem c → ∀ ℓ, Spinor.Homogeneous I.parity (I.capSpinorAt z U c ℓ)
  /-- The block spinors of the blocks keyed at the support are homogeneous. -/
  keyed_homog : ∀ b, ((∃ k lab o, I.blockTree k lab z o = b) ∨ (∃ k lab o, I.blockCap k lab z o = b)) →
    I.BlockHomogeneous b
  /-- The cut neutral maps are spans of diagrams (Section 15). -/
  neutral_gen : ∀ {U V : List (Fin I.pieces)} (f : R.OMap (R.jflat I.base U) (R.jflat I.base V)),
    R.OBimod laws f → R.Compressed laws I.proj f → R.PassNatural laws I.pass f →
      ocut R z.1 f ∈ genSpan laws (G := I.gensAt z) z.1 U V

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
