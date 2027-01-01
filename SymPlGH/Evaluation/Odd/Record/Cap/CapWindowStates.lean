module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestPrograms
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelFormula

/-!
# The window states of the local cap order

See Section 15.

Before the `j`-th cap of a cap system after a tree state, the reduced operators of the passed states on the window of
the cap, summed over the columns of the cut `L_z` of a member, form the bent operator `Y Y^*` of the cap layer,
`Y = Ccap · sandwich(A L_z)` (`layerWin`, `spineWin`; Lemma 15.23: `M_z = s_z s_z^*`; at the root `z = h` this is the
kernel's `kernY`). By Theorem 15.20 it is an actual neutral state up to a positive scalar, and
Theorem 15.20 obtains it from
the uncut family of neutral letters, one component cut at the left reference end and propagated along the word. In the
form of the gap law of the insertions (`gapJuxtAt_of_neutral`) this is an uncut neutral state `B` on the pieces of the
window (`capWindowPieces`): its cut by the member reached at the gap of the cap (`capGapMember`) acts as the window
operator up to a positive scalar, and its cut by the member is read in the fibre as the reduced density on the window
of the fibre state of the instance of the cap tests (`windowDensityC`).

`CapWindowStates` states this at a member, at every state before a cap of a natural cap system after a flat tree state
read on every letter that is nonzero at some column of the cut of the member; `EntryVerification.WindowStates` at every
member of an entry verification.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

/-! ### The reduced density on a window -/

section Window

variable {S : SiteAlphabet} {m : ℕ}

/-- **The reduced density on the window `Y` of a fibre state** (Lemma 15.23: `M_z` closes the outside of `t t^*` by the
partial trace): at basis tuples `s`, `s'` of the pieces `UY` of the window, the sum over the assignments `x`, `x'` of
the word that agree off the window and carry the letters of `s`, `s'` on it, of `G(x) conj G(x')`, `G` the partial
overlap of the pair. -/
def windowDensityC (coeff : Fin m → List ℕ → ℂ) (raw : RawProductPair S m) (Y : List ℕ) (UY : List (Fin S.types)) :
    Matrix (WordIdx S.spin UY) (WordIdx S.spin UY) ℂ := by
  classical
  exact Matrix.of fun s s' => ∑ x : Overlap.Assignment raw.1, ∑ x' : Overlap.Assignment raw.1,
    if Y.map (Overlap.letterAt x) = wordIdxNats s ∧ Y.map (Overlap.letterAt x') = wordIdxNats s' ∧
        Overlap.AgreeOff Y x x' then
      blockPartialOverlapC coeff raw x * star (blockPartialOverlapC coeff raw x')
    else 0

end Window

/-! ### The window operator of a cap layer -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

variable (R) in
/-- **`L_z` on the unit word**: the left multiplication by `z`, `L_h` at the root (`rootMat`). -/
def cutMat (z : R.Reg → L.K) : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K :=
  Matrix.of fun p q => R.leftMul z p.1 q.1

variable (R) in
/-- **The column `s` of `L_z`**, a start vector of the spine (`rootStart` at the root). -/
def cutStart (z : R.Reg → L.K) (s : R.Reg) : R.Reg × WordIdx R.letterDim [] → L.K := fun q => R.leftMul z q.1 s

omit laws in
/-- The root matrix is the cut matrix of the root. -/
theorem rootMat_eq_cutMat : R.rootMat = R.cutMat R.root := rfl

omit laws in
/-- The root start vectors are the cut start vectors of the root. -/
theorem rootStart_eq_cutStart (s : R.Reg) : R.rootStart s = R.cutStart R.root s := rfl

/-- **The bent prefix of a cap layer at the cut `z`**: `Y = Ccap · sandwich_{l^v r^v}(A L_z)` (`kernY` at the root). -/
def kernYAt (z : R.Reg → L.K) (l u r : List (Fin R.letters))
    (A : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim (R.revDual l ++ ([] ++ R.revDual r))) L.K :=
  R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) (A * R.cutMat z)

/-- The kernel map `Y` at the root is the kernel map `Y`. -/
theorem kernYAt_root (l u r : List (Fin R.letters))
    (A : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    R.kernYAt laws R.root l u r A = R.kernY laws l u r A := rfl

omit laws in
/-- **The window of a node of the spine**: the inputs of `κ` at a cap layer `(1_l ⊗ κ) ⊗ 1_r`, the empty word at any
other node. -/
def layerWinW : ∀ {u v : List (Fin R.letters)} (_m : Expr R.signature u v), List (Fin R.letters)
  | _, _, .tensor (.tensor (.id _) (u' := u₀) _) (.id _) => u₀
  | _, _, _ => []

/-- **The window operator at a node of the spine at the cut `z`**: at a cap layer `(1_l ⊗ κ) ⊗ 1_r` and a map `A` from
the unit into its words, the bent operator `Y Y^*` on the inputs of `κ`, `Y = Ccap · sandwich_{l^v r^v}(A L_z)`
(`kernYAt`); zero at any other node. -/
def layerWin (z : R.Reg → L.K) : ∀ {u v : List (Fin R.letters)} (m : Expr R.signature u v),
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K →
      Matrix (R.Reg × WordIdx R.letterDim (layerWinW m)) (R.Reg × WordIdx R.letterDim (layerWinW m)) L.K
  | _, _, .tensor (.tensor (.id l) (u' := u₀) _) (.id r), A =>
      R.kernYAt laws z l u₀ r A * R.adj (R.kernYAt laws z l u₀ r A)
  | _, _, _, _ => 0

/-- **The window operator before the `n`-th node of the spine** of a record expression at the cut `z`: the window
operator of the node at the value of the prefix of depth `n`. -/
def spineWin (z : R.Reg → L.K) (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e) (n : ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (layerWinW (R.spineNode e n).2))
      (R.Reg × WordIdx R.letterDim (layerWinW (R.spineNode e n).2)) L.K :=
  R.layerWin laws z (R.spineNode e n).2 (R.termX laws (R.spinePrefix e n).2 (R.spinePrefixLabels e ℓ n))

end RecordDatum

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **The pieces at the positions of the window** of the `n`-th cap, read from a word of pieces `U`. -/
def capWindowPiecesOf (U : List (Fin V.pieces)) (e : Expr R.signature [] [])
    (ℓ : Expr.Labels R.Perms R.readerCount e) (n : ℕ) : List (Fin V.pieces) :=
  (capWindowPos e ℓ n).filterMap fun p => U[p]?

end VerShared

namespace VerSlots

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerSlots R laws)

/-- **The pieces of the window of the `n`-th cap**: the pieces of the word of the tree state at the inputs of the
cap. -/
def capWindowPieces : (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → List (Fin V.pieces)
  | .comp m c, ℓ, n =>
      (capWindowPos (Expr.comp m c) ℓ n).filterMap fun p => (treeSel R.slotAct V.pieceOf m ℓ.2.1)[p]?
  | _, _, _ => []

end VerSlots

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The window states of the cap order at a member** (Section 15): before the `j`-th cap of a
natural cap system after a flat tree state read on every letter, at labels with the root `1` and the comp label before
the cap `1`, when the state before the cap is nonzero at some column of the cut `L_{e_i}` of the member `i`, there are
the member `k` reached at the gap of the cap, an uncut neutral state `B` on the pieces of the window and a positive
scalar `λ` such that the window operator at the cut `e_i` is `λ` times the action of the cut of `B` by `k`, and the cut
of `B` by `i` is read in the fibre at `i` as the reduced density on the window of the fibre state of the instance of
the cap tests after `j` caps. -/
def CapWindowStates (J : V.TreeIndexFn) (Kc : V.CapKeyTableP) (Fam : VerFamily V.toLetters) (i : Fam.ι) : Prop :=
  ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), Bend.IsFlatTreeState t →
    IsCapSystem c → R.CapsNatural laws c →
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
      R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
      (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart (Fam.F i).comp s) (j + 1)) →
      ∃ (k : Fam.ι)
        (hY : (V.capWindowPieces (Expr.comp (Bend.readAll t) c) ℓ j).map V.base =
          layerWinW (R.spineNode (Expr.comp (Bend.readAll t) c) (j + 1)).2)
        (B : R.OMap [] (R.jflat V.base (V.capWindowPieces (Expr.comp (Bend.readAll t) c) ℓ j))) (lam : L.K),
        V.capGapMember Fam i (Expr.comp (Bend.readAll t) c) ℓ j = some k ∧
        B ∈ V.neutral [] (V.capWindowPieces (Expr.comp (Bend.readAll t) c) ℓ j) ∧
        (∃ r : ℝ, 0 < r ∧ L.complexEmbedding lam = r) ∧
        R.spineWin laws (Fam.F i).comp (Expr.comp (Bend.readAll t) c) ℓ (j + 1) =
          lam • atUnit (R.regAlgebra laws) (ocast R hY hY
            (act laws V.pass (V.capWindowPieces (Expr.comp (Bend.readAll t) c) ℓ j) (ocut R (Fam.F k).comp B))) ∧
        (Fam.F i).omega [] (V.capWindowPieces (Expr.comp (Bend.readAll t) c) ℓ j) (cplx (ocut R (Fam.F i).comp B)) =
          siteOpCoords (Fam.par i) (V.capWindowPieces (Expr.comp (Bend.readAll t) c) ℓ j)
            (windowDensityC (S := (V.memberOf Fam i).pieceAlphabet) V.blockCoeff
              (V.capTestAt J Kc Fam i (Expr.comp (Bend.readAll t) c) ℓ j)
              (capWindowPos (Expr.comp (Bend.readAll t) c) ℓ j)
              (V.capWindowPieces (Expr.comp (Bend.readAll t) c) ℓ j))

end VerificationData

section Entry

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  {I : OddRecordInputs D period}

end Entry

end SymPlGH.Evaluation.Odd.Record
