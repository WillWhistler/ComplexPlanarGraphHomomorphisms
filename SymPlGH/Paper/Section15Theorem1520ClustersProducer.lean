module

public import SymPlGH.Paper.Section15Theorem1520ClustersEntry
public import SymPlGH.Paper.Section15Theorem1520FrameData
public import SymPlGH.Paper.Section15Theorem1520TreeMapsProgram

/-!
# The form of one entry for every tree map at every atom (Theorem 15.20)

At a corner `c` with the laws of a tree state (`CornerTreeLaws`), for a tree read at every position on a word of
pieces lying over the word of the tree, the word of pieces `U` selected by the reader slots of the readers at every
position, with the labels moved by `g⁻¹` (`VerShared.readAllPieces`), is fixed by its readers, and the density of the
tree at `e = α_g e'` has the form of one entry with the blocks of the marginal indices at `e'`
(`treeMapForm_of_laws`).

* `treeMapPieces`, `treeMapBlocks`, `treeMapTrace`: the word of pieces, the blocks of the marginal indices and the
  trace of the cut density at `e'` of a tree read at every position, with its labels moved by `g⁻¹`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)
open HullProduct

section TreeMap

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {S : VerShared R laws} {c : R.Reg → L.K} {Ch : W.LocalCharts (cutReaders R c S.reader)}
  {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
  {ρ : ∀ k : W.Atom, W.AtomReading Ch.ty S.spin S.parity k} {bound : ℕ}

variable (S) in
/-- **The word of pieces of a tree read at every position**, at the reader slots of its labels moved by `g⁻¹`. -/
def treeMapPieces (sel : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces) (g : R.Perms)
    {w : List (Fin R.letters)} (t₀ : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount (Bend.readAll t₀)) :
    List (Fin S.pieces) :=
  S.readAllPieces sel t₀ (VerificationInput.movedLabels g⁻¹ (Bend.readAll t₀) ℓ)

variable (W Ch ρ) in
/-- **The blocks of the marginal indices at `e'`** of a tree read at every position on a word of pieces over its
word, with its labels moved by `g⁻¹`. -/
def treeMapBlocks (proj : R.LetterProjections S.base) (pass : R.Passages S.base) (b₀ : Fin S.blockCount)
    (e' : W.Atom) (g : R.Perms) (U : List (Fin S.pieces)) {w : List (Fin R.letters)} (hU : U.map S.base = w)
    (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t) (ps : List (List ℕ)) :
    List (Fin S.blockCount × List ℕ) :=
  W.hullClusterBlocks Ch ρ proj pass b₀ e' U (ocast R rfl hU.symm (movedTerm laws g t ℓ)) ps

variable (laws S c) in
/-- **The trace of the cut density at `e'`** of a tree on a word of pieces over its word, with its labels moved by
`g⁻¹`. -/
def treeMapTrace (e' : W.Atom) (g : R.Perms) (U : List (Fin S.pieces)) {w : List (Fin R.letters)}
    (hU : U.map S.base = w) (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t) : L.K :=
  densTrace laws (cutReaders R c S.reader) e' U (ocast R rfl hU.symm (movedTerm laws g t ℓ))

/-- The moved term of a cast state is the cast of the moved term. -/
theorem movedTerm_castExpr (g : R.Perms) {w w' : List (Fin R.letters)} (h : w = w') (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Bend.castExpr rfl h t)) :
    ∃ ℓ₀ : Expr.Labels R.Perms R.readerCount t,
      movedTerm laws g (Bend.castExpr rfl h t) ℓ = ocast R rfl h (movedTerm laws g t ℓ₀) ∧
      Record.termOf R laws (Bend.castExpr rfl h t) ℓ = ocast R rfl h (Record.termOf R laws t ℓ₀) := by
  subst h
  exact ⟨ℓ, rfl, rfl⟩

/-- **The form of one entry of a tree read at every position at a cut** (Theorem 15.20): at a corner `c` with the
laws of a tree state and a table `T` with the blocks of the shared data, for a tree `t₀` whose reading at every position
factors through the hull of every nonempty group of a built family of groups of at most `bound` positions at every
labelling, the word of pieces `U` at the reader slots with the labels moved by `g⁻¹` lies over the word of the tree, its
twisted readers fix the term, and at `e = α_g e'` the density has the form of one entry with the blocks of the marginal
indices at `e'`, with the printed zero test and scalar of the trace of the cut density at `e'`. -/
theorem treeMapForm_of_laws (proj : R.LetterProjections S.base) (pass : R.Passages S.base)
    (T : W.StoredTable CL X Ch S.spin (fun _ => S.parity) ρ bound fun k => R.prod k.1 c = k.1)
    (ι : Fin T.fitCount ≃ Fin S.blockCount)
    (hsites : ∀ b, S.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, S.blockCoeff (ι b) = T.fitCoeff b)
    (hL : CornerTreeLaws W S c Ch CL X) (hρ : ∀ k, R.prod k.1 c = k.1 → (ρ k).Laws)
    (hsplit : W.Split) (e' : W.Atom) (he' : R.prod e'.1 c = e'.1) (b₀ : Fin S.blockCount) (g : R.Perms)
    (hz : Matrix.trace (R.leftMul (R.slotAction g *ᵥ e'.1)) ≠ 0)
    (sel : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces)
    (hsel : ∀ a ∈ Set.range S.base, ∀ i, (S.slotOf (sel a (some i)) : ℕ) = i.val)
    {w : List (Fin R.letters)} (hbase : ∀ a ∈ w, ∀ o, S.base (sel a o) = a) (t₀ : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Bend.readAll t₀)) (ps : List (List ℕ)) (hBps : Built w.length ps)
    (hps : ∀ ℓ' : Expr.Labels R.Perms R.readerCount (Bend.readAll t₀), ∀ q ∈ ps, q ≠ [] →
      HullFactAny laws (Bend.readAll t₀) ℓ' (lo q) (len q))
    (hbd : ∀ q ∈ ps, q.length ≤ bound) (U : List (Fin S.pieces)) (hUeq : U = treeMapPieces S sel g t₀ ℓ)
    (hU : U.map S.base = w) :
    ocomp laws (readerWord laws (S.slotTwist g).reader U)
        (ocast R rfl hU.symm (Record.termOf R laws (Bend.readAll t₀) ℓ)) =
      ocast R rfl hU.symm (Record.termOf R laws (Bend.readAll t₀) ℓ) ∧
    FormAt S (cutCornerAt W S Ch hL.hC hL.hRd hL.hc hL.hci hL.hcs hL.hpass hL.hreach).Ch (ρ e') g
      (R.slotAction g *ᵥ e'.1) U
      (cutStateDensity laws (S.slotTwist g) (R.slotAction g *ᵥ e'.1) U
        (ocast R rfl hU.symm (Record.termOf R laws (Bend.readAll t₀) ℓ)))
      (treeMapBlocks W Ch ρ proj pass b₀ e' g U hU (Bend.readAll t₀) ℓ ps)
      (fun k => ∃ b, T.member b = e' ∧ S.blockCoeff k = T.coeff b) ∧
    PrintedScalar S (cutCornerAt W S Ch hL.hC hL.hRd hL.hc hL.hci hL.hcs hL.hpass hL.hreach).Ch (ρ e') g
      (R.slotAction g *ᵥ e'.1) U
      (cutStateDensity laws (S.slotTwist g) (R.slotAction g *ᵥ e'.1) U
        (ocast R rfl hU.symm (Record.termOf R laws (Bend.readAll t₀) ℓ)))
      (treeMapBlocks W Ch ρ proj pass b₀ e' g U hU (Bend.readAll t₀) ℓ ps)
      ((Overlap.Doubling.zeroFlag L).run (treeMapTrace laws S c e' g U hU (Bend.readAll t₀) ℓ))
      (treeMapTrace laws S c e' g U hU (Bend.readAll t₀) ℓ *
        (Matrix.trace (R.leftMul (R.slotAction g *ᵥ e'.1)))⁻¹) := by
  have hfixU : ocomp laws (readerWord laws S.reader U) (ocast R rfl hU.symm (movedTerm laws g (Bend.readAll t₀) ℓ)) =
      ocast R rfl hU.symm (movedTerm laws g (Bend.readAll t₀) ℓ) := by
    subst hUeq
    exact S.readerWord_readAllPieces sel hsel hbase t₀ (VerificationInput.movedLabels g⁻¹ (Bend.readAll t₀) ℓ)
  have hBU : Built U.length ps := by
    have hl : U.length = w.length := by rw [← List.length_map S.base, hU]
    rw [hl]
    exact hBps
  clear hUeq
  revert hU hfixU
  generalize Bend.readAll t₀ = t at ℓ hps ⊢
  intro hU hfixU
  subst hU
  simp only [ocast_rfl] at hfixU ⊢
  have h := formAt_hulls proj pass T ι hsites hcoeff hL.hA hL.hW hL.hC hL.hRd hL.hc hL.hci hL.hcs hL.hpass hL.snake
    hL.hb hL.hlsupp hL.hmul hL.htrp hL.hTS hρ (fun L' _ _ hk hk' => hL.hFa L' hk hk') hL.hneu hL.hreach hsplit e' he'
    he' b₀ g U t ℓ ps hBU (fun q hq hne => hps _ q hq hne) hbd hfixU hz
  exact h

end TreeMap

section Clusters

variable {n : ℕ} {S : CouponSignature n} {N : ℕ}

/-- **The clusters of a tree of nodes of at most `N` letters have at most `N` positions.** -/
theorem PrintedTree.length_le_of_mem_clusters : ∀ {w : List (Fin n)} (t : PrintedTree S N w),
    ∀ q ∈ t.clusters, q.length ≤ N
  | _, .node (w := w) e hw, q, hq => by
    simp only [PrintedTree.clusters, List.mem_singleton] at hq
    subst hq
    simpa using hw
  | _, .insert (w := w) s e hw, q, hq => by
    simp only [PrintedTree.clusters, List.mem_append, List.mem_map, List.mem_singleton] at hq
    rcases hq with ⟨q₀, hq₀, rfl⟩ | rfl
    · simpa using s.length_le_of_mem_clusters q₀ hq₀
    · simpa using hw
  | _, .read s, q, hq => s.length_le_of_mem_clusters q hq
  | _, .juxtapose s s', q, hq => by
    simp only [PrintedTree.clusters, List.mem_append, List.mem_map] at hq
    rcases hq with hq | ⟨q₀, hq₀, rfl⟩
    · exact s.length_le_of_mem_clusters q hq
    · simpa using s'.length_le_of_mem_clusters q₀ hq₀

end Clusters

section Route

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

set_option hygiene false in
local notation "RW" => (I.datum.adjoinWire A.W)

set_option hygiene false in
local notation "lawsW" => (adjoinWire_laws I.laws A.hW)

set_option hygiene false in
local notation "LW" => (WireCell.lifts A.C)

variable {I : OddRecordInputs D period} {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a}

/-- **The image of a tree map, as a tree read at every position**, in the datum with the wire adjoined. -/
abbrev treeMapImage (A : EntryRouteClassInputs I hatoms) {N : ℕ} {word : List (Fin I.datum.letters)}
    (u : PrintedTreeMap I.datum N word) : Expr (RW).signature [] (word.map wemb) :=
  (u.tree.wembTree A.W).toExpr

/-- The image of the map of a tree map is the image of its tree read at every position. -/
theorem wembExpr_treeExpr_eq (A : EntryRouteClassInputs I hatoms) {N : ℕ} {word : List (Fin I.datum.letters)}
    (u : PrintedTreeMap I.datum N word) : wembExpr A.W u.treeExpr = Bend.readAll (treeMapImage A u) := by
  rw [treeMapImage, PrintedTree.toExpr_wembTree, PrintedTreeMap.treeExpr, wembExpr_readAll]

/-- **The labels of the image of a tree map**, on the image of its tree read at every position. -/
def treeMapImageLabels (A : EntryRouteClassInputs I hatoms) {N : ℕ} {word : List (Fin I.datum.letters)}
    (u : PrintedTreeMap I.datum N word) :
    Expr.Labels (RW).Perms (RW).readerCount (Bend.readAll (treeMapImage A u)) :=
  cast (congrArg (Expr.Labels (RW).Perms (RW).readerCount) (wembExpr_treeExpr_eq A u))
    (wembLabels A.W u.treeExpr u.labels)

/-- The term of the image of a tree map at the carried labels is the term of its image. -/
theorem termOf_treeMapImage (A : EntryRouteClassInputs I hatoms) {N : ℕ} {word : List (Fin I.datum.letters)}
    (u : PrintedTreeMap I.datum N word) :
    Record.termOf RW lawsW (Bend.readAll (treeMapImage A u)) (treeMapImageLabels A u) =
      Record.termOf RW lawsW (wembExpr A.W u.treeExpr) (wembLabels A.W u.treeExpr u.labels) := by
  have key : ∀ {E E' : Expr (RW).signature [] (word.map wemb)} (h : E = E')
      (m : Expr.Labels (RW).Perms (RW).readerCount E),
      Record.termOf RW lawsW E' (cast (congrArg (Expr.Labels (RW).Perms (RW).readerCount) h) m) =
        Record.termOf RW lawsW E m := by
    intro E E' h m
    subst h
    rfl
  exact key (wembExpr_treeExpr_eq A u) _

/-- **The printer of the tree maps at the data of an atom** (Theorem 15.20, Step 7): a program printing, from the
printer input of every tree map of nodes of at most `N` letters into the string of an input, its word of pieces, the
blocks of the marginal indices at `e'` and the zero test and scalar of the trace of its cut density at `e'`. -/
def TreeMapPrinter (A : EntryRouteClassInputs I hatoms) {N : ℕ} (Pin : PrintInterface I.datum N) (dict : Pin.Dict)
    (S : VerShared RW lawsW) (c : (RW).Reg → I.L.K) (Ch : (LW).LocalCharts (cutReaders RW c S.reader))
    (ρ : ∀ k : (LW).Atom, (LW).AtomReading Ch.ty S.spin S.parity k) (proj : (RW).LetterProjections S.base)
    (pass : (RW).Passages S.base) (b₀ : Fin S.blockCount) (e' : (LW).Atom) (g : (RW).Perms)
    (sel : (a : Fin (RW).letters) → Option (Fin ((RW).readerCount a)) → Fin S.pieces)
    (hbase : ∀ b o, S.base (sel (wemb b) o) = wemb b)
    (tp : Program (List ExprToken × List I.L.K)
      ((List (Fin S.pieceAlphabet.types) × List (Fin S.blockCount × List ℕ)) × (Bool × I.L.K))
      (prodBitEncoding tokensBits (listBitEncoding (fieldBits I.L)))
      (prodBitEncoding (prodBitEncoding (listBitEncoding (finBitEncoding S.pieceAlphabet.types))
        (listBitEncoding (prodBitEncoding (finBitEncoding S.blockCount) (listBitEncoding natBitEncoding))))
        (prodBitEncoding boolBitEncoding (fieldBits I.L)))) : Prop :=
  ∀ (word : List (Fin I.datum.letters)) (u : PrintedTreeMap I.datum N word),
    tp.run (Pin.input dict u) =
      ((treeMapPieces S sel g (treeMapImage A u) (treeMapImageLabels A u),
        treeMapBlocks (LW) Ch ρ proj pass b₀ e' g (treeMapPieces S sel g (treeMapImage A u) (treeMapImageLabels A u))
          (S.readAllPieces_map sel (fun a ha o => by
            obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
            exact hbase b o) _ _) (Bend.readAll (treeMapImage A u)) (treeMapImageLabels A u)
          (u.tree.clusters.filter fun ps => decide (0 < ps.length))),
       ((Overlap.Doubling.zeroFlag I.L).run (treeMapTrace lawsW S c e' g
          (treeMapPieces S sel g (treeMapImage A u) (treeMapImageLabels A u))
          (S.readAllPieces_map sel (fun a ha o => by
            obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
            exact hbase b o) _ _) (Bend.readAll (treeMapImage A u)) (treeMapImageLabels A u)),
        treeMapTrace lawsW S c e' g (treeMapPieces S sel g (treeMapImage A u) (treeMapImageLabels A u))
          (S.readAllPieces_map sel (fun a ha o => by
            obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
            exact hbase b o) _ _) (Bend.readAll (treeMapImage A u)) (treeMapImageLabels A u) *
          (Matrix.trace ((RW).leftMul ((RW).slotAction g *ᵥ e'.1)))⁻¹))

end Route

section Producer

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

set_option hygiene false in
local notation "RW" => (I.datum.adjoinWire A.W)

set_option hygiene false in
local notation "lawsW" => (adjoinWire_laws I.laws A.hW)

set_option hygiene false in
local notation "LW" => (WireCell.lifts A.C)

variable {I : OddRecordInputs D period} {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a}

/-- **The laws of a tree state at every class corner** of the inputs of the route, for the shared data of the slot
pieces with the fitted blocks of every table at the bound `N` over the readings of the corner. -/
def EntryRouteClassInputs.TreeLawsAt (A : EntryRouteClassInputs I hatoms) (c₀ : (RW).Reg → I.L.K)
    (hc₀ : ((LW).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RW).reading i * c₀ i = 1) (N : ℕ) : Prop :=
  ∀ (c : (RW).Reg → I.L.K) (hcls : A.cls c₀ c) (par : Fin I.datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ e : (LW).Atom, (LW).AtomReading (A.corner c₀ hc₀ hζ c hcls).Ch.ty
      ((LW).dim ∘ (A.corner c₀ hc₀ hζ c hcls).Ch.ty) par e)
    (hρT : ∀ e : (LW).Atom, (RW).prod e.1 c = e.1 → (ρT e).Laws)
    (T : (LW).StoredTable (A.corner c₀ hc₀ hζ c hcls).CL (A.corner c₀ hc₀ hζ c hcls).X
      (A.corner c₀ hc₀ hζ c hcls).Ch ((LW).dim ∘ (A.corner c₀ hc₀ hζ c hcls).Ch.ty) (fun _ => par) ρT N
      fun e => (RW).prod e.1 c = e.1),
    CornerTreeLaws (LW) (wireTableShared I A.W A.hW (WireCell.lifts_laws A.hC) par hρT T) c
      (A.corner c₀ hc₀ hζ c hcls).Ch (A.corner c₀ hc₀ hζ c hcls).CL (A.corner c₀ hc₀ hζ c hcls).X

/-- **The printers of the tree maps at every class corner** (Theorem 15.20, Step 7): at every class corner, readings,
table at the bound `N`, default block, atom `e'` below the corner and slot twist `g`, a program printing the word of
pieces, the blocks of the marginal indices and the zero test and scalar of every tree map from its printer input. -/
def EntryRouteClassInputs.TreePrintersAt (A : EntryRouteClassInputs I hatoms) (c₀ : (RW).Reg → I.L.K)
    (hc₀ : ((LW).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RW).reading i * c₀ i = 1) (N : ℕ) (Pin : PrintInterface I.datum N) (dict : Pin.Dict) : Prop :=
  ∀ (c : (RW).Reg → I.L.K) (hcls : A.cls c₀ c) (par : Fin I.datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ e : (LW).Atom, (LW).AtomReading (A.corner c₀ hc₀ hζ c hcls).Ch.ty
      ((LW).dim ∘ (A.corner c₀ hc₀ hζ c hcls).Ch.ty) par e)
    (hρT : ∀ e : (LW).Atom, (RW).prod e.1 c = e.1 → (ρT e).Laws)
    (T : (LW).StoredTable (A.corner c₀ hc₀ hζ c hcls).CL (A.corner c₀ hc₀ hζ c hcls).X
      (A.corner c₀ hc₀ hζ c hcls).Ch ((LW).dim ∘ (A.corner c₀ hc₀ hζ c hcls).Ch.ty) (fun _ => par) ρT N
      fun e => (RW).prod e.1 c = e.1)
    (b₀ : Fin T.fitCount) (e' : (LW).Atom) (_he' : (RW).prod e'.1 c = e'.1) (g : (RW).Perms),
    CornerTreeLaws (LW) (wireTableShared I A.W A.hW (WireCell.lifts_laws A.hC) par hρT T) c
      (A.corner c₀ hc₀ hζ c hcls).Ch (A.corner c₀ hc₀ hζ c hcls).CL (A.corner c₀ hc₀ hζ c hcls).X →
    ∃ tp, TreeMapPrinter A Pin dict (wireTableShared I A.W A.hW (WireCell.lifts_laws A.hC) par hρT T) c
      (A.corner c₀ hc₀ hζ c hcls).Ch ρT (fun _ => 0) (fun _ _ => 0) b₀ e' g
      (wirePieceAt A.W (I.datum.slotPieceAt A.b₀ none))
      (fun b o => base_wirePieceAt_wemb A.W lawsW _ (fun a => (WireCell.lifts_laws A.hC).dim_pos _) par _ _ _ _ b o)
      tp

set_option maxHeartbeats 4000000 in
/-- **The form of one entry for every tree map at every atom** (Theorem 15.20, Steps 1–7), from the laws of a tree
state and the printers of the tree maps at the class corners: at every atom `e = α_g e'`, `e'` below a class corner
`c`, the shared data of the slot pieces with the fitted blocks of a table at the bound `N`, the corner of the readers
cut by `c`, the reading of `e'` and the printer of the corner give, for every tree map of nodes of at most `N` letters
into the string of an input, the word of pieces selected by its readers, the form of one entry with the blocks of the
marginal indices at its nonempty clusters, the printed zero test and scalar, and at a cut under `h` the reading of
`u^* u` and the zero test of `u` cut by the root. -/
theorem EntryRouteClassInputs.formAtEveryPrintedTreeMap_of_laws (A : EntryRouteClassInputs I hatoms)
    {c₀ : (RW).Reg → I.L.K} (hc₀ : ((LW).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RW).reading i * c₀ i = 1) (hRS : I.datum.RootScalarAt I.laws) (N : ℕ) (Pin : PrintInterface I.datum N)
    (hL : EntryRouteClassInputs.TreeLawsAt A c₀ hc₀ hζ N)
    (hP : ∀ dict, Pin.Covers dict → EntryRouteClassInputs.TreePrintersAt A c₀ hc₀ hζ N Pin dict) :
    EntryRouteClassInputs.FormAtEveryPrintedTreeMap A c₀ N Pin := by
  classical
  have hWl := WireCell.lifts_laws A.hC
  obtain ⟨dict, hdict⟩ := Pin.exists_covers
  choose g e' he'c he'r hee using fun e => EntryRouteClassInputs.exists_slot_cut A hc₀ hζ e
  choose cc hcls he'cc using fun e => A.cls_cover c₀ hc₀ hζ (e' e) (he'c e) 1 (by
    rw [inv_one, (lawsW).slotAction_one, Matrix.one_mulVec]
    exact he'r e)
  let K := fun e => A.corner c₀ hc₀ hζ (cc e) (hcls e)
  let CD := fun e => (A.nonempty_cornerData hc₀ hζ (hcls e)).some
  have hTex := fun e => exists_storedTable (K e).hcl (K e).top (K e).finite (K e).hX hWl
    (fun k : (LW).Atom => (RW).prod k.1 (cc e) = k.1) (CD e).hρT N
  let T := fun e => (hTex e).some
  have : Finite (LW).Atom := (LW).finite_atom
  refine ⟨dict, hdict, Σ e : (LW).Atom, Fin (T e).count, inferInstance, fun j => (T j.1).coeff j.2, fun j => ?_,
    fun e => ?_⟩
  · obtain ⟨e, b⟩ := j
    have H := op_normProj hWl ((CD e).hρT _ ((T e).member_mem b)) ((T e).state_normProj b)
    refine ⟨I.datum.slotPieces, (LW).dim ∘ (K e).Ch.ty, (CD e).par, (T e).sites b, ?_, ?_, (T e).coeff_off b⟩
    · have hcol : (fun s : WordIdx ((LW).dim ∘ (K e).Ch.ty) ((T e).sites b) => (T e).coeff b (wordIdxNats s)) =
          (LW).storedCol (K e).Ch ((CD e).ρT ((T e).member b)) ((T e).sites b) ((T e).state b) :=
        funext ((T e).coeff_eq b)
      show Spinor.Homogeneous (CD e).par
        (fun s : WordIdx ((LW).dim ∘ (K e).Ch.ty) ((T e).sites b) => (T e).coeff b (wordIdxNats s))
      rw [hcol]
      exact H.2.1
    · show ∑ s : WordIdx ((LW).dim ∘ (K e).Ch.ty) ((T e).sites b),
        star ((T e).coeff b (wordIdxNats s)) * (T e).coeff b (wordIdxNats s) = 1
      simp only [(T e).coeff_eq b]
      exact H.2.2
  -- the data at the atom
  set S := wireTableShared I A.W A.hW hWl (CD e).par (CD e).hρT (T e) with hSdef
  have hLe : CornerTreeLaws (LW) S (cc e) (K e).Ch (K e).CL (K e).X :=
    hL (cc e) (hcls e) (CD e).par (CD e).ρT (CD e).hρT (T e)
  let b₀ : Fin (T e).fitCount := Fin.natAdd (T e).count ⟨0, Fintype.card_pos_iff.mpr ⟨⟨0, Fin.elim0⟩⟩⟩
  obtain ⟨tp, htp⟩ := hP dict hdict (cc e) (hcls e) (CD e).par (CD e).ρT (CD e).hρT (T e) b₀ (e' e) (he'cc e) (g e)
    hLe
  have hz : Matrix.trace ((RW).leftMul ((RW).slotAction (g e) *ᵥ (e' e).1)) ≠ 0 := by
    rw [← hee e]
    exact trace_leftMul_ne_zero lawsW e.2.2.2.1 e.2.2.1 e.2.2.2.2.1
  have hsplit : (LW).Split := (LW).split hWl fun a h => (wire_atom_split I A.W A.hW hatoms a h).1
  refine ⟨g e, e' e, S, cutCornerAt (LW) S (K e).Ch hLe.hC hLe.hRd hLe.hc hLe.hci hLe.hcs hLe.hpass hLe.hreach,
    he'cc e, (CD e).ρT (e' e), tp, hee e, he'c e, (CD e).hρT _ (he'cc e), fun x₀ _ u => ?_⟩
  set sel := wirePieceAt A.W (I.datum.slotPieceAt A.b₀ none) with hseldef
  have hbase' : ∀ b o, S.base (sel (wemb b) o) = wemb b := fun b o =>
    base_wirePieceAt_wemb A.W lawsW _ (fun a => hWl.dim_pos _) (CD e).par _ _ _ _ b o
  have hbase : ∀ a ∈ x₀.word.map wemb, ∀ o, S.base (sel a o) = a := fun a ha o => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact hbase' b o
  have hsel : ∀ a ∈ Set.range S.base, ∀ i, (S.slotOf (sel a (some i)) : ℕ) = i.val :=
    slotOf_wirePieceAt A.W lawsW _ (fun a => hWl.dim_pos _) (CD e).par _ _ _ _
  set ps := u.tree.clusters.filter fun pos => decide (0 < pos.length) with hpsdef
  have hBps : HullProduct.Built (x₀.word.map wemb).length ps := by
    rw [List.length_map]
    exact u.tree.built_filter
  have hps : ∀ ℓ' : Expr.Labels (RW).Perms (RW).readerCount (Bend.readAll (treeMapImage A u)), ∀ q ∈ ps, q ≠ [] →
      HullFactAny lawsW (Bend.readAll (treeMapImage A u)) ℓ' (lo q) (len q) := fun ℓ' q hq hne =>
    printedTree_hullFactAny_readAll (laws := lawsW) (u.tree.wembTree A.W) ℓ' q
      (by rw [PrintedTree.clusters_wembTree]; exact (List.mem_filter.mp hq).1) hne
  have hbd : ∀ q ∈ ps, q.length ≤ N := fun q hq => u.tree.length_le_of_mem_clusters q (List.mem_filter.mp hq).1
  set U := treeMapPieces S sel (g e) (treeMapImage A u) (treeMapImageLabels A u) with hUdef
  have hU : U.map S.base = x₀.word.map wemb := S.readAllPieces_map sel hbase _ _
  obtain ⟨hfixT, hF, hPS⟩ := treeMapForm_of_laws (fun _ => 0) (fun _ _ => 0) (T e) (Equiv.refl _) (fun _ => rfl)
    (fun _ => rfl) hLe (CD e).hρT hsplit (e' e) (he'cc e) b₀ (g e) hz sel hsel hbase (treeMapImage A u)
    (treeMapImageLabels A u) ps hBps hps hbd U rfl hU
  rw [termOf_treeMapImage] at hfixT hF hPS
  rw [hee e]
  -- the root clauses
  obtain ⟨htw, hRT, -⟩ := ocast_state_facts lawsW hU.symm _
    (twisted_termOf (R := RW) (laws := lawsW) (wembExpr A.W u.treeExpr) (wembLabels A.W u.treeExpr u.labels))
    (RootTermR.term (laws := lawsW) (wembExpr A.W u.treeExpr) (wembLabels A.W u.treeExpr u.labels))
  have htop : (RW).topLabel (wembExpr A.W u.treeExpr) (wembLabels A.W u.treeExpr u.labels) = 1 :=
    (topLabel_wembExpr A.W u.treeExpr u.labels).trans u.top
  rw [htop] at htw
  have hroot := rootScalar_wire_expr A.W I.laws A.hW hRS u.treeExpr u.labels hU.symm
  have hea : (RW).IsCentral ((RW).slotAction (g e) *ᵥ (e' e).1) ∧
      (RW).prod ((RW).slotAction (g e) *ᵥ (e' e).1) ((RW).slotAction (g e) *ᵥ (e' e).1) =
        (RW).slotAction (g e) *ᵥ (e' e).1 ∧
      (RW).star ((RW).slotAction (g e) *ᵥ (e' e).1) = (RW).slotAction (g e) *ᵥ (e' e).1 := by
    rw [← hee e]
    exact ⟨e.2.1.1, e.2.2.2.1, e.2.2.1⟩
  refine ⟨U, hU, _, _, _, hfixT, hF.mono_listed (fun k hk => ⟨⟨e, hk.choose⟩, hk.choose_spec.2.symm⟩), ?_, hPS, fun he => ?_,
    fun he => ?_, htp x₀.word u⟩
  · simp only [treeMapBlocks, RecordDatum.WholeLifts.hullClusterBlocks, List.map_map]
    exact List.map_id'' (fun _ => rfl) ps
  · have htr := trace_cutStateDensity_eq_reading lawsW (S.slotTwist (g e)) hea.1 hea.2.1 hea.2.2 U _ hfixT htw hRT
      hroot (by rw [inv_one, (lawsW).slotAction_one, Matrix.one_mulVec]; exact he)
    exact mul_right_cancel₀ hz (hPS.2.2.1.symm.trans htr)
  · have htr := trace_cutStateDensity_eq_reading lawsW (S.slotTwist (g e)) hea.1 hea.2.1 hea.2.2 U _ hfixT htw hRT
      hroot (by rw [inv_one, (lawsW).slotAction_one, Matrix.one_mulVec]; exact he)
    have hs := mul_right_cancel₀ hz (hPS.2.2.1.symm.trans htr)
    refine (hPS.1.trans hPS.2.1.symm).trans ?_
    rw [hs]
    exact (mul_cutMat_root_eq_zero_iff lawsW hRT.rightLin hroot).symm

end Producer

end SymPlGH.Paper.EntryForm
