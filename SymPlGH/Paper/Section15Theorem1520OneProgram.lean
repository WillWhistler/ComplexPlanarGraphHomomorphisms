module

public import SymPlGH.Paper.Section15EntryFormEveryPrintedCut
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Constant

/-!
# Theorem 15.20: one program for all cuts, and the map `c(z)`

Theorem 15.20 reads every nonzero tree map `u` into the string `T`, `u = c(z)` included, at every cut `e` under `h`,
and a polynomial-time procedure prints from the tree of `u` the zero test, the number `ρ(u^* u)` and, for each cut
under `h` and each cluster, the index of its vector in the list.

* `FormAt.mono_listed`: the form of one entry with a weaker membership predicate;
* `cutCostateDensity_eq_zero_of_root`: the cap density cut by `z ≤ h` vanishes with the selected cup state cut by `h`;
* `listIdx`, `IndexedBlocks`, `indexedBlocks_listIdx`: the index in the list of the vector of each block;
* `relabelBlocks`, `programsOnInput`: the programs relabelling the blocks and running finitely many programs on one input;
* `EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram`, `EntryRouteClassInputs.entryForm_everyPrintedCutOneProgram`:
  Theorem 15.20 with one program for all cuts, for the tree maps and for the maps `c(z)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open SymPlGH.Paper.Section15Steps (LiftTests IsPrintedCut exists_atom_le_printedCut)

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **The form of one entry with a weaker membership predicate.** -/
theorem FormAt.mono_listed {S : VerShared R laws} {rd : R.PieceReaders S.base} {Ch : W.LocalCharts rd}
    {e' : W.Atom} {ρ : W.AtomReading Ch.ty S.spin S.parity e'} {g : R.Perms} {z : R.Reg → L.K}
    {U : List (Fin S.pieces)} {D : R.OMap (U.map S.base) (U.map S.base)} {bl : List (Fin S.blockCount × List ℕ)}
    {P Q : Fin S.blockCount → Prop} (hPQ : ∀ k, P k → Q k) (h : FormAt S Ch ρ g z U D bl P) :
    FormAt S Ch ρ g z U D bl Q := by
  obtain ⟨hs, μ, h0, hch, hrest⟩ := h
  exact ⟨hs, μ, h0, hch, fun hD => by
    obtain ⟨hall, hn, hc⟩ := hrest hD
    exact ⟨fun kp hkp => ⟨hPQ _ (hall kp hkp).1, (hall kp hkp).2⟩, hn, hc⟩⟩

variable (laws) in
/-- **The density of a costate cut by `z` under the root vanishes with the selected cup state cut by the root**:
for `u = Θ_U c^*` twisted by the unit, `u L_h = 0` gives `P_U (z c^* c) P_U = 0`. -/
theorem cutCostateDensity_eq_zero_of_root (V : VerShared R laws) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hzz : R.prod z z = z) (hzr : R.prod z R.root = z) (U : List (Fin V.pieces)) (c : R.OMap (U.map V.base) [])
    (htw : R.Twisted laws 1 (atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws V.reader U) (oadj laws c))))
    (h0 : atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws V.reader U) (oadj laws c)) * R.cutMat R.root = 0) :
    cutCostateDensity laws V z U c = 0 := by
  have hLL : R.LeftLinear (cutCostateDensity laws V z U c) :=
    leftLinear_ocomp_of_left laws (leftLinear_ocut_central laws hz (leftLinear_readerWord (laws := laws) V.reader U)) _
  refine eq_zero_of_atUnit (laws := laws) hLL ?_
  have hrb : ∀ a, R.OBimod laws (V.reader a) := V.obimod_reader
  have hΘb := obimod_readerWord_of laws hrb U
  set Θ := atUnit (R.regAlgebra laws) (readerWord laws V.reader U) with hΘ
  set Z := (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K))
    with hZ
  have hZΘ : Z * Θ = Θ * Z := by
    have h := hΘb.2.1 z
    rw [R.leftMulR_eq laws] at h
    exact h
  have hZZ : Z * Z = Z := by
    rw [hZ, ← Matrix.mul_kronecker_mul, Matrix.mul_one, leftMul_mul_leftMul laws, hzz]
  have hu : atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws V.reader U) (oadj laws c)) =
      Θ * R.adj (atUnit (R.regAlgebra laws) c) := by
    rw [atUnit_ocomp, atUnit_oadj]
  have hET : Z * atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws V.reader U) (oadj laws c)) =
      atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws V.reader U) (oadj laws c)) * R.cutMat z := by
    have h := htw z
    rw [R.leftMulR_eq laws, R.leftMulR_eq laws, laws.slotAction_one, Matrix.one_mulVec] at h
    rw [← h]
    congr 1
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    simp [RecordDatum.cutMat, Matrix.kroneckerMap_apply]
  have hrz : R.prod R.root z = z := by rw [← prod_comm_of_central hz R.root, hzr]
  have hE0 : Z * atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws V.reader U) (oadj laws c)) = 0 := by
    rw [hET, ← hrz, ← cutMat_mul laws, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
  have hkey : (Z * Θ) * (Z * R.adj (atUnit (R.regAlgebra laws) c)) = 0 := by
    calc (Z * Θ) * (Z * R.adj (atUnit (R.regAlgebra laws) c))
        = Z * ((Θ * Z) * R.adj (atUnit (R.regAlgebra laws) c)) := by
          simp only [Matrix.mul_assoc]
      _ = Z * ((Z * Θ) * R.adj (atUnit (R.regAlgebra laws) c)) := by rw [hZΘ]
      _ = (Z * Z) * (Θ * R.adj (atUnit (R.regAlgebra laws) c)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hZZ, ← hu, hE0]
  unfold cutCostateDensity pieceProj
  simp only [atUnit_ocomp, atUnit_ocut]
  rw [← hΘ, ← hZ, atUnit_oadj laws c]
  calc (Z * Θ) * ((Z * (R.adj (atUnit (R.regAlgebra laws) c) * atUnit (R.regAlgebra laws) c)) * (Z * Θ))
      = ((Z * Θ) * (Z * R.adj (atUnit (R.regAlgebra laws) c))) * (atUnit (R.regAlgebra laws) c * (Z * Θ)) := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hkey, Matrix.zero_mul]

/-- **The form of one entry and the printed scalar carried from an atom to a cut**: from the form and the printed
scalar of the density `DA` at `a`, when `DA` and `DE` vanish together, the trace of `DE` is `s` times the trace of `E`
and the two are read alike in the chart, `DE` has the form and the printed scalar at `E`. -/
theorem formAt_printedScalar_carried {S : VerShared R laws} {rd : R.PieceReaders S.base} {Ch : W.LocalCharts rd}
    {e' : W.Atom} {ρ : W.AtomReading Ch.ty S.spin S.parity e'} {g : R.Perms} {a E : R.Reg → L.K}
    {U : List (Fin S.pieces)} {DA DE : R.OMap (U.map S.base) (U.map S.base)} {bl : List (Fin S.blockCount × List ℕ)}
    {b : Bool} {s : L.K} {P Q : Fin S.blockCount → Prop} (hPQ : ∀ k, P k → Q k) (hF : FormAt S Ch ρ g a U DA bl P)
    (hP : PrintedScalar S Ch ρ g a U DA bl b s) (hzero : DA = 0 ↔ DE = 0)
    (htr : Matrix.trace (atUnit (R.regAlgebra laws) DE) = s * Matrix.trace (R.leftMul E))
    (hch : chartAt Ch ρ g U DA = chartAt Ch ρ g U DE) :
    FormAt S Ch ρ g E U DE bl Q ∧ PrintedScalar S Ch ρ g E U DE bl b s := by
  obtain ⟨hb, hs0, -, hchP⟩ := hP
  refine ⟨?_, ⟨hb.trans hzero, hs0.trans hzero, htr, hch.symm.trans hchP⟩⟩
  obtain ⟨hsites, μ, -, -, hrest⟩ := hF
  refine ⟨hsites, L.complexEmbedding s, fun h0 => hzero.1 (hs0.1 ((map_eq_zero _).1 h0)), hch.symm.trans hchP,
    fun hD => ?_⟩
  obtain ⟨hallb, hn, -⟩ := hrest fun h0 => hD (hzero.1 h0)
  exact ⟨fun kp hkp => ⟨hPQ _ (hallb kp hkp).1, (hallb kp hkp).2⟩, hn, s, rfl, htr⟩

variable (laws) in
/-- The density of the zero costate is zero. -/
theorem cutCostateDensity_zero (V : VerShared R laws) (z : R.Reg → L.K) (U : List (Fin V.pieces)) :
    cutCostateDensity laws V z U 0 = 0 := by
  unfold cutCostateDensity
  rw [oadj_zero, ocomp_zero_left, ocut_zero, ocomp_zero_left, ocomp_zero_right]

omit laws in
/-- A cast of the zero costate is zero. -/
theorem ocast_zero_costate {w w' : List (Fin R.letters)} (h : w = w') :
    ocast R h rfl (0 : R.OMap w []) = 0 := by
  subst h; rfl

variable (laws) in
/-- **The cap density of a cap system is a bimodule map**: `c^* c` for the term `c` of a cap system, carried along an
equation of words. -/
theorem obimod_costateDensity_ocast {w w' : List (Fin R.letters)} (h : w = w') (e : Expr R.signature w [])
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    R.OBimod laws (ocomp laws (oadj laws (ocast R h rfl (Record.termOf R laws e ℓ)))
      (ocast R h rfl (Record.termOf R laws e ℓ))) := by
  subst h
  have hb := WholeLifts.obimod_ocomp_oadj_twisted (cupOf laws e ℓ) (twisted_cupOf e ℓ)
    (olin_cupOf e ℓ) (leftLinear_oadj laws _)
  unfold cupOf at hb
  rw [oadj_oadj laws _ (R.term_leftLinear laws e ℓ)] at hb
  exact hb

end Generic

section Index

/-- **The index in the list of the vector of a block**: an index `j` with `vec j` the coefficients of the block `k`,
when there is one. -/
def listIdx {m : ℕ} (vec : Fin m → List ℕ → ℂ) {n : ℕ} (coeff : Fin n → List ℕ → ℂ) (k : Fin n) : ℕ :=
  open Classical in if h : ∃ j, vec j = coeff k then h.choose.val else 0

/-- **The printed indices of a block list**: the list `bl'` carries the positions of `bl`, and, when `live` holds, at
every place the index in the list `vec` of the vector of the block of `bl`. -/
def IndexedBlocks (live : Prop) {m : ℕ} (vec : Fin m → List ℕ → ℂ) {n : ℕ} (coeff : Fin n → List ℕ → ℂ)
    (bl : List (Fin n × List ℕ)) (bl' : List (ℕ × List ℕ)) : Prop :=
  bl'.map Prod.snd = bl.map Prod.snd ∧
    (live → ∀ (q : ℕ) (h : q < bl.length) (h' : q < bl'.length),
      ∃ hj : bl'[q].1 < m, vec ⟨bl'[q].1, hj⟩ = coeff bl[q].1)

/-- The blocks relabelled by `listIdx` carry the indices in the list. -/
theorem indexedBlocks_listIdx (live : Prop) {m : ℕ} (vec : Fin m → List ℕ → ℂ) {n : ℕ}
    (coeff : Fin n → List ℕ → ℂ) (bl : List (Fin n × List ℕ))
    (h : live → ∀ kp ∈ bl, ∃ j, vec j = coeff kp.1) :
    IndexedBlocks live vec coeff bl (bl.map fun kp => (listIdx vec coeff kp.1, kp.2)) := by
  classical
  refine ⟨by rw [List.map_map]; rfl, fun hl q hq hq' => ?_⟩
  have hex : ∃ j, vec j = coeff bl[q].1 := h hl _ (List.getElem_mem hq)
  have he : (bl.map fun kp => (listIdx vec coeff kp.1, kp.2))[q].1 = hex.choose.val := by
    rw [List.getElem_map]
    show listIdx vec coeff bl[q].1 = _
    unfold listIdx
    split
    · rfl
    · exact absurd hex ‹_›
  refine ⟨he ▸ hex.choose.2, ?_⟩
  have hv : vec ⟨(bl.map fun kp => (listIdx vec coeff kp.1, kp.2))[q].1, he ▸ hex.choose.2⟩ = vec hex.choose := by
    congr 1
    exact Fin.ext he
  rw [hv]
  exact hex.choose_spec

end Index

section Programs

/-- The encoding of the printed zero test, scalar and indexed blocks at every listed cut. -/
abbrev cutIndexEntryBits (L : ExactFieldPresentation) :=
  prodBitEncoding (prodBitEncoding boolBitEncoding (fieldBits L))
    (listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))

/-- The encoding of the list of the printed entries at the listed cuts. -/
abbrev cutIndexBits (L : ExactFieldPresentation) := listBitEncoding (cutIndexEntryBits L)

/-- **Relabelling the blocks of a block list** by a fixed table `jx`. -/
def relabelBlocks {n : ℕ} (jx : Fin n → ℕ) :
    Program (List (Fin n × List ℕ)) (List (ℕ × List ℕ))
      (listBitEncoding (prodBitEncoding (finBitEncoding n) (listBitEncoding natBitEncoding)))
      (listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))) :=
  mapFramedList ((ofFiniteDomain (finBitEncoding n) natBitEncoding jx).mapFirst (listBitEncoding natBitEncoding))

theorem relabelBlocks_run {n : ℕ} (jx : Fin n → ℕ) (bl : List (Fin n × List ℕ)) :
    (relabelBlocks jx).run bl = bl.map fun kp => (jx kp.1, kp.2) := by
  unfold relabelBlocks
  rw [mapFramedList_run]
  congr 1

/-- **Finitely many programs on one input**, their outputs in a list. -/
def programsOnInput {I O : Type} (ie : BitEncoding I) (oe : BitEncoding O) :
    List (Program I O ie oe) → Program I (List O) ie (listBitEncoding oe)
  | [] => constant ie (listBitEncoding oe) []
  | p :: ps => (appendFramedList oe).comp (((singletonFramedList oe).comp p).fanout (programsOnInput ie oe ps))

theorem programsOnInput_run {I O : Type} (ie : BitEncoding I) (oe : BitEncoding O) :
    ∀ (ps : List (Program I O ie oe)) (x : I), (programsOnInput ie oe ps).run x = ps.map fun p => p.run x
  | [], x => by unfold programsOnInput; rw [constant_run]; rfl
  | p :: ps, x => by
    unfold programsOnInput
    rw [Program.comp_run, Program.fanout_run, Program.comp_run, singletonFramedList_run, programsOnInput_run ie oe ps x]
    rfl

end Programs

section Route

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

set_option hygiene false in
local notation "RW" => (I.datum.adjoinWire A.W)

set_option hygiene false in
local notation "lawsW" => (adjoinWire_laws I.laws A.hW)

set_option hygiene false in
local notation "LW" => (WireCell.lifts A.C)

set_option hygiene false in
local notation "xT" => (treeMapInput A.W x₀ t₀ ht₀ ℓ)

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
/-- **Theorem 15.20 with one program for all cuts, for the tree maps and the maps `c(z)`**: one finite list `vec` of
homogeneous unit vectors, a list `as` of atoms of the scalars of the whole lifts, and two programs `upT` (tree maps)
and `upC` (the maps `c(z)` of the inputs), fixed before the family of tests, the cut and the input, each printing from
the tokens and the label codes one entry per atom of `as`: the zero test, the scalar and the indices in the list of the
vectors of the clusters. For every family of tests `T` and every printed cut `E` of `T` under `h` there are an atom
`a ≤ E` at place `i` of `as` and:
* for the tree maps `u = readAll t₀` of top label one into the string of an input with natural letter caps, the data
  of `EntryRouteClassInputs.FormAtEveryPrintedCut` at `E` (the form of one entry with the clusters of the vertices, the
  zero test, `ρ(u^* u)` and a printer `tp`), and entry `i` of the output of `upT` is the zero test, `ρ(u^* u)` and,
  when `u` is not zero, the index in `vec` of the vector of every cluster;
* for every input `x` passing the gate, read and in the domain, the map `c(z)` (the costate of the caps of `x`): the
  density `P_U (E c^* c) P_U` has the form of one entry at `E` with the clusters of the caps, the zero test and the
  scalar `ρ(u^* u)` of the selected cup state `u = Θ_U c^*`, and entry `i` of the output of `upC` on the tokens and
  label codes of `x` is that zero test, that scalar and, when `c(z)` is not zero, the index in `vec` of the vector of
  every cluster. -/
def EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    (c₀ : (RW).Reg → I.L.K) : Prop :=
  ∃ (m : ℕ) (vec : Fin m → List ℕ → ℂ),
    (∀ j, ∃ (n : ℕ) (sp : Fin n → ℕ) (par : Fin n → ℕ → ZMod 2) (M : List (Fin n)),
      Spinor.Homogeneous par (fun s : WordIdx sp M => vec j (wordIdxNats s)) ∧
        ∑ s : WordIdx sp M, star (vec j (wordIdxNats s)) * vec j (wordIdxNats s) = 1 ∧
        ∀ l, (∀ s : WordIdx sp M, wordIdxNats s ≠ l) → vec j l = 0) ∧
    ∃ (as : List (LW).Atom)
      (upT : ∀ {d : ℕ} (_code : (RW).Perms ↪ Fin d),
        Program (List ExprToken × List (Fin d)) (List ((Bool × I.L.K) × List (ℕ × List ℕ)))
          (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (cutIndexBits I.L))
      (upC : ∀ {d : ℕ} (_code : (RW).Perms ↪ Fin d),
        Program (List ExprToken × List (Fin d)) (List ((Bool × I.L.K) × List (ℕ × List ℕ)))
          (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (cutIndexBits I.L)),
    ∀ (T : LiftTests RW lawsW) (E : (RW).Reg → I.L.K), IsPrintedCut LW T E → (RW).prod E (RW).root = E →
      ∃ (a : (LW).Atom) (_ha : (RW).prod a.1 E = a.1) (i : ℕ), as[i]? = some a ∧
      (∃ (g : (RW).Perms) (e' : (LW).Atom) (S : VerShared RW lawsW) (K : (LW).PassingCorner S) (_hK : (RW).prod e'.1 K.c = e'.1)
        (ρ : (LW).AtomReading K.Ch.ty S.spin S.parity e')
        (pa : (a : Fin (RW).letters) → Option (Fin ((RW).readerCount a)) → Fin S.pieces)
        (tp : ∀ {d : ℕ} (_code : (RW).Perms ↪ Fin d),
          Program (List ExprToken × List (Fin d))
            ((List (Fin S.pieceAlphabet.types) × List (Fin S.blockCount × List ℕ)) × (Bool × I.L.K))
            (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
            (prodBitEncoding (prodBitEncoding (listBitEncoding (finBitEncoding S.pieceAlphabet.types))
              (listBitEncoding (prodBitEncoding (finBitEncoding S.blockCount) (listBitEncoding natBitEncoding))))
              (prodBitEncoding boolBitEncoding (fieldBits I.L)))),
        a.1 = (RW).slotAction g *ᵥ e'.1 ∧ (RW).prod e'.1 c₀ = e'.1 ∧ ρ.Laws ∧
        ∀ (x₀ : ShapedInput I.datum), I.datum.LetterCapInput I.laws x₀ →
        ∀ (t₀ : Expr I.datum.signature [] x₀.word) (ht₀ : Bend.IsFlatTreeState t₀)
          (ℓ : Expr.Labels I.datum.Perms I.datum.readerCount (Bend.readAll t₀)),
          I.datum.topLabel (Bend.readAll t₀) ℓ = 1 →
          ∃ (hU : (S.pieceWordAt pa ((xT).moved g⁻¹)).map S.base = (xT).word)
            (bl : List (Fin S.blockCount × List ℕ)) (b : Bool) (s : I.L.K),
            (∀ y : ShapedInput RW, y.word = (xT).word →
              (∀ q < y.word.length, (RW).readSlot (treeVertices (RW).slotAct ((xT).moved g⁻¹).tree
                  ((xT).moved g⁻¹).treeLabels) q =
                (RW).readSlot (treeVertices (RW).slotAct (y.moved g⁻¹).tree (y.moved g⁻¹).treeLabels) q) →
              (S.pieceWordAt pa ((xT).moved g⁻¹)) = S.pieceWordAt pa (y.moved g⁻¹)) ∧
            ocomp lawsW (readerWord lawsW (S.slotTwist g).reader (S.pieceWordAt pa ((xT).moved g⁻¹)))
                (ocast RW rfl hU.symm (Record.termOf RW lawsW (xT).tree (xT).treeLabels)) =
              (ocast RW rfl hU.symm (Record.termOf RW lawsW (xT).tree (xT).treeLabels)) ∧
            FormAt S K.Ch ρ g E (S.pieceWordAt pa ((xT).moved g⁻¹))
              (cutStateDensity lawsW (S.slotTwist g) E (S.pieceWordAt pa ((xT).moved g⁻¹))
                (ocast RW rfl hU.symm (Record.termOf RW lawsW (xT).tree (xT).treeLabels))) bl
              (fun k => ∃ j, vec j = S.blockCoeff k) ∧
            bl.map Prod.snd = ((treeVertices (RW).slotAct ((xT).moved g⁻¹).tree
              ((xT).moved g⁻¹).treeLabels).map TreeVertex.positions).filter (fun ps => decide (0 < ps.length)) ∧
            (allPositions (treeVertices (RW).slotAct ((xT).moved g⁻¹).tree
              ((xT).moved g⁻¹).treeLabels)).Perm (List.range (xT).word.length) ∧
            PrintedScalar S K.Ch ρ g E (S.pieceWordAt pa ((xT).moved g⁻¹))
              (cutStateDensity lawsW (S.slotTwist g) E (S.pieceWordAt pa ((xT).moved g⁻¹))
                (ocast RW rfl hU.symm (Record.termOf RW lawsW (xT).tree (xT).treeLabels))) bl b s ∧
            s = ∑ i, (RW).reading i * (RW).gramValue
                (atUnit ((RW).regAlgebra lawsW) (ocast RW rfl hU.symm (Record.termOf RW lawsW (xT).tree (xT).treeLabels))) i ∧
            (b = true ↔ (atUnit ((RW).regAlgebra lawsW)
                  (ocast RW rfl hU.symm (Record.termOf RW lawsW (xT).tree (xT).treeLabels))) * (RW).cutMat (RW).root = 0) ∧
            (∀ {d : ℕ} (code : (RW).Perms ↪ Fin d) (hrd : ∀ a, (RW).readerCount a ≤ d),
              (tp code).run ((wembExpr A.W (Bend.readAll t₀)).tokens,
                  Expr.encode code hrd (wembExpr A.W (Bend.readAll t₀)) (wembLabels A.W (Bend.readAll t₀) ℓ)) =
                (((S.pieceWordAt pa ((xT).moved g⁻¹)), bl), (b, s))) ∧
            ∀ {d : ℕ} (code : (RW).Perms ↪ Fin d) (hrd : ∀ a, (RW).readerCount a ≤ d),
              ∃ bl' : List (ℕ × List ℕ),
                ((upT code).run ((wembExpr A.W (Bend.readAll t₀)).tokens,
                  Expr.encode code hrd (wembExpr A.W (Bend.readAll t₀)) (wembLabels A.W (Bend.readAll t₀) ℓ)))[i]? =
                  some ((b, s), bl') ∧
                IndexedBlocks (b = false) vec S.blockCoeff bl bl') ∧
      (∃ (g : (RW).Perms) (e' : (LW).Atom) (S : VerShared RW lawsW) (K : (LW).PassingCorner S) (_hK : (RW).prod e'.1 K.c = e'.1)
        (ρ : (LW).AtomReading K.Ch.ty S.spin S.parity e')
        (pa : (a : Fin (RW).letters) → Option (Fin ((RW).readerCount a)) → Fin S.pieces),
        a.1 = (RW).slotAction g *ᵥ e'.1 ∧ (RW).prod e'.1 c₀ = e'.1 ∧ ρ.Laws ∧
        ∀ x : ShapedInput RW, x.gate → x.IsRead → wembLetterDom A.W I.laws x →
          ∃ (hU : (S.pieceWordAt pa (x.moved g⁻¹)).map S.base = x.word) (blC : List (Fin S.blockCount × List ℕ))
            (bC : Bool) (sC : I.L.K),
            ((RW).termX lawsW x.caps x.capLabels ≠ 0 →
              (RW).topLabel x.caps x.capLabels = 1 ∧ (RW).topLabel x.tree x.treeLabels = 1) ∧
            FormAt S K.Ch ρ g E (S.pieceWordAt pa (x.moved g⁻¹))
              (cutCostateDensity lawsW (S.slotTwist g) E (S.pieceWordAt pa (x.moved g⁻¹))
                (ocast RW hU.symm rfl (Record.termOf RW lawsW x.caps x.capLabels))) blC
              (fun k => ∃ j, vec j = S.blockCoeff k) ∧
            (blC.map Prod.snd).reverse = (capVertices (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels
              (List.range x.word.length)).reverse.map CapVertex.positions ∧
            PrintedScalar S K.Ch ρ g E (S.pieceWordAt pa (x.moved g⁻¹))
              (cutCostateDensity lawsW (S.slotTwist g) E (S.pieceWordAt pa (x.moved g⁻¹))
                (ocast RW hU.symm rfl (Record.termOf RW lawsW x.caps x.capLabels))) blC bC sC ∧
            ((RW).topLabel x.caps x.capLabels = 1 →
              sC = ∑ i, (RW).reading i * (RW).gramValue (atUnit ((RW).regAlgebra lawsW)
                  (ocomp lawsW (readerWord lawsW (S.slotTwist g).reader (S.pieceWordAt pa (x.moved g⁻¹)))
                    (oadj lawsW (ocast RW hU.symm rfl (Record.termOf RW lawsW x.caps x.capLabels))))) i) ∧
            ((RW).topLabel x.caps x.capLabels = 1 →
              (bC = true ↔ (atUnit ((RW).regAlgebra lawsW)
                  (ocomp lawsW (readerWord lawsW (S.slotTwist g).reader (S.pieceWordAt pa (x.moved g⁻¹)))
                    (oadj lawsW (ocast RW hU.symm rfl (Record.termOf RW lawsW x.caps x.capLabels))))) *
                  (RW).cutMat (RW).root = 0)) ∧
            ∀ {d : ℕ} (code : (RW).Perms ↪ Fin d), (∀ a, (RW).readerCount a ≤ d) →
              ∀ z : Fin (Expr.arity x.expr) → Fin d, Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
                ∃ blC' : List (ℕ × List ℕ), ((upC code).run (x.expr.tokens, List.ofFn z))[i]? = some ((bC, sC), blC') ∧
                  IndexedBlocks (bC = false) vec S.blockCoeff blC blC')

/-- **Theorem 15.20 with one program for all cuts** from the form of one entry for every tree map and the form of one
entry with its printers at every atom: the two lists are joined into one list indexed by `Fin m`; the data at every
atom are chosen once, and `upT`, `upC` run the printers of all atoms of `as`, relabelling the blocks by their indices
in the list; at a printed cut `E` under `h` the data at an atom `a ≤ E` are carried to `E` (the cut density at `a` is
the density at `E` cut by `a`, read in the same chart; the two vanish together; the trace at `E` is `ρ(u^* u)` times
the trace of `E`). -/
theorem EntryRouteClassInputs.formAtEveryPrintedCutOneProgram_of {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} {A : EntryRouteClassInputs I hatoms}
    {c₀ : (RW).Reg → I.L.K} (h1 : EntryRouteClassInputs.FormAtEveryTreeMap A c₀)
    (h2 : EntryRouteClassInputs.FormAtEveryCutPrinted A c₀) (hRS : I.datum.RootScalarAt I.laws) :
    EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram A c₀ := by
  classical
  have hWl := WireCell.lifts_laws A.hC
  have : Finite (LW).Atom := (LW).finite_atom
  let _ : Fintype (LW).Atom := Fintype.ofFinite _
  obtain ⟨ι₁, hf₁, vec₁, hvec₁, hall₁⟩ := h1
  obtain ⟨ι₂, hf₂, vec₂, hvec₂, hall₂⟩ := h2
  let eqv := Finite.equivFin (ι₁ ⊕ ι₂)
  let vec : Fin (Nat.card (ι₁ ⊕ ι₂)) → List ℕ → ℂ := fun j => Sum.elim vec₁ vec₂ (eqv.symm j)
  have hl₁ : ∀ c, (∃ j, vec₁ j = c) → ∃ j, vec j = c := fun c ⟨j, hj⟩ =>
    ⟨eqv (Sum.inl j), by simp only [vec, Equiv.symm_apply_apply, Sum.elim_inl, hj]⟩
  have hl₂ : ∀ c, (∃ j, vec₂ j = c) → ∃ j, vec j = c := fun c ⟨j, hj⟩ =>
    ⟨eqv (Sum.inr j), by simp only [vec, Equiv.symm_apply_apply, Sum.elim_inr, hj]⟩
  have hvec : ∀ j, ∃ (n : ℕ) (sp : Fin n → ℕ) (par : Fin n → ℕ → ZMod 2) (M : List (Fin n)),
      Spinor.Homogeneous par (fun s : WordIdx sp M => vec j (wordIdxNats s)) ∧
        ∑ s : WordIdx sp M, star (vec j (wordIdxNats s)) * vec j (wordIdxNats s) = 1 ∧
        ∀ l, (∀ s : WordIdx sp M, wordIdxNats s ≠ l) → vec j l = 0 := fun j => by
    show ∃ (n : ℕ) (sp : Fin n → ℕ) (par : Fin n → ℕ → ZMod 2) (M : List (Fin n)),
      Spinor.Homogeneous par (fun s : WordIdx sp M => Sum.elim vec₁ vec₂ (eqv.symm j) (wordIdxNats s)) ∧
        ∑ s : WordIdx sp M, star (Sum.elim vec₁ vec₂ (eqv.symm j) (wordIdxNats s)) *
          Sum.elim vec₁ vec₂ (eqv.symm j) (wordIdxNats s) = 1 ∧
        ∀ l, (∀ s : WordIdx sp M, wordIdxNats s ≠ l) → Sum.elim vec₁ vec₂ (eqv.symm j) l = 0
    rcases eqv.symm j with j₁ | j₂
    · exact hvec₁ j₁
    · exact hvec₂ j₂
  choose g₁ e₁ S₁ K₁ hK₁ ρ₁ pa₁ tp₁ hae₁ hc₁ hρ₁ hx₁ using hall₁
  choose g₂ e₂ S₂ K₂ hK₂ ρ₂ pa₂ ov₂ sc₂ hae₂ hc₂ hρ₂ hx₂ using hall₂
  let as : List (LW).Atom := (Finset.univ : Finset (LW).Atom).toList
  let postT := fun (a : (LW).Atom) {d : ℕ} (code : (RW).Perms ↪ Fin d) =>
    ((projectSecond _ _).comp (tp₁ a code)).fanout
      ((relabelBlocks (listIdx vec (S₁ a).blockCoeff)).comp ((projectSecond _ _).comp ((projectFirst _ _).comp
        (tp₁ a code))))
  let postC := fun (a : (LW).Atom) {d : ℕ} (code : (RW).Perms ↪ Fin d) =>
    ((projectSecond _ _).comp (sc₂ a code)).fanout
      ((relabelBlocks (listIdx vec (S₂ a).blockCoeff)).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
        (ov₂ a code))))
  refine ⟨Nat.card (ι₁ ⊕ ι₂), vec, hvec, as,
    @fun d code => programsOnInput _ (cutIndexEntryBits I.L) (as.map fun a => postT a code),
    @fun d code => programsOnInput _ (cutIndexEntryBits I.L) (as.map fun a => postC a code), fun T E hE hEh => ?_⟩
  obtain ⟨a, ha⟩ := exists_atom_le_printedCut hE
  obtain ⟨i, hi⟩ : ∃ i, as[i]? = some a :=
    List.mem_iff_getElem?.1 (Finset.mem_toList.2 (Finset.mem_univ a))
  have hEc : (RW).IsCentral E := hE.1.1.1
  have hEs : (RW).star E = E := hE.2.1
  have hEE : (RW).prod E E = E := hE.2.2.1
  have hac : (RW).IsCentral a.1 := a.2.1.1
  have haa : (RW).prod a.1 a.1 = a.1 := a.2.2.2.1
  have haroot : (RW).prod a.1 (RW).root = a.1 := by
    calc (RW).prod a.1 (RW).root = (RW).prod ((RW).prod a.1 E) (RW).root := by rw [ha]
      _ = a.1 := by rw [(RW).prod_assoc lawsW, hEh, ha]
  refine ⟨a, ha, i, hi, ⟨g₁ a, e₁ a, S₁ a, K₁ a, hK₁ a, ρ₁ a, pa₁ a, tp₁ a, hae₁ a, hc₁ a, hρ₁ a,
    fun x₀ hx₀ t₀ ht₀ ℓ h1 => ?_⟩, ⟨g₂ a, e₂ a, S₂ a, K₂ a, hK₂ a, ρ₂ a, pa₂ a, hae₂ a, hc₂ a, hρ₂ a,
    fun x hg hr hd => ?_⟩⟩
  · -- the tree maps
    obtain ⟨hU, bl, b, s, hfix, hsel, hF, hpart, hcov, hP, hs', hz', htp⟩ := hx₁ a x₀ hx₀ t₀ ht₀ ℓ h1
    have htop : (RW).topLabel (xT).tree (xT).treeLabels = 1 := (topLabel_wembExpr A.W (Bend.readAll t₀) ℓ).trans h1
    obtain ⟨htw, hRT, -⟩ := ocast_state_facts lawsW hU.symm _
      (twisted_termOf (R := RW) (laws := lawsW) (xT).tree (xT).treeLabels)
      (RootTermR.term (laws := lawsW) (xT).tree (xT).treeLabels)
    rw [htop] at htw
    have hroot := rootScalar_wire_tree (W := A.W) (laws := I.laws) (hW := A.hW) hRS (treeMapInput_dom A.W x₀ t₀ ht₀ ℓ hx₀)
      hU.symm
    have htrE := trace_cutStateDensity_eq_reading lawsW ((S₁ a).slotTwist (g₁ a)) hEc hEE hEs _ _ hsel htw hRT hroot
      (by rw [inv_one, (lawsW).slotAction_one, Matrix.one_mulVec]; exact hEh)
    have hPb := obimod_readerWord_of lawsW ((S₁ a).slotTwist (g₁ a)).obimod_reader
      ((S₁ a).pieceWordAt (pa₁ a) ((xT).moved (g₁ a)⁻¹))
    have hXb0 := obimod_ocomp_oadj_twisted _ (twisted_termOf (R := RW) (laws := lawsW) (xT).tree (xT).treeLabels)
      (olin_termOf lawsW (xT).tree (xT).treeLabels) ((RW).term_leftLinear lawsW (xT).tree (xT).treeLabels)
    have hXb : (RW).OBimod lawsW (ocomp lawsW (ocast RW rfl hU.symm (Record.termOf RW lawsW (xT).tree (xT).treeLabels))
        (oadj lawsW (ocast RW rfl hU.symm (Record.termOf RW lawsW (xT).tree (xT).treeLabels)))) := by
      generalize hU.symm = hh at hXb0 ⊢
      revert hh
      generalize ((S₁ a).pieceWordAt (pa₁ a) ((xT).moved (g₁ a)⁻¹)).map (S₁ a).base = w
      intro hh
      subst hh
      exact hXb0
    have hcut := (Section15Steps.ocut_density_cut hac haa hEc ha hPb hXb).symm
    set DE := cutStateDensity lawsW ((S₁ a).slotTwist (g₁ a)) E ((S₁ a).pieceWordAt (pa₁ a) ((xT).moved (g₁ a)⁻¹))
      (ocast RW rfl hU.symm (Record.termOf RW lawsW (xT).tree (xT).treeLabels)) with hDE
    set DA := cutStateDensity lawsW ((S₁ a).slotTwist (g₁ a)) a.1 ((S₁ a).pieceWordAt (pa₁ a) ((xT).moved (g₁ a)⁻¹))
      (ocast RW rfl hU.symm (Record.termOf RW lawsW (xT).tree (xT).treeLabels)) with hDA
    have hcutD : DA = ocut RW a.1 DE := hcut
    have hchart : chartAt (K₁ a).Ch (ρ₁ a) (g₁ a) ((S₁ a).pieceWordAt (pa₁ a) ((xT).moved (g₁ a)⁻¹)) DA =
        chartAt (K₁ a).Ch (ρ₁ a) (g₁ a) ((S₁ a).pieceWordAt (pa₁ a) ((xT).moved (g₁ a)⁻¹)) DE := by
      rw [hcutD]
      exact chartAt_ocut_atom hWl (K₁ a).hCh (ρ₁ a) (g₁ a) hac (hae₁ a) _ DE
    have hzero : DA = 0 ↔ DE = 0 :=
      ⟨fun h0 => cutStateDensity_eq_zero_of_root ((S₁ a).slotTwist (g₁ a)) hEc hEh _ _ htw
        ((hz' haroot).1 (hP.1.2 h0)), fun h0 => by rw [hcutD, h0, ocut_zero]⟩
    have htrE' : Matrix.trace (atUnit ((RW).regAlgebra lawsW) DE) = s * Matrix.trace ((RW).leftMul E) := by
      rw [hs' haroot]
      exact htrE
    obtain ⟨hFE, hPE⟩ := formAt_printedScalar_carried (fun k => hl₁ (S₁ a |>.blockCoeff k)) hF hP hzero htrE' hchart
    refine ⟨hU, bl, b, s, hfix, hsel, hFE, hpart, hcov, hPE, hs' haroot, hz' haroot, htp,
      @fun d code hrd => ⟨_, ?_, indexedBlocks_listIdx _ vec _ bl fun hb0 kp hkp => ?_⟩⟩
    · rw [programsOnInput_run, List.map_map, List.getElem?_map, hi]
      simp only [Option.map_some, Function.comp_apply, postT]
      rw [Program.fanout_run, Program.comp_run, Program.comp_run, Program.comp_run, Program.comp_run, htp code hrd,
        projectSecond_run, projectFirst_run, projectSecond_run, relabelBlocks_run]
    · have hD : DE ≠ 0 := fun h0 => by
        have := hPE.1.2 h0
        rw [hb0] at this
        exact Bool.false_ne_true this
      obtain ⟨-, μ, -, -, hrest⟩ := hFE
      exact ((hrest hD).1 kp hkp).1
  · -- the maps `c(z)`
    obtain ⟨hU, blT, blC, bT, bC, sT, sC, htops, -, -, -, -, -, -, hFC, hpC, hPC, hsC, hzC, hpr⟩ := hx₂ a x hg hr hd
    have hPb := obimod_readerWord_of lawsW ((S₂ a).slotTwist (g₂ a)).obimod_reader
      ((S₂ a).pieceWordAt (pa₂ a) (x.moved (g₂ a)⁻¹))
    have hXc := obimod_costateDensity_ocast lawsW hU.symm x.caps x.capLabels
    have hcut := (Section15Steps.ocut_density_cut hac haa hEc ha hPb hXc).symm
    set DE := cutCostateDensity lawsW ((S₂ a).slotTwist (g₂ a)) E ((S₂ a).pieceWordAt (pa₂ a) (x.moved (g₂ a)⁻¹))
      (ocast RW hU.symm rfl (Record.termOf RW lawsW x.caps x.capLabels)) with hDE
    set DA := cutCostateDensity lawsW ((S₂ a).slotTwist (g₂ a)) a.1
      ((S₂ a).pieceWordAt (pa₂ a) (x.moved (g₂ a)⁻¹))
      (ocast RW hU.symm rfl (Record.termOf RW lawsW x.caps x.capLabels)) with hDA
    have hcutD : DA = ocut RW a.1 DE := hcut
    have hchart : chartAt (K₂ a).Ch (ρ₂ a) (g₂ a) ((S₂ a).pieceWordAt (pa₂ a) (x.moved (g₂ a)⁻¹)) DA =
        chartAt (K₂ a).Ch (ρ₂ a) (g₂ a) ((S₂ a).pieceWordAt (pa₂ a) (x.moved (g₂ a)⁻¹)) DE := by
      rw [hcutD]
      exact chartAt_ocut_atom hWl (K₂ a).hCh (ρ₂ a) (g₂ a) hac (hae₂ a) _ DE
    have hboth : (DA = 0 ↔ DE = 0) ∧
        Matrix.trace (atUnit ((RW).regAlgebra lawsW) DE) = sC * Matrix.trace ((RW).leftMul E) := by
      by_cases htop : (RW).topLabel x.caps x.capLabels = 1
      · have hrb : ∀ b, (RW).OBimod lawsW (((S₂ a).slotTwist (g₂ a)).reader b) :=
          ((S₂ a).slotTwist (g₂ a)).obimod_reader
        have hΘb := obimod_readerWord_of lawsW hrb ((S₂ a).pieceWordAt (pa₂ a) (x.moved (g₂ a)⁻¹))
        obtain ⟨htw, -⟩ := oadj_ocast_costate_facts lawsW hU.symm (Record.termOf RW lawsW x.caps x.capLabels)
          (twisted_cupOf (laws := lawsW) x.caps x.capLabels)
          (by rw [atUnit_oadj]; exact RootTermR.adj (RootTermR.term _ _))
        rw [htop, inv_one] at htw
        refine ⟨⟨fun h0 => cutCostateDensity_eq_zero_of_root lawsW ((S₂ a).slotTwist (g₂ a)) hEc hEE hEh _ _
          (twisted_ocomp_of_leftComm hΘb.2.1 htw) ((hzC htop haroot).1 (hPC.1.2 h0)),
          fun h0 => by rw [hcutD, h0, ocut_zero]⟩, ?_⟩
        rw [hsC htop haroot]
        exact cap_scalar_wire (W := A.W) (laws := I.laws) (hW := A.hW) hRS hd ((S₂ a).slotTwist (g₂ a)) _ hU
          hEc hEE hEs (by rw [htop, (lawsW).slotAction_one, Matrix.one_mulVec]; exact hEh)
      · have hX0 : (RW).termX lawsW x.caps x.capLabels = 0 := by
          by_contra hne
          exact htop (htops hne).1
        have hc0 : ocast RW hU.symm rfl (Record.termOf RW lawsW x.caps x.capLabels) = 0 := by
          have ht0 : Record.termOf RW lawsW x.caps x.capLabels = 0 := termOf_eq_zero_of_termX _ _ hX0
          rw [ht0, ocast_zero_costate]
        have hE0 : DE = 0 := by rw [hDE, hc0, cutCostateDensity_zero]
        have hA0 : DA = 0 := by rw [hDA, hc0, cutCostateDensity_zero]
        refine ⟨⟨fun _ => hE0, fun _ => hA0⟩, ?_⟩
        rw [hE0, (hPC.2.1.2 hA0), zero_mul]
        show Matrix.trace (atUnit ((RW).regAlgebra lawsW) (0 : (RW).OMap _ _)) = 0
        have hz : atUnit ((RW).regAlgebra lawsW) (0 : (RW).OMap
            (((S₂ a).pieceWordAt (pa₂ a) (x.moved (g₂ a)⁻¹)).map (S₂ a).base)
            (((S₂ a).pieceWordAt (pa₂ a) (x.moved (g₂ a)⁻¹)).map (S₂ a).base)) = 0 := by
          ext p q
          simp [atUnit]
        rw [hz, Matrix.trace_zero]
    obtain ⟨hFE, hPE⟩ := formAt_printedScalar_carried (fun k => hl₂ (S₂ a |>.blockCoeff k)) hFC hPC hboth.1 hboth.2
      hchart
    refine ⟨hU, blC, bC, sC, htops, hFE, hpC, hPE, fun htop => hsC htop haroot, fun htop => hzC htop haroot,
      @fun d code hrd z hz => ⟨_, ?_, indexedBlocks_listIdx _ vec _ blC fun hb0 kp hkp => ?_⟩⟩
    · obtain ⟨hov, hsc⟩ := hpr code hrd z hz
      rw [programsOnInput_run, List.map_map, List.getElem?_map, hi]
      simp only [Option.map_some, Function.comp_apply, postC]
      rw [Program.fanout_run, Program.comp_run, Program.comp_run, Program.comp_run, Program.comp_run, hsc, hov,
        projectSecond_run, projectSecond_run, projectSecond_run, relabelBlocks_run]
    · have hD : DE ≠ 0 := fun h0 => by
        have := hPE.1.2 h0
        rw [hb0] at this
        exact Bool.false_ne_true this
      obtain ⟨-, μ, -, -, hrest⟩ := hFE
      exact ((hrest hD).1 kp hkp).1

/-- **Theorem 15.20 with one program for all cuts, for the tree maps and the maps `c(z)`**:
`EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram` holds at every atom `c₀` of the scalars passing the embedded
letters read as one, when the datum with the wire adjoined has the snake identities and standard bends and the datum has
the root scalar law. -/
theorem EntryRouteClassInputs.entryForm_everyPrintedCutOneProgram {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    {c₀ : (RW).Reg → I.L.K}
    (hc₀ : ((LW).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RW).reading i * c₀ i = 1) (hs : (RW).Snake) (hb : (RW).StandardBends)
    (hRS : I.datum.RootScalarAt I.laws) : EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram A c₀ :=
  EntryRouteClassInputs.formAtEveryPrintedCutOneProgram_of (EntryRouteClassInputs.entryForm_everyTreeMap A hc₀ hζ hs hb hRS)
    (EntryRouteClassInputs.entryForm_atEveryCut_printed A hc₀ hζ hs hb hRS) hRS

/-- **The one-program form gives the form at every printed cut** (`EntryRouteClassInputs.FormAtEveryPrintedCut`). -/
theorem EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram.formAtEveryPrintedCut {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} {A : EntryRouteClassInputs I hatoms}
    {c₀ : (RW).Reg → I.L.K} (h : EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram A c₀) :
    EntryRouteClassInputs.FormAtEveryPrintedCut A c₀ := by
  unfold EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram at h
  obtain ⟨m, vec, hvec, as, upT, upC, hall⟩ := h
  refine ⟨Fin m, inferInstance, vec, hvec, fun T E hE hEh => ?_⟩
  obtain ⟨a, ha, i, hi, ⟨g, e', S, K, hK, ρ, pa, tp, hae, hc, hρ, hx⟩, -⟩ := hall T E hE hEh
  refine ⟨a, ha, g, e', S, K, hK, ρ, pa, tp, hae, hc, hρ, fun x₀ hx₀ t₀ ht₀ ℓ h1 => ?_⟩
  obtain ⟨hU, bl, b, s, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, -⟩ := hx x₀ hx₀ t₀ ht₀ ℓ h1
  exact ⟨hU, bl, b, s, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩

end Route

end SymPlGH.Paper.EntryForm
