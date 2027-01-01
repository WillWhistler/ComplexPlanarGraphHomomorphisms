module

public import SymPlGH.Paper.Section15Theorem1520TreeMaps
public import SymPlGH.Paper.Section15Theorem1520OneProgram

/-!
# Theorem 15.20 for every tree map: one program for all cuts

Theorem 15.20 reads every nonzero tree map `u` into the string `T` at every cut `e` under `h`, the nodes of `u` being
realisable maps of bounded size (`PrintedTreeMap`), and a polynomial-time procedure prints, from the tree of `u` with
its tensors and labels, the zero test, the number `ρ(u^* u)` and, for each cut under `h` and each cluster, the index of
its vector in the list.

* `rootScalar_wire_expr`: the square of the image of any state expression acts on the root by its reading;
* `EntryRouteClassInputs.FormAtEveryPrintedTreeMap`: the form of one entry at every atom for every tree map of
  realisable nodes of size at most `N`, with one finite list and a printer at each atom;
* `EntryRouteClassInputs.FormAtEveryPrintedTreeMapOneProgram`: Theorem 15.20 for every tree map, with one list and
  one program for all cuts, for every bound `N` of the nodes;
* `EntryRouteClassInputs.formAtEveryPrintedTreeMapOneProgram_of`: the second from the first at every bound.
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

section RootScalar

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters) (laws : R.Laws) (hW : W.Laws)

/-- **The square of the image of a state expression acts on the root by its reading** (the scalar law at the root
of `R`, carried to `R⁺ = R.adjoinWire W`): the image is the renumbered state. -/
theorem rootScalar_wire_expr (hRS : R.RootScalarAt laws) {w₀ : List (Fin R.letters)} (t : Expr R.signature [] w₀)
    (ℓ : Expr.Labels R.Perms R.readerCount t) {w : List (Fin (R.letters + 2))} (h : w₀.map wemb = w) :
    (R.adjoinWire W).prod ((R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
        (ocast (R.adjoinWire W) (u' := []) rfl h
          (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (wembExpr W t) (wembLabels W t ℓ)))))
        (R.adjoinWire W).root =
      (∑ i, (R.adjoinWire W).reading i * (R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra
        (adjoinWire_laws laws hW)) (ocast (R.adjoinWire W) (u' := []) rfl h
          (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (wembExpr W t) (wembLabels W t ℓ)))) i) •
        (R.adjoinWire W).root := by
  subst h
  have h1 : (R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
      (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (wembExpr W t) (wembLabels W t ℓ))) =
      R.gramValue (R.termX laws t ℓ) :=
    (congrArg _ (termX_wembExpr_stR W laws hW t ℓ)).trans (gramValue_stR W _)
  simp only [ocast_rfl]
  rw [h1]
  exact hRS _ (RootTermR.term t ℓ) (isCentral_gramValue laws (RootTermR.term _ _))

end RootScalar

section PrintInput

variable {L : ExactFieldPresentation}

/-- **The input of the printer of Step 7**: a finite dictionary of node tensors and, for each dictionary that covers
the realisable nodes of bounded size, the tree of a tree map with its tensors and labels as a token word and a list
of field elements: the preorder of its physical tree with the dictionary indices of its nodes, the node scalars, its
clusters and the codes of its reader labels. -/
structure PrintInterface (R : RecordDatum L) (N : ℕ) where
  /-- The dictionaries of node tensors. -/
  Dict : Type 1
  /-- A dictionary covers every realisable node on at most `N` letters. -/
  Covers : Dict → Prop
  /-- Some dictionary covers the nodes. -/
  exists_covers : ∃ dict, Covers dict
  /-- The printer input of a tree map at a dictionary. -/
  input : Dict → ∀ {word : List (Fin R.letters)}, PrintedTreeMap R N word → List ExprToken × List L.K

end PrintInput

section Route

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

set_option hygiene false in
local notation "RW" => (I.datum.adjoinWire A.W)

set_option hygiene false in
local notation "lawsW" => (adjoinWire_laws I.laws A.hW)

set_option hygiene false in
local notation "LW" => (WireCell.lifts A.C)

set_option hygiene false in
local notation "uX" => (Record.termOf RW lawsW (wembExpr A.W u.treeExpr) (wembLabels A.W u.treeExpr u.labels))

/-- **The form of one entry for every tree map of realisable nodes, at every atom** (Theorem 15.20, Steps 1–6, with
the printer of Step 7): one finite list `vec` of homogeneous unit vectors, and at every atom `e` of the scalars of the
whole lifts a slot twist `g` carrying an atom `e'` under `c₀` to `e`, shared data `S` with a passing corner `K`, a
reading `ρ` of `e'` and a printer `tp`, such that for every tree map `u` of realisable nodes of size at most `N` into
the string of an input with natural letter caps there are a word of pieces `U` over the word of `u` (the string `T`),
fixed by the twisted readers of its pieces, and the form of one entry of the density of `u` at `e` with a block list
`bl` whose positions are the nonempty clusters of the nodes of `u`, in order; the printed zero test `b` and scalar `s`;
at a cut `e ≤ h`, `s = reading(u^* u)` and `b` decides whether `u`, cut by the root, vanishes; and `tp` prints `U`,
`bl`, `b` and `s` from the tree of `u` with its tensors (`PrintedTree.tokens`) and the codes of its labels. -/
def EntryRouteClassInputs.FormAtEveryPrintedTreeMap {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    (c₀ : (RW).Reg → I.L.K) (N : ℕ) (Pin : PrintInterface I.datum N) : Prop :=
  ∃ (dict : Pin.Dict) (_ : Pin.Covers dict) (ι : Type) (_ : Finite ι) (vec : ι → List ℕ → ℂ),
    (∀ j, ∃ (n : ℕ) (sp : Fin n → ℕ) (par : Fin n → ℕ → ZMod 2) (M : List (Fin n)),
      Spinor.Homogeneous par (fun s : WordIdx sp M => vec j (wordIdxNats s)) ∧
        ∑ s : WordIdx sp M, star (vec j (wordIdxNats s)) * vec j (wordIdxNats s) = 1 ∧
        ∀ l, (∀ s : WordIdx sp M, wordIdxNats s ≠ l) → vec j l = 0) ∧
    ∀ e : (LW).Atom,
      ∃ (g : (RW).Perms) (e' : (LW).Atom) (S : VerShared RW lawsW) (K : (LW).PassingCorner S)
        (_hK : (RW).prod e'.1 K.c = e'.1) (ρ : (LW).AtomReading K.Ch.ty S.spin S.parity e')
        (tp : Program (List ExprToken × List I.L.K)
            ((List (Fin S.pieceAlphabet.types) × List (Fin S.blockCount × List ℕ)) × (Bool × I.L.K))
            (prodBitEncoding tokensBits (listBitEncoding (fieldBits I.L)))
            (prodBitEncoding (prodBitEncoding (listBitEncoding (finBitEncoding S.pieceAlphabet.types))
              (listBitEncoding (prodBitEncoding (finBitEncoding S.blockCount) (listBitEncoding natBitEncoding))))
              (prodBitEncoding boolBitEncoding (fieldBits I.L)))),
        e.1 = (RW).slotAction g *ᵥ e'.1 ∧ (RW).prod e'.1 c₀ = e'.1 ∧ ρ.Laws ∧
        ∀ (x₀ : ShapedInput I.datum), I.datum.LetterCapInput I.laws x₀ →
        ∀ u : PrintedTreeMap I.datum N x₀.word,
          ∃ (U : List (Fin S.pieces)) (hU : U.map S.base = x₀.word.map wemb)
            (bl : List (Fin S.blockCount × List ℕ)) (b : Bool) (s : I.L.K),
            ocomp lawsW (readerWord lawsW (S.slotTwist g).reader U) (ocast RW (u' := []) rfl hU.symm uX) =
              ocast RW (u' := []) rfl hU.symm uX ∧
            FormAt S K.Ch ρ g e.1 U (cutStateDensity lawsW (S.slotTwist g) e.1 U (ocast RW (u' := []) rfl hU.symm uX)) bl
              (fun k => ∃ j, vec j = S.blockCoeff k) ∧
            bl.map Prod.snd = u.tree.clusters.filter (fun ps => decide (0 < ps.length)) ∧
            PrintedScalar S K.Ch ρ g e.1 U (cutStateDensity lawsW (S.slotTwist g) e.1 U (ocast RW (u' := []) rfl hU.symm uX))
              bl b s ∧
            ((RW).prod e.1 (RW).root = e.1 →
              s = ∑ i, (RW).reading i * (RW).gramValue (atUnit ((RW).regAlgebra lawsW) (ocast RW (u' := []) rfl hU.symm uX)) i) ∧
            ((RW).prod e.1 (RW).root = e.1 →
              (b = true ↔ atUnit ((RW).regAlgebra lawsW) (ocast RW (u' := []) rfl hU.symm uX) * (RW).cutMat (RW).root = 0)) ∧
            tp.run (Pin.input dict u) = ((U, bl), (b, s))

/-- **Theorem 15.20 for every tree map, with one program for all cuts**: for every bound `N` of the nodes, one finite
list `vec` of homogeneous unit vectors, a list `as` of atoms of the scalars of the whole lifts and a program `upT`,
fixed before the family of tests, the cut and the tree map, printing from the tree of a tree map with its tensors and
the codes of its labels one entry per atom of `as`: the zero test, the scalar and the indices in the list of the
vectors of the clusters. For every family of tests `T` and every printed cut `E` of `T` under `h` there are an atom
`a ≤ E` at place `i` of `as` and, for every tree map `u` of realisable nodes of size at most `N` into the string of an
input with natural letter caps: the word of pieces `U` of the string, fixed by its twisted readers; the form of one
entry of the density of `u` at `E` with the nonempty clusters of the nodes of `u` as the positions of its blocks, the
clusters covering every position once; the zero test `b`, deciding whether `u` cut by the root vanishes, and the scalar
`s = reading(u^* u)`; a printer `tp` of `U`, the blocks, `b` and `s`; and entry `i` of the output of `upT` is `b`, `s`
and, when `u` is not zero, the index in `vec` of the vector of every cluster. -/
def EntryRouteClassInputs.FormAtEveryPrintedTreeMapOneProgram {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    (c₀ : (RW).Reg → I.L.K) (Pin : ∀ N, PrintInterface I.datum N) : Prop :=
  ∀ N : ℕ, ∃ (dict : (Pin N).Dict) (_ : (Pin N).Covers dict) (m : ℕ) (vec : Fin m → List ℕ → ℂ),
    (∀ j, ∃ (n : ℕ) (sp : Fin n → ℕ) (par : Fin n → ℕ → ZMod 2) (M : List (Fin n)),
      Spinor.Homogeneous par (fun s : WordIdx sp M => vec j (wordIdxNats s)) ∧
        ∑ s : WordIdx sp M, star (vec j (wordIdxNats s)) * vec j (wordIdxNats s) = 1 ∧
        ∀ l, (∀ s : WordIdx sp M, wordIdxNats s ≠ l) → vec j l = 0) ∧
    ∃ (as : List (LW).Atom)
      (upT : Program (List ExprToken × List I.L.K) (List ((Bool × I.L.K) × List (ℕ × List ℕ)))
          (prodBitEncoding tokensBits (listBitEncoding (fieldBits I.L))) (cutIndexBits I.L)),
    ∀ (T : LiftTests RW lawsW) (E : (RW).Reg → I.L.K), IsPrintedCut LW T E → (RW).prod E (RW).root = E →
      ∃ (a : (LW).Atom) (_ha : (RW).prod a.1 E = a.1) (i : ℕ), as[i]? = some a ∧
      ∃ (g : (RW).Perms) (e' : (LW).Atom) (S : VerShared RW lawsW) (K : (LW).PassingCorner S)
        (_hK : (RW).prod e'.1 K.c = e'.1) (ρ : (LW).AtomReading K.Ch.ty S.spin S.parity e')
        (tp : Program (List ExprToken × List I.L.K)
            ((List (Fin S.pieceAlphabet.types) × List (Fin S.blockCount × List ℕ)) × (Bool × I.L.K))
            (prodBitEncoding tokensBits (listBitEncoding (fieldBits I.L)))
            (prodBitEncoding (prodBitEncoding (listBitEncoding (finBitEncoding S.pieceAlphabet.types))
              (listBitEncoding (prodBitEncoding (finBitEncoding S.blockCount) (listBitEncoding natBitEncoding))))
              (prodBitEncoding boolBitEncoding (fieldBits I.L)))),
        a.1 = (RW).slotAction g *ᵥ e'.1 ∧ (RW).prod e'.1 c₀ = e'.1 ∧ ρ.Laws ∧
        ∀ (x₀ : ShapedInput I.datum), I.datum.LetterCapInput I.laws x₀ →
        ∀ u : PrintedTreeMap I.datum N x₀.word,
          ∃ (U : List (Fin S.pieces)) (hU : U.map S.base = x₀.word.map wemb)
            (bl : List (Fin S.blockCount × List ℕ)) (b : Bool) (s : I.L.K),
            ocomp lawsW (readerWord lawsW (S.slotTwist g).reader U) (ocast RW (u' := []) rfl hU.symm uX) =
              ocast RW (u' := []) rfl hU.symm uX ∧
            FormAt S K.Ch ρ g E U (cutStateDensity lawsW (S.slotTwist g) E U (ocast RW (u' := []) rfl hU.symm uX)) bl
              (fun k => ∃ j, vec j = S.blockCoeff k) ∧
            bl.map Prod.snd = u.tree.clusters.filter (fun ps => decide (0 < ps.length)) ∧
            u.tree.clusters.flatten.Perm (List.range x₀.word.length) ∧
            PrintedScalar S K.Ch ρ g E U (cutStateDensity lawsW (S.slotTwist g) E U (ocast RW (u' := []) rfl hU.symm uX))
              bl b s ∧
            s = ∑ i, (RW).reading i * (RW).gramValue (atUnit ((RW).regAlgebra lawsW) (ocast RW (u' := []) rfl hU.symm uX)) i ∧
            (b = true ↔ atUnit ((RW).regAlgebra lawsW) (ocast RW (u' := []) rfl hU.symm uX) * (RW).cutMat (RW).root = 0) ∧
            tp.run ((Pin N).input dict u) = ((U, bl), (b, s)) ∧
            ∃ bl' : List (ℕ × List ℕ),
              (upT.run ((Pin N).input dict u))[i]? = some ((b, s), bl') ∧
                IndexedBlocks (b = false) vec S.blockCoeff bl bl'

set_option maxHeartbeats 4000000 in
/-- **Theorem 15.20 for every tree map with one program for all cuts** from the form of one entry for every tree map
at every atom, at every bound of the nodes: the data at every atom are chosen once, and `upT` runs the printers of all
atoms of `as`, relabelling the blocks by their indices in the list; at a printed cut `E` under `h` the data at an atom
`a ≤ E` are carried to `E` (the cut density at `a` is the density at `E` cut by `a`, read in the same chart; the two
vanish together; the trace at `E` is `ρ(u^* u)` times the trace of `E`, by the scalar law at the root). -/
theorem EntryRouteClassInputs.formAtEveryPrintedTreeMapOneProgram_of {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} {A : EntryRouteClassInputs I hatoms}
    {c₀ : (RW).Reg → I.L.K} {Pin : ∀ N, PrintInterface I.datum N}
    (h1 : ∀ N, EntryRouteClassInputs.FormAtEveryPrintedTreeMap A c₀ N (Pin N))
    (hRS : I.datum.RootScalarAt I.laws) :
    EntryRouteClassInputs.FormAtEveryPrintedTreeMapOneProgram A c₀ Pin := by
  classical
  intro N
  have hWl := WireCell.lifts_laws A.hC
  have : Finite (LW).Atom := (LW).finite_atom
  let _ : Fintype (LW).Atom := Fintype.ofFinite _
  obtain ⟨dict, hdict, ι₁, hf₁, vec₁, hvec₁, hall₁⟩ := h1 N
  let eqv := Finite.equivFin ι₁
  let vec : Fin (Nat.card ι₁) → List ℕ → ℂ := fun j => vec₁ (eqv.symm j)
  have hl₁ : ∀ c, (∃ j, vec₁ j = c) → ∃ j, vec j = c := fun c ⟨j, hj⟩ =>
    ⟨eqv j, by simp only [vec, Equiv.symm_apply_apply, hj]⟩
  have hvec : ∀ j, ∃ (n : ℕ) (sp : Fin n → ℕ) (par : Fin n → ℕ → ZMod 2) (M : List (Fin n)),
      Spinor.Homogeneous par (fun s : WordIdx sp M => vec j (wordIdxNats s)) ∧
        ∑ s : WordIdx sp M, star (vec j (wordIdxNats s)) * vec j (wordIdxNats s) = 1 ∧
        ∀ l, (∀ s : WordIdx sp M, wordIdxNats s ≠ l) → vec j l = 0 := fun j => hvec₁ (eqv.symm j)
  choose g₁ e₁ S₁ K₁ hK₁ ρ₁ tp₁ hae₁ hc₁ hρ₁ hx₁ using hall₁
  let as : List (LW).Atom := (Finset.univ : Finset (LW).Atom).toList
  let postT := fun (a : (LW).Atom) =>
    ((projectSecond _ _).comp (tp₁ a)).fanout
      ((relabelBlocks (listIdx vec (S₁ a).blockCoeff)).comp ((projectSecond _ _).comp ((projectFirst _ _).comp
        (tp₁ a))))
  refine ⟨dict, hdict, Nat.card ι₁, vec, hvec, as,
    programsOnInput _ (cutIndexEntryBits I.L) (as.map fun a => postT a), fun T E hE hEh => ?_⟩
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
  refine ⟨a, ha, i, hi, g₁ a, e₁ a, S₁ a, K₁ a, hK₁ a, ρ₁ a, tp₁ a, hae₁ a, hc₁ a, hρ₁ a,
    fun x₀ hx₀ u => ?_⟩
  obtain ⟨U, hU, bl, b, s, hsel, hF, hpart, hP, hs', hz', htp⟩ := hx₁ a x₀ hx₀ u
  have htop : (RW).topLabel (wembExpr A.W u.treeExpr) (wembLabels A.W u.treeExpr u.labels) = 1 :=
    (topLabel_wembExpr A.W u.treeExpr u.labels).trans u.top
  obtain ⟨htw, hRT, -⟩ := ocast_state_facts lawsW hU.symm _
    (twisted_termOf (R := RW) (laws := lawsW) (wembExpr A.W u.treeExpr) (wembLabels A.W u.treeExpr u.labels))
    (RootTermR.term (laws := lawsW) (wembExpr A.W u.treeExpr) (wembLabels A.W u.treeExpr u.labels))
  rw [htop] at htw
  have hroot := rootScalar_wire_expr A.W I.laws A.hW hRS u.treeExpr u.labels hU.symm
  have htrE := trace_cutStateDensity_eq_reading lawsW ((S₁ a).slotTwist (g₁ a)) hEc hEE hEs _ _ hsel htw hRT hroot
    (by rw [inv_one, (lawsW).slotAction_one, Matrix.one_mulVec]; exact hEh)
  have hPb := obimod_readerWord_of lawsW ((S₁ a).slotTwist (g₁ a)).obimod_reader U
  have hXb0 := obimod_ocomp_oadj_twisted _
    (twisted_termOf (R := RW) (laws := lawsW) (wembExpr A.W u.treeExpr) (wembLabels A.W u.treeExpr u.labels))
    (olin_termOf lawsW (wembExpr A.W u.treeExpr) (wembLabels A.W u.treeExpr u.labels))
    ((RW).term_leftLinear lawsW (wembExpr A.W u.treeExpr) (wembLabels A.W u.treeExpr u.labels))
  have hXb : (RW).OBimod lawsW (ocomp lawsW (ocast RW (u' := []) rfl hU.symm uX) (oadj lawsW (ocast RW (u' := []) rfl hU.symm uX))) := by
    generalize hU.symm = hh at hXb0 ⊢
    revert hh
    generalize U.map (S₁ a).base = w
    intro hh
    subst hh
    exact hXb0
  have hcut := (Section15Steps.ocut_density_cut hac haa hEc ha hPb hXb).symm
  set DE := cutStateDensity lawsW ((S₁ a).slotTwist (g₁ a)) E U (ocast RW (u' := []) rfl hU.symm uX) with hDE
  set DA := cutStateDensity lawsW ((S₁ a).slotTwist (g₁ a)) a.1 U (ocast RW (u' := []) rfl hU.symm uX) with hDA
  have hcutD : DA = ocut RW a.1 DE := hcut
  have hchart : chartAt (K₁ a).Ch (ρ₁ a) (g₁ a) U DA = chartAt (K₁ a).Ch (ρ₁ a) (g₁ a) U DE := by
    rw [hcutD]
    exact chartAt_ocut_atom hWl (K₁ a).hCh (ρ₁ a) (g₁ a) hac (hae₁ a) _ DE
  have hzero : DA = 0 ↔ DE = 0 :=
    ⟨fun h0 => cutStateDensity_eq_zero_of_root ((S₁ a).slotTwist (g₁ a)) hEc hEh _ _ htw
      ((hz' haroot).1 (hP.1.2 h0)), fun h0 => by rw [hcutD, h0, ocut_zero]⟩
  have htrE' : Matrix.trace (atUnit ((RW).regAlgebra lawsW) DE) = s * Matrix.trace ((RW).leftMul E) := by
    rw [hs' haroot]
    exact htrE
  obtain ⟨hFE, hPE⟩ := formAt_printedScalar_carried (fun k => hl₁ (S₁ a |>.blockCoeff k)) hF hP hzero htrE' hchart
  refine ⟨U, hU, bl, b, s, hsel, hFE, hpart, u.tree.clusters_flatten_perm, hPE, hs' haroot, hz' haroot, htp,
    _, ?_, indexedBlocks_listIdx _ vec _ bl fun hb0 kp hkp => ?_⟩
  · rw [programsOnInput_run, List.map_map, List.getElem?_map, hi]
    simp only [Option.map_some, Function.comp_apply, postT]
    rw [Program.fanout_run, Program.comp_run, Program.comp_run, Program.comp_run, Program.comp_run, htp,
      projectSecond_run, projectFirst_run, projectSecond_run, relabelBlocks_run]
  · have hD : DE ≠ 0 := fun h0 => by
      have := hPE.1.2 h0
      rw [hb0] at this
      exact Bool.false_ne_true this
    obtain ⟨-, μ, -, -, hrest⟩ := hFE
    exact ((hrest hD).1 kp hkp).1

end Route

end SymPlGH.Paper.EntryForm
