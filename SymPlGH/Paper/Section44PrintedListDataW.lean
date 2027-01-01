module

public import SymPlGH.Paper.Section44PrintedListData
public import SymPlGH.Paper.Section44CutTabLayout
public import SymPlGH.Paper.Section44ShapeTargets
public import SymPlGH.Paper.Section44FixLenMonotone
public import SymPlGH.Paper.Section44PrintedPeriod
public import SymPlGH.Paper.Section44GradedRealizationPrinted
public import SymPlGH.Paper.Section44PrintedRowsCut
public import SymPlGH.Paper.Section44ConnectingWires
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeReq
public import SymPlGH.Paper.Section44WithinVB1Cut
public import SymPlGH.Paper.Section44WithinVB1CutLayout
public import SymPlGH.Paper.Section44SlotSizes

/-!
# The listed data of the sorted odd branch at the stable length of Step 5 (Theorem 44.4)

The construction of the listed data of the sorted odd branch from the column inputs
(`oddListData_of_inputs_printed`), with the generators of Step 5 at the stable length `m = len_ia`
of the printed sharp sequence (`SumGenAllPrinted`) in place of the generators of the library: the
listed data at the stable length (`SkelSupplyQW`), with the skeleton bound `pairBndPrinted`, integers
`prmW x δ ia` computed from the bounds of the construction, and completed shapes within row 17 and the
printed rows on the grading part (`QPrinted`) (`oddListData_of_inputs_printedW`).

* `prmW`: the integers of the listed data at the stable index `ia`;
* `OddListDataPW`: the data the branch lists at the stable length;
* `ansLenPaper_le3`: the answer row grows with its three lengths.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language
open SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Paper.CandidateSize SymPlGH.Paper.PrintedRows

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-- **The answer row grows with its three lengths.** -/
theorem ansLenPaper_le3 {lp lp' S S' W W' : ℕ} (hp : lp ≤ lp') (hS : S ≤ S') (hW : W ≤ W') :
    ansLenPaper lp S W ≤ ansLenPaper lp' S' W' := by
  unfold ansLenPaper
  have h1 : (lp + 4) * (S + 2) ≤ (lp' + 4) * (S' + 2) := by gcongr
  have h2 := Loops.Cut.redB_mono h1
  have h3 := pow_le_pow_of_pos (Nat.succ_pos _) (Nat.add_le_add_right hW 2) (Nat.add_le_add_right h1 2)
  gcongr

/-- **The plain wires of the memberships of a printed certificate** (Table 44.lengths; Table F.oddweight, row 22):
`max (l_fix, l_cj (λ + 2 n_cmp + 6))` at `λ = len_{n_rk + β}`, a bound of its own apart from the length of the
generators (row 25). -/
def reqLenPrinted (n ℓ : ℕ) : ℕ := max (lFix n ℓ) (lCj n ℓ * (lenListed n ℓ + 2 * nCmp n + 6))

/-- **The letter lists of the requests of a printed certificate** have at most `reqLenPrinted n ℓ` letters. -/
theorem reqList_length_le_printed {n ℓ : ℕ} {s : Shape} {g : GPart} {lay : Cols.ColsLayout}
    (hl : s.layout Cols.ColsLayout = some lay)
    (h : MemRows (lFix n ℓ) (lCj n ℓ * (lenListed n ℓ + 2 * nCmp n + 6)) s g lay) :
    ∀ m ∈ reqList s g, m.1.length ≤ reqLenPrinted n ℓ ∧ m.2.1.length ≤ reqLenPrinted n ℓ :=
  reqList_length_le hl h

/-- The word length of the listed data at the stable index `ia`: the larger of the library's and the
leaves `len_ia + 2n_cmp + 6` of the generators. -/
def prmDG (x : OddInts) (δ ia : ℕ) : ℕ := max (oddQLenP paperLengthsP x) (lenSeq x.1 δ ia + 2 * nCmp x.1 + 6)

/-- The count of the declared slots and of at most `genCountP` generators. -/
def prmCnt (x : OddInts) (δ ia : ℕ) : ℕ := oddGensN x.1 x.2.1 + 2 * x.2.1 + genCountP x.1 (lenSeq x.1 δ ia)

/-- The skeleton integers at the stable index `ia`. -/
def prmSkel (x : OddInts) (δ ia : ℕ) : SkelInts :=
  (2 * oddTableQ x.1 x.2.1, oddDimP (oddTableQ x.1 x.2.1), oddTableK (oddTableQ x.1 x.2.1), prmDG x δ ia,
    prmCnt x δ ia)

/-- The bound of the appended slots and the further identities of the completion. -/
@[irreducible] def prmExtra (x : OddInts) (δ ia : ℕ) : ℕ :=
  oddExtB (pairBndPrinted x.1 δ (prmSkel x δ ia)) (oddLitN x.1 x.2.1 x.2.2.1)
    (oExtNP paperLengthsP x (pairBndPrinted x.1 δ (prmSkel x δ ia)) (oddNSXP paperLengthsP x))

/-- **The integers of the listed data at the stable index `ia`**: the chains, dimensions and reference
of the integers `x`, the word length `prmDG`, the count `prmCnt`, the literal bound of `x` and the
bound `prmExtra` of the completion. -/
def prmW (x : OddInts) (δ ia : ℕ) : PairInts :=
  (2 * oddTableQ x.1 x.2.1, oddDimP (oddTableQ x.1 x.2.1), oddTableK (oddTableQ x.1 x.2.1), prmDG x δ ia,
    prmCnt x δ ia, x.2.2.2.2.1, prmExtra x δ ia)

theorem prmW_dG (x : OddInts) (δ ia : ℕ) :
    (prmW x δ ia).2.2.2.1 = max (oddQLenP paperLengthsP x) (lenSeq x.1 δ ia + 2 * nCmp x.1 + 6) := rfl

theorem prmW_cnt (x : OddInts) (δ ia : ℕ) :
    (prmW x δ ia).2.2.2.2.1 = oddGensN x.1 x.2.1 + 2 * x.2.1 + genCountP x.1 (lenSeq x.1 δ ia) := rfl

theorem prmW_lit (x : OddInts) (δ ia : ℕ) : (prmW x δ ia).2.2.2.2.2.1 = x.2.2.2.2.1 := by
  unfold prmW
  rfl

theorem prmW_extra (x : OddInts) (δ ia : ℕ) : (prmW x δ ia).2.2.2.2.2.2 = prmExtra x δ ia := by
  unfold prmW
  rfl

theorem prmW_skel (x : OddInts) (δ ia : ℕ) : (prmW x δ ia).skel = prmSkel x δ ia := by
  unfold prmW
  rfl

theorem prmW_dG' (x : OddInts) (δ ia : ℕ) : (prmW x δ ia).2.2.2.1 = prmDG x δ ia := by
  unfold prmW
  rfl

theorem prmExtra_eq (x : OddInts) (δ ia : ℕ) :
    prmExtra x δ ia = oddExtB (pairBndPrinted x.1 δ (prmW x δ ia).skel) (oddLitN x.1 x.2.1 x.2.2.1)
      (oExtNP paperLengthsP x (pairBndPrinted x.1 δ (prmW x δ ia).skel) (oddNSXP paperLengthsP x)) := by
  rw [prmW_skel]
  unfold prmExtra
  rfl

section List

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The data the sorted odd branch lists at the stable length of Step 5**: as `OddListDataP`, with
the listed data at a stable index of the printed sharp sequence (`SkelSupplyQW`) at some integers
`prm ia`, the skeleton bound `pairBndPrinted n δ` and the property `Qs` of the completed shapes. -/
def OddListDataPW (n δ : ℕ) (c : SheetCode) (w : PrimCert) (L : List ℝ) {d : MonoidalDagger C}
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Od : OddDetectorData d)
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
    (Q : CentralDuals Od.R.tcRangeCentralLetters)
    {ι : Type} [Fintype ι] (o : ι → (𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens)))
    [∀ κ, Fact (UnitProj (tcDagger Od.Xs Od.gens) (o κ))] (hs : ∀ κ, SimpleUnit (tcDagger Od.Xs Od.gens) (o κ))
    (hsep : CornerSep o) {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    (G : BimFunctor (tcDagger Od.Xs Od.gens) F) (g : GPart) (Qs : Shape → Prop) : Prop :=
  letI : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum o)) :=
    ⟨unitProj_oSum (fun _ => Fact.out) fun _ _ hne => hsep.orth hne⟩
  (∀ κ p, ∃ (i : Finset Od.Γ × Bool) (w' : incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o κ))
        (cmp (o κ) (incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)) ⟶
          (detectorPairSetup Od.R rows fin Q (hs κ)).remObjO id (detector_hasOrthSums sums)
            (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) i),
      IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o κ))) w') →
    ∃ prm : ℕ → PairInts,
      SkelSupplyQW (G.ranges.restrictFull (SymRange (tcDagger Od.Xs Od.gens) (oSum o))).ranges
        (sumRem hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
          (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj))
        (sumLetter hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id)
        id_zeroRangeOf
        (range_finiteDimensional (symDagger (tcDagger Od.Xs Od.gens) (oSum o)).toComplexDagger
          (sym_finiteDimensional (tc_finiteDimensional fin)))
        (sumDualRem hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
          (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)
          (fun p => (frobeniusConjugate (Od.chainTc p)).exactPairing))
        (sumLetterPair hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id).r
        (sumLetterPair hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id).s
        n δ prm (memWires n δ (lenListed n δ)) (pairBndPrinted n δ)
        (fun s => oddRV oddMoreW c w s (fillReq s g) && gpOK s (fillReq s g) && s.plainGensListed)
        (fun s => oddTests c w s (fillReq s g)) (fun s => fillReq s g) (ZetaEnv (tOf c w) L) Qs
        (fun ia Gs => SharpCover hsep (tc_finiteDimensional fin) (tc_hasOrthSums sums)
          (G.ranges.restrictFull (SymRange (tcDagger Od.Xs Od.gens) (oSum o)))
          (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
          (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)
          (fun p => (frobeniusConjugate (Od.chainTc p)).exactPairing) n δ ia Gs)

end List

/-- **Rule (VB1) at a completion of the cut table, with its bounds** (Section 41.4, *Within the bounds*, (VB1)):
the completion `s` of a skeleton at a stable index `ia ≤ printedIdx x.1 δ` reads a layout `lay` and has the clauses
`VB1Cut` of the cut table, with the slot bound `N₀` within `oN0P` at the skeleton bound `pairBndPrinted x.1 δ` of
the integers `prmW x δ ia`, the sizes within the larger of that bound and `oSlotXP`, the literal constants among the
literal states of the palette of the cyclic datum of `w`, and at most `oddLeafN x + 1` leaf rows. -/
def VB1CutAt (x : OddInts) (δ : ℕ) (c : SheetCode) (w : PrimCert) (g : GPart) (s : Shape) : Prop :=
  ∃ (lay : Cols.ColsLayout) (ia N₀ Sz nT : ℕ) (lits : List (List (List NumC))),
    s.fillUniv.layout Cols.ColsLayout = some lay ∧ ia ≤ printedIdx x.1 δ ∧ VB1Cut c w s g lay N₀ Sz lits nT ∧
    N₀ ≤ oN0P paperLengthsP x (pairBndPrinted x.1 δ (prmW x δ ia).skel) (oddNSXP paperLengthsP x) ∧
    Sz ≤ max (pairBndPrinted x.1 δ (prmW x δ ia).skel)
      (oSlotXP paperLengthsP x (pairBndPrinted x.1 δ (prmW x δ ia).skel) (oddNSXP paperLengthsP x)) ∧
    (∀ l ∈ lits, ∃ cc, cycOf c w = some cc ∧ l ∈ (oddPal cc).map fun p => p.2.2) ∧ nT ≤ oddLeafN x + 1

/-- **The printed rows and rule (VB1) of the completions of the cut table**, from the property of the listed data
at the cut table: the printed rows `QP` from its first five clauses, and `VB1CutAt` from its clauses of (VB1) when the
generators of the whole category of the completion are those of its plain calculus. -/
theorem vb1CutAt_of_cut {x : OddInts} {δ : ℕ} {c : SheetCode} {w : PrimCert} {g : GPart} {ia N₀ Sz nT : ℕ}
    {lits : List (List (List NumC))} {P₁ P₂ P₃ P₄ : Shape → Cols.ColsLayout → Prop} {QP : Shape → Prop}
    (hqp : ∀ s, (∃ lay, s.fillUniv.layout Cols.ColsLayout = some lay ∧ P₁ s lay ∧ P₂ s lay ∧ P₃ s lay ∧ P₄ s lay) →
      QP s)
    (hia : ia ≤ printedIdx x.1 δ)
    (hN : N₀ ≤ oN0P paperLengthsP x (pairBndPrinted x.1 δ (prmW x δ ia).skel) (oddNSXP paperLengthsP x))
    (hSz : Sz ≤ max (pairBndPrinted x.1 δ (prmW x δ ia).skel) (oSlotXP paperLengthsP x (pairBndPrinted x.1 δ (prmW x δ ia).skel) (oddNSXP paperLengthsP x)))
    (hl : ∀ l ∈ lits, ∃ cc, cycOf c w = some cc ∧ l ∈ (oddPal cc).map fun p => p.2.2)
    (hn : nT ≤ oddLeafN x + 1) (s : Shape)
    (h : ∃ lay, s.fillUniv.layout Cols.ColsLayout = some lay ∧ P₁ s lay ∧ P₂ s lay ∧ P₃ s lay ∧ P₄ s lay ∧
      (SymPlGH.Paper.PrintedRows.CatSharp s → VB1Cut c w s g lay N₀ Sz lits nT)) :
    SymPlGH.Paper.PrintedRows.CatSharp s → QP s ∧ VB1CutAt x δ c w g s := by
  obtain ⟨lay, h1, h2, h3, h4, h5, h6⟩ := h
  exact fun hcs => ⟨hqp s ⟨lay, h1, h2, h3, h4, h5⟩, lay, ia, N₀, Sz, nT, lits, h1, hia, h6 hcs, hN, hSz, hl, hn⟩

section Core

attribute [local irreducible] oddExtB oExtNP oNMP pairBndPrinted oddNSXP genSizeP memWires genCountP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

set_option maxHeartbeats 3200000 in
/-- **The listed data of the sorted odd branch from the column inputs at the stable length of Step 5**
(Theorem 44.4, Steps 3 and 4; Table 45.bounds, rows 17 and 19): as the construction of the library at
the lengths `paperLengthsP`, with the relations taken up to `ℓ_p = max{4, (3u′ + 2)(2k − 1)}`,
`u′ = 2^N w′` at half the leaf bound `2w′`, and a table of columns whose representatives have depth
`< N`; the bounds of the construction at `ℓ_p` are within those of the library. -/
theorem oddListData_of_inputs_printedW (hSG : SumGenAllPrinted.{u, v}) (x : OddInts) (c : SheetCode) (w : PrimCert) (L : List ℝ)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Od : OddDetectorData d)
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
    (Q : CentralDuals Od.R.tcRangeCentralLetters)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    (I : OddColumnInputs x c w Od G) (hk : F.k ≤ oddTableK (oddTableQ x.1 x.2.1)) (hk0 : 0 < F.k)
    (hΓ : Fintype.card Od.Γ ≤ 2 * oddTableQ x.1 x.2.1) (hmom : NormMoments w) (hwn : w.n ≤ x.1)
    (hcexp : NormCExp w) (hm : I.m ≤ oddLeafN x) (hx : OddFitsP paperLengthsP x) (hne : 𝟙 (𝟙_ C) ≠ 0) {w' : ℕ}
    (hw2 : x.2.2.1 = 2 * w') (hw3 : w' = 3 * 2 ^ I.cc.1) (hxn : x.1 = w.n)
    (hleg : ∀ b, Fintype.card (I.Gw.obj (I.D.letter b)).bim.ι ≤ oddTableK (oddTableQ x.1 x.2.1) * oddTableQ x.1 x.2.1) :
    ∃ (J : Type) (_ : Fintype J)
      (o : J → (𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens)))
      (_ : ∀ κ, Fact (UnitProj (tcDagger Od.Xs Od.gens) (o κ)))
      (hs : ∀ κ, SimpleUnit (tcDagger Od.Xs Od.gens) (o κ)) (hsep : CornerSep o),
      Fintype.card J ≤ oddTableK (oddTableQ x.1 x.2.1) ∧
      ((∀ κ (w' : List Od.Γ), Fintype.card ((tcRealization Od G).ranges.obj
          (cmpRange (o κ) (listObj (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) w'))).bim.ι ≤
            oddDimP (oddTableQ x.1 x.2.1) ^ w'.length * oddTableK (oddTableQ x.1 x.2.1)) →
        ∃ g : GPart, OddListDataPW x.1 (printedPeriodOf I.cc.1) c w L rows fin Od sums Q o hs hsep (tcRealization Od G) g
          (fun s => SymPlGH.Paper.PrintedRows.CatSharp s → QPrinted x.1 (printedPeriodOf I.cc.1) g s ∧
            VB1CutAt x (printedPeriodOf I.cc.1) c w g s)) := by
  have : ∀ j, Fact (UnitProj (naturalDagger Od.Xs) ((oddUs (Od := Od) rows fin).o j)) :=
    fun j => ⟨((oddUs (Od := Od) rows fin).simple j).proj⟩
  have hmF : (oddUs (Od := Od) rows fin).m ≤ F.k := unitSplit_m_le (G.toNatural Od.Xs) _
  refine ⟨{i // oddOrg rows fin I.W i = i}, inferInstance,
    fun c => tcUnit (gens := Od.gens) ((oddUs (Od := Od) rows fin).o c.1),
    fun c => ⟨(simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1)).proj⟩,
    fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1),
    cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W),
    (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact hmF.trans hk), fun hw => ?_⟩
  -- the integers of the code
  have hJk : Fintype.card {i // oddOrg rows fin I.W i = i} ≤ oddTableK (oddTableQ x.1 x.2.1) :=
    (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact hmF.trans hk)
  have hkp : oddTableK (oddTableQ x.1 x.2.1) ≤ oddDimP (oddTableQ x.1 x.2.1) := le_max_left _ _
  -- the listed generators at the sum of the corners
  have hq1 : 1 ≤ oddTableQ x.1 x.2.1 := by
    have h0 : I.cc.2.2.1 ≠ 0 := I.nz.out
    have h4 : I.cc.2.2.1 ^ 4 = w.n ^ 4 := by
      rw [← I.q₀_eq]
      exact I.hq.symm
    have h1 : I.cc.2.2.1 ≤ x.1 := by
      rw [Nat.pow_left_injective (by norm_num) h4]
      exact hwn
    show 1 ≤ x.1 ^ 4
    exact Nat.one_le_pow _ _ (by omega)
  have hx1 : 0 < x.1 := by
    rcases Nat.eq_zero_or_pos x.1 with h | h
    · exfalso
      have h' : 1 ≤ x.1 ^ 4 := hq1
      rw [h] at h'
      norm_num at h'
    · exact h
  have hPn : oddDimP (oddTableQ x.1 x.2.1) ≤ nP x.1 := by
    refine max_le ?_ le_rfl
    have hK1 : 1 ≤ oddTableK (oddTableQ x.1 x.2.1) := Nat.one_le_pow _ _ (by omega)
    show oddTableK (oddTableQ x.1 x.2.1) ≤ (oddTableK (oddTableQ x.1 x.2.1) * oddTableQ x.1 x.2.1) ^ 3
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_self_pow (by norm_num) _)
  have hchain : ∀ q, Fintype.card ((tcRealization Od G).ranges.obj
      (incl (tcDagger Od.Xs Od.gens) (Od.chainTc q).obj)).bim.ι ≤ nP x.1 := fun q =>
    (card_ranges_le (tcRealization Od G) _).trans ((I.card_chain q).trans hPn)
  obtain ⟨ia, hia, hstab, Gs, E₀, hall, hGl, hGsN, hE₀, hcov⟩ := hSG d Od rows fin Q sums (oddUs rows fin)
    (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
    (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
    (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)) G x.1 (printedPeriodOf I.cc.1)
    hx1 hΓ hk0 hk hJk hchain
  have h1LP : 1 ≤ (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) :=
      (show (1 : ℕ) ≤ 4 by norm_num).trans (four_le_printedCutoff _ _)
  have hLP : (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) ≤ oL x :=
      printedCutoff_le_oL x hw2
  have hLPc : (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) ≤
      lCut x.1 (printedPeriodOf I.cc.1) := by
    rw [I.period_eq, hw3]
    exact printedCutoff_le_lCut x.1 I.cc.1
  have hd : oddD0P paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)))
      (2 * oddTableQ x.1 x.2.1 + 2) (lenSeq x.1 (printedPeriodOf I.cc.1) ia + 2 * nCmp x.1 + 6) ≤ (memWires x.1 (printedPeriodOf I.cc.1) (lenSeq x.1 (printedPeriodOf I.cc.1) ia)) :=
    (paperLengthsP_memValid.le_mem h1LP).trans (by
      unfold memWires
      exact memPaper_le_fix_cut hLPc h1LP (oddTableQ x.1 x.2.1) (lPre x.1 (printedPeriodOf I.cc.1)) _)
  -- the graded realization at the sum of the corners, with the nonzero cut letters as input letters
  have hG : ∀ X Y, ∀ f ∈ listedGens Gs X Y, wleaves X + wleaves Y ≤ (lenSeq x.1 (printedPeriodOf I.cc.1) ia + 2 * nCmp x.1 + 6) := by
    intro X Y f hf
    obtain ⟨i, hi, he⟩ := hf
    have h := hGl Gs[i] (List.getElem_mem hi)
    rw [he] at h
    exact h
  let hdecN : DecidablePred fun t : CLu Od (allBridges I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
      (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) =>
      NZc I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t := Classical.decPred _
  let hfinZ : Fintype {t : CLu Od (allBridges I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
      (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) //
      ¬ NZc I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t} :=
    @Subtype.fintype _ _ (fun a => @instDecidableNot _ (hdecN a)) _
  let hfinJ : Fintype {t : CLu Od (allBridges I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
      (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) //
      NZc I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t} := Subtype.fintype _
  obtain ⟨fac, hfac, hfacB, hfacN, GR, hbrg, hU0, hL0, hB0, hA0, hcU, hc_l, hcB, hcA, eJ, hZv, Tr, Gr, hGr0, hGradd,
      hvG, hWU, hWL, hWB, hWA, hdS0, hdB0, hdA0⟩ :=
    (exists_detGRP_printed paperLengthsP_valid paperLengthsP_memValid) Od rows fin Q sums I.W (oddUs rows fin)
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)))
      (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs))) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
      (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
      (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W))
      (hmF.trans hk) (unitSplit_m_pos hne _) (four_le_printedCutoff _ _) (a' := 2 * oddTableQ x.1 x.2.1 + 2) (q :=
          oddTableQ x.1
          x.2.1) hq1 hΓ (by omega)
      (listedGens Gs) hall hG hd
      (J := {t : CLu Od (allBridges I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
        (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) //
          NZc I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
            (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t}) le_rfl
      (fun t => cutOrg I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t.1)
      (fun t => toksOf I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t.1)
      (toksOf_fits_actual I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (oddOrg_comp rows fin I.W) _)
      (fun t => toksOf_length_le I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (hmF.trans hk) t.1)
      (fun c c' h => organizers_unreachable (hΛ := paperLengthsP_valid) (hMem := paperLengthsP_memValid) rows fin I.W
        c c' h)
      (G.toNatural Od.Xs) (p := oddDimP (oddTableQ x.1 x.2.1)) (kr := oddTableK (oddTableQ x.1 x.2.1))
      (fun u => by
        change Fintype.card (G.obj (I.W.U u).obj).bim.ι ≤ _
        rw [I.letter_eq u, card_eq_of_iso (I.ψ _)]
        exact I.card_letter (!u)) (fun q => I.card_chain q) hk
      (card_detGl_le Od rows fin Q sums (oddUs rows fin) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
        (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
        (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)) G
        (n := 2 * oddTableQ x.1 x.2.1) hΓ hk hJk hkp hw)
  -- the graded table at the cut letters
  let _ : Fintype GR.inp.ι := GR.inp_fin
  have : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum fun c : {i // oddOrg rows fin I.W i = i} =>
      tcUnit (gens := Od.gens) ((oddUs (Od := Od) rows fin).o c.1))) :=
    ⟨unitProj_oSum (fun c => (simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1)).proj) fun _ _ hne =>
      (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)).orth hne⟩
  obtain ⟨RT, hdep⟩ := I.exists_realTable_depth_lt
  have hO2 : 2 ≤ (natOuter Od G (fun b => I.Gw.obj (I.D.letter b)) (gOb Od
      (oSum fun c : {i // oddOrg rows fin I.W i = i} => tcUnit (gens := Od.gens) ((oddUs (Od := Od) rows fin).o c.1))
      (detR Od rows fin Q sums (oddUs rows fin) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
        (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
        (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)))
      (detD Od rows fin Q sums (oddUs rows fin) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
        (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
        (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)))
      Gs GR.gc GR.inp (brObs Od (allBridges I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
        (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W)
          (oddOrg_fix rows fin I.W))))).length := by
    simp
  -- the inputs of the graded table at the cut letters
  have hZ : ∀ y, widen (GR.inp.Z y) = natUnit Od (((I.W.toLetterData.setting (oddUs rows fin)
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)))).inCorner
        _ (toksOf I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
          (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (eJ y).1)
        (toksOf_fits_actual I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
          (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (oddOrg_comp rows fin I.W)
          _ (eJ y))).obj) :=
    fun y => (congrArg widen (hZv y).1).trans rfl
  -- the word length of the branch
  have hAnsQ : Loops.Cut.ansD0P paperLengthsP.toOddLengths (oK x) (oL x) (oAP x) (oDA x) ≤ (oddParamsP paperLengthsP
      x).2.2.2.1 :=
    ((ansD0_le_oddQLen₀P paperLengthsP) x).trans ((oddQLen₀_le_oddQLenP paperLengthsP) x)
  have hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ (prmW x (printedPeriodOf I.cc.1) ia).2.2.2.1 := fun g hg
      => by
    rw [← wleaves_eq_length, ← wleaves_eq_length, prmW_dG]
    exact (hGl g hg).trans (le_max_right _ _)
  -- the declared slots and the count of the generators
  have hncc : I.cc.2.2.1 ≤ x.1 := by
    have h4 : I.cc.2.2.1 ^ 4 = w.n ^ 4 := by
      rw [← I.q₀_eq]
      exact I.hq.symm
    rw [Nat.pow_left_injective (by norm_num) h4]
    exact hwn
  have hcnt : (oddDecl I.cc I.iota).length + Gs.length ≤ (prmW x (printedPeriodOf I.cc.1) ia).2.2.2.2.1 := by
    have hg := length_oddGens_le hmom hwn I.cc_eq I.period_eq.symm
    rw [length_oddDecl, prmW_cnt, ← I.period_eq]
    exact Nat.add_le_add (Nat.add_le_add_right hg _) hGsN
  have hDecQ : oDeclX x ≤ (oddParamsP paperLengthsP x).2.2.2.1 := (declDim_le_oddQLenP paperLengthsP) x
  have hLitN : ∀ g ∈ oddGens I.cc, tyNorm (.list (.list Prog.numT)) (oddPalState I.cc g).2.2 ≤
      oddLitN x.1 x.2.1 x.2.2.1 := fun g hg =>
    (tyNorm_oddPalState_le_oddLitX I.cc hncc I.period_eq.symm g hg).trans (le_oddLitN x)
  have hWd : ∀ h ∈ oddDecl I.cc I.iota, h.Within (prmW x (printedPeriodOf I.cc.1) ia).2.2.2.1 (prmW x (printedPeriodOf I.cc.1) ia).2.2.2.2.2.1 := by
    rw [prmW_dG, prmW_lit]
    exact within_oddDecl_of_inputs I.cc I.iota I.iota_boxed hncc I.period_eq.symm (hDecQ.trans (le_max_left _ _))
      fun g hg => (hLitN g hg).trans hx.litN_le
  have hWN : ∀ h ∈ oddDecl I.cc I.iota, h.Within (prmW x (printedPeriodOf I.cc.1) ia).2.2.2.1 (oddLitN x.1 x.2.1 x.2.2.1) := by
    rw [prmW_dG]
    exact within_oddDecl_of_inputs I.cc I.iota I.iota_boxed hncc I.period_eq.symm (hDecQ.trans (le_max_left _ _)) hLitN
  -- the realized sizes of the letters of the cut table
  have hk1 : 0 < oK x := oddTableK_pos _
  have hDS : max 1 (oP x) ^ (2 * oK x + 1) * oK x ≤ oDmP paperLengthsP x := ((le_oddDmSP paperLengthsP) hk1).trans
      (le_max_right _ _)
  have hPB := le_inBound (p := oP x) hk1
  have hpt : ∀ u, Fintype.card ((G.toNatural Od.Xs).obj (I.W.U u)).bim.ι ≤ oP x := fun u => by
    change Fintype.card (G.obj (I.W.U u).obj).bim.ι ≤ _
    rw [I.letter_eq u, card_eq_of_iso (I.ψ _)]
    exact I.card_letter (!u)
  have hDZ : ∀ y, Fintype.card ((natReal Od G).obj (widen (GR.inp.Z y))).bim.ι ≤
      max 1 (oP x) ^ (2 * oK x + 1) * oK x := by
    intro y
    rw [(hZv y).1]
    refine (card_natReal_flat_le G Od _ _ _ _).trans ((card_inCorner_le (G.toNatural Od.Xs) _ _ (fun t => by
      rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
      exacts [hpt u, I.card_chain s]) hk _ _).trans ?_)
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (le_max_right 1 _) _).trans
      (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _))
        (toksOf_length_le I.W (oddUs rows fin) _ _ _ _ (hmF.trans hk) _)))
  have hdimL : ∀ c ∈ bimDims (tcSymReal Od G _) _ _ (zeroRangeOf _), c ≤ oDmP paperLengthsP x :=
    bimDims_le_of_gl (tcSymReal Od G _) _ _ (zeroRangeOf _) id_zeroRangeOf (fun l =>
      (card_detGlT_le Od rows fin Q sums (oddUs rows fin) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
        (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
        (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)) G
        (n := 2 * oddTableQ x.1 x.2.1) hΓ hk hJk hkp hw l).trans (le_max_left _ _))
  have hdimO := card_natOuter_le Od G _ _ _ Gs GR.gc GR.inp (fun b => I.Gw.obj (I.D.letter b))
    (allBridges I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
      (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) (Dm := oDmP paperLengthsP x)
    (fun b => (I.card_letter b).trans (hPB.1.trans hDS))
    (fun o ho => (card_objV_le Od G _ _ _ Gs GR hDZ o ho).trans
      (max_le ((oddDmSL_le hLP h1LP _ _).trans (le_max_right _ _)) hDS))
    (fun i => by
      have h := card_allBridges_le G Od I.W.toLetterData (oddUs rows fin)
        (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W)
        (oddOrg_fix rows fin I.W) (fun t => by
          rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
          exacts [hpt u, I.card_chain s]) hk (hmF.trans hk) i
      exact ⟨h.1.trans (hPB.2.2.trans hDS), h.2.trans (hPB.2.2.trans hDS)⟩)
  have hkD : F.k ≤ oDmP paperLengthsP x := hk.trans (hPB.2.1.trans hDS)
  -- the factors and the simple units within the integers of the code
  have hm1 : (oddUs (Od := Od) rows fin).m ≤ oK x := hmF.trans hk
  have hnF : (FactorsC.fac GR.gc.Φ).length ≤ oNF x := by
    rw [GR.fac_eq]
    exact (length_sumFac_le hfac).trans (Nat.mul_le_mul_right _ hJk)
  have hfB : ∀ f ∈ FactorsC.fac GR.gc.Φ, f ≤ oFB x := by
    rw [GR.fac_eq]
    exact fun f hf => (le_of_mem_sumFac hfacB f hf).trans (facBound_le_cut hLP h1LP)
  have hNS := (oddNSL_le hLP h1LP _ _ _ _ _ _).trans ((le_oddNSXP paperLengthsP) x ((Fintype.card_subtype_le (fun t :
      CLu Od (allBridges I.W.toLetterData (oddUs rows fin)
        (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) =>
      NZc I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W)
        (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t)).trans
    (card_CLu_le Od _ ((card_allBridges_I Od I.W.toLetterData (oddUs rows fin) _ _ _ _).le.trans hm1))) hΓ)
  have hGd : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ (prmW x (printedPeriodOf I.cc.1) ia).2.2.2.1 := fun g hg => by
    rw [← wleaves_eq_length, ← wleaves_eq_length, prmW_dG]
    exact (hGl g hg).trans (le_max_right _ _)
  -- the bounds of the carried graded data
  have hW1 : 1 ≤ Loops.Cut.oddWP paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff
      (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) (2 * oddTableQ x.1 x.2.1 + 2) :=
    le_max_of_le_right (le_max_of_le_right (by omega))
  have hnr : ∀ r : Rule GR.gc.Φ.n, r.Legal GR.gc.Φ → (r.lhs GR.gc.Φ).length ≤ paperLengthsP.side
      (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK
          (oddTableQ x.1 x.2.1))) := fun r _ =>
    length_lhs_le_sideP (paperLengthsP_valid.two_le_side _ _) (paperLengthsP_valid.facBound_le_side h1LP)
      (fun f hf => by
        rw [GR.fac_eq] at hf
        obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hf
        exact hfacB _ f hj) r
  have hdUp : oddTableU (oddTableQ x.1 x.2.1) x.2.1 w' + 1 ≤
      oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1 + 4 := by
    have := Nat.mul_le_mul_left (2 ^ oddTableN (oddTableQ x.1 x.2.1) x.2.1) (show w' ≤ x.2.2.1 by omega)
    unfold oddWordLen oddTableU at *
    omega
  have hAnsQ' := (ansD0P_paper_le le_rfl hLP h1LP le_rfl le_rfl
    (a := (2 * oddTableQ x.1 x.2.1 + 2)) (d := oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1)).trans hAnsQ
  have hWcut : Loops.Cut.oddWP paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU
      (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) (2 * oddTableQ x.1 x.2.1 + 2) ≤
      Loops.Cut.oddWP paperLengthsP.toOddLengths (oK x) (oL x) (oAP x) := oddWP_paper_le le_rfl hLP h1LP le_rfl
  have hScut : paperLengthsP.word (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU (oddTableQ x.1 x.2.1)
      x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) ≤ paperLengthsP.word (oK x) (oL x) := word_le_cut hLP h1LP
  have h3u : 3 * oddTableU (oddTableQ x.1 x.2.1) x.2.1 w' ≤ lPre x.1 (printedPeriodOf I.cc.1) := by
    rw [I.period_eq, hw3]
    exact three_oddTableU_le_lPre x.1 I.cc.1
  have hWa : Loops.Cut.oddWP paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) (2 * (oddTableQ x.1 x.2.1) + 2) ≤
      max (conjLen (oddTableK (oddTableQ x.1 x.2.1)) (lCut x.1 (printedPeriodOf I.cc.1)) (oddTableQ x.1 x.2.1)) (relLenClosed (oddTableK (oddTableQ x.1 x.2.1)) (lCut x.1 (printedPeriodOf I.cc.1))) := by
    show max (2 * gradeWireLen (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) + (2 * (oddTableQ x.1 x.2.1) + 2) + 1)
        (max (relLenClosed (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) - 1 + 1) (relLenClosed (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) - 1 + 1)) ≤ _
    have := gradeWireLen_le (k := (oddTableK (oddTableQ x.1 x.2.1))) le_rfl hLPc
    have := relLenClosed_le (k := (oddTableK (oddTableQ x.1 x.2.1))) le_rfl hLPc h1LP
    unfold conjLen
    omega
  have hdA'' : ansLenPaper (3 * oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (paperLengthsP.word (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))))
      (Loops.Cut.oddWP paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) (2 * (oddTableQ x.1 x.2.1) + 2)) ≤ (memWires x.1 (printedPeriodOf I.cc.1) (lenSeq x.1 (printedPeriodOf I.cc.1) ia)) :=
    (ansLenPaper_le3 h3u (inStrLen_le le_rfl hLPc) hWa).trans
      ((membership_le_fixLen (oddTableK (oddTableQ x.1 x.2.1)) (lCut x.1 (printedPeriodOf I.cc.1)) (oddTableQ x.1 x.2.1) (lPre x.1 (printedPeriodOf I.cc.1)) (derLen (oddTableK (oddTableQ x.1 x.2.1)) (lCut x.1 (printedPeriodOf I.cc.1)) (inStrLen (oddTableK (oddTableQ x.1 x.2.1)) (lCut x.1 (printedPeriodOf I.cc.1))))
        (inStrLen (oddTableK (oddTableQ x.1 x.2.1)) (lCut x.1 (printedPeriodOf I.cc.1)))).2.2.2.2.trans
        (by unfold memWires; exact le_max_left _ _))
  have hLengths := hLd_cutTabP_of Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs
      rows fin) _ _ _ _ eJ
    (cutRz Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ _ (oddOrg_comp rows fin I.W) eJ hZ)
    (cutRz_unitary Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ _ (oddOrg_comp rows fin I.W)
      eJ hZ)
    (lcN_zero Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _)
    (gTab_hEq Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
      (natCarrierIso I) (natCarrierIso_unitary I))
    (fun y => Gr (cutOrg I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (eJ y).1)
      ((Tr _).cnt (edgeStr _ (toksOf I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
        (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)
          (eJ y).1)))) hvG
    id_zeroRangeOf hO2 RT hk0 (I.two_le_half hw2) (fun r hr => I.wd_length_le_half hw2 r.2 (hdep r hr))
    (OddColumnInputs.leaf_le_half hw2) (Loops.Cut.one_le_wrapLenP _ _ _ _) (Loops.Cut.wrapLenP_le_oddWP _ _ _ _)
    (max_le (Loops.Cut.relCL_le_oddWP _ _ _ _) (Loops.Cut.carCL_le_oddWP _ _ _ _)) hWU hWL
    (fun r h => (hWB r h).mono (le_max_left _ _)) (fun y => (hWA y).mono (le_max_right _ _)) (fun y => (hZv y).2)
    hnr hGl hd hdA''
  have hdM : memWires x.1 (printedPeriodOf I.cc.1) (lenSeq x.1 (printedPeriodOf I.cc.1) ia) ≤
      memWires x.1 (printedPeriodOf I.cc.1) (lenListed x.1 (printedPeriodOf I.cc.1)) :=
    memWires_mono _ _ (lenSeq_le_lenListed hia)
  have hsup := skelSupplyQ_cutTab_half Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ
    (cutRz Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ _ (oddOrg_comp rows fin I.W) eJ hZ)
    (cutRz_unitary Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ _ (oddOrg_comp rows fin I.W)
      eJ hZ)
    (lcN_zero Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _)
    (gTab_hEq Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
      (natCarrierIso I) (natCarrierIso_unitary I))
    (fun y => Gr (cutOrg I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (eJ y).1)
      ((Tr _).cnt (edgeStr _ (toksOf I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
        (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)
          (eJ y).1)))) hvG id_zeroRangeOf hO2 RT hk0 hw2 hdep (genSizeP x.1 (printedPeriodOf I.cc.1) (lenSeq x.1 (printedPeriodOf I.cc.1) ia)) _
          (prm := (prmW x (printedPeriodOf I.cc.1) ia)) (bnd := pairBndPrinted x.1 (printedPeriodOf I.cc.1)) L hGs hcnt hWd
    (cutTab_fits Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
      (natCarrierIso I) (natCarrierIso_unitary I) _ eJ _ _ _ _ _ hvG hU0 hL0 hB0 hA0
      (by show 0 < Fintype.card (Fin _); rw [Fintype.card_fin]; exact unitSplit_m_pos hne _))
    (oddOrg_comp rows fin I.W) _ (fun c => c.1) Subtype.val_injective _ Tr Gr hGr0 hGradd (fun _ => rfl)
    (fun _ => rfl) (le_printedCutoff (hmF.trans hk))
    (fun μ hμ => GenN.mono (cutTab_hgen Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I)
      (fun b => I.Gw.obj (I.D.letter b)) _
      (natCarrierIso I) (natCarrierIso_unitary I) _ eJ _ _ _ _ _ hvG (genAll_symMove _ hall) _ _
      (cutGens_nat Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I _ id_zeroRangeOf hO2 RT)
      hLengths μ hμ) hE₀)
    (W := Loops.Cut.oddWP paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)))
      (2 * oddTableQ x.1 x.2.1 + 2))
    (S := paperLengthsP.word (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))))
    (dA := oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1) hW1 (fun a i => (GR.wrap_len a).1.2 i)
    (fun a l i => ((GR.wrap_len a).2 l).2 i) (fun r h i => (GR.B_len r h).2 i) (fun y i => (GR.A_len y).2 i)
    (fun y => (hZv y).2) hdUp (by rw [← I.period_eq]; omega)
    (by rw [prmW_dG]; exact hAnsQ'.trans (le_max_left _ _))
    ((hN_cutTabP paperLengthsP_valid paperLengthsP_memValid) Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows
        fin) _ _ _ _ eJ _ _ _ _ _ hvG
        id_zeroRangeOf
      hO2 RT hk0
      ((sizes_cutTabP paperLengthsP_valid paperLengthsP_memValid) Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs
          rows fin) _ _ _ _ eJ _ _ _ _ _ hvG
          hm1
        (card_shape_le hΓ) hdimL hdimO hkD hnF hfB (GR.inp_card.trans hNS) hWcut hScut
        (fun a => ⟨(GR.wrap_len a).1.1.trans hNS, (GR.wrap_len a).1.2⟩)
        (fun a l => ⟨((GR.wrap_len a).2 l).1.trans hNS, ((GR.wrap_len a).2 l).2⟩)
        (fun r h => ⟨(GR.B_len r h).1.trans hNS, (GR.B_len r h).2⟩)
        (fun y => ⟨(GR.A_len y).1.trans hNS, (GR.A_len y).2⟩)
        (fun y => (hZv y).2))
      hmom hwn hm hk hm1 (by unfold oDA oQ oddWordLen; omega) (by unfold oDA; rw [← I.period_eq]; omega))
    (fun s₀ A₀ hF => (((norm_cutTabP paperLengthsP_valid paperLengthsP_memValid) Od G _ _ _ (zeroRangeOf _) Gs GR.gc
        GR.inp I (oddUs rows fin) _ _ _ _ eJ
    (cutRz Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ _ (oddOrg_comp rows fin I.W) eJ hZ)
    (cutRz_unitary Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ _ (oddOrg_comp rows fin I.W)
      eJ hZ)
    (lcN_zero Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _)
    (gTab_hEq Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
      (natCarrierIso I) (natCarrierIso_unitary I))
    (fun y => Gr (cutOrg I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (eJ y).1)
      ((Tr _).cnt (edgeStr _ (toksOf I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
        (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)
          (eJ y).1))))
      hvG id_zeroRangeOf hO2 RT hk0 (prm := (prmW x (printedPeriodOf I.cc.1) ia)) (bnd := pairBndPrinted x.1 (printedPeriodOf I.cc.1)) (N := oddNSXP paperLengthsP x)
        (dd := (prmW x (printedPeriodOf I.cc.1) ia).2.2.2.1) (LL := oddLitN x.1 x.2.1 x.2.2.1)
      ((sizes_cutTabP paperLengthsP_valid paperLengthsP_memValid) Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs
          rows fin) _ _ _ _ eJ _ _ _ _ _ hvG
          hm1
        (card_shape_le hΓ) hdimL hdimO hkD hnF hfB (GR.inp_card.trans hNS) hWcut hScut
        (fun a => ⟨(GR.wrap_len a).1.1.trans hNS, (GR.wrap_len a).1.2⟩)
        (fun a l => ⟨((GR.wrap_len a).2 l).1.trans hNS, ((GR.wrap_len a).2 l).2⟩)
        (fun r h => ⟨(GR.B_len r h).1.trans hNS, (GR.B_len r h).2⟩)
        (fun y => ⟨(GR.A_len y).1.trans hNS, (GR.A_len y).2⟩)
        (fun y => (hZv y).2))
      (cutTab_fits Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
        (natCarrierIso I) (natCarrierIso_unitary I) _ eJ _ _ _ _ _ hvG hU0 hL0 hB0 hA0
        (by show 0 < Fintype.card (Fin _); rw [Fintype.card_fin]; exact unitSplit_m_pos hne _))
      hmom hwn hcexp hm hk hm1 (by unfold oDA oQ oddWordLen; omega) (by unfold oDA; rw [← I.period_eq]; omega)
      (card_shape_le hΓ) hWN s₀ A₀ hF).trans
        (le_of_eq ((prmW_extra x (printedPeriodOf I.cc.1) ia).trans (prmExtra_eq x (printedPeriodOf I.cc.1) ia)).symm)))
    (memWires x.1 (printedPeriodOf I.cc.1) (lenListed x.1 (printedPeriodOf I.cc.1)))
    (fun μ hμ => by
      have h := (hLengths μ hμ).trans hdM
      exact ⟨(Nat.le_add_right _ _).trans h, (Nat.le_add_left _ _).trans h⟩)
    (max (pairBndPrinted x.1 (printedPeriodOf I.cc.1) (prmW x (printedPeriodOf I.cc.1) ia).skel) (oSlotXP paperLengthsP x (pairBndPrinted x.1 (printedPeriodOf I.cc.1) (prmW x (printedPeriodOf I.cc.1) ia).skel) (oddNSXP paperLengthsP x)))
    ((oddPal I.cc).map fun p => p.2.2) (le_max_left _ _)
    (fun s₀ A₀ hF sl hsl => by
      have k : sl.1 ≤ oSlotXP paperLengthsP x (pairBndPrinted x.1 (printedPeriodOf I.cc.1) (prmW x (printedPeriodOf I.cc.1) ia).skel) (oddNSXP paperLengthsP x) ∧
          sl.2.1 ≤ oSlotXP paperLengthsP x (pairBndPrinted x.1 (printedPeriodOf I.cc.1) (prmW x (printedPeriodOf I.cc.1) ia).skel) (oddNSXP paperLengthsP x) :=
        (slots_cutTabP paperLengthsP_valid paperLengthsP_memValid) Od G _ _ _ (zeroRangeOf _) Gs GR.gc
          GR.inp I (oddUs rows fin) _ _ _ _ eJ
          (cutRz Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ _ (oddOrg_comp rows fin I.W) eJ hZ)
          (cutRz_unitary Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ _ (oddOrg_comp rows fin I.W)
          eJ hZ)
          (lcN_zero Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _)
          (gTab_hEq Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
          (natCarrierIso I) (natCarrierIso_unitary I))
          (fun y => Gr (cutOrg I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
          (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (eJ y).1)
          ((Tr _).cnt (edgeStr _ (toksOf I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
          (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)
              (eJ y).1))))
          hvG id_zeroRangeOf hO2 RT hk0
          ((sizes_cutTabP paperLengthsP_valid paperLengthsP_memValid) Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs
              rows fin) _ _ _ _ eJ _ _ _ _ _ hvG
              hm1
          (card_shape_le hΓ) hdimL hdimO hkD hnF hfB (GR.inp_card.trans hNS) hWcut hScut
          (fun a => ⟨(GR.wrap_len a).1.1.trans hNS, (GR.wrap_len a).1.2⟩)
          (fun a l => ⟨((GR.wrap_len a).2 l).1.trans hNS, ((GR.wrap_len a).2 l).2⟩)
          (fun r h => ⟨(GR.B_len r h).1.trans hNS, (GR.B_len r h).2⟩)
          (fun y => ⟨(GR.A_len y).1.trans hNS, (GR.A_len y).2⟩)
          (fun y => (hZv y).2))
          hwn (by unfold oDA oQ oddWordLen; omega) (by unfold oDA; rw [← I.period_eq]; omega) hWN s₀ A₀ hF sl hsl
      exact ⟨k.1.trans (le_max_right _ _), k.2.trans (le_max_right _ _)⟩)
    (fun p hp => List.mem_map_of_mem hp)
    (wd_length_le_lRep I RT hxn hdep (by rw [hw2, hw3, pow_succ]; ring)) (reps_length_le_nRep I RT hxn) hcU hc_l
  have hNrep : I.tabN ≤ nRep x.1 (printedPeriodOf I.cc.1) := by
    show oddTableN (oddTableQ x.1 x.2.1) x.2.1 ≤ _
    rw [I.period_eq]
    exact oddTableN_le_nRep x.1 I.cc.1
  have hwlen : ∀ g ∈ Gs, wlen g.1 + wlen g.2.1 ≤ (memWires x.1 (printedPeriodOf I.cc.1) (lenSeq x.1 (printedPeriodOf I.cc.1) ia)) := fun g hg => by
    have h1 := wlen_le_wleaves g.1
    have h2 := wlen_le_wleaves g.2.1
    have h3 := hGl g hg
    have h4 : 1 ≤ lCj x.1 (printedPeriodOf I.cc.1) := by unfold lCj conjLen; omega
    unfold memWires
    refine le_max_of_le_right ?_
    calc wlen g.1 + wlen g.2.1 ≤ (lenSeq x.1 (printedPeriodOf I.cc.1) ia) + 2 * nCmp x.1 + 6 := by omega
      _ ≤ lCj x.1 (printedPeriodOf I.cc.1) * ((lenSeq x.1 (printedPeriodOf I.cc.1) ia) + 2 * nCmp x.1 + 6) := Nat.le_mul_of_pos_left _ h4
  -- the printed rows on the grading part of the completed shapes
  have hm' : (oddUs (Od := Od) rows fin).m ≤ nuNum x.1 := hm1
  have hfacN' : (FactorsC.fac GR.gc.Φ).length ≤ nuNum x.1 ^ 2 := by
    rw [GR.fac_eq]
    exact hfacN.trans (Nat.pow_le_pow_left hm' 2)
  have h1C : 1 ≤ lCut x.1 (printedPeriodOf I.cc.1) := le_trans (by norm_num) (le_max_left 4 _)
  have hfacB' : ∀ o ∈ FactorsC.fac GR.gc.Φ, o ≤ lCut x.1 (printedPeriodOf I.cc.1) ^ (nuNum x.1 ^ 2) := by
    rw [GR.fac_eq]
    intro f hf
    refine (le_of_mem_sumFac hfacB f hf).trans ?_
    show max _ 1 ^ (oddTableK (oddTableQ x.1 x.2.1) ^ 2) ≤ _
    exact Nat.pow_le_pow_left (max_le hLPc h1C) _
  have hMwC : Loops.Cut.wrapLenP paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)))
      (2 * oddTableQ x.1 x.2.1 + 2) ≤ lCj x.1 (printedPeriodOf I.cc.1) := by
    show 2 * gradeWireLen (oddTableK (oddTableQ x.1 x.2.1))
        (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) +
        (2 * oddTableQ x.1 x.2.1 + 2) + 1 ≤ _
    rw [wrapLen_eq_conjLen]
    exact conjLen_le_cut hLPc _
  have hRel := relLenClosed_le (k := oddTableK (oddTableQ x.1 x.2.1)) le_rfl hLPc h1LP
  have hRel2 : 2 ≤ relLenClosed (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) := two_le_relLen _ _ _ _
  have hMrR : max (paperLengthsP.relCL (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) + 1)
      (paperLengthsP.carCL (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) + 1) ≤
      lRel x.1 (printedPeriodOf I.cc.1) := by
    show max (relLenClosed (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) - 1 + 1)
      (relLenClosed (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) - 1 + 1) ≤
      relLenClosed (oddTableK (oddTableQ x.1 x.2.1)) (lCut x.1 (printedPeriodOf I.cc.1))
    omega
  have h1R : 1 ≤ lRel x.1 (printedPeriodOf I.cc.1) := by
    show 1 ≤ relLenClosed (oddTableK (oddTableQ x.1 x.2.1)) (lCut x.1 (printedPeriodOf I.cc.1))
    omega
  have hSG : paperLengthsP.word (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) ≤
      lGw x.1 (printedPeriodOf I.cc.1) :=
    (inStrLen_le le_rfl hLPc).trans (inStrLen_eq_lgw h1C).le
  have hfixB : memD0P (Loops.Cut.wrapLenP paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)))
      (2 * oddTableQ x.1 x.2.1 + 2))
      (max (paperLengthsP.relCL (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) + 1)
      (paperLengthsP.carCL (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) + 1))
      (paperLengthsP.side (oddTableK (oddTableQ x.1 x.2.1))
        (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))))
      (paperLengthsP.word (oddTableK (oddTableQ x.1 x.2.1))
        (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)))) 0 ≤
      lFix x.1 (printedPeriodOf I.cc.1) := by
    refine ((paperLengthsP_memValid.le_mem (k := oddTableK (oddTableQ x.1 x.2.1)) (a := 2 * oddTableQ x.1 x.2.1 + 2)
      (t := 0) h1LP).trans
      (memPaper_le_fix_cut hLPc h1LP (oddTableQ x.1 x.2.1) (lPre x.1 (printedPeriodOf I.cc.1)) 0)).trans ?_
    exact max_le le_rfl (by rw [Nat.mul_zero]; exact Nat.zero_le _)
  have hgenB : Loops.Cut.wrapLenP paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)))
      (2 * oddTableQ x.1 x.2.1 + 2) * (lenSeq x.1 (printedPeriodOf I.cc.1) ia + 2 * nCmp x.1 + 6) ≤
      lCj x.1 (printedPeriodOf I.cc.1) * (lenListed x.1 (printedPeriodOf I.cc.1) + 2 * nCmp x.1 + 6) :=
    Nat.mul_le_mul hMwC (by have := lenSeq_le_lenListed hia; omega)
  have hansB : ansLenPaper (3 * oddTableU (oddTableQ x.1 x.2.1) x.2.1 w')
      (paperLengthsP.word (oddTableK (oddTableQ x.1 x.2.1))
        (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))))
      (Loops.Cut.oddWP paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1))
        (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)))
        (2 * oddTableQ x.1 x.2.1 + 2)) ≤ lFix x.1 (printedPeriodOf I.cc.1) :=
    (ansLenPaper_le3 h3u (inStrLen_le le_rfl hLPc) hWa).trans
      (membership_le_fixLen (oddTableK (oddTableQ x.1 x.2.1)) (lCut x.1 (printedPeriodOf I.cc.1))
        (oddTableQ x.1 x.2.1) (lPre x.1 (printedPeriodOf I.cc.1))
        (derLen (oddTableK (oddTableQ x.1 x.2.1)) (lCut x.1 (printedPeriodOf I.cc.1))
          (inStrLen (oddTableK (oddTableQ x.1 x.2.1)) (lCut x.1 (printedPeriodOf I.cc.1))))
        (inStrLen (oddTableK (oddTableQ x.1 x.2.1)) (lCut x.1 (printedPeriodOf I.cc.1)))).2.2.2.2
  -- the printed dimensions of the outer letters
  have hp1 : 1 ≤ oddDimP (oddTableQ x.1 x.2.1) := (oddTableK_pos _).trans_le (le_max_left _ _)
  have hpow : ∀ {a b : ℕ}, a ≤ b → max 1 (oddDimP (oddTableQ x.1 x.2.1)) ^ a ≤ nP x.1 ^ b := fun {a b} hab => by
    rw [max_eq_right hp1]
    exact (Nat.pow_le_pow_left hPn _).trans (Nat.pow_le_pow_right (hp1.trans hPn) hab)
  have hwire : paperLengthsP.toOddLengths.wire (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) ≤
      gradeWireLen (nuNum x.1) (lCut x.1 (printedPeriodOf I.cc.1)) := gradeWireLen_le le_rfl hLPc
  have hside : paperLengthsP.toOddLengths.side (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) ≤
      ordLen (nuNum x.1) (lCut x.1 (printedPeriodOf I.cc.1)) := ordLen_le le_rfl hLPc h1LP
  have hword : paperLengthsP.toOddLengths.word (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) ≤
      lGw x.1 (printedPeriodOf I.cc.1) := hSG
  have hdS : ∀ a, Fintype.card ((natReal Od G).obj (widen (GR.gc.ltr a).g.s)).bim.ι ≤
        dGradeP x.1 (printedPeriodOf I.cc.1) ∧
      Fintype.card ((natReal Od G).obj (widen (GR.gc.ltr a).g.sb)).bim.ι ≤ dGradeP x.1 (printedPeriodOf I.cc.1) := by
    have h : letDimSL paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1))
        (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)))
        (oddDimP (oddTableQ x.1 x.2.1)) (oddTableK (oddTableQ x.1 x.2.1)) ≤ dGradeP x.1 (printedPeriodOf I.cc.1) := by
      unfold letDimSL letDimL dGradeP
      have := hpow hwire
      have hK : oddTableK (oddTableQ x.1 x.2.1) = nuNum x.1 := rfl
      omega
    exact fun a => ⟨((hdS0 a).1).trans h, ((hdS0 a).2).trans h⟩
  have hdB : ∀ r (h : r.Legal GR.gc.Φ), Fintype.card ((natReal Od G).obj (widen (GR.gc.Rs.B r h).X)).bim.ι ≤
      dRelP x.1 (printedPeriodOf I.cc.1) := fun r h => (hdB0 r h).trans (by
    unfold ruleDimSL dRelP
    exact Nat.mul_le_mul le_rfl (hpow ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hside) hwire).trans
      (le_max_left _ _))))
  have hdA : ∀ y, Fintype.card ((natReal Od G).obj (widen (GR.inp.A y).X)).bim.ι ≤
      dRelP x.1 (printedPeriodOf I.cc.1) := fun y => (hdA0 y).trans (by
    unfold inDimSL dRelP
    exact Nat.mul_le_mul le_rfl (hpow ((Nat.add_le_add_left (Nat.mul_le_mul hword hwire) _).trans
      (le_max_right _ _))))
  have hdZ : ∀ y, Fintype.card ((natReal Od G).obj (widen (GR.inp.Z y))).bim.ι ≤ nP x.1 ^ (2 * nuNum x.1 - 1) := by
    intro y
    rw [(hZv y).1]
    exact card_carriedFlat_printed Od G _ _ _ _ (card_inCorner_printed Od G _ _ (fun t => by
      rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
      exacts [hpt u, I.card_chain s]) hk hx1 _ _ (length_toksOf_printed rows fin Od G I _ hk _))
  have hdC := card_connWire_printed rows fin Od G I (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs))) hk
  have hqp := (qPrinted_cutTab Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ
    (cutRz Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ _ (oddOrg_comp rows fin I.W) eJ hZ)
    (cutRz_unitary Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ _ (oddOrg_comp rows fin I.W)
      eJ hZ)
    (lcN_zero Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _)
    (gTab_hEq Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
      (natCarrierIso I) (natCarrierIso_unitary I))
    (fun y => Gr (cutOrg I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (eJ y).1)
      ((Tr _).cnt (edgeStr _ (toksOf I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
        (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)
          (eJ y).1)))) hvG
      id_zeroRangeOf hO2 RT hk0 (oN0P paperLengthsP x (pairBndPrinted x.1 (printedPeriodOf I.cc.1)
        (prmW x (printedPeriodOf I.cc.1) ia).skel) (oddNSXP paperLengthsP x)) (I.two_le_half hw2) (fun r hr => I.wd_length_le_half hw2 r.2 (hdep r hr))
      (OddColumnInputs.leaf_le_half hw2) (RT.len_le.trans hNrep) hm' hfacN' hfacB'
      (Loops.Cut.one_le_wrapLenP _ _ _ _) (Loops.Cut.wrapLenP_le_oddWP _ _ _ _)
      (max_le (Loops.Cut.relCL_le_oddWP _ _ _ _) (Loops.Cut.carCL_le_oddWP _ _ _ _)) hWU hWL
      (fun r h => (hWB r h).mono (le_max_left _ _)) (fun y => (hWA y).mono (le_max_right _ _)) (fun y => (hZv y).2)
      hnr hGl hMwC hMrR h1R hSG hfixB hgenB hansB hcB hcA hleg hdS hdB hdZ hdA hdC)
  have h := SkelSupplyTAt.mono hsup (vb1CutAt_of_cut hqp hia le_rfl le_rfl (fun l hl => ⟨I.cc, I.cc_eq, hl⟩)
    (Nat.succ_le_succ hm))
  exact ⟨_, fun _ => ⟨prmW x (printedPeriodOf I.cc.1), ia, hia, hstab, oddDecl I.cc I.iota, Gs, hcov, hwlen, h⟩⟩

end Core

end SymPlGH.Decision.Compile.Bal.OddCol
