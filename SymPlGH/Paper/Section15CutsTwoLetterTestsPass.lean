module

public import SymPlGH.Paper.Section15CutsTwoLetterTestsCell
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellPasses
public import SymPlGH.Paper.Section15CutsClassCornerTests

/-!
# Clause (CU) at the cell: the scalars passing the embedded letters lie in `𝒞` of the two-letter tests

The tests of the cuts at the cell (`twoLetterTests`) live on the word of the square of the probe of a side, which is
four wire pairs `[wireDual, wire]`. A central element passing the first embedded letter passes the wire pair, read
unitarily from that letter (`ocut_oid_of_reading` with `fusedWireIso`), hence the four pairs
(`ocut_oid_append`), hence every bimodule map on them. So a scalar of the whole lifts passing the embedded letters lies
in `𝒞`, and with a projection of `𝒞` its product does too: the cuts of `𝒞` under the product cover every atom below
it (step 15.p.9.cuts, clause (CU)).

* `testScalar_of_realIdem`: an idempotent scalar with a realized cut of the empty word lies in `𝒞`;
* `testScalar_of_word_pass`: a scalar passing a word `p` lies in `𝒞` for tests on the words `(p ++ p) ++ (p ++ p)`;
* `ResolvedChargedData.ocut_oid_wirePair_of_letterCentralOn`: the scalars passing the embedded letters pass the wire
  pair at the bent datum;
* `RNatCell.twoLetterTests_word`: the word of each test is four wire pairs;
* `RNatCell.testScalar_twoLetterTests`: **a scalar passing the embedded letters lies in `𝒞`**;
* `RNatCell.testScalar_twoLetterTests_prod`, `RNatCell.exists_printedCut_twoLetterTests`: the product with a
  projection of `𝒞` lies in `𝒞`, and every atom below the product lies below a cut of `𝒞` under it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {T : LiftTests R laws}

open SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts

/-- **A central element passing a word passes every bimodule map on that word.** -/
theorem ocut_eq_rcut_of_oid {z : R.Reg → L.K} (hz : R.IsCentral z) {w : List (Fin R.letters)}
    (hi : ocut R z (oid laws w) = rcut laws z (oid laws w)) {P : R.OMap w w} (hP : R.OBimod laws P) :
    ocut R z P = rcut laws z P := by
  rw [← ocomp_oid_left laws P hP.1, ocut_ocomp, hi, ← rcut_ocomp hz _ _ hP]

/-- **A scalar of the whole lifts passing a word `p` lies in `𝒞`** for tests whose words are four copies of `p`. -/
theorem testScalar_of_word_pass {z : R.Reg → L.K} (hs : W.Scalar z) {p : List (Fin R.letters)}
    (hp : ocut R z (oid laws p) = rcut laws z (oid laws p)) (hw : ∀ i, T.word i = (p ++ p) ++ (p ++ p)) :
    TestScalar W T z := by
  have hp4 := ocut_oid_append hs.1 (ocut_oid_append hs.1 hp hp) (ocut_oid_append hs.1 hp hp)
  refine ⟨hs, fun i => ocut_eq_rcut_of_oid hs.1 ?_ (T.obimod i)⟩
  rw [hw i]
  exact hp4

/-- **A scalar of the whole lifts that is an idempotent with a realized cut of the empty word lies in `𝒞`** (step
15.p.9.cuts: every realisable central projection lies in `𝒞`, by the projection rule for the empty string), for tests
whose strand passes the realized idempotents of the empty word. -/
theorem testScalar_of_realIdem (Q : TestStrand T) (real : R.OMap [] [] → Prop)
    (hreal : ∀ i (J : R.OMap [] []), real J → R.OBimod laws J → ocomp laws J J = J → Q.Nat i J)
    {z : R.Reg → L.K} (hs : W.Scalar z) (hzz : R.prod z z = z) (hR : real (ocut R z (oid laws []))) :
    TestScalar W T z := by
  have hJb : R.OBimod laws (ocut R z (oid laws [])) := obimod_ocut hs.1 (obimod_oid laws [])
  have hJi : ocomp laws (ocut R z (oid laws [])) (ocut R z (oid laws [])) = ocut R z (oid laws []) := by
    rw [← ocut_ocomp, ocomp_oid_left laws _ hJb.1, ocut_ocut laws, hzz]
  exact testScalar_of_nat Q hs fun i => hreal i _ hR hJb hJi

/-- **Every atom of the whole lifts lies below an atom of the scalars passing the letters of a set**: the components
of that algebra are its atoms and sum to the unit, and an atom of the whole lifts absorbs or kills each of them. -/
theorem exists_scalarLetterAtom_ge (hW : W.Laws) (ls : Set (Fin R.letters)) (a : W.Atom) :
    ∃ c₀, (W.scalarLetterAlgebra hW ls).IsAtom c₀ ∧ R.prod a.1 c₀ = a.1 := by
  classical
  have hA : (W.scalarLetterAlgebra hW ls).letterCentralAlgebra ≤ centralMul laws :=
    LetterAlgebra.letterCentralAlgebra_le
  obtain ⟨S⟩ := exists_algebraComponents laws hA LetterAlgebra.adj_mem_letterCentralAlgebra
  have hmem : ∀ u, (W.scalarLetterAlgebra hW ls).mem (S.supp u) := fun u =>
    LetterAlgebra.leftMul_mem_letterCentralAlgebra.1 (S.mem u)
  have hsum : a.1 = ∑ u, R.prod a.1 (S.supp u) := by
    rw [← R.prod_sum_right, S.sum_eq, prod_unit_right' (laws := laws)]
  obtain ⟨u, hu⟩ : ∃ u, R.prod a.1 (S.supp u) = a.1 := by
    by_contra hno
    push Not at hno
    have h0 : ∀ u, R.prod a.1 (S.supp u) = 0 := fun u =>
      (atom_prod_cases a (hmem u).2 (S.star_eq u) (S.idem u)).resolve_left (hno u)
    rw [Finset.sum_congr rfl fun u _ => h0 u, Finset.sum_const_zero] at hsum
    exact a.2.2.2.2.1 hsum
  refine ⟨S.supp u, ⟨hmem u, S.star_eq u, S.idem u, S.ne_zero u, fun z hz _ hzz hcz => ?_⟩, hu⟩
  have hLzz : R.leftMul z * R.leftMul z = R.leftMul z := by rw [leftMul_mul_leftMul laws, hzz]
  rcases S.mul_idem_eq_zero_or hA u (LetterAlgebra.leftMul_mem_letterCentralAlgebra.2 hz) hLzz with e | e
  · left
    rw [← hcz]
    exact leftMul_injective laws (by rw [← leftMul_mul_leftMul laws, e, leftMul_zero])
  · right
    rw [← hcz]
    exact leftMul_injective laws (by rw [← leftMul_mul_leftMul laws, e])

/-- **Every cut of `𝒞` under a projection `k` of `𝒞` lies under `k c₀` for an atom `c₀` of the scalars passing the
letters of a set**, when every such atom lies in `𝒞`: below the cut lies an atom of the whole lifts, below an atom
`c₀` (`exists_scalarLetterAtom_ge`), and the cut, minimal in `𝒞`, lies below the element `k c₀` of `𝒞` that it meets
(`cut_le_corner`). So the cuts under `k` are those under the products `k c₀`. -/
theorem exists_scalarLetterAtom_printedCut [Fintype W.Atom] (hW : W.Laws) (ls : Set (Fin R.letters))
    (hall : ∀ c₀, (W.scalarLetterAlgebra hW ls).IsAtom c₀ → TestScalar W T c₀) {k e : R.Reg → L.K}
    (hk : TestScalar W T k) (hks : R.star k = k) (hkk : R.prod k k = k) (he : IsPrintedCutUnder W T k e) :
    ∃ c₀, (W.scalarLetterAlgebra hW ls).IsAtom c₀ ∧ IsPrintedCutUnder W T (R.prod k c₀) e := by
  obtain ⟨a, hae⟩ := exists_atom_le_printedCut he.1
  obtain ⟨c₀, hc₀, hac⟩ := exists_scalarLetterAtom_ge hW ls a
  have hcC : R.IsCentral c₀ := LetterAlgebra.IsAtom.isCentral hc₀
  have hkC : R.IsCentral k := hk.1.1
  have heC : R.IsCentral e := he.1.1.1.1
  have hz : TestScalar W T (R.prod k c₀) := testScalar_prod hk (hall c₀ hc₀)
  have hzs : R.star (R.prod k c₀) = R.prod k c₀ := by
    rw [star_prod laws, hks, LetterAlgebra.IsAtom.star hc₀, prod_comm_of_central hcC]
  have hzz : R.prod (R.prod k c₀) (R.prod k c₀) = R.prod k c₀ := by
    rw [R.prod_assoc laws, ← R.prod_assoc laws c₀, prod_comm_of_central hcC k, R.prod_assoc laws k,
      LetterAlgebra.IsAtom.idem hc₀, ← R.prod_assoc laws, hkk]
  have hak : R.prod a.1 k = a.1 := by
    have hek : R.prod e k = e := by rw [prod_comm_of_central heC]; exact he.2
    rw [← hae, R.prod_assoc laws, hek]
  have haz : R.prod a.1 (R.prod k c₀) = a.1 := by rw [← R.prod_assoc laws, hak, hac]
  have hez := cut_le_corner he.1 hz hzs hzz a hae haz
  exact ⟨c₀, hc₀, he.1, by rw [prod_comm_of_central hz.1.1]; exact hez⟩

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section15Steps

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

/-- **The scalars passing the embedded letters pass the wire pair `[wireDual, wire]` at the bent datum**: the pair is
read unitarily from the first embedded letter (`fusedWireIso`). -/
theorem ocut_oid_wirePair_of_letterCentralOn {z : (X.bendWireDatum E false).Reg → X.L.K}
    (hz : (X.bendWireDatum E false).LetterCentralOn (X.bendWireDatum_laws E false)
      (Set.range (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL))) z) :
    RecordDatum.ocut (X.bendWireDatum E false) z
        (RecordDatum.oid (X.bendWireDatum_laws E false) [RecordDatum.wireDual, RecordDatum.wire]) =
      RecordDatum.rcut (X.bendWireDatum_laws E false) z
        (RecordDatum.oid (X.bendWireDatum_laws E false) [RecordDatum.wireDual, RecordDatum.wire]) :=
  RecordDatum.ocut_oid_of_reading hz
    (c := RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)) (Set.mem_range_self _)
    (X.obimod_fusedWireIso E (X.adjoinWireDatum_laws E false))
    (X.fusedWireIso_comp_adj E (X.adjoinWireDatum_laws E false))

end ResolvedChargedData

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "pW" => ([RecordDatum.wireDual, RecordDatum.wire] : List (Fin (Rb).letters))

/-- **The word of the square of the probe of a side is four wire pairs.** -/
theorem cellWord_twoLetterWord (b : Bool) :
    (cellWord Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord b) : List (Fin (Rb).letters)) = (pW ++ pW) ++ (pW ++ pW) := by
  cases b <;> rfl

/-- **The word of every test of the cuts at the cell is four wire pairs.** -/
theorem twoLetterTests_word (hbr : ∀ t, RealizedBridge Y (Xr t)) (O : RecordDatum.SlotOrbit (Rb))
    (i : (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O).ι) :
    (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O).word i = (pW ++ pW) ++ (pW ++ pW) :=
  Y.cellWord_twoLetterWord Dt L R' X E i.2

/-- **A scalar of the whole lifts passing the embedded letters lies in `𝒞`** of the tests of the cuts at the cell
(step 15.p.9.cuts): its two actions agree on the four wire pairs of each test. -/
theorem testScalar_twoLetterTests (hbr : ∀ t, RealizedBridge Y (Xr t)) (O : RecordDatum.SlotOrbit (Rb))
    {W : (Rb).WholeLifts (lawsb)} {z : (Rb).Reg → X.L.K}
    (hz : (Rb).LetterCentralOn (lawsb) (Set.range (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL))) z)
    (hs : W.Scalar z) : TestScalar W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O) z :=
  testScalar_of_word_pass hs (X.ocut_oid_wirePair_of_letterCentralOn E hz)
    (Y.twoLetterTests_word Dt L R' X E Xr hK hO hbr O)

/-- **The product of a scalar passing the embedded letters with an element of `𝒞` lies in `𝒞`.** -/
theorem testScalar_twoLetterTests_prod (hbr : ∀ t, RealizedBridge Y (Xr t)) (O : RecordDatum.SlotOrbit (Rb))
    {W : (Rb).WholeLifts (lawsb)} {r z : (Rb).Reg → X.L.K}
    (hr : TestScalar W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O) r)
    (hz : (Rb).LetterCentralOn (lawsb) (Set.range (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL))) z)
    (hs : W.Scalar z) : TestScalar W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O) ((Rb).prod r z) :=
  testScalar_prod hr (Y.testScalar_twoLetterTests Dt L R' X E Xr hK hO hbr O hz hs)

/-- **Every atom of the whole lifts below `r z` lies below exactly one cut of `𝒞` under `r z`**, for a self-adjoint
idempotent `r` of `𝒞` and a self-adjoint idempotent scalar `z` passing the embedded letters (clause (CU)). -/
theorem exists_printedCut_twoLetterTests (hbr : ∀ t, RealizedBridge Y (Xr t)) (O : RecordDatum.SlotOrbit (Rb))
    {W : (Rb).WholeLifts (lawsb)} [Fintype W.Atom] {r z : (Rb).Reg → X.L.K}
    (hr : TestScalar W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O) r) (hrs : (Rb).star r = r)
    (hrr : (Rb).prod r r = r)
    (hz : (Rb).LetterCentralOn (lawsb) (Set.range (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL))) z)
    (hs : W.Scalar z) (hzs : (Rb).star z = z) (hzz : (Rb).prod z z = z)
    (a : W.Atom) (ha : (Rb).prod a.1 ((Rb).prod r z) = a.1) :
    ∃ e, IsPrintedCutUnder W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O) ((Rb).prod r z) e ∧
      (Rb).prod a.1 e = a.1 ∧
      ∀ e', IsPrintedCut W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O) e' → (Rb).prod a.1 e' = a.1 → e' = e := by
  have hk := Y.testScalar_twoLetterTests_prod Dt L R' X E Xr hK hO hbr O hr hz hs
  have hks : (Rb).star ((Rb).prod r z) = (Rb).prod r z := by
    rw [RecordDatum.star_prod (lawsb), hrs, hzs, RecordDatum.prod_comm_of_central hz.1]
  have hkk : (Rb).prod ((Rb).prod r z) ((Rb).prod r z) = (Rb).prod r z := by
    rw [(Rb).prod_assoc (lawsb), ← (Rb).prod_assoc (lawsb) z, RecordDatum.prod_comm_of_central hz.1 r,
      (Rb).prod_assoc (lawsb) r, hzz, ← (Rb).prod_assoc (lawsb), hrr]
  obtain ⟨e, he, hae⟩ := exists_printedCut_ge_atom hk hks hkk a ha
  exact ⟨e, he, hae, fun e' he' hae' => printedCut_unique_ge_atom a he' he.1 hae' hae⟩

/-- **Every cut of `𝒞` under the root lies under `h c₀` for an atom `c₀` of the scalars passing the embedded letters**
(clause (CU) at the cell): every such atom lies in `𝒞` (`testScalar_twoLetterTests`), so the cuts under a projection
`k` of `𝒞` are those under the products `k c₀`. -/
theorem exists_letterAtom_printedCut_twoLetterTests (hbr : ∀ t, RealizedBridge Y (Xr t)) (O : RecordDatum.SlotOrbit (Rb))
    {W : (Rb).WholeLifts (lawsb)} (hW : W.Laws) [Fintype W.Atom] {k e : (Rb).Reg → X.L.K}
    (hk : TestScalar W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O) k) (hks : (Rb).star k = k)
    (hkk : (Rb).prod k k = k) (he : IsPrintedCutUnder W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O) k e) :
    ∃ c₀, (W.scalarLetterAlgebra hW (Set.range (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL)))).IsAtom c₀ ∧
      IsPrintedCutUnder W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O) ((Rb).prod k c₀) e :=
  exists_scalarLetterAtom_printedCut hW _
    (fun _ hc₀ => Y.testScalar_twoLetterTests Dt L R' X E Xr hK hO hbr O hc₀.1.1 hc₀.1.2) hk hks hkk he

end RNatCell

end SymPlGH.Evaluation.Odd.Record
