module

public import SymPlGH.Decision.Compile.Bal.Graded.OddInst
public import SymPlGH.Decision.Compile.Bal.Graded.DecSound
public import SymPlGH.Decision.Compile.Bal.Graded.Sound
public import SymPlGH.Decision.Compile.Bal.OddPal.ColsMore
public import SymPlGH.Decision.Compile.Bal.OddPal.Frt
public import SymPlGH.Decision.Branch.PrimMatch
public import SymPlGH.Decision.Branch.PrimBounded

/-!
# Soundness of the sorted odd branch

See Section 44. At a valid certificate `(s, g, w)` of the sorted odd branch whose sentence holds at a chain
pinning `ζ`, at a code denoting a sorted sheet:

* the certificate `w` of Lemma 45.1 describes an outcome `P` (`primaryCertFull_matches`) whose cyclic datum is
  `cycOf c w`, with `w.n > 0` colours;
* the sentence gives flat matrices with the literals, the further identities, the action and symmetry checks, the
  listed checks and the linear tests at every model of the shape with data read from the shape
  (`Shape.listed_of_compileVT`);
* without bridges, the layout is read in row form at a model of the shape: the span `T` of the decoded listed terms
  of the tests contains the decoded generated maps at the tested word (`ColsGS`, from the block tests,
  `rowsHS_of_blk`);
* with bridges, the layout is read in column form at the column shape (`colShape`: the outer letters appended, the
  original generators of the layout listed), at the model of the shape with the outer letters appended
  (`exists_model_withOuter`): the original generators pass their map tests (`catSlots_colShape`), and `T`, read at
  that model as a model of the shape, contains the decoded generated maps at the tested word through the bridges
  (`colsGS_of_dec`);
* the literal states on `V_{L,0} V_{L,0}` lie in the span of `T` (`oddColSpan_of_checks`, encoded through the
  carriers `V`, `V^∨` and pulled back by `ι_{L,0} ⊗ ι_{L,0}`), and the linear tests put the replica coordinates of
  every element of `T` in agreement;
* hence the sheet has finite raw type (`sortedOdd_frt_of_lit`).

The further identities of the branch are those of the cyclic datum of the certificate (`oddMoreW`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Bounded
open SymPlGH.Decision.RealTest SymPlGH.Assembly

/-- **The further identities of the odd branch** at the cyclic datum of a certificate of Lemma 45.1. -/
def oddMoreW (c : SheetCode) (w : PrimCert) (s : Shape) (lay : Cols.ColsLayout) : Ids :=
  ((cycOf c w).map fun cc => OddPal.oddMore cc s lay).getD []

local instance (priority := high) instPrimcodableSSPm : Primcodable (SheetCode × Shape × PrimCert) :=
  @Primcodable.prod _ _ inferInstance (@Primcodable.prod _ _ Shape.instPrimcodable inferInstance)

local instance (priority := high) instPrimcodableRVArgm : Primcodable RVArg :=
  @Primcodable.prod _ _ instPrimcodableSSPm Cols.instPrimcodableColsLayout

/-- `oddMoreW` is computable as a function of the tuple of its arguments. -/
theorem oddMoreW_computable : Computable fun x : RVArg => oddMoreW x.1.1 x.1.2.2 x.1.2.1 x.2 := by
  have hc : Computable fun x : RVArg => cycOf x.1.1 x.1.2.2 :=
    cycOf_computable.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hm : Computable₂ fun (x : RVArg) (cc : CycCode) => OddPal.oddMore cc x.1.2.1 x.2 :=
    (OddPal.Prog.oddMore_computable.comp (Computable.pair Computable.snd
      (Computable.pair (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.snd.comp Computable.fst)))).to₂
  exact (Computable.option_getD (Computable.option_map hc hm) (Computable.const ([] : Ids))).of_eq fun _ => rfl

/-- The tests of the branch are tested at the coordinate pairs of the certificate of Lemma 45.1. -/
theorem oddTests_pairs {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {t : TestSpec}
    (h : t ∈ oddTests c w s g) : t.2.2.2 = mixedPairs w.n 3 := by
  unfold oddTests at h
  cases hl : s.layout Cols.ColsLayout with
  | none =>
    rw [hl] at h
    exact absurd h List.not_mem_nil
  | some lay =>
    rw [hl] at h
    simp only [Option.elim] at h
    by_cases hb : g.brg = []
    · rw [ite_of hb] at h
      simp only [testsAtFn, List.mem_flatMap, List.mem_map] at h
      obtain ⟨-, -, -, -, -, -, rfl⟩ := h
      rfl
    · rw [ite_of_not hb] at h
      simp only [decTests, List.mem_map] at h
      obtain ⟨-, -, rfl⟩ := h
      rfl

/-- **Soundness of the sorted odd branch in the bounded form** (Theorems 44.2 and 44.4, Sections 43
and 44): at a valid certificate whose sentence holds at a chain pinning `ζ`, at a code denoting a sorted sheet
with the data of Lemma 45.1, the sheet has finite raw type. -/
theorem oddGSpec_soundBP (size : SheetCode → ℕ) (hsize : Computable size) (spec : Compile.Bal.Branch → BoundedSpec)
    (he : spec Compile.Bal.Branch.sortedOdd = oddGSpec oddMoreW oddMoreW_computable size hsize) :
    BranchSoundBP spec Compile.Bal.Branch.sortedOdd := by
  refine gSpec_soundBP spec he fun c S s g w L hb hd hS _ _ hw _ hrv hgp hcov Lz _ hzeta hsent => ?_
  cases S with
  | ordinary P =>
    exfalso
    have h1 := hd.1
    have h2 := ordinary_false_of_isSortedB (sorted_of_branch (.inl hb))
    simp [EdgeProblem.isOrdinary] at h1
    rw [h1] at h2
    exact Bool.noConfusion h2
  | sorted F B =>
    -- the outcome of Lemma 45.1 and its cyclic datum
    obtain ⟨P, hm⟩ := primaryCertFull_matches hd hS hw
    set cc := cycData w.couponExponent w.period w.t w.n w.cExp w.moments with hccdef
    have hcc : cycOf c w = some cc := rfl
    have hn : 0 < w.n := hm.2.2.1 ▸ Nat.zero_lt_of_lt (P.row ⟨0, P.positive⟩).2.isLt
    have : NeZero cc.2.2.1 := ⟨hn.ne'⟩
    have hz : NumC.val (envOf (Lz ++ L)) (zetaN cc.1) = zetaTwo cc.1 := hzeta
    -- the checks of the branch
    unfold oddRV at hrv
    cases hlay : s.layout Cols.ColsLayout with
    | none =>
      rw [hlay] at hrv
      exact absurd hrv Bool.false_ne_true
    | some lay =>
    rw [hlay] at hrv
    simp only [Option.elim] at hrv
    -- the model of the sentence
    obtain ⟨A, hbx, hLits, hEx, hAc, hSym, ⟨M₀, Dt₀, -, hck₀, -⟩, hall, htab⟩ := Shape.listed_of_compileVT _ _ _ _ hsent
    by_cases hne : g.brg = []
    · -- no bridges: the layout in row form at the shape
      rw [ite_of hne] at hrv
      simp only [oddRVplain, Bool.and_eq_true] at hrv
      obtain ⟨⟨⟨hcore, hchk⟩, hblk⟩, hmoreB⟩ := hrv
      rw [OddPal.oddPalW_eq, OddPal.oddPullW_eq, hcc] at hcore
      rw [OddPal.oddCheckW_eq, hcc] at hchk
      simp only [Option.map_some, Option.getD_some] at hcore hchk
      have hmore : ∀ e ∈ OddPal.oddMore cc s lay, e ∈ s.extra := fun e he' => by
        have h' := List.all_eq_true.1 hmoreB e he'
        simp only [memE, List.any_eq_true, decide_eq_true_eq] at h'
        obtain ⟨e', he'', rfl⟩ := h'
        exact he''
      have hcore' := hcore
      simp only [Cols.colsCore, Bool.and_eq_true] at hcore'
      obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hbas⟩, -⟩ := hcore'
      obtain ⟨M⟩ : Nonempty (Model s A) := ⟨Shape.slotModel hAc⟩
      have hD : M.slotDt.Matches := Model.slotDt_matches (slotsRead_transfer hbx hck₀.slots)
      obtain ⟨hck, hrep⟩ := hall M M.slotDt hD
      -- the span of the decoded listed terms of the tests
      let T : Set FM := {W | ∃ t ∈ oddTests c w s g, ∃ h ∈ M.hterms (s.odec t.1.1.1) (s.odec t.1.2.1)
        (s.canonS t.1.1.2) (s.canonS t.1.2.2), W = s.decodeF A t (M.r.read h)}
      have ht : oddTests c w s g = testsAtFn s lay.toRows (mixedPairs w.n 3) := by
        unfold oddTests
        rw [hlay]
        exact ite_of hne _ _
      have hGS : Cols.ColsGS M lay T :=
        Cols.ColsGS.of_rowsHS hD hck (RowsRd.rowsHS_of_blk hD hck hEx hAc hSym hLits hbas hblk _ T
          fun t htm h hh => ⟨t, ht ▸ htm, h, hh, (Shape.decodeF_one s A (testsAtFn_one htm) _).symm⟩)
      -- the literal states at the tested word
      have hspan := OddPal.oddColSpan_of_checks cc hEx hck.slots.catGen hLits hz hcore hchk
        (Cols.blkSz_of_blkOK hblk) hmore T hGS
      -- the linear tests
      have htest : ∀ v ∈ T, ∀ q ∈ mixedPairs cc.2.2.1 3, v q.1.1 q.1.2 = v q.2.1 q.2.2 := by
        rintro v ⟨t, ht, h, hh, rfl⟩ q hq
        have hpairs : t.2.2.2 = mixedPairs cc.2.2.1 3 := oddTests_pairs ht
        exact hrep t ht h hh q (hpairs ▸ hq)
      exact OddPal.sortedOdd_frt_of_lit P hS c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) T htest hspan
    · -- bridges: the layout in column form at the column shape, with the decoding
      rw [ite_of_not hne] at hrv
      simp only [oddRVbrg, Bool.and_eq_true] at hrv
      obtain ⟨⟨⟨⟨⟨hcore, hchk⟩, hsh⟩, hsz⟩, hmoreB⟩, hdec⟩ := hrv
      rw [OddPal.oddPalW_eq, OddPal.oddPullW_eq, hcc] at hcore
      rw [OddPal.oddCheckW_eq, hcc] at hchk
      simp only [Option.map_some, Option.getD_some] at hcore hchk
      have hmore : ∀ e ∈ OddPal.oddMore cc (colShape s g lay) lay, e ∈ (colShape s g lay).extra := fun e he' => by
        have h' := List.all_eq_true.1 hmoreB e he'
        simp only [memE, List.any_eq_true, decide_eq_true_eq] at h'
        obtain ⟨e', he'', rfl⟩ := h'
        exact he''
      have hcore' := hcore
      simp only [Cols.colsCore, Bool.and_eq_true] at hcore'
      obtain ⟨⟨⟨⟨⟨⟨-, hcodes⟩, -⟩, -⟩, -⟩, hbas⟩, -⟩ := hcore'
      have hdec' := hdec
      simp only [decOK, Bool.and_eq_true] at hdec'
      obtain ⟨⟨⟨-, hmap⟩, -⟩, -⟩ := hdec'
      -- the model of the shape with the outer letters appended, read at the shape
      have hns := (blkShapeOK_spec hsh).2.2.2
      obtain ⟨M₁, hOF⟩ := exists_model_withOuter hLits hAc hEx hgp hns
      have hD : (M₁.ofWithOuter hns).slotDt.Matches := Model.slotDt_matches (slotsRead_transfer hbx hck₀.slots)
      obtain ⟨hck, hrep⟩ := hall (M₁.ofWithOuter hns) (M₁.ofWithOuter hns).slotDt hD
      -- the span of the decoded listed terms of the tests
      let T : Set FM := {W | ∃ t ∈ oddTests c w s g, ∃ h ∈ (M₁.ofWithOuter hns).hterms (s.odec t.1.1.1)
        (s.odec t.1.2.1) (s.canonS t.1.1.2) (s.canonS t.1.2.2), W = s.decodeF A t ((M₁.ofWithOuter hns).r.read h)}
      have ht : oddTests c w s g = decTests s g lay (mixedPairs w.n 3) := by
        unfold oddTests
        rw [hlay]
        exact ite_of_not hne _ _
      have hbasS : basisOK s.view lay.toRows = true := hbas
      have hW : TableGen (M₁.ofWithOuter hns) (M₁.ofWithOuter hns).slotDt g :=
        htab (M₁.ofWithOuter hns) (M₁.ofWithOuter hns).slotDt hD hcov
      have hGS := colsGS_of_dec M₁ hns hLits hEx hAc hSym hD hck hOF hgp hne hsh hbasS hsz hcodes hdec
        (mixedPairs w.n 3) T (fun t htm h hh => ⟨t, ht ▸ htm, h, hh, rfl⟩) hW
      -- the column certificate at the column shape
      have hcat := catSlots_colShape M₁ hns (brEnv_of_brg hLits hEx hgp hD hck hOF hne hW) hEx hmap
      have hExC : (colShape s g lay).Extra A := hEx
      have hLitsC : (colShape s g lay).Lits (Lz ++ L) A := hLits
      -- the literal states at the tested word
      have hspan := OddPal.oddColSpan_of_checks cc (M := M₁.withCats (origGens lay)) hExC hcat hLitsC hz hcore hchk
        (blkSzOK_spec hsz).1 hmore T hGS
      -- the linear tests
      have htest : ∀ v ∈ T, ∀ q ∈ mixedPairs cc.2.2.1 3, v q.1.1 q.1.2 = v q.2.1 q.2.2 := by
        rintro v ⟨t, ht, h, hh, rfl⟩ q hq
        have hpairs : t.2.2.2 = mixedPairs cc.2.2.1 3 := oddTests_pairs ht
        exact hrep t ht h hh q (hpairs ▸ hq)
      exact OddPal.sortedOdd_frt_of_lit P hS c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) T htest hspan

end SymPlGH.Decision.Compile.Bal.Graded
