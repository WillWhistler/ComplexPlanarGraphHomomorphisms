module

public import SymPlGH.Paper.Section44NumberingAt
public import SymPlGH.Decision.Compile.Bal.Graded.SentenceT

/-!
# Theorem 44.2 for the matrices that make the sentence true

* `Shape.listed_of_witnessT`: the matrices of a witness of the sentence of a shape with requests (the values of the
  unknowns that make its formulas true) pass the data of `Shape.listed_of_compileVT`.
* `theorem_44_2`: **Theorem 44.2 (containment, a weight at an odd degree)**: if a valid shape of a certificate of this
  case, completed, has a true sentence, then the twinned Hadamard matrix has finite type; and for all matrices that
  make the sentence true, the certified space contains the power `pw(f)` of the value `f` of every connected gadget
  of the weighted Hadamard matrix with two left terminals whose degrees are multiples of the period `ℓ = 2^t`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal.Graded

/-- **The matrices of a witness of the sentence with requests**: for values `Lu` of the unknowns that make the
formulas of `Shape.compileVT` true, the matrices `A` read from them pass the data of `Shape.listed_of_compileVT`. -/
theorem Shape.listed_of_witnessT (s : Shape) (ts : List TestSpec) (g : GPart) (L Lu : List ℝ)
    (hlen : Lu.length = 2 * s.nU) (h : (andF (s.litF ++ s.checksF s.mvar ++ s.actF s.mvar ++ s.symF s.mvar ++ ts.flatMap s.replicaF ++
      s.tableF s.mvar g)).Holds (prepend Lu (envOf L))) :
    let A : ℕ → FM := fun k => SM.eval (prepend Lu (envOf L)) (s.mvar k)
    (∀ k, Boxed (s.rows k) (s.cols k) (A k)) ∧ s.Lits L A ∧ s.Extra A ∧ s.ActionChecks A ∧
      s.SymChecks A ∧ (∃ (M : Model s A) (Dt : M.WData), Dt.Matches ∧ M.ListedChecksAt Dt ∧ M.ReplicaAt ts) ∧
      (∀ (M : Model s A) (Dt : M.WData), Dt.Matches → M.ListedChecksAt Dt ∧ M.ReplicaAt ts) ∧
      ∀ (M : Model s A) (Dt : M.WData), Dt.Matches → s.plainGensListed = true → TableGen M Dt g := by
  intro A
  rw [holds_andF] at h
  have htab : ∀ φ ∈ s.tableF s.mvar g, φ.Holds (prepend Lu (envOf L)) :=
    fun φ hφ => h φ (List.mem_append_right _ hφ)
  replace h : ∀ φ ∈ s.litF ++ s.checksF s.mvar ++ s.actF s.mvar ++ s.symF s.mvar ++ ts.flatMap s.replicaF,
      φ.Holds (prepend Lu (envOf L)) := fun φ hφ => h φ (List.mem_append_left _ hφ)
  have hsy : ∀ φ ∈ s.symF s.mvar, φ.Holds (prepend Lu (envOf L)) :=
    fun φ hφ => h φ (List.mem_append_left _ (List.mem_append_right _ hφ))
  replace h : ∀ φ ∈ s.litF ++ s.checksF s.mvar ++ s.actF s.mvar ++ ts.flatMap s.replicaF,
      φ.Holds (prepend Lu (envOf L)) := fun φ hφ => by
    rcases List.mem_append.1 hφ with hφ | hφ
    · exact h φ (List.mem_append_left _ (List.mem_append_left _ hφ))
    · exact h φ (List.mem_append_right _ hφ)
  have hb : ∀ k, Boxed (s.rows k) (s.cols k) (A k) := fun k => by
    simp only [A, eval_mvar]; exact boxed_fbox _ _ _
  have hM : ∀ k, SM.eval (prepend Lu (envOf L)) (s.mvar k) = s.mat A k := by
    intro k; rw [mat, fbox_of_boxed (hb k)]
  have hc : ∀ φ ∈ s.checksF s.mvar, φ.Holds (prepend Lu (envOf L)) :=
    fun φ hφ => h φ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hφ)))
  have ha : s.ActionChecks A :=
    (actF_iff hM).1 fun φ hφ => h φ (List.mem_append_left _ (List.mem_append_right _ hφ))
  have hrep : ∀ φ ∈ ts.flatMap s.replicaF, φ.Holds (prepend Lu (envOf L)) :=
    fun φ hφ => h φ (List.mem_append_right _ hφ)
  have hall : ∀ (M : Model s A) (Dt : M.WData), Dt.Matches → M.ListedChecksAt Dt ∧ M.ReplicaAt ts :=
    fun M Dt hD =>
      have hl := ((M.checks_iff hM hD).1 hc).1
      ⟨hl, (M.replicaF_iff hM hl.slots ts).1 hrep⟩
  have hS : (slotModel ha).SlotsRead :=
    ((slotModel ha).slotsRead_iff hM).2 fun φ hφ => hc φ (by
      simp only [checksF, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hφ))))))))))))
  have hEx : s.Extra A := (s.extra_iff hM).2 fun φ hφ => hc φ (by
    simp only [checksF, List.mem_append]; exact Or.inr hφ)
  refine ⟨hb, (s.lits_iff L Lu hlen).1 fun φ hφ =>
      h φ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hφ))),
    hEx, ha, (Shape.symF_iff hM).1 hsy,
    ⟨slotModel ha, (slotModel ha).slotDt, Model.slotDt_matches hS, hall _ _ (Model.slotDt_matches hS)⟩, hall,
    fun M Dt hD hcov => fun ht hw => gen_of_table hM (hall M Dt hD).1 hD hEx hcov htab (mem_of_memE hw) ht⟩

end SymPlGH.Decision.Compile.Bal

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Bounded
open SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Decision.Compile
open SymPlGH.Decision.Arithmetic (cycField sortedLam)

/-- **Theorem 44.2 (containment, a weight at an odd degree).** Let a twinned Hadamard matrix of the bipartite kind
(a sorted sheet denoted by `c`) have candidate data whose weighted Hadamard matrix has a nonzero weight at an odd
degree, and let a valid shape `(s, g, w)` of a certificate of this case, completed, have a true sentence at the
described numbers `L`. Then the matrix has finite type; and for the candidate data `P` matched by `w` and for all
matrices that make the sentence true (square roots `Lz` satisfying the conditions of the roots of unity, and values
`Lu` of the unknowns that make the formulas of the sentence true, read as the matrices `A`), there is a model of the
shape at `A` whose certified space contains the power `pw(f)` of the value `f` (over `ℚ(ζ_h)`, `h = 2^(t+1)`) of
every connected gadget of the weighted Hadamard matrix of `P` with two left terminals whose degrees are multiples of
a multiple `p` of the period `ℓ = 2^t`, in particular of `ℓ` itself. -/
theorem theorem_44_2 (size : SheetCode → ℕ) (hsize : Computable size) (c : SheetCode) {l r : ℕ}
    {F : PlanarCounting.Statement.ExactFieldPresentation} {B : Fin l → Fin r → F.K} (s : Shape) (g : GPart)
    (w : PrimCert) (L : List ℝ) (hd : Denotes c (.sorted F B))
    (hS : (EdgeProblem.sorted F B).IsSheet)
    (hv : (oddGSpec oddMoreW oddMoreW_computable size hsize).valid c ((s, g, w) : Shape × GPart × PrimCert) = true)
    (hh : ((oddGSpec oddMoreW oddMoreW_computable size hsize).sent c
      ((s, g, w) : Shape × GPart × PrimCert)).Holds (envOf L)) :
    (EdgeProblem.sorted F B).FRT ∧ ∃ P : PrimaryData F B, CertMatches w P ∧ 0 < P.n ∧ P.t = w.t ∧
      ∀ (Lz : List ℝ), Lz.length = zetaVars (tOf c w) →
        (∀ a ∈ zetaAtoms (tOf c w), Atom.Holds (envOf (Lz ++ L)) a) →
      ∀ (Lu : List ℝ), Lu.length = 2 * s.nU →
        (andF (s.litF ++ s.checksF s.mvar ++ s.actF s.mvar ++ s.symF s.mvar ++
          (oddTests c w s g).flatMap s.replicaF ++ s.tableF s.mvar g)).Holds (prepend Lu (envOf (Lz ++ L))) →
      let A : ℕ → FM := fun k => SM.eval (prepend Lu (envOf (Lz ++ L))) (s.mvar k)
      ∃ M : Model s A, s.Lits (Lz ++ L) A ∧ s.Extra A ∧ s.ActionChecks A ∧ s.SymChecks A ∧
        (∀ v ∈ oddCertSpace M (oddTests c w s g), ∀ q ∈ mixedPairs P.n 3, v q.1.1 q.1.2 = v q.2.1 q.2.2) ∧
        ∀ [NeZero P.n], ∀ (p : ℕ) (hp : 0 < p) (hℓ : 2 ^ P.t ∣ p),
          ∀ f ∈ SymPlGH.Decision.Even.neutralTables P.cycPal p hp ((cycPal_orders_dvd P).1.trans hℓ)
              ((cycPal_orders_dvd P).2.trans hℓ),
            ∀ ft : Fin P.n × Fin P.n → cycField (2 ^ (w.t + 1)),
            (∀ z, P.cycPres.field.complexEmbedding (f z) = (ft z : ℂ)) →
            ∃ G ∈ Submodule.span ℂ (oddCertSpace M (oddTests c w s g)),
              SymPlGH.Decision.Replica.posReadAt (OrdPal.posRep 4 P.n) G =
                SymPlGH.Decision.Replica.mixedReplica (2 ^ (w.t + 1)) sortedLam ft := by
  refine ⟨(sortedOdd_theorem_containment_ell size hsize c s g w L hd hS hv hh).1, ?_⟩
  have hv' : (primaryCertFull c w && (cycOf c w).isSome && oddRV oddMoreW c w s g && gpOK s g &&
      s.plainGensListed) = true := hv
  simp only [Bool.and_eq_true] at hv'
  obtain ⟨⟨⟨⟨hw, -⟩, hrv⟩, hgp⟩, hcov⟩ := hv'
  -- the outcome of the candidate search and its cyclic datum
  obtain ⟨P, hm⟩ := primaryCertFull_matches hd hS hw
  set cc := cycData w.couponExponent w.period w.t w.n w.cExp w.moments with hccdef
  have hcc : cycOf c w = some cc := rfl
  have hn : 0 < w.n := hm.2.2.1 ▸ Nat.zero_lt_of_lt (P.row ⟨0, P.positive⟩).2.isLt
  have hnP : P.n = w.n := hm.2.2.1
  have : NeZero cc.2.2.1 := ⟨hn.ne'⟩
  refine ⟨P, hm, hnP ▸ hn, hm.2.2.2.1, fun Lz hlz hza Lu hlu hbody => ?_⟩
  intro A
  have hzeta : NumC.val (envOf (Lz ++ L)) (zetaN (tOf c w)) = zetaTwo (tOf c w) := by
    have := zeta_chain_sound Lz hlz (envOf L) (by rw [prepend_envOf]; exact hza)
    rwa [prepend_envOf] at this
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
  obtain ⟨hbx, hLits, hEx, hAc, hSym, ⟨M₀, Dt₀, -, hck₀, -⟩, hall, htab⟩ :=
    Shape.listed_of_witnessT s (oddTests c w s g) g (Lz ++ L) Lu hlu hbody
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
    have ht : oddTests c w s g = testsAtFn s lay.toRows (mixedPairs w.n 3) := by
      unfold oddTests
      rw [hlay]
      exact ite_of hne _ _
    have hGS : Cols.ColsGS M lay (oddCertSpace M (oddTests c w s g)) :=
      Cols.ColsGS.of_rowsHS hD hck (RowsRd.rowsHS_of_blk hD hck hEx hAc hSym hLits hbas hblk _ _
        fun t htm h hh => ⟨t, ht ▸ htm, h, hh, (Shape.decodeF_one s A (testsAtFn_one htm) _).symm⟩)
    have hspan := OddPal.oddColSpan_of_checks cc hEx hck.slots.catGen hLits hz hcore hchk
      (Cols.blkSz_of_blkOK hblk) hmore _ hGS
    have htest : ∀ v ∈ oddCertSpace M (oddTests c w s g), ∀ q ∈ mixedPairs cc.2.2.1 3,
        v q.1.1 q.1.2 = v q.2.1 q.2.2 := by
      rintro v ⟨t, ht, h, hh, rfl⟩ q hq
      have hpairs : t.2.2.2 = mixedPairs cc.2.2.1 3 := oddTests_pairs ht
      exact hrep t ht h hh q (hpairs ▸ hq)
    refine ⟨M, hLits, hEx, hAc, hSym, hnP ▸ htest, fun {_} => ?_⟩
    exact fun p hp hℓ => OddPal.sortedOdd_contains_of_lit_at P c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) _
      hspan p hp ((cycPal_orders_dvd P).1.trans hℓ) ((cycPal_orders_dvd P).2.trans hℓ)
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
    have ht : oddTests c w s g = decTests s g lay (mixedPairs w.n 3) := by
      unfold oddTests
      rw [hlay]
      exact ite_of_not hne _ _
    have hbasS : basisOK s.view lay.toRows = true := hbas
    have hW : TableGen (M₁.ofWithOuter hns) (M₁.ofWithOuter hns).slotDt g :=
        htab (M₁.ofWithOuter hns) (M₁.ofWithOuter hns).slotDt hD hcov
    have hGS := colsGS_of_dec M₁ hns hLits hEx hAc hSym hD hck hOF hgp hne hsh hbasS hsz hcodes hdec
      (mixedPairs w.n 3) (oddCertSpace (M₁.ofWithOuter hns) (oddTests c w s g))
      (fun t htm h hh => ⟨t, ht ▸ htm, h, hh, rfl⟩) hW
    -- the column certificate at the column shape
    have hcat := catSlots_colShape M₁ hns (brEnv_of_brg hLits hEx hgp hD hck hOF hne hW) hEx hmap
    have hExC : (colShape s g lay).Extra A := hEx
    have hLitsC : (colShape s g lay).Lits (Lz ++ L) A := hLits
    have hspan := OddPal.oddColSpan_of_checks cc (M := M₁.withCats (origGens lay)) hExC hcat hLitsC hz hcore hchk
      (blkSzOK_spec hsz).1 hmore _ hGS
    have htest : ∀ v ∈ oddCertSpace (M₁.ofWithOuter hns) (oddTests c w s g), ∀ q ∈ mixedPairs cc.2.2.1 3,
        v q.1.1 q.1.2 = v q.2.1 q.2.2 := by
      rintro v ⟨t, ht, h, hh, rfl⟩ q hq
      have hpairs : t.2.2.2 = mixedPairs cc.2.2.1 3 := oddTests_pairs ht
      exact hrep t ht h hh q (hpairs ▸ hq)
    refine ⟨M₁.ofWithOuter hns, hLits, hEx, hAc, hSym, hnP ▸ htest, fun {_} => ?_⟩
    exact fun p hp hℓ => OddPal.sortedOdd_contains_of_lit_at P c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) _
      hspan p hp ((cycPal_orders_dvd P).1.trans hℓ) ((cycPal_orders_dvd P).2.trans hℓ)

end SymPlGH.Decision.Compile.Bal.Graded
