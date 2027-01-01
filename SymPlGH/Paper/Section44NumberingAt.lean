module

public import SymPlGH.Paper.Section44Containment
public import SymPlGH.Paper.Section44NumberingDimension
public import SymPlGH.Evaluation.Odd.Record.OddRNatDatum
public import SymPlGH.Evaluation.Odd.Record.ExtendedCodes

/-!
# Section 44: the numbering algebra at the datum, and the containment at the period `ℓ`

* `oddRNatDatum_numbering_finrank`: at the datum of the odd branch at a sheet, the numbering algebra `N` (the
  reference of the joint opening of the two outer codes) has dimension `n_L! n_R!`, where `n_L = n' / |T|` and
  `n_R = n' / |S|` are the numbers of the coarse classes of the rows and of the columns of the replica (of order
  `n' = n^4`), `S` and `T` the column and row supports of the support pair.
* `cycPal_orders_dvd`: the orders of the palette of the weighted Hadamard matrix of an outcome `P` divide the period
  `ℓ = 2^t` of its candidate data, whose matrix `C` has `2^t`-th roots of unity as entries; the tag period of the
  cyclic datum is `2ℓ` (`cyclic_tagPeriod`).
* `sortedOdd_theorem_containment_at`: **Theorem 44.2** with the containment at every period that is a multiple of
  the orders of the palette; `sortedOdd_theorem_containment_ell`: at the period `ℓ = 2^t` itself, so for every
  connected gadget of `W` with two left terminals whose degrees are multiples of `ℓ`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Decision.Branch

variable {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation} {B : Fin l → Fin r → F.K}
  {P : PrimaryData F B}

/-- **Section 44.4, the numbering, at the datum of the odd branch**: the numbering algebra `N = N_L ⊗ N_R`, the
reference of the joint opening of the two outer codes, has dimension `n_L! n_R!`, with `n_L = n' / |T|` coarse
classes of rows and `n_R = n' / |S|` coarse classes of columns of the replica of order `n' = n^4`; so has the
coordinate space of the reference. -/
theorem oddRNatDatum_numbering_finrank (X : OddRNatDatum P) :
    Module.finrank ℂ X.O.refAlg =
        (P.n ^ 4 / X.pair.leftSupport.card).factorial * (P.n ^ 4 / X.pair.rightSupport.card).factorial ∧
      X.O.k = (P.n ^ 4 / X.pair.leftSupport.card).factorial * (P.n ^ 4 / X.pair.rightSupport.card).factorial := by
  have hL : Fintype.card (X.S.outer.X false) = P.n ^ 4 / X.pair.leftSupport.card := by
    show Fintype.card (Fin (Fintype.card (Fin (P.n ^ 4)) / X.pair.leftSupport.card)) = _
    rw [Fintype.card_fin, Fintype.card_fin]
  have hR : Fintype.card (X.S.outer.X true) = P.n ^ 4 / X.pair.rightSupport.card := by
    show Fintype.card (Fin (Fintype.card (Fin (P.n ^ 4)) / X.pair.rightSupport.card)) = _
    rw [Fintype.card_fin, Fintype.card_fin]
  rw [← hL, ← hR]
  exact SymPlGH.Evaluation.Odd.OuterOpening.finrank_refAlg_two X.O

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Decision.Branch

variable {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- **The orders of the palette divide the period `ℓ = 2^t` of the candidate data.** -/
theorem cycPal_orders_dvd (P : PrimaryData F B) :
    P.cycPal.leftOrder ∣ 2 ^ P.t ∧ P.cycPal.rightOrder ∣ 2 ^ P.t := by
  rw [cycLeft_order P, cycRight_order P]
  exact ⟨Nat.gcd_dvd_right _ _, Nat.gcd_dvd_right _ _⟩

/-- **The tag period of the cyclic datum is `2ℓ`**, `ℓ = 2^t` the period of the candidate data. -/
theorem cyclic_tagPeriod (P : PrimaryData F B) : P.cyclic.tagPeriod = 2 * 2 ^ P.t := by
  change 2 ^ (P.t + 1) = _
  rw [pow_succ, mul_comm]

end SymPlGH.Decision.Branch

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Diagram SymPlGH.Decision.Branch
open SymPlGH.Decision.Replica SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Decision.Arithmetic (cycField sortedWeight sortedLam detectsTorsion_sortedLam sortedLam_coprime)
open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

/-- **The span contains the powers of the neutral tables at every period**, scaled form: if the certificate `w`
describes an outcome `P` of the candidate search and the literal states on `V_{L,0} V_{L,0}` lie in the span of `T`,
then at every period `p` that is a multiple of the orders of the palette of the cyclic datum of `P`, every connected
gadget of that palette with two bare left terminals whose degrees are multiples of `p` has a value `κ₀ g` with
`κ₀ ≠ 0`, `g` over `ℚ(ζ_h)`, `h = 2^(t+1)`, and the span contains `pw(g)`. -/
theorem sortedOdd_contains_scaled_at {F : PlanarCounting.Statement.ExactFieldPresentation} {l r : ℕ}
    {B : Fin l → Fin r → F.K} (P : PrimaryData F B) (c : SymPlGH.Decision.Run.SheetCode)
    {w : PrimCert} (hm : CertMatches w P) {cc : CycCode} (hcc : cycOf c w = some cc) [NeZero cc.2.2.1] [NeZero P.n]
    {κ Λ : Type} {nL : Λ ⊕ κ → ℕ} {lt : OddSort (2 ^ (cc.1 + 1)) → Λ ⊕ κ}
    (hlt : ∀ s, nL (lt s) = Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1))
    (T : Set FM)
    (hT : ∀ t : List (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ,
      SymPlGH.Decision.Diagram.LitF nL (OddBase cc lt) .empty (SymPlGH.Decision.Diagram.wT lt [eS, eS]) 0 2
        (fun y _ => t y) →
      SymPlGH.Decision.Diagram.flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0 (fun y _ => t y) ∈
        Submodule.span ℂ T) :
    ∀ (p : ℕ) (hp : 0 < p) (ld' : P.cycPal.leftOrder ∣ p) (rd' : P.cycPal.rightOrder ∣ p),
    ∀ f ∈ SymPlGH.Decision.Even.neutralTables P.cycPal p hp ld' rd',
      ∃ (g : Fin P.n × Fin P.n → cycField (2 ^ (cc.1 + 1))) (κ₀ : ℂ), κ₀ ≠ 0 ∧
        (∀ z, P.cycPres.field.complexEmbedding (f z) = κ₀ * (g z : ℂ)) ∧
        ∃ G ∈ Submodule.span ℂ T, posReadAt (posRep 4 P.n) G = mixedReplica (2 ^ (cc.1 + 1)) sortedLam g := by
  obtain ⟨left, right, R, hden, -, hDR⟩ := cycOf_sound c hm
  have hd := hden cc hcc
  have hcl := cycOf_pairsClosed c w hcc
  have hn : cc.2.2.1 = P.n := hd.1
  intro p hp ld' rd'
  have ld : R.leftOrder ∣ p := hDR.1 ▸ ld'
  have rd : R.rightOrder ∣ p := hDR.2.1 ▸ rd'
  have hspan := oddDrawnSpan_of_lit cc hlt (cycOf_grade_dvd c w hcc) hcl.1 hcl.2 T hT
  have hcon := oddNeutral_contains cc R hd (hn ▸ hcl.1) (hn ▸ hcl.2) hp ld rd T hspan
  intro f' hf'
  obtain ⟨f, hf, s, hs, rfl⟩ :=
    Primary.neutralTables_rescaled hDR hp ld rd ld' rd' f' hf'
  obtain ⟨g, κ₀, hκ₀, hfg, F₀, hF₀, hread⟩ := hcon f hf
  refine ⟨g, P.cycPres.field.complexEmbedding s * κ₀,
    mul_ne_zero ((map_ne_zero _).2 hs) hκ₀, fun z => ?_, F₀, hF₀, hread⟩
  rw [map_mul, mul_assoc]
  exact congrArg _ (hfg z)

/-- **The span contains the powers of the neutral tables at every period** (Theorem 44.2, second assertion, from
the literal states): if the certificate `w` describes an outcome `P` of the candidate search and the literal states on
`V_{L,0} V_{L,0}` lie in the span of `T`, then at every period `p` that is a multiple of the orders of the palette,
for every connected gadget of the palette with two bare left terminals whose degrees are multiples of `p`, and every
table `ft`
with values in `ℚ(ζ_h)`, `h = 2^(t+1)`, that is its value in `ℂ`, the span of `T` contains a tensor whose reading at
the replica tuples is the power `pw(ft)`. -/
theorem sortedOdd_contains_of_lit_at {F : PlanarCounting.Statement.ExactFieldPresentation} {l r : ℕ}
    {B : Fin l → Fin r → F.K} (P : PrimaryData F B) (c : SymPlGH.Decision.Run.SheetCode)
    {w : PrimCert} (hm : CertMatches w P) {cc : CycCode} (hcc : cycOf c w = some cc) [NeZero cc.2.2.1] [NeZero P.n]
    {κ Λ : Type} {nL : Λ ⊕ κ → ℕ} {lt : OddSort (2 ^ (cc.1 + 1)) → Λ ⊕ κ}
    (hlt : ∀ s, nL (lt s) = Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1))
    (T : Set FM)
    (hT : ∀ t : List (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ,
      SymPlGH.Decision.Diagram.LitF nL (OddBase cc lt) .empty (SymPlGH.Decision.Diagram.wT lt [eS, eS]) 0 2
        (fun y _ => t y) →
      SymPlGH.Decision.Diagram.flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0 (fun y _ => t y) ∈
        Submodule.span ℂ T) :
    ∀ (p : ℕ) (hp : 0 < p) (ld' : P.cycPal.leftOrder ∣ p) (rd' : P.cycPal.rightOrder ∣ p),
    ∀ f ∈ SymPlGH.Decision.Even.neutralTables P.cycPal p hp ld' rd', ∀ ft : Fin P.n × Fin P.n → cycField (2 ^ (cc.1 + 1)),
      (∀ z, P.cycPres.field.complexEmbedding (f z) = (ft z : ℂ)) →
      ∃ G ∈ Submodule.span ℂ T, posReadAt (posRep 4 P.n) G = mixedReplica (2 ^ (cc.1 + 1)) sortedLam ft := by
  intro p hp ld' rd' f hf ft hft
  obtain ⟨g, κ₀, -, hfg, F₀, hF₀, hread⟩ := sortedOdd_contains_scaled_at P c hm hcc hlt T hT p hp ld' rd' f hf
  have hcoe : ∀ z, (ft z : ℂ) = κ₀ * (g z : ℂ) := fun z => by rw [← hft z, hfg z]
  by_cases h0 : ∀ z, g z = 0
  · have hz : ∀ z, ft z = 0 := fun z => Subtype.ext (by rw [hcoe, h0]; simp)
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    funext w
    rw [mixedReplica_apply, Finset.prod_eq_zero (i := 0) (Finset.mem_univ _) (by rw [hz, map_zero]; rfl)]
    rfl
  · push Not at h0
    obtain ⟨z0, hz0⟩ := h0
    set u := ft z0 / g z0
    have hu : ∀ z, ft z = u * g z := fun z => Subtype.ext (by
      have hne : (g z0 : ℂ) ≠ 0 := fun h => hz0 (Subtype.ext (by simpa using h))
      have hu' : ((u : _) : ℂ) = κ₀ := by
        simp only [u, IntermediateField.coe_div, hcoe z0]; field_simp
      rw [IntermediateField.coe_mul, hu', hcoe])
    set κ' : ℂ := ∏ i, ((SymPlGH.Decision.Arithmetic.cycTwist (2 ^ (cc.1 + 1)) (sortedLam i) u : _) : ℂ)
    refine ⟨κ' • F₀, Submodule.smul_mem _ _ hF₀, ?_⟩
    rw [map_smul, hread]
    funext w
    rw [Pi.smul_apply, smul_eq_mul, mixedReplica_apply, mixedReplica_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hu, map_mul, IntermediateField.coe_mul]

end SymPlGH.Decision.Compile.Bal.OddPal

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Bounded
open SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Decision.Compile
open SymPlGH.Decision.Arithmetic (cycField sortedLam)

/-- **Theorem 44.2 (containment, a weight at an odd degree), at every period.** As
`sortedOdd_theorem_containment`, with the second assertion at every period `p` that is a multiple of the orders of
the palette of the weighted Hadamard matrix of `P`: the certified space contains `pw(ft)` for the value `ft` (over
`ℚ(ζ_h)`, `h = 2^(t+1)`) of every connected gadget with two left terminals whose degrees are multiples of `p`, and
every such value is `κ₀ g'` with `κ₀ ≠ 0` and `pw(g')` in the certified space. The period `ℓ = 2^t` of the candidate
data is such a `p` (`cycPal_orders_dvd`), and so is every multiple of it, the tag period `2ℓ` among them. -/
theorem sortedOdd_theorem_containment_at (size : SheetCode → ℕ) (hsize : Computable size) (c : SheetCode) {l r : ℕ}
    {F : PlanarCounting.Statement.ExactFieldPresentation} {B : Fin l → Fin r → F.K} (s : Shape) (g : GPart)
    (w : PrimCert) (L : List ℝ) (hd : Denotes c (.sorted F B))
    (hS : (EdgeProblem.sorted F B).IsSheet)
    (hv : (oddGSpec oddMoreW oddMoreW_computable size hsize).valid c ((s, g, w) : Shape × GPart × PrimCert) = true)
    (hh : ((oddGSpec oddMoreW oddMoreW_computable size hsize).sent c
      ((s, g, w) : Shape × GPart × PrimCert)).Holds (envOf L)) :
    (EdgeProblem.sorted F B).FRT ∧ ∃ P : PrimaryData F B, CertMatches w P ∧ 0 < P.n ∧
      ∃ (Lz : List ℝ) (A : ℕ → FM) (M : Model s A), s.Lits (Lz ++ L) A ∧ s.Extra A ∧ s.ActionChecks A ∧
        s.SymChecks A ∧
        (∀ v ∈ oddCertSpace M (oddTests c w s g), ∀ q ∈ mixedPairs P.n 3, v q.1.1 q.1.2 = v q.2.1 q.2.2) ∧
        ∀ [NeZero P.n], ∀ (p : ℕ) (hp : 0 < p) (ld : P.cycPal.leftOrder ∣ p) (rd : P.cycPal.rightOrder ∣ p),
          (∀ f ∈ SymPlGH.Decision.Even.neutralTables P.cycPal p hp ld rd,
            ∀ ft : Fin P.n × Fin P.n → cycField (2 ^ (w.t + 1)),
            (∀ z, P.cycPres.field.complexEmbedding (f z) = (ft z : ℂ)) →
            ∃ G ∈ Submodule.span ℂ (oddCertSpace M (oddTests c w s g)),
              SymPlGH.Decision.Replica.posReadAt (OrdPal.posRep 4 P.n) G =
                SymPlGH.Decision.Replica.mixedReplica (2 ^ (w.t + 1)) sortedLam ft) ∧
          ∀ f ∈ SymPlGH.Decision.Even.neutralTables P.cycPal p hp ld rd,
            ∃ (g' : Fin P.n × Fin P.n → cycField (2 ^ (w.t + 1))) (κ₀ : ℂ), κ₀ ≠ 0 ∧
              (∀ z, P.cycPres.field.complexEmbedding (f z) = κ₀ * (g' z : ℂ)) ∧
              ∃ G ∈ Submodule.span ℂ (oddCertSpace M (oddTests c w s g)),
                SymPlGH.Decision.Replica.posReadAt (OrdPal.posRep 4 P.n) G =
                  SymPlGH.Decision.Replica.mixedReplica (2 ^ (w.t + 1)) sortedLam g' := by
  have hv' : (primaryCertFull c w && (cycOf c w).isSome && oddRV oddMoreW c w s g && gpOK s g &&
      s.plainGensListed) = true := hv
  simp only [Bool.and_eq_true] at hv'
  obtain ⟨⟨⟨⟨hw, -⟩, hrv⟩, hgp⟩, hcov⟩ := hv'
  obtain ⟨Lz, -, hzeta, hsent⟩ := zetaWrap_sound (show (gSent oddTests c (s, g, w)).Holds (envOf L) from hh)
  -- the outcome of the candidate search and its cyclic datum
  obtain ⟨P, hm⟩ := primaryCertFull_matches hd hS hw
  set cc := cycData w.couponExponent w.period w.t w.n w.cExp w.moments with hccdef
  have hcc : cycOf c w = some cc := rfl
  have hn : 0 < w.n := hm.2.2.1 ▸ Nat.zero_lt_of_lt (P.row ⟨0, P.positive⟩).2.isLt
  have hnP : P.n = w.n := hm.2.2.1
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
  obtain ⟨A, hbx, hLits, hEx, hAc, hSym, ⟨M₀, Dt₀, -, hck₀, -⟩, hall, htab⟩ :=
    Shape.listed_of_compileVT _ _ _ _ hsent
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
    refine ⟨OddPal.sortedOdd_frt_of_lit P hS c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) _ htest hspan,
      P, hm, hnP ▸ hn, Lz, A, M, hLits, hEx, hAc, hSym, hnP ▸ htest, fun {_} => ?_⟩
    exact fun p hp ld rd =>
      ⟨OddPal.sortedOdd_contains_of_lit_at P c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) _ hspan p hp ld rd,
        OddPal.sortedOdd_contains_scaled_at P c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) _ hspan p hp ld rd⟩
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
    refine ⟨OddPal.sortedOdd_frt_of_lit P hS c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) _ htest hspan,
      P, hm, hnP ▸ hn, Lz, A, M₁.ofWithOuter hns, hLits, hEx, hAc, hSym, hnP ▸ htest, fun {_} => ?_⟩
    exact fun p hp ld rd =>
      ⟨OddPal.sortedOdd_contains_of_lit_at P c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) _ hspan p hp ld rd,
        OddPal.sortedOdd_contains_scaled_at P c hm hcc (lt := OddPal.sortO cc) (fun _ => rfl) _ hspan p hp ld rd⟩

/-- **Theorem 44.2 (containment, a weight at an odd degree), at the period `ℓ` of the candidate data.** At a code
denoting a sorted sheet, a valid certificate `(s, g, w)` with a true sentence gives finite type, an outcome `P` with
`CertMatches w P` and matrices and a model making the sentence true, whose certified space contains the power
`pw(ft)` of the value `ft` (over `ℚ(ζ_h)`, `h = 2^(t+1)`) of every connected gadget of the weighted Hadamard matrix of
`P` with two left terminals whose degrees are multiples of `ℓ = 2^t`, and of every multiple `p` of `ℓ`. -/
theorem sortedOdd_theorem_containment_ell (size : SheetCode → ℕ) (hsize : Computable size) (c : SheetCode) {l r : ℕ}
    {F : PlanarCounting.Statement.ExactFieldPresentation} {B : Fin l → Fin r → F.K} (s : Shape) (g : GPart)
    (w : PrimCert) (L : List ℝ) (hd : Denotes c (.sorted F B)) (hS : (EdgeProblem.sorted F B).IsSheet)
    (hv : (oddGSpec oddMoreW oddMoreW_computable size hsize).valid c ((s, g, w) : Shape × GPart × PrimCert) = true)
    (hh : ((oddGSpec oddMoreW oddMoreW_computable size hsize).sent c
      ((s, g, w) : Shape × GPart × PrimCert)).Holds (envOf L)) :
    (EdgeProblem.sorted F B).FRT ∧ ∃ P : PrimaryData F B, CertMatches w P ∧ 0 < P.n ∧ P.t = w.t ∧
      ∃ (Lz : List ℝ) (A : ℕ → FM) (M : Model s A), s.Lits (Lz ++ L) A ∧ s.Extra A ∧ s.ActionChecks A ∧
        s.SymChecks A ∧
        (∀ v ∈ oddCertSpace M (oddTests c w s g), ∀ q ∈ mixedPairs P.n 3, v q.1.1 q.1.2 = v q.2.1 q.2.2) ∧
        ∀ [NeZero P.n], ∀ (p : ℕ) (hp : 0 < p) (hℓ : 2 ^ P.t ∣ p),
          ∀ f ∈ SymPlGH.Decision.Even.neutralTables P.cycPal p hp ((cycPal_orders_dvd P).1.trans hℓ)
              ((cycPal_orders_dvd P).2.trans hℓ),
            ∀ ft : Fin P.n × Fin P.n → cycField (2 ^ (w.t + 1)),
            (∀ z, P.cycPres.field.complexEmbedding (f z) = (ft z : ℂ)) →
            ∃ G ∈ Submodule.span ℂ (oddCertSpace M (oddTests c w s g)),
              SymPlGH.Decision.Replica.posReadAt (OrdPal.posRep 4 P.n) G =
                SymPlGH.Decision.Replica.mixedReplica (2 ^ (w.t + 1)) sortedLam ft := by
  obtain ⟨hfrt, P, hm, hn, Lz, A, M, h1, h2, h3, h4, h5, hall⟩ :=
    sortedOdd_theorem_containment_at size hsize c s g w L hd hS hv hh
  exact ⟨hfrt, P, hm, hn, hm.2.2.2.1, Lz, A, M, h1, h2, h3, h4, h5, fun {_} p hp hℓ =>
    (hall p hp ((cycPal_orders_dvd P).1.trans hℓ) ((cycPal_orders_dvd P).2.trans hℓ)).1⟩

end SymPlGH.Decision.Compile.Bal.Graded
