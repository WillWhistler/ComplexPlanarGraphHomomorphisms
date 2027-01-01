module

public import SymPlGH.Paper.PlainLengths.SumCall
public import SymPlGH.Paper.Section44PresentationThinning
public import SymPlGH.Paper.Section44LoopFactorsComponents
public import SymPlGH.Decision.Compile.Bal.CornerShape
public import SymPlGH.Decision.Compile.Bal.OddCol.OddBridges

/-!
# The graded realization of Theorem 44.4 within the printed rows 20 and (VB2)

The graded realization at the sum of the corners (Section 44.4, Step 4) with two further properties:

* row 20 of Table 45.bounds: the cyclic factors of the loop groups of all components together are at most
  `nv · #positions` (`oddGradedRealizationSumAtPrinted`): each component has at most as many factors as edges outside
  its spanning tree, and the components of distinct chosen units are disjoint; at the actual graph this is at most
  `m²` for the `m` simple units (`exists_detGRP_printed`);
* rule (VB2) of Section 41.4: every presentation of a wrap, of an object `B_r` of a rule and of an object `A_Z` of an
  input letter has at most `max 1 (dim X)²` summands, `dim X` the size of the realization of the presented object
  `X` (the presentation is thinned before `Pres.pad`, `exists_thin_pres_pad`); the old counts are kept.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Compile.Bal SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Bounded SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Compile.Bal.Graded (LeavesLe)
open scoped Matrix

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v u' v'

variable (Λ : OddLengths)

section RealizationAux

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ}
  (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))
  {κ : Type} [Fintype κ] [DecidableEq κ] {Zc : Od.Γ → TargetRanges (tcDagger Od.Xs Od.gens)}
  (hPD : PairData (DaggerKaroubi.monoidalDagger (tcDagger Od.Xs Od.gens)) (tcChain Od) Zc)
  {ι : Type} [Fintype ι] (a : ι → Fin m) [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (oN (a c)))]
  (horthι : ∀ c c', c ≠ c' → oN (a c) ≫ oN (a c') = 0)
  (Dc : ∀ c, Bool → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN (a c)))))
  (Rc : ∀ c, κ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN (a c)))))
  (eN : 𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))
  (Ds : Bool → TargetRanges (symDagger (naturalDagger Od.Xs) eN))
  (Rs : κ → TargetRanges (symDagger (naturalDagger Od.Xs) eN))
  (Gs : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl Rs Ds) X ⟶ real (gl Rs Ds) Y))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} (Gn : BimFunctor (naturalDagger Od.Xs) Fr)

include F sums hPD horthι in
set_option maxHeartbeats 1000000 in
/-- **The graded realization at the sum of an orthogonal family of simple units, at admissible lengths `Λ`**, at any
unit endomorphism `e_N` equal to the sum of the units:
the cyclic factors of the loop groups at the classes of the units `o_{a c}`, concatenated (`sumFac`); the grading
letters of the cut paths of their generator loops at `o_{a c}`, each extended by the unit of the other corners and of
the complement of the sum (`extPair`), so that its cup has `d d* = λ`, with presented wraps in the alphabet of the
sum; the rules of the nested cups with `B_r = u v̄` presented in the alphabet of the sum; the input letters `L(X)` of
the token paths `Xz y` at `o_{a (cJ y)}` with `A_Z = Z v̄`; all memberships with expressions of at most `E₀`
constructors from the bounded expressions `GenAll` of all maps at the alphabet of the sum, and the bounds `oddNSL Λ`,
`oddWP Λ`, `oddWoL Λ`, `oddDmSL Λ` under the restriction of a realization `Gn` of the natural category to the
symmetric ranges of the sum; there are no bridges. The string `v` of an input letter is the normal string of the grade
`G c` of its component at the count, in a spanning tree `T c` at the class of `o_{a c}`, of the label of its path; `G
c` vanishes modulo the orders on the lattice of the relators of `T c` and is additive modulo the orders. Every
presented object has a summand (`Pres.pad`: a zero object is presented by the zero map into the empty word). -/
theorem oddGradedRealizationSumAtPrinted (hΛ : Λ.Valid)
    (heo : eN = oSum fun c => oN (a c))
    (hjι : ∀ c (X : TargetRanges (naturalDagger Od.Xs)), Absorbs (naturalDagger Od.Xs) (oN (a c)) X →
      SymRange (naturalDagger Od.Xs) eN X)
    (LL : LoopLetterFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k)
    (hc : g.Checks) (hk : g.nv ≤ k) (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) (h1ℓ : 1 ≤ ℓ)
    {a' : ℕ} (hAlpha : ∀ c, AlphabetCL Od (tcUnit (oN (a c))) (Dc c) (Rc c) a')
    (hN : ∀ c, NormalColumns Od (tcUnit (oN (a c))) (Rc c) (Dc c) Zc)
    (hκ : Fintype.card κ ≤ 2 ^ (Fintype.card Od.Γ + 1))
    (OD : ∀ b, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      eN)) (Ds b) (Fintype.card ι)
      fun j => flatSAt (o := fun c => oN (a c)) eN
        hjι (cornerEnum ι j) (aD Od (a (cornerEnum ι j)) (Dc (cornerEnum ι j)) b))
    (OR : ∀ x, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      eN)) (Rs x) (Fintype.card ι)
      fun j => flatSAt (o := fun c => oN (a c)) eN
        hjι (cornerEnum ι j) (aR Od (a (cornerEnum ι j)) (Rc (cornerEnum ι j)) x))
    {E₀ d₀ mg : ℕ}
    (hall : GenAll (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      eN)) Rs Ds Gs E₀ d₀)
    (hG : ∀ X Y, ∀ f ∈ Gs X Y, wleaves X + wleaves Y ≤ mg) (hd : oddD0P Λ k ℓ a' mg ≤ d₀)
    {J : Type} [Fintype J] {nI : ℕ} (hJ : Fintype.card J ≤ nI) (cJ : J → ι) (Xz : J → List (Tok m Od.Γ))
    (hXz : ∀ y, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (a (cJ y)) (a (cJ y)) (Xz y))
    (hXzl : ∀ y, (Xz y).length ≤ 2 * k + 1)
    (hsepg : ∀ c c' (w : List g.Letter), g.Path (cls (a c)) (cls (a c')) w → c = c')
    {p kr c : ℕ} (hU : ∀ u, Fintype.card (Gn.obj (U u)).bim.ι ≤ p)
    (hC : ∀ q, Fintype.card (Gn.obj (Od.chainTc q).obj.obj).bim.ι ≤ p) (hkr : Fr.k ≤ kr)
    (hcc : ∀ l, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
      eN)).ranges.obj (gl Rs Ds l)).bim.ι ≤ c) :
    ∃ fac : ι → List ℕ, (∀ c, (fac c).length ≤ k ^ 2) ∧ (∀ c, ∀ f ∈ fac c, f ≤ LoopGraph.facBound k ℓ) ∧
      (sumFac fac).length ≤ g.nv * (g.hL * g.hR) ∧ ∃ GR : GradedRealization (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
          eN)) Rs Ds Gs
          (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            eN)).ranges
          (sumFac fac) (oddNSL Λ nI (Fintype.card Od.Γ) k ℓ a' p kr c) (oddWP Λ k ℓ a') (oddWoL Λ k ℓ) E₀
          (oddDmSL Λ k ℓ p kr),
        GR.brg = none ∧ (∀ x, Nonempty (GR.gc.ltr x).W.unit.ι) ∧ (∀ x l, Nonempty ((GR.gc.ltr x).W.letter l).ι) ∧
          (∀ r h, Nonempty (GR.gc.Rs.B r h).ι) ∧ (∀ z', Nonempty (GR.inp.A z').ι) ∧
          (∀ x, Fintype.card (GR.gc.ltr x).W.unit.ι ≤
            max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj (GR.gc.ltr x).W.unit.obj.X).bim.ι ^ 2)) ∧
          (∀ x l, Fintype.card ((GR.gc.ltr x).W.letter l).ι ≤
            max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj ((GR.gc.ltr x).W.letter l).obj.X).bim.ι ^ 2)) ∧
          (∀ r h, Fintype.card (GR.gc.Rs.B r h).ι ≤ max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj (GR.gc.Rs.B r h).X).bim.ι ^ 2)) ∧
          (∀ z', Fintype.card (GR.inp.A z').ι ≤ max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj (GR.inp.A z').X).bim.ι ^ 2)) ∧
          ∃ e : GR.inp.ι ≃ J, (∀ z', GR.inp.Z z' =
          flatSAt (o := fun c => oN (a c)) eN hjι (cJ (e z')) (incl (Corner.dagger (d := naturalDagger Od.Xs)
            (o := oN (a (cJ (e z'))))) ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).inCorner
              (a (cJ (e z'))) (Xz (e z')) (hXz (e z')))) ∧ (GR.inp.v z').length ≤ Λ.word k ℓ) ∧
          ∃ (T : ∀ c : ι, LoopGraph.SpanTree g (cls (a c)))
            (G : ι → (Fin g.nv × g.Pos → ℤ) → Fin GR.gc.Φ.n → ℤ),
            (∀ c v, (T c).InL v → ∀ i, G c v i % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            (∀ c v v' i, (G c (fun x => v x + v' x) i - (G c v i + G c v' i)) % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            (∀ z', GR.inp.v z' = normStr GR.gc.Φ (G (cJ (e z')) ((T (cJ (e z'))).cnt
              (edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab (Xz (e z')))))) ∧
          (∀ x, LeavesLe (wrapLenP Λ k ℓ a') (GR.gc.ltr x).W.unit.obj) ∧
          (∀ x l, LeavesLe (wrapLenP Λ k ℓ a') ((GR.gc.ltr x).W.letter l).obj) ∧
          (∀ r h, LeavesLe (Λ.relCL k ℓ + 1) (GR.gc.Rs.B r h)) ∧ (∀ z', LeavesLe (Λ.carCL k ℓ + 1) (GR.inp.A z')) ∧
          (∀ x, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj (GR.gc.ltr x).g.s).bim.ι ≤ letDimSL Λ k ℓ p kr ∧
            Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj (GR.gc.ltr x).g.sb).bim.ι ≤ letDimSL Λ k ℓ p kr) ∧
          (∀ r h, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj (GR.gc.Rs.B r h).X).bim.ι ≤ ruleDimSL Λ k ℓ p kr) ∧
          (∀ z', Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj (GR.inp.A z').X).bim.ι ≤ inDimSL Λ k ℓ p kr) := by
  classical
  -- the parts of `d₀`
  have hd' : memD0P (wrapLenP Λ k ℓ a') (max (Λ.relCL k ℓ + 1) (Λ.carCL k ℓ + 1)) (Λ.side k ℓ) (Λ.word k ℓ) mg ≤
      d₀ := hd
  have hd1 := memD0P_cups hd'
  have hd2 := memD0P_gens hd'
  have hd3 := memD0P_nwire hd'
  have hd4 := memD0P_overlap hd'
  have hd5 := memD0P_carried hd'
  clear hd hd'
  have hMr1 : Λ.relCL k ℓ + 1 ≤ max (Λ.relCL k ℓ + 1) (Λ.carCL k ℓ + 1) := le_max_left _ _
  have hMr2 : Λ.carCL k ℓ + 1 ≤ max (Λ.relCL k ℓ + 1) (Λ.carCL k ℓ + 1) := le_max_right _ _
  let S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U
  -- the corners, enumerated
  have he : eN = ∑ j, oN (a (cornerEnum ι j)) := by
    rw [heo, oSum]
    exact (Fintype.sum_equiv (cornerEnum ι) (fun j => oN (a (cornerEnum ι j))) (fun c => oN (a c))
      fun _ => rfl).symm
  have horth : ∀ j j' : Fin (Fintype.card ι), j ≠ j' →
      oN (a (cornerEnum ι j)) ≫ oN (a (cornerEnum ι j')) = 0 :=
    fun j j' hjj => horthι _ _ ((cornerEnum ι).injective.ne hjj)
  have hUe : Fact (UnitProj (naturalDagger Od.Xs) eN) :=
    ⟨by rw [heo]; exact unitProj_oSum (fun c => Fact.out) horthι⟩
  have hj : ∀ j (X : TargetRanges (naturalDagger Od.Xs)), Absorbs (naturalDagger Od.Xs) (oN (a (cornerEnum ι j))) X →
      SymRange (naturalDagger Od.Xs) eN X :=
    fun j => hjι (cornerEnum ι j)
  -- the loop factors and the cut paths of the grading letters of every corner
  have HF := fun j : Fin (Fintype.card ι) =>
    LoopGraph.exists_loopFactors_shortC hc (cls (a (cornerEnum ι j))) hk hℓ
  choose fac gens normal hfl hfb hgl hgen hsingle hadd htriv hbound hne hnb Tr gm hfC hgm hgmL hgmA using HF
  have hgenP : ∀ j, ∀ v ∈ gens j, g.Path (cls (a (cornerEnum ι j))) (cls (a (cornerEnum ι j))) v :=
    fun j v hv => (hgen j v hv).1
  have hgenL : ∀ j, ∀ v ∈ gens j, v.length ≤ LoopGraph.genLoopShort k ℓ := fun j v hv => (hgen j v hv).2
  have HP := fun j : Fin (Fintype.card ι) => exists_loopPaths_le Od (a (cornerEnum ι j)) LL
    (n := (fac j).length) (gens j) (hgenL j)
    (fun x => ⟨LoopGraph.ewL_ne_nil (hadd j) (hsingle j) (hne j) x, LoopGraph.path_ewL (hgenP j) x⟩)
  choose Xp hXp hXe hXl0 hPc using HP
  have hXl : ∀ j x, (Xp j x).length ≤ Λ.wire k ℓ := fun j x => (hXl0 j x).trans (hΛ.wire_le h1ℓ)
  have hXp0 : ∀ j x, Xp j x ≠ [] := fun j x h =>
    LoopGraph.ewL_ne_nil (hadd j) (hsingle j) (hne j) x (by rw [← hXe j x, h]; rfl)
  -- the cups of the grading letters of the corners
  have Pc : ∀ j x, S.PathCups (a (cornerEnum ι j)) (Xp j x) := fun j x => (hPc j x).some
  -- the realization of the symmetric ranges of the sum and the hom spaces
  have hfin : ∀ A B : TargetRanges (symDagger (naturalDagger Od.Xs) eN), FiniteDimensional ℂ (A ⟶ B) :=
    finiteDimensional_hom_of_bim (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges
  -- the thinning of a presentation to at most the square of the realized dimension (Section 41.4, (VB2))
  have thinP : ∀ (X : TargetRanges (symDagger (naturalDagger Od.Xs) eN)) (B N : ℕ)
      (pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs) X),
      Fintype.card pr.ι ≤ B → (∀ i, wleaves (pr.P i) ≤ N) → 1 ≤ N →
      ∃ pr' : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs) X,
        Fintype.card pr'.ι ≤ max 1 B ∧ (∀ i, wleaves (pr'.P i) ≤ N) ∧ Nonempty pr'.ι ∧
        Fintype.card pr'.ι ≤ max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj pr'.obj.X).bim.ι ^ 2) := by
    intro X B N pr hB hN h1
    have := hfin X X
    obtain ⟨q, hq1, hq2, hqn, hql⟩ := SymPlGH.Paper.PrintedRows.exists_thin_pres_pad pr
    exact ⟨q, hq1.trans (max_le_max le_rfl hB), hql h1 hN, hqn, hq2.trans (max_le_max le_rfl (by
      rw [sq]; exact SymPlGH.Decision.Compile.Bal.finrank_hom_le (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges X X))⟩
  have hTw : ∀ L, 2 * (L + 1) ≤ d₀ → ∀ P ∈ plainWords (τ := Bool ⊕ κ) (L + 1),
      ∀ Q ∈ plainWords (τ := Bool ⊕ κ) (L + 1), ∀ f : real (gl Rs Ds) P ⟶ real (gl Rs Ds) Q,
        f ∈ (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs).S P Q :=
    fun L hL => GenAll.plainWords_mem hall (by omega) hL
  -- presentations from chain rows of the parts
  have presOf : ∀ (X : TargetRanges (symDagger (naturalDagger Od.Xs) eN)) (Sp : SumParts eN hj X) (L : ℕ),
      2 * (L + 1) ≤ d₀ → (∀ j, ChainRow Od (a (cornerEnum ι j)) (Sp.P j) L) →
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs) X,
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (L + 1),
          Module.finrank ℂ (X ⟶ real (gl Rs Ds) P)) ∧ (∀ i, wleaves (pr.P i) ≤ L + 1) ∧ Nonempty pr.ι ∧
        Fintype.card pr.ι ≤ max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj pr.obj.X).bim.ι ^ 2) := by
    intro X Sp L hL hrow
    choose ls hls hR using fun j => ChainRow.toWords hPD (hN (cornerEnum ι j)) (hrow j)
    obtain ⟨p0, hp0c, hp0l, -⟩ := RowIso.exists_pres_plain_pad _ (hTw L hL) (fun l hl => by
      rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨j, -, hj'⟩ := List.mem_flatMap.1 hl
        exact hls j l hj'
      · rw [List.mem_singleton] at hl
        rw [hl]
        exact Nat.zero_le _) (SumParts.rowIso OR OD he Sp hR)
    obtain ⟨q, hq1, hql, hqn, hqd⟩ := thinP X _ _ p0 hp0c hp0l (by omega)
    exact ⟨q, hq1.trans (max_le (le_max_left _ _) le_rfl), hql, hqn, hqd⟩
  -- the presented wraps of the extended grading letters
  have hwL : 2 * (2 * Λ.wire k ℓ + a' + 1) ≤ d₀ := by unfold wrapLenP at hd1; omega
  have hpU : ∀ x : GLetter (sumΦ fac hne).n,
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
        (sL fac hne Xp hXp hXp0 Pc eN hj sums x ⊗ (𝟙_ _ ⊗ sbL fac hne Xp hXp hXp0 Pc eN hj sums x)),
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (2 * Λ.wire k ℓ + a' + 1),
          Module.finrank ℂ ((sL fac hne Xp hXp hXp0 Pc eN hj sums x ⊗
            (𝟙_ _ ⊗ sbL fac hne Xp hXp hXp0 Pc eN hj sums x)) ⟶ real (gl Rs Ds) P)) ∧
        (∀ i, wleaves (pr.P i) ≤ 2 * Λ.wire k ℓ + a' + 1) ∧ Nonempty pr.ι ∧
        Fintype.card pr.ι ≤ max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj pr.obj.X).bim.ι ^ 2) := by
    intro x
    refine presOf _ ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).tensor horth he
      ((SumParts.unit eN hj).tensor horth he (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x))) _ hwL
      fun cc => ?_
    change ChainRow Od (a (cornerEnum ι cc)) ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc ⊗
      (𝟙_ _ ⊗ (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc)) _
    simp only [partsL_P, partsLb_P]
    exact ChainRow.mono Od _ (chainRow_wrapL_le Od F sums hXl x cc (chainRow_unit Od (a (cornerEnum ι cc))))
      (by omega)
  have hpL : ∀ (x : GLetter (sumΦ fac hne).n) (l : Bool ⊕ κ),
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
        (sL fac hne Xp hXp hXp0 Pc eN hj sums x ⊗ (gl Rs Ds l ⊗ sbL fac hne Xp hXp hXp0 Pc eN hj sums x)),
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (2 * Λ.wire k ℓ + a' + 1),
          Module.finrank ℂ ((sL fac hne Xp hXp hXp0 Pc eN hj sums x ⊗
            (gl Rs Ds l ⊗ sbL fac hne Xp hXp hXp0 Pc eN hj sums x)) ⟶ real (gl Rs Ds) P)) ∧
        (∀ i, wleaves (pr.P i) ≤ 2 * Λ.wire k ℓ + a' + 1) ∧ Nonempty pr.ι ∧
        Fintype.card pr.ι ≤ max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj pr.obj.X).bim.ι ^ 2) := by
    intro x l
    rcases l with b | x'
    · refine presOf _ ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).tensor horth he
        ((SumParts.ofDecomp (Y := fun j => aD Od (a (cornerEnum ι j)) (Dc (cornerEnum ι j)) b) horth he
          (OD b)).tensor horth he (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x))) _ hwL fun cc => ?_
      change ChainRow Od (a (cornerEnum ι cc)) ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc ⊗
        (aD Od (a (cornerEnum ι cc)) (Dc (cornerEnum ι cc)) b ⊗
          (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc)) _
      simp only [partsL_P, partsLb_P]
      exact chainRow_wrapL_le Od F sums hXl x cc (chainRow_move Od (a (cornerEnum ι cc)) ((hAlpha _).1 b))
    · refine presOf _ ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).tensor horth he
        ((SumParts.ofDecomp (Y := fun j => aR Od (a (cornerEnum ι j)) (Rc (cornerEnum ι j)) x') horth he
          (OR x')).tensor horth he (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x))) _ hwL fun cc => ?_
      change ChainRow Od (a (cornerEnum ι cc)) ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc ⊗
        (aR Od (a (cornerEnum ι cc)) (Rc (cornerEnum ι cc)) x' ⊗
          (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc)) _
      simp only [partsL_P, partsLb_P]
      exact chainRow_wrapL_le Od F sums hXl x cc (chainRow_move Od (a (cornerEnum ι cc)) ((hAlpha _).2 x'))
  choose pU hpUc hpUl hpUn hpUd using hpU
  choose pL hpLc hpLl hpLn hpLd using hpL
  -- the word lengths of the wraps
  have hw1 : 1 ≤ wrapLenP Λ k ℓ a' := one_le_wrapLenP Λ k ℓ a'
  have hw3 : 3 * (2 * Λ.wire k ℓ + a' + 1) ≤ d₀ := by unfold wrapLenP at hd1; omega
  have hw1' : 1 + (2 * Λ.wire k ℓ + a' + 1) ≤ d₀ := by unfold wrapLenP at hd1; omega
  have hwg : (2 * Λ.wire k ℓ + a' + 1) * mg ≤ d₀ := hd2
  -- the lengths of the sides of the rules
  have hfbAll : ∀ f ∈ sumFall fac, f ≤ LoopGraph.facBound k ℓ := by
    intro f hf
    obtain ⟨j, -, hj'⟩ := List.mem_flatMap.1 hf
    exact hfb j f hj'
  have hnr : ∀ r : Rule (sumΦ fac hne).n, r.Legal (sumΦ fac hne) →
      (r.lhs (sumΦ fac hne)).length ≤ Λ.side k ℓ ∧ r.rhs.length ≤ Λ.side k ℓ := by
    intro r _
    have h2 := hΛ.two_le_side k ℓ
    have hf := hΛ.facBound_le_side (k := k) h1ℓ
    cases r with
    | exch x y => simp only [Rule.lhs, Rule.rhs, List.length_cons, List.length_nil]; constructor <;> omega
    | cancel i s' => simp only [Rule.lhs, Rule.rhs, List.length_cons, List.length_nil]; constructor <;> omega
    | del i =>
      have := hfbAll _ (List.get_mem (sumFall fac) i)
      simp only [Rule.lhs, Rule.rhs, List.length_replicate, List.length_nil]
      constructor <;> omega
  -- the grades of the components and the strings of the input letters
  have hcl : ∀ c : ι, cls (a (cornerEnum ι ((cornerEnum ι).symm c))) = cls (a c) := fun c => by
    rw [Equiv.apply_symm_apply]
  have hTex : ∃ Tι : ∀ c : ι, LoopGraph.SpanTree g (cls (a c)), ∀ c,
      (Tι c).cnt = (Tr ((cornerEnum ι).symm c)).cnt ∧ (Tι c).InL = (Tr ((cornerEnum ι).symm c)).InL :=
    ⟨fun c => cast (congrArg (LoopGraph.SpanTree g) (hcl c)) (Tr ((cornerEnum ι).symm c)),
      fun c => spanTree_cast (hcl c) (Tr ((cornerEnum ι).symm c))⟩
  obtain ⟨Tι, hTι⟩ := hTex
  have hvex : ∃ vS : J → List (GLetter (sumΦ fac hne).n), ∀ y, vS y = normStr (sumΦ fac hne)
      (gradeS fac hne ((cornerEnum ι).symm (cJ y)) (gm ((cornerEnum ι).symm (cJ y)))
        ((Tι (cJ y)).cnt (edgeStr S.lab (Xz y)))) := ⟨_, fun _ => rfl⟩
  obtain ⟨vS, hvSd⟩ := hvex
  have hvS : ∀ y, (vS y).length ≤ Λ.word k ℓ := by
    intro y
    rw [hvSd]
    refine (length_normStr_gradeS fac hne _ _ _ (B := LoopGraph.normBound k ℓ * (2 * k + 2)) (fun t => ?_)
      (fun i => hfbAll _ (List.get_mem _ i))).trans ?_
    · rw [(hTι (cJ y)).1, ← hgm]
      refine (hnb _ _ t).trans ?_
      have hwl : (edgeStr S.lab (Xz y)).length ≤ 2 * k + 1 := (S.length_edgeStr_le (Xz y)).trans (hXzl y)
      push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : (edgeStr S.lab (Xz y)).length + 1 ≤ 2 * k + 2))
        (Nat.cast_nonneg _)
    · exact (Nat.mul_le_mul_right _ (hfl _)).trans (hΛ.word_le h1ℓ)
  have hexpS : ∀ y t, expoLo (hne ((cornerEnum ι).symm (cJ y))) (lkL fac hne ((cornerEnum ι).symm (cJ y))) (vS y) t ≡
      normal ((cornerEnum ι).symm (cJ y)) (edgeStr S.lab (Xz y)) t
        [ZMOD ((fac ((cornerEnum ι).symm (cJ y))).get t : ℤ)] := by
    intro y t
    rw [expoLo_lkL, hvSd, (hTι (cJ y)).1]
    have h1 := expo_normStr_modEq (Φ := sumΦ fac hne) (gradeS fac hne ((cornerEnum ι).symm (cJ y))
      (gm ((cornerEnum ι).symm (cJ y))) ((Tr ((cornerEnum ι).symm (cJ y))).cnt (edgeStr S.lab (Xz y))))
      (globL fac hne ((cornerEnum ι).symm (cJ y)) (t, true)).1
    rw [gradeS_globL, ord_globL, ← hgm] at h1
    exact h1
  -- the presented objects `Z v̄` of the input letters, from the chain row of their part at their corner
  have hdIn : 2 * (Λ.carCL k ℓ + 1) ≤ d₀ := by omega
  have presOf1 : ∀ (j : Fin (Fintype.card ι))
      (Z' : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (a (cornerEnum ι j)))))
      (V : TargetRanges (symDagger (naturalDagger Od.Xs) eN)) (Sp : SumParts eN hj V) (L : ℕ),
      2 * (L + 1) ≤ d₀ → ChainRow Od (a (cornerEnum ι j)) (Z' ⊗ Sp.P j) L →
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
        (flatSAt eN hj j Z' ⊗ V),
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (L + 1),
          Module.finrank ℂ ((flatSAt eN hj j Z' ⊗ V) ⟶ real (gl Rs Ds) P)) ∧ (∀ i, wleaves (pr.P i) ≤ L + 1) ∧
        Nonempty pr.ι ∧
        Fintype.card pr.ι ≤ max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj pr.obj.X).bim.ι ^ 2) := by
    intro j Z' V Sp L hL hrow
    have hrw := ChainRow.toWords hPD (hN (cornerEnum ι j)) hrow
    obtain ⟨ls, hls, hR⟩ := hrw
    obtain ⟨p0, hp0c, hp0l, -⟩ :=
      RowIso.exists_pres_plain_pad _ (hTw L hL) hls (rowIso_whiskerLeft_part (h := hj) eN OR OD Z' Sp hR)
    obtain ⟨q, hq1, hql, hqn, hqd⟩ := thinP _ _ _ p0 hp0c hp0l (by omega)
    exact ⟨q, hq1.trans (max_le (le_max_left _ _) le_rfl), hql, hqn, hqd⟩
  -- the sizes
  have hpt : ∀ t, Fintype.card (Gn.obj (S.tobj t)).bim.ι ≤ p := by
    rintro (⟨i, u, j⟩ | ⟨i, q, j⟩)
    · exact hU u
    · exact hC q
  have hsL := fun x => card_sL_le_of_le fac hne Xp hXp hXp0 Pc eN hj horth he sums Gn hpt hkr hXl x
  -- the counts
  have hA : Fintype.card (Bool ⊕ κ) ≤ alphSize (Fintype.card Od.Γ) := card_alphabet_le hκ
  have hN1 : wrapCount (alphSize (Fintype.card Od.Γ)) (2 * Λ.wire k ℓ + a') c kr (letDimSL Λ k ℓ p kr) ≤
      oddNSL Λ nI (Fintype.card Od.Γ) k ℓ a' p kr c :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hN2 : presCount (Fintype.card Od.Γ) (Λ.relCL k ℓ) c kr (ruleDimSL Λ k ℓ p kr) ≤
      oddNSL Λ nI (Fintype.card Od.Γ) k ℓ a' p kr c :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hN3 : presCount (Fintype.card Od.Γ) (Λ.carCL k ℓ) c kr (inDimSL Λ k ℓ p kr) ≤
      oddNSL Λ nI (Fintype.card Od.Γ) k ℓ a' p kr c :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hN0 : 1 ≤ oddNSL Λ nI (Fintype.card Od.Γ) k ℓ a' p kr c := le_max_left _ _
  have hB1 : Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (𝟙_ _)).bim.ι ≤ max kr c := by
    rw [card_unit_obj_eq]
    exact hkr.trans (le_max_left _ _)
  have hW1 : wrapLenP Λ k ℓ a' ≤ oddWP Λ k ℓ a' := wrapLenP_le_oddWP Λ k ℓ a'
  have hW2 : Λ.relCL k ℓ + 1 ≤ oddWP Λ k ℓ a' := relCL_le_oddWP Λ k ℓ a'
  have hW3 : Λ.carCL k ℓ + 1 ≤ oddWP Λ k ℓ a' := carCL_le_oddWP Λ k ℓ a'
  -- the input letters and their sizes
  let Zf : J → TargetRanges (symDagger (naturalDagger Od.Xs) eN) := fun y =>
    flatSAt (o := fun c => oN (a c)) eN hjι (cJ y) (incl (Corner.dagger (d := naturalDagger Od.Xs)
      (o := oN (a (cJ y)))) (S.inCorner (a (cJ y)) (Xz y) (hXz y)))
  -- the grading letters of the sum
  let ltrS : GLetter (sumΦ fac hne).n →
      GLetS (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs := fun x =>
    GLetS.ofPair (pairL fac hne Xp hXp hXp0 Pc eN hj sums x) (lamL_pos fac hne Xp hXp hXp0 Pc x)
      (pairL_r_gram fac hne Xp hXp hXp0 Pc eN hj he sums x) ⟨pU x, pL x⟩ (hpUl x) (fun l => hpLl x l) hall
      hw3 hw1' hwg hG
  have hU' : ∀ x i, wleaves ((ltrS x).W.unit.P i) ≤ wrapLenP Λ k ℓ a' := fun x i => hpUl x i
  have hL' : ∀ x l i, wleaves (((ltrS x).W.letter l).P i) ≤ wrapLenP Λ k ℓ a' := fun x l i => hpLl x l i
  -- the rules: the strands of the two sides and the conjugate strand, with their parts
  have hpR : ∀ (r : Rule (sumΦ fac hne).n) (_ : r.Legal (sumΦ fac hne)),
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
        ((strS ltrS (r.lhs (sumΦ fac hne))).V ⊗ (strS ltrS r.rhs).Vb),
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (Λ.relCL k ℓ + 1),
          Module.finrank ℂ (((strS ltrS (r.lhs (sumΦ fac hne))).V ⊗ (strS ltrS r.rhs).Vb) ⟶ real (gl Rs Ds) P)) ∧
        (∀ i, wleaves (pr.P i) ≤ Λ.relCL k ℓ + 1) ∧ Nonempty pr.ι ∧
        Fintype.card pr.ι ≤ max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj pr.obj.X).bim.ι ^ 2) := by
    intro r hr
    refine presOf _ ((SumParts.strandV horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        (r.lhs (sumΦ fac hne))).tensor horth he
      (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) r.rhs)) _
      (by omega) fun cc => ?_
    change ChainRow Od (a (cornerEnum ι cc))
      ((SumParts.strandV horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        (r.lhs (sumΦ fac hne))).P cc ⊗
      (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) r.rhs).P cc) _
    have e0 := SumParts.strandV_P horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x) cc
      (r.lhs (sumΦ fac hne))
    have e0' := SumParts.strandVb_P horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) cc
      r.rhs
    simp only [e0, e0', partsL_P, partsLb_P]
    refine ChainRow.mono Od _ (chainRow_ruleL_le Od F sums hXl hgenP hadd htriv hsingle hbound hXe cc _ _
      (fun t => ?_) ?_) (hΛ.relCL_le h1ℓ)
    · rw [expoLo_lkL, expoLo_lkL]
      have := (sumΦ fac hne).rule_expo r hr (globL fac hne cc (t, true)).1
      rwa [ord_globL] at this
    · have := hnr r hr
      omega
  choose pR hpRc hpRl hpRn hpRd using hpR
  let Rls := cupRules (Φ := sumΦ fac hne) ltrS pR
  have hB : ∀ r h i, wleaves ((Rls.B r h).P i) ≤ Λ.relCL k ℓ + 1 := fun r h i => hpRl r h i
  have hd3' : 2 * (Λ.relCL k ℓ + 1) + 2 * wrapLenP Λ k ℓ a' ^ Λ.side k ℓ ≤ d₀ := by omega
  have hd4' : 2 * (1 + redB (oddWoL Λ k ℓ) * (wrapLenP Λ k ℓ a' ^ oddWoL Λ k ℓ * (Λ.relCL k ℓ + 1))) +
      wrapLenP Λ k ℓ a' ^ oddWoL Λ k ℓ ≤ d₀ := by
    have := Nat.mul_le_mul_left (redB (2 * Λ.side k ℓ)) (Nat.mul_le_mul_left
      (wrapLenP Λ k ℓ a' ^ (2 * Λ.side k ℓ)) hMr1)
    unfold oddWoL; omega
  have hd5' : 2 * (Λ.carCL k ℓ + 1) + wrapLenP Λ k ℓ a' ^ Λ.word k ℓ ≤ d₀ := by omega
  let gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs :=
    ⟨sumΦ fac hne, ltrS, Rls, nchecks_of_genAll hall hw1 hU' hL' Rls hB hd3' hnr,
      overlapTests_of_genAll hall hw1 hU' hL' Rls hB (fun r h => (hnr r h).1) hd4'⟩
  have hpA : ∀ y : J, ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger
      (symDagger (naturalDagger Od.Xs) eN)) Gs) (Zf y ⊗ (strS ltrS (vS y)).Vb),
      Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (Λ.carCL k ℓ + 1),
        Module.finrank ℂ ((Zf y ⊗ (strS ltrS (vS y)).Vb) ⟶ real (gl Rs Ds) P)) ∧
      (∀ i, wleaves (pr.P i) ≤ Λ.carCL k ℓ + 1) ∧ Nonempty pr.ι ∧
        Fintype.card pr.ι ≤ max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj pr.obj.X).bim.ι ^ 2) := by
    intro y
    have key : ∀ (c : ι) (hc : cornerEnum ι ((cornerEnum ι).symm (cJ y)) = c)
        (hX : S.FitsFrom (a c) (a c) (Xz y)),
        ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
          (flatSAt (o := fun c => oN (a c)) eN hjι c (incl (Corner.dagger (d := naturalDagger Od.Xs)
            (o := oN (a c))) (S.inCorner (a c) (Xz y) hX)) ⊗ (strS ltrS (vS y)).Vb),
          Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (Λ.carCL k ℓ + 1),
            Module.finrank ℂ ((flatSAt (o := fun c => oN (a c)) eN hjι c (incl (Corner.dagger
              (d := naturalDagger Od.Xs) (o := oN (a c))) (S.inCorner (a c) (Xz y) hX)) ⊗
                (strS ltrS (vS y)).Vb) ⟶ real (gl Rs Ds) P)) ∧
          (∀ i, wleaves (pr.P i) ≤ Λ.carCL k ℓ + 1) ∧ Nonempty pr.ι ∧
        Fintype.card pr.ι ≤ max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj pr.obj.X).bim.ι ^ 2) := by
      intro c hc hX
      subst hc
      refine presOf1 ((cornerEnum ι).symm (cJ y)) (incl (Corner.dagger (d := naturalDagger Od.Xs)
        (o := oN (a (cornerEnum ι ((cornerEnum ι).symm (cJ y)))))) (S.inCorner _ (Xz y) hX)) _
        (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) (vS y))
        _ hdIn ?_
      have e0 := SumParts.strandVb_P horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        ((cornerEnum ι).symm (cJ y)) (vS y)
      simp only [e0, partsLb_P]
      exact ChainRow.mono Od _ (chainRow_inputL_le Od F sums hXl hgenP hadd htriv hsingle hbound hXe _ (Xz y) hX
        (hXzl y) (vS y) (hvS y) (hexpS y)) (hΛ.carCL_le h1ℓ)
    exact key (cJ y) (Equiv.apply_symm_apply _ _) (hXz y)
  choose pA hpAc hpAl hpAn hpAd using hpA
  have hvl : ∀ y, wrapLenP Λ k ℓ a' ^ (vS y).length ≤ wrapLenP Λ k ℓ a' ^ Λ.word k ℓ := fun y =>
    Nat.pow_le_pow_right hw1 (hvS y)
  let inp := cupInputs gc Zf vS (fun y => by rw [hvSd]; exact valid_normStr _) pA (fun y => (memN_of_genAll hall
    (hpAl y) (tensor_leaves (hpAl y) (pv_leaves hU' hL' _)) (by have := hvl y; omega) _).mem)
  have hsS : ∀ x, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (ltrS x).g.s).bim.ι ≤ letDimSL Λ k ℓ p kr := fun x => (hsL x).1
  have hsbS : ∀ x, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (ltrS x).g.sb).bim.ι ≤ letDimSL Λ k ℓ p kr := fun x => (hsL x).2
  have hBdim : ∀ r h, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (Rls.B r h).X).bim.ι ≤ ruleDimSL Λ k ℓ p kr := by
    intro r hr
    refine card_le_of_parts_rule fac hne Xp hXp hXp0 eN hj horth he Gn hpt hkr hXl
      ((SumParts.strandV horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        (r.lhs (sumΦ fac hne))).tensor horth he
      (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) r.rhs))
      (r.lhs (sumΦ fac hne)) r.rhs (fun cc => ?_) (n := Λ.side k ℓ) (by have := hnr r hr; omega)
    change (SumParts.strandV horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        (r.lhs (sumΦ fac hne))).P cc ⊗
      (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) r.rhs).P cc = _
    have e0 := SumParts.strandV_P horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x) cc
      (r.lhs (sumΦ fac hne))
    have e0' := SumParts.strandVb_P horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
      cc r.rhs
    simp only [e0, e0', partsL_P, partsLb_P]
  have hAdim : ∀ y, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (inp.A y).X).bim.ι ≤ inDimSL Λ k ℓ p kr := by
    intro (y : J)
    change Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (Zf y ⊗ (strS ltrS (vS y)).Vb)).bim.ι ≤ _
    have key : ∀ (c : ι) (hc : cornerEnum ι ((cornerEnum ι).symm (cJ y)) = c)
        (hX : S.FitsFrom (a c) (a c) (Xz y)),
        Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
          (flatSAt (o := fun c => oN (a c)) eN hjι c (incl (Corner.dagger (d := naturalDagger Od.Xs)
            (o := oN (a c))) (S.inCorner (a c) (Xz y) hX)) ⊗ (strS ltrS (vS y)).Vb)).bim.ι ≤
          inDimSL Λ k ℓ p kr := by
      intro c hc hX
      subst hc
      refine card_le_of_parts_input fac hne Xp hXp hXp0 eN hj horth he Gn hpt hkr hXl _ (Xz y) hX (hXzl y)
        (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) (vS y))
        (vS y) ?_ (hvS y)
      have e0 := SumParts.strandVb_P horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        ((cornerEnum ι).symm (cJ y)) (vS y)
      simp only [e0, partsLb_P]
    exact key (cJ y) (Equiv.apply_symm_apply _ _) (hXz y)
  have hwrapN : ∀ x (B : TargetRanges (symDagger (naturalDagger Od.Xs) eN)),
      Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj B).bim.ι ≤ max kr c →
      ∑ P ∈ listWords (τ := Bool ⊕ κ) (2 * Λ.wire k ℓ + a' + 1), Module.finrank ℂ
        ((ltrS x).g.F B ⟶ real (gl Rs Ds) P) ≤ oddNSL Λ nI (Fintype.card Od.Γ) k ℓ a' p kr c :=
    fun x B hB => (sum_finrank_wrap_le _ Rs Ds (ltrS x).g B hcc hkr (hsS x) (hsbS x) hB).trans
      ((wrapCount_mono hA le_rfl le_rfl).trans hN1)
  refine ⟨fun c => fac ((cornerEnum ι).symm c), fun c => hfl _, fun c => hfb _, ?_,
    ⟨gc, inp, none, ?_, ‹Fintype J›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, rfl, hpUn, hpLn, hpRn, hpAn, hpUd, hpLd, hpRd, hpAd,
    Equiv.refl J, fun y => ⟨rfl, hvS y⟩, Tι,
    fun c => gradeS fac hne ((cornerEnum ι).symm c) (gm ((cornerEnum ι).symm c)), fun c v hv i => ?_,
    fun c v v' i => ?_, fun y => hvSd y, hU', hL', hB, hpAl, fun x => ⟨hsS x, hsbS x⟩, hBdim, hAdim⟩
  · -- the factors of all components (Table 45.bounds, row 20)
    have e : sumFac (fun c => fac ((cornerEnum ι).symm c)) = (List.finRange (Fintype.card ι)).flatMap fac := by
      unfold sumFac
      congr 1
      funext j
      exact congrArg fac (Equiv.symm_apply_apply _ _)
    rw [e, List.length_flatMap, ← Fin.sum_univ_def]
    refine (Finset.sum_le_sum fun j _ => (hfC j).trans (LoopGraph.SpanTree.card_CE_le (Tr j))).trans ?_
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (LoopGraph.sum_card_R_le (fun j => cls (a (cornerEnum ι j))) Tr
      (fun j j' w hw => (cornerEnum ι).injective (hsepg _ _ w hw)))
  · -- the factors
    refine (List.ofFn_get (sumFall fac)).trans ?_
    have e : (fun j => fac ((cornerEnum ι).symm (cornerEnum ι j))) = fac :=
      funext fun j => by rw [Equiv.symm_apply_apply]
    show sumFall fac = (List.finRange (Fintype.card ι)).flatMap fun j => fac ((cornerEnum ι).symm (cornerEnum ι j))
    rw [e]
  · -- the input letters
    exact hJ.trans ((le_max_left _ _).trans (le_max_right _ _))
  · -- no bridges
    intro br hbr
    cases hbr
  · -- the presented wraps
    intro x
    exact ⟨⟨(hpUc x).trans (max_le hN0 (hwrapN x _ hB1)), fun i => (hU' x i).trans hW1⟩,
      fun l => ⟨(hpLc x l).trans (max_le hN0 (hwrapN x _ ((hcc l).trans (le_max_right _ _)))),
        fun i => (hL' x l i).trans hW1⟩⟩
  · -- the objects of the rules
    intro r h
    refine ⟨(hpRc r h).trans (max_le hN0 ?_), fun i => (hB r h i).trans hW2⟩
    exact (sum_finrank_listWords_le _ Rs Ds _ hcc hkr (Λ.relCL k ℓ + 1)).trans
      ((le_presCount hA (hBdim r h)).trans hN2)
  · -- the objects of the input letters
    intro y
    refine ⟨(hpAc y).trans (max_le hN0 ?_), fun i => (hpAl y i).trans hW3⟩
    exact (sum_finrank_listWords_le _ Rs Ds _ hcc hkr (Λ.carCL k ℓ + 1)).trans
      ((le_presCount hA (hAdim y)).trans hN3)
  · -- the grading letters
    intro x
    exact ⟨(hsS x).trans (le_max_left _ _), (hsbS x).trans (le_max_left _ _)⟩
  · intro r h
    exact (hBdim r h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro y
    exact (hAdim y).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro br hbr
    cases hbr
  · intro x
    exact memN_of_genAll hall (tensor_leaves (hU' x) (hU' x)) (hU' x) (by omega) _
  · intro x
    exact memN_of_genAll hall (tensor_leaves (hU' x) (hU' x)) (hU' x) (by omega) _
  · intro x l
    exact memN_of_genAll hall (tensor_leaves (hL' x l) (hU' x)) (hL' x l) (by omega) _
  · intro x l
    exact memN_of_genAll hall (tensor_leaves (hU' x) (hL' x l)) (hL' x l) (by omega) _
  · intro x X Y f hf
    exact memN_of_genAll hall (wp_leaves (ltrS x).W (ltrS x).hW (hU' x) (hL' x) X)
      (wp_leaves (ltrS x).W (ltrS x).hW (hU' x) (hL' x) Y)
      (by rw [← Nat.mul_add]; exact (Nat.mul_le_mul_left _ (hG X Y f hf)).trans hd2) _
  · intro x
    exact memN_of_genAll hall (a := 1) (fun _ => le_rfl)
      (wp_leaves (ltrS x).W (ltrS x).hW (hU' x) (hL' x) .empty) (by simp only [wleaves]; omega) _
  · intro x
    exact ⟨projN_of_genAll hall (hU' x) (by omega), fun l => projN_of_genAll hall (hL' x l) (by omega)⟩
  · intro r h
    exact projN_of_genAll hall (hB r h) (by omega)
  · intro y
    exact projN_of_genAll hall (hpAl y) (by omega)
  · intro r h
    exact nmem_of_genAll hall hw1 hU' hL' Rls hB hd3' r h (hnr r h).1 (hnr r h).2
  · intro w hw s₁ s₂ x H Jp _ hJp
    exact ovl_of_genAll hall hw1 hU' hL' Rls hB hd4' hw s₁ s₂ x H Jp hJp _
  · intro y
    have h2 : wrapLenP Λ k ℓ a' ^ (inp.v y).length ≤ wrapLenP Λ k ℓ a' ^ Λ.word k ℓ := hvl y
    exact memN_of_genAll hall (hpAl y) (tensor_leaves (hpAl y) (pv_leaves hU' hL' _)) (by omega) _
  · -- the grades vanish on the lattices of the relators
    have hv' : (Tr ((cornerEnum ι).symm c)).InL v := by
      rw [← (hTι c).2]
      exact hv
    exact gradeS_emod fac hne _ _ v (hgmL _ v hv') i
  · -- the grades are additive
    exact gradeS_add fac hne _ _ (hgmA _) v v' i

end RealizationAux

section RealizationSum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ}
  (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))
  {κ : Type} [Fintype κ] [DecidableEq κ] {Zc : Od.Γ → TargetRanges (tcDagger Od.Xs Od.gens)}
  (hPD : PairData (DaggerKaroubi.monoidalDagger (tcDagger Od.Xs Od.gens)) (tcChain Od) Zc)
  {ι : Type} [Fintype ι] (a : ι → Fin m) [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (oN (a c)))]
  (horthι : ∀ c c', c ≠ c' → oN (a c) ≫ oN (a c') = 0)
  (Dc : ∀ c, Bool → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN (a c)))))
  (Rc : ∀ c, κ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN (a c)))))
  (Ds : Bool → TargetRanges (symDagger (naturalDagger Od.Xs) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom))
  (Rs : κ → TargetRanges (symDagger (naturalDagger Od.Xs) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom))
  (Gs : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl Rs Ds) X ⟶ real (gl Rs Ds) Y))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} (Gn : BimFunctor (naturalDagger Od.Xs) Fr)

include F sums hPD horthι in
/-- **The graded realization at the sum of an orthogonal family of simple units**:
`oddGradedRealizationSumAtPrinted` at the sum of the images of the units in `T_c`, whose underlying endomorphism of the
unit is the sum of the units. -/
theorem oddGradedRealizationSumPrinted (hΛ : Λ.Valid)
    (LL : LoopLetterFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k)
    (hc : g.Checks) (hk : g.nv ≤ k) (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) (h1ℓ : 1 ≤ ℓ)
    {a' : ℕ} (hAlpha : ∀ c, AlphabetCL Od (tcUnit (oN (a c))) (Dc c) (Rc c) a')
    (hN : ∀ c, NormalColumns Od (tcUnit (oN (a c))) (Rc c) (Dc c) Zc)
    (hκ : Fintype.card κ ≤ 2 ^ (Fintype.card Od.Γ + 1))
    (OD : ∀ b, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)) (Ds b) (Fintype.card ι)
      fun j => flatSAt (o := fun c => oN (a c)) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom
        (symRange_tcSum horthι) (cornerEnum ι j) (aD Od (a (cornerEnum ι j)) (Dc (cornerEnum ι j)) b))
    (OR : ∀ x, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)) (Rs x) (Fintype.card ι)
      fun j => flatSAt (o := fun c => oN (a c)) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom
        (symRange_tcSum horthι) (cornerEnum ι j) (aR Od (a (cornerEnum ι j)) (Rc (cornerEnum ι j)) x))
    {E₀ d₀ mg : ℕ}
    (hall : GenAll (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)) Rs Ds Gs E₀ d₀)
    (hG : ∀ X Y, ∀ f ∈ Gs X Y, wleaves X + wleaves Y ≤ mg) (hd : oddD0P Λ k ℓ a' mg ≤ d₀)
    {J : Type} [Fintype J] {nI : ℕ} (hJ : Fintype.card J ≤ nI) (cJ : J → ι) (Xz : J → List (Tok m Od.Γ))
    (hXz : ∀ y, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (a (cJ y)) (a (cJ y)) (Xz y))
    (hXzl : ∀ y, (Xz y).length ≤ 2 * k + 1)
    (hsepg : ∀ c c' (w : List g.Letter), g.Path (cls (a c)) (cls (a c')) w → c = c')
    {p kr c : ℕ} (hU : ∀ u, Fintype.card (Gn.obj (U u)).bim.ι ≤ p)
    (hC : ∀ q, Fintype.card (Gn.obj (Od.chainTc q).obj.obj).bim.ι ≤ p) (hkr : Fr.k ≤ kr)
    (hcc : ∀ l, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)).ranges.obj (gl Rs Ds l)).bim.ι ≤ c) :
    ∃ fac : ι → List ℕ, (∀ c, (fac c).length ≤ k ^ 2) ∧ (∀ c, ∀ f ∈ fac c, f ≤ LoopGraph.facBound k ℓ) ∧
      (sumFac fac).length ≤ g.nv * (g.hL * g.hR) ∧ ∃ GR : GradedRealization (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
          (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)) Rs Ds Gs
          (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)).ranges
          (sumFac fac) (oddNSL Λ nI (Fintype.card Od.Γ) k ℓ a' p kr c) (oddWP Λ k ℓ a') (oddWoL Λ k ℓ) E₀
          (oddDmSL Λ k ℓ p kr),
        GR.brg = none ∧ (∀ x, Nonempty (GR.gc.ltr x).W.unit.ι) ∧ (∀ x l, Nonempty ((GR.gc.ltr x).W.letter l).ι) ∧
          (∀ r h, Nonempty (GR.gc.Rs.B r h).ι) ∧ (∀ z', Nonempty (GR.inp.A z').ι) ∧
          (∀ x, Fintype.card (GR.gc.ltr x).W.unit.ι ≤
            max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)).ranges.obj (GR.gc.ltr x).W.unit.obj.X).bim.ι ^ 2)) ∧
          (∀ x l, Fintype.card ((GR.gc.ltr x).W.letter l).ι ≤
            max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)).ranges.obj ((GR.gc.ltr x).W.letter l).obj.X).bim.ι ^ 2)) ∧
          (∀ r h, Fintype.card (GR.gc.Rs.B r h).ι ≤ max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)).ranges.obj (GR.gc.Rs.B r h).X).bim.ι ^ 2)) ∧
          (∀ z', Fintype.card (GR.inp.A z').ι ≤ max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)).ranges.obj (GR.inp.A z').X).bim.ι ^ 2)) ∧
          ∃ e : GR.inp.ι ≃ J, (∀ z', GR.inp.Z z' =
          flatSAt (o := fun c => oN (a c)) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom
            (symRange_tcSum horthι) (cJ (e z')) (incl (Corner.dagger (d := naturalDagger Od.Xs)
            (o := oN (a (cJ (e z'))))) ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).inCorner
              (a (cJ (e z'))) (Xz (e z')) (hXz (e z')))) ∧ (GR.inp.v z').length ≤ Λ.word k ℓ) ∧
          ∃ (T : ∀ c : ι, LoopGraph.SpanTree g (cls (a c)))
            (G : ι → (Fin g.nv × g.Pos → ℤ) → Fin GR.gc.Φ.n → ℤ),
            (∀ c v, (T c).InL v → ∀ i, G c v i % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            (∀ c v v' i, (G c (fun x => v x + v' x) i - (G c v i + G c v' i)) % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            (∀ z', GR.inp.v z' = normStr GR.gc.Φ (G (cJ (e z')) ((T (cJ (e z'))).cnt
              (edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab (Xz (e z')))))) ∧
          (∀ x, LeavesLe (wrapLenP Λ k ℓ a') (GR.gc.ltr x).W.unit.obj) ∧
          (∀ x l, LeavesLe (wrapLenP Λ k ℓ a') ((GR.gc.ltr x).W.letter l).obj) ∧
          (∀ r h, LeavesLe (Λ.relCL k ℓ + 1) (GR.gc.Rs.B r h)) ∧ (∀ z', LeavesLe (Λ.carCL k ℓ + 1) (GR.inp.A z')) ∧
          (∀ x, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)).ranges.obj (GR.gc.ltr x).g.s).bim.ι ≤ letDimSL Λ k ℓ p kr ∧
            Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)).ranges.obj (GR.gc.ltr x).g.sb).bim.ι ≤ letDimSL Λ k ℓ p kr) ∧
          (∀ r h, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)).ranges.obj (GR.gc.Rs.B r h).X).bim.ι ≤ ruleDimSL Λ k ℓ p kr) ∧
          (∀ z', Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)).ranges.obj (GR.inp.A z').X).bim.ι ≤ inDimSL Λ k ℓ p kr) :=
  oddGradedRealizationSumAtPrinted Λ Od F sums hPD a horthι Dc Rc _ Ds Rs Gs Gn hΛ (oSum_tcUnit_hom _) (symRange_tcSum
      horthι) LL
    hc hk hℓ h1ℓ hAlpha hN hκ OD OR hall hG hd hJ cJ Xz hXz hXzl hsepg hU hC hkr hcc

end RealizationSum

end SymPlGH.Decision.Loops.Cut

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut SymPlGH.Tensor.Symmetry
open SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile.Bal.Graded (LeavesLe)

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable {Λ : PlainLengths} (hΛ : Λ.Valid) (hMem : Λ.MemValid)
include hΛ hMem

section Call

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)
  (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
  (Q : CentralDuals Od.R.tcRangeCentralLetters)
  (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
  {hL hR : ℕ} (W : OddW Od hL hR) (Us : UnitSplit (naturalDagger Od.Xs)) (ℓ : ℕ)
  (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs)))
  {ι : Type} [Fintype ι] (a : ι → Fin Us.m) [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (Us.o (a c)))]
  (hs : ∀ c, SimpleUnit (tcDagger Od.Xs Od.gens) (tcUnit (Us.o (a c))))
  (hsep : CornerSep fun c => tcUnit (gens := Od.gens) (Us.o (a c)))

include τ in
set_option maxHeartbeats 3200000 in
/-- **The graded realization at the sum of the corners of the detector setups, within the printed rows 20 and the
rule (VB2)** (Table 45.bounds, Section 41.4): `exists_detGRP` when the units `a c` lie in distinct components of the
graph of nonzero cut letters and chains, with all cyclic factors together at most `m²` for the `m` simple units,
and every presentation thinned to at most the square of the realized dimension of its presented object (at least
one summand: a presentation of a zero object has the zero placeholder of `Pres.pad`). The original statement: GRD
form at the actual graph of the letters `W` at the cutoff `ℓ`, with the alphabets of the pair setups of the detector
ranges at the corners (chain length at most `a' ≥ 2q + 2`, `alphabetCL_detector_le`; normal columns,
`normalColumns_corner`), the moved letters and remainders of the sum decomposed over the corners, and every map of
bounded length with a bounded expression in the listed generators `Gs` of the sum. -/
theorem exists_detGRP_printed {k : ℕ} (hk : Us.m ≤ k) (hm : 0 < Us.m) (hℓ : 4 ≤ ℓ) {a' : ℕ} {q : ℕ} (hq : 1 ≤ q)
    (hΓq : Fintype.card Od.Γ ≤ 2 * q) (ha' : 2 * q + 2 ≤ a')
    (Gs : ∀ X Y : Word (Bool ⊕ (Finset Od.Γ × Bool)),
      Set (real (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep)) X ⟶
        real (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep)) Y))
    {E₀ d₀ mg : ℕ}
    (hall : GenAll (DaggerKaroubi.monoidalDagger (symDagger (tcDagger Od.Xs Od.gens)
      (oSum fun c => tcUnit (Us.o (a c))))) (detR Od rows fin Q sums Us a hs hsep)
        (detD Od rows fin Q sums Us a hs hsep) Gs E₀ d₀)
    (hG : ∀ X Y, ∀ f ∈ Gs X Y, wleaves X + wleaves Y ≤ mg)
    (hd : oddD0P Λ.toOddLengths k ℓ a' mg ≤ d₀)
    {J : Type} [Fintype J] {nI : ℕ} (hJ : Fintype.card J ≤ nI) (cJ : J → ι) (Xz : J → List (Tok Us.m Od.Γ))
    (hXz : ∀ y, (oddSetting (g := W.toLetterData.graph Us ℓ) Od Us.m Us.o (fun i => (Us.simple i).proj) Us.orth
      Us.sum (W.toLetterData.cls Us) W.z W.z_proj (W.toLetterData.o_le Us) W.U).FitsFrom (a (cJ y)) (a (cJ y))
        (Xz y))
    (hXzl : ∀ y, (Xz y).length ≤ 2 * k + 1)
    (hcomp : ∀ c c', (fullGraph W.toLetterData Us).Reachable (a c) (a c') → c = c')
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} (Gn : BimFunctor (naturalDagger Od.Xs) Fr)
    {p kr c : ℕ} (hU : ∀ u, Fintype.card (Gn.obj (W.U u)).bim.ι ≤ p)
    (hC : ∀ q, Fintype.card (Gn.obj (Od.chainTc q).obj.obj).bim.ι ≤ p) (hkr : Fr.k ≤ kr)
    (hcc : ∀ l, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom)).ranges.obj
        (gl (fun x => symMove (oSum fun c => tcUnit (Us.o (a c))) (detR Od rows fin Q sums Us a hs hsep x))
          (fun b => symMove (oSum fun c => tcUnit (Us.o (a c))) (detD Od rows fin Q sums Us a hs hsep b)) l)).bim.ι ≤
        c) :
    ∃ fac : ι → List ℕ, (∀ c, (fac c).length ≤ k ^ 2) ∧
      (∀ c, ∀ f ∈ fac c, f ≤ LoopGraph.facBound k ℓ) ∧
      (sumFac fac).length ≤ Us.m ^ 2 ∧ ∃ GR : GradedRealization (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
          (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom))
          (fun x => symMove (oSum fun c => tcUnit (Us.o (a c))) (detR Od rows fin Q sums Us a hs hsep x))
          (fun b => symMove (oSum fun c => tcUnit (Us.o (a c))) (detD Od rows fin Q sums Us a hs hsep b))
          (symMoveGens (oSum fun c => tcUnit (Us.o (a c))) (detR Od rows fin Q sums Us a hs hsep)
            (detD Od rows fin Q sums Us a hs hsep) Gs)
          (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom)).ranges
          (sumFac fac) (oddNSL Λ.toOddLengths nI (Fintype.card Od.Γ) k ℓ a' p kr c) (oddWP Λ.toOddLengths k ℓ a')
              (oddWoL Λ.toOddLengths k ℓ) E₀
          (oddDmSL Λ.toOddLengths k ℓ p kr),
        GR.brg = none ∧ (∀ x, Nonempty (GR.gc.ltr x).W.unit.ι) ∧ (∀ x l, Nonempty ((GR.gc.ltr x).W.letter l).ι) ∧
          (∀ r h, Nonempty (GR.gc.Rs.B r h).ι) ∧ (∀ z', Nonempty (GR.inp.A z').ι) ∧
          (∀ x, Fintype.card (GR.gc.ltr x).W.unit.ι ≤
            max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom)).ranges.obj (GR.gc.ltr x).W.unit.obj.X).bim.ι ^ 2)) ∧
          (∀ x l, Fintype.card ((GR.gc.ltr x).W.letter l).ι ≤
            max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom)).ranges.obj ((GR.gc.ltr x).W.letter l).obj.X).bim.ι ^ 2)) ∧
          (∀ r h, Fintype.card (GR.gc.Rs.B r h).ι ≤ max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom)).ranges.obj (GR.gc.Rs.B r h).X).bim.ι ^ 2)) ∧
          (∀ z', Fintype.card (GR.inp.A z').ι ≤ max 1 (Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom)).ranges.obj (GR.inp.A z').X).bim.ι ^ 2)) ∧
          ∃ e : GR.inp.ι ≃ J, (∀ z', GR.inp.Z z' =
          flatSAt (o := fun c => Us.o (a c)) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom
            (symRange_tcSum (sum_orth Od Us.o a hsep)) (cJ (e z'))
            (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := Us.o (a (cJ (e z')))))
              ((oddSetting (g := W.toLetterData.graph Us ℓ) Od Us.m Us.o (fun i => (Us.simple i).proj) Us.orth
                Us.sum (W.toLetterData.cls Us) W.z W.z_proj (W.toLetterData.o_le Us) W.U).inCorner
                (a (cJ (e z'))) (Xz (e z')) (hXz (e z')))) ∧ (GR.inp.v z').length ≤ Λ.word k ℓ) ∧
          ∃ (T : ∀ c : ι, LoopGraph.SpanTree (W.toLetterData.graph Us ℓ) (W.toLetterData.cls Us (a c)))
            (G : ι → (Fin (W.toLetterData.graph Us ℓ).nv × (W.toLetterData.graph Us ℓ).Pos → ℤ) →
              Fin GR.gc.Φ.n → ℤ),
            (∀ c v, (T c).InL v → ∀ i, G c v i % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            (∀ c v v' i, (G c (fun x => v x + v' x) i - (G c v i + G c v' i)) % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            (∀ z', GR.inp.v z' = normStr GR.gc.Φ (G (cJ (e z')) ((T (cJ (e z'))).cnt
              (edgeStr (oddSetting (g := W.toLetterData.graph Us ℓ) Od Us.m Us.o (fun i => (Us.simple i).proj)
                Us.orth Us.sum (W.toLetterData.cls Us) W.z W.z_proj (W.toLetterData.o_le Us) W.U).lab
                  (Xz (e z')))))) ∧
          (∀ x, LeavesLe (wrapLenP Λ.toOddLengths k ℓ a') (GR.gc.ltr x).W.unit.obj) ∧
          (∀ x l, LeavesLe (wrapLenP Λ.toOddLengths k ℓ a') ((GR.gc.ltr x).W.letter l).obj) ∧
          (∀ r h, LeavesLe (Λ.relCL k ℓ + 1) (GR.gc.Rs.B r h)) ∧ (∀ z', LeavesLe (Λ.carCL k ℓ + 1) (GR.inp.A z')) ∧
          (∀ x, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom)).ranges.obj (GR.gc.ltr x).g.s).bim.ι ≤ letDimSL Λ.toOddLengths k ℓ p kr ∧
            Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom)).ranges.obj (GR.gc.ltr x).g.sb).bim.ι ≤ letDimSL Λ.toOddLengths k ℓ p kr) ∧
          (∀ r h, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom)).ranges.obj (GR.gc.Rs.B r h).X).bim.ι ≤ ruleDimSL Λ.toOddLengths k ℓ p kr) ∧
          (∀ z', Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom)).ranges.obj (GR.inp.A z').X).bim.ι ≤ inDimSL Λ.toOddLengths k ℓ p kr) := by
  have hℓ2 : 2 ≤ ℓ := by omega
  obtain ⟨hnv, -, hrel⟩ := W.bounds Us ℓ hm hk
  have hG' : ∀ X Y, ∀ f ∈ symMoveGens (oSum fun c => tcUnit (Us.o (a c))) (detR Od rows fin Q sums Us a hs hsep)
      (detD Od rows fin Q sums Us a hs hsep) Gs X Y, wleaves X + wleaves Y ≤ mg := by
    rintro X Y f ⟨g, hg, -⟩
    exact hG X Y g hg
  have hsepg : ∀ c c' (w : List (W.toLetterData.graph Us ℓ).Letter),
      (W.toLetterData.graph Us ℓ).Path (W.toLetterData.cls Us (a c)) (W.toLetterData.cls Us (a c')) w → c = c' :=
    fun c c' w hw => hcomp c c' (fullGraph_reachable_of_path W.toLetterData Us w hw rfl rfl)
  have hbnd : (W.toLetterData.graph Us ℓ).nv * ((W.toLetterData.graph Us ℓ).hL * (W.toLetterData.graph Us ℓ).hR) ≤
      Us.m ^ 2 := by
    have hnv : W.toLetterData.nv Us ≤ Us.m := W.toLetterData.nv_le Us
    have hpos := LoopGraph.card_pos_le (W.checks Us ℓ τ hm hℓ)
    calc (W.toLetterData.graph Us ℓ).nv * ((W.toLetterData.graph Us ℓ).hL * (W.toLetterData.graph Us ℓ).hR)
        ≤ (W.toLetterData.graph Us ℓ).nv * (W.toLetterData.graph Us ℓ).nv := Nat.mul_le_mul_left _ hpos
      _ ≤ Us.m ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnv hnv
  refine ((oddGradedRealizationSumPrinted Λ.toOddLengths) Od (W.cutFacts Us ℓ τ hk hℓ2) (natural_hasOrthSums Od.Xs sums)
      Od.pair a
    (sum_orth Od Us.o a hsep)
    (fun c => (detU Od rows fin Q Us a hs c).letter id (corner_has_orth_sums (tc_hasOrthSums sums)))
    (fun c => (detU Od rows fin Q Us a hs c).remObjO id (corner_has_orth_sums (tc_hasOrthSums sums)) (tcChain Od))
    _ _ _ Gn hΛ (W.loopLetterFacts Us ℓ τ hk hℓ2) (W.checks Us ℓ τ hm hℓ) hnv hrel (by omega)
    (fun c => (alphabetCL_detector_le Od (tcUnit (Us.o (a c))) rows fin Q (hs c)
      (corner_has_orth_sums (tc_hasOrthSums sums)) hq hΓq).mono ha')
    (fun c => normalColumns_corner Od (tcUnit (Us.o (a c))) (detU Od rows fin Q Us a hs c) id
      (corner_has_orth_sums (tc_hasOrthSums sums)) (fun l => Od.letter_lact l))
    (card_cornerRemainders Od).le
    (sumLetterDecompN Od Us.o a hsep (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id)
    (sumRemDecompN Od Us.o a hsep (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id (tcChain Od))
    (genAll_symMove _ hall) hG' hd hJ cJ Xz hXz hXzl hsepg hU hC hkr hcc).imp
    fun fac H => ⟨H.1, H.2.1, H.2.2.1.trans hbnd, H.2.2.2⟩

end Call

section Organizers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
  {Od : OddDetectorData d} {hL hR : ℕ} (W : OddW Od hL hR)

/-- **The chosen units of distinct components lie in distinct components** of the graph of nonzero cut letters and
chains (the hypothesis of `exists_detGRP_printed` at the chosen units). -/
theorem organizers_unreachable (c c' : {i // oddOrg rows fin W i = i})
    (h : (fullGraph W.toLetterData (oddUs rows fin)).Reachable c.1 c'.1) : c = c' := by
  refine Subtype.ext ?_
  calc c.1 = oddOrg rows fin W c.1 := c.2.symm
    _ = oddOrg rows fin W c'.1 := congrArg Quot.out (SimpleGraph.ConnectedComponent.eq.2 h)
    _ = c'.1 := c'.2

end Organizers

end SymPlGH.Decision.Compile.Bal.OddCol
