module

public import SymPlGH.Paper.SharpCertificate.Theorem
public import SymPlGH.Paper.SharpCounts.Construction
public import SymPlGH.Paper.SharpCounts.VertexCount
public import SymPlGH.Paper.SharpCounts.ReplicaRoots
public import SymPlGH.Paper.SharpCounts.WeightsOfCert
public import SymPlGH.Paper.Section42ExactLines

@[expose] public section

attribute [local simp] Function.swap

/-!
# The even certificate of Theorem 42.2 with its itemised numbers

The construction of the even certificate at an outcome of Lemma 45.1 of finite raw type with `h = ℓ/2` grades and
wire types of dimension at most `n'^ℓ` (`exists_frame_of_primary_sharp`), with the numbers of Theorem 42.2: the
names and the unit are at most `n_sum` (Step 3), the bank letters of each shore, the displacement wires of a side, are
at most `3^(φ(ℓ) n^16)` (`sideOf`, Step 2, over the field of the `ℓ`-th roots of unity), a number whose square is
`n_dis` (`sideOf_sq`), and at most `n_dis` together, with two currents each, and the vertex coupons, one for each
nonzero listed field pair, are at most `n_wt` (`exists_frame_of_primary_counts`). -/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Decision.Branch SymPlGH.NativeOwner
open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.Decision.Even.Bound SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.ReplicaDatum PlanarCounting.Statement SymPlGH.Decision.Bounded SymPlGH.Assembly
open scoped BigOperators
open SymPlGH.Decision.Arithmetic (sortedLam sortedLam_coprime sortedLam_pos sortedWeight)

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- **The bound `3^(φ(ℓ) n^16)` of the displacement wires of one side**, `ℓ = 2^t`, `n' = n^4`, written with
`φ(2^t) = 2^(t-1)`. -/
def sideOf (w : PrimCert) : ℕ := 3 ^ (2 ^ (w.t - 1) * qOf w ^ 4)

/-- **`sideOf w = 3^(φ(ℓ) n^16)`**, `ℓ = 2^t`, `t ≥ 1`. -/
theorem sideOf_eq {w : PrimCert} (ht : 1 ≤ w.t) : sideOf w = 3 ^ (Nat.totient (2 ^ w.t) * w.n ^ 16) := by
  obtain ⟨s, hs⟩ : ∃ s, w.t = s + 1 := ⟨w.t - 1, by omega⟩
  rw [sideOf, hs, Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos s), qOf]
  simp only [Nat.add_sub_cancel, Nat.succ_sub_one, pow_one]
  ring_nf

/-- **The square of `3^(φ(ℓ) n^16)` is `n_dis`**, `t ≥ 1`. -/
theorem sideOf_sq {w : PrimCert} (ht : 1 ≤ w.t) : sideOf w ^ 2 = Bound.bankOf w := by
  obtain ⟨s, hs⟩ : ∃ s, w.t = s + 1 := ⟨w.t - 1, by omega⟩
  rw [sideOf, Bound.bankOf, hs, Nat.add_sub_cancel, ← pow_mul, pow_succ]
  ring_nf

/-- **The even certificate at an outcome of Lemma 45.1, with wire types of dimension at most `n'^ℓ`**
(Theorem 42.2, Step 1): at a certificate describing an outcome whose cyclic datum has finite raw type and which
passes the dyadic test, a well-formed frame at the cyclic datum with `ℓ/2` grades and the counts of the input bound
with every letter of dimension at most `n'^ℓ`, whose certificate passes the even checks with a true augmented
sentence; the sentence has a witness with lists in the native spaces of a native class of the replica. -/
theorem exists_frame_of_primary_counts (hJ : GradeOneJunctions) (hD : ClosingPadsDrop) (c : SheetCode)
    {w : PrimCert} {P : PrimaryData F B} (hm : CertMatches w P)
    (hmom : ∀ k j f, (w.moments.getD k []).getD j none = some f → f.length = w.n ∧ ∀ v, some v ∈ f → v < 2 ^ w.t)
    (hw : 1 ≤ w.t ∧ 2 ^ w.t ∣ w.couponExponent ∧ 2 ^ w.t ∣ w.period)
    (raw : P.cyclic.HasFiniteRawType) :
    ∃ Fr : CertFrame, Fr.FrameOK (cycData w.couponExponent w.period w.t w.n w.cExp w.moments) ∧ Fr.N = hSharp w ∧
      FrameCounts Fr (cycData w.couponExponent w.period w.t w.n w.cExp w.moments) (bankOf w) (namesOf w)
        (letterDimSharp w) ∧ Fr.nN + 1 ≤ namesOf w ∧
      (∃ bF bT : ℕ, bF ≤ sideOf w ∧ bT ≤ sideOf w ∧ bF + bT ≤ bankOf w ∧
        Fr.curs = (List.range (2 * (bF + bT))).map (fun i =>
          (decide (bF ≤ i / 2), (2 * Fr.N + i / 2, decide (i % 2 = 1)), if i % 2 = 1 then i - 1 else i + 1)) ∧
        Fr.nL = 2 * Fr.N + (bF + bT) + Fr.nV false + Fr.nV true) ∧
      Fr.nV false + Fr.nV true ≤ nWeights (cycData w.couponExponent w.period w.t w.n w.cExp w.moments) ∧
      (∀ Lr : List ℝ,
        evenValid moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments))
            (Fr.parts.shape moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments))) = true ∧
          ((evenAug (Fr.parts.shape moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments)))
            (layOf (Fr.parts.shape moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp
              w.moments))))).compileV
              []).Holds (SymPlGH.Decision.RealTest.envOf Lr)) ∧
      ∃ (Fam : LetterFamily (P.frame.replicaBy
          (P.cyclic.rootDigits sortedLam fun i => (sortedLam_pos i).ne')).residuePalette)
        (Mi : MirrorData (P.frame.replicaBy
          (P.cyclic.rootDigits sortedLam fun i => (sortedLam_pos i).ne')).residuePalette)
        (hn : P.n = Fr.parts.lay.q),
        NativePowers (Fam.nc Mi) Fr.parts.lay
          (Cert.powerSpan (Cert.cycAt P hn).2.2.2 (Cert.cycAt P hn).2.2.2.field.complexEmbedding) ∧
        ∀ Lr : List ℝ,
          layOf (Fr.parts.shape moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments))) =
            Fr.parts.lay ∧ ∃ A : ℕ → FM,
            EvenWitness (Fr.parts.shape moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments)))
              Fr.parts.lay Lr A (Fam.nc Mi) Fr.nN ∧
            ∀ (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ),
              (evenAug (Fr.parts.shape moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments)))
                Fr.parts.lay).mat
                (fillA (Fr.parts.shape moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments)))
                  Fr.parts.lay A v a)
                (entRolesOf (Fr.parts.shape moreQ c
                  (some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments)))).zslot 0 0 = zetaTwo P.t := by
  classical
  set d := cycData w.couponExponent w.period w.t w.n w.cExp w.moments with hd
  have hcyc : cycOf c w = some d := rfl
  have ht : P.t = w.t := hm.2.2.2.1
  have hn : P.n = w.n := hm.2.2.1
  obtain ⟨hlo, hro, -, -, -⟩ := datum_pairs_listed c hm hcyc
  obtain ⟨ht1, -, hlo2, -⟩ := gradeMod_eq_two_pow hm hw
  have hd21 : d.2.1 = 2 ^ P.t := hlo.symm.trans hlo2
  obtain ⟨s, hs⟩ : ∃ s, P.t = s + 1 := ⟨P.t - 1, by omega⟩
  have hph : 2 ^ P.t = 2 * 2 ^ s := by rw [hs, pow_succ, mul_comm]
  have hq₀ : 0 < P.n := Nat.zero_lt_of_lt (P.row ⟨0, P.positive⟩).2.isLt
  -- the mixed replica at the digit exponents `(1,1,1,3)`, prime to the tag period `N`
  set N := P.cyclic.tagPeriod with hNdef
  have hN : N = 2 ^ (P.t + 1) := rfl
  have h3 : Nat.Coprime 3 N := by rw [hN]; exact Nat.Coprime.pow_right _ (by norm_num)
  have hpos : ∀ i, sortedLam i ≠ 0 := fun i => (sortedLam_pos i).ne'
  have hcop : ∀ i, (sortedLam i).Coprime P.cyclic.tagPeriod := sortedLam_coprime h3
  obtain ⟨roots, -, -, -, -, -, -, htag, -, -, -, hraw, -⟩ :=
    P.cyclic.mixedReplicaAtRoots_spec (by norm_num) sortedLam hcop hpos
  have raw' := hraw raw
  have : Nonempty (Fin (P.n ^ 4)) := ⟨⟨0, pow_pos hq₀ _⟩⟩
  obtain ⟨⟨banks⟩, ⟨banksT⟩⟩ := banksOfCyclic (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos))
    (P.cyclic.mixedReplicaAtRoots sortedLam hcop hpos) (pow_pos hq₀ _) roots.1.choose roots.1.choose_spec raw'
  -- the letters of the table and the orders of the replica
  obtain ⟨E, -, -, -⟩ := exists_evenTableLetters (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos))
    banks.left banks.right banks.carry
    (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.field (AlgHom.id ℚ _) (fun _ => rfl)
    roots.lower.2
  have divides : 2 ^ P.t ∣ (P.cyclic.mixedReplicaAtRoots sortedLam hcop hpos).tagPeriod := by
    rw [htag]; exact Nat.pow_dvd_pow 2 (Nat.le_succ _)
  have twoPower : ∃ a : ℕ, 2 ^ P.t = 2 ^ a := ⟨_, rfl⟩
  have rep := mixedReplicaOver P.frame (P.cyclic.rootDigits sortedLam hpos) sortedLam
    (P.cyclic.rootDigits_read sortedLam hpos)
  have hord : ∀ sh, framedOrder (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)) sh = d.2.1 := by
    intro sh
    cases sh
    · exact rep.orderL.trans ((frameLeft_order P).trans ((cycLeft_order P).symm.trans hlo))
    · exact rep.orderR.trans ((frameRight_order P).trans ((cycRight_order P).symm.trans hro))
  have hord2 : ∀ sh, framedOrder (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)) sh ∣ 2 * 2 ^ s := by
    intro sh
    rw [hord sh, hd21, hph]
  -- the entrance at `h = 2^s` grades
  have hle : 2 ^ s ≤ (P.cyclic.mixedReplicaAtRoots sortedLam hcop hpos).tagPeriod := by
    rw [htag]
    exact (Nat.pow_le_pow_right two_pos (by omega) : 2 ^ s ≤ 2 ^ (P.t + 1))
  obtain ⟨rowOne, colOne⟩ := hJ E divides twoPower (2 ^ s) Nat.one_le_two_pow hph (hord2 false) (hord2 true)
  obtain ⟨data, hsF, hsT, hvF, hvT, hdd⟩ :=
    exists_entranceSeedData_half E divides twoPower (Nat.two_pow_pos s) hle hph rowOne colOne
  obtain ⟨data', hstr', hdd'⟩ := hD E divides twoPower data hsF hsT hvF hvT
  obtain ⟨Cpl, FD, hfield, block, field, ent, hentN, hstrE, hzL, ty, hVS⟩ :=
    exists_entranceInput_two data'
      { listOne := fun _ => false, types := fun _ => [], extraLabels := [], tr := fun _ x => x, rail := fun _ => false,
        stripShape := fun _ _ _ => True } hord2 (Lz := 2 ^ s + 1) (fun s' m => (hdd' s' m).trans (hdd s' m))
  -- the names and their bound
  have finite : ∀ n (word : Fin n → Bool),
      (ResidueBoundaryGadget.rays (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).residuePalette
        word).Finite := by
    intro n word
    rw [← ResidueBoundaryGadget.phaseLoosened_rays_eq _ (2 ^ P.t) word
      (P.cyclic.mixedReplicaAtRoots sortedLam hcop hpos).entryPeriodic]
    exact (P.cyclic.mixedReplicaAtRoots sortedLam hcop hpos).finite_markedRays_of_rawType raw' word
  have finite' : ∀ n (word : Fin n → Bool),
      (ResidueBoundaryGadget.rays
        (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).transpose.residuePalette word).Finite := by
    intro n word
    apply ((P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).finite_transposedFramedRays word).mpr
    exact ResidueBoundaryGadget.finite_rays_transpose _ (fun i => !word i) word (fun i => (Bool.not_not _).symm)
      (finite _ _)
  have hEN : EvenNames E := evenNames_of_letters E banksT.left banksT.carry divides twoPower
    (FieldReaderCycle.nativeSourceOne banks.carry.large) roots.lower.2 roots.lower.2 finite finite'
  obtain ⟨lRoot, rRoot, dRoot, lRead, rRead, dRead⟩ :=
    (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).exists_originalBankRootCoefficients banks.left
      banks.right banks.carry roots.lower.2
  obtain ⟨-, -, dRoot', -, -, dRead'⟩ :=
    (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).transpose.exists_originalBankRootCoefficients
      banksT.left banksT.right banksT.carry roots.lower.2
  have hqw : P.n ^ 4 = qOf w := by rw [hn]; rfl
  have hNw : N = hOf w := by rw [hN, ht]; rfl
  have hbank : 3 ^ (Nat.totient (P.cyclic.mixedReplicaAtRoots sortedLam hcop hpos).tagPeriod * (P.n ^ 4) ^ 4) =
      bankOf w := by
    rw [htag, hqw, ← hNdef, hNw, totient_hOf]; rfl
  have hB : ∀ {n : ℕ} (Z : Fin n → Word) (p : ∀ i, Matrix (WordAssign E.dim (Z i)) (WordAssign E.dim (Z i)) ℂ),
      (∀ i, (OldTable.flatObj E (Z i)).IsMinimal (p i)) →
      (∀ i j, Equivalent (OldTable.flatObj E (Z i)) (OldTable.flatObj E (Z j)) (p i) (p j) → i = j) →
        n ≤ namesOf w ∧ ∀ i, isoRank (p i) ≤ namesOf w := by
    intro n Z p hmin hdist
    have h := evenNames_le_of_cyclic banksT.left E (P.cyclic.mixedReplicaAtRoots sortedLam hcop hpos) banksT.carry
      divides twoPower (FieldReaderCycle.nativeSourceOne banks.carry.large) dRoot dRead finite dRoot' dRead' finite'
      lRoot lRead rRoot rRead Z p hmin hdist
    have e : nameBound (P.n ^ 4) (P.cyclic.mixedReplicaAtRoots sortedLam hcop hpos).tagPeriod
        (3 ^ (Nat.totient (P.cyclic.mixedReplicaAtRoots sortedLam hcop hpos).tagPeriod * (P.n ^ 4) ^ 4))
        (3 ^ (Nat.totient (P.cyclic.mixedReplicaAtRoots sortedLam hcop hpos).tagPeriod * (P.n ^ 4) ^ 4)) =
          namesOf w := by
      rw [hbank, htag, hqw, ← hNdef, hNw]; rfl
    rw [e] at h
    exact h
  have hP : ∀ s, Fintype.card (TableBank banks.left banks.right s) ≤ bankOf w := fun s =>
    (card_tableBank_le banks.left banks.right (P.cyclic.mixedReplicaAtRoots sortedLam hcop hpos) s).trans
      (le_of_eq hbank)
  -- the dimensions of the letters
  have hdimq : letterDimSharp w = (P.n ^ 4) ^ (2 * 2 ^ s) := by
    unfold letterDimSharp
    rw [← hqw, ← ht, hph]
  have hstrD : ∀ s' j, 1 ≤ j → j ≤ ent.N → (dimsOf E.dim (ent.str s' j)).prod ≤ letterDimSharp w := by
    intro s' j h1 hj
    rw [hdimq, hstrE]
    rw [hentN] at hj
    exact prod_dimsOf_le E _ ((hstr' s' j h1 hj).trans (by omega))
  have hzD : ∀ s' n, n < ent.fieldCount s' → (dimsOf E.dim (ent.zword s' n)).prod ≤ letterDimSharp w := by
    intro s' n _
    rw [hdimq]
    exact prod_dimsOf_le E _ ((hzL s' n).trans (by have := Nat.one_le_two_pow (n := s); omega))
  have hbD : ∀ s' m, m < Construction.nBank banks.left banks.right s' →
      E.dim (E.bankN s' (Construction.bankLab banks.left banks.right s' m)) ≤ letterDimSharp w := by
    intro s' m _
    rw [hdimq]
    have h1 : 1 ≤ 2 * 2 ^ s := by have := Nat.one_le_two_pow (n := s); omega
    exact (E.dim_le_self _).trans (Nat.le_self_pow (by omega) _)
  -- the vertex coupons
  have hz0 : zetaTwo P.t ≠ 0 := fun h0 => by
    have h := zetaTwo_pow P.t
    rw [h0, zero_pow (pow_ne_zero _ two_ne_zero)] at h
    exact zero_ne_one h
  have hLO : P.frame.residuePalette.leftOrder = d.2.1 := (frameLeft_order P).trans ((cycLeft_order P).symm.trans hlo)
  have hRO : P.frame.residuePalette.rightOrder = d.2.1 :=
    (frameRight_order P).trans ((cycRight_order P).symm.trans hro)
  have hN2 : 2 * ent.N ≤ d.2.1 := by rw [hentN, hd21, hph]
  obtain ⟨vsel, hvsel, hcover, hnV'⟩ := Construction.exists_vsel_count ent hVS (d := d) (q₀ := w.n) hz0 hord hN2 (by
    intro sh p hp hpz
    have hmem : (shorePairs d sh).getD p (0, []) ∈ shorePairs d sh := by
      rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp
    cases sh
    · obtain ⟨k, κ, hκ, hgk, hval⟩ := mark_left hm hpos hmem
      obtain ⟨x, hx, hxs⟩ := codeLeft_label hm _ hmem hpz
      refine ⟨k, κ, hκ, ?_, ?_, hval⟩
      swap
      · obtain ⟨a, ha, hsa⟩ := replicaPat_isSome_const (n := P.n) (by rw [hn]; exact hx) hxs
        exact ⟨a, ha, hn ▸ hsa⟩
      rw [hLO] at hgk
      exact hgk
    · obtain ⟨k, κ, hκ, hgk, hval⟩ := mark_right hm hpos hmem
      obtain ⟨x, hx, hxs⟩ := codeRight_label hm _ hmem hpz
      refine ⟨k, κ, hκ, ?_, ?_, hval⟩
      swap
      · obtain ⟨a, ha, hsa⟩ := replicaPat_isSome_const (n := P.n) (by rw [hn]; exact hx) hxs
        exact ⟨a, ha, hn ▸ hsa⟩
      rw [hRO] at hgk
      exact hgk)
  have hnV : ∀ sh, (vsel sh).length ≤ (shorePairs d sh).length * ent.N := fun sh =>
    ((hnV' sh).trans (List.length_filter_le _ _)).trans (Nat.le_mul_of_pos_right _ ent.N_pos)
  -- the laws of `ζ`
  have hz : ZetaLaws d.1 d.2.2.1 (P.n ^ 4) d.2.2.2.1 (zetaTwo P.t) (CertFrame.hadM E) := by
    refine Construction.zetaLaws_hadM (E := E) (fun h0 => ?_) (fun htpos => ?_) ?_ (fun x y => ?_)
    · show zetaTwo P.t = 1
      rw [ht, show w.t = 0 from h0, zetaTwo_zero]
    · show zetaTwo P.t ^ 2 ^ (w.t - 1) = -1
      obtain ⟨s, hs⟩ : ∃ s, w.t = s + 1 := ⟨w.t - 1, by have : 0 < w.t := htpos; omega⟩
      rw [ht, hs, Nat.add_sub_cancel]
      exact zetaTwo_half s
    · show zetaTwo P.t ^ 2 ^ w.t = 1
      rw [← ht]; exact zetaTwo_pow _
    · show (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.field.complexEmbedding
          ((P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.block x y) =
        zetaTwo P.t ^ ((List.range 4).map fun i =>
          sortedWeight i * (w.cExp.getD (digit w.n x.val i) []).getD (digit w.n y.val i) 0).sum
      rw [P.frame.replicaBy_presentation_block_apply]
      show (P.cyclic.rootField 4).complexEmbedding (∏ i, (P.cyclic.rootDigits sortedLam hpos i)
        (P.frame.gaugedBlock ((digits P.n 4) x i) ((digits P.n 4) y i))) = _
      rw [map_prod]
      have hC : ∀ a b : Fin P.n, F.complexEmbedding (P.C a b) = zetaTwo P.t ^ ((w.cExp.getD a []).getD b 0) :=
        hm.2.2.2.2.2.2.2.2.2.2.2.1
      have hterm : ∀ i : Fin 4, (P.cyclic.rootField 4).complexEmbedding ((P.cyclic.rootDigits sortedLam hpos i)
          (P.frame.gaugedBlock ((digits P.n 4) x i) ((digits P.n 4) y i))) =
          zetaTwo P.t ^ (sortedWeight i * (w.cExp.getD (digit w.n x.val i) []).getD (digit w.n y.val i) 0) := by
        intro i
        refine (P.cyclic.rootDigits_read sortedLam hpos i _).trans ?_
        rw [← FramedProductData.presentation_block_eq]
        show F.complexEmbedding (P.frame.presentation.block ((digits P.n 4) x i) ((digits P.n 4) y i)) ^
          sortedLam i = _
        rw [Primary.primaryFrame_block, hC, digits_val, digits_val, ← pow_mul, mul_comm]
        simp only [hn, sortedLam]
      rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_pow_eq_pow_sum, FrameNums.list_sum_range,
        ← Fin.sum_univ_eq_sum_range
          (fun i => sortedWeight i * (w.cExp.getD (digit w.n x.val i) []).getD (digit w.n y.val i) 0)]
  -- the replica test on the mark leg
  have hHT : ReplicaHeadTail banks.left P.n (rfl : P.n ^ 4 = P.n ^ 4) :=
    replicaHeadTail_of_frt P.cyclic raw rfl rep P.cyclic.rootsAt P.cyclic.even h3 banks.left
  -- the certificate
  have hmod : d.2.1 ∣ 2 * ent.N := by rw [hentN, hd21, hph]
  -- the banks of the two shores together: at most `n_dis` currents (Step 2, over the field of the `ℓ`-th roots)
  have hP2 : ∀ s, Fintype.card (TableBank banks.left banks.right s) ≤ 3 ^ (Nat.totient (2 ^ P.t) * (P.n ^ 4) ^ 4) := by
    intro s
    rw [Fintype.card_eq_nat_card]
    cases s
    · have h := card_label_le_of_roots banks.left (Nat.two_pow_pos P.t) (replica_block_pow hpos)
        (replica_left_roots hm hpos) (replica_right_roots hm hpos)
      rw [Fintype.card_fin] at h
      exact h
    · have h := card_label_le_of_roots banks.right (Nat.two_pow_pos P.t) (replica_block_pow hpos)
        (replica_left_roots hm hpos) (replica_right_roots hm hpos)
      rw [Fintype.card_fin] at h
      exact h
  have hsum : Construction.nBank banks.left banks.right false + Construction.nBank banks.left banks.right true ≤
      Bound.bankOf w := by
    have htot : Nat.totient (2 ^ P.t) = 2 ^ s := by
      rw [hs, Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos s)]
      simp
    have ha : 1 ≤ 2 ^ s * (P.n ^ 4) ^ 4 := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h3 : 2 ≤ 3 ^ (2 ^ s * (P.n ^ 4) ^ 4) :=
      (show 2 ≤ 3 ^ 1 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) ha)
    have e : bankOf w = 3 ^ (2 ^ s * (P.n ^ 4) ^ 4) * 3 ^ (2 ^ s * (P.n ^ 4) ^ 4) := by
      show 3 ^ (2 ^ w.t * (w.n ^ 4) ^ 4) = _
      rw [← pow_add, ← ht, ← hn, hph]
      ring_nf
    have h1 := hP2 false
    have h2 := hP2 true
    rw [htot] at h1 h2
    rw [e]
    calc Construction.nBank banks.left banks.right false + Construction.nBank banks.left banks.right true
        ≤ 3 ^ (2 ^ s * (P.n ^ 4) ^ 4) + 3 ^ (2 ^ s * (P.n ^ 4) ^ 4) := Nat.add_le_add h1 h2
      _ = 2 * 3 ^ (2 ^ s * (P.n ^ 4) ^ 4) := by ring
      _ ≤ 3 ^ (2 ^ s * (P.n ^ 4) ^ 4) * 3 ^ (2 ^ s * (P.n ^ 4) ^ 4) := Nat.mul_le_mul_right _ h3
  have hside : ∀ s', Construction.nBank banks.left banks.right s' ≤ sideOf w := by
    intro s'
    have h := hP2 s'
    have htot : Nat.totient (2 ^ P.t) = 2 ^ s := by
      rw [hs, Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos s)]
      simp
    rw [htot] at h
    have e : 2 ^ (w.t - 1) * qOf w ^ 4 = 2 ^ s * (P.n ^ 4) ^ 4 := by
      rw [qOf, ← ht, ← hn, hs, Nat.add_sub_cancel]
    show _ ≤ 3 ^ (2 ^ (w.t - 1) * qOf w ^ 4)
    rw [e]
    exact h
  obtain ⟨Fr, FO, hFN, FC, hNU, hcurs, hnVF, hnL, hval, Qr, hq0, ⟨hq', hNP⟩, hQr⟩ :=
    Construction.exists_cert_of_data_counts (MirrorData.ofControl banks.right.control)
    (bankDuals E) ent ty hfield hEN (d := d) (q₀ := P.n) rfl hn.symm hmod hz vsel hvsel hcover hnV hHT hP hB
    hstrD hzD hbD c
  have hSh : hSharp w = 2 ^ s := by
    have e := two_mul_hSharp (show 1 ≤ w.t by omega)
    rw [← ht, hph] at e
    omega
  have hFN' : Fr.N = ent.N := hFN
  refine ⟨Fr, FO, hFN.trans (hentN.trans hSh.symm), FC, hNU, ⟨_, _, hside false, hside true, hsum,
    by rw [hcurs, hFN'], by
    rw [hnL, hnVF, hnVF, hFN']⟩, ?_, hval,
    Qr.family (siteKinds banks.left banks.right), _, hq0.symm,
    hNP.mono (markTables_le_powerSpan_cycAt P hpos hcop hq0.symm hq'), hQr⟩
  rw [hnVF, hnVF]
  have e1 := (hnV' false).trans (length_filter_le_shoreWeights hmom false)
  have e2 := (hnV' true).trans (length_filter_le_shoreWeights hmom true)
  exact Nat.add_le_add e1 e2

end SymPlGH.Decision.Even.Exist
