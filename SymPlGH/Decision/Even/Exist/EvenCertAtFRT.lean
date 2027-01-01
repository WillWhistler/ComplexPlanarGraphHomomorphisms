module

public import SymPlGH.Decision.Even.Exist.VertexSelection
public import SymPlGH.Decision.Even.Exist.CycReplica
public import SymPlGH.Decision.Even.Exist.EvenNamesOfLetters
public import SymPlGH.Decision.Even.Exist.EvenCovered
public import SymPlGH.Decision.Even.Exist.Replica
public import SymPlGH.Decision.Even.Exist.ReplicaHeadTailFrt
public import SymPlGH.Decision.Even.Exist.SeedData
public import SymPlGH.Decision.Even.Exist.BankDualsOfBank
public import SymPlGH.Decision.Even.CertVnDatum
public import SymPlGH.Decision.ReplicaDatum.TwoPort
public import SymPlGH.Decision.ReplicaDatum.Frame
public import SymPlGH.Decision.ReplicaDatum.MixedStatement
public import SymPlGH.Decision.Even.Bound.EvenBound
public import SymPlGH.Decision.Even.Bound.NameBound
public import SymPlGH.Assembly.OuterJoin

@[expose] public section

attribute [local simp] Function.swap

/-!
# The sorted even branch is covered

Theorem 42.2 (the construction at FRT), Section 42 and Theorems 41.3 and 45.2: at a code of
the sorted even branch denoting a sheet of finite raw type, the canonical candidate of Theorem 11.1 passes the full
check, and the certificate constructed at the mixed replica of its cyclic datum at the digit exponents `(1,1,1,3)`
(four digits; the tag period `N = 2^(t+1)` is prime to `3`) passes the even checks with a true augmented sentence, with
parts of code at most `evenInputBound c`. So the list of the parts of bounded code at all candidates covers the branch
(`sortedEvenCovered`).

The mixed replica `D'` of the frame of the cyclic datum (`mixedReplicaAtRoots_spec`) carries a conjugation and the
square roots, replay banks for itself and its transpose (`banksOfCyclic`), the letters of the replay table
(`exists_evenTableLetters`), the bank duals (`bankDuals`), the entrance coupons with the normalized vertex states
(`exists_entranceInput_at_period`), the names (`evenNames_of_letters`) with their bound (`evenNames_le_of_cyclic`),
and the replica test on the mark leg (`replicaHeadTail_of_frt`, through `mixedReplicaOver`). Every listed field pair
of the code is, up to a nonzero scalar, the field of a mark of `D'` with the residue of the pair (`mark_left`,
`mark_right`), so the vertex coupons exist (`Construction.exists_vsel`); the Hadamard slot reads `ζ` at the weighted
sums of the edge exponents (`Construction.zetaLaws_hadM`). The certificate is that of
`Construction.exists_cert_of_data`.
-/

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

/-- **A listed pair of the shore `L` is a mark of the mixed replica** up to the scalar `C^6`, with the residue of the
pair. -/
theorem mark_left {w : PrimCert} {P : PrimaryData F B} (hm : CertMatches w P) (hpos : ∀ i, sortedLam i ≠ 0)
    {p : ℕ × Pat} (hp : p ∈ codeLeft w) :
    ∃ (k : ℕ) (κ : ℂ), κ ≠ 0 ∧
      framedGrade (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)) false k %
          P.frame.residuePalette.leftOrder = p.1 % P.frame.residuePalette.leftOrder ∧
      ∀ a, a < P.n ^ 4 → (P.cyclic.rootField 4).complexEmbedding
        (((framedFieldsOf (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)) false).getD k fun _ => 0) a) =
          κ * (replicaPat w.n p.2 a).elim 0 fun e => zetaTwo P.t ^ e := by
  obtain ⟨C, hC, μ, hv, hg⟩ := codeLeft_spec hm hp
  have hμ : coefficientLeftLabel P.cyclic.embed.toRingHom ((coefficientLeftLabel P.cyclic.embed.toRingHom).symm μ) =
      μ := Equiv.apply_symm_apply _ _
  set ν := (coefficientLeftLabel P.cyclic.embed.toRingHom).symm μ
  have hf : ∀ x : Fin P.n, F.complexEmbedding (P.frame.presentation.leftFields.get ν x) =
      F.complexEmbedding C * patVal (zetaTwo P.t) p.2 x.val := by
    intro x
    rw [← cyc_embed P (P.frame.presentation.leftFields.get ν x), ← cycLeft_get P ν x, hμ]
    exact hv x
  obtain ⟨μ', hgr', hget'⟩ := P.frame.exists_replicaByLeftLabel (P.cyclic.rootDigits sortedLam hpos) ν
  refine ⟨μ'.val, F.complexEmbedding C ^ 6, pow_ne_zero _ ((map_ne_zero _).mpr hC), ?_, fun a ha => ?_⟩
  · have h1 : framedGrade (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)) false μ'.val =
        (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).residuePalette.left_grade μ' := by
      simp [framedGrade, μ'.isLt]
    have hL : P.frame.residuePalette.leftOrder.gcd (2 ^ P.t) = P.frame.residuePalette.leftOrder :=
      Nat.gcd_eq_left (by rw [frameLeft_order]; exact Nat.gcd_dvd_right _ _)
    rw [h1, hgr', ← hg, ← hμ, cycLeft_grade, hL, Nat.mod_mod]
  · show (P.cyclic.rootField 4).complexEmbedding
      (((colourFields (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.leftFields).getD μ'.val
        fun _ => 0) a) = _
    rw [colourFields_getD _ μ' a ha, hget', ← hm.2.2.1]
    exact replica_patVal F.complexEmbedding (P.cyclic.rootField 4).complexEmbedding
      (P.cyclic.rootDigits sortedLam hpos) (P.cyclic.rootDigits_read sortedLam hpos) _ _ _ _ hf ⟨a, ha⟩

/-- **A listed pair of the shore `R` is a mark of the mixed replica** up to the scalar `C^6`, with the residue of the
pair. -/
theorem mark_right {w : PrimCert} {P : PrimaryData F B} (hm : CertMatches w P) (hpos : ∀ i, sortedLam i ≠ 0)
    {p : ℕ × Pat} (hp : p ∈ codeRight w) :
    ∃ (k : ℕ) (κ : ℂ), κ ≠ 0 ∧
      framedGrade (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)) true k %
          P.frame.residuePalette.rightOrder = p.1 % P.frame.residuePalette.rightOrder ∧
      ∀ a, a < P.n ^ 4 → (P.cyclic.rootField 4).complexEmbedding
        (((framedFieldsOf (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)) true).getD k fun _ => 0) a) =
          κ * (replicaPat w.n p.2 a).elim 0 fun e => zetaTwo P.t ^ e := by
  obtain ⟨C, hC, μ, hv, hg⟩ := codeRight_spec hm hp
  have hμ : coefficientRightLabel P.cyclic.embed.toRingHom ((coefficientRightLabel P.cyclic.embed.toRingHom).symm μ) =
      μ := Equiv.apply_symm_apply _ _
  set ν := (coefficientRightLabel P.cyclic.embed.toRingHom).symm μ
  have hf : ∀ x : Fin P.n, F.complexEmbedding (P.frame.presentation.rightFields.get ν x) =
      F.complexEmbedding C * patVal (zetaTwo P.t) p.2 x.val := by
    intro x
    rw [← cyc_embed P (P.frame.presentation.rightFields.get ν x), ← cycRight_get P ν x, hμ]
    exact hv x
  obtain ⟨μ', hgr', hget'⟩ := P.frame.exists_replicaByRightLabel (P.cyclic.rootDigits sortedLam hpos) ν
  refine ⟨μ'.val, F.complexEmbedding C ^ 6, pow_ne_zero _ ((map_ne_zero _).mpr hC), ?_, fun a ha => ?_⟩
  · have h1 : framedGrade (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)) true μ'.val =
        (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).residuePalette.right_grade μ' := by
      simp [framedGrade, μ'.isLt]
    have hL : P.frame.residuePalette.rightOrder.gcd (2 ^ P.t) = P.frame.residuePalette.rightOrder :=
      Nat.gcd_eq_left (by rw [frameRight_order]; exact Nat.gcd_dvd_right _ _)
    rw [h1, hgr', ← hg, ← hμ, cycRight_grade, hL, Nat.mod_mod]
  · show (P.cyclic.rootField 4).complexEmbedding
      (((colourFields (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.rightFields).getD μ'.val
        fun _ => 0) a) = _
    rw [colourFields_getD _ μ' a ha, hget', ← hm.2.2.1]
    exact replica_patVal F.complexEmbedding (P.cyclic.rootField 4).complexEmbedding
      (P.cyclic.rootDigits sortedLam hpos) (P.cyclic.rootDigits_read sortedLam hpos) _ _ _ _ hf ⟨a, ha⟩

/-- `ζ = exp(2πi/2^(s+1))` has `ζ^(2^s) = -1`. -/
theorem zetaTwo_half : ∀ s : ℕ, zetaTwo (s + 1) ^ 2 ^ s = -1
  | 0 => by simp [zetaTwo_one]
  | s + 1 => by rw [pow_succ', pow_mul, zetaTwo_sq, zetaTwo_half s]

/-- **The even certificate at an outcome of Theorem 11.1** (Theorem 42.2): at a certificate describing an
outcome whose cyclic datum has finite raw type, a well-formed frame at the cyclic datum of the certificate with
`2^(t+1)` grades and the counts of the input bound, whose certificate passes the even checks with a true augmented
sentence. -/
theorem exists_frame_of_primary (c : SheetCode) {w : PrimCert} {P : PrimaryData F B} (hm : CertMatches w P)
    (raw : P.cyclic.HasFiniteRawType) :
    ∃ Fr : CertFrame, Fr.FrameOK (cycData w.couponExponent w.period w.t w.n w.cExp w.moments) ∧ Fr.N = hOf w ∧
      FrameCounts Fr (cycData w.couponExponent w.period w.t w.n w.cExp w.moments) (bankOf w) (namesOf w)
        (letterDimOf w) ∧ ∀ Lr : List ℝ,
        evenValid moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments))
            (Fr.parts.shape moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments))) = true ∧
          ((evenAug (Fr.parts.shape moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments)))
            (layOf (Fr.parts.shape moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp
              w.moments))))).compileV
              []).Holds (SymPlGH.Decision.RealTest.envOf Lr) := by
  classical
  set d := cycData w.couponExponent w.period w.t w.n w.cExp w.moments with hd
  have hcyc : cycOf c w = some d := rfl
  have ht : P.t = w.t := hm.2.2.2.1
  have hn : P.n = w.n := hm.2.2.1
  obtain ⟨hlo, hro, hdvd, -, -⟩ := datum_pairs_listed c hm hcyc
  have hq₀ : 0 < P.n := Nat.zero_lt_of_lt (P.row ⟨0, P.positive⟩).2.isLt
  -- the mixed replica at the digit exponents `(1,1,1,3)`, prime to the tag period `N`
  set N := P.cyclic.tagPeriod with hNdef
  have hN : N = 2 ^ (P.t + 1) := rfl
  have hNw : N = hOf w := by rw [hN, ht]; rfl
  have h3 : Nat.Coprime 3 N := by rw [hN]; exact Nat.Coprime.pow_right _ (by norm_num)
  have hpos : ∀ i, sortedLam i ≠ 0 := fun i => (sortedLam_pos i).ne'
  have hcop : ∀ i, (sortedLam i).Coprime P.cyclic.tagPeriod := sortedLam_coprime h3
  obtain ⟨roots, -, -, -, -, -, -, htag, -, -, -, hraw, -⟩ :=
    P.cyclic.mixedReplicaAtRoots_spec (by norm_num) sortedLam hcop hpos
  have raw' := hraw raw
  have : Nonempty (Fin (P.n ^ 4)) := ⟨⟨0, pow_pos hq₀ _⟩⟩
  obtain ⟨⟨banks⟩, ⟨banksT⟩⟩ := banksOfCyclic (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos))
    (P.cyclic.mixedReplicaAtRoots sortedLam hcop hpos) (pow_pos hq₀ _) roots.1.choose roots.1.choose_spec raw'
  -- the letters of the table, the bank duals and the entrance
  obtain ⟨E, -, -, -⟩ := exists_evenTableLetters (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos))
    banks.left banks.right banks.carry
    (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.field (AlgHom.id ℚ _) (fun _ => rfl)
    roots.lower.2
  have divides : 2 ^ P.t ∣ (P.cyclic.mixedReplicaAtRoots sortedLam hcop hpos).tagPeriod := by
    rw [htag]; exact Nat.pow_dvd_pow 2 (Nat.le_succ _)
  have twoPower : ∃ a : ℕ, 2 ^ P.t = 2 ^ a := ⟨_, rfl⟩
  obtain ⟨dd, Cpl, FD, hfield, block, field, ent, hentN, hstrL, hzL, ty, hVS⟩ :=
    exists_entranceInput_at_period E divides twoPower
      { listOne := fun _ => false, types := fun _ => [], extraLabels := [], tr := fun _ x => x, rail := fun _ => false,
        stripShape := fun _ _ _ => True }
  have hentN' : ent.N = N := hentN.trans htag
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
  have hLb : ((2 * P.n ^ 4) ^ 2) ^ (2 * ent.N + 1) ≤ letterDimOf w := by
    rw [hentN', hqw, hNw]; exact le_rfl
  -- the vertex coupons
  have hz0 : zetaTwo P.t ≠ 0 := fun h0 => by
    have h := zetaTwo_pow P.t
    rw [h0, zero_pow (pow_ne_zero _ two_ne_zero)] at h
    exact zero_ne_one h
  have rep := mixedReplicaOver P.frame (P.cyclic.rootDigits sortedLam hpos) sortedLam
    (P.cyclic.rootDigits_read sortedLam hpos)
  have hord : ∀ sh, framedOrder (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)) sh = d.2.1 := by
    intro sh
    cases sh
    · exact rep.orderL.trans ((frameLeft_order P).trans ((cycLeft_order P).symm.trans hlo))
    · exact rep.orderR.trans ((frameRight_order P).trans ((cycRight_order P).symm.trans hro))
  have hLO : P.frame.residuePalette.leftOrder = d.2.1 := (frameLeft_order P).trans ((cycLeft_order P).symm.trans hlo)
  have hRO : P.frame.residuePalette.rightOrder = d.2.1 :=
    (frameRight_order P).trans ((cycRight_order P).symm.trans hro)
  obtain ⟨vsel, hvsel, hcover, hnV⟩ := Construction.exists_vsel ent hVS (d := d) (q₀ := w.n) hz0 hord (by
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
  obtain ⟨Fr, FO, hFN, FC, hval⟩ := Construction.exists_cert_of_data (MirrorData.ofControl banks.right.control)
    (bankDuals E) ent (by rw [hentN]; exact hstrL) (by rw [hentN]; exact hzL) ty hfield hEN (d := d) (q₀ := P.n)
    rfl hn.symm (by rw [hentN']; exact Dvd.dvd.mul_left hdvd 2) hz vsel hvsel hcover hnV hHT hP hB hLb c
  exact ⟨Fr, FO, hFN.trans (hentN'.trans hNw), FC, hval⟩

/-- **The sorted even branch is covered** (Theorem 42.2 and Lemma 14.13): the computable list of the parts
of code at most `evenInputBound c` at all candidates of Theorem 11.1 covers the branch. -/
theorem sortedEvenCovered : SymPlGH.Assembly.OuterJoin.SortedEvenCovered := by
  refine sortedEvenCovered_of_bound evenInputBound evenInputBound_computable ?_
  intro c S L hb hd hS hf _
  · cases S with
    | ordinary P =>
      exfalso
      have h1 := hd.1
      have h2 := ordinary_false_of_isSortedB (sorted_of_branch (.inr hb))
      simp [EdgeProblem.isOrdinary] at h1
      rw [h1] at h2
      exact Bool.noConfusion h2
    | sorted F B =>
      obtain ⟨w, hw, hp, hlaws⟩ := canonicalCyclic_hasFiniteRawType hd hS hf (sorted_of_branch (.inr hb))
      have hp1 : primaryCert c w = true := by
        simp only [primaryCertFull, Bool.and_eq_true] at hp
        exact hp.1
      obtain ⟨h, hbf⟩ := primaryCert_data hd hS hp1
      have hm := certMatches_buildData hd hS hp h hbf
      obtain ⟨Fr, FO, hFN, FC, hval⟩ := exists_frame_of_primary c hm (hlaws h hbf).2
      have hbound : Encodable.encode Fr.parts ≤ evenInputBound c := encode_parts_le_evenInputBound hw rfl FO hFN FC
      refine ⟨Fr.parts, w, cycData w.couponExponent w.period w.t w.n w.cExp w.moments, hbound, hw, hp, rfl,
        (hval L).1, ?_⟩
      with_reducible exact (hval L).2

end SymPlGH.Decision.Even.Exist
