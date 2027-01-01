module

public import SymPlGH.Decision.Compile.Bal.Graded.OddTagOne
public import SymPlGH.Decision.Even.Exist.Replica
public import SymPlGH.Decision.Branch.PrimFullComplete
public import SymPlGH.Decision.ReplicaDatum.MixedStatement
public import SymPlGH.Decision.ReplicaDatum.MixedTagOne
public import SymPlGH.Decision.Arithmetic.SortedDigits
public import SymPlGH.Evaluation.Odd.Entrance
public import SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMatricesTransfer
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreUnitSeed
public import SymPlGH.Evaluation.Odd.Record.ExtendedCodes
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPieceB
public import SymPlGH.Evaluation.Odd.Fine.CodeData
public import SymPlGH.Evaluation.Odd.Fine.ChainWire
public import SymPlGH.Evaluation.Odd.Structure.ShorePairFam
public import SymPlGH.Decision.Compile.Bal.OddCol.GenCount

/-!
# The datum of the odd branch at a sheet (Section 44, Lemma 15.5 and Section 41; Theorem 45.2)

Section 44 (the replica and the neutral pair criterion of Section 41, with the support pair of Lemma 15.5 taken
at the replica), with Theorem 45.2 and Section 15. At a code of the branch
`sortedOdd` denoting a sheet of finite raw type, the certificate of the choices of Lemma 45.1 (`exists_fullWitness`)
describes an outcome `P` whose cyclic datum has finite raw type and a word of tag one. Its mixed replica at the digit
exponents `(1,1,1,3)` (`oddReplica`, on `n^4` colours, with the frame `oddReplicaFrame`) carries the whole datum of the
odd branch at the support pair of Lemma 15.5:

* `oddLam`: the digit exponents in the order of the digits of the colours of the replica, `(3,1,1,1)`: the digit `i`
  of a colour is the position `3 - i` of its tuple, so that the number of a colour is that of its tuple, position `0`
  most significant (`replicaNum`), and the distinguished exponent sits at the last position of the tuples;
* `OddRNatDatum P`: the raw type of the cyclic datum and of the replica, a conjugation and the square roots of the
  replica, a support pair with both supports nonempty, the charged inputs of the record, the matrices of the shores
  whose fine bank agrees with the local bank both ways (`FineToLocal`, `LocalToFine`) with the seed at the flat field
  (`hw`), the fine code data, and a joint old opening whose last two slots have the two sorts (the cell of the last
  pair of slots);
* `OddRNatDatum.cornerV`, `cornerV_mem`, `cornerV_proj`: the whole reference as the corner `V = 1`; `pass_dl` …
  `pass_dr`: every carrier passes it; `colours_pos`: `0 < n^4`; `lastSlotL`, `lastSlotR`, `lastSlotL_spec`,
  `lastSlotR_spec`: the indices of the last two slots among the slots of their sorts, and `lastCell` the cell they form;
* `exists_oddRNatDatum`: the canonical certificate passes the full check, its normalized moments are lists of `n`
  exponents below `2^t` and its two-power table has `n` rows of `n` exponents below `2^t`, the cyclic datum of its
  outcome has at most `l` colours (`n ≤ l`), its index is `t = ν₂(N)` (`nuN c`), and the datum exists.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Branch

variable {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- The classes of the outcome are the pairs of an outer and an inner class. -/
theorem PrimaryData.q_eq (P : PrimaryData F B) : P.q = P.m * P.n := by
  simpa only [Fintype.card_fin, Fintype.card_prod] using Fintype.card_congr P.row

/-- The primary data have a positive number of slots. -/
theorem PrimaryData.n_pos (P : PrimaryData F B) : 0 < P.n := (P.row ⟨0, P.positive⟩).2.pos

/-- **The cyclic datum of the outcome has at most `l` colours** when its classes cover the core: the inner classes
number at most the classes, which number at most the rows. -/
theorem PrimaryData.n_le (P : PrimaryData F B) (hL : Function.Surjective P.D.leftClass) : P.n ≤ l := by
  have hq : P.q ≤ l := by simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ hL
  exact (P.q_eq ▸ Nat.le_mul_of_pos_left P.n (P.row ⟨0, P.positive⟩).1.pos).trans hq

end SymPlGH.Decision.Branch

namespace SymPlGH.Evaluation.Frames.CodeFamily

/-- **A slot of a given sort is the slot at its index among the slots of that sort.** -/
theorem exists_slotAt_eq {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ} (sort : Fin (n + 2) → σ)
    (j : Fin (n + 2)) {s : σ} (hj : sort j = s) : ∃ i : Fin (F.slotCount sort s), F.slotAt sort s i = j := by
  subst hj
  exact ⟨_, slotAt_slotSigma j⟩

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Decision.Branch SymPlGH.Decision.Run SymPlGH.Assembly
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Arithmetic (sortedLam sortedLam_coprime sortedLam_pos)

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- Every sorted eigenvalue is nonzero. -/
theorem sortedLam_ne (i : Fin 4) : sortedLam i ≠ 0 := (sortedLam_pos i).ne'

/-- The digit exponents `(1,1,1,3)` are prime to the tag period `2^(t+1)` of the cyclic datum. -/
theorem sortedLam_coprime_tagPeriod (P : PrimaryData F B) (i : Fin 4) :
    (sortedLam i).Coprime P.cyclic.tagPeriod :=
  sortedLam_coprime (show Nat.Coprime 3 (2 ^ (P.t + 1)) from Nat.Coprime.pow_right _ (by norm_num)) i

/-- **The digit exponents of the odd replica in the order of the digits of its colours**: `(3,1,1,1)`, the exponents
`(1,1,1,3)` read from the last position of the tuples (Section 41). -/
abbrev oddLam : Fin 4 → ℕ := fun i => sortedLam (Fin.rev i)

/-- Every odd eigenvalue is nonzero. -/
theorem oddLam_ne (i : Fin 4) : oddLam i ≠ 0 := sortedLam_ne (Fin.rev i)

/-- The digit exponents of the odd replica are prime to the tag period `2^(t+1)` of the cyclic datum. -/
theorem oddLam_coprime_tagPeriod (P : PrimaryData F B) (i : Fin 4) : (oddLam i).Coprime P.cyclic.tagPeriod :=
  sortedLam_coprime_tagPeriod P (Fin.rev i)

/-- **The frame of the odd replica**: the mixed replica of the frame of the cyclic datum of Lemma 45.1 at the digit
exponents `(1,1,1,3)` (Section 41), its digits in the order `oddLam`. -/
abbrev oddReplicaFrame (P : PrimaryData F B) :=
  P.frame.replicaBy (P.cyclic.rootDigits oddLam oddLam_ne)

/-- **The odd replica**: the cyclic presentation of the mixed replica at the roots (`mixedReplicaAtRoots`). -/
abbrev oddReplica (P : PrimaryData F B) : FramedCyclicPresentation (oddReplicaFrame P) (2 ^ P.t) :=
  P.cyclic.mixedReplicaAtRoots oddLam (oddLam_coprime_tagPeriod P) oddLam_ne

/-- **The datum of the odd branch at the odd replica of an outcome of Lemma 45.1** (Sections 15 and 44;
Corollary 15.10 and Lemma 15.16): the raw type of the cyclic datum (Section 41, the input of the replica) and of the
replica, a conjugation and the square roots in the field of its frame, a support pair of the local palette with both
supports nonempty, the charged inputs of the record, the matrices of the
shores whose fine bank agrees with the local bank both ways, the fine code data, a joint old opening whose last two
slots are of sort `false` and `true`, and the seed of the matrices at the flat field as a member of the exact bank. -/
structure OddRNatDatum (P : PrimaryData F B) where
  raw : P.cyclic.HasFiniteRawType
  finite : (oddReplica P).HasFiniteRawType
  conj : (oddReplicaFrame P).presentation.field.K →+* (oddReplicaFrame P).presentation.field.K
  keep : ∀ a, (oddReplicaFrame P).presentation.field.complexEmbedding (conj a) =
    star ((oddReplicaFrame P).presentation.field.complexEmbedding a)
  roots : ∀ n ≤ P.n ^ 4, ∃ root : (oddReplicaFrame P).presentation.field.K,
    (oddReplicaFrame P).presentation.field.complexEmbedding root = balancedCopyScale n
  pair : OddSupportPair (FramedCyclicPresentation.localPalette (oddReplicaFrame P) (2 ^ P.t))
  [hR : Nonempty pair.rightSupport]
  [hL : Nonempty pair.leftSupport]
  S : ChargedSupportInputs (oddReplicaFrame P) (2 ^ P.t) pair
  M : pair.ShoreMatrices (oddReplica P) finite S.charts
  hl : (FramedCyclicPresentation.localPalette (oddReplicaFrame P) (2 ^ P.t)).leftOrder ∣ M.X.palette.leftOrder
  hr : (FramedCyclicPresentation.localPalette (oddReplicaFrame P) (2 ^ P.t)).rightOrder ∣ M.X.palette.rightOrder
  xfer : FineToLocal (oddReplicaFrame P) (2 ^ P.t) M.X hl hr
  lxfer : LocalToFine (oddReplicaFrame P) (2 ^ P.t) M.X hl hr
  d : FineCodeData M.X S.charts.right S.charts.left
  O : OuterOpening S.outer
  cellLast : O.sort (Fin.castSucc (Fin.last O.n)) = false ∧ O.sort (Fin.last (O.n + 1)) = true
  hw : M.w ∈ (FramedCyclicPresentation.localPalette (oddReplicaFrame P) (2 ^ P.t)).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette (oddReplicaFrame P) (2 ^ P.t)))))
      (shores (leftWord (oddReplicaFrame P) (2 ^ P.t) 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette (oddReplicaFrame P) (2 ^ P.t)))))
      (currents (leftWord (oddReplicaFrame P) (2 ^ P.t) 1)) (SymPlGH.Record.Direct.emptyChart (P.n ^ 4))
      (wordPinChart (leftWord (oddReplicaFrame P) (2 ^ P.t) 1))

attribute [instance] OddRNatDatum.hR OddRNatDatum.hL

namespace OddRNatDatum

variable {P : PrimaryData F B} (X : OddRNatDatum P)

/-- The replica has colours: `0 < n^4`. -/
theorem colours_pos : 0 < P.n ^ 4 := pow_pos P.n_pos 4

/-- **The whole reference as the corner** `V = 1`. -/
theorem cornerV : CornerData X.O.res.refAlg (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ) := corner_one X.O.res

/-- The corner `1 · 1ᴴ` is in the reference algebra. -/
theorem cornerV_mem :
    (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ) * (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ)ᴴ ∈ X.O.res.refAlg :=
  one_mem_refAlg' X.O.res

/-- The corner `1 · 1ᴴ` is the identity. -/
theorem cornerV_proj : (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ) * (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ)ᴴ = 1 := by
  rw [conjTranspose_one, Matrix.mul_one]

/-! The carriers of the shores pass the whole reference. -/

/-- The identity corner passes the left dual letter. -/
theorem pass_dl : CPass X.O.res (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ) X.M.DL := cpass_whole X.O.res X.M.DL
/-- The identity corner passes the right dual letter. -/
theorem pass_dr : CPass X.O.res (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ) X.M.DR := cpass_whole X.O.res X.M.DR
/-- The identity corner passes the left letter `A`. -/
theorem pass_al : CPass X.O.res (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ) X.M.AL := cpass_whole X.O.res X.M.AL
/-- The identity corner passes the right letter `A`. -/
theorem pass_ar : CPass X.O.res (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ) X.M.AR := cpass_whole X.O.res X.M.AR
/-- The identity corner passes the left unit letter. -/
theorem pass_l1 : CPass X.O.res (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ) X.M.L1 := cpass_whole X.O.res X.M.L1
/-- The identity corner passes the left dual unit letter. -/
theorem pass_lv : CPass X.O.res (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ) X.M.Lv := cpass_whole X.O.res X.M.Lv
/-- The identity corner passes the right unit letter. -/
theorem pass_r1 : CPass X.O.res (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ) X.M.R1 := cpass_whole X.O.res X.M.R1
/-- The identity corner passes the right dual unit letter. -/
theorem pass_rv : CPass X.O.res (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ) X.M.Rv := cpass_whole X.O.res X.M.Rv

/-- The index of the slot of sort `false` of the cell of the last pair of slots. -/
def lastSlotL : Fin (X.M.outerFamily.slotCount X.O.sort false) :=
  Classical.choose (X.M.outerFamily.exists_slotAt_eq X.O.sort _ X.cellLast.1)

/-- The last left slot of the outer family is the slot `n` of the false sort. -/
theorem lastSlotL_spec : X.M.outerFamily.slotAt X.O.sort false X.lastSlotL = Fin.castSucc (Fin.last X.O.n) :=
  Classical.choose_spec (X.M.outerFamily.exists_slotAt_eq X.O.sort _ X.cellLast.1)

/-- The index of the slot of sort `true` of the cell of the last pair of slots. -/
def lastSlotR : Fin (X.M.outerFamily.slotCount X.O.sort true) :=
  Classical.choose (X.M.outerFamily.exists_slotAt_eq X.O.sort _ X.cellLast.2)

/-- The last right slot of the outer family is the slot `n + 1` of the true sort. -/
theorem lastSlotR_spec : X.M.outerFamily.slotAt X.O.sort true X.lastSlotR = Fin.last (X.O.n + 1) :=
  Classical.choose_spec (X.M.outerFamily.exists_slotAt_eq X.O.sort _ X.cellLast.2)

/-- **The cell of the last pair of slots** of the family of Section 15 at the corner `V = 1`. -/
def lastCell : Fin (X.M.pairFam X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_dr X.pass_al X.pass_ar X.pass_l1 X.pass_lv
      X.pass_r1 X.pass_rv).hL ×
    Fin (X.M.pairFam X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_dr X.pass_al X.pass_ar X.pass_l1 X.pass_lv
      X.pass_r1 X.pass_rv).hR :=
  (X.lastSlotL, X.lastSlotR)

end OddRNatDatum

/-- **The datum of the odd branch exists at the canonical certificate** (Section 44):
at a code of the branch `sortedOdd` denoting a sheet of finite raw type, the certificate of the choices of Lemma 45.1
is a candidate passing the full check, of index `nuN c`, whose normalized moments are lists of `n` exponents below
`2^t` and whose two-power table has `n` rows of `n` exponents below `2^t`, and describes an outcome with at most `l`
colours of its cyclic datum whose odd replica carries the datum of the odd branch: the raw type passes to the replica,
the word of tag one of the odd branch passes to it, the support pair of Lemma 15.5 at the replica has the charged
inputs and the matrices of the shores with both transfers of the banks, the seed at the flat field, the fine code
data, and a joint old opening with the last pair of slots of both sorts. -/
theorem exists_oddRNatDatum {c : SheetCode} (hb : branchOf c = .sortedOdd) (hd : Denotes c (.sorted F B))
    (hS : (EdgeProblem.sorted F B).IsSheet) (hFRT : (EdgeProblem.sorted F B).FRT) :
    ∃ w ∈ primCands c, primaryCertFull c w = true ∧
      Decision.Compile.Bal.OddCol.NormMoments w ∧ Decision.Compile.Bal.OddCol.NormCExp w ∧
      ∃ P : PrimaryData F B, CertMatches w P ∧ P.n ≤ l ∧ P.t = nuN c ∧ Nonempty (OddRNatDatum P) := by
  obtain ⟨w, hw, hp, ⟨hwt, hmom, hcexp⟩, laws⟩ :=
    exists_fullWitness hd hS hFRT (Decision.Bounded.sorted_of_branch (.inl hb))
  have hp1 : primaryCert c w = true := by
    simp only [primaryCertFull, Bool.and_eq_true] at hp
    exact hp.1
  obtain ⟨h, hf⟩ := primaryCert_data hd hS hp1
  have hm := certMatches_buildData hd hS hp h hf
  have raw := Decision.Even.Exist.cyclic_rawType_of_witLaws (laws h) hf hFRT
  have tagOne := Decision.Compile.Bal.Graded.hasLocalTagOneWord_buildData hb hd hS hp1 h hf
  obtain ⟨roots, -, -, -, -, -, -, -, -, -, -, hraw, -⟩ := (buildData hf).cyclic.mixedReplicaAtRoots_spec
    (by norm_num) oddLam (oddLam_coprime_tagPeriod (buildData hf)) oddLam_ne
  have finite : (oddReplica (buildData hf)).HasFiniteRawType := hraw raw
  have tagOne' := (buildData hf).frame.hasLocalTagOneWord_replicaBy
    ((buildData hf).cyclic.rootDigits oddLam oddLam_ne) (2 ^ (buildData hf).t) tagOne
  obtain ⟨pair, -, -⟩ := exists_oddEntrance (oddReplica (buildData hf)) tagOne' finite
  have : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  have : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  obtain ⟨S⟩ := nonempty_chargedSupportInputs (oddReplicaFrame (buildData hf)) (2 ^ (buildData hf).t)
    (oddReplica (buildData hf)) finite roots pair
  obtain ⟨⟨conj, keep⟩, sqrts⟩ := roots.lower
  obtain ⟨M, hl, hr, xfer, lxfer⟩ := pair.exists_shoreMatrices_transfer₂ (oddReplica (buildData hf)) finite
    S.charts conj keep sqrts
  obtain ⟨d⟩ := (ShoreMatrices.unitSeed M).X.nonempty_fineCodeData S.charts.right S.charts.rightForm S.charts.left
    S.charts.leftForm
  obtain ⟨O, -, hcell⟩ := exists_outerOpening_algebraic_cellLast S
  refine ⟨w, hw, hp, hmom, hcexp, buildData hf, hm,
    (buildData hf).n_le (Decision.Even.Open.leftClass_surj hd hS hp (buildData hf) hm), hm.2.2.2.1.trans hwt,
    ⟨{ raw := raw, finite := finite, conj := conj, keep := keep, roots := sqrts, pair := pair, S := S,
       M := ShoreMatrices.unitSeed M, hl := hl, hr := hr, xfer := xfer, lxfer := lxfer, d := d, O := O,
       cellLast := hcell, hw := unitSeed_w_mem M xfer (pow_pos (buildData hf).n_pos 4) sqrts }⟩⟩

end SymPlGH.Evaluation.Odd.Record
