module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsDown
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold
public import SymPlGH.Even.Direct.Core.CoreListOps

/-!
# The two passes over the tokens as programs (Section 14.10, Lemma 14.47; Lemma 14.37)

The step of the pass bottom up (`buStepP`) and the step of the pass top down (`tdStepP`) are programs; each grows its
state by at most a fixed multiple of the bits of its entry, the counters being kept below the number of tokens
(`buStepP_size`, `tdStepP_size`). The two folds give the leaves of an expression with their regions from its tokens,
the text tuple and the table of the permutations of the words (`treeLeavesP`, `treeLeavesP_run`: it is `emitT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC getDP getDP_run isNatProgram isNatProgram_run leP leP_run appP appP_run
  singleProgram singleProgram_run consP consP_run addP addP_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run dropP dropP_run mapWithProgram mapWithProgram_run inProgram inProgram_run revProgram revProgram_run
  lengthProgram lengthProgram_run)

/-- **The finite semidirect product** of two finite groups. -/
instance semidirectFintype {N G : Type} [Group N] [Group G] [Fintype N] [Fintype G] {φ : G →* MulAut N} :
    Fintype (N ⋊[φ] G) :=
  Fintype.ofEquiv (N × G) SemidirectProduct.equivProd.symm

open Classical in
/-- The first entry of a list, if any, as a program. -/
def headOptP {Y A : Type} {eY : BitEncoding Y} {eA : BitEncoding A} (l : Program Y (List A) eY (listBitEncoding eA)) :
    Program Y (Option A) eY (optionBitEncoding eA) :=
  if h : Nonempty A then
    ifProgram (isNatProgram (lengthProgram l) 0) (constant _ _ none) ((optionSome eA).comp (getDP (natProgram 0) l (Classical.choice h)))
  else constant _ _ none

@[simp] theorem headOptP_run {Y A : Type} {eY : BitEncoding Y} {eA : BitEncoding A}
    (l : Program Y (List A) eY (listBitEncoding eA)) (y : Y) : (headOptP l).run y = (l.run y).head? := by
  unfold headOptP
  split_ifs with h
  · cases hl : l.run y <;> simp [hl, constant_run]
  · cases hl : l.run y with
    | nil => simp [constant_run]
    | cons a _ => exact absurd ⟨a⟩ h

/-- The smaller of a number and a bound, as a program. -/
def minBP {I : Type} {eI : BitEncoding I} (a n : Program I ℕ eI NB) : Program I ℕ eI NB := ifProgram (leP a n) a n

@[simp] theorem minBP_run {I : Type} {eI : BitEncoding I} (a n : Program I ℕ eI NB) (i : I) :
    (minBP a n).run i = min (a.run i) (n.run i) := by
  simp [minBP, Nat.min_def]

theorem natSize_min_le (a n : ℕ) : natBitEncoding.size (min a n) ≤ natBitEncoding.size n := by
  rw [natBitEncoding_size_eq_natSize, natBitEncoding_size_eq_natSize]
  exact Nat.size_le_size (min_le_right a n)

theorem lsize_drop_le {α : Type} (e : BitEncoding α) : ∀ (k : ℕ) (l : List α),
    (listBitEncoding e).size (l.drop k) ≤ (listBitEncoding e).size l
  | 0, l => le_rfl
  | _ + 1, [] => le_rfl
  | k + 1, a :: l => by
      rw [List.drop_succ_cons, listBitEncoding_size_cons']
      have := lsize_drop_le e k l
      omega

section Passes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ) (X : CompressedExpansion R₀.signature) (ws : WordProgram) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

variable (RT H) in
/-- The encoding of a summary. -/
abbrev smB : BitEncoding (Sm RT H) := finTypeBits (Sm RT H)

variable (RT H) in
/-- The encoding of a summary with a number. -/
abbrev smNB : BitEncoding (Sm RT H × ℕ) := prodBitEncoding (smB RT H) NB

variable (RT H) in
/-- The encoding of a record. -/
abbrev recB : BitEncoding (RecT RT H) :=
  prodBitEncoding ctokenBits (prodBitEncoding NB (prodBitEncoding (prodBitEncoding (smB RT H) (smB RT H)) NB))

variable (RT H) in
/-- The encoding of the state of the pass bottom up. -/
abbrev buB : BitEncoding (BU RT H) :=
  prodBitEncoding (listBitEncoding (smNB RT H)) (prodBitEncoding NB (prodBitEncoding NB (listBitEncoding (recB RT H))))

variable (H d) in
/-- The encoding of the context of the pass bottom up. -/
abbrev bxB : BitEncoding (List (Fin d) × (List (H × H) × ℕ)) :=
  prodBitEncoding (listBitEncoding (finBitEncoding d)) (prodBitEncoding (liftTableBits H) NB)

variable (H d) in
/-- The encoding of an entry of the pass bottom up. -/
abbrev bexB : BitEncoding (CToken × (List (Fin d) × (List (H × H) × ℕ))) := prodBitEncoding ctokenBits (bxB H d)

/-! ## The step bottom up -/

section UpStep

local notation "IU" => prodBitEncoding (buB RT H) (bexB H d)
local notation "UIn" => BU RT H × (CToken × (List (Fin d) × (List (H × H) × ℕ)))

/-- The stack of the state. -/
abbrev uSt : Program UIn (List (Sm RT H × ℕ)) IU (listBitEncoding (smNB RT H)) :=
  (projectFirst _ _).comp (projectFirst _ _)
/-- The variable of the state. -/
abbrev uV : Program UIn ℕ IU NB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
/-- The leaf of the state. -/
abbrev uO : Program UIn ℕ IU NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))
/-- The records of the state. -/
abbrev uRecs : Program UIn (List (RecT RT H)) IU (listBitEncoding (recB RT H)) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))
/-- The token. -/
abbrev uTok : Program UIn CToken IU ctokenBits := (projectFirst _ _).comp (projectSecond _ _)
/-- The text tuple. -/
abbrev uY : Program UIn (List (Fin d)) IU (listBitEncoding (finBitEncoding d)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
/-- The table of the permutations of the words. -/
abbrev uTab : Program UIn (List (H × H)) IU (liftTableBits H) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
/-- The number of tokens. -/
abbrev uN : Program UIn ℕ IU NB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
/-- The tag of the token. -/
abbrev uTag : Program UIn ℕ IU NB := (projectFirst _ _).comp (uTok (RT := RT) (H := H) (d := d))
/-- The number of the token. -/
abbrev uA : Program UIn ℕ IU NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (uTok (RT := RT) (H := H) (d := d)))
/-- The first port of the token. -/
abbrev uQs : Program UIn (ℕ × Bool) IU PB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (uTok (RT := RT) (H := H) (d := d))))
/-- The second port of the token. -/
abbrev uQt : Program UIn (ℕ × Bool) IU PB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (uTok (RT := RT) (H := H) (d := d))))

/-- The entry `i` of the stack. -/
abbrev uAt (i : ℕ) : Program UIn (Sm RT H × ℕ) IU (smNB RT H) :=
  getDP (natProgram i) (uSt (RT := RT) (H := H) (d := d)) (smDflt RT H, 0)

/-- The permutation of a port of the token, read off the table, flipped or not. -/
def uPort (q : Program UIn (ℕ × Bool) IU PB) (flip : Bool) : Program UIn H IU (liftBits H) :=
  let pr := getDP ((projectFirst NB BB).comp q) (uTab (RT := RT) (H := H) (d := d)) (1, 1)
  let b := (projectSecond NB BB).comp q
  if flip then ifProgram b ((projectFirst _ _).comp pr) ((projectSecond _ _).comp pr)
  else ifProgram b ((projectSecond _ _).comp pr) ((projectFirst _ _).comp pr)

theorem uPort_run (q : Program UIn (ℕ × Bool) IU PB) (z : UIn) :
    (uPort (RT := RT) q false).run z = tokPair z.2.2.2.1 (q.run z) ∧
      (uPort (RT := RT) q true).run z = tokPair z.2.2.2.1 ((q.run z).1, !(q.run z).2) := by
  constructor
  · simp only [uPort, Bool.false_eq_true, ite_false, ifProgram_run, Program.comp_run, getDP_run, projectFirst_run,
      projectSecond_run, tokPair]
  · simp only [uPort, ite_true, ifProgram_run, Program.comp_run, getDP_run, projectFirst_run, projectSecond_run, tokPair]
    cases (q.run z).2 <;> rfl

/-- A summary of a leaf with the top `1`. -/
def uMk (a b : Program UIn H IU (liftBits H)) : Program UIn (Sm RT H) IU (smB RT H) :=
  (ofFiniteDomain (liftPairBits H) (smB RT H) fun p => (p, fun _ => 1)).comp (a.fanout b)

/-- The product of two lifts, as a program. -/
def uMul (a b : Program UIn H IU (liftBits H)) : Program UIn H IU (liftBits H) := mulHProgram.comp (a.fanout b)

/-- **The summary of the leaf of the token**, as a program. -/
def leafSmP : Program UIn (Sm RT H) IU (smB RT H) :=
  let tag := uTag (RT := RT) (H := H) (d := d)
  let a := uA (RT := RT) (H := H) (d := d)
  let cIn : Program UIn H IU (liftBits H) := getDP a (constant _ (listBitEncoding (liftBits H))
    (List.ofFn fun k : Fin R₀.signature.coupons => wordPerm T.σ (R₀.signature.input k))) 1
  let cOut : Program UIn H IU (liftBits H) := getDP a (constant _ (listBitEncoding (liftBits H))
    (List.ofFn fun k : Fin R₀.signature.coupons => wordPerm T.σ (R₀.signature.output k))) 1
  let lp : Program UIn H IU (liftBits H) := getDP a (constant _ (listBitEncoding (liftBits H)) (List.ofFn T.σ)) 1
  let occ : Program UIn (Sm RT H) IU (smB RT H) :=
    (ofFiniteDomain (prodBitEncoding (liftPairBits H) (optionBitEncoding (finBitEncoding d))) (smB RT H)
      fun z => (z.1, fun _ => (z.2.bind (Expr.decodePerm code)).getD 1)).comp
      ((cIn.fanout cOut).fanout (headOptP (dropP (uV (RT := RT) (H := H) (d := d)) (uY (RT := RT) (H := H) (d := d)))))
  let qs := uQs (RT := RT) (H := H) (d := d)
  let qt := uQt (RT := RT) (H := H) (d := d)
  let one : Program UIn H IU (liftBits H) := constant _ _ 1
  ifProgram (isNatProgram tag 0) occ (ifProgram (isNatProgram tag 1) (uMk lp lp)
    (ifProgram (isNatProgram tag 2) (uMk (uPort qs false) (uPort qt false))
      (ifProgram (isNatProgram tag 3) (uMk (uPort qs false) (uPort qs false))
        (ifProgram (isNatProgram tag 4) (uMk one (uMul (uPort qs true) (uPort qs false)))
          (ifProgram (isNatProgram tag 5) (uMk (uMul (uPort qs false) (uPort qs true)) one) (constant _ _ (smDflt RT H)))))))

theorem leafSmP_run (z : UIn) : (leafSmP T code).run z = leafSm T code z.2.2.1 z.2.2.2.1 z.1.2.1 z.2.1 := by
  obtain ⟨⟨st, v, o, recs⟩, ⟨tg, a, qs, qt⟩, y, tab, n⟩ := z
  have hp := fun (q : Program UIn (ℕ × Bool) IU PB) => uPort_run (RT := RT) q
    ((st, v, o, recs), (tg, a, qs, qt), y, tab, n)
  simp only [leafSmP, ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, getDP_run, constant_run, uMk, uMul, mulHProgram_run, (hp _).1, (hp _).2, headOptP_run,
    dropP_run, leafSm, cInPerm, cOutPerm, lPerm, List.head?_drop]
  by_cases h0 : tg = 0
  · simp [h0]
  · by_cases h1 : tg = 1
    · simp [h1]
    · by_cases h2 : tg = 2
      · simp [h2]
      · by_cases h3 : tg = 3
        · simp [h3]
        · by_cases h4 : tg = 4
          · simp [h4]
          · by_cases h5 : tg = 5
            · simp [h5]
            · simp [h0, h1, h2, h3, h4, h5]

/-- The number of variables of the token, as a program. -/
def tokVarsP : Program UIn ℕ IU NB :=
  let tag := uTag (RT := RT) (H := H) (d := d)
  ifProgram (isNatProgram tag 0) (natProgram 1) (ifProgram (isNatProgram tag 1) (natProgram 1) (ifProgram (isNatProgram tag 7) (natProgram 1) (natProgram 0)))

theorem tokVarsP_run (z : UIn) : (tokVarsP (RT := RT) (H := H) (d := d)).run z = tokVars z.2.1 := by
  simp only [tokVarsP, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, natProgram_run, tokVars]
  by_cases h0 : z.2.1.1 = 0
  · simp [h0]
  · by_cases h1 : z.2.1.1 = 1
    · simp [h1]
    · by_cases h7 : z.2.1.1 = 7 <;> simp [h0, h1, h7]

/-- **One step of the pass bottom up**, as a program. -/
def buStepP : Program UIn (BU RT H) IU (buB RT H) :=
  let tag := uTag (RT := RT) (H := H) (d := d)
  let st := uSt (RT := RT) (H := H) (d := d)
  let v := uV (RT := RT) (H := H) (d := d)
  let o := uO (RT := RT) (H := H) (d := d)
  let recs := uRecs (RT := RT) (H := H) (d := d)
  let tok := uTok (RT := RT) (H := H) (d := d)
  let n := uN (RT := RT) (H := H) (d := d)
  let s0 : Program UIn (Sm RT H) IU (smB RT H) := (projectFirst _ _).comp (uAt 0)
  let s1 : Program UIn (Sm RT H) IU (smB RT H) := (projectFirst _ _).comp (uAt 1)
  let k0 : Program UIn ℕ IU NB := (projectSecond _ _).comp (uAt 0)
  let k1 : Program UIn ℕ IU NB := (projectSecond _ _).comp (uAt 1)
  let lp : Program UIn H IU (liftBits H) :=
    getDP (uA (RT := RT) (H := H) (d := d)) (constant _ (listBitEncoding (liftBits H)) (List.ofFn T.σ)) 1
  let upd : Program UIn (Sm RT H) IU (smB RT H) :=
    (ofFiniteDomain (prodBitEncoding (liftBits H) (smB RT H)) (smB RT H) fun z => updL z.1 z.2).comp (lp.fanout s0)
  let rec0 (m : Program UIn ℕ IU NB) : Program UIn (RecT RT H) IU (recB RT H) :=
    tok.fanout (m.fanout (constant _ _ (recDflt RT H)))
  let recB2 : Program UIn (RecT RT H) IU (recB RT H) := tok.fanout ((natProgram 0).fanout ((s1.fanout s0).fanout (minBP k1 n)))
  let b7 : Program UIn (BU RT H) IU (buB RT H) :=
    (consP (upd.fanout k0) (dropP (natProgram 1) st)).fanout ((minBP (addP v (natProgram 1)) n).fanout
      (o.fanout (appP recs (singleProgram (rec0 (natProgram 0))))))
  let comb (cP : Program (Sm RT H × Sm RT H) (Sm RT H) (prodBitEncoding (smB RT H) (smB RT H)) (smB RT H))
      (extra : ℕ) : Program UIn (BU RT H) IU (buB RT H) :=
    (consP ((cP.comp (s1.fanout s0)).fanout (minBP (addP (addP k1 k0) (natProgram extra)) n)) (dropP (natProgram 2) st)).fanout
      (v.fanout (o.fanout (appP recs (singleProgram recB2))))
  let bL : Program UIn (BU RT H) IU (buB RT H) :=
    (consP ((leafSmP T code).fanout (natProgram 0)) st).fanout ((minBP (addP v tokVarsP) n).fanout
      ((minBP (addP o (natProgram 1)) n).fanout (appP recs (singleProgram (rec0 (minBP o n))))))
  ifProgram (isNatProgram tag 7) b7 (ifProgram (isNatProgram tag 8) (comb (ofFiniteDomain _ _ fun z => smCombC act z.1 z.2) 1)
    (ifProgram (isNatProgram tag 9) (comb (ofFiniteDomain _ _ fun z => smCombT act z.1 z.2) 0) bL))

theorem buStepP_run (s : BU RT H) (x : CToken × (List (Fin d) × (List (H × H) × ℕ))) :
    (buStepP T code (act := act)).run (s, x) = buStep T code act s x := by
  obtain ⟨st, v, o, recs⟩ := s
  obtain ⟨⟨tg, a, qs, qt⟩, y, tab, n⟩ := x
  have hl := leafSmP_run T code ((st, v, o, recs), (tg, a, qs, qt), y, tab, n)
  have ht := tokVarsP_run (RT := RT) (H := H) (d := d) ((st, v, o, recs), (tg, a, qs, qt), y, tab, n)
  simp only [buStepP, ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, getDP_run, constant_run, consP_run, dropP_run, natProgram_run, minBP_run, addP_run, appP_run,
    singleProgram_run, hl, ht, buStep, lPerm]
  by_cases h7 : tg = 7
  · simp [h7]
  · by_cases h8 : tg = 8
    · simp [h8]
    · by_cases h9 : tg = 9
      · simp [h9]
      · simp [h7, h8, h9]

/-! ## The growth of the step bottom up -/

theorem NB_size_eq (m : ℕ) : NB.size m = natBitEncoding.size m := rfl


variable (RT H) in
/-- The uniform bound of the bits of a summary. -/
abbrev smC : ℕ := finBitEncodingUniformBound (Fintype.card (Sm RT H))

theorem smB_size_le (u : Sm RT H) : (smB RT H).size u ≤ smC RT H := finTypeBits_size_le _ u

theorem natSize_zero' : natBitEncoding.size 0 = 0 := by
  rw [natBitEncoding_size_eq_natSize]; rfl

theorem recDflt_size_le (t : CToken) (m : ℕ) :
    (recB RT H).size (t, m, recDflt RT H) ≤ 2 * ctokenBits.size t + 2 * natBitEncoding.size m + 6 * smC RT H + 6 := by
  have h1 := smB_size_le (RT := RT) (H := H) (smDflt RT H)
  simp only [recB, recDflt, prodBitEncoding_size, natSize_zero'] at h1 ⊢
  try simp only [NB_size_eq] at *
  omega

theorem rec2_size_le (t : CToken) (a b : Sm RT H) (k : ℕ) :
    (recB RT H).size (t, 0, ((a, b), k)) ≤ 2 * ctokenBits.size t + natBitEncoding.size k + 6 * smC RT H + 6 := by
  have h1 := smB_size_le (RT := RT) (H := H) a
  have h2 := smB_size_le (RT := RT) (H := H) b
  simp only [recB, prodBitEncoding_size, natSize_zero'] at h1 h2 ⊢
  try simp only [NB_size_eq] at *
  omega

theorem smN_size_le (u : Sm RT H) (k : ℕ) : (smNB RT H).size (u, k) ≤ 2 * smC RT H + 1 + natBitEncoding.size k := by
  have h1 := smB_size_le (RT := RT) (H := H) u
  simp only [smNB, prodBitEncoding_size]
  try simp only [NB_size_eq] at *
  omega

theorem stUpd_size_le (st : List (Sm RT H × ℕ)) (u : Sm RT H) :
    (listBitEncoding (smNB RT H)).size ((u, (st.getD 0 (smDflt RT H, 0)).2) :: st.drop 1) ≤
      (listBitEncoding (smNB RT H)).size st + 4 * smC RT H + 4 := by
  cases st with
  | nil =>
      have h := smN_size_le (RT := RT) (H := H) u 0
      simp only [List.getD_nil, List.drop_nil, listBitEncoding_size_cons', natSize_zero'] at h ⊢
      try simp only [NB_size_eq] at *
      omega
  | cons hd tl =>
      have h := smN_size_le (RT := RT) (H := H) u hd.2
      have h' : natBitEncoding.size hd.2 + 1 ≤ (smNB RT H).size hd := by
        simp only [smNB, prodBitEncoding_size, NB_size_eq]; omega
      simp only [List.getD_cons_zero, List.drop_one, List.tail_cons, listBitEncoding_size_cons'] at h ⊢
      try simp only [NB_size_eq] at *
      omega

theorem buB_size (st : List (Sm RT H × ℕ)) (v o : ℕ) (recs : List (RecT RT H)) :
    (buB RT H).size (st, v, o, recs) = 2 * (listBitEncoding (smNB RT H)).size st + 1 +
      (2 * natBitEncoding.size v + 1 + (2 * natBitEncoding.size o + 1 + (listBitEncoding (recB RT H)).size recs)) := by
  simp only [buB, prodBitEncoding_size]

theorem bexB_size (t : CToken) (y : List (Fin d)) (tab : List (H × H)) (n : ℕ) :
    (bexB H d).size (t, y, tab, n) = 2 * ctokenBits.size t + 1 + (2 * (listBitEncoding (finBitEncoding d)).size y + 1 +
      (2 * (liftTableBits H).size tab + 1 + natBitEncoding.size n)) := by
  simp only [bexB, bxB, prodBitEncoding_size]

/-- **One step of the pass bottom up grows its state by a bounded multiple of its entry.** -/
theorem buStepP_size (s : BU RT H) (x : CToken × (List (Fin d) × (List (H × H) × ℕ))) :
    (buB RT H).size ((buStepP T code (act := act)).run (s, x)) ≤
      (buB RT H).size s + 16 * (bexB H d).size x + (20 * smC RT H + 40) := by
  rw [buStepP_run]
  obtain ⟨st, v, o, recs⟩ := s
  obtain ⟨t, y, tab, n⟩ := x
  rw [bexB_size, buB_size]
  unfold buStep
  simp only []
  split_ifs
  · have h1 := stUpd_size_le st (updL (lPerm T t.2.1) (st.getD 0 (smDflt RT H, 0)).1)
    have h2 := natSize_min_le (v + 1) n
    have h3 := lsize_snoc (recB RT H) recs (t, 0, recDflt RT H)
    have h4 := recDflt_size_le (RT := RT) (H := H) t 0
    rw [buB_size]
    simp only [natSize_zero'] at h4
    try simp only [NB_size_eq] at *
    omega
  · have h1 := smN_size_le (RT := RT) (H := H) (smCombC act (st.getD 1 (smDflt RT H, 0)).1 (st.getD 0 (smDflt RT H, 0)).1)
      (min ((st.getD 1 (smDflt RT H, 0)).2 + (st.getD 0 (smDflt RT H, 0)).2 + 1) n)
    have h1' := natSize_min_le ((st.getD 1 (smDflt RT H, 0)).2 + (st.getD 0 (smDflt RT H, 0)).2 + 1) n
    have h2 := lsize_drop_le (smNB RT H) 2 st
    have h3 := lsize_snoc (recB RT H) recs (t, 0, (((st.getD 1 (smDflt RT H, 0)).1, (st.getD 0 (smDflt RT H, 0)).1),
      min (st.getD 1 (smDflt RT H, 0)).2 n))
    have h4 := rec2_size_le (RT := RT) (H := H) t (st.getD 1 (smDflt RT H, 0)).1 (st.getD 0 (smDflt RT H, 0)).1
      (min (st.getD 1 (smDflt RT H, 0)).2 n)
    have h5 := natSize_min_le (st.getD 1 (smDflt RT H, 0)).2 n
    rw [buB_size, listBitEncoding_size_cons']
    try simp only [NB_size_eq] at *
    omega
  · have h1 := smN_size_le (RT := RT) (H := H) (smCombT act (st.getD 1 (smDflt RT H, 0)).1 (st.getD 0 (smDflt RT H, 0)).1)
      (min ((st.getD 1 (smDflt RT H, 0)).2 + (st.getD 0 (smDflt RT H, 0)).2) n)
    have h1' := natSize_min_le ((st.getD 1 (smDflt RT H, 0)).2 + (st.getD 0 (smDflt RT H, 0)).2) n
    have h2 := lsize_drop_le (smNB RT H) 2 st
    have h3 := lsize_snoc (recB RT H) recs (t, 0, (((st.getD 1 (smDflt RT H, 0)).1, (st.getD 0 (smDflt RT H, 0)).1),
      min (st.getD 1 (smDflt RT H, 0)).2 n))
    have h4 := rec2_size_le (RT := RT) (H := H) t (st.getD 1 (smDflt RT H, 0)).1 (st.getD 0 (smDflt RT H, 0)).1
      (min (st.getD 1 (smDflt RT H, 0)).2 n)
    have h5 := natSize_min_le (st.getD 1 (smDflt RT H, 0)).2 n
    rw [buB_size, listBitEncoding_size_cons']
    try simp only [NB_size_eq] at *
    omega
  · have h1 := smN_size_le (RT := RT) (H := H) (leafSm T code y tab v t) 0
    have h2 := natSize_min_le (v + tokVars t) n
    have h2' := natSize_min_le (o + 1) n
    have h3 := lsize_snoc (recB RT H) recs (t, min o n, recDflt RT H)
    have h4 := recDflt_size_le (RT := RT) (H := H) t (min o n)
    have h5 := natSize_min_le o n
    simp only [natSize_zero'] at h1
    rw [buB_size, listBitEncoding_size_cons']
    try simp only [NB_size_eq] at *
    omega

/-! ## The step top down -/

section DownStep

/-- The encoding of a value of `G ⋊ H` (finite). -/
abbrev valB (V : Type) [Fintype V] : BitEncoding V := finTypeBits V

local notation "VV" => RT.Perms ⋊[actHom hτ.act hτ.mul] H

variable (H) in
/-- The encoding of a context of the pass top down. -/
abbrev ctxB (V : Type) [Fintype V] : BitEncoding (TCtxV H V) :=
  prodBitEncoding (liftBits H) (prodBitEncoding (optionBitEncoding NB) (prodBitEncoding (valB V) NB))

variable (H) in
/-- The encoding of a leaf with its region. -/
abbrev leB (V : Type) [Fintype V] : BitEncoding (LeafE H V) :=
  prodBitEncoding NB (prodBitEncoding (liftBits H) (prodBitEncoding (optionBitEncoding NB) (prodBitEncoding (valB V) TB)))

variable (H) in
/-- The encoding of the state of the pass top down. -/
abbrev tdB (V : Type) [Fintype V] : BitEncoding (TDV H V) :=
  prodBitEncoding (listBitEncoding (ctxB H V)) (prodBitEncoding TB (listBitEncoding (leB H V)))

variable (RT H) in
/-- The encoding of an entry of the pass top down. -/
abbrev texB : BitEncoding (RecT RT H × ℕ) := prodBitEncoding (recB RT H) NB

local notation "ID" => prodBitEncoding (tdB H VV) (texB RT H)
local notation "DIn" => TDV H VV × (RecT RT H × ℕ)

/-- **One step of the pass top down**, as a program. -/
def tdStepP : Program DIn (TDV H VV) ID (tdB H VV) :=
  let sP : Program DIn (TDV H VV) ID (tdB H VV) := projectFirst _ _
  let cs : Program DIn (List (TCtxV H VV)) ID (listBitEncoding (ctxB H VV)) := (projectFirst _ _).comp sP
  let buf : Program DIn (List CToken) ID TB := (projectFirst _ _).comp ((projectSecond _ _).comp sP)
  let out : Program DIn (List (LeafE H VV)) ID (listBitEncoding (leB H VV)) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp sP)
  let r : Program DIn (RecT RT H) ID (recB RT H) := (projectFirst _ _).comp (projectSecond _ _)
  let n : Program DIn ℕ ID NB := (projectSecond _ _).comp (projectSecond _ _)
  let t : Program DIn CToken ID ctokenBits := (projectFirst _ _).comp r
  let tag : Program DIn ℕ ID NB := (projectFirst _ _).comp t
  let o : Program DIn ℕ ID NB := (projectFirst _ _).comp ((projectSecond _ _).comp r)
  let fs : Program DIn (Sm RT H) ID (smB RT H) :=
    (projectFirst _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp r)))
  let gs : Program DIn (Sm RT H) ID (smB RT H) :=
    (projectSecond _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp r)))
  let ncf : Program DIn ℕ ID NB := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp r))
  let c : Program DIn (TCtxV H VV) ID (ctxB H VV) := getDP (natProgram 0) cs (tctxVDflt hτ)
  let rest : Program DIn (List (TCtxV H VV)) ID (listBitEncoding (ctxB H VV)) := dropP (natProgram 1) cs
  let ρ : Program DIn H ID (liftBits H) := (projectFirst _ _).comp c
  let band : Program DIn (Option ℕ) ID (optionBitEncoding NB) := (projectFirst _ _).comp ((projectSecond _ _).comp c)
  let acc : Program DIn VV ID (valB VV) := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp c))
  let rank : Program DIn ℕ ID NB := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp c))
  let mk (a : Program DIn H ID (liftBits H)) (b : Program DIn (Option ℕ) ID (optionBitEncoding NB))
      (v : Program DIn VV ID (valB VV)) (k : Program DIn ℕ ID NB) : Program DIn (TCtxV H VV) ID (ctxB H VV) :=
    a.fanout (b.fanout (v.fanout k))
  let one : Program DIn VV ID (valB VV) := constant _ _ 1
  let bandMin : Program DIn (Option ℕ) ID (optionBitEncoding NB) :=
    EvenProg.optMapProgram band n (minBP (projectFirst NB NB) (projectSecond NB NB)) 0 0
  let ρf : Program DIn H ID (liftBits H) :=
    (ofFiniteDomain (prodBitEncoding (smB RT H) (liftBits H)) (liftBits H) fun z => permLift z.1.1.2 z.2).comp
      (gs.fanout ρ)
  let accf : Program DIn VV ID (valB VV) :=
    (ofFiniteDomain (prodBitEncoding (prodBitEncoding (smB RT H) (smB RT H)) (prodBitEncoding (liftBits H) (valB VV)))
      (valB VV) fun z => tensorFac hτ z.1.1 z.1.2 z.2.1 * z.2.2).comp ((fs.fanout gs).fanout (ρ.fanout acc))
  let b7 : Program DIn (TDV H VV) ID (tdB H VV) := cs.fanout ((consP t buf).fanout out)
  let b8 : Program DIn (TDV H VV) ID (tdB H VV) :=
    (consP (mk ρ ((optionSome NB).comp (minBP rank n)) one (minBP (addP (addP rank (natProgram 1)) ncf) n))
      (consP (mk ρ band acc (addP rank (natProgram 1))) rest)).fanout ((projectSecond _ _).comp sP)
  let b9 : Program DIn (TDV H VV) ID (tdB H VV) :=
    (consP (mk ρ bandMin acc (minBP (addP rank ncf) n)) (consP (mk ρf band accf rank) rest)).fanout
      ((projectSecond _ _).comp sP)
  let bL : Program DIn (TDV H VV) ID (tdB H VV) :=
    rest.fanout ((constant _ TB []).fanout (consP (o.fanout (ρ.fanout (band.fanout (acc.fanout (consP t buf))))) out))
  ifProgram (isNatProgram tag 7) b7 (ifProgram (isNatProgram tag 8) b8 (ifProgram (isNatProgram tag 9) b9 bL))

theorem tdStepP_run (s : TDV H VV) (x : RecT RT H × ℕ) : (tdStepP T hτ).run (s, x) = tdStep hτ s x := by
  obtain ⟨cs, buf, out⟩ := s
  obtain ⟨⟨⟨tg, a, qs, qt⟩, o, ⟨fs, gs⟩, k⟩, n⟩ := x
  simp only [tdStepP, ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, getDP_run, constant_run, consP_run, dropP_run, natProgram_run, minBP_run, addP_run,
    EvenProg.optMapProgram_run, optionSome_run, tdStep]
  by_cases h7 : tg = 7
  · simp [h7]
  · by_cases h8 : tg = 8
    · simp [h8]
    · by_cases h9 : tg = 9
      · simp [h9]
      · simp [h7, h8, h9]

/-! ## The growth of the step top down -/

variable (H) in
/-- The uniform bound of the bits of a lift. -/
abbrev hC : ℕ := finBitEncodingUniformBound (Fintype.card H)

/-- The uniform bound of the bits of a value of `G ⋊ H`. -/
abbrev valC (V : Type) [Fintype V] : ℕ := finBitEncodingUniformBound (Fintype.card V)

theorem optMin_size_le (b : Option ℕ) (n : ℕ) :
    (optionBitEncoding NB).size (b.map (min · n)) ≤ natBitEncoding.size n + 1 := by
  cases b with
  | none => simp [optionBitEncoding_size_none]
  | some x =>
      simp only [Option.map_some, optionBitEncoding_size_some, NB_size_eq]
      have := natSize_min_le x n
      omega

theorem TB_size_eq (l : List CToken) : TB.size l = (listBitEncoding ctokenBits).size l := rfl

theorem optSome_size (x : ℕ) : (optionBitEncoding NB).size (some x) = natBitEncoding.size x + 1 := by
  simp [optionBitEncoding_size_some, NB_size_eq]

/-- **One step of the pass top down grows its state by a bounded multiple of its entry.** -/
theorem tdStepP_size (s : TDV H VV) (x : RecT RT H × ℕ) :
    (tdB H VV).size ((tdStepP T hτ).run (s, x)) ≤
      (tdB H VV).size s + 16 * (texB RT H).size x + (40 * (hC H + valC VV) + 200) := by
  rw [tdStepP_run]
  obtain ⟨cs, buf, out⟩ := s
  obtain ⟨⟨t, o, ⟨fs, gs⟩, k⟩, n⟩ := x
  have hD : ∀ z : H, (liftBits H).size z ≤ hC H := fun z => finTypeBits_size_le H z
  have hV : ∀ z : VV, (valB VV).size z ≤ valC VV := fun z => finTypeBits_size_le _ z
  have hn0 := natSize_min_le 0 n
  unfold tdStep
  simp only [TB_size_eq, lsize_nil, ]
  split_ifs
  · simp only [TB_size_eq, lsize_nil, tdB, texB, recB, prodBitEncoding_size, listBitEncoding_size_cons', NB_size_eq]
    omega
  · cases cs with
    | nil =>
        have h1 := natSize_min_le 0 n
        have h2 := natSize_min_le (0 + 1 + k) n
        have e1 := hD 1
        have e2 := hV 1
        simp only [TB_size_eq, lsize_nil, tctxVDflt, List.getD_nil, List.drop_nil, tdB, texB, recB, ctxB, prodBitEncoding_size,
          listBitEncoding_size_cons', optSome_size, optionBitEncoding_size_none, NB_size_eq, natSize_zero',
          Nat.zero_add] at h1 h2 ⊢
        have h3 := natBitEncoding_size_succ_le 0
        simp only [TB_size_eq, lsize_nil, natSize_zero', Nat.zero_add] at h3
        omega
    | cons c rest =>
        obtain ⟨ρ, b, a, m⟩ := c
        have h1 := natSize_min_le m n
        have h2 := natSize_min_le (m + 1 + k) n
        have h3 := natBitEncoding_size_succ_le m
        have e1 := hD ρ
        have e2 := hV 1
        have e3 := hV a
        simp only [TB_size_eq, lsize_nil, List.getD_cons_zero, List.drop_one, List.tail_cons, tdB, texB, recB, ctxB, prodBitEncoding_size,
          listBitEncoding_size_cons', optSome_size, NB_size_eq] at h1 h2 ⊢
        omega
  · cases cs with
    | nil =>
        have h2 := natSize_min_le (0 + k) n
        have e1 := hD 1
        have e1' := hD (permLift gs.1.2 1)
        have e2 := hV 1
        have e3 := hV (tensorFac hτ fs gs 1 * 1)
        have e4 := optMin_size_le none n
        simp only [TB_size_eq, lsize_nil, tctxVDflt, List.getD_nil, List.drop_nil, tdB, texB, recB, ctxB, prodBitEncoding_size,
          listBitEncoding_size_cons', optionBitEncoding_size_none, NB_size_eq, natSize_zero', Nat.zero_add] at h2 e4 ⊢
        omega
    | cons c rest =>
        obtain ⟨ρ, b, a, m⟩ := c
        have h2 := natSize_min_le (m + k) n
        have e1 := hD ρ
        have e1' := hD (permLift gs.1.2 ρ)
        have e2 := hV a
        have e3 := hV (tensorFac hτ fs gs ρ * a)
        have e4 := optMin_size_le b n
        simp only [TB_size_eq, lsize_nil, List.getD_cons_zero, List.drop_one, List.tail_cons, tdB, texB, recB, ctxB, prodBitEncoding_size,
          listBitEncoding_size_cons', NB_size_eq] at h2 ⊢
        omega
  · cases cs with
    | nil =>
        have e1 := hD 1
        have e2 := hV 1
        simp only [TB_size_eq, lsize_nil, tctxVDflt, List.getD_nil, List.drop_nil, tdB, texB, recB, leB, prodBitEncoding_size,
          listBitEncoding_size_cons', optionBitEncoding_size_none, NB_size_eq] at ⊢
        omega
    | cons c rest =>
        obtain ⟨ρ, b, a, m⟩ := c
        have e1 := hD ρ
        have e2 := hV a
        simp only [TB_size_eq, lsize_nil, List.getD_cons_zero, List.drop_one, List.tail_cons, tdB, texB, recB, ctxB, leB,
          prodBitEncoding_size, listBitEncoding_size_cons', NB_size_eq] at ⊢
        omega

end DownStep

end UpStep

/-! ## The two passes -/

theorem nVars_le_tokensV {n : ℕ} {S : CouponSignature n} : ∀ c : CExpr S, nVars c ≤ c.tokens.length
  | .comp f g => by
      have := nVars_le_tokensV f; have := nVars_le_tokensV g
      simp only [nVars_comp, CExpr.tokens, List.length_append, List.length_singleton]; omega
  | .tensor f g => by
      have := nVars_le_tokensV f; have := nVars_le_tokensV g
      simp only [nVars_tensor, CExpr.tokens, List.length_append, List.length_singleton]; omega
  | .select ls => by simp [nVars, CExpr.varKinds, CExpr.tokens]
  | .occ _ | .read _ | .table _ _ _ | .identity _ | .cup _ | .cap _ => by simp [nVars, CExpr.varKinds, CExpr.tokens]

theorem leafCount_le_tokensV {n : ℕ} {S : CouponSignature n} : ∀ c : CExpr S, leafCount c ≤ c.tokens.length
  | .comp f g => by
      have := leafCount_le_tokensV f; have := leafCount_le_tokensV g
      simp only [leafCount, CExpr.tokens, List.length_append, List.length_singleton]; omega
  | .tensor f g => by
      have := leafCount_le_tokensV f; have := leafCount_le_tokensV g
      simp only [leafCount, CExpr.tokens, List.length_append, List.length_singleton]; omega
  | .select ls => by simp [leafCount, CExpr.tokens]
  | .occ _ | .read _ | .table _ _ _ | .identity _ | .cup _ | .cap _ => by simp [leafCount, CExpr.tokens]

theorem nComps_le_tokensV {n : ℕ} {S : CouponSignature n} : ∀ c : CExpr S, nComps c ≤ c.tokens.length
  | .comp f g => by
      have := nComps_le_tokensV f; have := nComps_le_tokensV g
      simp only [nComps, CExpr.tokens, List.length_append, List.length_singleton]; omega
  | .tensor f g => by
      have := nComps_le_tokensV f; have := nComps_le_tokensV g
      simp only [nComps, CExpr.tokens, List.length_append, List.length_singleton]; omega
  | .select ls => by simp [nComps]
  | .occ _ | .read _ | .table _ _ _ | .identity _ | .cup _ | .cap _ => by simp [nComps]

section Fold

variable {J : Type} {eJ : BitEncoding J} (tsP : Program J (List CToken) eJ TB)
  (yP : Program J (List (Fin d)) eJ (listBitEncoding (finBitEncoding d))) (tabP : Program J (List (H × H)) eJ (liftTableBits H))

local notation "VV" => RT.Perms ⋊[actHom hτ.act hτ.mul] H

/-- **The records of the tokens**, by the pass bottom up. -/
def recordsP : Program J (List (RecT RT H)) eJ (listBitEncoding (recB RT H)) :=
  let ctx : Program J (List (Fin d) × (List (H × H) × ℕ)) eJ (bxB H d) := yP.fanout (tabP.fanout (lengthProgram tsP))
  let fold := (linFold (buB RT H) (bexB H d) (buStepP T code (act := act)) 16 (20 * smC RT H + 40)
    (buStepP_size T code (act := act))).comp
      ((constant _ (buB RT H) ([], 0, 0, [])).fanout (mapWithProgram tsP ((projectFirst _ _).fanout (inProgram ctx))))
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp fold))

/-- **The leaves of an expression with their regions**, by the two passes over its tokens. -/
def treeLeavesP : Program J (List (LeafE H VV)) eJ (listBitEncoding (leB H VV)) :=
  let fold := (linFold (tdB H VV) (texB RT H) (tdStepP T hτ) 16 (40 * (hC H + valC VV) + 200) (tdStepP_size T hτ)).comp
    ((constant _ (tdB H VV) ([tctxVDflt hτ], [], [])).fanout
      (mapWithProgram (revProgram (recordsP T code (act := act) tsP yP tabP)) ((projectFirst _ _).fanout (inProgram (lengthProgram tsP)))))
  (projectSecond _ _).comp ((projectSecond _ _).comp fold)

/-- **The program lists the leaves of an expression with their regions** (`emitT` at the right lift `1`, the region of
the whole expression and the product `1`). -/
theorem treeLeavesP_run (j : J) (c : CExpr R₀.signature) (y : List (Fin d)) (hts : tsP.run j = c.tokens)
    (hy : yP.run j = y) (htab : tabP.run j = wordPermTable T X ws) :
    (treeLeavesP T hτ code tsP yP tabP).run j =
      emitT hτ code (inPC T X ws) (outPC T X ws) y 1 0 0 none 1 0 c := by
  have hb1 := nVars_le_tokensV c
  have hb2 := leafCount_le_tokensV c
  have hb3 := nComps_le_tokensV c
  have hrec : (recordsP T code (act := act) tsP yP tabP).run j = brecs T X ws code act y 0 0 c := by
    simp only [recordsP, Program.comp_run, Program.fanout_run, linFold_run, constant_run, mapWithProgram_run, inProgram_run,
      lengthProgram_run, projectSecond_run, projectFirst_run, hts, hy, htab, List.foldl_map]
    have h := foldl_buStep T X ws code act y c.tokens.length c 0 0 [] [] [] (by omega) (by omega) (by omega)
    rw [List.append_nil] at h
    simp only [buStepP_run]
    rw [h]
    simp
  simp only [treeLeavesP, Program.comp_run, Program.fanout_run, linFold_run, constant_run, mapWithProgram_run, inProgram_run,
    lengthProgram_run, revProgram_run, projectSecond_run, projectFirst_run, hrec, hts, List.foldl_map, tdStepP_run]
  have h := foldl_tdStep hτ X ws code y c.tokens.length c 0 0 1 none 1 0 [] [] [] (by omega) (by simp)
  rw [List.append_nil] at h
  unfold tctxVDflt
  rw [h]
  simp

end Fold

end Passes

end SymPlGH.Paper.Section14Record
