module

public import SymPlGH.Decision.Bounded.Enum
public import SymPlGH.Decision.Branch.Search
public import SymPlGH.Decision.Branch.RelProg
public import SymPlGH.Decision.Replica

/-!
# The test for finite raw type as a finite disjunction

Theorem 45.2: for each remaining shape one asks whether the matrix data exist, including all final zero tests
in that question; this is a finite real sentence over algebraic constants. The disjunction of the resulting
finite real sentences is decided: at finite type at least one passes by completeness, and if one passes,
soundness gives finite type.

* `BoundedSpec`: per branch a code type of certificates, their completion, validity and sentence, and a
  computable size bound read from the code.
* `certsOK`: some certificate of size at most the bound, completed by `fill` (for shapes the computed
  universal diagram lists of Lemma 43.1), is valid and its sentence is proved by the real solver.
* `BranchSoundB`, `BranchSoundBP`, `BranchCompleteB`: soundness of a passing certificate and, at FRT, a
  passing certificate of size at most the bound.
* `PrimarySoundC`, `PrimaryCompleteB`: the Lemma 45.1 certificates of a sorted code are checked by `pc`
  and range over the computed list `primCands` (Lemma 45.1(b)). The sorted branch runs these checks first.
* `RelCompleteB`: the sorted codes of Lemma 45.1 range over the computed list `relCands`.
* `boundedTest`, `boundedTest_computable`, `boundedTest_correct`: the test decides FRT at every code
  denoting a sheet.

Every list is computed from the code before any sentence is decided; no step searches without a bound.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Bounded

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Branch SymPlGH.Algorithm.Language

/-- **A branch of the positive tests with a size bound** (Theorem 45.2): a code
type of certificates, a computable completion of a certificate (for shapes, the universal diagram lists of
Lemma 43.1), a computable validity test against the code, the finite real sentence of a
certificate, and a computable size bound read from the code. -/
structure BoundedSpec where
  /-- The code type of the certificates of the branch. -/
  cert : Ty
  /-- The completion of a certificate by computed data. -/
  fill : cert.denote → cert.denote
  fill_computable : Computable fill
  /-- Whether a certificate is one for the code. -/
  valid : SheetCode → cert.denote → Bool
  valid_computable : Computable₂ valid
  /-- The finite real sentence of a certificate at a code. -/
  sent : SheetCode → cert.denote → RFormula
  sent_computable : Computable fun p : SheetCode × cert.denote => (sent p.1 p.2).code
  /-- The size bound of the certificates at a code. -/
  size : SheetCode → ℕ
  size_computable : Computable size

/-- The certificate is valid for the code and its sentence is proved at the descriptions of the code. -/
def okB (sp : BoundedSpec) (c : SheetCode) (x : sp.cert.denote) : Bool :=
  sp.valid c x && decideTokens (describeTokens c.vars (sp.sent c x).code)

/-- `okB` is computable as a function of the tuple of its arguments. -/
theorem okB_computable (sp : BoundedSpec) : Computable₂ (okB sp) := by
  have hd : Computable fun p : SheetCode × sp.cert.denote =>
      decideTokens (describeTokens p.1.vars (sp.sent p.1 p.2).code) :=
    (decideTokens_computable.comp (describeTokens_computable.comp
      (Computable.pair ((Computable.fst.comp Computable.snd).comp (Computable.snd.comp Computable.fst))
        sp.sent_computable))).of_eq fun _ => rfl
  exact (Primrec.and.to_comp.comp (sp.valid_computable : Computable fun p : SheetCode × sp.cert.denote =>
    sp.valid p.1 p.2) hd).to₂

/-- **The candidate certificates of a branch**: every certificate of size at most the bound, completed by
`fill`. -/
def certsOK (sp : BoundedSpec) (c : SheetCode) : Bool :=
  (tyEnum sp.cert (sp.size c)).any fun x => okB sp c (sp.fill x)

/-- `certsOK` is computable as a function of the tuple of its arguments. -/
theorem certsOK_computable (sp : BoundedSpec) : Computable (certsOK sp) :=
  SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any ((tyEnum_computable sp.cert).comp sp.size_computable)
    (((okB_computable sp).comp Computable.fst (sp.fill_computable.comp Computable.snd)).to₂)

variable (spec : Branch → BoundedSpec)

/-- **Completeness of a branch with its bound**: at a code of this branch denoting a sheet of FRT, some
certificate of size at most the bound, completed by `fill`, is valid and has a true sentence. -/
def BranchCompleteB (b : Branch) : Prop :=
  ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = b →
    Denotes c S → S.IsSheet → S.FRT → Described c S L →
      ∃ x : (spec b).cert.denote, tyNorm (spec b).cert x ≤ (spec b).size c ∧
        (spec b).valid c ((spec b).fill x) = true ∧ ((spec b).sent c ((spec b).fill x)).Holds (envOf L)

/-- **Soundness of a branch**: at a code of this branch denoting a sheet, a proof of the sentence of a
valid certificate at the described numbers gives FRT. -/
def BranchSoundB (b : Branch) : Prop :=
  ∀ (c : SheetCode) (S : EdgeProblem) (x : (spec b).cert.denote) (L : List ℝ), branchOf c = b →
    Denotes c S → S.IsSheet → Described c S L → (spec b).valid c x = true →
      ((spec b).sent c x).Holds (envOf L) → S.FRT

/-- **Soundness of a sorted branch given Theorem 44.2** (Theorem 44.2). -/
def BranchSoundBP (b : Branch) : Prop :=
  ∀ (c : SheetCode) (S : EdgeProblem) (x : (spec b).cert.denote) (L : List ℝ), branchOf c = b →
    Denotes c S → S.IsSheet → PrimaryDataOf S → Described c S L → (spec b).valid c x = true →
      ((spec b).sent c x).Holds (envOf L) → S.FRT

/-- For a complete branch, every sheet code of that branch denoting a sheet has a passing
    certificate. -/
theorem certsOK_of_complete {b : Branch} (h : BranchCompleteB spec b) {c : SheetCode}
    {S : EdgeProblem} (hb : branchOf c = b) (hd : Denotes c S) (hS : S.IsSheet) (hf : S.FRT) :
    certsOK (spec b) c = true := by
  obtain ⟨L, hent, hdec⟩ := hd.described
  obtain ⟨x, hn, hv, hh⟩ := h c S L hb hd hS hf hent
  have hm : x ∈ tyEnum (spec b).cert ((spec b).size c) := mem_tyEnum _ x _ hn
  have hok : okB (spec b) c ((spec b).fill x) = true := by
    rw [okB, hv, Bool.true_and]
    exact (hdec _).2 hh
  exact List.any_eq_true.2 ⟨x, hm, hok⟩

/-- A success of `certsOK` gives a valid certificate with a true sentence at the described numbers. -/
theorem exists_of_certsOK {sp : BoundedSpec} {c : SheetCode} {S : EdgeProblem} (hd : Denotes c S)
    (h : certsOK sp c = true) :
    ∃ (L : List ℝ) (x : sp.cert.denote), Described c S L ∧ sp.valid c x = true ∧
      (sp.sent c x).Holds (envOf L) := by
  obtain ⟨L, hent, hdec⟩ := hd.described
  obtain ⟨x, -, hs⟩ := List.any_eq_true.1 h
  simp only [okB, Bool.and_eq_true] at hs
  exact ⟨L, sp.fill x, hent, hs.1, (hdec _).1 hs.2⟩

/-! ### The checks of Lemma 45.1 with computed lists -/

variable (pc : SheetCode → PrimCert → Bool) (primCands : SheetCode → List PrimCert)

/-- Soundness of the check of Lemma 45.1 (a failed test rules out finite type). -/
def PrimarySoundC : Prop :=
  ∀ (c : SheetCode) (S : EdgeProblem) (w : PrimCert), Denotes c S → S.IsSheet → isSortedB c = true →
    pc c w = true → PrimaryDataOf S

/-- Completeness of the check of Lemma 45.1 on the computed list of certificates. -/
def PrimaryCompleteB : Prop :=
  ∀ (c : SheetCode) (S : EdgeProblem), Denotes c S → S.IsSheet → S.FRT → isSortedB c = true →
    ∃ w ∈ primCands c, pc c w = true

variable (relCands : SheetCode → List (SheetCode × NumC))

/-- Completeness of the reduction of Lemma 45.1 on the computed list of sorted codes. -/
def RelCompleteB : Prop :=
  ∀ (c : SheetCode) (S : EdgeProblem), branchOf c = .ordinaryEven →
    Denotes c S → S.IsSheet → S.FRT →
      ∃ p ∈ relCands c, relB c p.1 p.2 = true ∧ p.1.ordinary = false ∧
        ∃ S' : EdgeProblem, Denotes p.1 S' ∧ S'.IsSheet ∧ S'.FRT

/-! ### The test -/

/-- Some certificate of Lemma 45.1 in the computed list passes. -/
def primOK (c : SheetCode) : Bool := (primCands c).any (pc c)

/-- The test at a branch other than `ordinaryEven` (for Lemma 14.11). -/
def restB : Branch → SheetCode → Bool
  | .orderOne => fun _ => true
  | .ordinaryOdd => certsOK (spec .ordinaryOdd)
  | .ordinaryEven => fun _ => false
  | .sortedOdd => fun c => primOK pc primCands c && certsOK (spec .sortedOdd) c
  | .sortedEven => fun c => primOK pc primCands c && certsOK (spec .sortedEven) c

/-- The test at the branch of the code, for codes not of the branch `ordinaryEven`. -/
def testRest (c : SheetCode) : Bool := restB spec pc primCands (branchOf c) c

/-- **The finite disjunction of Theorem 45.2.** On the branch `ordinaryEven` the disjunction runs over
the computed sorted codes of Theorem 45.2, each followed by the test of that sorted code. -/
def boundedTest (c : SheetCode) : Bool :=
  bif isEvenB c then (relCands c).any (fun p => relB c p.1 p.2 && testRest spec pc primCands p.1)
  else testRest spec pc primCands c

/-- `primOK` is computable in its arguments. -/
theorem primOK_computable (hpc : Computable₂ pc) (hcands : Computable primCands) :
    Computable (primOK pc primCands) :=
  SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any hcands hpc

/-- `testRest` is computable in its arguments. -/
theorem testRest_computable (hpc : Computable₂ pc) (hcands : Computable primCands) :
    Computable (testRest spec pc primCands) := by
  have hp := primOK_computable pc primCands hpc hcands
  have hs := fun b => certsOK_computable (spec b)
  refine branch_cases_computable (restB spec pc primCands) (fun b => ?_) branchOf branchOf_computable
  cases b
  · exact Computable.const true
  · exact hs _
  · exact Computable.const false
  · exact Primrec.and.to_comp.comp hp (hs _)
  · exact Primrec.and.to_comp.comp hp (hs _)

/-- The bounded test for finite raw type is computable when the certificate check and the candidate
    lists are computable. -/
theorem boundedTest_computable (hpc : Computable₂ pc)
    (hcands : Computable primCands) (hrel : Computable relCands) :
    Computable (boundedTest spec pc primCands relCands) := by
  have ht := testRest_computable spec pc primCands hpc hcands
  have hany : Computable fun c => (relCands c).any
      (fun p => relB c p.1 p.2 && testRest spec pc primCands p.1) :=
    SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any hrel
      (Primrec.and.to_comp.comp (relB_computable.comp (Computable.pair Computable.fst
        (Computable.pair (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))))
        (ht.comp (Computable.fst.comp Computable.snd))).to₂
  exact Computable.cond isEvenB_computable hany ht

/-! ### Correctness -/

variable {spec pc primCands relCands}

/-- A code on the sorted odd or sorted even branch is sorted. -/
theorem sorted_of_branch {c : SheetCode} (h : branchOf c = .sortedOdd ∨ branchOf c = .sortedEven) :
    isSortedB c = true := by
  rcases h with h | h <;> simp [isSortedB, h]

/-- The sorted test decides FRT. -/
theorem sortedTest_iff {b : Branch} (hbs : b = .sortedOdd ∨ b = .sortedEven)
    (hsound : BranchSoundBP spec b) (hcomp : BranchCompleteB spec b)
    (hps : PrimarySoundC pc) (hpc : PrimaryCompleteB pc primCands)
    {c : SheetCode} {S : EdgeProblem} (hb : branchOf c = b) (hd : Denotes c S) (hS : S.IsSheet) :
    (primOK pc primCands c && certsOK (spec b) c) = true ↔ S.FRT := by
  have hsort : isSortedB c = true := sorted_of_branch (hb ▸ hbs)
  constructor
  · intro h
    rw [Bool.and_eq_true] at h
    obtain ⟨w, -, hw⟩ := List.any_eq_true.1 h.1
    have hP := hps c S w hd hS hsort hw
    obtain ⟨L, s, hent, hv, hh⟩ := exists_of_certsOK hd h.2
    exact hsound c S s L hb hd hS hP hent hv hh
  · intro hf
    obtain ⟨w, hw, hpw⟩ := hpc c S hd hS hf hsort
    rw [Bool.and_eq_true]
    exact ⟨List.any_eq_true.2 ⟨w, hw, hpw⟩, certsOK_of_complete spec hcomp hb hd hS hf⟩

/-- **The test at a branch other than `ordinaryEven` decides FRT.** -/
theorem testRest_iff
    (h2 : BranchSoundB spec .ordinaryOdd) (h3 : BranchSoundBP spec .sortedOdd)
    (h4 : BranchSoundBP spec .sortedEven)
    (c2 : BranchCompleteB spec .ordinaryOdd) (c3 : BranchCompleteB spec .sortedOdd)
    (c4 : BranchCompleteB spec .sortedEven)
    (hps : PrimarySoundC pc) (hpc : PrimaryCompleteB pc primCands)
    {c : SheetCode} {S : EdgeProblem} (hne : branchOf c ≠ .ordinaryEven) (hd : Denotes c S)
    (hS : S.IsSheet) : testRest spec pc primCands c = true ↔ S.FRT := by
  unfold testRest
  rcases hb : branchOf c with _ | _ | _ | _ | _
  · simp only [restB, true_iff]
    exact frt_of_orderOneB hd hS (branchOf_eq_orderOne.1 hb)
  · simp only [restB]
    constructor
    · intro h
      obtain ⟨L, s, hent, hv, hh⟩ := exists_of_certsOK hd h
      exact h2 c S s L hb hd hS hent hv hh
    · exact fun hf => certsOK_of_complete spec c2 hb hd hS hf
  · exact absurd hb hne
  · exact sortedTest_iff (.inl rfl) h3 c3 hps hpc hb hd hS
  · exact sortedTest_iff (.inr rfl) h4 c4 hps hpc hb hd hS

/-- A code not in ordinary mode is not on the ordinary even branch. -/
theorem branchOf_ne_even_of_sorted {c : SheetCode} (h : c.ordinary = false) :
    branchOf c ≠ .ordinaryEven := fun hb => by
  have := branchOf_mode.1 (.inr hb)
  rw [h] at this
  exact Bool.false_ne_true this

/-- **The bounded test decides finite raw type** (Theorem 45.2): at every code denoting a sheet the
test accepts exactly at FRT. -/
theorem boundedTest_correct
    (h2 : BranchSoundB spec .ordinaryOdd) (h3 : BranchSoundBP spec .sortedOdd)
    (h4 : BranchSoundBP spec .sortedEven)
    (c2 : BranchCompleteB spec .ordinaryOdd) (c3 : BranchCompleteB spec .sortedOdd)
    (c4 : BranchCompleteB spec .sortedEven)
    (hps : PrimarySoundC pc) (hpc : PrimaryCompleteB pc primCands)
    (rs : RelSound relB) (rc : RelCompleteB relCands) :
    ∀ (c : SheetCode) (S : EdgeProblem), Denotes c S → S.IsSheet →
      (boundedTest spec pc primCands relCands c = true ↔ S.FRT) := by
  intro c S hd hS
  have hrest := fun {c' : SheetCode} {S' : EdgeProblem} (hne : branchOf c' ≠ .ordinaryEven)
      (hd' : Denotes c' S') (hS' : S'.IsSheet) =>
    testRest_iff (spec := spec) (pc := pc) (primCands := primCands) h2 h3 h4 c2 c3 c4 hps hpc
      hne hd' hS'
  unfold boundedTest
  cases he : isEvenB c
  · have hne : branchOf c ≠ .ordinaryEven := by simpa [isEvenB] using he
    simp only [Bool.cond_false]
    exact hrest hne hd hS
  · have hb : branchOf c = .ordinaryEven := by simpa [isEvenB] using he
    simp only [Bool.cond_true]
    constructor
    · intro h
      obtain ⟨p, -, hp⟩ := List.any_eq_true.1 h
      rw [Bool.and_eq_true] at hp
      obtain ⟨-, S', hd', hS', himp⟩ := rs c p.1 p.2 S hb hd hS hp.1
      obtain ⟨ho, -⟩ := rs c p.1 p.2 S hb hd hS hp.1
      exact himp ((hrest (branchOf_ne_even_of_sorted ho) hd' hS').1 hp.2)
    · intro hf
      obtain ⟨p, hp, hr, ho, S', hd', hS', hf'⟩ := rc c S hb hd hS hf
      refine List.any_eq_true.2 ⟨p, hp, ?_⟩
      rw [hr, Bool.true_and]
      exact (hrest (branchOf_ne_even_of_sorted ho) hd' hS').2 hf'

end SymPlGH.Decision.Bounded
