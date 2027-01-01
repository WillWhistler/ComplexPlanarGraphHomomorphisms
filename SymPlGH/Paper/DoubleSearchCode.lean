module

public import SymPlGH.Paper.DoubleSearch.Enumerations
public import SymPlGH.Assembly.OuterJoin
public import SymPlGH.Decision.Branch.PrimFullComplete
public import SymPlGH.Decision.Branch.PrimMatchProg
public import SymPlGH.Decision.Even.Exist.EvenCovered
public import SymPlGH.Decision.Even.Bound.InputBound
public import SymPlGH.Paper.FiniteDisjunction

/-!
# The double search for a matrix given by its code alone (Lemma 39.6)

Let `D` be a twinned Hadamard matrix with scalar `1`, given by a code `c`, and let `ℓ` be a
period of a choice for `D`. The *inputs* of the double search form a finite list computed from
the code: in the nonbipartite kind the code alone, and in the bipartite kind (the cases (3) and
(4), `isSortedB c`) the candidates of Lemma 45.1(b) that pass their check (`primCands c` and
`primaryCertFull`), each of which is candidate data for `D` (`PrimaryDataOf`). The search
enumerates the pairs of an input and a valid shape of a kind for it. It answers *infinite type*
at once if there is no input, and *finite type* at once if the Hadamard matrix `C` of some input
has order `1` (`orderOneOf`; an input of the nonbipartite kind has no such matrix); otherwise it
goes through `N = 1, 2, …`: at the step `N` it tests
the value of the `N`-th connected gadget with two distinct left terminals of degree `ℓ` and
answers *infinite type* if two nonzero entries of the value differ by a factor that is not a
root of unity; otherwise it decides the sentence of the `N`-th pair, completed, and answers
*finite type* if the sentence is true; otherwise it passes to `N + 1`.

* `InputsOfCode K`: how the inputs of a kind `K` are formed from a code, and from a code with a
  candidate of Lemma 45.1(b); the code of such an input is the given code.
* `InputsOfCode.inputsOf`: the list of inputs of a code; `inputsOf_computable`.
* `PairEnumeration`, `InputsOfCode.pairEnum`: enumerations, with gaps allowed, of exactly the
  pairs of an input of the list and a valid shape for it; `pairEnumeration`,
  `pairEnum_computable`.
* `orderOneOf`, `orderOneOf_computable`, `frt_of_orderOneOf`: some input has a Hadamard matrix of
  order `1`, and then `D` has finite type (Theorem 11.1(b)).
* `searchStep`, `InputsOfCode.search`: the step `N` and the search, `some true` meaning finite
  type and `some false` infinite type.
* `InputsOfCode.search_spec`: **Lemma 39.6**: the list of inputs is computed from the code, each
  bipartite input is candidate data, every step is a finite computation, the search answers
  infinite type at once when there is no input and finite type at once when some input has a
  Hadamard matrix of order `1`, it stops, and its answer is the type of `D`.
* `InputsOfCode.search_decides`: the same with the enumerations `gadgetEnum` and `pairEnum`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.DoubleSearch

open SymPlGH.Decision.Run SymPlGH.Decision.Negative SymPlGH.Decision.RealTest
open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Decision.Branch SymPlGH.Decision.Bounded
open SymPlGH.Decision.Even.Exist

/-- **Some input has a Hadamard matrix `C` of order `1`**: the code is of the bipartite kind and
some candidate of Lemma 45.1(b) that passes its check has `n = 1`. -/
def orderOneOf (c : SheetCode) : Bool :=
  isSortedB c && (primCands c).any fun w => primaryCertFull c w && decide (w.n = 1)

theorem orderOneOf_computable : Computable orderOneOf := by
  have hn : Computable₂ fun (_ : SheetCode) (w : PrimCert) => decide (w.n = 1) :=
    (Primrec.eq.decide.comp (SymPlGH.Decision.Even.Bound.n_primrec.comp Primrec.snd)
      (Primrec.const 1)).to_comp.to₂
  have hp : Computable₂ fun (c : SheetCode) (w : PrimCert) => primaryCertFull c w && decide (w.n = 1) :=
    (Primrec.and.to_comp.comp primaryCertFull_computable hn).to₂
  exact (Primrec.and.to_comp.comp isSortedB_computable
    (SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any primCands_computable hp)).of_eq
      fun _ => rfl

theorem orderOneOf_iff {c : SheetCode} : orderOneOf c = true ↔
    isSortedB c = true ∧ ∃ w ∈ primCands c, primaryCertFull c w = true ∧ w.n = 1 := by
  simp [orderOneOf, List.any_eq_true]

/-- **If some input has a Hadamard matrix of order `1`, the matrix has finite type**: every gadget
value of its `W` is then a number (Theorem 11.1(b)). -/
theorem frt_of_orderOneOf {c : SheetCode} {S : EdgeProblem} (hd : Denotes c S) (hS : S.IsSheet)
    (h : orderOneOf c = true) : S.FRT := by
  obtain ⟨hs, w, -, hp, hn⟩ := orderOneOf_iff.1 h
  cases S with
  | ordinary Q =>
    exfalso
    have h1 := hd.1
    have h2 := ordinary_false_of_isSortedB hs
    simp [EdgeProblem.isOrdinary] at h1
    rw [h1] at h2
    exact Bool.noConfusion h2
  | sorted F B =>
    obtain ⟨P, hm⟩ := primaryCertFull_matches hd hS hp
    exact SymPlGH.Paper.frt_of_primaryData_order_one hS P (hm.2.2.1.trans hn)

/-- **The inputs of a kind of certificate, formed from a code.** In the nonbipartite kind an
input is formed from the code alone (`ofCode`); in the bipartite kind it is formed from the code
and a candidate of Lemma 45.1(b) (`ofCand`). Both are computable, and the code of the matrix of
such an input is the given code. -/
structure InputsOfCode (K : CertificateKind) where
  /-- The input of the nonbipartite kind: the code alone. -/
  ofCode : SheetCode → K.Input
  /-- The input of the bipartite kind: the code with a candidate of Lemma 45.1(b). -/
  ofCand : SheetCode → PrimCert → K.Input
  ofCode_computable : Computable ofCode
  ofCand_computable : Computable₂ ofCand
  code_ofCode : ∀ c : SheetCode, K.code (ofCode c) = c
  code_ofCand : ∀ (c : SheetCode) (w : PrimCert), K.code (ofCand c w) = c

/-- **An enumeration of the pairs of an input of a list and a valid shape for it**, gaps
allowed: every entry is such a pair and every such pair is an entry. -/
def PairEnumeration (K : CertificateKind) (L : List K.Input)
    (P : ℕ → Option (K.Input × K.Shape)) : Prop :=
  (∀ (N : ℕ) (p : K.Input × K.Shape), P N = some p → p.1 ∈ L ∧ K.valid p.1 p.2 = true) ∧
    ∀ i ∈ L, ∀ s : K.Shape, K.valid i s = true → ∃ N : ℕ, P N = some (i, s)

section Step

variable (K : CertificateKind) (Ψ : ℕ → ℕ → Option GadgetCode)
  (P : SheetCode → ℕ → Option (K.Input × K.Shape))

/-- **The step `N` of the double search** at a code and a period: `some false` (infinite type)
if the value of the `N`-th gadget fails the test; otherwise `some true` (finite type) if the
sentence of the `N`-th pair, completed, is true; otherwise `none` (pass to `N + 1`). -/
def searchStep (q : SheetCode × ℕ) (N : ℕ) : Option Bool :=
  if (Ψ q.2 N).any (nonTorsion q.1) then some false
  else if (P q.1 N).any (fun p => decideTokens (K.sentence p.1 (K.complete p.2))) then some true
  else none

/-- Every step of the double search is a finite computation. -/
theorem searchStep_computable (hΨ : Computable₂ Ψ) (hP : Computable₂ P) :
    Computable₂ (searchStep K Ψ P) := by
  have t1 : Computable fun q : (SheetCode × ℕ) × ℕ => (Ψ q.1.2 q.2).any (nonTorsion q.1.1) :=
    Computable.option_casesOn (hΨ.comp (Computable.snd.comp Computable.fst) Computable.snd)
      (Computable.const false)
      (nonTorsion_computable.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        Computable.snd).to₂ |>.of_eq fun q => by cases Ψ q.1.2 q.2 <;> rfl
  have sen : Computable₂ fun (_ : (SheetCode × ℕ) × ℕ) (p : K.Input × K.Shape) =>
      decideTokens (K.sentence p.1 (K.complete p.2)) :=
    (decideTokens_computable.comp (K.sentence_computable.comp
      (Computable.fst.comp Computable.snd)
      (K.complete_computable.comp (Computable.snd.comp Computable.snd)))).to₂
  have t2 : Computable fun q : (SheetCode × ℕ) × ℕ =>
      (P q.1.1 q.2).any fun p => decideTokens (K.sentence p.1 (K.complete p.2)) :=
    Computable.option_casesOn (hP.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (Computable.const false) sen |>.of_eq fun q => by cases P q.1.1 q.2 <;> rfl
  refine (Computable.cond t1 (Computable.const (some false))
    (Computable.cond t2 (Computable.const (some true)) (Computable.const none))).of_eq
      fun q => ?_
  simp only [searchStep]
  cases (Ψ q.1.2 q.2).any (nonTorsion q.1.1) <;>
    cases (P q.1.1 q.2).any (fun p => decideTokens (K.sentence p.1 (K.complete p.2))) <;> rfl

end Step

namespace InputsOfCode

variable {K : CertificateKind} (M : InputsOfCode K)

/-- The bipartite inputs of a code: the candidates of Lemma 45.1(b) that pass their check. -/
def candInputs (c : SheetCode) (w : PrimCert) : List K.Input :=
  bif primaryCertFull c w then [M.ofCand c w] else []

/-- **The list of inputs of a code**: the code alone in the nonbipartite kind, and in the
bipartite kind (the cases (3) and (4)) the candidates of Lemma 45.1(b) that pass their check. -/
def inputsOf (c : SheetCode) : List K.Input :=
  bif isSortedB c then (primCands c).flatMap (M.candInputs c) else [M.ofCode c]

/-- **The list of inputs is computed from the code.** -/
theorem inputsOf_computable : Computable M.inputsOf := by
  have hg : Computable₂ M.candInputs :=
    (Computable.cond primaryCertFull_computable
      (Computable.list_cons.comp M.ofCand_computable (Computable.const []))
      (Computable.const [])).of_eq fun _ => rfl
  exact (Computable.cond isSortedB_computable (computable_list_flatMap primCands_computable hg)
    (Computable.list_cons.comp M.ofCode_computable (Computable.const []))).of_eq fun _ => rfl

theorem mem_inputsOf_sorted {c : SheetCode} (hs : isSortedB c = true) {i : K.Input} :
    i ∈ M.inputsOf c ↔ ∃ w ∈ primCands c, primaryCertFull c w = true ∧ M.ofCand c w = i := by
  simp only [inputsOf, hs, Bool.cond_true, List.mem_flatMap, candInputs]
  constructor
  · rintro ⟨w, hw, hi⟩
    cases h : primaryCertFull c w
    · simp [h] at hi
    · simp only [h, Bool.cond_true, List.mem_singleton] at hi
      exact ⟨w, hw, h, hi.symm⟩
  · rintro ⟨w, hw, h, rfl⟩
    exact ⟨w, hw, by simp [h]⟩

theorem inputsOf_not_sorted {c : SheetCode} (hs : isSortedB c = false) :
    M.inputsOf c = [M.ofCode c] := by
  simp [inputsOf, hs]

/-- The code of every input of the list is the given code. -/
theorem code_of_mem {c : SheetCode} {i : K.Input} (hi : i ∈ M.inputsOf c) : K.code i = c := by
  cases hs : isSortedB c
  · rw [M.inputsOf_not_sorted hs, List.mem_singleton] at hi
    rw [hi, M.code_ofCode]
  · obtain ⟨w, -, -, rfl⟩ := (M.mem_inputsOf_sorted hs).1 hi
    exact M.code_ofCand c w

/-- **The enumeration of the pairs of an input and a valid shape**: the `N`-th entry decodes `N`
as an index into the list of inputs and a shape, and keeps the pair when the shape is valid. -/
def pairEnum (c : SheetCode) (N : ℕ) : Option (K.Input × K.Shape) :=
  (Encodable.decode N : Option (ℕ × K.Shape)).bind fun ks =>
    ((M.inputsOf c)[ks.1]?).bind fun i => bif K.valid i ks.2 then some (i, ks.2) else none

theorem pairEnum_computable : Computable₂ M.pairEnum := by
  have hin : Computable fun x : (SheetCode × ℕ) × (ℕ × K.Shape) => (M.inputsOf x.1.1)[x.2.1]? :=
    Computable.list_getElem?.comp (M.inputsOf_computable.comp (Computable.fst.comp Computable.fst))
      (Computable.fst.comp Computable.snd)
  have hval : Computable₂ fun (x : (SheetCode × ℕ) × (ℕ × K.Shape)) (i : K.Input) =>
      bif K.valid i x.2.2 then some (i, x.2.2) else none :=
    (Computable.cond (K.valid_computable.comp Computable.snd
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))
      (Computable.option_some.comp (Computable.pair Computable.snd
        (Computable.snd.comp (Computable.snd.comp Computable.fst))))
      (Computable.const none)).to₂
  have hinner : Computable₂ fun (q : SheetCode × ℕ) (ks : ℕ × K.Shape) =>
      ((M.inputsOf q.1)[ks.1]?).bind fun i => bif K.valid i ks.2 then some (i, ks.2) else none :=
    (Computable.option_bind hin hval).to₂
  exact (Computable.option_bind (Computable.decode.comp Computable.snd) hinner).of_eq fun _ => rfl

theorem pairEnumeration (c : SheetCode) : PairEnumeration K (M.inputsOf c) (M.pairEnum c) := by
  refine ⟨fun N p h => ?_, fun i hi s hs => ?_⟩
  · simp only [pairEnum, Option.bind_eq_some_iff] at h
    obtain ⟨ks, -, i, hi, h⟩ := h
    cases hv : K.valid i ks.2
    · simp [hv] at h
    · simp only [hv, Bool.cond_true, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_of_getElem? hi, hv⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hi
    refine ⟨Encodable.encode (k, s), ?_⟩
    simp [pairEnum, Encodable.encodek, hk, hs]

variable (Ψ : ℕ → ℕ → Option GadgetCode) (P : SheetCode → ℕ → Option (K.Input × K.Shape))

/-- **The double search** at a code and a period: `infinite type` (`false`) at once if there is
no input, `finite type` (`true`) at once if some input has a Hadamard matrix of order `1`, and
otherwise the answer of the first step that answers. -/
def search (q : SheetCode × ℕ) : Part Bool :=
  if M.inputsOf q.1 = [] then Part.some false
  else if orderOneOf q.1 = true then Part.some true
  else Nat.rfindOpt (searchStep K Ψ P q)

/-- The double search is a partial computable function of the code and the period. -/
theorem search_partrec (hΨ : Computable₂ Ψ) (hP : Computable₂ P) : Partrec (M.search Ψ P) := by
  have hl : Computable fun q : SheetCode × ℕ => (M.inputsOf q.1).length :=
    Computable.list_length.comp (M.inputsOf_computable.comp Computable.fst)
  have hr : Partrec₂ fun (q : SheetCode × ℕ) (_ : ℕ) => Nat.rfindOpt (searchStep K Ψ P q) :=
    ((Partrec.rfindOpt (searchStep_computable K Ψ P hΨ hP)).comp Computable.fst).to₂
  have ho : Computable fun q : SheetCode × ℕ => bif orderOneOf q.1 then 0 else 1 :=
    Computable.cond (orderOneOf_computable.comp Computable.fst) (Computable.const 0)
      (Computable.const 1)
  have hin : Partrec fun q : SheetCode × ℕ => (bif orderOneOf q.1 then 0 else 1).casesOn
      (Part.some true) (fun _ => Nat.rfindOpt (searchStep K Ψ P q)) :=
    Partrec.nat_casesOn_right ho (Computable.const true) hr
  refine (Partrec.nat_casesOn_right hl (Computable.const false) (hin.comp Computable.fst).to₂).of_eq
    fun q => ?_
  simp only [search]
  cases h : M.inputsOf q.1 with
  | nil => simp
  | cons a l => cases orderOneOf q.1 <;> simp

section Answer

variable {M Ψ P} {c : SheetCode} {ℓ : ℕ} {S : EdgeProblem}

/-- Every answer of a step is the type of the matrix. -/
theorem searchStep_answer (hS : S.HasScalarOne) (hd : Denotes c S)
    (hcase : ∀ i ∈ M.inputsOf c, K.case i) (hK : K.Sound) (hΨ : GadgetEnumeration ℓ (Ψ ℓ))
    (hP : PairEnumeration K (M.inputsOf c) (P c)) {N : ℕ} {b : Bool}
    (h : searchStep K Ψ P (c, ℓ) N = some b) : (b = true ↔ S.FRT) := by
  unfold searchStep at h
  split_ifs at h with h1 h2
  · cases h
    obtain ⟨g, hg, hn⟩ := exists_of_any h1
    simp only [Bool.false_eq_true, false_iff]
    exact not_frt_of_nonTorsion hd (hΨ.1 N g hg).1 hn
  · cases h
    obtain ⟨p, hp, ht⟩ := exists_of_any h2
    obtain ⟨hmem, hv⟩ := hP.1 N p hp
    have hdi : Denotes (K.code p.1) S := by rw [M.code_of_mem hmem]; exact hd
    simp only [true_iff]
    exact hK.frt (hcase p.1 hmem) hdi hS hv ((decideTokens_iff _).mp ht)

/-- The double search stops at a step, at the latest at the step of a gadget that fails the
test (infinite type) or of a pair with a true sentence (finite type). -/
theorem exists_searchStep_answer (hd : Denotes c S) (hℓ : S.IsPeriod ℓ)
    (hcert : S.FRT → ∃ i ∈ M.inputsOf c, K.HasTrueSentence i)
    (hΨ : GadgetEnumeration ℓ (Ψ ℓ)) (hP : PairEnumeration K (M.inputsOf c) (P c)) :
    ∃ (N : ℕ) (b : Bool), searchStep K Ψ P (c, ℓ) N = some b := by
  by_cases hf : S.FRT
  · obtain ⟨i, hi, s, hs, ht⟩ := hcert hf
    obtain ⟨N, hN⟩ := hP.2 i hi s hs
    refine ⟨N, ?_⟩
    unfold searchStep
    have h2 : (P c N).any (fun p => decideTokens (K.sentence p.1 (K.complete p.2))) = true := by
      rw [hN]; exact (decideTokens_iff _).mpr ht
    split_ifs with h1
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · obtain ⟨g, hg, hn⟩ := exists_isExact_nonTorsion hd hℓ hf
    obtain ⟨N, hN⟩ := hΨ.2 g hg
    refine ⟨N, false, ?_⟩
    unfold searchStep
    have h1 : (Ψ ℓ N).any (nonTorsion c) = true := by rw [hN]; exact hn
    simp [h1]

/-- **Lemma 39.6 (the double search).** Let `D` (the edge problem `S`) be a twinned Hadamard
matrix with scalar `1`, given by the code `c`, and let `ℓ` be a period of a choice for `D`. Let
the inputs be the list `M.inputsOf c`: in the nonbipartite kind the code alone, and in the
bipartite kind the candidates of Lemma 45.1(b) that pass their check. Let a kind of certificate
`K` for the case of `D` be sound, and suppose that, if `D` has finite type and no input has a
Hadamard matrix `C` of order `1`, there are an input and a valid shape for it whose sentence,
completed, is true. Fix computable enumerations `Ψ` of
the connected gadgets of `D` with two distinct left terminals of degree `ℓ` and `P` of the pairs
of an input and a valid shape for it. Then the list of inputs is computed from the code, each
candidate that passes its check is candidate data for `D`, every step of the double search is a
finite computation, the search answers infinite type at once if there is no input and finite type
at once if some input has a Hadamard matrix of order `1`, it stops at `D`, and its answer is the
type of `D`: `true` exactly when `D` has finite type. -/
theorem search_spec (hΨc : Computable₂ Ψ) (hPc : Computable₂ P)
    (hS : S.HasScalarOne) (hd : Denotes c S) (hℓ : S.IsPeriod ℓ)
    (hcase : ∀ i ∈ M.inputsOf c, K.case i) (hK : K.Sound)
    (hcert : S.FRT → orderOneOf c = false → ∃ i ∈ M.inputsOf c, K.HasTrueSentence i)
    (hΨ : GadgetEnumeration ℓ (Ψ ℓ)) (hP : PairEnumeration K (M.inputsOf c) (P c)) :
    Computable M.inputsOf ∧
      (isSortedB c = true → ∀ w ∈ primCands c, primaryCertFull c w = true → PrimaryDataOf S) ∧
      Computable₂ (searchStep K Ψ P) ∧
      (M.inputsOf c = [] → M.search Ψ P (c, ℓ) = Part.some false) ∧
      (orderOneOf c = true → M.search Ψ P (c, ℓ) = Part.some true) ∧
      (M.search Ψ P (c, ℓ)).Dom ∧ ∀ b ∈ M.search Ψ P (c, ℓ), (b = true ↔ S.FRT) := by
  have hne : orderOneOf c = true → M.inputsOf c ≠ [] := by
    intro h hnil
    obtain ⟨hs, w, hw, hp, -⟩ := orderOneOf_iff.1 h
    have hmem : M.ofCand c w ∈ M.inputsOf c := (M.mem_inputsOf_sorted hs).2 ⟨w, hw, hp, rfl⟩
    rw [hnil] at hmem
    exact List.not_mem_nil hmem
  have hone : orderOneOf c = true → M.search Ψ P (c, ℓ) = Part.some true := fun h => by
    simp [search, hne h, h]
  refine ⟨M.inputsOf_computable, fun hs w _ hw => ?_, searchStep_computable K Ψ P hΨc hPc,
    fun h => by simp [search, h], hone, ?_⟩
  · exact OuterJoin.primaryCertFull_soundC c S w hd hS.isSheet hs hw
  by_cases ho : orderOneOf c = true
  · rw [hone ho]
    refine ⟨trivial, fun b hb => ?_⟩
    rw [Part.mem_some_iff] at hb
    subst hb
    simp only [true_iff]
    exact frt_of_orderOneOf hd hS.isSheet ho
  have ho' : orderOneOf c = false := by simpa using ho
  have hcert' : S.FRT → ∃ i ∈ M.inputsOf c, K.HasTrueSentence i := fun hf => hcert hf ho'
  by_cases hnil : M.inputsOf c = []
  · have hsearch : M.search Ψ P (c, ℓ) = Part.some false := by simp [search, hnil]
    rw [hsearch]
    refine ⟨trivial, fun b hb => ?_⟩
    rw [Part.mem_some_iff] at hb
    subst hb
    simp only [Bool.false_eq_true, false_iff]
    intro hf
    obtain ⟨i, hi, -⟩ := hcert' hf
    simp [hnil] at hi
  · have hsearch : M.search Ψ P (c, ℓ) = Nat.rfindOpt (searchStep K Ψ P (c, ℓ)) := by
      simp [search, hnil, ho']
    rw [hsearch]
    refine ⟨?_, fun b hb => ?_⟩
    · obtain ⟨N, b, h⟩ := exists_searchStep_answer hd hℓ hcert' hΨ hP
      exact Nat.rfindOpt_dom.mpr ⟨N, b, h⟩
    · obtain ⟨N, hN⟩ := Nat.rfindOpt_spec hb
      exact searchStep_answer hS hd hcase hK hΨ hP hN

/-- **Lemma 39.6 (the double search).** The printed statement: `search_spec`. -/
alias search_decides := search_spec

/-- **Lemma 39.6 (the double search)**, with the enumerations `gadgetEnum` of the gadgets and
`pairEnum` of the pairs of an input and a valid shape: under exactly the hypotheses of the lemma,
the list of inputs is computed from the code, each candidate that passes its check is candidate
data, every step is a finite computation, the search answers infinite type at once if there is
no input and finite type at once if some input has a Hadamard matrix of order `1`, it stops, and
its answer is the type of `D`. -/
theorem search_decides_core (M : InputsOfCode K) {c : SheetCode} {ℓ : ℕ} {S : EdgeProblem}
    (hS : S.HasScalarOne) (hd : Denotes c S) (hℓ : S.IsPeriod ℓ)
    (hcase : ∀ i ∈ M.inputsOf c, K.case i) (hK : K.Sound)
    (hcert : S.FRT → orderOneOf c = false → ∃ i ∈ M.inputsOf c, K.HasTrueSentence i) :
    Computable M.inputsOf ∧
      (isSortedB c = true → ∀ w ∈ primCands c, primaryCertFull c w = true → PrimaryDataOf S) ∧
      Computable₂ (searchStep K gadgetEnum M.pairEnum) ∧
      (M.inputsOf c = [] → M.search gadgetEnum M.pairEnum (c, ℓ) = Part.some false) ∧
      (orderOneOf c = true → M.search gadgetEnum M.pairEnum (c, ℓ) = Part.some true) ∧
      (M.search gadgetEnum M.pairEnum (c, ℓ)).Dom ∧
      ∀ b ∈ M.search gadgetEnum M.pairEnum (c, ℓ), (b = true ↔ S.FRT) :=
  M.search_spec gadgetEnum_computable M.pairEnum_computable hS hd hℓ hcase hK hcert
    (gadgetEnumeration ℓ) (M.pairEnumeration c)

end Answer

end InputsOfCode

end SymPlGH.Paper.DoubleSearch
