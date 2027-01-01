module

public import SymPlGH.Even.Direct.Core.CoreFuseStartProg
public import SymPlGH.Even.Direct.NamesLinkedDecide
public import SymPlGH.Even.Direct.Tag3.Tag3ChordPorts
public import SymPlGH.Even.Direct.Bigon.BigonNonPhys

/-!
# The interior of a chord and its parts, as programs

Theorem 14.10 and Lemma 14.23: the gather of a white bigon fuses
the interior of the chord read off the cleared drawing: the nodes that are not physical (`ReplayTable.nonPhys`) with a
ribbon joined to an inner side through such nodes (`bigonInterior`), with its internal ribbons (`bigonIO`); when the
inner sides are not joined through the interior, the part joined to `u` and the rest are fused apart (`linkedPart`,
`unlinkedPart`, `linkedNames`, `unlinkedNames`).

Whether two names are joined is decided by the closure of the first, round by round (`linkReach`). On lists a round
appends the names of the nodes that read a name reached (`reachRound`, `reachL`), and as many rounds as the nodes have
ports, and one more, reach every name joined (`namesLinked_iff_reachL`). So the closure is a bounded fold of rounds
(`reachLP`), whose states are lists of at most one name and the ports of the nodes per round; the interior, its parts
and their names are filters reading the names reached (`bigonInteriorProgram`, `linkedPartProgram`, `unlinkedPartProgram`, `linkedNamesProgram`,
`unlinkedNamesProgram`), the nodes that are not physical a filter by the labels of the physical coupons (`nonPhysProgram`), and the
internal ribbons a filter followed by the removal of repeated names, a fold keeping the last copy of every name
(`dedupLP`, `foldl_dedupStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH

/-! ## The closure of a name on lists -/

/-- **One round of the closure on lists**: the names reached, then the names of every node that reads one of them. -/
def reachRound (O : List MacroVertex) (S : List ℕ) : List ℕ :=
  S ++ (O.filter fun v => v.2.any fun p => decide (p.1 ∈ S)).flatMap fun v => v.2.map Prod.fst

/-- The names reached from `a` through the nodes `O` in `k` rounds, on lists. -/
def reachL (O : List MacroVertex) (a : ℕ) : ℕ → List ℕ
  | 0 => [a]
  | k + 1 => reachRound O (reachL O a k)

/-- A name is reached in one round when it is in `S` or on a node meeting `S`. -/
theorem mem_reachRound {O : List MacroVertex} {S : List ℕ} {n : ℕ} :
    n ∈ reachRound O S ↔ n ∈ S ∨ ∃ v ∈ O, (∃ p ∈ v.2, p.1 ∈ S) ∧ n ∈ v.2.map Prod.fst := by
  unfold reachRound
  rw [List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨v, hv, hn⟩)
    · exact Or.inl h
    · obtain ⟨hvO, hany⟩ := List.mem_filter.mp hv
      obtain ⟨p, hp, hpS⟩ := List.any_eq_true.mp hany
      exact Or.inr ⟨v, hvO, ⟨p, hp, of_decide_eq_true hpS⟩, hn⟩
  · rintro (h | ⟨v, hvO, ⟨p, hp, hpS⟩, hn⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v, List.mem_filter.mpr ⟨hvO, List.any_eq_true.mpr ⟨p, hp, decide_eq_true hpS⟩⟩, hn⟩

/-- **The rounds on lists reach the names of the rounds on sets.** -/
theorem mem_reachL_iff (O : List MacroVertex) (a : ℕ) : ∀ k n, n ∈ reachL O a k ↔ n ∈ linkReach O a k
  | 0, n => by simp [reachL, linkReach]
  | k + 1, n => by
    rw [reachL, linkReach, mem_reachRound, mem_linkRound, mem_reachL_iff O a k n]
    constructor
    · rintro (h | ⟨v, hv, ⟨p, hp, hpS⟩, hn⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, hv, ⟨p, hp, (mem_reachL_iff O a k p.1).mp hpS⟩, hn⟩
    · rintro (h | ⟨v, hv, ⟨p, hp, hpS⟩, hn⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, hv, ⟨p, hp, (mem_reachL_iff O a k p.1).mpr hpS⟩, hn⟩

/-- The closure is stable from as many rounds as there are names on. -/
theorem linkReach_eq_of_le (O : List MacroVertex) (a : ℕ) {N : ℕ} (hN : (linkUniverse O a).card ≤ N) :
    linkReach O a N = linkReach O a (linkUniverse O a).card := by
  obtain ⟨k, hk, fix⟩ := linkReach_stable O a
  have stay : ∀ i, linkReach O a (k + i) = linkReach O a k := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      show linkRound O (linkReach O a (k + i)) = linkReach O a k
      rw [ih]
      exact fix
  have e₁ := stay (N - k)
  have e₂ := stay ((linkUniverse O a).card - k)
  rw [show k + (N - k) = N by omega] at e₁
  rw [show k + ((linkUniverse O a).card - k) = (linkUniverse O a).card by omega] at e₂
  rw [e₁, e₂]

/-- **The number of rounds of the closure through the nodes `O`**: the ports of the nodes, and one more. -/
def linkRounds (O : List MacroVertex) : ℕ := (portList O).length + 1

/-- The link universe has at most as many names as the link rounds. -/
theorem card_linkUniverse_le (O : List MacroVertex) (a : ℕ) : (linkUniverse O a).card ≤ linkRounds O := by
  unfold linkUniverse linkRounds portList
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (List.toFinset_card_le _) 1)

/-- **Two names are joined through the nodes `O` exactly when the rounds on lists reach the second from the first.** -/
theorem namesLinked_iff_reachL (O : List MacroVertex) (a b : ℕ) :
    NamesLinked O a b ↔ b ∈ reachL O a (linkRounds O) := by
  rw [namesLinked_iff, mem_reachL_iff, linkReach_eq_of_le O a (card_linkUniverse_le O a)]

/-- A name reached is the first name or a name of a port. -/
theorem mem_reachL_cases (O : List MacroVertex) (a : ℕ) : ∀ k n, n ∈ reachL O a k → n = a ∨ n ∈ portList O
  | 0, n, h => by
    rw [reachL, List.mem_singleton] at h
    exact Or.inl h
  | k + 1, n, h => by
    rcases mem_reachRound.mp h with h | ⟨v, hv, -, hn⟩
    · exact mem_reachL_cases O a k n h
    · exact Or.inr (List.mem_flatMap.mpr ⟨v, hv, hn⟩)

/-- Every round adds at most the names of the ports. -/
theorem reachL_length_le (O : List MacroVertex) (a : ℕ) : ∀ k, (reachL O a k).length ≤ 1 + k * (portList O).length
  | 0 => by simp [reachL]
  | k + 1 => by
    have ih := reachL_length_le O a k
    have hf : ((O.filter fun v => v.2.any fun p => decide (p.1 ∈ reachL O a k)).flatMap
        fun v => v.2.map Prod.fst).length ≤ (portList O).length := by
      unfold portList
      rw [List.length_flatMap, List.length_flatMap]
      exact ((List.filter_sublist).map _).sum_le_sum fun _ _ => Nat.zero_le _
    show (reachRound O (reachL O a k)).length ≤ _
    unfold reachRound
    rw [List.length_append, Nat.add_mul, one_mul]
    omega

/-- The rounds from a name read the names of the rounds on lists, round by round. -/
theorem reachL_eq_iterate (O : List MacroVertex) (a : ℕ) : ∀ k, reachL O a k = (reachRound O)^[k] [a]
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', ← reachL_eq_iterate O a k]; rfl

/-- **The interior read off by the rounds**: a node is in the interior when it reads a name reached from `u` or from
`w`. -/
theorem any_reach_eq (O : List MacroVertex) (u : ℕ) (l : List (ℕ × Bool)) :
    l.any (fun q => decide (q.1 ∈ reachL O u (linkRounds O))) = decide (∃ q ∈ l, NamesLinked O u q.1) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, (namesLinked_iff_reachL O u q.1).mpr (of_decide_eq_true h)⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, decide_eq_true ((namesLinked_iff_reachL O u q.1).mp h)⟩

/-- Some entry is reached from `u` or from `w` exactly when some entry is linked to `u` or to `w`. -/
theorem any_reach_two_eq (O : List MacroVertex) (u w : ℕ) (l : List (ℕ × Bool)) :
    l.any (fun q => decide (q.1 ∈ reachL O u (linkRounds O) ++ reachL O w (linkRounds O))) =
      decide (∃ q ∈ l, NamesLinked O q.1 u ∨ NamesLinked O q.1 w) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨q, hq, h⟩
    rcases List.mem_append.mp (of_decide_eq_true h) with h | h
    · exact ⟨q, hq, Or.inl ((namesLinked_iff_reachL O u q.1).mpr h).symm⟩
    · exact ⟨q, hq, Or.inr ((namesLinked_iff_reachL O w q.1).mpr h).symm⟩
  · rintro ⟨q, hq, h | h⟩
    · exact ⟨q, hq, decide_eq_true (List.mem_append_left _ ((namesLinked_iff_reachL O u q.1).mp h.symm))⟩
    · exact ⟨q, hq, decide_eq_true (List.mem_append_right _ ((namesLinked_iff_reachL O w q.1).mp h.symm))⟩

/-! ## Repeated names -/

/-- One step of the removal of repeated names, from the right: a name already kept is skipped. -/
def dedupStep (acc : List ℕ) (a : ℕ) : List ℕ := if a ∈ acc then acc else a :: acc

/-- **The removal of repeated names is a fold over the reversed list.** -/
theorem foldl_dedupStep (l : List ℕ) : l.reverse.foldl dedupStep [] = l.dedup := by
  rw [List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, ih]
    unfold dedupStep
    by_cases h : a ∈ l
    · have h' : a ∈ l.dedup := List.mem_dedup.mpr h
      simp only [h', ↓reduceIte, List.dedup_cons_of_mem h]
    · have h' : a ∉ l.dedup := fun h' => h (List.mem_dedup.mp h')
      simp only [h', ↓reduceIte, List.dedup_cons_of_notMem h]

namespace CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run optCase optCase_run memConst memConst_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (ltP ltP_run appP appP_run singleProgram singleProgram_run consP consP_run notP
  notP_run boundedFold boundedFold_run)
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)

/-! ## Filters and names -/

section Generic

variable {I : Type} {eI : BitEncoding I}

/-- **The entries of a list that pass a test read with the input.** -/
def filterWithProgram {A : Type} {eA : BitEncoding A} (l : Program I (List A) eI (listBitEncoding eA))
    (p : Program (A × I) Bool (prodBitEncoding eA eI) BB) : Program I (List A) eI (listBitEncoding eA) :=
  flatMapWithProgram l (ifProgram p (singleProgram (entProgram eA)) (constant _ _ []))

/-- Running the program `filterWithProgram l p` on `i` returns `(l.run i).filter fun a => p.run (a, i)`. -/
@[simp] theorem filterWithProgram_run {A : Type} {eA : BitEncoding A} (l : Program I (List A) eI (listBitEncoding eA))
    (p : Program (A × I) Bool (prodBitEncoding eA eI) BB) (i : I) :
    (filterWithProgram l p).run i = (l.run i).filter fun a => p.run (a, i) := by
  simp only [filterWithProgram, flatMapWithProgram_run, ifProgram_run, singleProgram_run, entProgram_run, constant_run]
  induction l.run i with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases p.run (a, i) <;> rfl

/-- Whether a name is in a list. -/
def memNP (x : Program I ℕ eI NB) (l : Program I (List ℕ) eI nsB) : Program I Bool eI BB :=
  ltP (idxOfProgram x l) (lengthProgram l)

/-- Running the program `memNP x l` on `i` returns `decide (x.run i ∈ l.run i)`. -/
@[simp] theorem memNP_run (x : Program I ℕ eI NB) (l : Program I (List ℕ) eI nsB) (i : I) :
    (memNP x l).run i = decide (x.run i ∈ l.run i) := by
  simp only [memNP, ltP_run, idxOfProgram_run, lengthProgram_run]
  exact decide_eq_decide.mpr List.idxOf_lt_length_iff

/-- The names of the ports of a node. -/
def vNamesProgram (v : Program I MacroVertex eI VB) : Program I (List ℕ) eI nsB :=
  mapWithProgram ((projectSecond _ _).comp v) ((projectFirst NB BB).comp (entProgram PortB))

/-- Running the program `vNamesProgram v` on `i` returns `(v.run i).2.map Prod.fst`. -/
@[simp] theorem vNamesProgram_run (v : Program I MacroVertex eI VB) (i : I) :
    (vNamesProgram v).run i = (v.run i).2.map Prod.fst := by
  simp [vNamesProgram]

/-- The names of the ports of a list of nodes. -/
def portListProgram (O : Program I (List MacroVertex) eI VsB) : Program I (List ℕ) eI nsB :=
  flatMapWithProgram O (vNamesProgram (entProgram VB))

/-- Running the program `portListProgram O` on `i` returns `portList (O.run i)`. -/
@[simp] theorem portListProgram_run (O : Program I (List MacroVertex) eI VsB) (i : I) :
    (portListProgram O).run i = portList (O.run i) := by
  simp [portListProgram, portList]

/-- Whether a node reads a name of a list. -/
def readsAnyProgram (v : Program I MacroVertex eI VB) (S : Program I (List ℕ) eI nsB) : Program I Bool eI BB :=
  notP (isNilProgram (filterWithProgram (vNamesProgram v) (memNP (entProgram NB) (inProgram S))))

/-- A filtered list of names is nonempty exactly when some entry has its name in `S`. -/
theorem not_filter_nil_eq_any (l : List (ℕ × Bool)) (S : List ℕ) :
    (!decide ((l.map Prod.fst).filter (fun n => decide (n ∈ S)) = [])) = l.any fun p => decide (p.1 ∈ S) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.1 ∈ S
    · simp [List.filter_cons, h]
    · simp only [List.map_cons, List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte, List.any_cons,
        Bool.false_or]
      exact ih

/-- Running the program `readsAnyProgram v S` on `i` returns `(v.run i).2.any fun p => decide (p.1 ∈ S.run
i)`. -/
@[simp] theorem readsAnyProgram_run (v : Program I MacroVertex eI VB) (S : Program I (List ℕ) eI nsB) (i : I) :
    (readsAnyProgram v S).run i = (v.run i).2.any fun p => decide (p.1 ∈ S.run i) := by
  simp only [readsAnyProgram, notP_run, isNilProgram_run, filterWithProgram_run, vNamesProgram_run, memNP_run, entProgram_run, inProgram_run]
  exact not_filter_nil_eq_any _ _

end Generic

/-! ## The closure as a fold -/

/-- **One round of the closure**, the client of the fold: the names reached and the nodes. -/
def reachRoundProgram : Program (List ℕ × List MacroVertex) (List ℕ) (prodBitEncoding nsB VsB) nsB :=
  let S : Program (List ℕ × List MacroVertex) (List ℕ) (prodBitEncoding nsB VsB) nsB := projectFirst nsB VsB
  let O : Program (List ℕ × List MacroVertex) (List MacroVertex) (prodBitEncoding nsB VsB) VsB :=
    projectSecond nsB VsB
  appP S (flatMapWithProgram (filterWithProgram O (readsAnyProgram (entProgram VB) (inProgram S))) (vNamesProgram (entProgram VB)))

/-- Running the program `reachRoundProgram` on `(S, O)` returns `reachRound O S`. -/
theorem reachRoundProgram_run (S : List ℕ) (O : List MacroVertex) : reachRoundProgram.run (S, O) = reachRound O S := by
  simp only [reachRoundProgram, reachRound, appP_run, projectFirst_run, projectSecond_run, flatMapWithProgram_run,
    filterWithProgram_run, readsAnyProgram_run, entProgram_run, inProgram_run, vNamesProgram_run]
  congr

/-- Folding the reach program over `n` copies of the nodes is iterating the reach round. -/
theorem foldl_reachRound (O : List MacroVertex) : ∀ (n : ℕ) (S : List ℕ),
    (List.replicate n O).foldl (fun S' O' => reachRoundProgram.run (S', O')) S = (reachRound O)^[n] S
  | 0, _ => rfl
  | n + 1, S => by
    rw [List.replicate_succ, List.foldl_cons, reachRoundProgram_run, foldl_reachRound O n, Function.iterate_succ_apply]

/-- **The closure of a name through the nodes**, input the name and the nodes: the bounded fold of the rounds, as
many as the ports of the nodes and one more. -/
def reachLP : Program (ℕ × List MacroVertex) (List ℕ) (prodBitEncoding NB VsB) nsB :=
  (boundedFold nsB VsB reachRoundProgram [] 4 3).comp
    ((singleProgram (projectFirst NB VsB)).fanout
      (mapWithProgram (consP (projectFirst NB VsB) (portListProgram (projectSecond NB VsB))) (inProgram (projectSecond NB VsB))))

/-- Mapping to a constant is replicating it. -/
alias map_const_replicate := SymPlGH.Record.Direct.CoreProg.map_const_eq_replicate

/-- The size of a name of a port is at most the size of the nodes. -/
theorem portName_size_le {O : List MacroVertex} {n : ℕ} (h : n ∈ portList O) : NB.size n ≤ VsB.size O := by
  obtain ⟨v, hv, hn⟩ := List.mem_flatMap.mp h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
  have h₁ : PortB.size q ≤ (listBitEncoding PortB).size v.2 := elementSize_le_listBitEncodingSize PortB hq
  have h₂ : VB.size v ≤ VsB.size O := elementSize_le_listBitEncodingSize VB hv
  have e₁ : PortB.size q = 2 * NB.size q.1 + 1 + BB.size q.2 := prodBitEncoding_size _ _ _
  have e₂ : VB.size v = 2 * (sumBitEncoding natBitEncoding exprBits).size v.1 + 1 +
      (listBitEncoding PortB).size v.2 := prodBitEncoding_size _ _ _
  omega

/-- The number of ports of nodes is at most their size. -/
theorem portList_length_le (O : List MacroVertex) : (portList O).length ≤ VsB.size O := by
  have h := CompileProg.sum_le_listSize VB (fun v => v.2.length) (fun v => by
    have e : VB.size v = 2 * (sumBitEncoding natBitEncoding exprBits).size v.1 + 1 +
        (listBitEncoding PortB).size v.2 := prodBitEncoding_size _ _ _
    have := length_le_listBitEncodingSize PortB v.2
    show v.2.length ≤ VB.size v
    omega) O
  have e : (portList O).length = (O.map fun v => v.2.length).sum := by
    unfold portList
    rw [List.length_flatMap]
    simp
  have e' : VsB.size O = (listBitEncoding VB).size O := rfl
  omega

/-- Running the program `reachLP` on `(a, O)` returns `reachL O a (linkRounds O)`. -/
theorem reachLP_run (a : ℕ) (O : List MacroVertex) : reachLP.run (a, O) = reachL O a (linkRounds O) := by
  have hm : ((a :: portList O).map fun x => (inProgram (eA := NB) (projectSecond NB VsB)).run (x, (a, O))) =
      List.replicate (linkRounds O) O := by
    rw [show (fun x => (inProgram (eA := NB) (projectSecond NB VsB)).run (x, (a, O))) = fun _ => O from rfl,
      map_const_replicate]
    rfl
  simp only [reachLP, Program.comp_run, Program.fanout_run, singleProgram_run, projectFirst_run, mapWithProgram_run, consP_run,
    portListProgram_run, projectSecond_run]
  rw [hm, boundedFold_run, foldl_reachRound, ← reachL_eq_iterate]
  intro consumed remaining hsplit
  have hc : consumed = List.replicate consumed.length O :=
    List.eq_replicate_iff.mpr ⟨rfl, fun _ hx => List.eq_of_mem_replicate (hsplit ▸ List.mem_append_left _ hx)⟩
  have hst : stateAfter reachRoundProgram.run [a] consumed = reachL O a consumed.length := by
    rw [stateAfter, hc, foldl_reachRound, List.length_replicate, ← reachL_eq_iterate]
  rw [hst]
  set s := (prodBitEncoding nsB (listBitEncoding VsB)).size ([a], List.replicate (linkRounds O) O) with hs
  have hs' : s = 2 * nsB.size [a] + 1 + (listBitEncoding VsB).size (List.replicate (linkRounds O) O) :=
    prodBitEncoding_size _ _ _
  have eb : nsB.size [a] = (listBitEncoding NB).size [a] := rfl
  have ha : NB.size a ≤ s := by
    have := elementSize_le_listBitEncodingSize NB (List.mem_singleton_self a)
    omega
  have hO : VsB.size O ≤ s := by
    have := elementSize_le_listBitEncodingSize VsB
      (List.mem_replicate.mpr ⟨by unfold linkRounds; omega, rfl⟩ : O ∈ List.replicate (linkRounds O) O)
    omega
  have hk : consumed.length ≤ s := by
    have h1 := length_le_listBitEncodingSize VsB (List.replicate (linkRounds O) O)
    have h2 : consumed.length ≤ (List.replicate (linkRounds O) O).length := by rw [hsplit]; simp
    omega
  have hP := portList_length_le O
  have hlen := reachL_length_le O a consumed.length
  have helem : ∀ n ∈ reachL O a consumed.length, NB.size n ≤ s := by
    intro n hn
    rcases mem_reachL_cases O a _ n hn with rfl | h
    · exact ha
    · exact (portName_size_le h).trans hO
  have hsize := listBitEncoding_size_le NB (reachL O a consumed.length) s helem
  have hm1 : consumed.length * (portList O).length ≤ s * s := Nat.mul_le_mul hk (hP.trans hO)
  have hm2 : (reachL O a consumed.length).length * (s + 1) ≤ (s + 1) * (s + 1) * (s + 1) :=
    Nat.mul_le_mul_right _ (by nlinarith)
  have hpow : (s + 1) * (s + 1) * (s + 1) = (s + 1) ^ 3 := by ring
  have hone : 1 ≤ (s + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have en : nsB.size (reachL O a consumed.length) = (listBitEncoding NB).size (reachL O a consumed.length) := rfl
  show nsB.size (reachL O a consumed.length) ≤ 4 * (s + 1) ^ 3
  omega

/-- **Whether two names are joined through the nodes**, read off the closure of the first. -/
def linkedProgram {I : Type} {eI : BitEncoding I} (O : Program I (List MacroVertex) eI VsB) (a b : Program I ℕ eI NB) :
    Program I Bool eI BB :=
  memNP b (reachLP.comp (a.fanout O))

/-- Running the program `linkedProgram O a b` on `i` returns `decide (NamesLinked (O.run i) (a.run i)
(b.run i))`. -/
@[simp] theorem linkedProgram_run {I : Type} {eI : BitEncoding I} (O : Program I (List MacroVertex) eI VsB)
    (a b : Program I ℕ eI NB) (i : I) :
    (linkedProgram O a b).run i = decide (NamesLinked (O.run i) (a.run i) (b.run i)) := by
  simp only [linkedProgram, memNP_run, Program.comp_run, Program.fanout_run, reachLP_run]
  exact decide_eq_decide.mpr (namesLinked_iff_reachL _ _ _).symm

/-! ## The interior and its parts -/

section Parts

variable {I : Type} {eI : BitEncoding I}

/-- The names reached from a name through nodes. -/
def reachOfProgram (O : Program I (List MacroVertex) eI VsB) (a : Program I ℕ eI NB) : Program I (List ℕ) eI nsB :=
  reachLP.comp (a.fanout O)

/-- Running the program `reachOfProgram O a` on `i` returns `reachL (O.run i) (a.run i) (linkRounds (O.run
i))`. -/
@[simp] theorem reachOfProgram_run (O : Program I (List MacroVertex) eI VsB) (a : Program I ℕ eI NB) (i : I) :
    (reachOfProgram O a).run i = reachL (O.run i) (a.run i) (linkRounds (O.run i)) := by
  simp [reachOfProgram, reachLP_run]

/-- **The nodes with a ribbon joined to `u`** (`linkedPart`). -/
def linkedPartProgram (O : Program I (List MacroVertex) eI VsB) (u : Program I ℕ eI NB) :
    Program I (List MacroVertex) eI VsB :=
  filterWithProgram O (readsAnyProgram (entProgram VB) (inProgram (reachOfProgram O u)))

/-- Running the program `linkedPartProgram O u` on `i` returns `linkedPart (O.run i) (u.run i)`. -/
@[simp] theorem linkedPartProgram_run (O : Program I (List MacroVertex) eI VsB) (u : Program I ℕ eI NB) (i : I) :
    (linkedPartProgram O u).run i = linkedPart (O.run i) (u.run i) := by
  simp only [linkedPartProgram, filterWithProgram_run, readsAnyProgram_run, entProgram_run, inProgram_run, reachOfProgram_run, linkedPart]
  exact List.filter_congr fun v _ => any_reach_eq _ _ v.2

/-- **The other nodes** (`unlinkedPart`). -/
def unlinkedPartProgram (O : Program I (List MacroVertex) eI VsB) (u : Program I ℕ eI NB) :
    Program I (List MacroVertex) eI VsB :=
  filterWithProgram O (notP (readsAnyProgram (entProgram VB) (inProgram (reachOfProgram O u))))

/-- Running the program `unlinkedPartProgram O u` on `i` returns `unlinkedPart (O.run i) (u.run i)`. -/
@[simp] theorem unlinkedPartProgram_run (O : Program I (List MacroVertex) eI VsB) (u : Program I ℕ eI NB) (i : I) :
    (unlinkedPartProgram O u).run i = unlinkedPart (O.run i) (u.run i) := by
  simp only [unlinkedPartProgram, filterWithProgram_run, notP_run, readsAnyProgram_run, entProgram_run, inProgram_run, reachOfProgram_run, unlinkedPart]
  exact List.filter_congr fun v _ => by rw [any_reach_eq]

/-- **The names joined to `u`** (`linkedNames`). -/
def linkedNamesProgram (IO : Program I (List ℕ) eI nsB) (O : Program I (List MacroVertex) eI VsB) (u : Program I ℕ eI NB) :
    Program I (List ℕ) eI nsB :=
  filterWithProgram IO (memNP (entProgram NB) (inProgram (reachOfProgram O u)))

/-- Running the program `linkedNamesProgram IO O u` on `i` returns `linkedNames (IO.run i) (O.run i)
(u.run i)`. -/
@[simp] theorem linkedNamesProgram_run (IO : Program I (List ℕ) eI nsB) (O : Program I (List MacroVertex) eI VsB)
    (u : Program I ℕ eI NB) (i : I) :
    (linkedNamesProgram IO O u).run i = linkedNames (IO.run i) (O.run i) (u.run i) := by
  simp only [linkedNamesProgram, filterWithProgram_run, memNP_run, entProgram_run, inProgram_run, reachOfProgram_run, linkedNames]
  exact List.filter_congr fun e _ => decide_eq_decide.mpr (namesLinked_iff_reachL _ _ _).symm

/-- **The other names** (`unlinkedNames`). -/
def unlinkedNamesProgram (IO : Program I (List ℕ) eI nsB) (O : Program I (List MacroVertex) eI VsB)
    (u : Program I ℕ eI NB) : Program I (List ℕ) eI nsB :=
  filterWithProgram IO (notP (memNP (entProgram NB) (inProgram (reachOfProgram O u))))

/-- Running the program `unlinkedNamesProgram IO O u` on `i` returns `unlinkedNames (IO.run i) (O.run i)
(u.run i)`. -/
@[simp] theorem unlinkedNamesProgram_run (IO : Program I (List ℕ) eI nsB) (O : Program I (List MacroVertex) eI VsB)
    (u : Program I ℕ eI NB) (i : I) :
    (unlinkedNamesProgram IO O u).run i = unlinkedNames (IO.run i) (O.run i) (u.run i) := by
  simp only [unlinkedNamesProgram, filterWithProgram_run, notP_run, memNP_run, entProgram_run, inProgram_run, reachOfProgram_run, unlinkedNames]
  exact List.filter_congr fun e _ => by rw [decide_eq_decide.mpr (namesLinked_iff_reachL _ _ _).symm]

/-- **The interior of a chord** (`bigonInterior`): the nodes with a ribbon joined to `u` or to `w`. -/
def bigonInteriorProgram (old : Program I (List MacroVertex) eI VsB) (u w : Program I ℕ eI NB) :
    Program I (List MacroVertex) eI VsB :=
  filterWithProgram old (readsAnyProgram (entProgram VB) (inProgram (appP (reachOfProgram old u) (reachOfProgram old w))))

/-- Running the program `bigonInteriorProgram old u w` on `i` returns `bigonInterior (old.run i) (u.run i)
(w.run i)`. -/
@[simp] theorem bigonInteriorProgram_run (old : Program I (List MacroVertex) eI VsB) (u w : Program I ℕ eI NB) (i : I) :
    (bigonInteriorProgram old u w).run i = bigonInterior (old.run i) (u.run i) (w.run i) := by
  simp only [bigonInteriorProgram, filterWithProgram_run, readsAnyProgram_run, entProgram_run, inProgram_run, appP_run, reachOfProgram_run,
    bigonInterior]
  exact List.filter_congr fun v _ => any_reach_two_eq _ _ _ v.2

end Parts

/-! ## The internal ribbons -/

/-- One step of the removal of repeated names, the client of the fold. -/
def dedupStepProgram : Program (List ℕ × ℕ) (List ℕ) (prodBitEncoding nsB NB) nsB :=
  ifProgram (memNP (projectSecond nsB NB) (projectFirst nsB NB)) (projectFirst nsB NB)
    (consP (projectSecond nsB NB) (projectFirst nsB NB))

/-- Running the program `dedupStepProgram` on `(acc, a)` returns `dedupStep acc a`. -/
theorem dedupStepProgram_run (acc : List ℕ) (a : ℕ) : dedupStepProgram.run (acc, a) = dedupStep acc a := by
  by_cases h : a ∈ acc <;> simp [dedupStepProgram, dedupStep, h]

/-- **The removal of repeated names of a list**, keeping the last copy of every name: a bounded fold over the reversed
list. -/
def dedupLP {I : Type} {eI : BitEncoding I} (l : Program I (List ℕ) eI nsB) : Program I (List ℕ) eI nsB :=
  (boundedFold nsB NB dedupStepProgram [] 1 1).comp ((constant _ nsB []).fanout (revProgram l))

/-- Running the program `dedupLP l` on `i` returns `(l.run i).dedup`. -/
theorem dedupLP_run {I : Type} {eI : BitEncoding I} (l : Program I (List ℕ) eI nsB) (i : I) :
    (dedupLP l).run i = (l.run i).dedup := by
  simp only [dedupLP, Program.comp_run, Program.fanout_run, constant_run, revProgram_run]
  have e : (fun s x => dedupStepProgram.run (s, x)) = dedupStep := by
    funext s x
    exact dedupStepProgram_run s x
  rw [boundedFold_run, e, foldl_dedupStep]
  intro consumed remaining hsplit
  have hst : stateAfter dedupStepProgram.run [] consumed = consumed.reverse.dedup := by
    rw [stateAfter, e, ← foldl_dedupStep, List.reverse_reverse]
  rw [hst]
  have h₁ : nsB.size consumed.reverse.dedup ≤ nsB.size consumed.reverse :=
    listBitEncoding_size_le_of_sublist NB (List.dedup_sublist _)
  have h₂ : nsB.size consumed ≤ nsB.size (l.run i).reverse :=
    listBitEncoding_size_le_of_sublist NB (hsplit ▸ List.sublist_append_left consumed remaining)
  have h₃ : nsB.size consumed.reverse = nsB.size consumed := listBitEncoding_size_reverse NB consumed
  have h₄ : (prodBitEncoding nsB nsB).size ([], (l.run i).reverse) =
      2 * nsB.size [] + 1 + nsB.size (l.run i).reverse := prodBitEncoding_size _ _ _
  show nsB.size consumed.reverse.dedup ≤ 1 * ((prodBitEncoding nsB nsB).size ([], (l.run i).reverse) + 1) ^ 1
  rw [pow_one, one_mul]
  omega

/-- **The internal ribbons of an interior** (`bigonIO`): the names of its ports other than `u` and `w`, each once. -/
def bigonIOP {I : Type} {eI : BitEncoding I} (O : Program I (List MacroVertex) eI VsB) (u w : Program I ℕ eI NB) :
    Program I (List ℕ) eI nsB :=
  dedupLP (filterWithProgram (portListProgram O) (notP (memNP (entProgram NB) (inProgram (consP u (singleProgram w))))))

/-- Running the program `bigonIOP O u w` on `i` returns `bigonIO (O.run i) (u.run i) (w.run i)`. -/
@[simp] theorem bigonIOP_run {I : Type} {eI : BitEncoding I} (O : Program I (List MacroVertex) eI VsB)
    (u w : Program I ℕ eI NB) (i : I) :
    (bigonIOP O u w).run i = bigonIO (O.run i) (u.run i) (w.run i) := by
  simp only [bigonIOP, dedupLP_run, filterWithProgram_run, portListProgram_run, notP_run, memNP_run, entProgram_run, inProgram_run,
    consP_run, singleProgram_run, bigonIO]
  congr 1
  exact List.filter_congr fun e _ => by simp

/-! ## The nodes that are not physical -/

/-- **The nodes of a list that are not physical**, for the labels `pl` of the physical coupons (`CompileProg.physList`).
-/
def nonPhysProgram {I : Type} {eI : BitEncoding I} (pl : List ℕ) (L : Program I (List MacroVertex) eI VsB) :
    Program I (List MacroVertex) eI VsB :=
  filterWithProgram L (optCase (vLabelProgram (entProgram VB)) 0 (notP (memConst (entProgram NB) pl)) (constant _ BB true))

/-- Running the program `nonPhysProgram (CompileProg.physList T) L` on `i` returns `T.nonPhys (L.run i)`. -/
theorem nonPhysProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {I : Type} {eI : BitEncoding I}
    (L : Program I (List MacroVertex) eI VsB) (i : I) :
    (nonPhysProgram (CompileProg.physList T) L).run i = T.nonPhys (L.run i) := by
  simp only [nonPhysProgram, filterWithProgram_run, ReplayTable.nonPhys]
  refine List.filter_congr fun v _ => ?_
  rw [optCase_run, vLabelProgram_run, entProgram_run]
  unfold ReplayTable.physNode
  cases v.1 with
  | inl l =>
    simp only [CompileProg.physicalLabel_eq, Bool.not_eq_eq_eq_not, Bool.not_not]
    simp only [memConst_run, notP_run, entProgram_run]
    congr
  | inr r => simp

end CoreProg

end SymPlGH.Record.Direct
