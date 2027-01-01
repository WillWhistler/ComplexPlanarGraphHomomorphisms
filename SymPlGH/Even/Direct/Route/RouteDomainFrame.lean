module

public import SymPlGH.Evaluation.Odd.Record.ReaderPrincipal
public import SymPlGH.Even.Direct.Route.RouteOccData
public import SymPlGH.Evaluation.Odd.Record.BlockDomainFrame
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# The witness frame of the domain of the text of the route

For Lemma 14.36: the domain `Z_*` and its witness from the permitted lists and the action graphs (Lemma 14.34), and the
witness frame of a conjunction of preserved tables (Lemma 12.4), read in the labelled frame of Lemma 14.24 (the
permitted lists `S_f` at the classes of the nodes of the occurrences, the classes computed on the compressed text).

The domain of the text with its root off the word program and no circle is the conjunction of the tables of its
occurrences (the slot blocks of the permitted lists of their keys) and of its readers (the slots of the sorts of their
letters). Its witness frame is printed by `EvenProg.blockDomainFrameProgram` from the starts of the blocks of the variables
with the keys of the occurrences and the sorts of the readers, listed in the order of the variables:

* `CastTupleRel`, `castTupleRel_preserved`, `recordFrameFor_castTupleRel`: a relation read through an equality of
  arities;
* `blockStartsOf`, `blockStartsProgram`: the starts of the blocks of a list of kinds;
* `startPairsOf`, `startPairsProgram`: the starts of the blocks of the variables with a value, at the variables that have one;
* `textDomain_iff_pairs`: the domain of the text is the conjunction of the tables of its occurrences and readers listed
  in the order of the variables (the variables of `LiftedLetters.occIdx` and `LiftedLetters.rdIdx` are enumerated
  through `Fintype.equivFin`, which a program does not follow);
* `textDomain_frameFor`: the program prints a witness frame of the domain of the text.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open SymPlGH SymPlGH.Core SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation (blocksOf blockStart blockStart_eq_sum_take)
open PlanarCounting.Statement (ExactFieldPresentation)

namespace SymPlGH.Record.Direct

/-! ## Relations read through an equality of arities -/

section Cast

variable {m m' q : ℕ}

/-- **A relation on the tuples of one arity read on the tuples of an equal arity**, through the cast of the
coordinates. -/
def CastTupleRel (h : m = m') (D : (Fin m' → Fin q) → Prop) : (Fin m → Fin q) → Prop :=
  fun z => D (z ∘ Fin.cast h.symm)

/-- Casting a tuple relation along reflexivity leaves it unchanged. -/
theorem castTupleRel_rfl (D : (Fin m → Fin q) → Prop) : CastTupleRel rfl D = D := by
  funext z
  simp only [CastTupleRel]
  rfl

/-- **A witness frame of a relation is one of the relation read through an equality of arities.** -/
theorem recordFrameFor_castTupleRel (h : m = m') {D : (Fin m' → Fin q) → Prop} {code : RecordFrameCode q}
    (hD : RecordFrameFor D code) : RecordFrameFor (CastTupleRel h D) code := by
  subst h
  rw [castTupleRel_rfl]
  exact hD

end Cast

/-! ## The starts of the blocks -/

section Starts

variable {k : ℕ} (width : Fin k → ℕ)

/-- **The starts of the blocks of a list of kinds**: the sum of the widths of the kinds before every position. -/
def blockStartsOf (ks : List (Fin k)) : List ℕ :=
  (List.range ks.length).map fun j => ((ks.take j).map width).sum

/-- The block starts of a list of kinds are the block starts of their widths. -/
theorem blockStartsOf_ofFn {m : ℕ} (κ : Fin m → Fin k) :
    blockStartsOf width (List.ofFn κ) = List.ofFn fun j => blockStart (fun j => width (κ j)) j := by
  apply List.ext_getElem
  · simp [blockStartsOf]
  · intro i h1 h2
    simp only [blockStartsOf, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [blockStart_eq_sum_take, List.map_take, List.map_ofFn]
    rfl

/-- **The starts of the blocks of a list of kinds as a program**: at every position, the number of the markers of the
kinds before it. -/
def blockStartsProgram : Program (List (Fin k)) (List ℕ) (listBitEncoding (finBitEncoding k))
    (listBitEncoding natBitEncoding) :=
  let KB := listBitEncoding (finBitEncoding k)
  let RB := listBitEncoding (listBitEncoding unitBitEncoding)
  let reps : Program (List (Fin k)) (List (List Unit)) KB RB :=
    mapFramedList (ofFiniteDomain (finBitEncoding k) (listBitEncoding unitBitEncoding)
      fun κ => List.replicate (width κ) ())
  let idx : Program (List (Fin k)) (List ℕ) KB (listBitEncoding natBitEncoding) :=
    (mapFramedList (projectFirst natBitEncoding (finBitEncoding k))).comp (enumerateFramedList (finBitEncoding k))
  let pairs : Program (List (Fin k)) (List (ℕ × List (List Unit))) KB
      (listBitEncoding (prodBitEncoding natBitEncoding RB)) :=
    (attachRetainedToFramedList natBitEncoding RB).comp (idx.fanout reps)
  (mapFramedList ((lengthFramedList unitBitEncoding).comp ((flattenFramedList unitBitEncoding).comp
    (takeFramedList (listBitEncoding unitBitEncoding))))).comp pairs

/-- The flattened prefix of replicated widths has the summed width. -/
theorem length_flatten_take_replicate (ks : List (Fin k)) (j : ℕ) :
    ((ks.map fun κ => List.replicate (width κ) ()).take j).flatten.length = ((ks.take j).map width).sum := by
  rw [← List.map_take, List.length_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun κ _ => ?_
  simp

/-- Running the program `blockStartsProgram width` on `ks` returns `blockStartsOf width ks`. -/
theorem blockStartsProgram_run (ks : List (Fin k)) : (blockStartsProgram width).run ks = blockStartsOf width ks := by
  simp only [blockStartsProgram, Program.comp_run, Program.fanout_run, mapFramedList_run, enumerateFramedList_run,
    attachRetainedToFramedList_run, List.map_map, Function.comp_def, projectFirst_run, takeFramedList_run,
    flattenFramedList_run, lengthFramedList_run, blockStartsOf]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_range]
    exact length_flatten_take_replicate width ks i

end Starts

/-! ## The starts of the blocks of the variables with a value -/

section Pairs

variable {κ : Type} [Fintype κ] (eκ : BitEncoding κ)

/-- **The starts of the blocks of the variables with a value**, at the variables that have one, in their order. -/
def startPairsOf (starts : List ℕ) (entries : List (Option κ)) : List (ℕ × κ) :=
  (starts.zip entries).filterMap fun p => p.2.map fun x => (p.1, x)

/-- The pairs of a number with the values of an option, as a program. -/
def optionPairsProgram : Program (ℕ × Option κ) (List (ℕ × κ)) (prodBitEncoding natBitEncoding (finTypeBits (Option κ)))
    (listBitEncoding (prodBitEncoding natBitEncoding eκ)) :=
  (mapFramedList (swapProduct eκ natBitEncoding)).comp
    ((attachRetainedToFramedList eκ natBitEncoding).comp
      (((ofFiniteDomain (finTypeBits (Option κ)) (listBitEncoding eκ) Option.toList).comp
        (projectSecond natBitEncoding (finTypeBits (Option κ)))).fanout
          (projectFirst natBitEncoding (finTypeBits (Option κ)))))

/-- Running the program `optionPairsProgram eκ` on `(n, o)` returns `o.toList.map fun x => (n, x)`. -/
theorem optionPairsProgram_run (n : ℕ) (o : Option κ) : (optionPairsProgram eκ).run (n, o) = o.toList.map fun x => (n, x) := by
  simp only [optionPairsProgram, Program.comp_run, Program.fanout_run, projectSecond_run, projectFirst_run,
    ofFiniteDomain_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  cases o <;> simp

/-- **The starts of the blocks of the variables with a value as a program**, from the starts and the entries of the
variables. -/
def startPairsProgram : Program (List ℕ × List (Option κ)) (List (ℕ × κ))
    (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding (finTypeBits (Option κ))))
    (listBitEncoding (prodBitEncoding natBitEncoding eκ)) :=
  (flattenFramedList (prodBitEncoding natBitEncoding eκ)).comp ((mapFramedList (optionPairsProgram eκ)).comp
    (zipFramedListsWithDefault natBitEncoding (finTypeBits (Option κ)) none))

/-- Under `h`, running the program `startPairsProgram eκ` on `(starts, entries)` returns `startPairsOf
starts entries`. -/
theorem startPairsProgram_run (starts : List ℕ) (entries : List (Option κ)) (h : starts.length = entries.length) :
    (startPairsProgram eκ).run (starts, entries) = startPairsOf starts entries := by
  simp only [startPairsProgram, Program.comp_run, mapFramedList_run, flattenFramedList_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ h, startPairsOf]
  rw [← flatten_map_optionToList]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [optionPairsProgram_run]
  cases p.2 <;> rfl

omit [Fintype κ] in
/-- On the lists of the values of the variables, the starts of the blocks of the variables with a value are the
enumeration of those variables. -/
theorem startPairsOf_ofFn {m : ℕ} (st : Fin m → ℕ) (ent : Fin m → Option κ) :
    startPairsOf (List.ofFn st) (List.ofFn ent) =
      ((List.finRange m).filterMap fun j => (ent j).map fun x => (j, x)).map fun p => (st p.1, p.2) := by
  rw [startPairsOf, List.ofFn_eq_map, List.ofFn_eq_map, List.zip_map', List.filterMap_map, List.map_filterMap]
  congr 1
  funext j
  simp only [Function.comp_apply]
  cases ent j <;> rfl

end Pairs

/-! ## The domain of the text as tables listed in the order of the variables -/

section Domain

attribute [local instance] Classical.propDecidable

/-- **The sort of a reader of a kind**: the sort of its letter at the kind of a reader, nothing at the kind of the slot
permutations. -/
def readerSortOf {L : ExactFieldPresentation} (R' : RecordDatum L) : Fin (R'.letters + 1) → Option R'.sorts :=
  Fin.cases none fun a => some (R'.letterSort a)

/-- The reader sort of the kind index of a shape, by the shape. -/
theorem readerSortOf_kindIndex {L : ExactFieldPresentation} (R' : RecordDatum L) :
    ∀ k : LabShape R'.letters, readerSortOf R' k.kindIndex =
      match k with
      | .reader a => some (R'.letterSort a)
      | _ => none
  | .unit => rfl
  | .perm => rfl
  | .reader _ => rfl
  | .prod _ _ => rfl

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {laws : R'.Laws} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (M : MoritaLines R' laws) (X : CompressedExpansion R.signature)
  (ws : WordProgram)

/-- The key of the occurrence at a variable in the reading of the classes, when the variable is an occurrence
variable. -/
def occEntryAt (c' : CExpr R.signature) (j : ℕ) : Option (OccKey T M) :=
  ((CExpr.occAt (fun g => LiftedLetters.ExtClass.word (outLettersC X ws g)) (LiftedLetters.ExtClass.root T M)
    c')[j]?).join

/-- **The occurrence variables with their keys**, in the order of the variables. -/
def occPairsOf (c' : CExpr R.signature) (m : ℕ) : List (Fin m × OccKey T M) :=
  (List.finRange m).filterMap fun (j : Fin m) => (occEntryAt T M X ws c' (j : ℕ)).map fun x => (j, x)

/-- **The reader variables with the sorts of their letters**, in the order of the variables. -/
def rdPairsOf {m : ℕ} (kindAt : Fin m → Fin (R'.letters + 1)) : List (Fin m × R'.sorts) :=
  (List.finRange m).filterMap fun j => (readerSortOf R' (kindAt j)).map fun x => (j, x)

variable (outP : CExpr R.signature → H) {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))

include hE in
/-- The reading of the classes lists the keys at the variables. -/
theorem occAt_eq_ofFn_occEntryAt :
    CExpr.occAt (fun g => LiftedLetters.ExtClass.word (outLettersC X ws g)) (LiftedLetters.ExtClass.root T M) c =
      List.ofFn fun j : Fin ps.length => occEntryAt T M X ws c j := by
  have hlen : (CExpr.occAt (fun g => LiftedLetters.ExtClass.word (outLettersC X ws g))
      (LiftedLetters.ExtClass.root T M) c).length = ps.length := by
    rw [CExpr.length_occAt, CExpr.length_varKinds X ws c hE]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_ofFn]
  by_cases hi : i < ps.length
  · simp only [hi, ↓reduceDIte, occEntryAt]
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hi)]
    rfl
  · simp only [hi, ↓reduceDIte]
    exact List.getElem?_eq_none (by omega)

/-- A variable with a key is an occurrence variable. -/
theorem liftKindAt_of_occEntryAt {j : Fin ps.length} {x : OccKey T M} (h : occEntryAt T M X ws c j = some x) :
    T.liftKindAt 1 e (CExpr.selectOf X ws hE j) = .perm := by
  have h1 : (CExpr.occAt (fun g => LiftedLetters.ExtClass.word (outLettersC X ws g))
      (LiftedLetters.ExtClass.root T M) c)[(j : ℕ)]? = some (some x) := Option.join_eq_some_iff.mp h
  have hvk := (CExpr.occAt_isSome _ _ c j _ h1).mpr rfl
  have hperm := (liftVarKinds_getElem?_eq_perm_iff T X ws c 1 j).mpr hvk
  rw [getElem?_liftVarKinds_selectOf T X ws hE 1 j] at hperm
  exact Option.some.inj hperm

/-- The key at the variable of an occurrence is its coupon with the class of its node. -/
theorem occEntryAt_occIdx (f : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE)))) :
    occEntryAt T M X ws c (T.occIdx e (CExpr.selectOf X ws hE) f) =
      some (occCoupon T X ws outP hE f,
        T.nodeClassAt M e (CExpr.selectOf X ws hE (T.occIdx e (CExpr.selectOf X ws hE) f) : ℕ)) := by
  unfold occEntryAt
  rw [occAt_classes_occIdx T X ws outP hE M f]
  rfl

/-- An occurrence variable is the variable of an occurrence. -/
theorem exists_occIdx_eq {j : Fin ps.length} (h : T.liftKindAt 1 e (CExpr.selectOf X ws hE j) = .perm) :
    ∃ f, T.occIdx e (CExpr.selectOf X ws hE) f = j :=
  ⟨Fintype.equivFin (T.OccVar e (CExpr.selectOf X ws hE)) ⟨j, h⟩, by simp [LiftedLetters.occIdx]⟩

/-- A reader variable is the variable of a reader, of its letter. -/
theorem exists_rdIdx_eq {j : Fin ps.length} {a : Fin R'.letters}
    (h : T.liftKindAt 1 e (CExpr.selectOf X ws hE j) = .reader a) :
    ∃ r, T.rdIdx e (CExpr.selectOf X ws hE) r = j ∧ T.rdLetter e (CExpr.selectOf X ws hE) r = a := by
  refine ⟨Fintype.equivFin (T.RdVar e (CExpr.selectOf X ws hE)) ⟨j, a, h⟩, by simp [LiftedLetters.rdIdx], ?_⟩
  have h2 := T.liftKindAt_rdIdx e (CExpr.selectOf X ws hE)
    (Fintype.equivFin (T.RdVar e (CExpr.selectOf X ws hE)) ⟨j, a, h⟩)
  have hidx : T.rdIdx e (CExpr.selectOf X ws hE)
      (Fintype.equivFin (T.RdVar e (CExpr.selectOf X ws hE)) ⟨j, a, h⟩) = j := by
    simp [LiftedLetters.rdIdx]
  have h3 : T.liftKindAt 1 e (CExpr.selectOf X ws hE (T.rdIdx e (CExpr.selectOf X ws hE)
      (Fintype.equivFin (T.RdVar e (CExpr.selectOf X ws hE)) ⟨j, a, h⟩))) = .reader a := by
    rw [hidx]
    exact h
  exact LabShape.reader.inj (h2.symm.trans h3)

variable {q : ℕ} (hq : R'.slotWidth ≤ q)

/-- The text width at a permutation variable is the slot width. -/
theorem textWidth_of_perm {j : Fin ps.length} (h : T.liftKindAt 1 e (CExpr.selectOf X ws hE j) = .perm) :
    T.textWidth laws hq e (CExpr.selectOf X ws hE) j = R'.slotWidth := by
  rw [LiftedLetters.textWidth_eq, h]
  exact R'.length_slotWord

/-- The text width at a reader variable is one. -/
theorem textWidth_of_reader [R'.PrincipalReaders] {j : Fin ps.length} {a : Fin R'.letters}
    (h : T.liftKindAt 1 e (CExpr.selectOf X ws hE j) = .reader a) :
    T.textWidth laws hq e (CExpr.selectOf X ws hE) j = 1 := by
  rw [LiftedLetters.textWidth_eq, h]
  exact (RecordDatum.PrincipalReaders.onPrincipal a).length_w

/-- The kind index of a variable of the text at the lifts. -/
abbrev kindAtText (j : Fin ps.length) : Fin (R'.letters + 1) := (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex

/-- An occurrence pair is an occurrence entry of the text. -/
theorem mem_occPairsOf {p : Fin ps.length × OccKey T M} (hp : p ∈ occPairsOf T M X ws c ps.length) :
    occEntryAt T M X ws c p.1 = some p.2 := by
  obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hp
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hj
  exact hx

/-- A reader pair is a reader variable with its sort. -/
theorem mem_rdPairsOf {p : Fin ps.length × R'.sorts} (hp : p ∈ rdPairsOf (kindAtText T X ws hE)) :
    ∃ a, T.liftKindAt 1 e (CExpr.selectOf X ws hE p.1) = .reader a ∧ p.2 = R'.letterSort a := by
  obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hp
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hj
  simp only [kindAtText, readerSortOf_kindIndex] at hx
  split at hx
  · rename_i a ha
    exact ⟨a, ha, (Option.some.inj hx).symm⟩
  · exact absurd hx (by simp)

/-- The text width at an occurrence pair is the slot width. -/
theorem occPairs_width (i : Fin (occPairsOf T M X ws c ps.length).length) :
    T.textWidth laws hq e (CExpr.selectOf X ws hE) ((occPairsOf T M X ws c ps.length).get i).1 = R'.slotWidth :=
  textWidth_of_perm T X ws hE hq
    (liftKindAt_of_occEntryAt T M X ws hE (mem_occPairsOf T M X ws (List.get_mem _ _)))

/-- The text width at a reader pair is one. -/
theorem rdPairs_width [R'.PrincipalReaders] (r : Fin (rdPairsOf (kindAtText T X ws hE)).length) :
    T.textWidth laws hq e (CExpr.selectOf X ws hE) ((rdPairsOf (kindAtText T X ws hE)).get r).1 = 1 := by
  obtain ⟨a, ha, -⟩ := mem_rdPairsOf T X ws hE (List.get_mem _ r)
  exact textWidth_of_reader T X ws hE hq ha

/-- Blocks agree at equal indices, after the casts. -/
theorem blocksOf_cast_congr {m q w : ℕ} {s : Fin m → ℕ} (z : Fin (∑ j, s j) → Fin q) {j j' : Fin m}
    (h : s j = w) (h' : s j' = w) (hj : j = j') :
    (fun t => blocksOf s z j (Fin.cast h.symm t)) = fun t => blocksOf s z j' (Fin.cast h'.symm t) := by
  subst hj
  rfl

variable (mat : ∀ k, Matrix (WordIdx T.dim (R.signature.output k)) (WordIdx T.dim (R.signature.input k)) L.K)
  (A : H → Matrix R'.Reg R'.Reg L.K) (readers : Fin R.letters → ℕ)
  (hreaders : ∀ l a, R'.readerCount (T.lo l a) = readers a)
  (τ : H → Equiv.Perm (Σ s, Fin (R'.slots s)))
  (tw : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → H)
  (π : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Equiv.Perm R'.sorts)
  (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1)
  (hπ : ∀ f t, π f t ∈ (Finset.univ : Finset R'.sorts) ↔ t ∈ (Finset.univ : Finset R'.sorts))
  (words : List GroupWordNode)

/-- **The domain of the text is the conjunction of the tables of its occurrences and readers listed in the order of
the variables** (Lemma 14.36): every occurrence block a slot block of a permitted list of its key, every
reader leg a slot of the sort of its letter. -/
theorem textDomain_iff_pairs [R'.PrincipalReaders]
    (z : Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q) :
    T.TextDomain laws hq e (CExpr.selectOf X ws hE) Finset.univ τ tw π hτπ hπ
        (occPermitted T X ws outP hE M mat A readers hreaders) (fun _ => Finset.mem_univ _) words z ↔
      (∀ i, SlotBlockRel R' hq (T.permitted M mat A readers (T.liftedReader readers hreaders)
          ((occPairsOf T M X ws c ps.length).get i).2.1 ((occPairsOf T M X ws c ps.length).get i).2.2)
        fun t => blocksOf (T.textWidth laws hq e (CExpr.selectOf X ws hE)) z
          ((occPairsOf T M X ws c ps.length).get i).1 (Fin.cast (occPairs_width T M X ws hE hq i).symm t)) ∧
      ∀ r, SortSlotsRel R' hq ((rdPairsOf (kindAtText T X ws hE)).get r).2
        fun t => blocksOf (T.textWidth laws hq e (CExpr.selectOf X ws hE)) z
          ((rdPairsOf (kindAtText T X ws hE)).get r).1 (Fin.cast (rdPairs_width T X ws hE hq r).symm t) := by
  unfold LiftedLetters.TextDomain
  rw [blockDomain_iff R' hq Finset.univ _ _ _ τ tw π hτπ hπ _ _ _ _ words words.length (le_refl _) z]
  apply and_congr
  · constructor
    · intro hocc i
      have hp := mem_occPairsOf T M X ws (List.get_mem (occPairsOf T M X ws c ps.length) i)
      obtain ⟨f, hf⟩ := exists_occIdx_eq T X ws hE (liftKindAt_of_occEntryAt T M X ws hE hp)
      have hkey : occEntryAt T M X ws c ((occPairsOf T M X ws c ps.length).get i).1 = some
          (occCoupon T X ws outP hE f,
            T.nodeClassAt M e (CExpr.selectOf X ws hE (T.occIdx e (CExpr.selectOf X ws hE) f) : ℕ)) := by
        rw [← hf]
        exact occEntryAt_occIdx T M X ws outP hE f
      have hx := Option.some.inj (hp.symm.trans hkey)
      rw [blocksOf_cast_congr z (occPairs_width T M X ws hE hq i) (T.textWidth_occ laws hq e _ f) hf.symm, hx]
      exact hocc f
    · intro hocc f
      have hkey := occEntryAt_occIdx T M X ws outP hE f
      have hmem : (T.occIdx e (CExpr.selectOf X ws hE) f, (occCoupon T X ws outP hE f,
          T.nodeClassAt M e (CExpr.selectOf X ws hE (T.occIdx e (CExpr.selectOf X ws hE) f) : ℕ))) ∈
          occPairsOf T M X ws c ps.length :=
        List.mem_filterMap.mpr ⟨T.occIdx e (CExpr.selectOf X ws hE) f, List.mem_finRange _, by rw [hkey]; rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
      have h := hocc i
      rw [blocksOf_cast_congr z (occPairs_width T M X ws hE hq i) (T.textWidth_occ laws hq e _ f)
        (congrArg Prod.fst hi), hi] at h
      exact h
  · constructor
    · intro hrd i
      obtain ⟨a, ha, hs⟩ := mem_rdPairsOf T X ws hE (List.get_mem (rdPairsOf (kindAtText T X ws hE)) i)
      obtain ⟨r, hr, hra⟩ := exists_rdIdx_eq T X ws hE ha
      have h := hrd r
      rw [RecordDatum.sortFrameSort_code, blocksOf_cast_congr z (T.textWidth_rd laws hq e _ r)
        (rdPairs_width T X ws hE hq i) hr, hra] at h
      rw [hs]
      exact h
    · intro hrd r
      have hk := T.liftKindAt_rdIdx e (CExpr.selectOf X ws hE) r
      have hmem : (T.rdIdx e (CExpr.selectOf X ws hE) r, R'.letterSort (T.rdLetter e (CExpr.selectOf X ws hE) r)) ∈
          rdPairsOf (kindAtText T X ws hE) :=
        List.mem_filterMap.mpr ⟨T.rdIdx e (CExpr.selectOf X ws hE) r, List.mem_finRange _, by
          simp only [kindAtText, readerSortOf_kindIndex, hk]
          rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
      have h := hrd i
      rw [blocksOf_cast_congr z (rdPairs_width T X ws hE hq i) (T.textWidth_rd laws hq e _ r)
        (congrArg Prod.fst hi), hi] at h
      rw [RecordDatum.sortFrameSort_code]
      exact h

end Domain

/-! ## The witness frame of the domain of the text -/

section Frame

attribute [local instance] Classical.propDecidable

/-- Mapping over the indices of a list is mapping over the list. -/
theorem map_finRange_get' {α β : Type} (l : List α) (g : α → β) :
    (List.finRange l.length).map (fun i => g (l.get i)) = l.map g := by
  apply List.ext_getElem <;> simp

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {laws : R'.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R' R.letters H) (M : MoritaLines R' laws) (X : CompressedExpansion R.signature)
  (ws : WordProgram) (outP : CExpr R.signature → H) {c : CExpr R.signature} {e : OExpr R.signature [] []}
  {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) {q : ℕ} (hq : R'.slotWidth ≤ q)

omit [Fintype H] in
/-- Every variable of the text has a block of at least one leg when the slot width is positive. -/
theorem textWidth_pos [R'.PrincipalReaders] (hq0 : 0 < R'.slotWidth) (j : Fin ps.length) :
    1 ≤ T.textWidth laws hq e (CExpr.selectOf X ws hE) j := by
  have hk := T.kindShape_kindIndex_liftKindAt 1 e (CExpr.selectOf X ws hE j)
  revert hk
  generalize (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex = κ
  intro hk
  induction κ using Fin.cases with
  | zero =>
      rw [textWidth_of_perm T X ws hE hq (by rw [← hk]; rfl)]
      exact hq0
  | succ a =>
      rw [textWidth_of_reader T X ws hE hq (a := a) (by rw [← hk]; rfl)]

variable (mat : ∀ k, Matrix (WordIdx T.dim (R.signature.output k)) (WordIdx T.dim (R.signature.input k)) L.K)
  (A : H → Matrix R'.Reg R'.Reg L.K) (readers : Fin R.letters → ℕ)
  (hreaders : ∀ l a, R'.readerCount (T.lo l a) = readers a)
  (τ : H → Equiv.Perm (Σ s, Fin (R'.slots s)))
  (tw : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → H)
  (π : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Equiv.Perm R'.sorts)
  (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1)
  (hπ : ∀ f t, π f t ∈ (Finset.univ : Finset R'.sorts) ↔ t ∈ (Finset.univ : Finset R'.sorts))
  (words : List GroupWordNode)

/-- **The frame program of the domain prints a witness frame of the domain of the text**
(Lemmas 12.4 and 14.36), with its
root off the word program and no circle, when the environment holds the markers of the legs, the
starts of the blocks of the occurrence variables with their keys and the starts of the blocks of the reader variables
with the sorts of their letters, in the order of the variables, the tables being preserved by the operation. -/
theorem textDomain_frameFor [R'.PrincipalReaders]
    (hq0 : 0 < R'.slotWidth) (default : Fin q) {op : Fin q → Fin q → Fin q → Fin q}
    (hmal : IsMalTsev op)
    (hG : ∀ κ : OccKey T M, PreservesRelation op
      (SlotBlockRel R' hq (T.permitted M mat A readers (T.liftedReader readers hreaders) κ.1 κ.2)))
    (hS : ∀ x, PreservesRelation op (SortSlotsRel R' hq x)) {E : Type} (eE : BitEncoding E)
    (markersP : Program E (List Unit) eE (listBitEncoding unitBitEncoding))
    (occDP : Program E (List (ℕ × OccKey T M)) eE
      (listBitEncoding (prodBitEncoding natBitEncoding (occKeyBits T M))))
    (rdDP : Program E (List (ℕ × R'.sorts)) eE
      (listBitEncoding (prodBitEncoding natBitEncoding (finTypeBits R'.sorts)))) (env : E)
    (hmarkers : markersP.run env = List.replicate (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) ())
    (hocc : occDP.run env = startPairsOf
      (List.ofFn fun j => blockStart (T.textWidth laws hq e (CExpr.selectOf X ws hE)) j)
      (CExpr.occAt (fun g => LiftedLetters.ExtClass.word (outLettersC X ws g)) (LiftedLetters.ExtClass.root T M) c))
    (hrd : rdDP.run env = startPairsOf
      (List.ofFn fun j => blockStart (T.textWidth laws hq e (CExpr.selectOf X ws hE)) j)
      (List.ofFn fun j => readerSortOf R' (kindAtText T X ws hE j))) :
    RecordFrameFor (T.TextDomain laws hq e (CExpr.selectOf X ws hE) Finset.univ τ tw π hτπ hπ
        (occPermitted T X ws outP hE M mat A readers hreaders) (fun _ => Finset.mem_univ _) words)
      ((EvenProg.blockDomainFrameProgram R' hq (occKeyBits T M)
        (fun κ => T.permitted M mat A readers (T.liftedReader readers hreaders) κ.1 κ.2) eE markersP occDP rdDP
        default op).run env) := by
  have hocc' : occDP.run env = (List.finRange (occPairsOf T M X ws c ps.length).length).map fun i =>
      (blockStart (T.textWidth laws hq e (CExpr.selectOf X ws hE)) ((occPairsOf T M X ws c ps.length).get i).1,
        ((occPairsOf T M X ws c ps.length).get i).2) := by
    rw [hocc, occAt_eq_ofFn_occEntryAt T M X ws hE, startPairsOf_ofFn]
    exact (map_finRange_get' _ fun (p : Fin ps.length × _) =>
      (blockStart (T.textWidth laws hq e (CExpr.selectOf X ws hE)) p.1, p.2)).symm
  have hrd' : rdDP.run env = (List.finRange (rdPairsOf (kindAtText T X ws hE)).length).map fun r =>
      (blockStart (T.textWidth laws hq e (CExpr.selectOf X ws hE)) ((rdPairsOf (kindAtText T X ws hE)).get r).1,
        R'.sortFrameSort Finset.univ
          (R'.sortFrameCode Finset.univ ((rdPairsOf (kindAtText T X ws hE)).get r).2 (Finset.mem_univ _))) := by
    simp only [RecordDatum.sortFrameSort_code]
    rw [hrd, startPairsOf_ofFn]
    exact (map_finRange_get' _ fun (p : Fin ps.length × _) =>
      (blockStart (T.textWidth laws hq e (CExpr.selectOf X ws hE)) p.1, p.2)).symm
  rw [EvenProg.blockDomainFrameProgram_run R' hq (occKeyBits T M)
    (fun κ => T.permitted M mat A readers (T.liftedReader readers hreaders) κ.1 κ.2) eE markersP occDP rdDP default op
    Finset.univ (T.textWidth laws hq e (CExpr.selectOf X ws hE)) (fun i => ((occPairsOf T M X ws c ps.length).get i).1)
    (occPairs_width T M X ws hE hq) (fun i => ((occPairsOf T M X ws c ps.length).get i).2)
    (fun r => ((rdPairsOf (kindAtText T X ws hE)).get r).1) (rdPairs_width T X ws hE hq)
    (fun r => R'.sortFrameCode Finset.univ ((rdPairsOf (kindAtText T X ws hE)).get r).2 (Finset.mem_univ _))
    hmarkers hocc' hrd']
  have hR : MalTsevConstraintConjunction default (fun _ => True)
      (allEntries (domGroups R' hq (T.textWidth laws hq e (CExpr.selectOf X ws hE))
        (fun i => ((occPairsOf T M X ws c ps.length).get i).1) (occPairs_width T M X ws hE hq)
        (fun i => T.permitted M mat A readers (T.liftedReader readers hreaders)
          ((occPairsOf T M X ws c ps.length).get i).2.1 ((occPairsOf T M X ws c ps.length).get i).2.2)
        (fun r => ((rdPairsOf (kindAtText T X ws hE)).get r).1) (rdPairs_width T X ws hE hq)
        (fun r => R'.sortFrameSort Finset.univ
          (R'.sortFrameCode Finset.univ ((rdPairsOf (kindAtText T X ws hE)).get r).2 (Finset.mem_univ _))))) =
      T.TextDomain laws hq e (CExpr.selectOf X ws hE) Finset.univ τ tw π hτπ hπ
        (occPermitted T X ws outP hE M mat A readers hreaders) (fun _ => Finset.mem_univ _) words := by
    funext z
    rw [domGroups_conj_iff, textDomain_iff_pairs T M X ws outP hE hq mat A readers hreaders τ tw π hτπ hπ words z]
    simp only [RecordDatum.sortFrameSort_code]
  by_cases hpos : 0 < ∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j
  · obtain ⟨frame, rows⟩ := groupedFrameRows_isFrame default op hmal _ List.length_replicate hpos _
      (domGroups_spec R' hq (T.textWidth laws hq e (CExpr.selectOf X ws hE))
        (fun i => ((occPairsOf T M X ws c ps.length).get i).1) (occPairs_width T M X ws hE hq)
        (fun i => T.permitted M mat A readers (T.liftedReader readers hreaders)
          ((occPairsOf T M X ws c ps.length).get i).2.1 ((occPairsOf T M X ws c ps.length).get i).2.2)
        (fun r => ((rdPairsOf (kindAtText T X ws hE)).get r).1) (rdPairs_width T X ws hE hq)
        (fun r => R'.sortFrameSort Finset.univ
          (R'.sortFrameCode Finset.univ ((rdPairsOf (kindAtText T X ws hE)).get r).2 (Finset.mem_univ _)))
        (fun i => hG _) (fun r => hS _))
    rw [hR] at frame
    exact ⟨List.length_replicate, rows, frame⟩
  · have hzero : ∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j = 0 := by omega
    have hnone : ∀ j : Fin ps.length, False := fun j => by
      have h1 := textWidth_pos (laws := laws) T X ws hE hq hq0 j
      have h2 : T.textWidth laws hq e (CExpr.selectOf X ws hE) j ≤
          ∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hPl : (occPairsOf T M X ws c ps.length).length = 0 :=
      List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr fun p _ => hnone p.1)
    have hQl : (rdPairsOf (kindAtText T X ws hE)).length = 0 :=
      List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr fun p _ => hnone p.1)
    have hrows : ∀ (gs : List (ConstraintGroup q)), (∀ g ∈ gs, g.2 = []) → ∀ rows : List (List (Fin q)),
        foldGroups default op (List.replicate (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) ()) rows gs =
          rows := by
      intro gs
      induction gs with
      | nil => intro _ rows; rfl
      | cons g gs ih =>
          intro hg rows
          obtain ⟨a, l⟩ := g
          have hl : l = [] := hg _ List.mem_cons_self
          subst hl
          simp only [foldGroups, malTsevConstraintFoldProgram_run, TM2ThreadedListFold.stateAfter_nil]
          exact ih (fun g' h => hg g' (List.mem_cons_of_mem _ h)) rows
    unfold groupedFrameRows
    rw [hrows _ (by
      intro g hg
      simp only [domGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.eq_nil_of_length_eq_zero (by simp [hPl])
      · exact List.eq_nil_of_length_eq_zero (by simp [hQl])), malTsevFullFrameProgram_run]
    have hbase : (List.replicate (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) ()).map
        (fun _ => default) = [] := List.eq_nil_of_length_eq_zero (by simp [hzero])
    refine ⟨List.length_replicate, fun row hrow => ?_, ⟨fun z _ => ?_, fun z _ => ⟨z, ?_⟩, fun i => ?_⟩⟩
    · rw [malTsevFullFrameRows_row_length default _ row hrow, List.length_replicate]
    · rw [← hR, domGroups_conj_iff]
      exact ⟨fun i => absurd i.isLt (by simp [hPl]), fun r => absurd r.isLt (by simp [hQl])⟩
    · have hz : List.ofFn z = [] := List.eq_nil_of_length_eq_zero (by simp [hzero])
      rw [hz]
      unfold malTsevFullFrameRows
      rw [hbase]
      exact List.mem_cons_self
    · exact absurd i.isLt (by simp [hzero])

end Frame

/-! ## The frame program from the tokens and the words -/

section Program

attribute [local instance] Classical.propDecidable

/-- **The kinds at the lifts of the selected labels are the kinds of the variables at the lifts.** -/
theorem ofFn_liftKindAt_selectOf {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
    (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (ws : WordProgram)
    {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (ρ : H) :
    List.ofFn (fun j => T.liftKindAt ρ e (CExpr.selectOf X ws hE j)) = CExpr.liftVarKinds T X ws c ρ := by
  have hlen : (CExpr.liftVarKinds T X ws c ρ).length = ps.length := (liftKinds_vars T X ws c ρ hE).length_eq
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_ofFn]
  by_cases hi : i < ps.length
  · simp only [hi, ↓reduceDIte]
    exact (getElem?_liftVarKinds_selectOf T X ws hE ρ ⟨i, hi⟩).symm
  · simp only [hi, ↓reduceDIte]
    exact (List.getElem?_eq_none (by omega)).symm

/-- The encoding of the tokens and the words of a compressed expression. -/
abbrev tokensWordsBits : BitEncoding (List CToken × WordProgram) :=
  prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} (laws : R'.Laws) {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R' R.letters H) (M : MoritaLines R' laws) (X : CompressedExpansion R.signature)
  (letterP : Program (ℕ × Bool) ℕ CompileProg.PB CompileProg.NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {q : ℕ} (hq : R'.slotWidth ≤ q)
  (mat : ∀ k, Matrix (WordIdx T.dim (R.signature.output k)) (WordIdx T.dim (R.signature.input k)) L.K)
  (A : H → Matrix R'.Reg R'.Reg L.K) (readers : Fin R.letters → ℕ)
  (hreaders : ∀ l a, R'.readerCount (T.lo l a) = readers a) (default : Fin q) (op : Fin q → Fin q → Fin q → Fin q)

/-- **The witness frame of the domain of the text as a program** (Lemmas 12.4 and 14.36), from the tokens of the
compressed expression and its word program: the kinds of the variables at the lifts
give the markers of the legs and the starts of the blocks, the classes on the compressed text give the keys of the
occurrences, the kinds of the readers the sorts of their letters. -/
def textFrameP : Program (List CToken × WordProgram) (RecordFrameCode q) tokensWordsBits (recordFrameCodeBits q) :=
  let kinds := liftKindsProgram T X letterP letter_run
  let starts := (blockStartsProgram (RecordCodeLegs.ofSlots R' hq laws).kindWidth).comp kinds
  let markers := (SymPlGH.Evaluation.Summation.blockMarkersProgram (RecordCodeLegs.ofSlots R' hq laws).kindWidth).comp
    kinds
  let occDP := (startPairsProgram (occKeyBits T M)).comp (starts.fanout (occClassesProgram T M X letterP letter_run))
  let rdDP := (startPairsProgram (finTypeBits R'.sorts)).comp (starts.fanout ((mapFramedList (ofFiniteDomain
    (kindBits R'.letters) (finTypeBits (Option R'.sorts)) (readerSortOf R'))).comp kinds))
  EvenProg.blockDomainFrameProgram R' hq (occKeyBits T M)
    (fun κ => T.permitted M mat A readers (T.liftedReader readers hreaders) κ.1 κ.2) tokensWordsBits markers occDP rdDP
    default op

variable (outP : CExpr R.signature → H) {ws : WordProgram} {c : CExpr R.signature} {e : OExpr R.signature [] []}
  {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
  (τ : H → Equiv.Perm (Σ s, Fin (R'.slots s)))
  (tw : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → H)
  (π : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Equiv.Perm R'.sorts)
  (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1)
  (hπ : ∀ f t, π f t ∈ (Finset.univ : Finset R'.sorts) ↔ t ∈ (Finset.univ : Finset R'.sorts))
  (words : List GroupWordNode)

/-- **The program prints a witness frame of the domain of the text** (Section 12), from the tokens of its
compressed expression and its word program, when the slot width is positive and the operation is Mal'tsev and
preserves the slot blocks of the permitted lists of every key and the slots of every sort. -/
theorem textFrameP_for [R'.PrincipalReaders] (hq0 : 0 < R'.slotWidth) (hmal : IsMalTsev op)
    (hG : ∀ κ : OccKey T M, PreservesRelation op
      (SlotBlockRel R' hq (T.permitted M mat A readers (T.liftedReader readers hreaders) κ.1 κ.2)))
    (hS : ∀ x, PreservesRelation op (SortSlotsRel R' hq x)) :
    RecordFrameFor (T.TextDomain laws hq e (CExpr.selectOf X ws hE) Finset.univ τ tw π hτπ hπ
        (occPermitted T X ws outP hE M mat A readers hreaders) (fun _ => Finset.mem_univ _) words)
      ((textFrameP laws T M X letterP letter_run hq mat A readers hreaders default op).run (c.tokens, ws)) := by
  have hkinds : (liftKindsProgram T X letterP letter_run).run (c.tokens, ws) =
      List.ofFn (kindAtText T X ws hE) := by
    rw [liftKindsProgram_run, ← ofFn_liftKindAt_selectOf T X ws hE 1, List.map_ofFn]
    rfl
  have hstarts : (blockStartsProgram (RecordCodeLegs.ofSlots R' hq laws).kindWidth).run (List.ofFn (kindAtText T X ws hE)) =
      List.ofFn fun j => blockStart (T.textWidth laws hq e (CExpr.selectOf X ws hE)) j := by
    rw [blockStartsProgram_run, blockStartsOf_ofFn]
    rfl
  have hlen : (CExpr.occAt (fun g => LiftedLetters.ExtClass.word (outLettersC X ws g))
      (LiftedLetters.ExtClass.root T M) c).length = ps.length := by
    rw [CExpr.length_occAt, CExpr.length_varKinds X ws c hE]
  refine textDomain_frameFor T M X ws outP hE hq mat A readers hreaders τ tw π hτπ hπ words hq0 default hmal hG hS
    tokensWordsBits _ _ _ (c.tokens, ws) ?_ ?_ ?_
  · simp only [Program.comp_run, hkinds]
    exact SymPlGH.Evaluation.Summation.blockMarkersProgram_run _ _
  · simp only [Program.comp_run, Program.fanout_run, hkinds, hstarts, occClassesProgram_run]
    exact startPairsProgram_run _ _ _ (by rw [List.length_ofFn, hlen])
  · simp only [Program.comp_run, Program.fanout_run, hkinds, hstarts, mapFramedList_run, List.map_ofFn]
    exact startPairsProgram_run _ _ _ (by simp)

end Program

end SymPlGH.Record.Direct
