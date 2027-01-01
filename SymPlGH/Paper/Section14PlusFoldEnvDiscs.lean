module

public import SymPlGH.Evaluation.Odd.Record.Row.RowSupportFold

/-!
# The list of the fold over the discs of the expansion, with its root

Lemma 14.36 (proof, 'The list of the fold' and 'Conclusion'), with Lemma 12.9.

The support of the table of Lemma 14.36 is exhibited as a fold in the sense of Lemma 12.9. The list of the fold is
read, at every context, off an environment, in three parts and the root: the set `Inv` with the sets on which the
maps on it take given values (`segLab`), the sets of the classes reached by the strings of the program (`segCls`,
placed after the first part), and for every disc, from the innermost outwards, its sets at its stations with their
direction classes (`segDisc`, placed after the first two parts). The last member of the list is the set of the root
at the base point, listed among the sets of the discs at an index read off the environment (`rootIdx`) and repeated
at the end (`rootDef`). The list is printed by one program (`PlusDiscFoldPrograms.defsProgram`).

When the three parts denote a family of relations (`DenotesAt`), their unions are preserved, their fibres are taken
of label congruences read by the query on the domain and the support is the relation of the root at the base point
(`PlusDiscFoldFacts`), the support is a fold (`PlusDiscFoldPrograms.supportFold`) and the witness program of the fold
prints a frame of the support at every context (`PlusDiscFoldPrograms.supportFold_witness`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record
open SymPlGH.Evaluation.Summation
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run addP addP_run)

/-! ## Statements on three consecutive lists -/

section Lists

variable {α : Type}

/-- **A property of the entries of a concatenation** at their indices, from the property on each list at its
shifted indices. -/
theorem forall_getElem_append {l₁ l₂ : List α} {Q : ℕ → α → Prop}
    (h₁ : ∀ i (h : i < l₁.length), Q i l₁[i]) (h₂ : ∀ i (h : i < l₂.length), Q (l₁.length + i) l₂[i]) :
    ∀ i (h : i < (l₁ ++ l₂).length), Q i (l₁ ++ l₂)[i] := by
  intro i h
  by_cases hi : i < l₁.length
  · rw [List.getElem_append_left hi]
    exact h₁ i hi
  · rw [List.length_append] at h
    rw [List.getElem_append_right (by omega)]
    have := h₂ (i - l₁.length) (by omega)
    rwa [show l₁.length + (i - l₁.length) = i by omega] at this

/-- **A property of the entries of three consecutive lists** at their indices. -/
theorem forall_getElem_append₃ {l₁ l₂ l₃ : List α} {Q : ℕ → α → Prop}
    (h₁ : ∀ i (h : i < l₁.length), Q i l₁[i]) (h₂ : ∀ i (h : i < l₂.length), Q (l₁.length + i) l₂[i])
    (h₃ : ∀ i (h : i < l₃.length), Q (l₁.length + l₂.length + i) l₃[i]) :
    ∀ i (h : i < (l₁ ++ (l₂ ++ l₃)).length), Q i (l₁ ++ (l₂ ++ l₃))[i] :=
  forall_getElem_append h₁ (forall_getElem_append (Q := fun i a => Q (l₁.length + i) a) h₂
    (fun i h => by rw [← Nat.add_assoc]; exact h₃ i h))

end Lists

/-! ## Identities of definitions on agreeing families -/

section Congr

variable {n d r : ℕ} {dom : (Fin n → Fin d) → Prop} {lab : ℕ → (Fin n → Fin d) → Fin r}

/-- **The identities of a list of definitions at an index hold for every family agreeing below its end.** -/
theorem DenotesAt.congr_lt {base : ℕ} {l : FoldDefs r} {rel rel' : ℕ → (Fin n → Fin d) → Prop}
    (H : DenotesAt dom lab base l rel) (hagree : ∀ k < base + l.length, rel' k = rel k) :
    DenotesAt dom lab base l rel' := by
  refine ⟨H.refs, H.fibreEarlier, fun i h hn z => ?_, fun i h ref href z => ?_⟩
  · rw [hagree (base + i) (by omega), H.union i h hn z]
    refine and_congr_right fun _ => exists_congr fun pc => and_congr_right fun hpc => ?_
    refine forall₂_congr fun j hj => ?_
    rw [hagree j (by have := (H.refs i h pc hpc).2 j hj; omega)]
  · have hlt := H.fibreEarlier i h ref href
    rw [hagree (base + i) (by omega), hagree ref.1 (by omega)]
    exact H.fibre i h ref href z

/-- **Every relation of denoting definitions lies in the domain.** -/
theorem Denotes.sub_dom {defs : FoldDefs r} {rel : ℕ → (Fin n → Fin d) → Prop} (H : Denotes dom lab defs rel) :
    ∀ i < defs.length, ∀ z, rel i z → dom z := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      intro hi z hz
      rcases hdf : defs[i].2 with _ | ref
      · exact ((H.union i hi hdf z).mp hz).1
      · have hmem : ref ∈ defs[i].2 := by rw [hdf]; rfl
        have hlt := H.fibreEarlier i hi ref hmem
        exact ih ref.1 hlt (lt_trans hlt hi) z ((H.fibre i hi ref hmem z).mp hz).1

end Congr

/-! ## The programs of the list -/

section Programs

variable {Context : Type} (bits : BitEncoding Context) (r : ℕ) {E : Type} (eE : BitEncoding E)

/-- **The programs of the list of the fold over the discs** (Lemma 14.36): the environment at a context; the first
part of the list, `Inv` and the sets of the values of the maps on it; the sets of the reached classes and the sets of
the discs with their direction classes, each at the index after the earlier parts; the index of the set of the root
at the base point. -/
structure PlusDiscFoldPrograms where
  envProgram : Program Context E bits eE
  labP : Program E (FoldDefs r) eE (foldDefsBits r)
  clsP : Program (E × ℕ) (FoldDefs r) (prodBitEncoding eE NB) (foldDefsBits r)
  discP : Program (E × ℕ) (FoldDefs r) (prodBitEncoding eE NB) (foldDefsBits r)
  rootIdxP : Program E ℕ eE NB

variable {bits r eE}

namespace PlusDiscFoldPrograms

variable (P : PlusDiscFoldPrograms bits r eE)

/-- **The first part of the list at a context**: `Inv` and the sets of the values of the maps on it. -/
def segLab (x : Context) : FoldDefs r := P.labP.run (P.envProgram.run x)

/-- **The second part of the list at a context**: the sets of the classes reached by the strings, after the first
part. -/
def segCls (x : Context) : FoldDefs r := P.clsP.run (P.envProgram.run x, (P.segLab x).length)

/-- **The third part of the list at a context**: the sets of the discs at their stations with their direction
classes, after the first two parts. -/
def segDisc (x : Context) : FoldDefs r :=
  P.discP.run (P.envProgram.run x, (P.segLab x).length + (P.segCls x).length)

/-- **The index of the set of the root at the base point** at a context. -/
def rootIdx (x : Context) : ℕ := P.rootIdxP.run (P.envProgram.run x)

/-- **The list before the root** at a context: the three parts. -/
def beforeRoot (x : Context) : FoldDefs r := P.segLab x ++ (P.segCls x ++ P.segDisc x)

/-- **The last member of the list**: the union with the one piece naming the member `j`. -/
def rootDef (j : ℕ) : FoldDefs r := [([([], [j])], none)]

/-- **The list of the fold** at a context: the three parts, then the set of the root at the base point. -/
def defsList (x : Context) : FoldDefs r := P.beforeRoot x ++ rootDef (P.rootIdx x)

theorem length_beforeRoot (x : Context) :
    (P.beforeRoot x).length = (P.segLab x).length + (P.segCls x).length + (P.segDisc x).length := by
  simp only [beforeRoot, List.length_append]
  omega

theorem length_defsList (x : Context) : (P.defsList x).length = (P.beforeRoot x).length + 1 := by
  simp [defsList, rootDef]

/-- The program of the set of the root at the base point, at an environment. -/
def rootP : Program E (FoldDefs r) eE (foldDefsBits r) :=
  singleProgram ((singleProgram ((constant _ (listBitEncoding NB) []).fanout (singleProgram P.rootIdxP))).fanout
    (constant _ (optionBitEncoding (fibreRefBits r)) none))

theorem rootP_run (e : E) : P.rootP.run e = rootDef (P.rootIdxP.run e) := by
  simp only [rootP, singleProgram_run, Program.fanout_run, constant_run, rootDef]

/-- The program of the first two parts with their lengths. -/
def clsAtP : Program E (FoldDefs r) eE (foldDefsBits r) :=
  P.clsP.comp ((Program.identity eE).fanout ((lengthFramedList _).comp P.labP))

/-- **The program of the list of the fold** (Lemma 14.36): the three parts at their indices and the set of the root
at the base point, read off the environment of the context. -/
def defsProgram : Program Context (FoldDefs r) bits (foldDefsBits r) :=
  (appP P.labP (appP P.clsAtP (appP (P.discP.comp ((Program.identity eE).fanout
    (addP ((lengthFramedList _).comp P.labP) ((lengthFramedList _).comp P.clsAtP)))) P.rootP))).comp P.envProgram

theorem defsProgram_run (x : Context) : P.defsProgram.run x = P.defsList x := by
  simp only [defsProgram, clsAtP, Program.comp_run, appP_run, Program.fanout_run, Program.identity_run, addP_run,
    lengthFramedList_run, rootP_run, defsList, beforeRoot, segDisc, segCls, segLab, rootIdx, List.append_assoc]

end PlusDiscFoldPrograms

end Programs

/-! ## The facts of the list and the fold -/

section Fold

variable {Context : Type} {bits : BitEncoding Context} {d r : ℕ} {E : Type} {eE : BitEncoding E}
  (op : Fin d → Fin d → Fin d → Fin d) {arity : Context → ℕ}
  (P : PlusDiscFoldPrograms bits r eE)
  (dom : (x : Context) → (Fin (arity x) → Fin d) → Prop)
  (lab : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r)
  (query : Program ((Context × ℕ) × List (Fin d)) (Fin r)
    (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding d))) (finBitEncoding r))
  (frameP : Program Context (RecordFrameCode d) bits (recordFrameCodeBits d))
  (rel : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Prop)
  (support : (x : Context) → (Fin (arity x) → Fin d) → Prop)

/-- **The facts of the list of the fold over the discs** (Lemma 14.36): `Inv` has a witness set and is preserved; the
query reads the maps on it; the three parts denote the family `rel` at their indices; their unions are preserved and
their fibres are taken of label congruences; the set of the root at the base point is listed before the root and is
the support. -/
structure PlusDiscFoldFacts : Prop where
  domFor : ∀ x, RecordFrameFor (dom x) (frameP.run x)
  domClosed : ∀ x, PreservesRelation op (dom x)
  read : ∀ x i a, dom x a → query.run ((x, i), List.ofFn a) = lab x i a
  denLab : ∀ x, DenotesAt (dom x) (lab x) 0 (P.segLab x) (rel x)
  denCls : ∀ x, DenotesAt (dom x) (lab x) (P.segLab x).length (P.segCls x) (rel x)
  denDisc : ∀ x, DenotesAt (dom x) (lab x) ((P.segLab x).length + (P.segCls x).length) (P.segDisc x) (rel x)
  closedLab : ∀ x i (h : i < (P.segLab x).length), (P.segLab x)[i].2 = none → PreservesRelation op (rel x i)
  closedCls : ∀ x i (h : i < (P.segCls x).length), (P.segCls x)[i].2 = none →
    PreservesRelation op (rel x ((P.segLab x).length + i))
  closedDisc : ∀ x i (h : i < (P.segDisc x).length), (P.segDisc x)[i].2 = none →
    PreservesRelation op (rel x ((P.segLab x).length + (P.segCls x).length + i))
  congLab : ∀ x i (h : i < (P.segLab x).length), ∀ ref ∈ (P.segLab x)[i].2,
    LabelCongruence op (rel x ref.1) (lab x ref.2.1)
  congCls : ∀ x i (h : i < (P.segCls x).length), ∀ ref ∈ (P.segCls x)[i].2,
    LabelCongruence op (rel x ref.1) (lab x ref.2.1)
  congDisc : ∀ x i (h : i < (P.segDisc x).length), ∀ ref ∈ (P.segDisc x)[i].2,
    LabelCongruence op (rel x ref.1) (lab x ref.2.1)
  root_lt : ∀ x, P.rootIdx x < (P.beforeRoot x).length
  last : ∀ x z, support x z ↔ rel x (P.rootIdx x) z

variable {op P dom lab query frameP rel support}

namespace PlusDiscFoldFacts

variable (H : PlusDiscFoldFacts op P dom lab query frameP rel support)

variable (P dom rel) in
/-- **The family of the whole list**: `rel` before the root, and at the root the set of the root at the base point
on `Inv`. -/
def relAll (x : Context) (i : ℕ) (z : Fin (arity x) → Fin d) : Prop :=
  if i < (P.beforeRoot x).length then rel x i z else dom x z ∧ rel x (P.rootIdx x) z

include H in
theorem denotesAt_pre (x : Context) : DenotesAt (dom x) (lab x) 0 (P.beforeRoot x) (rel x) :=
  DenotesAt.append (H.denLab x) (by rw [Nat.zero_add]; exact DenotesAt.append (H.denCls x) (H.denDisc x))

variable (P dom rel) in
theorem relAll_lt (x : Context) {i : ℕ} (hi : i < (P.beforeRoot x).length) : relAll P dom rel x i = rel x i := by
  funext z
  simp only [relAll, hi, ite_true]

variable (P dom rel) in
theorem relAll_root (x : Context) :
    relAll P dom rel x (P.beforeRoot x).length = fun z => dom x z ∧ rel x (P.rootIdx x) z := by
  funext z
  simp only [relAll, lt_irrefl, ite_false]

include H in
/-- **The whole list denotes the family `relAll`.** -/
theorem denotesAt_all (x : Context) :
    DenotesAt (dom x) (lab x) 0 (P.defsList x) (relAll P dom rel x) := by
  have hroot := H.root_lt x
  refine DenotesAt.append (DenotesAt.congr_lt (H.denotesAt_pre x) fun k hk => relAll_lt P dom rel x (by omega)) ?_
  rw [Nat.zero_add]
  refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h _ z => ?_, fun i h ref href => ?_⟩
  · have hi : i = 0 := by simpa [PlusDiscFoldPrograms.rootDef] using h
    subst hi
    simp only [PlusDiscFoldPrograms.rootDef, List.getElem_cons_zero, List.mem_singleton] at hpc
    subst hpc
    refine ⟨rfl, fun j hj => ?_⟩
    simp only [List.mem_singleton] at hj
    omega
  · have hi : i = 0 := by simpa [PlusDiscFoldPrograms.rootDef] using h
    subst hi
    simp [PlusDiscFoldPrograms.rootDef] at href
  · have hi : i = 0 := by simpa [PlusDiscFoldPrograms.rootDef] using h
    subst hi
    rw [Nat.add_zero, relAll_root P dom rel x]
    simp only [PlusDiscFoldPrograms.rootDef, List.getElem_cons_zero, List.mem_singleton, forall_eq,
      exists_eq_left, relAll_lt P dom rel x hroot]
  · have hi : i = 0 := by simpa [PlusDiscFoldPrograms.rootDef] using h
    subst hi
    simp [PlusDiscFoldPrograms.rootDef] at href

include H in
/-- **The relations of the list before the root lie in `Inv`.** -/
theorem rel_sub_dom (x : Context) : ∀ i < (P.beforeRoot x).length, ∀ z, rel x i z → dom x z :=
  Denotes.sub_dom (denotes_of_denotesAt (H.denotesAt_pre x))

include H in
theorem closed_pre (x : Context) : ∀ i (h : i < (P.beforeRoot x).length), (P.beforeRoot x)[i].2 = none →
    PreservesRelation op (rel x i) :=
  forall_getElem_append₃ (Q := fun (i : ℕ) (df : FoldDef r) => df.2 = none → PreservesRelation op (rel x i)) (H.closedLab x)
    (H.closedCls x) (H.closedDisc x)

include H in
theorem cong_pre (x : Context) : ∀ i (h : i < (P.beforeRoot x).length), ∀ ref ∈ (P.beforeRoot x)[i].2,
    LabelCongruence op (rel x ref.1) (lab x ref.2.1) :=
  forall_getElem_append₃ (Q := fun (_ : ℕ) (df : FoldDef r) => ∀ ref ∈ df.2, LabelCongruence op (rel x ref.1) (lab x ref.2.1))
    (H.congLab x) (H.congCls x) (H.congDisc x)

include H in
/-- **The hypotheses of the fold of the list before the root.** -/
theorem foldHyps_pre (x : Context) :
    FoldHyps op (dom x) (fun _ _ => False) (lab x) query x (frameP.run x) [] (P.beforeRoot x) := by
  have hD := denotes_of_denotesAt (H.denotesAt_pre x)
  exact foldHyps_of_denote (H.domFor x) (H.domClosed x) hD (H.closed_pre x) (H.cong_pre x)
    (fun i hi ref href a ha => H.read x ref.2.1 a
      (H.rel_sub_dom x ref.1 (lt_trans (hD.fibreEarlier i hi ref href) hi) _ ha))

include H in
/-- **Every relation of the list before the root is preserved.** -/
theorem preserved_pre (malTsev : IsMalTsev op) (x : Context) :
    ∀ i < (P.beforeRoot x).length, PreservesRelation op (rel x i) := by
  intro i hi
  have h := (H.foldHyps_pre x).closed_all malTsev i hi
  rwa [foldRel_eq_of_denote (denotes_of_denotesAt (H.denotesAt_pre x)) i hi] at h

include H in
/-- **The hypotheses of the fold of the whole list.** -/
theorem foldHyps_all (malTsev : IsMalTsev op) (x : Context) :
    FoldHyps op (dom x) (fun _ _ => False) (lab x) query x (frameP.run x) [] (P.defsList x) := by
  have hD := denotes_of_denotesAt (H.denotesAt_all x)
  have hroot := H.root_lt x
  have hlen := P.length_defsList x
  have split : ∀ i (h : i < (P.defsList x).length), (∃ h₁ : i < (P.beforeRoot x).length, (P.defsList x)[i] = (P.beforeRoot x)[i]) ∨
      (i = (P.beforeRoot x).length ∧ (P.defsList x)[i] = ([([], [P.rootIdx x])], none)) := by
    intro i h
    by_cases hi : i < (P.beforeRoot x).length
    · exact Or.inl ⟨hi, List.getElem_append_left hi⟩
    · have he : i = (P.beforeRoot x).length := by omega
      refine Or.inr ⟨he, ?_⟩
      simp only [PlusDiscFoldPrograms.defsList]
      rw [List.getElem_append_right (by omega)]
      simp [PlusDiscFoldPrograms.rootDef]
  refine foldHyps_of_denote (H.domFor x) (H.domClosed x) hD (fun i h hn => ?_) (fun i h ref href => ?_)
    (fun i h ref href a ha => ?_)
  · rcases split i h with ⟨h₁, e⟩ | ⟨he, _⟩
    · rw [relAll_lt P dom rel x h₁]
      rw [e] at hn
      exact H.closed_pre x i h₁ hn
    · subst he
      rw [relAll_root P dom rel x]
      exact PreservesRelation.inter (H.domClosed x) (H.preserved_pre malTsev x _ hroot)
  · rcases split i h with ⟨h₁, e⟩ | ⟨he, e⟩
    · rw [e] at href
      have hlt := (denotes_of_denotesAt (H.denotesAt_pre x)).fibreEarlier i h₁ ref href
      rw [relAll_lt P dom rel x (lt_trans hlt h₁)]
      exact H.cong_pre x i h₁ ref href
    · rw [e] at href
      simp at href
  · have hlt := hD.fibreEarlier i h ref href
    rcases split i h with ⟨h₁, _⟩ | ⟨he, e⟩
    · rw [relAll_lt P dom rel x (by omega)] at ha
      exact H.read x ref.2.1 a (H.rel_sub_dom x ref.1 (by omega) _ ha)
    · rw [e] at href
      simp at href

end PlusDiscFoldFacts

namespace PlusDiscFoldPrograms

variable (H : PlusDiscFoldFacts op P dom lab query frameP rel support)

/-- **The support as a fold over the discs** (Lemma 14.36, with Lemma 12.9): the domain `Inv`, no base relation, the
maps on it with their query, the frame of `Inv`, and the list of the fold, whose last member is the set of the root at
the base point. -/
def supportFold (malTsev : IsMalTsev op) : SupportFoldProgram bits d r op arity support where
  dom := dom
  base := fun _ _ _ => False
  lab := lab
  query := query
  frames := frameP.fanout (constant bits _ [])
  defs := P.defsProgram
  hyps := fun x => by
    simp only [Program.fanout_run, constant_run]
    rw [P.defsProgram_run x]
    exact H.foldHyps_all malTsev x
  nonempty := fun x => by
    rw [P.defsProgram_run x]
    intro h
    have := congrArg List.length h
    rw [P.length_defsList x, List.length_nil] at this
    omega
  last := fun x z => by
    have hD := denotes_of_denotesAt (H.denotesAt_all x)
    have hroot := H.root_lt x
    rw [P.defsProgram_run x, P.length_defsList x, Nat.add_sub_cancel,
      foldRel_eq_of_denote hD _ (by rw [P.length_defsList x]; omega), PlusDiscFoldFacts.relAll_root P dom rel x,
      H.last x z]
    exact ⟨fun h => ⟨H.rel_sub_dom x _ hroot z h, h⟩, fun h => h.2⟩

/-- **The witness of the support from the fold over the discs** (Lemma 14.36, with Lemma 12.9): the witness program
of the fold prints, at every context, the markers of the arity and rows of that length forming a frame of the
support. -/
theorem supportFold_witness [NeZero r] (malTsev : IsMalTsev op) (fallback : Fin d) (x : Context) :
    (((P.supportFold H malTsev).witnessProgram fallback).run x).1.length = arity x ∧
      (∀ row ∈ (((P.supportFold H malTsev).witnessProgram fallback).run x).2, row.length = arity x) ∧
        MalTsevFrame (support x)
          (fun z => List.ofFn z ∈ (((P.supportFold H malTsev).witnessProgram fallback).run x).2) :=
  (P.supportFold H malTsev).witnessProgram_for fallback malTsev x

end PlusDiscFoldPrograms

end Fold

end SymPlGH.Paper.Section14Record
