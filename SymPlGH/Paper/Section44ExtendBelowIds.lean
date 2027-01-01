module

public import SymPlGH.Paper.Section44ExtendDefs
public import SymPlGH.Paper.Section44WithinBoundsVB1

/-!
# The slots named by the required identities and requests of a certificate (Theorem 44.4)

Every slot token `(0, k, _)` of an identity that validity asks for (`reqIdsAll`) and of a request of the completed
grading part (`reqTable`) names a slot below the number of the matrices, on a certificate within rule (VB1): the
slots of the tables, of the layout and of the grading part are below it, as are the encoding slots of the sorts after
the palette (`hpal`) and, without bridges, the slots of the blocks of the decoded span after each column and after
the decoding slot (`BlockSlotsBelow`).

* `TokBelow N ts`: every slot token of `ts` names a slot below `N`.
* `BlockSlotsBelow s lay`: the slots of the blocks of the decoded span lie below the number of the matrices.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-! ### Slot tokens below a bound -/

/-- **Every slot token of `ts` names a slot below `N`.** -/
def TokBelow (N : ℕ) (ts : List MTok) : Prop := ∀ t ∈ ts, t.1 = 0 → t.2.1 < N

section Tok

variable {N : ℕ}

@[simp] theorem tb_nil : TokBelow N [] := fun _ h => absurd h List.not_mem_nil

@[simp] theorem tb_append {a b : List MTok} : TokBelow N (a ++ b) ↔ TokBelow N a ∧ TokBelow N b := by
  simp only [TokBelow, List.mem_append]
  exact ⟨fun h => ⟨fun t ht => h t (Or.inl ht), fun t ht => h t (Or.inr ht)⟩,
    fun h t ht => ht.elim (h.1 t) (h.2 t)⟩

@[simp] theorem tb_cons {t : MTok} {l : List MTok} : TokBelow N (t :: l) ↔ (t.1 = 0 → t.2.1 < N) ∧ TokBelow N l := by
  simp only [TokBelow, List.mem_cons, forall_eq_or_imp]

theorem tokSlots_iff {ts : List MTok} : (∀ k ∈ tokSlots ts, k < N) ↔ TokBelow N ts := by
  simp only [tokSlots, List.mem_filterMap, TokBelow]
  constructor
  · intro h t ht h0
    exact h _ ⟨t, ht, by simp [h0]⟩
  · rintro h k ⟨t, ht, hk⟩
    by_cases h0 : t.1 = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hk
      exact hk ▸ h t ht h0
    · simp [h0] at hk

@[simp] theorem tb_flatMap {α : Type} {l : List α} {f : α → List MTok} :
    TokBelow N (l.flatMap f) ↔ ∀ x ∈ l, TokBelow N (f x) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

@[simp] theorem tb_sumTerms {l : List (List MTok)} : TokBelow N (sumTerms l) ↔ ∀ x ∈ l, TokBelow N x := by
  cases l with
  | nil => simp [sumTerms]
  | cons a l => simp [sumTerms]

end Tok

/-! ### Entries of lists -/

theorem listGetD_mem_or {α : Type} : ∀ (l : List α) (n : ℕ) (d : α), l.getD n d ∈ l ∨ l.getD n d = d
  | [], _, _ => Or.inr rfl
  | _ :: _, 0, _ => Or.inl (by simp)
  | a :: l, n + 1, d => by
    rcases listGetD_mem_or l n d with h | h
    · exact Or.inl (by simp only [List.getD_cons_succ]; exact List.mem_cons_of_mem a h)
    · exact Or.inr (by simpa only [List.getD_cons_succ] using h)

theorem listGetD_lt {N : ℕ} {l : List ℕ} (h : ∀ k ∈ l, k < N) (hN : 0 < N) (i : ℕ) : l.getD i 0 < N := by
  rcases listGetD_mem_or l i 0 with h1 | h1
  · exact h _ h1
  · rw [h1]; exact hN

theorem listGetD2_lt {N : ℕ} {L : List (List ℕ)} (h : ∀ r ∈ L, ∀ k ∈ r, k < N) (hN : 0 < N) (c i : ℕ) :
    (L.getD c []).getD i 0 < N := by
  rcases listGetD_mem_or L c [] with h1 | h1
  · exact listGetD_lt (h _ h1) hN i
  · rw [h1]; simpa using hN

theorem listGetD_rows {N : ℕ} {L : List (List ℕ)} (h : ∀ r ∈ L, ∀ k ∈ r, k < N) (c : ℕ) :
    ∀ k ∈ L.getD c [], k < N := by
  rcases listGetD_mem_or L c [] with h1 | h1
  · exact h _ h1
  · rw [h1]; simp

/-! ### The letter table -/

/-- **The slots of a letter table lie below `N`**: its actions and its unit columns. -/
structure LTabBelow (N : ℕ) (V : LTab) : Prop where
  pos : 0 < N
  aL : ∀ c i, V.aL c i < N
  aR : ∀ c i, V.aR c i < N
  eCol : ∀ i, V.eCol i < N

section LTab

variable {N : ℕ} {V : LTab} (hV : LTabBelow N V)
include hV

theorem tb_projJ (c d : ℕ) : TokBelow N (V.projJ c d) := by
  simp [LTab.projJ, hV.aL, hV.aR]

theorem tb_fPT_fold : ∀ (l : List ℕ) (x : List MTok × ℕ × ℕ × ℕ),
    l.foldr V.fPStep none = some x → TokBelow N x.1
  | [], x, h => by simp at h
  | a :: l, x, h => by
    simp only [List.foldr_cons, LTab.fPStep, Option.some.injEq] at h
    subst h
    rcases hf : l.foldr V.fPStep none with _ | st
    · simp [LTab.fPNew]
    · simp only [Option.elim, LTab.fPCons, tb_append, tb_cons]
      exact ⟨⟨⟨tb_projJ hV _ _, by simp⟩, tb_fPT_fold l st hf⟩, by simp⟩

theorem tb_fPT (l : List ℕ) : TokBelow N (V.fPT l) := by
  unfold LTab.fPT
  rcases hf : l.foldr V.fPStep none with _ | st
  · simp
  · exact tb_fPT_fold hV l st hf

theorem tb_tid (X : List ℕ) : TokBelow N (V.tid X).2.2 := tb_fPT hV X

theorem tb_tassoc (X Y Z : List ℕ) : TokBelow N (V.tassoc X Y Z).2.2 := tb_fPT hV _

theorem tb_lactT (X : List ℕ) (i : ℕ) : TokBelow N (V.lactT X i) := by
  simp [LTab.lactT, hV.aL]

theorem tb_ractT (X : List ℕ) (i : ℕ) : TokBelow N (V.ractT X i) := by
  simp [LTab.ractT, hV.aR]

theorem tb_tlam (X : List ℕ) : TokBelow N (V.tlam X).2.2 := by
  simp [LTab.tlam, hV.eCol, tb_lactT hV, tb_fPT hV]

theorem tb_trho (X : List ℕ) : TokBelow N (V.trho X).2.2 := by
  simp [LTab.trho, hV.eCol, tb_ractT hV, tb_fPT hV]

@[simp] theorem tb_ttens {f g : TM} : TokBelow N (V.ttens f g).2.2 ↔ TokBelow N f.2.2 ∧ TokBelow N g.2.2 := by
  simp [LTab.ttens, tb_fPT hV]

theorem tb_twl {X : List ℕ} {g : TM} : TokBelow N (V.twl X g).2.2 ↔ TokBelow N g.2.2 := by
  simp [LTab.twl, tb_ttens hV, tb_tid hV]

theorem tb_twr {f : TM} {Y : List ℕ} : TokBelow N (V.twr f Y).2.2 ↔ TokBelow N f.2.2 := by
  simp [LTab.twr, tb_ttens hV, tb_tid hV]

end LTab

section TM

variable {N : ℕ}

@[simp] theorem tb_tcomp {f g : TM} : TokBelow N (tcomp f g).2.2 ↔ TokBelow N f.2.2 ∧ TokBelow N g.2.2 := by
  simp [tcomp]; tauto

@[simp] theorem tb_tadj {f : TM} : TokBelow N (tadj f).2.2 ↔ TokBelow N f.2.2 := by
  simp [tadj]

@[simp] theorem tb_tsmul {k : ℕ} {f : TM} : TokBelow N (tsmul k f).2.2 ↔ k < N ∧ TokBelow N f.2.2 := by
  simp [tsmul]

@[simp] theorem tb_tslot {X Y : List ℕ} {k : ℕ} : TokBelow N (LTab.tslot X Y k).2.2 ↔ k < N := by
  simp [LTab.tslot]

end TM

/-! ### The entries of a grading part -/

theorem listGetD_prop {α : Type} {P : α → Prop} {l : List α} (h : ∀ x ∈ l, P x) {d : α} (hd : P d) (n : ℕ) :
    P (l.getD n d) := by
  rcases listGetD_mem_or l n d with h1 | h1
  · exact h _ h1
  · rw [h1]; exact hd

/-- Every token list of a list of forms names slots below `N`. -/
def TMsBelow (N : ℕ) (l : List TM) : Prop := ∀ t ∈ l, TokBelow N t.2.2

/-- Every identity of a list names slots below `N`. -/
def IdsBelow (N : ℕ) (l : List (List MTok × List MTok)) : Prop := ∀ e ∈ l, TokBelow N e.1 ∧ TokBelow N e.2

/-- The slots of a grading letter. -/
def LetBelow (N : ℕ) (ℓ : GLetC) : Prop := ℓ.2.2.1.1 < N ∧ ℓ.2.2.1.2.1 < N ∧ ℓ.2.2.1.2.2 < N ∧ ℓ.2.2.2 < N

/-- The slots of the summands of a presentation. -/
def SumsBelow (N : ℕ) (l : List SumC) : Prop := ∀ x ∈ l, x.2 < N

/-- The slots of a rule entry. -/
def RulBelow (N : ℕ) (r : RulC) : Prop := SumsBelow N r.2.1.2 ∧ r.2.2.1 < N ∧ r.2.2.2.1 < N ∧ r.2.2.2.2 < N

/-- The slots of an answer entry. -/
def AnsBelow (N : ℕ) (a : AnsC) : Prop :=
  SumsBelow N a.2.2.1.2 ∧ a.2.2.2.1 < N ∧ a.2.2.2.2.1 < N ∧ a.2.2.2.2.2 < N

/-- **The slots of the entries of a grading part lie below `N`.** -/
structure GBelow (N : ℕ) (g : GPart) : Prop where
  pos : 0 < N
  lets : ∀ ℓ ∈ g.lets, LetBelow N ℓ
  wraps : ∀ w ∈ g.wraps, SumsBelow N w.2.2
  rules : ∀ r ∈ g.rules, RulBelow N r
  ans : ∀ a ∈ g.ans, AnsBelow N a
  brg : ∀ b ∈ g.brg, b.1 < N ∧ b.2.2.2 < N

section Entries

variable {N : ℕ}

@[simp] theorem tms_nil : TMsBelow N [] := by simp [TMsBelow]

@[simp] theorem tms_append {a b : List TM} : TMsBelow N (a ++ b) ↔ TMsBelow N a ∧ TMsBelow N b := by
  simp only [TMsBelow, List.mem_append]
  exact ⟨fun h => ⟨fun t ht => h t (Or.inl ht), fun t ht => h t (Or.inr ht)⟩,
    fun h t ht => ht.elim (h.1 t) (h.2 t)⟩

@[simp] theorem tms_cons {t : TM} {l : List TM} : TMsBelow N (t :: l) ↔ TokBelow N t.2.2 ∧ TMsBelow N l := by
  simp [TMsBelow]

@[simp] theorem tms_map {α : Type} {l : List α} {f : α → TM} : TMsBelow N (l.map f) ↔ ∀ x ∈ l, TokBelow N (f x).2.2 := by
  simp [TMsBelow]

@[simp] theorem tms_flatMap {α : Type} {l : List α} {f : α → List TM} :
    TMsBelow N (l.flatMap f) ↔ ∀ x ∈ l, TMsBelow N (f x) := by
  simp only [TMsBelow, List.mem_flatMap]
  exact ⟨fun h x hx t ht => h t ⟨x, hx, ht⟩, fun h t ⟨x, hx, ht⟩ => h x hx t ht⟩

@[simp] theorem ids_nil : IdsBelow N [] := by simp [IdsBelow]

@[simp] theorem ids_append {a b : List (List MTok × List MTok)} : IdsBelow N (a ++ b) ↔ IdsBelow N a ∧ IdsBelow N b := by
  simp only [IdsBelow, List.mem_append]
  exact ⟨fun h => ⟨fun t ht => h t (Or.inl ht), fun t ht => h t (Or.inr ht)⟩,
    fun h t ht => ht.elim (h.1 t) (h.2 t)⟩

@[simp] theorem ids_cons {e : List MTok × List MTok} {l : List (List MTok × List MTok)} :
    IdsBelow N (e :: l) ↔ (TokBelow N e.1 ∧ TokBelow N e.2) ∧ IdsBelow N l := by
  simp [IdsBelow]

@[simp] theorem ids_map {α : Type} {l : List α} {f : α → List MTok × List MTok} :
    IdsBelow N (l.map f) ↔ ∀ x ∈ l, TokBelow N (f x).1 ∧ TokBelow N (f x).2 := by
  simp [IdsBelow]

@[simp] theorem ids_flatMap {α : Type} {l : List α} {f : α → List (List MTok × List MTok)} :
    IdsBelow N (l.flatMap f) ↔ ∀ x ∈ l, IdsBelow N (f x) := by
  simp only [IdsBelow, List.mem_flatMap]
  exact ⟨fun h x hx t ht => h t ⟨x, hx, ht⟩, fun h t ⟨x, hx, ht⟩ => h x hx t ht⟩

theorem letBelow_default (hN : 0 < N) : LetBelow N (default : GLetC) := ⟨hN, hN, hN, hN⟩

theorem rulBelow_default (hN : 0 < N) : RulBelow N (default : RulC) := ⟨fun x hx => absurd (show x ∈ ([] : List SumC) from hx) List.not_mem_nil, hN, hN, hN⟩

theorem ansBelow_default (hN : 0 < N) : AnsBelow N (default : AnsC) := ⟨fun x hx => absurd (show x ∈ ([] : List SumC) from hx) List.not_mem_nil, hN, hN, hN⟩

end Entries

/-! ### The identities and memberships of a grading part -/

/-- The slots of the two nested cups of a strand. -/
def StrandBelow (N : ℕ) (S : StrandC) : Prop := TokBelow N S.2.2.1.2.2 ∧ TokBelow N S.2.2.2.2.2

attribute [local simp] tb_tid tb_tassoc tb_tlam tb_trho tb_ttens tb_twl tb_twr tb_fPT tb_projJ

section Checks

variable {N : ℕ} {V : LTab} (hV : LTabBelow N V)
include hV

omit hV in
theorem tms_presJs {X : List ℕ} {ss : List SumC} (h : SumsBelow N ss) : TMsBelow N (presJs X ss) := by
  simp only [presJs, tms_map]
  intro x hx; simpa using h x hx

omit hV in
theorem tms_blockMems {js : List TM} (h : TMsBelow N js) : TMsBelow N (blockMems js) := by
  simp only [blockMems, tms_flatMap, tms_map]
  intro j hj k hk; simp [h j hj, h k hk]

omit hV in
theorem tms_memsOf {LA LB : List TM} {f : TM} (hA : TMsBelow N LA) (hB : TMsBelow N LB) (hf : TokBelow N f.2.2) :
    TMsBelow N (memsOf LA LB f) := by
  simp only [memsOf, memOf, tms_flatMap, tms_map]
  intro a ha b hb; simp [hA a ha, hB b hb, hf]

theorem tms_pairsT {LA LB : List TM} (hA : TMsBelow N LA) (hB : TMsBelow N LB) : TMsBelow N (pairsT V LA LB) := by
  simp only [pairsT, tms_flatMap, tms_map]
  intro a ha b hb; simp [hV, hA a ha, hB b hb]

theorem ids_sumId {X : List ℕ} {js : List TM} (h : TMsBelow N js) :
    TokBelow N (sumId V X js).1 ∧ TokBelow N (sumId V X js).2 := by
  simp only [sumId, tb_sumTerms, List.mem_map]
  refine ⟨?_, tb_tid hV X⟩
  rintro _ ⟨j, hj, rfl⟩; simp [h j hj]

section Letter

variable {ℓ : GLetC} (hl : LetBelow N ℓ) {W : List WrapC} (hW : ∀ w ∈ W, SumsBelow N w.2.2)
include hl

omit hV in
theorem tb_cupT : TokBelow N (cupT ℓ).2.2 := by simp [cupT, hl.1]

omit hV in
theorem tb_cupRT : TokBelow N (cupRT ℓ).2.2 := by simp [cupRT, hl.2.2.2]

omit hl in
theorem tb_fmT {f : TM} : TokBelow N (fmT V ℓ f).2.2 ↔ TokBelow N f.2.2 := by simp [fmT, hV]

theorem tb_kapT (X Y : List ℕ) : TokBelow N (kapT V ℓ X Y).2.2 := by simp [kapT, hV, tb_cupT hl]

theorem tb_muT (A B : List ℕ) : TokBelow N (muT V ℓ A B).2.2 := by simp [muT, hV, tb_kapT hV hl]

theorem tb_rhoT (A : List ℕ) : TokBelow N (rhoT V ℓ A).2.2 := by
  simp [rhoT, hV, tb_muT hV hl, tb_fmT hV]

theorem tb_ellT (A : List ℕ) : TokBelow N (ellT V ℓ A).2.2 := by
  simp [ellT, hV, tb_muT hV hl, tb_fmT hV]

include hW

omit hV hl in
theorem tms_jW (li a : ℕ) : TMsBelow N (jW ℓ W li a) := by
  unfold jW findWrap
  have key : ∀ o : Option WrapC, (∀ w, o = some w → w ∈ W) →
      TMsBelow N (o.elim [(wrapL ℓ [a], [a], [])] fun w => presJs (wrapL ℓ [a]) w.2.2) := by
    rintro (_ | w) h
    · simp
    · exact tms_presJs (hW w (h w rfl))
  exact key _ (fun w hw => List.mem_of_find?_eq_some hw)

theorem tms_wpj (li : ℕ) (X : List ℕ) : TMsBelow N (wpj V ℓ W li X) := by
  have key : ∀ (X : List ℕ) (p : List TM × List ℕ), X.foldr (wpStep V ℓ W li) none = some p → TMsBelow N p.1 := by
    intro X
    induction X with
    | nil => intro p h; simp at h
    | cons a X ih =>
      intro p h
      simp only [List.foldr_cons, wpStep, Option.some.injEq] at h
      subst h
      rcases hf : X.foldr (wpStep V ℓ W li) none with _ | q
      · simpa using tms_jW hW li a
      · simp only [Option.elim, tms_flatMap, tms_map]
        intro t ht t' ht'
        simp [hV, tb_muT hV hl, tms_jW hW li a t ht, ih q hf t' ht']
  unfold wpj
  rcases hf : X.foldr (wpStep V ℓ W li) none with _ | q
  · simpa using tms_jW hW li 0
  · exact key X q hf

end Letter

theorem ids_letIds {ℓ : GLetC} (hl : LetBelow N ℓ) : IdsBelow N (letIds V ℓ) := by
  simp [letIds, invId, teq, hV, tb_cupT hl, tb_cupRT hl, hl.2.1, hl.2.2.1]

theorem ids_wrapIds {ℓ : GLetC} {w : WrapC} (hw : SumsBelow N w.2.2) : IdsBelow N (wrapIds V ℓ w) := by
  simp only [wrapIds, ids_cons, ids_nil, and_true]
  exact ids_sumId hV (tms_presJs hw)

theorem tms_letMems {ℓ : GLetC} (hl : LetBelow N ℓ) {W : List WrapC} (hW : ∀ w ∈ W, SumsBelow N w.2.2) (li : ℕ)
    (objs : List ℕ) {gens : List (List ℕ × List ℕ × ℕ)} (hg : ∀ e ∈ gens, e.2.2 < N) :
    TMsBelow N (letMems V ℓ W li objs gens) := by
  have hj := tms_jW hW li (ℓ := ℓ)
  simp only [letMems, tms_append, tms_flatMap]
  repeat' apply And.intro
  all_goals first
    | exact tms_memsOf (tms_pairsT hV (hj 0) (hj 0)) (hj 0) (tb_rhoT hV hl _)
    | exact tms_memsOf (tms_pairsT hV (hj 0) (hj 0)) (hj 0) (tb_ellT hV hl _)
    | exact tms_memsOf (by simp [hV]) (hj 0) (by simp [hV, tb_cupRT hl])
    | (intro a _
       exact ⟨tms_memsOf (tms_pairsT hV (hj a) (hj 0)) (hj a) (tb_rhoT hV hl _),
         tms_memsOf (tms_pairsT hV (hj 0) (hj a)) (hj a) (tb_ellT hV hl _)⟩)
    | (intro e he
       exact tms_memsOf (tms_wpj hV hl hW li _) (tms_wpj hV hl hW li _) ((tb_fmT hV).2 (tb_tslot.2 (hg e he))))

omit hV in
theorem tms_wrapMems {ℓ : GLetC} {w : WrapC} (hw : SumsBelow N w.2.2) : TMsBelow N (wrapMems ℓ w) :=
  tms_blockMems (tms_presJs hw)

theorem tb_traceT {M : List MTok} (h : TokBelow N M) : TokBelow N (traceT V M) := by
  simp [traceT, hV.eCol, h]

theorem ids_outerIds (c : ℕ) : IdsBelow N (outerIds V c) := by
  have hc : ∀ l i j, TokBelow N (cstT V l i j) := fun l i j => tb_traceT hV (by simp [hV.aL])
  simp [outerIds, hV.aL, hV.aR, hc, tb_traceT hV]

section Rules

variable {lets : List GLetC} (hlets : ∀ ℓ ∈ lets, LetBelow N ℓ) {W : List WrapC} (hW : ∀ w ∈ W, SumsBelow N w.2.2)
include hlets

theorem letBelow_letOf (a : LetC) : LetBelow N (letOf lets a) :=
  listGetD_prop hlets (letBelow_default hV.pos) _

theorem strandBelow_strandOf : ∀ u : List LetC, StrandBelow N (strandOf V lets u)
  | [] => by simp [StrandBelow, strandOf, unitStrand, hV]
  | a :: u => by
    have ih := strandBelow_strandOf u
    have hl := letBelow_letOf hV hlets a
    show StrandBelow N (strandStep V lets a (strandOf V lets u))
    simp [StrandBelow, strandStep, hV, tb_cupT hl, tb_cupRT hl, ih.1, ih.2]

include hW

theorem tms_wrS : ∀ (u : List LetC) {As : List TM}, TMsBelow N As → TMsBelow N (wrS V lets W u As)
  | [], As, h => by
    simp only [wrS, List.foldr_nil, tms_map]
    intro A hA; simp [hV, h A hA]
  | a :: u, As, h => by
    have ih := tms_wrS u h
    have hl := letBelow_letOf hV hlets a
    show TMsBelow N (wrStep V lets W a (wrS V lets W u As))
    simp only [wrStep, tms_flatMap, tms_map]
    intro B hB C hC
    simp [hV, tb_fmT hV, ih B hB, tms_wpj hV hl hW _ _ C hC]

omit hW in
theorem tb_ruleR (fac : List ℕ) {r : RulC} (hr : RulBelow N r) : TokBelow N (ruleR V lets fac r).2.2 := by
  simp [ruleR, hr.2.1]

omit hW in
theorem ids_ruleIds (fac : List ℕ) {r : RulC} (hr : RulBelow N r) : IdsBelow N (ruleIds V lets fac r) := by
  have h1 := ids_sumId hV (X := r.2.1.1) (tms_presJs (X := r.2.1.1) hr.1)
  simp [ruleIds, presJ, teq, invId, hV, tb_ruleR hV hlets fac hr, hr.2.2.1, hr.2.2.2, h1.1, h1.2]

omit hlets hW in
theorem tb_mateT {U U' : StrandC} (hU : StrandBelow N U) (hU' : StrandBelow N U') (BX : List ℕ) {R : TM}
    (hR : TokBelow N R.2.2) : TokBelow N (mateT V U U' BX R).2.2 := by
  simp [mateT, hV, hU.1, hU.2, hU'.1, hU'.2, hR]

omit hlets hW in
theorem tb_nT {U U' : StrandC} (hU : StrandBelow N U) (hU' : StrandBelow N U') (BX : List ℕ) {R : TM}
    (hR : TokBelow N R.2.2) (X : List ℕ) : TokBelow N (nT V U U' BX R X).2.2 := by
  simp [nT, hV, hR, tb_mateT hV hU hU' BX hR]

theorem tms_ruleNMems (objs fac : List ℕ) {r : RulC} (hr : RulBelow N r) :
    TMsBelow N (ruleNMems V lets W objs fac r) := by
  simp only [ruleNMems, tms_flatMap]
  intro a _
  exact tms_memsOf (tms_pairsT hV (tms_wrS hV hlets hW _ (by simp [hV])) (tms_presJs hr.1))
    (tms_pairsT hV (tms_presJs hr.1) (tms_wrS hV hlets hW _ (by simp [hV])))
    (tb_nT hV (strandBelow_strandOf hV hlets _) (strandBelow_strandOf hV hlets _) _ (tb_ruleR hV hlets fac hr) _)

end Rules

section Overlaps

variable {lets : List GLetC} (hlets : ∀ ℓ ∈ lets, LetBelow N ℓ) {W : List WrapC} (hW : ∀ w ∈ W, SumsBelow N w.2.2)
  {rules : List RulC} (hrules : ∀ r ∈ rules, RulBelow N r) (fac : List ℕ)
include hlets hW hrules

omit hV hlets hW in
theorem rulBelow_ruleOf (hN : 0 < N) (r : RuleC) : RulBelow N (ruleOf rules r) := by
  unfold ruleOf
  rcases hf : rules.find? (fun x => decide (x.1 = r)) with _ | x
  · rw [hf]; exact rulBelow_default hN
  · rw [hf]; exact hrules x (List.mem_of_find?_eq_some hf)

omit hlets hW hrules in
theorem tb_splitE (lets : List GLetC) (x y : List LetC) : TokBelow N (splitE V lets x y).2.2 := by
  unfold splitE
  induction x with
  | nil => simp [hV]
  | cons a x ih =>
    rw [List.foldr_cons]
    simp only [tb_tcomp, tb_twl hV]
    exact ⟨ih, tb_tid hV _⟩

omit hlets hW hrules in
theorem tb_slideT {P : StrandC} (hP : StrandBelow N P) (A : List ℕ) : TokBelow N (slideT V P A).2.2 := by
  simp [slideT, hV, hP.2]

omit hW in
theorem tb_stepMapT (w : List LetC) (k : ℕ) (r : RuleC) : TokBelow N (stepMapT V lets rules fac w k r).2.2 := by
  have hr := rulBelow_ruleOf hrules hV.pos r
  simp [stepMapT, hV, tb_splitE hV, tb_ruleR hV hlets fac hr, tb_slideT hV (strandBelow_strandOf hV hlets _)]

theorem pathT_below (steps : List (ℕ × RuleC)) (w : List LetC) :
    TokBelow N (pathT V lets W rules fac steps w).1.2.2 ∧ TMsBelow N (pathT V lets W rules fac steps w).2.1 := by
  unfold pathT
  generalize (annot fac steps w).2 = l
  induction l with
  | nil => simp [hV]
  | cons x l ih =>
    simp only [List.foldr_cons]
    have hr := rulBelow_ruleOf hrules hV.pos x.1.2
    refine ⟨?_, tms_pairsT hV (tms_wrS hV hlets hW _ (tms_presJs hr.1)) ih.2⟩
    simp [pathStep, hV, tb_stepMapT hV hlets hrules fac, ih.1]

omit hrules in
theorem tms_pvT (w : List LetC) : TMsBelow N (pvT V lets W w) := by
  have h := tms_wrS hV hlets hW w (As := [V.tid [0]]) (by simp [hV])
  simp only [pvT, tms_map]
  intro t ht; simp [hV, h t ht]

omit hlets hW hrules in
theorem tb_bendT {S : StrandC} (hS : StrandBelow N S) (A : List ℕ) {f : TM} (hf : TokBelow N f.2.2) :
    TokBelow N (bendT V S A f).2.2 := by
  simp [bendT, hV, hS.1, hf]

theorem tms_ovlMem (o : List LetC × (ℕ × RuleC) × (ℕ × RuleC)) : TMsBelow N (ovlMem V lets W rules fac o) := by
  have hM := pathT_below hV hlets hW hrules fac (overlapPaths fac o).2.1 o.1
  have hL := pathT_below hV hlets hW hrules fac (overlapPaths fac o).1.1 o.1
  exact tms_memsOf hM.2 (tms_pairsT hV hL.2 (tms_pvT hV hlets hW _))
    (tb_bendT hV (strandBelow_strandOf hV hlets _) _ (by simp [hM.1, hL.1]))

end Overlaps

theorem ids_rdIds (X Y : List ℕ) {k : ℕ} (hk : k < N) : IdsBelow N (rdIds V X Y k) := by
  simp [rdIds, teq, hV, hk, tb_lactT hV, tb_ractT hV]

omit hV in
theorem tb_ansE (lets : List GLetC) (fac : List ℕ) {a : AnsC} (ha : AnsBelow N a) :
    TokBelow N (ansE V lets fac a).2.2 := by
  simp [ansE, ha.2.1]

theorem ids_ansIds (lets : List GLetC) (fac : List ℕ) {a : AnsC} (ha : AnsBelow N a) :
    IdsBelow N (ansIds V lets fac a) := by
  have h1 := ids_sumId hV (X := a.2.2.1.1) (tms_presJs (X := a.2.2.1.1) ha.1)
  simp only [ansIds, ids_append, ids_cons, ids_nil, ids_flatMap, and_true]
  simp only [presJ] at *
  repeat' apply And.intro
  all_goals first
    | exact h1.1 | exact h1.2
    | exact ids_rdIds hV _ _ ha.2.1
    | (intro x hx; exact ids_rdIds hV _ _ (ha.1 x hx))
    | simp [teq, hV, tb_ansE (V := V) lets fac ha, ha.2.2.1]
    | simp [invId, ha.2.2.1, ha.2.2.2]

theorem tms_ansMems {lets : List GLetC} (hlets : ∀ ℓ ∈ lets, LetBelow N ℓ) {W : List WrapC}
    (hW : ∀ w ∈ W, SumsBelow N w.2.2) (fac : List ℕ) {a : AnsC} (ha : AnsBelow N a) :
    TMsBelow N (ansMems V lets W fac a) := by
  have hp := tms_presJs (X := a.2.2.1.1) ha.1
  simp only [ansMems, tms_append]
  exact ⟨tms_blockMems hp, tms_memsOf hp (tms_pairsT hV hp (tms_pvT hV hlets hW _))
    (tb_bendT hV (strandBelow_strandOf hV hlets _) _ (by simp [tb_ansE (V := V) lets fac ha]))⟩

omit hV in
theorem tb_brgE {b : BrgC} (hb : b.2.2.2 < N) : TokBelow N (brgE b).2.2 := by
  simp [brgE, brgA, hb]

theorem ids_brgIds {brg : List BrgC} (hN : 0 < N) (hb : ∀ b ∈ brg, b.2.2.2 < N) : IdsBelow N (brgIds V brg) := by
  have hd : ∀ i, (brg.getD i default).2.2.2 < N := fun i => listGetD_prop hb (P := fun b : BrgC => b.2.2.2 < N) hN i
  simp only [brgIds, ids_append, ids_flatMap, ids_cons, ids_nil, and_true]
  refine ⟨⟨?_, ?_⟩, ?_, tb_tid hV _⟩
  · intro b hb'
    refine ⟨ids_rdIds hV _ _ (hb b hb'), ?_⟩
    simp [teq, eLeft, eRight, hV, tb_brgE (hb b hb')]
  · intro i _ j _
    split_ifs
    · simp
    · have hi := hd i
      have hj := hd j
      generalize brg.getD i default = bi at hi ⊢
      generalize brg.getD j default = bj at hj ⊢
      simp [zeroId, tb_brgE hi, tb_brgE hj]
  · simp only [tb_sumTerms, List.mem_map]
    rintro _ ⟨b, hb', rfl⟩; exact tb_brgE (hb b hb')

end Checks

/-! ### The encoding blocks of a shape -/

/-- **The slots of the tables of a shape lie below `N`**: its swaps, passages, actions and comparisons. -/
structure TablesBelow (N : ℕ) (s : Shape) : Prop where
  pos : 0 < N
  swaps : ∀ row ∈ s.swaps, ∀ k ∈ row, k < N
  remPass : ∀ row ∈ s.remPass, ∀ k ∈ row, k < N
  actL : ∀ row ∈ s.actL, ∀ k ∈ row, k < N
  actR : ∀ row ∈ s.actR, ∀ k ∈ row, k < N
  eblocks : ∀ row ∈ s.eblocks, ∀ blk ∈ row, ∀ x ∈ blk, x.2.2 < N

section Blocks

variable {N : ℕ} {s : Shape} (hs : TablesBelow N s)
include hs

theorem actLIdx_lt (c i : ℕ) : s.actLIdx c i < N := listGetD2_lt hs.actL hs.pos c i
theorem actRIdx_lt (c i : ℕ) : s.actRIdx c i < N := listGetD2_lt hs.actR hs.pos c i

theorem lidxN_lt (n c : ℕ) : Prog.lidxN s n c < N := by
  unfold Prog.lidxN Shape.swapIdx Shape.passIdx
  split_ifs
  · exact listGetD2_lt hs.swaps hs.pos _ _
  · exact listGetD2_lt hs.remPass hs.pos _ _

theorem eblk_slot_lt {i l : ℕ} {e : ℕ × List ℕ × ℕ} (he : e ∈ s.eblk i l) : e.2.2 < N := by
  unfold Shape.eblk at he
  have h2 : ∀ x ∈ ((s.eblocks.getD i []).getD l []), x.2.2 < N := by
    apply listGetD_prop (P := fun blk : List (ℕ × List ℕ × ℕ) => ∀ x ∈ blk, x.2.2 < N) _ (by simp)
    exact listGetD_prop (P := fun row : List (List (ℕ × List ℕ × ℕ)) => ∀ blk ∈ row, ∀ x ∈ blk, x.2.2 < N)
      hs.eblocks (by simp) i
  exact h2 e he

theorem tb_projTok (c d : ℕ) : TokBelow N (projTok s.view c d) := by
  simp only [projTok, tb_sumTerms, List.mem_map, List.mem_range]
  rintro _ ⟨i, _, rfl⟩
  simp only [tb_cons, tb_nil, and_true]
  exact ⟨fun _ => listGetD2_lt hs.actR hs.pos c i, fun _ => listGetD2_lt hs.actL hs.pos d i, by simp⟩

theorem tb_tFP : ∀ l : List ℕ, TokBelow N (tFP s l)
  | [] => by simp [tFP]
  | [c] => by simp [tFP]
  | c :: d :: l => by
    have ih := tb_tFP (d :: l)
    simp [tFP, tb_projTok hs, ih]

theorem tb_tLact : ∀ (l : List ℕ) (i : ℕ), TokBelow N (tLact s l i)
  | [], _ => by simp [tLact]
  | [c], i => by simp [tLact, actLIdx_lt hs]
  | c :: d :: l, i => by simp [tLact, actLIdx_lt hs]

theorem tb_tRact : ∀ (l : List ℕ) (i : ℕ), TokBelow N (tRact s l i)
  | [], _ => by simp [tRact]
  | [c], i => by simp [tRact, actRIdx_lt hs]
  | c :: d :: l, i => by
    simp only [tRact, tb_append]
    exact ⟨⟨by simp, tb_tRact (d :: l) i⟩, by simp⟩

variable {bas : List ℕ} (hbas : ∀ k ∈ bas, k < N)
include hbas

theorem tb_tLu (l : List ℕ) : TokBelow N (tLu s bas l) := by
  have hb' : ∀ a, (bas[a]?).getD 0 < N := fun a => by simpa using listGetD_lt hbas hs.pos a
  simp [hb', tLu, tb_tLact hs, tb_tFP hs, listGetD_lt hbas hs.pos]

theorem tb_tRu (l : List ℕ) : TokBelow N (tRu s bas l) := by
  have hb' : ∀ a, (bas[a]?).getD 0 < N := fun a => by simpa using listGetD_lt hbas hs.pos a
  simp [hb', tRu, tb_tRact hs, tb_tFP hs, listGetD_lt hbas hs.pos]

omit hbas in
theorem tb_tWl {lX lZ : List ℕ} {g : List MTok} : TokBelow N (tWl s lX lZ g) ↔ TokBelow N g := by
  simp [tWl, tb_tFP hs]

omit hbas in
theorem tb_tWr {lY lZ : List ℕ} {f : List MTok} : TokBelow N (tWr s lY lZ f) ↔ TokBelow N f := by
  simp [tWr, tb_tFP hs]

theorem tb_startT (lX : List ℕ) : TokBelow N (startT s bas lX) := by
  simp [startT, tComp, tAdj, tb_tWr hs, tb_tLu hs hbas, tb_tRu hs hbas]

omit hs hbas in
theorem tb_wcata {β : Type} {P : β → Prop} {e : β} {lf : ℕ → β} {nd : β → β → β} (he : P e) (hl : ∀ c, P (lf c))
    (hn : ∀ p q, P p → P q → P (nd p q)) : ∀ w, P (Prog.wcata e lf nd w)
  | .empty => he
  | .letter c => hl c
  | .tensor U V => hn _ _ (tb_wcata he hl hn U) (tb_wcata he hl hn V)

theorem tb_blkPl (u : List ℕ) (n : ℕ) : TokBelow N (blkPl s bas u n) := by
  unfold blkPl
  refine tb_wcata (P := fun x : List ℕ × List MTok => TokBelow N x.2) ?_ ?_ ?_ _
  · simp [blkCab0, tComp, tAdj, tb_tLu hs hbas, tb_tRu hs hbas]
  · intro c
    unfold blkCabLeaf
    split_ifs
    · simp [lidxN_lt hs]
    · simp [blkCab0, tComp, tAdj, tb_tLu hs hbas, tb_tRu hs hbas]
  · intro p q hp hq
    simp [blkCabNd, tComp, tAdj, tb_tFP hs, tb_tWl hs, tb_tWr hs, hp, hq]

theorem tb_blkLeaf (c k : ℕ) (u : List ℕ) : ∀ p ∈ blkLeaf s bas c k u, TokBelow N p.2.2 := by
  intro p hp
  unfold blkLeaf at hp
  split_ifs at hp
  · simp at hp; subst hp; exact tb_tRu hs hbas _
  · simp at hp; subst hp
    simp [tComp, tb_tFP hs, tb_tWl hs, tb_blkPl hs hbas]
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    simp [tComp, tAdj, tb_tFP hs, tb_tWl hs, tb_tWr hs, tb_blkPl hs hbas, eblk_slot_lt hs he]
  · simp at hp; subst hp; exact tb_tRu hs hbas _

theorem tb_blkPass : ∀ (cs : List ℕ) (ts : List BlkD), (∀ t ∈ ts, TokBelow N t.2.2) →
    ∀ t ∈ blkPass s bas cs ts, TokBelow N t.2.2
  | [], ts, h => by
    intro t ht
    simp only [blkPass, List.mem_map] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    simp [tb_tRu hs hbas, h t' ht']
  | [c], ts, h => by
    intro t ht
    simp only [blkPass, List.mem_flatMap, blkFinal, List.mem_map] at ht
    obtain ⟨t', ht', p, hp, rfl⟩ := ht
    simp [h t' ht', tb_blkLeaf hs hbas _ _ _ p hp]
  | c :: d :: l, ts, h => by
    simp only [blkPass]
    refine tb_blkPass (d :: l) _ ?_
    intro t ht
    simp only [blkStep, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨t', ht', p, hp, rfl⟩ := ht
    simp [h t' ht', tb_blkLeaf hs hbas _ _ _ p hp, tb_tWr hs, tAdj, tb_tFP hs]

theorem tb_encBlocks (cs : List ℕ) : ∀ q ∈ encBlocks s bas cs, TokBelow N q.2.2 := by
  intro q hq
  simp only [encBlocks, List.mem_map] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  have := tb_blkPass hs hbas cs [(0, [0], [])] (by simp) q' hq'
  simp [tComp, this, tb_startT hs hbas]

end Blocks

/-! ### The identities of the column form -/

/-- **The slots of a layout lie below `N`**: the unit and the decoding slot, the cups, the basis, the encodings
of the literal letters, the columns, the images and the generators of the terms of the rows. -/
structure LayBelow (N : ℕ) (lay : Cols.ColsLayout) : Prop where
  pos : 0 < N
  eta : lay.1.1 < N
  ell : lay.1.2.1 < N
  cups : ∀ cu ∈ lay.1.2.2.1, cu.1 < N
  bas : ∀ k ∈ lay.1.2.2.2.1, k < N
  lits : ∀ x ∈ lay.1.2.2.2.2, x.2 < N
  cols : ∀ a ∈ lay.2.1, a.1 < N
  images : ∀ im ∈ lay.2.2.2.1, im.1 < N ∧ im.2.1 < N
  terms : ∀ r ∈ lay.2.2.2.2, ∀ t ∈ r.2.2, t.1 < N ∧ t.2 < N

section ColsIds

open Cols RowsEnc

variable {N : ℕ} {t : Shape} (ht : TablesBelow N t)
include ht

theorem tb_starTok {l l' : List ℕ} {a b : List MTok} : TokBelow N (starTok t l l' a b) ↔ TokBelow N a ∧ TokBelow N b := by
  simp [starTok, tb_tFP ht]

omit ht in
theorem sortJ_lt {L : List (List ℕ × ℕ)} (hL : ∀ x ∈ L, x.2 < N) (hN : 0 < N) (i : ℕ) : sortJ L i < N :=
  listGetD_prop (P := fun x : List ℕ × ℕ => x.2 < N) hL hN i

theorem tb_encLit {L : List (List ℕ × ℕ)} (hL : ∀ x ∈ L, x.2 < N) {eta : ℕ} (he : eta < N) (X : List ℕ) :
    TokBelow N (encLit t L eta X) := by
  unfold encLit
  suffices h : ∀ X : List ℕ, TokBelow N (X.foldr (encLitStep t L) ([(0, eta, 0)], [], false)).1 from h X
  intro X
  induction X with
  | nil => simp [he]
  | cons i X ih =>
    rw [List.foldr_cons]
    generalize List.foldr (encLitStep t L) ([(0, eta, 0)], [], false) X = st at ih ⊢
    unfold encLitStep
    split_ifs
    · simp [tb_starTok ht, sortJ_lt hL ht.pos, ih]
    · simp [sortJ_lt hL ht.pos]

variable {bas : List ℕ} (hbas : ∀ k ∈ bas, k < N)
include hbas

theorem tb_joinLhsC {a b : ℕ × List ℕ} (ha : a.1 < N) (hb : b.1 < N) : TokBelow N (joinLhsC t bas a b) := by
  unfold joinLhsC
  split_ifs <;> simp [tComp, tb_starTok ht, ha, hb, tb_tLu ht hbas, tb_tRu ht hbas]

theorem tb_bendLhsC {L : List (List ℕ × ℕ)} (hL : ∀ x ∈ L, x.2 < N) {cu : ℕ × ℕ × ℕ} (hcu : cu.1 < N)
    {a : ℕ × List ℕ} (ha : a.1 < N) : TokBelow N (bendLhsC t bas L cu a) := by
  unfold bendLhsC
  split_ifs <;> simp [tComp, tb_starTok ht, ha, hcu, sortJ_lt hL ht.pos, tb_tWl ht, tb_tLu ht hbas]

theorem ids_unitPIds {eta : ℕ} (he : eta < N) (c : ℕ) : IdsBelow N (unitPIds t bas eta c) := by
  have hb' : ∀ a, (bas[a]?).getD 0 < N := fun a => by simpa using listGetD_lt hbas ht.pos a
  have hL : ∀ c i, vActL t.view c i < N := fun c i => listGetD2_lt ht.actL ht.pos c i
  have hR : ∀ c i, vActR t.view c i < N := fun c i => listGetD2_lt ht.actR ht.pos c i
  simp [unitPIds, lactTok, ractTok, tb_projTok ht, he, hb', hL, hR]

theorem ids_luId_ruId {eta j : ℕ} (he : eta < N) (hj : j < N) (c : ℕ) :
    (TokBelow N (luId t.view bas eta c j).1 ∧ TokBelow N (luId t.view bas eta c j).2) ∧
    (TokBelow N (ruId t.view bas eta c j).1 ∧ TokBelow N (ruId t.view bas eta c j).2) := by
  have hb' : ∀ a, (bas[a]?).getD 0 < N := fun a => by simpa using listGetD_lt hbas ht.pos a
  have hL : ∀ c i, vActL t.view c i < N := fun c i => listGetD2_lt ht.actL ht.pos c i
  have hR : ∀ c i, vActR t.view c i < N := fun c i => listGetD2_lt ht.actR ht.pos c i
  simp [luId, ruId, lactTok, ractTok, tb_projTok ht, he, hj, hb', hL, hR]

omit hbas in
theorem ids_colIds {lay : Cols.ColsLayout} (hlay : LayBelow N lay) (hrows : ∀ r ∈ lay.2.2.2.2, TokBelow N r.1)
    {pb : List MTok × ℕ} (hpb : TokBelow N pb.1) : IdsBelow N (colIds t lay pb) := by
  have hE := tb_encLit ht hlay.lits hlay.eta
  simp only [colIds, ids_append]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [colReq, ids_map]
    intro r hr
    refine ⟨hrows r hr, ?_⟩
    simp only [sumForm, tb_sumTerms, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    simp [(hlay.terms r hr x hx).1, (hlay.terms r hr x hx).2]
  · simp only [intwReqW, ids_flatMap]
    intro im him
    simp [intwIdsW, hE, (hlay.images im him).1, (hlay.images im him).2]
  · simp [decReqC, hE, hlay.ell, hpb]
  · simp only [colFixReq, ids_map]
    intro a ha
    simp [tb_tFP ht, hlay.cols a ha]
  · simp only [unitPReq, ids_flatMap]
    intro c _
    exact ids_unitPIds ht hlay.bas hlay.eta c
  · simp only [sortReq, ids_flatMap]
    intro x hx
    have hx2 := hlay.lits x hx
    simp [sortIds, tComp, tb_tFP ht, tb_starTok ht, hx2, hlay.eta, tb_tLu ht hlay.bas, tb_tRu ht hlay.bas]

omit hbas in
theorem ids_sizeReq {lay : RowsLayout} (hbas : ∀ k ∈ lay.1.2.2.2.1, k < N) : IdsBelow N (sizeReq t lay) := by
  have hb' : ∀ a, (lay.1.2.2.2.1[a]?).getD 0 < N := fun a => by simpa using listGetD_lt hbas ht.pos a
  simp [sizeReq, sizeId, actIds, hb', actLIdx_lt ht, actRIdx_lt ht]

omit hbas in
theorem ids_blkSz {lay : Cols.ColsLayout} (hlay : LayBelow N lay) : IdsBelow N (blkSz t lay) := by
  simp only [blkSz, ids_append, ids_map]
  refine ⟨fun a ha => by simp [sizeId, hlay.cols a ha], ids_sizeReq ht hlay.bas⟩

end ColsIds

/-! ### The palette of the odd branch and the blocks of the decoded span -/

section Palette

open Cols OddPal

variable {N : ℕ}

theorem tb_iotaTok {base : ℕ} {l : List ℕ} (h : ∀ i ∈ l, base + i < N) : TokBelow N (iotaTok base l) := by
  induction l with
  | nil => simp [iotaTok]
  | cons i l ih =>
    have h2 := ih (fun j hj => h j (by simp [hj]))
    have e : iotaTok base (i :: l) = [(0, base + i, 0)] ++ iotaTok base l ++ [(3, 0, 0)] := rfl
    rw [e]; simp [h i (by simp), h2]

theorem tb_nestTok {q k : ℕ} (hk : k < N) : ∀ n, TokBelow N (OrdPal.nestTok q k n)
  | 0 => by simp [OrdPal.nestTok]
  | n + 1 => by simp [OrdPal.nestTok, hk, tb_nestTok hk n]

theorem genW_lt {h : ℕ} (hh : 0 < h) (e : OCode) : ∀ i ∈ genW h e, i < 2 * h := by
  intro i hi
  simp only [genW, List.mem_map] at hi
  obtain ⟨p, hp, rfl⟩ := hi
  have := sorts_lt h hh _ p hp
  unfold sortIdx
  cases p.1 <;> simp <;> omega

theorem tb_oddLeafD (cc : CycCode) (hpal : (oddGensC cc).length + 2 * 2 ^ (cc.1 + 1) ≤ N) :
    ∀ kw ∈ oddLeafD cc, TokBelow N kw.1 := by
  have hh : 0 < 2 ^ (cc.1 + 1) := by positivity
  intro kw hkw
  simp only [oddLeafD, List.mem_append, List.mem_map, List.mem_range] at hkw
  have hiota : ∀ k, TokBelow N (iotaTok (oddGensC cc).length (genW (2 ^ (cc.1 + 1)) (genAt cc k))) :=
    fun k => tb_iotaTok fun i hi => by have := genW_lt hh _ i hi; omega
  have hn : ∀ q n, TokBelow N (OrdPal.nestTok q (2 ^ (cc.1 + 1) - 1) n) := fun q n => tb_nestTok (by omega) n
  rcases hkw with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨i, hi, rfl⟩
  · have : k < N := by omega
    simp [leafSt, hiota k, this]
  · have : k < N := by omega
    simp [leafAdj, bendTok, cupTok, hiota k, this, hn]
  · have : (oddGensC cc).length + i < N := by omega
    simp [leafId, bendTok, cupTok, this, hn]

theorem ids_oddMore {t : Shape} (ht : TablesBelow N t) (cc : CycCode)
    (hpal : (oddGensC cc).length + 2 * 2 ^ (cc.1 + 1) ≤ N) {lay : Cols.ColsLayout} (hlay : LayBelow N lay) :
    IdsBelow N (oddMore cc t lay) := by
  have h1 := ids_luId_ruId ht hlay.bas hlay.eta hlay.eta 0
  simp only [oddMore, ids_append, ids_map, ids_cons, ids_nil, and_true]
  refine ⟨⟨fun i _ => by simp [sizeId, sortJ_lt hlay.lits hlay.pos], h1.1, h1.2, by simp [sizeId, hlay.eta]⟩, ?_⟩
  simp only [iotaIds, ids_append, ids_map, List.mem_range]
  exact ⟨fun i hi => by simp [sizeId]; omega, fun i hi => by simp [isoId]; omega⟩

end Palette

/-- **The slots of the blocks of the decoded span lie below the number of the matrices**: for every column
`(r_a, T_a)` the slots `r_a + 1 + j` of the blocks of `E_{T_a}`, and for the decoding slot `ℓ` the slots
`ℓ + 1 + k` of the blocks of `E_X` of the tested word (Lemma 43.2). -/
structure BlockSlotsBelow (s : Shape) (lay : Cols.ColsLayout) : Prop where
  cols : ∀ a ∈ lay.2.1, a.1 + (encBlocks s.fillUniv lay.1.2.2.2.1 a.2).length < s.mats.length
  dec : lay.1.2.1 + (encBlocks s.fillUniv lay.1.2.2.2.1 (Cols.litCodes lay.1.2.2.2.2 lay.2.2.1)).length <
    s.mats.length

theorem ids_blkReq {N : ℕ} {t : Shape} (ht : TablesBelow N t) {lay : Cols.ColsLayout} (hlay : LayBelow N lay)
    (hc : ∀ a ∈ lay.2.1, a.1 + (encBlocks t lay.1.2.2.2.1 a.2).length < N)
    (hd : lay.1.2.1 + (encBlocks t lay.1.2.2.2.1 (Cols.litCodes lay.1.2.2.2.2 lay.2.2.1)).length < N) :
    IdsBelow N (blkReq t lay.toRows) := by
  simp only [blkReq, Cols.ColsLayout.toRows, ids_append, ids_flatMap, ids_cons, List.mem_map]
  refine ⟨?_, ⟨by simp [colId, hlay.ell], ?_⟩⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨by simp [sizeId, hlay.cols a ha], ?_⟩
    simp only [ids_map]
    intro p hp
    have h1 := List.snd_lt_of_mem_zipIdx hp
    have h2 := tb_encBlocks ht hlay.bas _ _ (List.fst_mem_of_mem_zipIdx hp)
    have h3 := hc a ha
    simp [tComp, h2, hlay.cols a ha]; omega
  · simp only [ids_map]
    intro q hq
    have h1 := List.snd_lt_of_mem_zipIdx hq
    have h2 := tb_encBlocks ht hlay.bas _ _ (List.fst_mem_of_mem_zipIdx hq)
    simp [tComp, tAdj, h2, hlay.ell]; omega

/-! ### The answer tests and the decoding -/

section Forms

variable {N : ℕ} {V : LTab} (hV : LTabBelow N V)
include hV

theorem tb_appLT : ∀ w w' : List ℕ, TokBelow N (appLT V w w').2.2
  | [], w' => by simp [appLT, hV]
  | c :: w, w' => by simp [appLT, hV, tb_appLT w w']

variable {brg : List BrgC} (hb : ∀ i, (brg.getD i default).2.2.2 < N)
include hb

theorem tb_insT (w w' : List ℕ) (i j k : ℕ) : TokBelow N (insT V brg w w' i j k).2.2 := by
  have hb' : ∀ i, ((brg[i]?).getD (default : BrgC)).2.2.2 < N := fun i => by simpa using hb i
  simp [insT, hV, tb_appLT hV, brgA, hb', hb j]

theorem tb_JT : ∀ (w : List ℕ) (i k : ℕ) (p : List ℕ), TokBelow N (JT V brg w i k p).2.2
  | [], i, k, p => by simp [JT, hV]
  | [c], i, k, p => by simp [JT, hV]
  | c :: c' :: w, i, k, p => by
    simp only [JT, tb_tcomp, tb_twl hV]
    exact ⟨tb_insT hV hb _ _ _ _ _, tb_JT (c' :: w) _ k _⟩

omit hb in
theorem tb_phiLeaf (c : ℕ) : TokBelow N (phiLeaf V c).2.2 := by
  unfold phiLeaf; split_ifs <;> simp [hV]

omit hb in
theorem tb_phiWC : ∀ l : List ℕ, TokBelow N (phiWC V l).2.2
  | [] => by simp [phiWC, hV]
  | [c] => by simp [phiWC, tb_phiLeaf hV]
  | c :: c' :: l => by
    simp only [phiWC, tb_tcomp, tb_ttens hV]
    exact ⟨⟨tb_phiLeaf hV c, tb_phiWC (c' :: l)⟩, tb_appLT hV _ _⟩

theorem tb_tildeT (lX lY : List ℕ) (i k : ℕ) (p q : List ℕ) {f : TM} (hf : TokBelow N f.2.2) :
    TokBelow N (tildeT V brg lX lY i k p q f).2.2 := by
  simp [tildeT, tildeLT, listcT, hV, hf, tb_JT hV hb, tb_phiWC hV]

theorem tb_ambGT (i k : ℕ) (lX : List ℕ) : TokBelow N (ambGT V brg i k lX).2.2 := by
  have hb' : ∀ i, ((brg[i]?).getD (default : BrgC)).2.2.2 < N := fun i => by simpa using hb i
  simp [ambGT, hV, brgA, hb']

omit hb in
theorem tb_ubT {h : TM} (hh : TokBelow N h.2.2) (lB lV lVb : List ℕ) {ev : TM} (hev : TokBelow N ev.2.2) :
    TokBelow N (ubT V h lB lV lVb ev).2.2 := by
  simp [ubT, hV, hh, hev]

end Forms

section AnsForms

variable {N : ℕ} {V : LTab} (hV : LTabBelow N V) {lets : List GLetC} (hlets : ∀ ℓ ∈ lets, LetBelow N ℓ)
  {W : List WrapC} (hW : ∀ w ∈ W, SumsBelow N w.2.2) {rules : List RulC} (hrules : ∀ r ∈ rules, RulBelow N r)
  (fac : List ℕ) {ans : List AnsC} (hans : ∀ a ∈ ans, AnsBelow N a)
include hV hlets hW hrules hans

omit hlets hW hrules in
theorem ansBelow_entOf (e : ℕ) : AnsBelow N (entOf ans e) := listGetD_prop hans (ansBelow_default hV.pos) e

omit hrules in
theorem tms_noJ : ∀ es : List ℕ, TMsBelow N (noJ V lets W fac ans es)
  | [] => by simp [noJ, hV]
  | [e] => by simpa [noJ, presJ] using tms_presJs (X := (entOf ans e).2.2.1.1) (ansBelow_entOf hV hans e).1
  | e :: e' :: es => by
    simp only [noJ]
    exact tms_pairsT hV (tms_presJs (ansBelow_entOf hV hans e).1) (tms_wrS hV hlets hW _ (tms_noJ (e' :: es)))

omit hW hrules in
theorem tb_nmapT : ∀ es : List ℕ, TokBelow N (nmapT V lets fac ans es).2.2
  | [] => by simp [nmapT, hV]
  | [e] => by simpa [nmapT] using tb_ansE (V := V) lets fac (ansBelow_entOf hV hans e)
  | e :: e' :: es => by
    simp only [nmapT, tb_tcomp, tb_ttens hV]
    refine ⟨⟨tb_ansE lets fac (ansBelow_entOf hV hans e), tb_nmapT (e' :: es)⟩, ?_⟩
    simp [sigmaNT, wrapOT, hV, tb_slideT hV (strandBelow_strandOf hV hlets _), tb_splitE hV]

theorem ansTestOf_below (eX eY : List ℕ) {f : TM} (hf : TokBelow N f.2.2) :
    TMsBelow N (ansTestOf V lets W rules fac ans eX eY f).1 ∧ IdsBelow N (ansTestOf V lets W rules fac ans eX eY f).2 := by
  unfold ansTestOf
  dsimp only
  split_ifs
  · refine ⟨?_, by simp⟩
    have hM := pathT_below hV hlets hW hrules fac (reducePath fac (nsL fac ans eX)).1 (nsL fac ans eX)
    have hL := pathT_below hV hlets hW hrules fac (reducePath fac (nsL fac ans eY)).1 (nsL fac ans eY)
    exact tms_memsOf (tms_pairsT hV (tms_noJ hV hlets hW fac hans eX) hM.2)
      (tms_pairsT hV (tms_pairsT hV (tms_noJ hV hlets hW fac hans eY) hL.2) (tms_pvT hV hlets hW _))
      (tb_bendT hV (strandBelow_strandOf hV hlets _) _
        (by simp [conjT, hV, hM.1, hL.1, hf, tb_nmapT hV hlets fac hans]))
  · exact ⟨by simp, by simp [zeroId, hf]⟩

variable {brg : List BrgC} (hb : ∀ i, (brg.getD i default).2.2.2 < N)
include hb

theorem blockTestsT_below (lX lY : List ℕ) {f : TM} (hf : TokBelow N f.2.2) :
    ∀ t ∈ blockTestsT V lets W rules fac ans brg lX lY f, TMsBelow N t.1 ∧ IdsBelow N t.2 := by
  intro t ht
  simp only [blockTestsT, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨i, _, k, _, p, _, q, _, rfl⟩ := ht
  exact ansTestOf_below hV hlets hW hrules fac hans _ _ (tb_tildeT hV hb _ _ _ _ _ _ hf)

theorem compTestsT_below (cs : List ℕ) :
    ∀ t ∈ compTestsT V lets W rules fac ans brg cs, TMsBelow N t.1 ∧ IdsBelow N t.2 := by
  intro t ht
  simp only [compTestsT, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with (⟨c, _, c', _, i, _, j, _, k, _, rfl⟩ | ⟨c, _, i, _, k, _, rfl | rfl⟩) | ⟨i, _, rfl⟩ <;>
    exact ansTestOf_below hV hlets hW hrules fac hans _ _ (by simp [tb_insT hV hb])

end AnsForms

/-! ### The grading part at its letter table -/

section Graded

variable {N : ℕ} {s : Shape} {g : GPart} (hV : LTabBelow N (ltabOf s g)) (hg : GBelow N g)
include hV hg

theorem letBelow_getD (li : ℕ) : LetBelow N (g.lets.getD li default) :=
  listGetD_prop hg.lets (letBelow_default hg.pos) li

theorem ids_reqIds : IdsBelow N (reqIds s g) := by
  simp only [reqIds, ids_append, ids_flatMap]
  refine ⟨⟨fun li _ => ?_, fun m _ => ids_outerIds hV _⟩, fun r hr => ids_ruleIds hV hg.lets _ (hg.rules r hr)⟩
  refine ⟨ids_letIds hV (letBelow_getD hV hg li), fun w hw => ?_⟩
  split_ifs
  · exact ids_wrapIds hV (hg.wraps w hw)
  · simp

theorem slotsG_lt : ∀ x ∈ slotsG s g, x.2.2 < N := by
  intro x hx
  simp only [slotsG, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_singleton] at hx
  rcases hx with ⟨li, _, hx⟩ | ⟨r, hr, hx⟩
  · have hl := letBelow_getD hV hg li
    rcases hx with (rfl | rfl | hx) | ⟨w, hw, hx⟩
    · exact hl.1
    · exact hl.2.2.2
    · simp at hx
    · split_ifs at hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact hg.wraps w hw y hy
      · simp at hx
  · rcases hx with ⟨y, hy, rfl⟩ | rfl | hx
    · exact (hg.rules r hr).1 y hy
    · exact (hg.rules r hr).2.1
    · simp at hx

theorem ids_reqIdsGraded : IdsBelow N (reqIdsGraded s g) := by
  simp only [reqIdsGraded, ids_append]
  refine ⟨⟨⟨ids_reqIds hV hg, ?_⟩, ?_⟩, ?_⟩
  · split_ifs
    · simp
    · simp only [ids_flatMap]
      intro x hx; exact ids_rdIds hV _ _ (slotsG_lt hV hg x hx)
  · simp only [ids_flatMap]
    intro a ha; exact ids_ansIds hV _ _ (hg.ans a ha)
  · split_ifs
    · simp
    · exact ids_brgIds hV hg.pos fun b hb => (hg.brg b hb).2

theorem tms_reqMems (hcat : ∀ e ∈ s.catGens, e.2.2 < N) : TMsBelow N (reqMems s g) := by
  simp only [reqMems, tms_append, tms_flatMap]
  refine ⟨⟨⟨fun li _ => ?_, fun r hr => tms_blockMems (tms_presJs (hg.rules r hr).1)⟩,
    fun r hr => tms_ruleNMems hV hg.lets hg.wraps _ _ (hg.rules r hr)⟩,
    fun o _ => tms_ovlMem hV hg.lets hg.wraps hg.rules _ o⟩
  refine ⟨tms_letMems hV (letBelow_getD hV hg li) hg.wraps li _ hcat, fun w hw => ?_⟩
  split_ifs
  · exact tms_wrapMems (hg.wraps w hw)
  · simp

theorem brg_getD_lt (i : ℕ) : (g.brg.getD i default).2.2.2 < N :=
  listGetD_prop (P := fun b : BrgC => b.2.2.2 < N) (fun b hb => (hg.brg b hb).2) hg.pos i

theorem decEntsAt_below (hs : TablesBelow N s) {bas : List ℕ} (hbas : ∀ k ∈ bas, k < N) (la lY : List ℕ)
    {ℓ r : ℕ} (hℓ : ℓ < N) (hr : r < N) (i k : ℕ) (p q : List ℕ) :
    ∀ e ∈ decEntsAt s g bas la lY ℓ r i k p q, TokBelow N e.2.2.1 ∧ TokBelow N e.2.2.2 := by
  intro e he
  unfold decEntsAt at he
  dsimp only at he
  split_ifs at he
  · simp only [List.mem_flatMap, List.mem_map] at he
    obtain ⟨tu, htu, tv, htv, pb, hpb, qb, hqb, rfl⟩ := he
    have hb := brg_getD_lt hV hg
    have hM := pathT_below hV hg.lets hg.wraps hg.rules g.fac (reducePath g.fac (nsL g.fac g.ans
      (pathEnts g.ans g.brg (fltC la) i k p))).1 (nsL g.fac g.ans (pathEnts g.ans g.brg (fltC la) i k p))
    have hL := pathT_below hV hg.lets hg.wraps hg.rules g.fac (reducePath g.fac (nsL g.fac g.ans
      (pathEnts g.ans g.brg (fltC lY) i k q))).1 (nsL g.fac g.ans (pathEnts g.ans g.brg (fltC lY) i k q))
    have hSv := strandBelow_strandOf hV hg.lets (reducePath g.fac (nsL g.fac g.ans
      (pathEnts g.ans g.brg (fltC la) i k p))).2
    have htu' := tms_pairsT hV (tms_noJ hV hg.lets hg.wraps g.fac hg.ans _) hM.2 tu htu
    have htv' := tms_pairsT hV (tms_pairsT hV (tms_noJ hV hg.lets hg.wraps g.fac hg.ans _) hL.2)
      (tms_pvT hV hg.lets hg.wraps _) tv htv
    have hpb' := tb_encBlocks hs hbas _ pb hpb
    have hqb' := tb_encBlocks hs hbas _ qb hqb
    constructor
    · simp [decPost, KT, hℓ, hV, hqb', htv', hL.1, hSv.2, tb_ubT hV, tb_nmapT hV hg.lets g.fac hg.ans,
        tb_JT hV hb, tb_ambGT hV hb, tb_phiWC hV]
    · simp [decPre, KT, hr, hV, hpb', htu', hM.1, tb_nmapT hV hg.lets g.fac hg.ans,
        tb_JT hV hb, tb_ambGT hV hb, tb_phiWC hV]
  · simp at he

theorem decEntsLay_below (hs : TablesBelow N s) (lay : Cols.ColsLayout) (hbas : ∀ k ∈ lay.1.2.2.2.1, k < N)
    (hℓ : lay.1.2.1 < N) (hcols : ∀ a ∈ lay.2.1, a.1 < N) :
    ∀ e ∈ decEntsLay s g lay, TokBelow N e.2.2.1 ∧ TokBelow N e.2.2.2 := by
  intro e he
  simp only [decEntsLay, decEnts, List.mem_flatMap] at he
  obtain ⟨y, hy, i, _, k, _, p, _, q, _, he⟩ := he
  exact decEntsAt_below hV hg hs hbas _ _ hℓ (hcols y hy) i k p q e he

theorem ansTestsAll_below (lay : Cols.ColsLayout) (horig : ∀ e ∈ origGens lay, e.2.2 < N) :
    ∀ t ∈ ansTestsAll s g lay, TMsBelow N t.1 ∧ IdsBelow N t.2 := by
  intro t ht
  simp only [ansTestsAll, List.mem_append, List.mem_flatMap] at ht
  rcases ht with ⟨e, he, ht⟩ | ht
  · simp only [genForms, List.mem_map] at he
    obtain ⟨o, ho, rfl⟩ := he
    exact blockTestsT_below hV hg.lets hg.wraps hg.rules g.fac hg.ans (brg_getD_lt hV hg) _ _
      (tb_tslot.2 (horig o ho)) t ht
  · exact compTestsT_below hV hg.lets hg.wraps hg.rules g.fac hg.ans (brg_getD_lt hV hg) _ t ht

end Graded

/-! ### The bounds read from rule (VB1) -/

section FromVB1

variable {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay : Cols.ColsLayout} {dGr : ℕ}

theorem tableIn_lt {N r k : ℕ} {t : List (List ℕ)} (h : TableIn (List.range N) r k t) :
    ∀ row ∈ t, ∀ x ∈ row, x < N := fun row hr x hx => List.mem_range.1 ((h.2 row hr).2 x hx)

theorem laySlots_mem {lay : Cols.ColsLayout} {N : ℕ} (h : ∀ k ∈ laySlots lay, k < N) :
    lay.1.1 < N ∧ lay.1.2.1 < N ∧ (∀ cu ∈ lay.1.2.2.1, cu.1 < N) ∧ (∀ k ∈ lay.1.2.2.2.1, k < N) ∧
    (∀ x ∈ lay.1.2.2.2.2, x.2 < N) ∧ (∀ a ∈ lay.2.1, a.1 < N) ∧
    (∀ im ∈ lay.2.2.2.1, im.1 < N ∧ im.2.1 < N) ∧ ∀ r ∈ lay.2.2.2.2, ∀ t ∈ r.2.2, t.1 < N := by
  simp only [laySlots, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
    forall_eq_or_imp] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun cu hcu => h3 _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨cu, hcu, rfl⟩))))),
    fun k hk => h3 _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hk))))),
    fun x hx => h3 _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))),
    fun a ha => h3 _ (Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩))),
    fun im him => ⟨h3 _ (Or.inl (Or.inr ⟨im, him, by simp⟩)), h3 _ (Or.inl (Or.inr ⟨im, him, by simp⟩))⟩,
    fun r hr t ht => h3 _ (Or.inr ⟨r, hr, t, ht, rfl⟩)⟩

theorem gBelow_of {N : ℕ} (hN : 0 < N) (h : ∀ k ∈ gSlots g, k < N) : GBelow N g ∧ (∀ k ∈ g.basis, k < N) ∧
    ∀ o ∈ g.outer, (∀ k ∈ o.2.1, k < N) ∧ ∀ k ∈ o.2.2, k < N := by
  simp only [gSlots, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at h
  have hA := fun k hk => h k (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hk))))))
  have hB := fun k hk => h k (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hk))))))
  have hC := fun k hk => h k (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hk)))))
  have hD := fun k hk => h k (Or.inl (Or.inl (Or.inl (Or.inr hk))))
  have hE := fun k hk => h k (Or.inl (Or.inl (Or.inr hk)))
  have hF := fun k hk => h k (Or.inl (Or.inr hk))
  have hG := fun k hk => h k (Or.inr hk)
  refine ⟨⟨hN, fun ℓ hℓ => ⟨hA _ ⟨ℓ, hℓ, Or.inl rfl⟩, hA _ ⟨ℓ, hℓ, Or.inr (Or.inl rfl)⟩,
      hA _ ⟨ℓ, hℓ, Or.inr (Or.inr (Or.inl rfl))⟩, hA _ ⟨ℓ, hℓ, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩⟩,
    fun w hw x hx => hB _ ⟨w, hw, x, hx, rfl⟩,
    fun r hr => ⟨fun x hx => hC _ ⟨r, hr, Or.inl ⟨x, hx, rfl⟩⟩, hC _ ⟨r, hr, Or.inr (Or.inl rfl)⟩,
      hC _ ⟨r, hr, Or.inr (Or.inr (Or.inl rfl))⟩, hC _ ⟨r, hr, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩⟩,
    fun a ha => ⟨fun x hx => hD _ ⟨a, ha, Or.inl ⟨x, hx, rfl⟩⟩, hD _ ⟨a, ha, Or.inr (Or.inl rfl)⟩,
      hD _ ⟨a, ha, Or.inr (Or.inr (Or.inl rfl))⟩, hD _ ⟨a, ha, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩⟩,
    fun b hb => ⟨hE _ ⟨b, hb, Or.inl rfl⟩, hE _ ⟨b, hb, Or.inr (Or.inl rfl)⟩⟩⟩,
    fun k hk => hF k hk, fun o ho => ⟨fun k hk => hG k ⟨o, ho, Or.inl hk⟩, fun k hk => hG k ⟨o, ho, Or.inr hk⟩⟩⟩

/-- **The bounds read from rule (VB1)** at the number of the matrices. -/
structure VB1Bounds (s : Shape) (g : GPart) (lay : Cols.ColsLayout) : Prop where
  layB : LayBelow s.mats.length lay
  gB : GBelow s.mats.length g
  tab : TablesBelow s.mats.length s
  ltab : LTabBelow s.mats.length (ltabOf s.fillUniv g)
  outerTab : TablesBelow s.mats.length (s.fillUniv.withOuter g.outer)
  cat : ∀ e ∈ s.catGens, e.2.2 < s.mats.length
  bmaps : ∀ b ∈ s.bmaps, b.2.2.2 < s.mats.length
  symGens : ∀ t ∈ s.symGens, t.2.2 < s.mats.length

theorem vb1Bounds (h : VB1At c w s g lay dGr) : VB1Bounds s g lay := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := laySlots_mem h.slots_lt.1
  have hN : 0 < s.mats.length := by omega
  obtain ⟨hg, hbas, hout⟩ := gBelow_of hN h.slots_lt.2
  have hT : TablesBelow s.mats.length s :=
    ⟨hN, tableIn_lt h.swaps, tableIn_lt h.remPass, tableIn_lt h.actL, tableIn_lt h.actR,
      fun row hr blk hb x hx => ((h.eblocks.2 row hr).2 blk hb x hx).2⟩
  have hrowsL : ∀ row ∈ (List.range (s.dims.length + 1)).map (fun c => s.actL.getD c []) ++ g.outer.map (·.2.1),
      ∀ k ∈ row, k < s.mats.length := by
    intro row hr k hk
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hr
      exact listGetD_rows hT.actL c k hk
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
      exact (hout o ho).1 k hk
  have hrowsR : ∀ row ∈ (List.range (s.dims.length + 1)).map (fun c => s.actR.getD c []) ++ g.outer.map (·.2.2),
      ∀ k ∈ row, k < s.mats.length := by
    intro row hr k hk
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hr
      exact listGetD_rows hT.actR c k hk
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
      exact (hout o ho).2 k hk
  refine ⟨⟨hN, h1, h2, h3, h4, h5, h6, h7, fun r hr t ht => ⟨h8 r hr t ht, ?_⟩⟩, hg, hT,
    ⟨hN, fun c i => listGetD2_lt hrowsL hN c i, fun c i => listGetD2_lt hrowsR hN c i,
      fun i => listGetD_lt hbas hN i⟩,
    ⟨hN, hT.swaps, hT.remPass, hrowsL, hrowsR, hT.eblocks⟩,
    fun e he => (h.catGens.2 e he).1, fun b hb => (h.bmaps b hb).2.2, fun t ht => (h.symGens t ht).1⟩
  obtain ⟨a, ha, he⟩ := List.mem_map.1 ((h.layRowKeys r hr).2 t ht)
  rw [← he]; exact h6 a ha

end FromVB1

/-! ### The rows of the layout -/

section Rows

open Cols OddPal

theorem tb_reqRowKeys {N : ℕ} {t : Shape} (ht : TablesBelow N t) {lay : Cols.ColsLayout} (hlay : LayBelow N lay)
    {leaves : List (List MTok × List ℕ)} (hl : ∀ kw ∈ leaves, TokBelow N kw.1) :
    ∀ x ∈ reqRowKeys t lay leaves, TokBelow N x.1 := by
  intro x hx
  simp only [reqRowKeys, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hx
  rcases hx with rfl | ((⟨a, ha, b, hb, rfl⟩ | ⟨cu, hcu, a, ha, rfl⟩) | ⟨kw, hkw, rfl⟩)
  · simp [emptyLhsC, hlay.eta]
  · exact tb_joinLhsC ht hlay.bas (hlay.cols a ha) (hlay.cols b hb)
  · exact tb_bendLhsC ht hlay.bas hlay.lits (hlay.cups cu hcu) (hlay.cols a ha)
  · simp [leafLhsC, tb_encLit ht hlay.lits hlay.eta, hl kw hkw]

end Rows



/-! ### The required identities and the requests -/

section Main

open Cols OddPal

variable {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay : Cols.ColsLayout} {dGr : ℕ}

theorem tablesBelow_congr {N : ℕ} {s t : Shape} (h : TablesBelow N s) (h1 : t.swaps = s.swaps)
    (h2 : t.remPass = s.remPass) (h3 : t.actL = s.actL) (h4 : t.actR = s.actR) (h5 : t.eblocks = s.eblocks) :
    TablesBelow N t :=
  ⟨h.pos, h1 ▸ h.swaps, h2 ▸ h.remPass, h3 ▸ h.actL, h4 ▸ h.actR, h5 ▸ h.eblocks⟩

theorem origGens_lt {N : ℕ} (hlay : LayBelow N lay) : ∀ e ∈ origGens lay, e.2.2 < N := by
  intro e he
  simp only [origGens, List.mem_append, List.mem_flatMap, List.mem_map] at he
  rcases he with ⟨r, hr, t, ht, a, ha, he⟩ | ⟨im, him, rfl⟩
  · split_ifs at he
    · simp only [List.mem_singleton] at he; subst he; exact (hlay.terms r hr t ht).1
    · simp at he
  · exact (hlay.images im him).1

theorem ids_slotEqIds {N : ℕ} (ht : TablesBelow N s) (hcat : ∀ e ∈ s.catGens, e.2.2 < N)
    (hbm : ∀ b ∈ s.bmaps, b.2.2.2 < N) (hsg : ∀ t ∈ s.symGens, t.2.2 < N) : IdsBelow N s.slotEqIds := by
  have hx : ∀ x ∈ s.sharpItems, x.2.2 < N := by
    intro x hx
    simp only [Shape.sharpItems, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    rcases hx with ((((⟨a, _, b, _, rfl⟩ | ⟨a, _, l, _, rfl⟩) | ⟨i, _, l, _, e, he, rfl⟩) | ⟨b, hb, hx⟩) |
      ⟨e, he, rfl⟩)
    · exact listGetD2_lt ht.swaps ht.pos a b
    · exact listGetD2_lt ht.remPass ht.pos a l
    · exact eblk_slot_lt ht he
    · split_ifs at hx
      · simp only [List.mem_singleton] at hx; subst hx; exact hbm b hb
      · simp at hx
    · exact hsg e he
  simp only [Shape.slotEqIds, ids_flatMap, ids_map]
  intro x hxm e he
  simp only [List.mem_filter] at he
  simp [hcat e he.1, hx x hxm]

theorem tb_oddPullW (hpal : (oddGensC ((cycOf c w).getD default)).length +
    2 * 2 ^ (((cycOf c w).getD default).1 + 1) ≤ s.mats.length) : TokBelow s.mats.length (oddPullW c w).1 := by
  unfold oddPullW
  rcases hc : cycOf c w with _ | cc
  · simp
  · rw [hc] at hpal
    simp only [Option.map_some, Option.getD_some] at hpal ⊢
    have : 0 < 2 ^ (cc.1 + 1) := by positivity
    exact tb_iotaTok fun i hi => by simp at hi; omega

theorem ids_oddMoreW {t : Shape} (ht : TablesBelow s.mats.length t) (hlb : LayBelow s.mats.length lay)
    (hpal : (oddGensC ((cycOf c w).getD default)).length +
      2 * 2 ^ (((cycOf c w).getD default).1 + 1) ≤ s.mats.length) :
    IdsBelow s.mats.length (oddMoreW c w t lay) := by
  unfold oddMoreW
  rcases hc : cycOf c w with _ | cc
  · simp
  · rw [hc] at hpal
    simp only [Option.map_some, Option.getD_some] at hpal ⊢
    exact ids_oddMore ht cc hpal hlb

theorem ids_slotIdsOf {N : ℕ} {ts : List MTok} (h : TokBelow N ts) : IdsBelow N (slotIdsOf N ts) := by
  simp only [slotIdsOf, ids_map, List.mem_range]
  intro k hk; simp [hk, h]

/-- **Every identity that validity asks for names slots of the shape**, on a certificate within rule (VB1), with
the encoding slots of the sorts after the palette and, without bridges, the slots of the blocks of the decoded span
below the number of the matrices. -/
theorem tokSlots_reqIdsAll (_hlay : s.layout Cols.ColsLayout = some lay) (h : VB1At c w s g lay dGr)
    (hpal : (oddGensC ((cycOf c w).getD default)).length +
      2 * 2 ^ (((cycOf c w).getD default).1 + 1) ≤ s.mats.length)
    (hblk : g.brg = [] → BlockSlotsBelow s lay) :
    ∀ e ∈ reqIdsAll c w s g lay, ∀ k ∈ tokSlots e.1 ++ tokSlots e.2, k < s.mats.length := by
  have hB := vb1Bounds h
  have hT : TablesBelow s.mats.length s.fillUniv := tablesBelow_congr hB.tab rfl rfl rfl rfl rfl
  have hTc : TablesBelow s.mats.length (colShape s.fillUniv g lay) :=
    tablesBelow_congr hB.outerTab rfl rfl rfl rfl rfl
  have hTl : TablesBelow s.mats.length (layShape s g) := by
    unfold layShape; split_ifs
    · exact hT
    · exact hB.outerTab
  have hrows : ∀ r ∈ lay.2.2.2.2, TokBelow s.mats.length r.1 := fun r hr =>
    tb_reqRowKeys hTl hB.layB (tb_oddLeafD _ hpal) _ ((h.layRowKeys r hr).1)
  have hpb := tb_oddPullW hpal
  suffices hI : IdsBelow s.mats.length (reqIdsAll c w s g lay) by
    intro e he k hk
    rcases List.mem_append.1 hk with hk | hk
    · exact tokSlots_iff.2 (hI e he).1 k hk
    · exact tokSlots_iff.2 (hI e he).2 k hk
  simp only [reqIdsAll, ids_append]
  refine ⟨⟨?_, ids_reqIdsGraded hB.ltab hB.gB⟩, ids_slotEqIds hT hB.cat hB.bmaps hB.symGens⟩
  split_ifs with hbr
  · have hk := hblk hbr
    simp only [reqIdsPlain, ids_append]
    exact ⟨⟨⟨ids_colIds hT hB.layB hrows hpb, ids_blkReq hT hB.layB hk.cols hk.dec⟩,
      ids_sizeReq hT hB.layB.bas⟩, ids_oddMoreW hT hB.layB hpal⟩
  · simp only [reqIdsBrg, ids_append, ids_flatMap, ids_cons, ids_nil, and_true]
    refine ⟨⟨⟨⟨⟨ids_colIds hTc hB.layB hrows hpb, ids_blkSz hTc hB.layB, by simp [colId, hB.layB.ell]⟩,
      ids_oddMoreW hTc hB.layB hpal⟩, fun e he => ids_rdIds hB.ltab _ _ (origGens_lt hB.layB e he)⟩,
      fun t ht => (ansTestsAll_below hB.ltab hB.gB lay (origGens_lt hB.layB) t ht).2⟩, fun e he => ?_⟩
    have := decEntsLay_below hB.ltab hB.gB hT lay hB.layB.bas hB.layB.ell hB.layB.cols e he
    have hm : s.fillUniv.mats.length = s.mats.length := rfl
    rw [hm]
    exact ⟨ids_slotIdsOf this.1, ids_slotIdsOf this.2⟩

/-- **Every request of the completed grading part names slots of the shape**, on a certificate within rule
(VB1). -/
theorem tokSlots_reqTable (hlay : s.layout Cols.ColsLayout = some lay) (h : VB1At c w s g lay dGr) :
    ∀ m ∈ reqTable s.fillUniv g, ∀ op ∈ m.drop 2, op.1 = 0 → op.2.1 < s.mats.length := by
  have hB := vb1Bounds h
  have hT : TablesBelow s.mats.length s.fillUniv := tablesBelow_congr hB.tab rfl rfl rfl rfl rfl
  have hl : s.fillUniv.layout Cols.ColsLayout = some lay := hlay
  have hM : TMsBelow s.mats.length (reqList s.fillUniv g) := by
    simp only [reqList, tms_append, hl, Option.elim]
    refine ⟨⟨tms_reqMems hB.ltab hB.gB hB.cat, ?_⟩, ?_⟩
    · simp only [tms_flatMap]
      intro a ha
      exact tms_ansMems hB.ltab hB.gB.lets hB.gB.wraps _ (hB.gB.ans a ha)
    · split_ifs
      · simp
      · simp only [tms_flatMap]
        intro t ht
        exact (ansTestsAll_below hB.ltab hB.gB lay (origGens_lt hB.layB) t ht).1
  intro m hm op hop h0
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
  simp only [packRequest, List.drop_succ_cons, List.drop_zero, List.mem_map] at hop
  obtain ⟨a, ha, rfl⟩ := hop
  exact hM x hx a ha h0



/-- The identities asked for by the checks with bridges other than those that the decoding slots read. -/
def reqIdsBrgFixed (c : SheetCode) (w : PrimCert) (s : Shape) (g : GPart) (lay : Cols.ColsLayout) : Ids :=
  Cols.colIds (colShape s g lay) lay (OddPal.oddPullW c w) ++
    (Cols.blkSz (colShape s g lay) lay ++ [colId lay.1.2.1 ((colShape s g lay).csz
      ((colShape s g lay).gl' ((colShape s g lay).canonG lay.toRows.2.2.1)))]) ++
    oddMoreW c w (colShape s g lay) lay ++
    (origGens lay).flatMap (fun e => rdIds (ltabOf s g) (olc e.1) (olc e.2.1) e.2.2) ++
    (ansTestsAll s g lay).flatMap Prod.snd

theorem reqIdsBrg_eq (s : Shape) : reqIdsBrg c w s g lay = reqIdsBrgFixed c w s g lay ++
    (decEntsLay s g lay).flatMap fun e => slotIdsOf s.mats.length e.2.2.1 ++ slotIdsOf s.mats.length e.2.2.2 := rfl

section Append

set_option smartUnfolding false

variable (t : Shape) (vs : List DSlot) (ids : List (List MTok × List MTok))

theorem univQ_appendSI' (u v : List ℕ) : (t.appendSI vs ids).univQ u v = t.univQ u v := by
  unfold Shape.univQ Shape.univN
  congr 1

theorem fillUniv_appendSI' : (t.appendSI vs ids).fillUniv = t.fillUniv.appendSI vs ids := by
  unfold Shape.fillUniv
  simp only [univQ_appendSI']
  rfl

theorem reqIdsPlain_appendSI : reqIdsPlain c w (t.appendSI vs ids) lay = reqIdsPlain c w t lay := rfl

theorem reqIdsGraded_appendSI : reqIdsGraded (t.appendSI vs ids) g = reqIdsGraded t g := rfl

theorem reqIdsBrgFixed_appendSI : reqIdsBrgFixed c w (t.appendSI vs ids) g lay = reqIdsBrgFixed c w t g lay := rfl

theorem decEntsLay_appendSI : decEntsLay (t.appendSI vs ids) g lay = decEntsLay t g lay := rfl

omit vs ids in
theorem rcode_odec' (k : ℕ) :
    t.rcode (t.odec k) = if k = 0 then 0 else if k - 1 < t.nrem then t.nsym + (k - 1) + 1 else 0 := by
  unfold Shape.odec; split_ifs <;> rfl

theorem slotEqIds_appendSI : (t.appendSI vs ids).slotEqIds = t.slotEqIds := by
  have h : ∀ u : Shape, ∀ k, u.rcode (u.odec k) = _ := fun u k => rcode_odec' u k
  unfold Shape.slotEqIds Shape.sharpItems
  simp only [h]
  rfl

end Append

/-- **The identities that validity asks for persist** when slots and further identities are appended to the
shape: only the identities that the decoding slots read range over the slots, and the slots of the shape stay. -/
theorem reqIdsAll_appendSI_sub (vs : List DSlot) (ids : List (List MTok × List MTok))
    (_hB : SlotsBelow s g s.mats.length) :
    ∀ e ∈ reqIdsAll c w s g lay, e ∈ reqIdsAll c w (s.appendSI vs ids) g lay := by
  intro e he
  unfold reqIdsAll at he ⊢
  rw [fillUniv_appendSI', reqIdsGraded_appendSI, slotEqIds_appendSI, reqIdsPlain_appendSI, reqIdsBrg_eq,
    reqIdsBrgFixed_appendSI, decEntsLay_appendSI]
  rw [reqIdsBrg_eq] at he
  have eM : (s.fillUniv.appendSI vs ids).mats.length = s.fillUniv.mats.length + vs.length := by
    rw [Shape.mats_appendSI]; simp
  rw [eM]
  have hsub : ∀ ts, ∀ x ∈ slotIdsOf s.fillUniv.mats.length ts, x ∈ slotIdsOf (s.fillUniv.mats.length + vs.length) ts := by
    intro ts x hx
    simp only [slotIdsOf, List.mem_map, List.mem_range] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨k, by omega, rfl⟩
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      split_ifs at he ⊢
      · exact he
      · rcases List.mem_append.1 he with he | he
        · exact List.mem_append_left _ he
        · refine List.mem_append_right _ ?_
          obtain ⟨d, hd, he⟩ := List.mem_flatMap.1 he
          refine List.mem_flatMap.2 ⟨d, hd, ?_⟩
          rcases List.mem_append.1 he with he | he
          · exact List.mem_append_left _ (hsub _ _ he)
          · exact List.mem_append_right _ (hsub _ _ he)
    · exact List.mem_append_left _ (List.mem_append_right _ he)
  · exact List.mem_append_right _ he

/-- A flat map of pointwise sublists is a sublist. -/
theorem flatMap_sublist_flatMap {α β : Type} {f g : α → List β} (h : ∀ x, (f x).Sublist (g x)) :
    ∀ l : List α, (l.flatMap f).Sublist (l.flatMap g)
  | [] => List.Sublist.slnil
  | x :: l => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h x).append (flatMap_sublist_flatMap h l)

/-- The identities that a decoding slot can read at fewer slots are among those at more slots. -/
theorem slotIdsOf_sublist {M m : ℕ} (ts : List MTok) : (slotIdsOf M ts).Sublist (slotIdsOf (M + m) ts) := by
  unfold slotIdsOf
  rw [List.range_add, List.map_append]
  exact List.sublist_append_left _ _

/-- **The identities that validity asks for at the appended shape contain those of the shape, in order.** -/
theorem reqIdsAll_appendSI_sublist (vs : List DSlot) (ids : List (List MTok × List MTok)) :
    (reqIdsAll c w s g lay).Sublist (reqIdsAll c w (s.appendSI vs ids) g lay) := by
  unfold reqIdsAll
  rw [fillUniv_appendSI', reqIdsGraded_appendSI, slotEqIds_appendSI, reqIdsPlain_appendSI, reqIdsBrg_eq,
    reqIdsBrg_eq, reqIdsBrgFixed_appendSI, decEntsLay_appendSI]
  have eM : (s.fillUniv.appendSI vs ids).mats.length = s.fillUniv.mats.length + vs.length := by
    rw [Shape.mats_appendSI]; simp
  rw [eM]
  refine List.Sublist.append (List.Sublist.append ?_ (List.Sublist.refl _)) (List.Sublist.refl _)
  split_ifs
  · exact List.Sublist.refl _
  · exact (List.Sublist.refl _).append (flatMap_sublist_flatMap (fun e =>
      (slotIdsOf_sublist _).append (slotIdsOf_sublist _)) _)

end Main

end SymPlGH.Paper.PrintedRows
