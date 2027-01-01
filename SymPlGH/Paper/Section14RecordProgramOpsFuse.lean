module

public import SymPlGH.Paper.Section14RecordProgramOpsM2Write
public import SymPlGH.Paper.Section14RecordMoveM2Op
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-!
# The items after the steps of a normal form, by machines (proof of Lemma 14.23)

Every step of a normal form changes the items of a reading one by one (`NormStep.fuse`): it keeps, renames or drops
each item. So the items after all the steps (`fuseSteps`) are the items each followed through the steps
(`fuseSteps_eq`), and a machine follows one item through the steps by a fold whose state is one item or none
(`fuseItemP`, `fuseItemsP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- **One step of a normal form on one item**: the item renamed, kept or dropped. -/
def NormStep.fuseOne : NormStep → RItem → Option RItem
  | .merge key k₁ k₂ _ _ P, it =>
      if it.key = k₁ ∧ it.side.isSome then some ⟨key, it.side, P⟩
      else if it.key = k₂ ∧ it.side.isSome then none else some it
  | .absorb key kc kr _ _ P, it =>
      if it.key = kc ∧ it.side = some false then some ⟨key, none, P⟩
      else if (it.key = kc ∧ it.side = some true) ∨ (it.key = kr ∧ it.side = none) then none else some it
  | .stub key _ _, it => if decide (it.key = key) && it.side.isSome then none else some it

theorem NormStep.fuse_eq (x : NormStep) (l : List RItem) : x.fuse l = l.filterMap x.fuseOne := by
  cases x with
  | merge key k₁ k₂ n₁ n₂ P => rfl
  | absorb key kc kr n m P => rfl
  | stub key p inv =>
      simp only [NormStep.fuse, NormStep.fuseOne]
      induction l with
      | nil => rfl
      | cons it l ih =>
          rw [List.filter_cons, List.filterMap_cons, ← ih]
          cases h : (decide (it.key = key) && it.side.isSome) <;>
            simp only [h, NormStep.fuseOne, Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true,
              ite_true, ite_false, Option.some.injEq]

/-- An item followed through a list of steps. -/
def fuseItem (steps : List NormStep) (it : RItem) : Option RItem :=
  steps.foldl (fun o x => o.bind x.fuseOne) (some it)

theorem foldl_bind_none (steps : List NormStep) :
    steps.foldl (fun o x => o.bind x.fuseOne) none = none := by
  induction steps with
  | nil => rfl
  | cons x xs ih => simpa using ih

theorem foldl_bind_eq (steps : List NormStep) (o : Option RItem) :
    steps.foldl (fun o x => o.bind x.fuseOne) o = o.bind (fuseItem steps) := by
  cases o with
  | none => simp [foldl_bind_none]
  | some it => rfl

/-- **The items after the steps are the items each followed through the steps.** -/
theorem fuseSteps_eq : ∀ (steps : List NormStep) (l : List RItem), fuseSteps steps l = l.filterMap (fuseItem steps)
  | [], l => by
      have : fuseItem [] = some := rfl
      simp [fuseSteps, this]
  | x :: xs, l => by
      have h := fuseSteps_eq xs (x.fuse l)
      unfold fuseSteps at h ⊢
      rw [List.foldl_cons, h, NormStep.fuse_eq, List.filterMap_filterMap]
      congr 1; funext it
      simp only [fuseItem, List.foldl_cons, Option.bind_some]
      rw [foldl_bind_eq]

/-! ## The machines -/

open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run eqP eqP_run bandProgram bandProgram_run borProgram borProgram_run flatMapWithProgram
  flatMapWithProgram_run entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run isNatProgram isNatProgram_run notP notP_run
  boundedFold boundedFold_run)

/-- The input of one step on one item. -/
abbrev FuseIn := Option RItem × NormStep

/-- The encoding of the input of one step on one item. -/
abbrev fuseInBits : BitEncoding FuseIn := prodBitEncoding (optionBitEncoding ritemBits) normStepBits

namespace Fuse

/-- The item. -/
def fuItP : Program FuseIn RItem fuseInBits ritemBits :=
  (optionGetD ritemBits ⟨0, none, 0⟩).comp (projectFirst _ normStepBits)
/-- The fields of the item. -/
def fuItF : Program FuseIn (ℕ × Option Bool × ℕ) fuseInBits
    (prodBitEncoding NB (prodBitEncoding (optionBitEncoding BB) NB)) :=
  (injOutP _ RItem.toFields RItem.toFields_injective).comp fuItP
/-- The key of the item. -/
def fuKeyP : Program FuseIn ℕ fuseInBits NB := (projectFirst NB _).comp fuItF
/-- The side of the item. -/
def fuSideP : Program FuseIn (Option Bool) fuseInBits (optionBitEncoding BB) :=
  (projectFirst _ NB).comp ((projectSecond NB _).comp fuItF)
/-- The fields of the step. -/
def fuStF : Program FuseIn (ℕ × List ℕ) fuseInBits (prodBitEncoding NB LNB) :=
  (injOutP _ NormStep.fields NormStep.fields_injective).comp (projectSecond _ normStepBits)
/-- The kind of the step. -/
def fuKindP : Program FuseIn ℕ fuseInBits NB := (projectFirst NB LNB).comp fuStF
/-- A number of the step. -/
def fuFP (j : ℕ) : Program FuseIn ℕ fuseInBits NB := getDP (natProgram j) ((projectSecond NB LNB).comp fuStF) 0
/-- The item is present. -/
def fuPresentP : Program FuseIn Bool fuseInBits BB := (optionIsSome ritemBits).comp (projectFirst _ normStepBits)
/-- The side is present. -/
def fuSidedP : Program FuseIn Bool fuseInBits BB := (optionIsSome BB).comp fuSideP
/-- The side is the given one. -/
def fuSideIsP (b : Option Bool) : Program FuseIn Bool fuseInBits BB :=
  match b with
  | none => notP fuSidedP
  | some b => bandProgram fuSidedP (if b then (optionGetD BB false).comp fuSideP else notP ((optionGetD BB true).comp fuSideP))

/-- An item as a present value. -/
def fuSomeIt (k : Program FuseIn ℕ fuseInBits NB) (s : Program FuseIn (Option Bool) fuseInBits (optionBitEncoding BB))
    (p : Program FuseIn ℕ fuseInBits NB) : Program FuseIn (Option RItem) fuseInBits (optionBitEncoding ritemBits) :=
  (optionSome ritemBits).comp (ritemP k s p)
/-- No item. -/
def fuNoIt : Program FuseIn (Option RItem) fuseInBits (optionBitEncoding ritemBits) := constant _ _ none
/-- The item kept. -/
def fuKeepIt : Program FuseIn (Option RItem) fuseInBits (optionBitEncoding ritemBits) := projectFirst _ normStepBits

@[simp] theorem fuItP_run (o : Option RItem) (x : NormStep) : fuItP.run (o, x) = o.getD ⟨0, none, 0⟩ := by
  simp [fuItP]
@[simp] theorem fuKeyP_run (it : RItem) (x : NormStep) : fuKeyP.run (some it, x) = it.key := rfl
@[simp] theorem fuSideP_run (it : RItem) (x : NormStep) : fuSideP.run (some it, x) = it.side := rfl
@[simp] theorem fuKindP_run (o : Option RItem) (x : NormStep) : fuKindP.run (o, x) = x.fields.1 := rfl
@[simp] theorem fuFP_run (j : ℕ) (o : Option RItem) (x : NormStep) : (fuFP j).run (o, x) = x.fields.2.getD j 0 := by
  simp [fuFP, fuStF]; rfl
@[simp] theorem fuPresentP_run (o : Option RItem) (x : NormStep) : fuPresentP.run (o, x) = o.isSome := rfl
@[simp] theorem fuSidedP_run (it : RItem) (x : NormStep) : fuSidedP.run (some it, x) = it.side.isSome := rfl
@[simp] theorem fuSomeIt_run (k : Program FuseIn ℕ fuseInBits NB)
    (s : Program FuseIn (Option Bool) fuseInBits (optionBitEncoding BB)) (p : Program FuseIn ℕ fuseInBits NB)
    (j : FuseIn) : (fuSomeIt k s p).run j = some ⟨k.run j, s.run j, p.run j⟩ := rfl
@[simp] theorem fuNoIt_run (j : FuseIn) : fuNoIt.run j = none := rfl
@[simp] theorem fuKeepIt_run (j : FuseIn) : fuKeepIt.run j = j.1 := rfl

/-- **One step on one item, by a machine** (nothing stays nothing). -/
def fuStepP : Program FuseIn (Option RItem) fuseInBits (optionBitEncoding ritemBits) :=
  ifProgram (notP fuPresentP) fuNoIt
    (ifProgram (isNatProgram fuKindP 1)
      (ifProgram (bandProgram (eqP fuKeyP (fuFP 1)) fuSidedP) (fuSomeIt (fuFP 0) fuSideP (fuFP 5))
        (ifProgram (bandProgram (eqP fuKeyP (fuFP 2)) fuSidedP) fuNoIt fuKeepIt))
    (ifProgram (isNatProgram fuKindP 2)
      (ifProgram (bandProgram (eqP fuKeyP (fuFP 1)) (fuSideIsP (some false))) (fuSomeIt (fuFP 0) (constant _ _ none) (fuFP 5))
        (ifProgram (borProgram (bandProgram (eqP fuKeyP (fuFP 1)) (fuSideIsP (some true))) (bandProgram (eqP fuKeyP (fuFP 2)) (fuSideIsP none))) fuNoIt
          fuKeepIt))
      (ifProgram (bandProgram (eqP fuKeyP (fuFP 0)) fuSidedP) fuNoIt fuKeepIt)))

theorem fuStepP_run (o : Option RItem) (x : NormStep) : fuStepP.run (o, x) = o.bind x.fuseOne := by
  cases o with
  | none => simp [fuStepP]
  | some it =>
      obtain ⟨k, s, p⟩ := it
      have hs : ∀ b : Option Bool, (fuSideIsP b).run (some ⟨k, s, p⟩, x) = decide (s = b) := by
        intro b
        cases b with
        | none => cases s <;> simp [fuSideIsP]
        | some b => cases b <;> cases s with
          | none => simp [fuSideIsP]
          | some c => cases c <;> simp [fuSideIsP]
      cases x with
      | merge key k₁ k₂ n₁ n₂ P =>
          simp only [fuStepP, ifProgram_run, notP_run, fuPresentP_run, Option.isSome_some, Bool.not_true, fuKindP_run,
            isNatProgram_run, bandProgram_run, eqP_run, fuKeyP_run, fuFP_run, fuSidedP_run, NormStep.fields]
          simp [NormStep.fuseOne, NormStep.fields]
          try (split_ifs <;> simp_all)
      | absorb key kc kr n m P =>
          simp only [fuStepP, ifProgram_run, notP_run, fuPresentP_run, Option.isSome_some, Bool.not_true, fuKindP_run,
            isNatProgram_run, bandProgram_run, borProgram_run, eqP_run, fuKeyP_run, fuFP_run, hs, NormStep.fields]
          simp [NormStep.fuseOne, NormStep.fields]
          try (split_ifs <;> simp_all)
      | stub key p' inv =>
          simp only [fuStepP, ifProgram_run, notP_run, fuPresentP_run, Option.isSome_some, Bool.not_true, fuKindP_run,
            isNatProgram_run, bandProgram_run, eqP_run, fuKeyP_run, fuFP_run, fuSidedP_run, NormStep.fields]
          simp [NormStep.fuseOne, NormStep.fields]
          try (split_ifs <;> simp_all)

end Fuse

/-! ## One item through the steps -/

/-- The numbers of an item have at most `X` bits. -/
def ItemBits (X : ℕ) (it : RItem) : Prop := NB.size it.key ≤ X ∧ NB.size it.node ≤ X

theorem fuseOne_bits {X : ℕ} {it : RItem} {x : NormStep} (hit : ItemBits X it) (hx : ∀ y ∈ x.fields.2, NB.size y ≤ X) :
    ∀ it' ∈ x.fuseOne it, ItemBits X it' := by
  intro it' h
  cases x with
  | merge key k₁ k₂ n₁ n₂ P =>
      simp only [NormStep.fuseOne] at h
      split_ifs at h <;> simp at h <;> subst h
      · exact ⟨hx key (by simp [NormStep.fields]), hx P (by simp [NormStep.fields])⟩
      · exact hit
  | absorb key kc kr n m P =>
      simp only [NormStep.fuseOne] at h
      split_ifs at h <;> simp at h <;> subst h
      · exact ⟨hx key (by simp [NormStep.fields]), hx P (by simp [NormStep.fields])⟩
      · exact hit
  | stub key p inv =>
      simp only [NormStep.fuseOne] at h
      split_ifs at h <;> simp at h; subst h; exact hit

theorem foldl_bits {X : ℕ} : ∀ (steps : List NormStep) (o : Option RItem), (∀ it ∈ o, ItemBits X it) →
    (∀ x ∈ steps, ∀ y ∈ x.fields.2, NB.size y ≤ X) →
    ∀ it ∈ steps.foldl (fun o x => o.bind x.fuseOne) o, ItemBits X it
  | [], o, h, _ => h
  | x :: xs, o, h, hs => by
      rw [List.foldl_cons]
      refine foldl_bits xs _ ?_ fun y hy => hs y (List.mem_cons_of_mem _ hy)
      intro it hit
      cases o with
      | none => simp at hit
      | some it₀ =>
          simp only [Option.bind_some] at hit
          exact fuseOne_bits (h it₀ rfl) (hs x (List.mem_cons_self ..)) it hit

theorem item_size_le {X : ℕ} {it : RItem} (h : ItemBits X it) : ritemBits.size it ≤ 3 * X + 6 := by
  obtain ⟨k, s, p⟩ := it
  obtain ⟨h1, h2⟩ := h
  have e : ritemBits.size ⟨k, s, p⟩ = (prodBitEncoding NB (prodBitEncoding (optionBitEncoding BB) NB)).size (k, s, p) :=
    rfl
  rw [e, prodBitEncoding_size, prodBitEncoding_size]
  have : (optionBitEncoding BB).size s ≤ 2 := by cases s <;> simp [boolBitEncoding_size]
  simp only at h1 h2 this ⊢
  omega

/-- **One item followed through the steps, by a machine.** -/
def fuseItemP : Program (RItem × List NormStep) (Option RItem) (prodBitEncoding ritemBits (listBitEncoding normStepBits))
    (optionBitEncoding ritemBits) :=
  (boundedFold (optionBitEncoding ritemBits) normStepBits Fuse.fuStepP none 10 1).comp
    (((optionSome ritemBits).comp (projectFirst _ _)).fanout (projectSecond _ _))

theorem fuseItemP_run (it : RItem) (steps : List NormStep) : fuseItemP.run (it, steps) = fuseItem steps it := by
  have he : (fun s x => Fuse.fuStepP.run (s, x)) = fun (o : Option RItem) (x : NormStep) => o.bind x.fuseOne := by
    funext o x; exact Fuse.fuStepP_run o x
  simp only [fuseItemP, Program.comp_run, Function.comp_apply, Program.fanout_run, optionSome_run,
    projectFirst_run, projectSecond_run]
  rw [boundedFold_run, he]
  · rfl
  intro consumed remaining hsplit
  set sz := (prodBitEncoding (optionBitEncoding ritemBits) (listBitEncoding normStepBits)).size (some it, steps)
  have hsz : sz = 2 * (ritemBits.size it + 1) + 1 + (listBitEncoding normStepBits).size steps := by
    simp [sz, prodBitEncoding_size]
  have hit : ItemBits sz it := by
    obtain ⟨k, s, p⟩ := it
    have e : ritemBits.size ⟨k, s, p⟩ =
        (prodBitEncoding NB (prodBitEncoding (optionBitEncoding BB) NB)).size (k, s, p) := rfl
    have := e ▸ (show ritemBits.size ⟨k, s, p⟩ ≤ ritemBits.size ⟨k, s, p⟩ from le_rfl)
    rw [e, prodBitEncoding_size, prodBitEncoding_size] at hsz
    exact ⟨by simp only at hsz ⊢; omega, by simp only at hsz ⊢; omega⟩
  have hst : ∀ x ∈ consumed, ∀ y ∈ x.fields.2, NB.size y ≤ sz := by
    intro x hx y hy
    have h1 : normStepBits.size x ≤ (listBitEncoding normStepBits).size steps :=
      elementSize_le_listBitEncodingSize normStepBits (hsplit ▸ List.mem_append_left _ hx)
    have h2 : normStepBits.size x = (prodBitEncoding NB LNB).size x.fields := rfl
    have h3 := elementSize_le_listBitEncodingSize natBitEncoding hy
    rw [prodBitEncoding_size] at h2
    change NB.size y ≤ LNB.size x.fields.2 at h3
    omega
  have hb := foldl_bits consumed (some it) (fun i h => by simp at h; exact h ▸ hit) hst
  have hsa : TM2ThreadedListFold.stateAfter Fuse.fuStepP.run (some it) consumed =
      consumed.foldl (fun o x => o.bind x.fuseOne) (some it) := by
    simp only [TM2ThreadedListFold.stateAfter, Fuse.fuStepP_run]
  rw [hsa]
  rcases h : consumed.foldl (fun o x => o.bind x.fuseOne) (some it) with _ | it'
  · rw [h]; simp; omega
  · have := item_size_le (hb it' (by rw [h]; rfl))
    rw [h, optionBitEncoding_size_some]
    simp only [pow_one]
    omega

/-- **The items after the steps, by a machine.** -/
def fuseItemsP {I : Type} {eI : BitEncoding I} (steps : Program I (List NormStep) eI (listBitEncoding normStepBits))
    (l : Program I (List RItem) eI (listBitEncoding ritemBits)) : Program I (List RItem) eI (listBitEncoding ritemBits) :=
  let o := fuseItemP.comp ((entProgram ritemBits).fanout (inProgram steps))
  flatMapWithProgram l (ifProgram ((optionIsSome ritemBits).comp o) (singleProgram ((optionGetD ritemBits ⟨0, none, 0⟩).comp o))
    (constant _ _ []))

theorem fuseItemsP_run {I : Type} {eI : BitEncoding I}
    (steps : Program I (List NormStep) eI (listBitEncoding normStepBits))
    (l : Program I (List RItem) eI (listBitEncoding ritemBits)) (i : I) :
    (fuseItemsP steps l).run i = fuseSteps (steps.run i) (l.run i) := by
  rw [fuseSteps_eq]
  simp only [fuseItemsP, flatMapWithProgram_run, ifProgram_run, Program.comp_run, Function.comp_apply, Program.fanout_run,
    entProgram_run, inProgram_run, fuseItemP_run, optionIsSome_run, singleProgram_run, optionGetD_run, constant_run]
  induction l.run i with
  | nil => rfl
  | cons it l ih =>
      rw [List.flatMap_cons, List.filterMap_cons, ih]
      cases fuseItem (steps.run i) it <;> rfl

end SymPlGH.Paper.Section14Record
