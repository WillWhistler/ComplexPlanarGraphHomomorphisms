module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramTemplates
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold

/-!
# The nodes below the content of the plane, as a program (Section 14.10)

The expansion `D⁺` is the expansion of the content of the plane, and it reads only the nodes below it. The nodes
below a node are marked by one pass over the nodes from the last (`marks`), since every node refers only to earlier
nodes: a marked node marks the nodes it refers to. The marked nodes lie below the node (`marks_subset_below`), and
they are closed under the references (`marks_closed`). Where the nodes below the node are distinct, every node is
referred to at most once by the marked nodes (`count_marked_refs_le`), since the references of the nodes below a node
are the nodes below it but itself (`below_flatMap_refs_perm`). A fold that appends one value per node from the earlier
values gives the same values at the marked nodes when it gives the same values at their references
(`snocFold_agree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run idxOfProgram idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run ltP ltP_run isNatProgram
  isNatProgram_run)

/-! ## Folds that append one value per entry -/

section Snoc

variable {α β : Type}

/-- **The fold that appends, for every entry, a value computed from the values so far.** -/
def snocFold (step : List β → α → β) (acc : List β) (xs : List α) : List β :=
  xs.foldl (fun a x => a ++ [step a x]) acc

theorem snocFold_cons (step : List β → α → β) (acc : List β) (x : α) (xs : List α) :
    snocFold step acc (x :: xs) = snocFold step (acc ++ [step acc x]) xs := rfl

theorem length_snocFold (step : List β → α → β) : ∀ (acc : List β) (xs : List α),
    (snocFold step acc xs).length = acc.length + xs.length
  | acc, [] => rfl
  | acc, x :: xs => by
      rw [snocFold_cons, length_snocFold step _ xs]
      simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]
      omega

theorem snocFold_getD_lt (step : List β → α → β) (d : β) : ∀ (acc : List β) (xs : List α) (j : ℕ),
    j < acc.length → (snocFold step acc xs).getD j d = acc.getD j d
  | acc, [], j, _ => rfl
  | acc, x :: xs, j, hj => by
      rw [snocFold_cons, snocFold_getD_lt step d _ xs j (by simp only [List.length_append, List.length_singleton]; omega)]
      exact List.getD_append _ _ _ _ hj

/-- **A fold that appends one value per entry gives the same values at the marked entries** where the steps at the
marked entries agree whenever the values at their references (earlier, marked entries) agree. -/
theorem snocFold_agree (step step' : List β → α → β) (M : ℕ → Prop) (D : ℕ → List ℕ) (d : β)
    (hD : ∀ k, M k → ∀ j ∈ D k, j < k ∧ M j) :
    ∀ (xs xs' : List α) (acc acc' : List β), xs.length = xs'.length → acc.length = acc'.length →
      (∀ j < acc.length, M j → acc.getD j d = acc'.getD j d) →
      (∀ k (hk : k < xs.length) (hk' : k < xs'.length), M (acc.length + k) →
        ∀ a a' : List β, a.length = acc.length + k → a'.length = acc.length + k →
          (∀ j ∈ D (acc.length + k), a.getD j d = a'.getD j d) → step a xs[k] = step' a' xs'[k]) →
      ∀ j < acc.length + xs.length, M j → (snocFold step acc xs).getD j d = (snocFold step' acc' xs').getD j d
  | [], [], acc, acc', _, _, h0, _, j, hj, hm => by simpa [snocFold] using h0 j (by simpa using hj) hm
  | [], _ :: _, _, _, hl, _, _, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _, _, _, _ => by simp at hl
  | x :: xs, x' :: xs', acc, acc', hl, hacc, h0, hs, j, hj, hm => by
      rw [snocFold_cons, snocFold_cons]
      have hx : M acc.length → step acc x = step' acc' x' := by
        intro hma
        have := hs 0 (by simp) (by simp) (by simpa using hma) acc acc' (by simp) (by simp [hacc])
          (fun i hi => by
            obtain ⟨hlt, hmi⟩ := hD _ (by simpa using hma) i (by simpa using hi)
            exact h0 i (by simpa using hlt) hmi)
        simpa using this
      apply snocFold_agree step step' M D d hD xs xs' _ _ (by simpa using hl) (by simp [hacc])
      · intro i hi hmi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < acc.length
        · rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ (by omega)]
          exact h0 i hlt hmi
        · have hi' : i = acc.length := by omega
          subst hi'
          rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ (by omega)]
          simp [hacc, hx hmi]
      · intro k hk hk' hmk a a' ha ha' hag
        have := hs (k + 1) (by simpa using hk) (by simpa using hk') (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hmk)
          a a' (by simp at ha; omega) (by simp at ha'; omega)
          (by intro i hi; exact hag i (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hi))
        simpa using this
      · simp only [List.length_append, List.length_singleton]; simp at hj; omega
      · exact hm

end Snoc

/-! ## Marking the nodes below a node -/

section Marks

variable (refsOf : ℕ → List ℕ)

/-- One step of the marking: a marked node marks the nodes it refers to. -/
def markStep (st : List ℕ) (k : ℕ) : List ℕ := if k ∈ st then st ++ refsOf k else st

/-- **The marking of the nodes below `root`**, over the nodes below `m`, from the last. -/
def marks (m root : ℕ) : List ℕ := (List.range m).reverse.foldl (markStep refsOf) [root]

theorem range_succ_reverse (m : ℕ) : (List.range (m + 1)).reverse = m :: (List.range m).reverse := by
  rw [List.range_succ, List.reverse_append]; rfl

theorem marks_foldl_succ (m : ℕ) (st : List ℕ) :
    (List.range (m + 1)).reverse.foldl (markStep refsOf) st =
      (List.range m).reverse.foldl (markStep refsOf) (markStep refsOf st m) := by
  rw [range_succ_reverse, List.foldl_cons]

theorem markStep_sub (st : List ℕ) (k : ℕ) : st ⊆ markStep refsOf st k := by
  unfold markStep; split_ifs <;> simp

theorem marks_mono : ∀ (m : ℕ) (st : List ℕ), st ⊆ (List.range m).reverse.foldl (markStep refsOf) st
  | 0, st => by simp
  | m + 1, st => by
      rw [marks_foldl_succ]
      exact List.Subset.trans (markStep_sub refsOf st m) (marks_mono m _)

theorem marks_origin : ∀ (m : ℕ) (st : List ℕ) (x : ℕ), x ∈ (List.range m).reverse.foldl (markStep refsOf) st →
    x ∈ st ∨ ∃ k < m, x ∈ refsOf k
  | 0, st, x, h => by simpa using h
  | m + 1, st, x, h => by
      rw [marks_foldl_succ] at h
      rcases marks_origin m _ x h with h | ⟨k, hk, hx⟩
      · unfold markStep at h
        split_ifs at h
        · rcases List.mem_append.mp h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨m, by omega, h⟩
        · exact Or.inl h
      · exact Or.inr ⟨k, by omega, hx⟩

/-- **The marking is closed under the references** where every node refers only to earlier nodes. -/
theorem marks_closed (hb : ∀ k, ∀ a ∈ refsOf k, a < k) : ∀ (m : ℕ) (st : List ℕ) (k : ℕ), k < m →
    k ∈ (List.range m).reverse.foldl (markStep refsOf) st → refsOf k ⊆ (List.range m).reverse.foldl (markStep refsOf) st
  | 0, _, _, hk, _ => by omega
  | m + 1, st, k, hk, h => by
      rw [marks_foldl_succ] at h ⊢
      by_cases hkm : k < m
      · exact marks_closed hb m _ k hkm h
      · have hkm' : k = m := by omega
        subst hkm'
        have hin : k ∈ markStep refsOf st k := by
          rcases marks_origin refsOf k _ k h with h | ⟨k', hk', hx⟩
          · exact h
          · exact absurd (hb k' k hx) (by omega)
        have hst : k ∈ st := by
          unfold markStep at hin
          split_ifs at hin with hc
          · exact hc
          · exact hin
        have : refsOf k ⊆ markStep refsOf st k := by
          unfold markStep; rw [if_pos hst]; intro a ha; simp [ha]
        exact List.Subset.trans this (marks_mono refsOf k _)

/-- **The marking stays inside a set closed under the references.** -/
theorem marks_subset (S : List ℕ) : ∀ (m : ℕ) (st : List ℕ), st ⊆ S → (∀ k < m, k ∈ S → refsOf k ⊆ S) →
    (List.range m).reverse.foldl (markStep refsOf) st ⊆ S
  | 0, st, h, _ => by simpa using h
  | m + 1, st, h, hS => by
      rw [marks_foldl_succ]
      apply marks_subset S m _ _ (fun k hk => hS k (by omega))
      unfold markStep
      split_ifs with hc
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact h ha
        · exact hS m (by omega) (h hc) ha
      · exact h

theorem root_mem_marks (m root : ℕ) : root ∈ marks refsOf m root :=
  marks_mono refsOf m [root] (by simp)

end Marks

/-! ## The nodes below a node -/

section Below

variable (r : Record)

/-- The references of a node of the expressions (none beyond the nodes). -/
abbrev Record.nodeRefs (k : ℕ) : List ℕ := (r.exprs.getD k (.cup 0)).refs

theorem below_succ (F i : ℕ) : r.below (F + 1) i = i :: (r.nodeRefs i).flatMap (r.below F) := rfl

/-- **The nodes below a node are closed under the references** where every node refers to earlier nodes and the
fuel exceeds the node. -/
theorem below_closed (hb : ∀ k, ∀ a ∈ r.nodeRefs k, a < k) : ∀ (F i : ℕ), (i < F ∨ r.nodeRefs i = []) →
    ∀ x ∈ r.below F i, r.nodeRefs x ⊆ r.below F i
  | 0, _, _, x, hx => by simp [Record.below] at hx
  | F + 1, i, hi, x, hx => by
      rw [below_succ] at hx ⊢
      rcases List.mem_cons.mp hx with rfl | hx
      · intro y hy
        have hyF : y < F := by
          rcases hi with hi | hi
          · have := hb x y hy; omega
          · simp [hi] at hy
        apply List.mem_cons_of_mem
        apply List.mem_flatMap.mpr
        refine ⟨y, hy, ?_⟩
        obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
        rw [below_succ]; simp
      · obtain ⟨z, hz, hxz⟩ := List.mem_flatMap.mp hx
        have hzF : z < F := by
          rcases hi with hi | hi
          · have := hb i z hz; omega
          · simp [hi] at hz
        intro y hy
        apply List.mem_cons_of_mem
        exact List.mem_flatMap.mpr ⟨z, hz, below_closed hb F z (Or.inl hzF) x hxz hy⟩

theorem flatMap_cons_perm {γ : Type} (g : ℕ → List γ) (h : ℕ → γ) : ∀ l : List ℕ,
    (l.flatMap fun z => h z :: g z).Perm (l.map h ++ l.flatMap g)
  | [] => List.Perm.refl _
  | z :: l => by
      simp only [List.flatMap_cons, List.map_cons, List.cons_append]
      apply List.Perm.cons
      have := flatMap_cons_perm g h l
      exact (List.Perm.append_left (g z) this).trans (List.perm_append_comm_assoc _ _ _).symm

/-- **The references of the nodes below a node are the nodes below it but itself**, where the fuel exceeds the
node and every node refers to earlier nodes. -/
theorem below_flatMap_refs_perm (hb : ∀ k, ∀ a ∈ r.nodeRefs k, a < k) : ∀ (F i : ℕ), (i < F ∨ r.nodeRefs i = []) →
    ((r.below F i).flatMap r.nodeRefs).Perm (r.below F i).tail
  | 0, _, _ => by simp [Record.below]
  | F + 1, i, hi => by
      rw [below_succ]
      simp only [List.flatMap_cons, List.tail_cons]
      rcases hi with hi | hi
      · have hz : ∀ z ∈ r.nodeRefs i, z < F := fun z hz => by have := hb i z hz; omega
        rw [List.flatMap_assoc]
        have h1 : ((r.nodeRefs i).flatMap fun z => (r.below F z).flatMap r.nodeRefs).Perm
            ((r.nodeRefs i).flatMap fun z => (r.below F z).tail) :=
          List.Perm.flatMap_left _ fun z hzm => below_flatMap_refs_perm hb F z (Or.inl (hz z hzm))
        have h2 : ((r.nodeRefs i).flatMap (r.below F)) = (r.nodeRefs i).flatMap fun z => z :: (r.below F z).tail := by
          apply List.flatMap_congr
          intro z hzm
          obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by have := hz z hzm; omega⟩
          rfl
        rw [h2]
        refine (List.Perm.append_left _ h1).trans ?_
        have := flatMap_cons_perm (fun z => (r.below F z).tail) id (r.nodeRefs i)
        simpa using this.symm
      · simp [hi]

theorem count_flatMap_sublist {γ : Type} [BEq γ] (f : ℕ → List γ) (a : γ) {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) :
    (l₁.flatMap f).count a ≤ (l₂.flatMap f).count a := by
  induction h with
  | slnil => exact le_rfl
  | cons x _ ih => rw [List.flatMap_cons, List.count_append]; omega
  | cons_cons x _ ih => rw [List.flatMap_cons, List.flatMap_cons, List.count_append, List.count_append]; omega

theorem count_flatMap_subperm {γ : Type} [BEq γ] (f : ℕ → List γ) (a : γ) {l₁ l₂ : List ℕ} (h : l₁.Subperm l₂) :
    (l₁.flatMap f).count a ≤ (l₂.flatMap f).count a := by
  obtain ⟨l, hp, hs⟩ := h
  rw [← (List.Perm.flatMap_right f hp).count_eq]
  exact count_flatMap_sublist f a hs

/-- **Where the nodes below `root` are distinct, the marked nodes refer to every node at most once.** -/
theorem count_marked_refs_le (hb : ∀ k, ∀ a ∈ r.nodeRefs k, a < k) (root : ℕ)
    (hnd : (r.below (r.exprs.length + 1) root).Nodup) (j : ℕ) :
    (((List.range r.exprs.length).filter fun k => k ∈ marks r.nodeRefs r.exprs.length root).flatMap r.nodeRefs).count j
      ≤ 1 := by
  set n := r.exprs.length
  set L := r.below (n + 1) root
  have hroot : root < n + 1 ∨ r.nodeRefs root = [] := by
    by_cases h : root < n + 1
    · exact Or.inl h
    · right
      simp only [Record.nodeRefs]
      rw [List.getD_eq_default _ _ (by omega)]
      rfl
  have hsub : marks r.nodeRefs n root ⊆ L := by
    apply marks_subset
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      simp [L, below_succ]
    · intro k _ hk
      exact below_closed r hb (n + 1) root hroot k hk
  have hM : ((List.range n).filter fun k => k ∈ marks r.nodeRefs n root).Subperm L := by
    apply List.Nodup.subperm
    · exact (List.nodup_range).filter _
    · intro k hk
      simp only [List.mem_filter, decide_eq_true_eq] at hk
      exact hsub hk.2
  have h1 := count_flatMap_subperm r.nodeRefs j hM
  have h2 : (L.flatMap r.nodeRefs).count j = L.tail.count j :=
    (below_flatMap_refs_perm r hb (n + 1) root hroot).count_eq j
  have h3 : L.tail.count j ≤ L.count j := by
    rcases hL : L with _ | ⟨x, t⟩
    · simp
    · simp only [List.tail_cons, List.count_cons]; omega
  have h4 := List.nodup_iff_count_le_one.mp hnd j
  omega

end Below

/-! ## The program of the marking -/

section MarkProg

/-- **One step of the marking**, on a node with its references. -/
def markStepE (st : List ℕ) (e : ℕ × List ℕ) : List ℕ := if e.1 ∈ st then st ++ e.2 else st

theorem foldl_markStepE (refsOf : ℕ → List ℕ) (l : List ℕ) (st : List ℕ) :
    (l.map fun k => (k, refsOf k)).foldl markStepE st = l.foldl (markStep refsOf) st := by
  induction l generalizing st with
  | nil => rfl
  | cons k l ih => simp only [List.map_cons, List.foldl_cons]; exact ih _

/-- Whether a number is in a list. -/
def memP {I : Type} {eI : BitEncoding I} (x : Program I ℕ eI NB) (l : Program I (List ℕ) eI LNB) :
    Program I Bool eI BB :=
  ltP (idxOfProgram x l) (lengthProgram l)

@[simp] theorem memP_run {I : Type} {eI : BitEncoding I} (x : Program I ℕ eI NB) (l : Program I (List ℕ) eI LNB)
    (i : I) : (memP x l).run i = decide (x.run i ∈ l.run i) := by
  simp [memP, List.idxOf_lt_length_iff]

/-- **One step of the marking**, as a program. -/
def markStepP : Program (List ℕ × (ℕ × List ℕ)) (List ℕ) (prodBitEncoding LNB (prodBitEncoding NB LNB)) LNB :=
  let st := projectFirst LNB (prodBitEncoding NB LNB)
  let k := (projectFirst NB LNB).comp (projectSecond LNB (prodBitEncoding NB LNB))
  let rs := (projectSecond NB LNB).comp (projectSecond LNB (prodBitEncoding NB LNB))
  ifProgram (memP k st) (appP st rs) st

@[simp] theorem markStepP_run (st : List ℕ) (e : ℕ × List ℕ) : markStepP.run (st, e) = markStepE st e := by
  by_cases h : e.1 ∈ st <;> simp [markStepP, markStepE, h]

theorem markStepP_size (st : List ℕ) (e : ℕ × List ℕ) :
    LNB.size (markStepP.run (st, e)) ≤ LNB.size st + 1 * (prodBitEncoding NB LNB).size e + 0 := by
  rw [markStepP_run, prodBitEncoding_size]
  unfold markStepE
  split_ifs
  · have : LNB.size (st ++ e.2) ≤ LNB.size st + LNB.size e.2 := lsize_append_le natBitEncoding st e.2
    omega
  · omega

/-- **The marking**, as a program: the fold of the marking steps from the list of the first node. -/
def markFoldP : Program (List ℕ × List (ℕ × List ℕ)) (List ℕ)
    (prodBitEncoding LNB (listBitEncoding (prodBitEncoding NB LNB))) LNB :=
  linFold LNB (prodBitEncoding NB LNB) markStepP 1 0 markStepP_size

@[simp] theorem markFoldP_run (st : List ℕ) (l : List (ℕ × List ℕ)) : markFoldP.run (st, l) = l.foldl markStepE st := by
  simp only [markFoldP, linFold_run, markStepP_run]

variable {I : Type} {eI : BitEncoding I} (e : Program I ENode eI enodeBits)

/-- **The references of a node of the expressions**, as a program. -/
def refsOfP : Program I (List ℕ) eI LNB :=
  let t := enodeTagP e
  let two (a b : ℕ) : Program I (List ℕ) eI LNB := consP (numP e a) (singleProgram (numP e b))
  ifProgram (isNatProgram t 2) (two 0 1) <| ifProgram (isNatProgram t 11) (two 0 1) <| ifProgram (isNatProgram t 12) (two 0 1) <|
  ifProgram (isNatProgram t 6) (two 1 0) <| ifProgram (isNatProgram t 3) (singleProgram (numP e 1)) <| ifProgram (isNatProgram t 4) (singleProgram (numP e 0)) <|
  ifProgram (isNatProgram t 5) (singleProgram (numP e 0)) <| ifProgram (isNatProgram t 7) (singleProgram (numP e 1)) <|
  ifProgram (isNatProgram t 13) (singleProgram (numP e 0)) <|
  ifProgram (isNatProgram t 15) (consP (numP e 0) (consP (numP e 1) (singleProgram (numP e 2)))) (constant _ LNB [])

@[simp] theorem refsOfP_run (i : I) : (refsOfP e).run i = (e.run i).refs := by
  cases h : e.run i <;> simp [refsOfP, enodeTagP, h, ENode.fields, ENode.refs, ifProgram_run, numP_run, constant_run]

end MarkProg

/-! ## The values of the nodes read only at their references -/

theorem legsDyn_congr (lens : List ℕ) {acc acc' : List (Option (List Item × List Item))} (e : ENode)
    (loc : Option (List Item × List Item)) (h : ∀ j ∈ e.refs, acc.getD j none = acc'.getD j none) :
    legsDyn lens acc e loc = legsDyn lens acc' e loc := by
  cases e <;> simp only [ENode.refs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.mem_singleton] at h <;> simp only [legsDyn, h]

theorem mapM_congr' {γ : Type} (f g : γ → Option (List CToken)) : ∀ l : List γ, (∀ x ∈ l, f x = g x) →
    l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: l, h => by
      rw [List.mapM_cons, List.mapM_cons, h x (by simp), mapM_congr' f g l (fun y hy => h y (by simp [hy]))]

theorem segRefs_subset_assemble (tm : Option (List Seg)) {env env' : ℕ → Option (List CToken)}
    (h : ∀ g ∈ (tm.getD []), ∀ a, g = Sum.inr a → env a = env' a) : assemble tm env = assemble tm env' := by
  cases tm with
  | none => rfl
  | some segs =>
      simp only [assemble, Option.bind_some]
      congr 1
      apply mapM_congr'
      intro g hg
      cases g with
      | inl t => rfl
      | inr a => exact h _ hg a rfl

theorem nodeTemplate_congr {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit) {legs legs' : ℕ → Option (List Item × List Item)}
    (i : ℕ) (e : ENode) (h : ∀ j ∈ e.refs, legs j = legs' j) :
    Cat.nodeTemplate ws leg K legs i e = Cat.nodeTemplate ws leg K legs' i e := by
  cases e <;> simp only [ENode.refs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.mem_singleton] at h <;> simp [PlusCatalogue.nodeTemplate, PlusCatalogue.nodePlus, h]

end SymPlGH.Paper.Section14Record
