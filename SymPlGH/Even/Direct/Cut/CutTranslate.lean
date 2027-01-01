module

public import SymPlGH.Even.Direct.Cut.CutGraphValues
public import SymPlGH.Even.Direct.RecordTextDomain

/-!
# The functions of operation 2 as shared group words

Lemmas 14.23 and 14.37 (the list of a branch is a group word in the leaf lists, stored by a
straight-line program with product and inverse nodes). Products and inverses point to earlier group instructions, and a
composition of the functions of operation 2 is again an optional letter dual followed by one prepended group word, or a
constant decorated letter.

Every function of the function program of operation 2 on codes of the cut graph is in one of two normal forms
(`CutNF`): the letter toggled when flagged and the member multiplied on the left by a group word, or a constant letter
with its start and a group word as member. The normal forms of all the functions, their group words shared in one
program starting with the unit (`compileFns`), give the functions (`compileFns_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-- **A function of the cut graph in normal form**: the letter toggled when flagged and the member multiplied on the
left by the group word at an address, or a constant letter with its start and the group word at an address as
member. -/
inductive CutNF where
  | act (toggle : Bool) (g : ℕ)
  | cst (a : Letter) (st : ℕ × ℕ) (g : ℕ)

namespace CutNF

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The function of a normal form, the group words read in a program at a leaf assignment. -/
def eval {G : Type} [Group G] (words : List GroupWordNode) (leaf : ℕ → G) : CutNF → CutValG G → CutValG G
  | .act t g, v => (if t then dualLetter v.1 else v.1, v.2.1, groupWordValue words leaf g * v.2.2)
  | .cst a st g, _ => (a, st, groupWordValue words leaf g)

/-- The address of the group word of a normal form. -/
def word : CutNF → ℕ
  | .act _ g => g
  | .cst _ _ g => g

/-- A normal form keeps its function when the program of group words is extended. -/
theorem eval_append {G : Type} [Group G] {words : List GroupWordNode} (more : List GroupWordNode) (leaf : ℕ → G)
    {f : CutNF}
    (hf : f.word < words.length) : eval (words ++ more) leaf f = eval words leaf f := by
  cases f with
  | act t g =>
      have hf' : g < words.length := hf
      funext v; simp only [eval, groupWordValue_append leaf words more hf']
  | cst a st g =>
      have hf' : g < words.length := hf
      funext v; simp only [eval, groupWordValue_append leaf words more hf']

end CutNF

/-- **One step of the normal forms**: a base code compiled (its group term appended), a composite combined (the second
applied first). -/
def nfStep (st : List GroupWordNode × List CutNF) : FnNode CutCode → List GroupWordNode × List CutNF
  | .base (.act t w) => ((compileAcc w st.1).1, st.2 ++ [.act t (compileAcc w st.1).2])
  | .base (.const a s) => (st.1, st.2 ++ [.cst a s 0])
  | .comp a c =>
      match st.2.getD a (.act false 0), st.2.getD c (.act false 0) with
      | .act t₁ g₁, .act t₂ g₂ => (st.1 ++ [.mul g₁ g₂], st.2 ++ [.act (t₁ ^^ t₂) st.1.length])
      | .act t₁ g₁, .cst a' s' g =>
          (st.1 ++ [.mul g₁ g], st.2 ++ [.cst (if t₁ then dualLetter a' else a') s' st.1.length])
      | .cst a' s' g, _ => (st.1, st.2 ++ [.cst a' s' g])

/-- **The normal forms of a function program**, with their group words shared in one program starting with the unit. -/
def compileFns (fp : List (FnNode CutCode)) : List GroupWordNode × List CutNF := fp.foldl nfStep ([.one], [])

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The invariant of the normal forms of a prefix of a function program: the unit first, one normal form per node,
each reading the group words before it, with the function of its node. -/
structure NFInv (fp : List (FnNode CutCode)) (st : List GroupWordNode × List CutNF) : Prop where
  unit : st.1[0]? = some .one
  len : st.2.length = fp.length
  below : ∀ f ∈ st.2, f.word < st.1.length
  eval : ∀ {G : Type} [Group G] (leaf : ℕ → G) i (hi : i < st.2.length),
    fnEval (CutCode.eval leaf) fp i = CutNF.eval st.1 leaf st.2[i]

/-- A group word program headed by the unit has value one at address zero. -/
theorem groupWordValue_zero {G : Type} [Group G] {words : List GroupWordNode} (h : words[0]? = some .one)
    (leaf : ℕ → G) :
    groupWordValue words leaf 0 = 1 := by
  obtain ⟨rest, rfl⟩ : ∃ rest, words = .one :: rest := by
    cases words with
    | nil => simp at h
    | cons w rest => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; exact ⟨rest, by rw [h]⟩
  have e1 : groupWordValue (GroupWordNode.one :: rest) leaf 0 = groupWordValue [GroupWordNode.one] leaf 0 :=
    groupWordValue_append leaf [.one] rest (by simp)
  have e2 := groupWordValue_push leaf [] GroupWordNode.one
  simp only [List.nil_append, List.length_nil] at e2
  rw [e1, e2]
  rfl

/-- The function of a normal form read off a list with a default identity. -/
theorem eval_getD_nf {fp : List (FnNode CutCode)} {st : List GroupWordNode × List CutNF}
    (h : NFInv fp st) {G : Type} [Group G] (leaf : ℕ → G) (a : ℕ) :
    fnEval (CutCode.eval leaf) fp a = CutNF.eval st.1 leaf (st.2.getD a (.act false 0)) := by
  by_cases ha : a < st.2.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
    exact h.eval leaf a ha
  · have hl := h.len
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    have hoff : fnEval (CutCode.eval leaf) fp a = id := by
      unfold fnEval
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_fnValuesFrom]; omega)]
      rfl
    rw [hoff]
    funext v
    simp only [CutNF.eval, Bool.false_eq_true, ↓reduceIte, groupWordValue_zero h.unit leaf, one_mul, id]

/-- **One step keeps the invariant of the normal forms.** -/
theorem nfInv_step {fp : List (FnNode CutCode)} {st : List GroupWordNode × List CutNF}
    (h : NFInv fp st) (n : FnNode CutCode) : NFInv (fp ++ [n]) (nfStep st n) := by
  have h0len : 0 < st.1.length := (List.getElem?_eq_some_iff.mp h.unit).1
  -- the earlier normal forms keep their functions when group words are appended
  have hkeep : ∀ (more : List GroupWordNode) {G : Type} [Group G] (leaf : ℕ → G) i (hi : i < st.2.length),
      fnEval (CutCode.eval leaf) (fp ++ [n]) i = CutNF.eval (st.1 ++ more) leaf st.2[i] := by
    intro more G _ leaf i hi
    rw [fnEval_append _ fp [n] (by rw [← h.len]; exact hi), h.eval leaf i hi,
      CutNF.eval_append more leaf (h.below _ (List.getElem_mem hi))]
  have hpush : ∀ {G : Type} [Group G] (leaf : ℕ → G), fnEval (CutCode.eval leaf) (fp ++ [n]) fp.length =
      n.read (CutCode.eval leaf) (fnValuesFrom (CutCode.eval leaf) [] fp) := fun leaf => fnEval_push _ fp n
  have hunitApp : ∀ more : List GroupWordNode, (st.1 ++ more)[0]? = some .one := fun more => by
    rw [List.getElem?_append_left h0len]
    exact h.unit
  -- the last normal form
  have hlast : ∀ (st' : List GroupWordNode × List CutNF) (f : CutNF), st'.2 = st.2 ++ [f] →
      (∃ more, st'.1 = st.1 ++ more) → f.word < st'.1.length →
      (∀ {G : Type} [Group G] (leaf : ℕ → G), n.read (CutCode.eval leaf) (fnValuesFrom (CutCode.eval leaf) [] fp) =
        CutNF.eval st'.1 leaf f) → NFInv (fp ++ [n]) st' := by
    intro st' f h2 ⟨more, h1⟩ hfw hfe
    refine ⟨by rw [h1]; exact hunitApp more, by rw [h2, List.length_append, h.len]; simp, fun f' hf' => ?_,
      fun leaf i hi => ?_⟩
    · rw [h2] at hf'
      rcases List.mem_append.mp hf' with hf' | hf'
      · rw [h1, List.length_append]
        exact lt_of_lt_of_le (h.below f' hf') (Nat.le_add_right _ _)
      · rw [List.mem_singleton.mp hf']
        exact hfw
    · rw [h2, List.length_append, List.length_singleton] at hi
      by_cases hil : i < st.2.length
      · have e : (st'.2)[i]'(by rw [h2, List.length_append]; omega) = st.2[i] := by
          simp only [h2, List.getElem_append_left hil]
        rw [e, h1]
        exact hkeep more leaf i hil
      · have hi' : i = fp.length := by rw [← h.len]; omega
        have e : (st'.2)[i]'(by rw [h2, List.length_append]; omega) = f := by
          simp only [h2]
          rw [List.getElem_append_right (by omega)]
          simp [h.len, hi']
        subst hi'
        rw [e, hpush leaf, hfe leaf]
  -- the function of a node at an address, through the normal forms
  have hread : ∀ {G : Type} [Group G] (leaf : ℕ → G) a, (fnValuesFrom (CutCode.eval leaf) [] fp).getD a id =
      CutNF.eval st.1 leaf (st.2.getD a (.act false 0)) := fun leaf a => eval_getD_nf h leaf a
  cases n with
  | base b =>
      cases b with
      | act t w =>
          obtain ⟨⟨more, hm⟩, hlt, hval⟩ := compileAcc_spec (G := Multiplicative ℤ) (fun _ => 1) w st.1
          refine hlast _ (.act t (compileAcc w st.1).2) rfl ⟨_, hm⟩ hlt fun leaf => ?_
          obtain ⟨-, -, hv⟩ := compileAcc_spec leaf w st.1
          funext v
          simp only [FnNode.read, CutCode.eval, CutNF.eval, nfStep, hv]
      | const a s =>
          refine hlast _ (.cst a s 0) rfl ⟨[], by simp [nfStep]⟩ h0len fun leaf => ?_
          funext v
          simp only [FnNode.read, CutCode.eval, CutNF.eval, nfStep, groupWordValue_zero h.unit leaf]
  | comp a c =>
      have hda : (st.2.getD a (.act false 0)).word < st.1.length := by
        by_cases ha : a < st.2.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
          exact h.below _ (List.getElem_mem ha)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact h0len
      have hdc : (st.2.getD c (.act false 0)).word < st.1.length := by
        by_cases hc : c < st.2.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
          exact h.below _ (List.getElem_mem hc)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact h0len
      have hra : ∀ {G : Type} [Group G] (leaf : ℕ → G), (fnValuesFrom (CutCode.eval leaf) [] fp).getD a id =
          CutNF.eval st.1 leaf (st.2.getD a (.act false 0)) := fun leaf => hread leaf a
      have hrc : ∀ {G : Type} [Group G] (leaf : ℕ → G), (fnValuesFrom (CutCode.eval leaf) [] fp).getD c id =
          CutNF.eval st.1 leaf (st.2.getD c (.act false 0)) := fun leaf => hread leaf c
      rcases hfa : st.2.getD a (.act false 0) with ⟨t₁, g₁⟩ | ⟨a₁, s₁, g₁⟩ <;>
        rcases hfc : st.2.getD c (.act false 0) with ⟨t₂, g₂⟩ | ⟨a₂, s₂, g₂⟩ <;>
        rw [hfa] at hda hra <;> rw [hfc] at hdc hrc
      · have hst : nfStep st (.comp a c) = (st.1 ++ [.mul g₁ g₂], st.2 ++ [.act (t₁ ^^ t₂) st.1.length]) := by
          simp only [nfStep, hfa, hfc]
        rw [hst]
        refine hlast _ _ rfl ⟨_, rfl⟩ (by simp [CutNF.word]) fun leaf => ?_
        have hm : groupWordValue (st.1 ++ [.mul g₁ g₂]) leaf st.1.length =
            groupWordValue st.1 leaf g₁ * groupWordValue st.1 leaf g₂ := by
          rw [groupWordValue_push]; rfl
        funext v
        simp only [FnNode.read, Function.comp_apply, hra, hrc, CutNF.eval, hm]
        cases t₁ <;> cases t₂ <;> simp [mul_assoc, dualLetter]
      · have hst : nfStep st (.comp a c) =
            (st.1 ++ [.mul g₁ g₂], st.2 ++ [.cst (if t₁ then dualLetter a₂ else a₂) s₂ st.1.length]) := by
          simp only [nfStep, hfa, hfc]
        rw [hst]
        refine hlast _ _ rfl ⟨_, rfl⟩ (by simp [CutNF.word]) fun leaf => ?_
        have hm : groupWordValue (st.1 ++ [.mul g₁ g₂]) leaf st.1.length =
            groupWordValue st.1 leaf g₁ * groupWordValue st.1 leaf g₂ := by
          rw [groupWordValue_push]; rfl
        funext v
        simp only [FnNode.read, Function.comp_apply, hra, hrc, CutNF.eval, hm]
      · have hst : nfStep st (.comp a c) = (st.1, st.2 ++ [.cst a₁ s₁ g₁]) := by
          simp only [nfStep, hfa, hfc]
        rw [hst]
        refine hlast _ _ rfl ⟨[], by simp⟩ hda fun leaf => ?_
        funext v
        simp only [FnNode.read, Function.comp_apply, hra, hrc, CutNF.eval]
      · have hst : nfStep st (.comp a c) = (st.1, st.2 ++ [.cst a₁ s₁ g₁]) := by
          simp only [nfStep, hfa, hfc]
        rw [hst]
        refine hlast _ _ rfl ⟨[], by simp⟩ hda fun leaf => ?_
        funext v
        simp only [FnNode.read, Function.comp_apply, hra, hrc, CutNF.eval]

/-- **The normal forms of a function program give its functions.** -/
theorem compileFns_spec (fp : List (FnNode CutCode)) : NFInv fp (compileFns fp) := by
  have h0 : NFInv [] ([.one], []) :=
    ⟨rfl, rfl, fun f hf => absurd hf List.not_mem_nil, fun leaf i hi => absurd hi (by simp)⟩
  suffices ∀ (fs pre : List (FnNode CutCode)) (st : List GroupWordNode × List CutNF), NFInv pre st →
      NFInv (pre ++ fs) (fs.foldl nfStep st) by
    unfold compileFns
    simpa only [List.nil_append] using this fp [] _ h0
  intro fs
  induction fs with
  | nil => intro pre st h; simpa only [List.append_nil, List.foldl_nil] using h
  | cons n rest ih =>
      intro pre st h
      have := ih (pre ++ [n]) (nfStep st n) (nfInv_step h n)
      rw [List.foldl_cons, show pre ++ n :: rest = pre ++ [n] ++ rest by simp]
      exact this

/-! ## The value word as decorated nodes -/

/-- **The value of a decorated letter**, its decorations read by `dv`: its letter, its start, and the product of its
decorations from the outside in. -/
def evalDeco {G : Type} [Group G] (dv : ℕ → G) (t : DecoLetter) : CutValG G := (t.1, t.2.1, (t.2.2.map dv).prod)

/-- A value with its letter dualized. -/
def dualV {G : Type} (v : CutValG G) : CutValG G := (dualLetter v.1, v.2.1, v.2.2)

/-- Dualizing a value twice gives it back. -/
theorem dualV_dualV {G : Type} (v : CutValG G) : dualV (dualV v) = v := by
  obtain ⟨⟨a, b⟩, s, m⟩ := v
  simp [dualV, dualLetter]

/-- Evaluating a decorated letter multiplies its third component by the decoration value. -/
theorem evalDeco_decorate {G : Type} [Group G] (dv : ℕ → G) (h : ℕ) (t : DecoLetter) :
    evalDeco dv (DecoLetter.decorate h t) = ((evalDeco dv t).1, (evalDeco dv t).2.1, dv h * (evalDeco dv t).2.2) := by
  simp [evalDeco, DecoLetter.decorate]

/-- **`n` copies of the word of a node**, by doubling (node `0` read as the empty word). -/
def repDeco (ps : DecoProgram) (d : ℕ) : ℕ → DecoProgram × ℕ
  | 0 => (ps, 0)
  | n + 1 =>
      if (n + 1) % 2 = 0 then
        ((repDeco ps d ((n + 1) / 2)).1 ++ [.cat (repDeco ps d ((n + 1) / 2)).2 (repDeco ps d ((n + 1) / 2)).2],
          (repDeco ps d ((n + 1) / 2)).1.length)
      else
        ((repDeco ps d ((n + 1) / 2)).1 ++ [.cat (repDeco ps d ((n + 1) / 2)).2 (repDeco ps d ((n + 1) / 2)).2,
            .cat (repDeco ps d ((n + 1) / 2)).1.length d],
          (repDeco ps d ((n + 1) / 2)).1.length + 1)
termination_by n => n
decreasing_by all_goals omega

/-- **The copies of a node by doubling**: the program extended, the node of the copies inside it, its word the
copies. -/
theorem repDeco_spec {ps : DecoProgram} (h0 : ps.word 0 = []) (hp : 0 < ps.length) {d : ℕ}
    (hd : d < ps.length) :
    ∀ n, (∃ more, (repDeco ps d n).1 = ps ++ more) ∧ (repDeco ps d n).2 < (repDeco ps d n).1.length ∧
      (repDeco ps d n).1.word (repDeco ps d n).2 = (List.replicate n (ps.word d)).flatten := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      cases n with
      | zero => exact ⟨⟨[], by simp [repDeco]⟩, by simpa [repDeco] using hp, by simp [repDeco, h0]⟩
      | succ n =>
          obtain ⟨⟨more, hm⟩, hlt, hw⟩ := ih ((n + 1) / 2) (by omega)
          set h := repDeco ps d ((n + 1) / 2) with hh
          have hdh : d < h.1.length := by rw [hm, List.length_append]; omega
          have hwd : h.1.word d = ps.word d := by rw [hm]; exact DecoProgram.word_append _ _ hd
          by_cases he : (n + 1) % 2 = 0
          · have hr : repDeco ps d (n + 1) = (h.1 ++ [.cat h.2 h.2], h.1.length) := by
              rw [repDeco, ite_eq_left he]
            rw [hr]
            refine ⟨⟨more ++ [.cat h.2 h.2], by rw [hm, List.append_assoc]⟩, by simp, ?_⟩
            simp only
            rw [DecoProgram.word_push]
            simp only [DecoNode.read]
            rw [hw]
            conv_rhs => rw [show n + 1 = (n + 1) / 2 + (n + 1) / 2 by omega, List.replicate_add,
              List.flatten_append]
          · have hr : repDeco ps d (n + 1) =
                (h.1 ++ [.cat h.2 h.2, .cat h.1.length d], h.1.length + 1) := by
              rw [repDeco, ite_eq_right he]
            rw [hr]
            refine ⟨⟨more ++ [.cat h.2 h.2, .cat h.1.length d], by rw [hm, List.append_assoc]⟩, by simp, ?_⟩
            simp only
            have e1 : h.1 ++ [DecoNode.cat h.2 h.2, DecoNode.cat h.1.length d] =
                (h.1 ++ [.cat h.2 h.2]) ++ [.cat h.1.length d] := by simp
            have e2 : h.1.length + 1 = (h.1 ++ [DecoNode.cat h.2 h.2]).length := by simp
            rw [e1, e2, DecoProgram.word_push]
            simp only [DecoNode.read]
            rw [DecoProgram.word_push, DecoProgram.word_append _ _ (by omega : d < h.1.length)]
            simp only [DecoNode.read]
            rw [hw, hwd]
            conv_rhs => rw [show n + 1 = (n + 1) / 2 + (n + 1) / 2 + 1 by omega, List.replicate_add,
              List.replicate_add, List.flatten_append, List.flatten_append]
            simp

/-- **`n` copies of a constant decorated letter**: the letter with its start under one decoration. -/
def constCopies (ps : DecoProgram) (c : Letter) (s : ℕ × ℕ) (g n : ℕ) : DecoProgram × ℕ :=
  repDeco (ps ++ [.letter (c, s), .deco g ps.length]) (ps.length + 1) n

/-- The constant copies extend the program and give an address spelling the copies. -/
theorem constCopies_spec {ps : DecoProgram} (h0 : ps.word 0 = []) (hp : 0 < ps.length) (c : Letter) (s : ℕ × ℕ)
    (g n : ℕ) : (∃ more, (constCopies ps c s g n).1 = ps ++ more) ∧
      (constCopies ps c s g n).2 < (constCopies ps c s g n).1.length ∧
      (constCopies ps c s g n).1.word (constCopies ps c s g n).2 =
        List.replicate n (DecoLetter.decorate g (c, s, [])) := by
  set ps' := ps ++ [DecoNode.letter (c, s), DecoNode.deco g ps.length] with hps'
  have h0' : ps'.word 0 = [] := by rw [hps', DecoProgram.word_append _ _ hp]; exact h0
  have hd : ps.length + 1 < ps'.length := by simp [hps']
  have hwd : ps'.word (ps.length + 1) = [DecoLetter.decorate g (c, s, [])] := by
    have e : ps' = (ps ++ [DecoNode.letter (c, s)]) ++ [DecoNode.deco g ps.length] := by simp [hps']
    rw [e, show ps.length + 1 = (ps ++ [DecoNode.letter (c, s)]).length by simp, DecoProgram.word_push]
    simp only [DecoNode.read]
    rw [DecoProgram.word_push]
    simp [DecoNode.read]
  obtain ⟨⟨more, hm⟩, hlt, hw⟩ := repDeco_spec h0' (by simp [hps']) hd n
  refine ⟨⟨[.letter (c, s), .deco g ps.length] ++ more, by unfold constCopies; rw [hm, hps', List.append_assoc]⟩,
    hlt, ?_⟩
  unfold constCopies
  rw [hw, hwd]
  simp

/-- The function of the normal form at an address of a list of normal forms (the identity off the list). -/
def nfAct {G : Type} [Group G] (words : List GroupWordNode) (leaf : ℕ → G) (nfs : List CutNF) (f : ℕ) :
    CutValG G → CutValG G :=
  CutNF.eval words leaf (nfs.getD f (.act false 0))

/-- The value of a unit node of the value word. -/
def unitVal {G : Type} [Group G] : ℕ → CutValG G := fun _ => ((0, false), (0, 0), 1)

/-- **One node of the value word as decorated nodes**: the node of its word, the node of its word with every letter
dualized, and its length. -/
def transStep (nfs : List CutNF) (st : DecoProgram × List (ℕ × ℕ × ℕ)) : WNode → DecoProgram × List (ℕ × ℕ × ℕ)
  | .nil => (st.1, st.2 ++ [(0, 0, 0)])
  | .unit _ => (st.1 ++ [.letter ((0, false), (0, 0)), .letter ((0, true), (0, 0))],
      st.2 ++ [(st.1.length, st.1.length + 1, 1)])
  | .cat a b => (st.1 ++ [.cat (st.2.getD a (0, 0, 0)).1 (st.2.getD b (0, 0, 0)).1,
        .cat (st.2.getD a (0, 0, 0)).2.1 (st.2.getD b (0, 0, 0)).2.1],
      st.2 ++ [(st.1.length, st.1.length + 1, (st.2.getD a (0, 0, 0)).2.2 + (st.2.getD b (0, 0, 0)).2.2)])
  | .rev a => (st.1 ++ [.dual (st.2.getD a (0, 0, 0)).2.1, .dual (st.2.getD a (0, 0, 0)).1],
      st.2 ++ [(st.1.length, st.1.length + 1, (st.2.getD a (0, 0, 0)).2.2)])
  | .app f a =>
      match nfs.getD f (.act false 0) with
      | .act t g => (st.1 ++ [.deco g (if t then (st.2.getD a (0, 0, 0)).2.1 else (st.2.getD a (0, 0, 0)).1),
            .deco g (if t then (st.2.getD a (0, 0, 0)).1 else (st.2.getD a (0, 0, 0)).2.1)],
          st.2 ++ [(st.1.length, st.1.length + 1, (st.2.getD a (0, 0, 0)).2.2)])
      | .cst c s g =>
          ((constCopies (constCopies st.1 c s g (st.2.getD a (0, 0, 0)).2.2).1 (dualLetter c) s g
              (st.2.getD a (0, 0, 0)).2.2).1,
            st.2 ++ [((constCopies st.1 c s g (st.2.getD a (0, 0, 0)).2.2).2,
              (constCopies (constCopies st.1 c s g (st.2.getD a (0, 0, 0)).2.2).1 (dualLetter c) s g
                (st.2.getD a (0, 0, 0)).2.2).2, (st.2.getD a (0, 0, 0)).2.2)])

/-- **The value word as decorated nodes**, from the empty node at address `0`. -/
def translate (nfs : List CutNF) (wp : WProg) : DecoProgram × List (ℕ × ℕ × ℕ) :=
  wp.foldl (transStep nfs) ([.empty], [])

/-- **The invariant of the translation of a prefix of the value word**: the empty node first, one entry per node with
addresses in the program, the decorated words reading the values and the dual values, and the lengths. -/
structure TransInv (words : List GroupWordNode) (nfs : List CutNF) (wp : WProg) (st : DecoProgram × List (ℕ × ℕ × ℕ)) :
    Prop where
  empty : st.1[0]? = some .empty
  len : st.2.length = wp.length
  below : ∀ x ∈ st.2, x.1 < st.1.length ∧ x.2.1 < st.1.length
  word : ∀ {G : Type} [Group G] (leaf : ℕ → G) i (hi : i < st.2.length),
    (st.1.word st.2[i].1).map (evalDeco (groupWordValue words leaf)) =
        WProg.word unitVal (nfAct words leaf nfs) wp i ∧
      (st.1.word st.2[i].2.1).map (evalDeco (groupWordValue words leaf)) =
        (WProg.word unitVal (nfAct words leaf nfs) wp i).map dualV ∧
      st.2[i].2.2 = (WProg.word unitVal (nfAct words leaf nfs) wp i).length

/-- A program headed by an empty node spells the empty word at zero. -/
theorem word_zero_of_empty {ps : DecoProgram} (h : ps[0]? = some .empty) : ps.word 0 = [] := by
  obtain ⟨h0, he⟩ := List.getElem?_eq_some_iff.mp h
  rw [DecoProgram.word_eq_read ps h0, he]
  rfl

variable {words : List GroupWordNode} {nfs : List CutNF}

/-- The entry of an address of the value word: that of its node, or the empty node at a later address. -/
theorem TransInv.getD {wp : WProg} {st : DecoProgram × List (ℕ × ℕ × ℕ)} (h : TransInv words nfs wp st)
    {G : Type} [Group G] (leaf : ℕ → G) (a : ℕ) :
    (st.1.word (st.2.getD a (0, 0, 0)).1).map (evalDeco (groupWordValue words leaf)) =
        WProg.word unitVal (nfAct words leaf nfs) wp a ∧
      (st.1.word (st.2.getD a (0, 0, 0)).2.1).map (evalDeco (groupWordValue words leaf)) =
        (WProg.word unitVal (nfAct words leaf nfs) wp a).map dualV ∧
      (st.2.getD a (0, 0, 0)).2.2 = (WProg.word unitVal (nfAct words leaf nfs) wp a).length ∧
      (st.2.getD a (0, 0, 0)).1 < st.1.length ∧ (st.2.getD a (0, 0, 0)).2.1 < st.1.length := by
  have h0len : 0 < st.1.length := (List.getElem?_eq_some_iff.mp h.empty).1
  by_cases ha : a < st.2.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
    obtain ⟨w1, w2, w3⟩ := h.word leaf a ha
    exact ⟨w1, w2, w3, (h.below _ (List.getElem_mem ha)).1, (h.below _ (List.getElem_mem ha)).2⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    have hw : WProg.word unitVal (nfAct words leaf nfs) wp a = [] :=
      WProg.word_of_length_le _ _ wp (by rw [← h.len]; omega)
    exact ⟨by rw [word_zero_of_empty h.empty, hw]; rfl, by rw [word_zero_of_empty h.empty, hw]; rfl,
      by rw [hw]; rfl, h0len, h0len⟩

/-- **One step of the translation keeps its invariant.** -/
theorem transInv_step {wp : WProg} {st : DecoProgram × List (ℕ × ℕ × ℕ)} (h : TransInv words nfs wp st)
    (n : WNode) : TransInv words nfs (wp ++ [n]) (transStep nfs st n) := by
  have h0len : 0 < st.1.length := (List.getElem?_eq_some_iff.mp h.empty).1
  have hw0 := word_zero_of_empty h.empty
  -- a new state extending the old one by one entry
  have hext : ∀ (E : DecoProgram) (x : ℕ × ℕ × ℕ), (∃ more, E = st.1 ++ more) → x.1 < E.length →
      x.2.1 < E.length → (∀ {G : Type} [Group G] (leaf : ℕ → G),
        (E.word x.1).map (evalDeco (groupWordValue words leaf)) =
            n.read unitVal (nfAct words leaf nfs) (WProg.word unitVal (nfAct words leaf nfs) wp) ∧
          (E.word x.2.1).map (evalDeco (groupWordValue words leaf)) =
            (n.read unitVal (nfAct words leaf nfs) (WProg.word unitVal (nfAct words leaf nfs) wp)).map dualV ∧
          x.2.2 = (n.read unitVal (nfAct words leaf nfs) (WProg.word unitVal (nfAct words leaf nfs) wp)).length) →
      TransInv words nfs (wp ++ [n]) (E, st.2 ++ [x]) := by
    intro E x ⟨more, hE⟩ hx1 hx2 hx
    subst hE
    refine ⟨by rw [List.getElem?_append_left h0len]; exact h.empty, by simp [h.len], fun y hy => ?_,
      fun leaf i hi => ?_⟩
    · rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨a1, a2⟩ := h.below y hy
        rw [List.length_append]
        exact ⟨by omega, by omega⟩
      · rw [List.mem_singleton.mp hy]
        exact ⟨hx1, hx2⟩
    · simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < st.2.length
      · have e : (st.2 ++ [x])[i]'(by simp; omega) = st.2[i] := List.getElem_append_left hil
        obtain ⟨w1, w2, w3⟩ := h.word leaf i hil
        have hb := h.below _ (List.getElem_mem hil)
        have hwp : WProg.word unitVal (nfAct words leaf nfs) (wp ++ [n]) i =
            WProg.word unitVal (nfAct words leaf nfs) wp i := WProg.word_append _ _ wp [n] (by rw [← h.len]; exact hil)
        simp only [e, hwp]
        rw [DecoProgram.word_append _ _ hb.1, DecoProgram.word_append _ _ hb.2]
        exact ⟨w1, w2, w3⟩
      · have hi' : i = wp.length := by rw [← h.len]; omega
        subst hi'
        have e : (st.2 ++ [x])[wp.length]'(by simp [h.len]) = x := by
          rw [List.getElem_append_right (by rw [h.len])]
          simp [h.len]
        simp only [e]
        rw [WProg.word_push]
        exact hx leaf
  cases n with
  | nil =>
      refine hext st.1 (0, 0, 0) ⟨[], by simp⟩ h0len h0len fun leaf => ?_
      simp [WNode.read, hw0]
  | unit c =>
      refine hext _ _ ⟨_, rfl⟩ (by simp) (by simp) fun leaf => ?_
      have e1 : (st.1 ++ [DecoNode.letter ((0, false), (0, 0)), DecoNode.letter ((0, true), (0, 0))]) =
          (st.1 ++ [DecoNode.letter ((0, false), (0, 0))]) ++ [DecoNode.letter ((0, true), (0, 0))] := by simp
      have e2 : st.1.length + 1 = (st.1 ++ [DecoNode.letter ((0, false), (0, 0))]).length := by simp
      simp only
      rw [e1, e2, DecoProgram.word_push, DecoProgram.word_append _ _ (by simp : st.1.length <
        (st.1 ++ [DecoNode.letter ((0, false), (0, 0))]).length), DecoProgram.word_push]
      simp [DecoNode.read, WNode.read, evalDeco, unitVal, dualV, dualLetter]
  | cat a b =>
      obtain ⟨a1, a2, a3, a4, a5⟩ := h.getD (words := words) (nfs := nfs) (fun _ => (1 : Multiplicative ℤ)) a
      obtain ⟨b1, b2, b3, b4, b5⟩ := h.getD (words := words) (nfs := nfs) (fun _ => (1 : Multiplicative ℤ)) b
      refine hext _ _ ⟨_, rfl⟩ (by simp) (by simp) fun leaf => ?_
      obtain ⟨a1, a2, a3, -, -⟩ := h.getD (words := words) (nfs := nfs) leaf a
      obtain ⟨b1, b2, b3, -, -⟩ := h.getD (words := words) (nfs := nfs) leaf b
      set A := st.2.getD a (0, 0, 0)
      set Bb := st.2.getD b (0, 0, 0)
      have e1 : st.1 ++ [DecoNode.cat A.1 Bb.1, DecoNode.cat A.2.1 Bb.2.1] =
          (st.1 ++ [DecoNode.cat A.1 Bb.1]) ++ [DecoNode.cat A.2.1 Bb.2.1] := by simp
      have e2 : st.1.length + 1 = (st.1 ++ [DecoNode.cat A.1 Bb.1]).length := by simp
      simp only
      rw [e1, e2, DecoProgram.word_push, DecoProgram.word_append _ _ (by simp : st.1.length <
        (st.1 ++ [DecoNode.cat A.1 Bb.1]).length), DecoProgram.word_push]
      simp only [DecoNode.read, WNode.read, List.map_append, List.length_append]
      rw [DecoProgram.word_append _ _ a5, DecoProgram.word_append _ _ b5, a1, b1, a2, b2, a3, b3]
      exact ⟨rfl, rfl, rfl⟩
  | rev a =>
      obtain ⟨-, -, -, a4, a5⟩ := h.getD (words := words) (nfs := nfs) (fun _ => (1 : Multiplicative ℤ)) a
      refine hext _ _ ⟨_, rfl⟩ (by simp) (by simp) fun leaf => ?_
      obtain ⟨a1, a2, a3, -, -⟩ := h.getD (words := words) (nfs := nfs) leaf a
      set A := st.2.getD a (0, 0, 0)
      have e1 : st.1 ++ [DecoNode.dual A.2.1, DecoNode.dual A.1] =
          (st.1 ++ [DecoNode.dual A.2.1]) ++ [DecoNode.dual A.1] := by simp
      have e2 : st.1.length + 1 = (st.1 ++ [DecoNode.dual A.2.1]).length := by simp
      simp only
      rw [e1, e2, DecoProgram.word_push, DecoProgram.word_append _ _ (by simp : st.1.length <
        (st.1 ++ [DecoNode.dual A.2.1]).length), DecoProgram.word_push]
      simp only [DecoNode.read, WNode.read, List.map_reverse, List.map_map, List.length_reverse]
      rw [DecoProgram.word_append _ _ a4]
      have hf : (evalDeco (groupWordValue words leaf) ∘ DecoLetter.dual) =
          dualV ∘ evalDeco (groupWordValue words leaf) := rfl
      rw [hf, ← List.map_map, ← List.map_map, a1, a2, List.map_map]
      refine ⟨?_, rfl, a3⟩
      congr 1
      conv_rhs => rw [← List.map_id (WProg.word unitVal (nfAct words leaf nfs) wp a)]
      exact List.map_congr_left fun v _ => dualV_dualV v
  | app f a =>
      obtain ⟨-, -, -, a4, a5⟩ := h.getD (words := words) (nfs := nfs) (fun _ => (1 : Multiplicative ℤ)) a
      have hact : ∀ {G : Type} [Group G] (leaf : ℕ → G),
          nfAct words leaf nfs f = CutNF.eval words leaf (nfs.getD f (.act false 0)) :=
        fun _ => rfl
      rcases hnf : nfs.getD f (.act false 0) with ⟨t, g⟩ | ⟨c, s, g⟩
      · have hst : transStep nfs st (.app f a) =
            (st.1 ++ [.deco g (if t then (st.2.getD a (0, 0, 0)).2.1 else (st.2.getD a (0, 0, 0)).1),
              .deco g (if t then (st.2.getD a (0, 0, 0)).1 else (st.2.getD a (0, 0, 0)).2.1)],
              st.2 ++ [(st.1.length, st.1.length + 1, (st.2.getD a (0, 0, 0)).2.2)]) := by
          simp only [transStep, hnf]
        rw [hst]
        refine hext _ _ ⟨_, rfl⟩ (by simp) (by simp) fun leaf => ?_
        obtain ⟨a1, a2, a3, -, -⟩ := h.getD (words := words) (nfs := nfs) leaf a
        set A := st.2.getD a (0, 0, 0)
        have e1 : st.1 ++ [DecoNode.deco g (if t then A.2.1 else A.1), DecoNode.deco g (if t then A.1 else A.2.1)] =
            (st.1 ++ [DecoNode.deco g (if t then A.2.1 else A.1)]) ++ [DecoNode.deco g (if t then A.1 else A.2.1)] := by
          simp
        have e2 : st.1.length + 1 = (st.1 ++ [DecoNode.deco g (if t then A.2.1 else A.1)]).length := by simp
        simp only
        rw [e1, e2, DecoProgram.word_push, DecoProgram.word_append _ _ (by simp : st.1.length <
          (st.1 ++ [DecoNode.deco g (if t then A.2.1 else A.1)]).length), DecoProgram.word_push]
        simp only [DecoNode.read, WNode.read, List.map_map, List.length_map, hact leaf, hnf]
        have hdeco : ∀ i, i < st.1.length → (st.1.word i).map (evalDeco (groupWordValue words leaf) ∘
            DecoLetter.decorate g) = ((st.1.word i).map (evalDeco (groupWordValue words leaf))).map fun v =>
              (v.1, v.2.1, groupWordValue words leaf g * v.2.2) := by
          intro i _
          rw [List.map_map]
          exact List.map_congr_left fun x _ => evalDeco_decorate _ g x
        cases t
        · simp only [Bool.false_eq_true, ↓reduceIte] at *
          rw [DecoProgram.word_append _ _ a5, hdeco _ a4, hdeco _ a5, a1, a2]
          refine ⟨?_, ?_, a3⟩
          · exact List.map_congr_left fun v _ => by simp [CutNF.eval]
          · rw [List.map_map]
            exact List.map_congr_left fun v _ => by simp [CutNF.eval, dualV]
        · simp only [↓reduceIte] at *
          rw [DecoProgram.word_append _ _ a4, hdeco _ a5, hdeco _ a4, a2, a1]
          refine ⟨?_, ?_, a3⟩
          · rw [List.map_map]
            exact List.map_congr_left fun v _ => by simp [CutNF.eval, dualV]
          · exact List.map_congr_left fun v _ => by simp [CutNF.eval, dualV, dualLetter]
      · -- a constant: copies of the decorated letter
        have hst : transStep nfs st (.app f a) =
            ((constCopies (constCopies st.1 c s g (st.2.getD a (0, 0, 0)).2.2).1 (dualLetter c) s g
                (st.2.getD a (0, 0, 0)).2.2).1,
              st.2 ++ [((constCopies st.1 c s g (st.2.getD a (0, 0, 0)).2.2).2,
                (constCopies (constCopies st.1 c s g (st.2.getD a (0, 0, 0)).2.2).1 (dualLetter c) s g
                  (st.2.getD a (0, 0, 0)).2.2).2, (st.2.getD a (0, 0, 0)).2.2)]) := by
          simp only [transStep, hnf]
        rw [hst]
        set A := st.2.getD a (0, 0, 0) with hA
        obtain ⟨⟨m₁, hm₁⟩, hl₁, hw₁⟩ := constCopies_spec hw0 h0len c s g A.2.2
        set E₁ := (constCopies st.1 c s g A.2.2).1
        have hE₁0 : E₁.word 0 = [] := by rw [hm₁, DecoProgram.word_append _ _ h0len]; exact hw0
        have hE₁len : 0 < E₁.length := by rw [hm₁, List.length_append]; omega
        obtain ⟨⟨m₂, hm₂⟩, hl₂, hw₂⟩ := constCopies_spec hE₁0 hE₁len (dualLetter c) s g A.2.2
        refine hext _ _ ⟨m₁ ++ m₂, by rw [hm₂, hm₁, List.append_assoc]⟩
          (by simp only; rw [hm₂, List.length_append]; omega) hl₂ fun leaf => ?_
        obtain ⟨a1, -, a3, -, -⟩ := h.getD (words := words) (nfs := nfs) leaf a
        simp only
        rw [hm₂, DecoProgram.word_append _ _ hl₁, ← hm₂, hw₁, hw₂]
        simp only [WNode.read, hact leaf, hnf, List.map_replicate, List.length_map]
        have hlen : A.2.2 = (WProg.word unitVal (nfAct words leaf nfs) wp a).length := a3
        refine ⟨?_, ?_, hlen⟩
        · rw [hlen, ← List.map_const']
          exact List.map_congr_left fun v _ => by simp [evalDeco, DecoLetter.decorate, CutNF.eval]
        · rw [hlen, ← List.map_const', List.map_map]
          exact List.map_congr_left fun v _ => by simp [evalDeco, DecoLetter.decorate, CutNF.eval, dualV]

/-- **The value word as decorated nodes**: at every node of the value word, the decorated word of its first
node reads its values, that of its second node its dual values, and its length is recorded. -/
theorem translate_spec (wp : WProg) : TransInv words nfs wp (translate nfs wp) := by
  have h0 : TransInv words nfs [] (([DecoNode.empty], []) : DecoProgram × List (ℕ × ℕ × ℕ)) :=
    ⟨rfl, rfl, fun x hx => absurd hx List.not_mem_nil, fun leaf i hi => absurd hi (by simp)⟩
  suffices ∀ (ns pre : WProg) (st : DecoProgram × List (ℕ × ℕ × ℕ)), TransInv words nfs pre st →
      TransInv words nfs (pre ++ ns) (ns.foldl (transStep nfs) st) by
    unfold translate
    simpa only [List.nil_append] using this wp [] _ h0
  intro ns
  induction ns with
  | nil => intro pre st h; simpa only [List.append_nil, List.foldl_nil] using h
  | cons n rest ih =>
      intro pre st h
      have := ih (pre ++ [n]) (transStep nfs st n) (transInv_step h n)
      rw [List.foldl_cons, show pre ++ n :: rest = pre ++ [n] ++ rest by simp]
      exact this

end CutGraph

end SymPlGH.Record.Direct
