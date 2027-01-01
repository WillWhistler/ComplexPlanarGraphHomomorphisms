module

public import SymPlGH.Even.Direct.Cut.CutReadOut
public import SymPlGH.Even.Direct.SharedPositions
public import SymPlGH.Algorithm.Bands.WordSlices

/-!
# The shared positions from the values

See Lemmas 14.34 and 14.37. The group words of the shared positions are those of the
normal forms of the functions of operation 2, then the terms of the reads (`compileTerm`, the unit at address `0`), and
the members read at single positions (`MemberAt`, `memberWord`): the product of the decorations of the letter there
(`prodWord`, `decosAt`), under a term, or a ratio of members.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Group words of terms and products -/

/-- **A term as a group word**: the unit at address `0`, any other term compiled after the words. -/
def compileTerm (P : List GroupWordNode) : AccTerm → List GroupWordNode × ℕ
  | .one => (P, 0)
  | g => compileAcc g P

/-- Compiling a term extends the group word program and gives an address whose value is the value of
the term. -/
theorem compileTerm_spec {P : List GroupWordNode} (hP : P[0]? = some .one) (g : AccTerm) :
    (∃ Q, (compileTerm P g).1 = P ++ Q) ∧ (compileTerm P g).2 < (compileTerm P g).1.length ∧
      ∀ {G : Type} [Group G] (leaf : ℕ → G),
        groupWordValue (compileTerm P g).1 leaf (compileTerm P g).2 = g.eval leaf (fun _ => 1) := by
  have h0 : 0 < P.length := (List.getElem?_eq_some_iff.mp hP).1
  cases g with
  | one => exact ⟨⟨[], by simp [compileTerm]⟩, h0, fun leaf => by simp [compileTerm, groupWordValue_zero hP,
      AccTerm.eval]⟩
  | var i => exact ⟨(compileAcc_spec (fun _ => (1 : Multiplicative ℤ)) _ P).1,
      (compileAcc_spec (fun _ => (1 : Multiplicative ℤ)) _ P).2.1, fun leaf => (compileAcc_spec leaf _ P).2.2⟩
  | frame j => exact ⟨(compileAcc_spec (fun _ => (1 : Multiplicative ℤ)) _ P).1,
      (compileAcc_spec (fun _ => (1 : Multiplicative ℤ)) _ P).2.1, fun leaf => (compileAcc_spec leaf _ P).2.2⟩
  | mul a b => exact ⟨(compileAcc_spec (fun _ => (1 : Multiplicative ℤ)) _ P).1,
      (compileAcc_spec (fun _ => (1 : Multiplicative ℤ)) _ P).2.1, fun leaf => (compileAcc_spec leaf _ P).2.2⟩
  | inv a => exact ⟨(compileAcc_spec (fun _ => (1 : Multiplicative ℤ)) _ P).1,
      (compileAcc_spec (fun _ => (1 : Multiplicative ℤ)) _ P).2.1, fun leaf => (compileAcc_spec leaf _ P).2.2⟩

/-- **The product of the group words at a list of addresses**, from the left, starting with the unit at `0`. -/
def prodWord (P : List GroupWordNode) (hs : List ℕ) : List GroupWordNode × ℕ :=
  hs.foldl (fun acc h => (acc.1 ++ [.mul acc.2 h], acc.1.length)) (P, 0)

/-- The product word extends the program and gives an address whose value is the product. -/
theorem prodWord_spec {P : List GroupWordNode} (hP : P[0]? = some .one) :
    ∀ (hs : List ℕ), (∀ h ∈ hs, h < P.length) →
      (∃ Q, (prodWord P hs).1 = P ++ Q) ∧ (prodWord P hs).2 < (prodWord P hs).1.length ∧
        ∀ {G : Type} [Group G] (leaf : ℕ → G), groupWordValue (prodWord P hs).1 leaf (prodWord P hs).2 =
          (hs.map (groupWordValue P leaf)).prod := by
  have h0 : 0 < P.length := (List.getElem?_eq_some_iff.mp hP).1
  -- the fold from any accumulated product
  suffices ∀ (hs : List ℕ) (Q : List GroupWordNode) (k : ℕ), (∀ h ∈ hs, h < P.length) → k < (P ++ Q).length →
      (∃ Q', (hs.foldl (fun acc h => (acc.1 ++ [GroupWordNode.mul acc.2 h], acc.1.length)) (P ++ Q, k)).1 =
          P ++ Q') ∧
        (hs.foldl (fun acc h => (acc.1 ++ [GroupWordNode.mul acc.2 h], acc.1.length)) (P ++ Q, k)).2 <
          (hs.foldl (fun acc h => (acc.1 ++ [GroupWordNode.mul acc.2 h], acc.1.length)) (P ++ Q, k)).1.length ∧
        ∀ {G : Type} [Group G] (leaf : ℕ → G), groupWordValue
          (hs.foldl (fun acc h => (acc.1 ++ [GroupWordNode.mul acc.2 h], acc.1.length)) (P ++ Q, k)).1 leaf
          (hs.foldl (fun acc h => (acc.1 ++ [GroupWordNode.mul acc.2 h], acc.1.length)) (P ++ Q, k)).2 =
            groupWordValue (P ++ Q) leaf k * (hs.map (groupWordValue P leaf)).prod by
    intro hs hhs
    obtain ⟨a, b, c⟩ := this hs [] 0 hhs (by simpa using h0)
    unfold prodWord
    simp only [List.append_nil] at a b c
    refine ⟨a, b, fun leaf => ?_⟩
    rw [c leaf, groupWordValue_zero hP, one_mul]
  intro hs
  induction hs with
  | nil => intro Q k _ hk; exact ⟨⟨Q, rfl⟩, hk, fun leaf => by simp⟩
  | cons h rest ih =>
      intro Q k hhs hk
      have hh := hhs h List.mem_cons_self
      have := ih (Q ++ [.mul k h]) (P ++ Q).length (fun x hx => hhs x (List.mem_cons_of_mem _ hx))
        (by simp)
      simp only [List.foldl_cons]
      rw [show (P ++ Q ++ [GroupWordNode.mul k h], (P ++ Q).length) =
        (P ++ (Q ++ [GroupWordNode.mul k h]), (P ++ Q).length) by simp]
      obtain ⟨a, b, c⟩ := this
      refine ⟨a, b, fun leaf => ?_⟩
      rw [c leaf, List.map_cons, List.prod_cons, ← mul_assoc]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      rw [← List.append_assoc, groupWordValue_push]
      simp only [GroupWordNode.read]
      rw [show (groupWordValuesFrom leaf [] (P ++ Q)).getD k 1 = groupWordValue (P ++ Q) leaf k from rfl,
        show (groupWordValuesFrom leaf [] (P ++ Q)).getD h 1 = groupWordValue (P ++ Q) leaf h from rfl,
        groupWordValue_append leaf P Q hh]

/-! ## The decorations of the translated program -/

/-- **The decorations of a decorated program lie below a bound.** -/
def DecosBelow (B : ℕ) (ext : DecoProgram) : Prop := ∀ h j, DecoNode.deco h j ∈ ext → h < B

/-- Decorations below a bound are preserved by concatenation. -/
theorem DecosBelow.append {B : ℕ} {ext more : DecoProgram} (h₁ : DecosBelow B ext) (h₂ : DecosBelow B more) :
    DecosBelow B (ext ++ more) := fun h j hm => by
  rcases List.mem_append.mp hm with hm | hm
  · exact h₁ h j hm
  · exact h₂ h j hm

/-- The decorations at a position of a program with decorations below a bound lie below it. -/
theorem decosAt_below {B : ℕ} {ext : DecoProgram} (hB : DecosBelow B ext) :
    ∀ (i x : ℕ), ∀ h ∈ decosAt ext i x, h < B := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro x h hh
      rw [decosAt] at hh
      split at hh
      · rename_i l r _
        split_ifs at hh with h1 h2 h3
        all_goals first | exact absurd hh List.not_mem_nil | exact ih _ (by assumption) _ h hh
      · rename_i j _
        split_ifs at hh with hj
        · exact ih j hj _ h hh
        · exact absurd hh List.not_mem_nil
      · rename_i g j hd
        split_ifs at hh with hj
        · rcases List.mem_cons.mp hh with rfl | hh
          · exact hB h j (List.mem_of_getElem? hd)
          · exact ih j hj _ h hh
        · exact absurd hh List.not_mem_nil
      · exact absurd hh List.not_mem_nil

/-- Repeating a decoration keeps the decorations below the bound. -/
theorem repDeco_decos {B : ℕ} {ps : DecoProgram} (hB : DecosBelow B ps) (d : ℕ) :
    ∀ n, DecosBelow B (repDeco ps d n).1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      cases n with
      | zero => simpa [repDeco] using hB
      | succ n =>
          have := ih ((n + 1) / 2) (by omega)
          rw [repDeco]
          split_ifs
          · refine DecosBelow.append this fun h j hm => ?_
            simp at hm
          · refine DecosBelow.append this fun h j hm => ?_
            simp at hm

/-- The constant copies keep the decorations below the bound. -/
theorem constCopies_decos {B : ℕ} {ps : DecoProgram} (hB : DecosBelow B ps) (c : Letter) (s : ℕ × ℕ) {g : ℕ}
    (hg : g < B) (n : ℕ) : DecosBelow B (constCopies ps c s g n).1 := by
  unfold constCopies
  refine repDeco_decos (DecosBelow.append hB fun h j hm => ?_) _ n
  simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, DecoNode.deco.injEq] at hm
  rw [hm.1]
  exact hg

/-- **The decorations of the translated value word are the group words of its normal forms.** -/
theorem translate_decos {B : ℕ} {nfs : List CutNF} (hnf : ∀ f, (nfs.getD f (.act false 0)).word < B)
    (wp : WProg) : DecosBelow B (translate nfs wp).1 := by
  suffices ∀ (ns : WProg) (st : DecoProgram × List (ℕ × ℕ × ℕ)), DecosBelow B st.1 →
      DecosBelow B (ns.foldl (transStep nfs) st).1 by
    exact this wp _ fun h j hm => by simp at hm
  intro ns
  induction ns with
  | nil => intro st h; exact h
  | cons n rest ih =>
      intro st h
      rw [List.foldl_cons]
      refine ih _ ?_
      cases n with
      | nil => exact h
      | unit c => exact DecosBelow.append h fun h' j hm => by simp at hm
      | cat a b => exact DecosBelow.append h fun h' j hm => by simp at hm
      | rev a => exact DecosBelow.append h fun h' j hm => by simp at hm
      | app f a =>
          have hw := hnf f
          rcases hf : nfs.getD f (.act false 0) with ⟨tg, g⟩ | ⟨c, s, g⟩
          · have hst : transStep nfs st (.app f a) =
                (st.1 ++ [.deco g (if tg then (st.2.getD a (0, 0, 0)).2.1 else (st.2.getD a (0, 0, 0)).1),
                  .deco g (if tg then (st.2.getD a (0, 0, 0)).1 else (st.2.getD a (0, 0, 0)).2.1)],
                  st.2 ++ [(st.1.length, st.1.length + 1, (st.2.getD a (0, 0, 0)).2.2)]) := by
              simp only [transStep, hf]
            rw [hst]
            rw [hf] at hw
            refine DecosBelow.append h fun h' j hm => ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false, DecoNode.deco.injEq] at hm
            rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hw
          · have hst : transStep nfs st (.app f a) =
                ((constCopies (constCopies st.1 c s g (st.2.getD a (0, 0, 0)).2.2).1 (dualLetter c) s g
                    (st.2.getD a (0, 0, 0)).2.2).1,
                  st.2 ++ [((constCopies st.1 c s g (st.2.getD a (0, 0, 0)).2.2).2,
                    (constCopies (constCopies st.1 c s g (st.2.getD a (0, 0, 0)).2.2).1 (dualLetter c) s g
                      (st.2.getD a (0, 0, 0)).2.2).2, (st.2.getD a (0, 0, 0)).2.2)]) := by
              simp only [transStep, hf]
            rw [hst]
            rw [hf] at hw
            exact constCopies_decos (constCopies_decos h c s hw _) _ s hw _

/-! ## Many terms -/

/-- **The group words of a list of terms**, compiled one after the other after a program, with their addresses. -/
def compileTerms (P : List GroupWordNode) : List AccTerm → List GroupWordNode × List ℕ
  | [] => (P, [])
  | g :: gs => ((compileTerms (compileTerm P g).1 gs).1,
      (compileTerm P g).2 :: (compileTerms (compileTerm P g).1 gs).2)

/-- Compiling terms extends the program and gives addresses whose values are the values of the
terms. -/
theorem compileTerms_spec : ∀ (gs : List AccTerm) (P : List GroupWordNode), P[0]? = some .one →
    (∃ Q, (compileTerms P gs).1 = P ++ Q) ∧ (compileTerms P gs).2.length = gs.length ∧
      ∀ t < gs.length, (compileTerms P gs).2.getD t 0 < (compileTerms P gs).1.length ∧
        (gs.getD t .one = .one → (compileTerms P gs).2.getD t 0 = 0) ∧
        ∀ {G : Type} [Group G] (leaf : ℕ → G),
          groupWordValue (compileTerms P gs).1 leaf ((compileTerms P gs).2.getD t 0) =
          (gs.getD t .one).eval leaf (fun _ => 1) := by
  intro gs
  induction gs with
  | nil => intro P _; exact ⟨⟨[], by simp [compileTerms]⟩, rfl, fun t ht => absurd ht (by simp)⟩
  | cons g gs ih =>
      intro P hP
      obtain ⟨⟨Q1, hQ1⟩, hlt1, hv1⟩ := compileTerm_spec hP g
      have hP1 : (compileTerm P g).1[0]? = some .one := by
        rw [hQ1, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hP).1]
        exact hP
      obtain ⟨⟨Q2, hQ2⟩, hlen, hw⟩ := ih _ hP1
      refine ⟨⟨Q1 ++ Q2, by simp only [compileTerms]; rw [hQ2, hQ1, List.append_assoc]⟩,
        by simp only [compileTerms, List.length_cons, hlen], fun t ht => ?_⟩
      cases t with
      | zero =>
          simp only [compileTerms, List.getD_cons_zero]
          refine ⟨by rw [hQ2, List.length_append]; omega, fun hg => ?_, fun leaf => ?_⟩
          · subst hg
            rfl
          · rw [hQ2, groupWordValue_append leaf _ _ hlt1, hv1 leaf]
      | succ t =>
          simp only [compileTerms, List.getD_cons_succ]
          exact hw t (by simp only [List.length_cons] at ht; omega)

/-! ## Members read at coordinates -/

/-- **A member read at coordinates of the values**: the member of the value at a coordinate under a group term on the
left, or a ratio `t a⁻¹ b` of members. -/
inductive MemberAt where
  | coord (x : ℕ) (g : AccTerm)
  | ratio (t a b : MemberAt)

namespace MemberAt

/-- **The member read off the values** in coordinate order (the unit off them). -/
def eval {G : Type} [Group G] (vals : List (CutValG G)) (leaf : ℕ → G) : MemberAt → G
  | .coord x g => g.eval leaf (fun _ => 1) * ((vals[x]?.map fun v => v.2.2).getD 1)
  | .ratio t a b => eval vals leaf t * (eval vals leaf a)⁻¹ * eval vals leaf b

/-- Every coordinate read lies below a bound. -/
def Below (n : ℕ) : MemberAt → Prop
  | .coord x _ => x < n
  | .ratio t a b => Below n t ∧ Below n a ∧ Below n b

/-- **The member read off the decorations** of the letters at the coordinates of a node of a decorated program. -/
def evalDecos {G : Type} [Group G] (ext : DecoProgram) (i : ℕ) (dv : ℕ → G) (leaf : ℕ → G) : MemberAt → G
  | .coord x g => g.eval leaf (fun _ => 1) * ((decosAt ext i x).map dv).prod
  | .ratio t a b => evalDecos ext i dv leaf t * (evalDecos ext i dv leaf a)⁻¹ * evalDecos ext i dv leaf b

/-- The member read off the decorations reads only the decorations there. -/
theorem evalDecos_congr {ext : DecoProgram} {i B : ℕ} (hB : ∀ x, ∀ h ∈ decosAt ext i x, h < B)
    {G : Type} [Group G] {dv dv' : ℕ → G} (hd : ∀ k < B, dv k = dv' k) (leaf : ℕ → G) :
    ∀ m : MemberAt, m.evalDecos ext i dv leaf = m.evalDecos ext i dv' leaf
  | .coord x g => by
      simp only [evalDecos]
      rw [List.map_congr_left fun k hk => hd k (hB x k hk)]
  | .ratio t a b => by
      simp only [evalDecos, evalDecos_congr hB hd leaf t, evalDecos_congr hB hd leaf a, evalDecos_congr hB hd leaf b]

/-- **The member read off the decorations is the member read off the values** they decorate. -/
theorem evalDecos_eq_eval {G : Type} [Group G] {ext : DecoProgram} {i : ℕ} {dv : ℕ → G} {vals : List (CutValG G)}
    (hw : (ext.word i).map (evalDeco dv) = vals) (leaf : ℕ → G) :
    ∀ m : MemberAt, m.Below vals.length → m.evalDecos ext i dv leaf = m.eval vals leaf
  | .coord x g, hx => by
      have hx' : x < (ext.word i).length := by
        have hx2 : x < vals.length := hx
        rw [← hw, List.length_map] at hx2
        exact hx2
      have h := member_at ext dv hx'
      rw [hw] at h
      simp only [evalDecos, eval, h, Option.getD_some]
  | .ratio t a b, ⟨ht, ha, hb⟩ => by
      simp only [evalDecos, eval, evalDecos_eq_eval hw leaf t ht, evalDecos_eq_eval hw leaf a ha,
        evalDecos_eq_eval hw leaf b hb]

end MemberAt

/-- **The ratio `t a⁻¹ b` of three group words** of a program, written after it. -/
def ratioWord (P : List GroupWordNode) (it ia ib : ℕ) : List GroupWordNode × ℕ :=
  (P ++ [.inv ia, .mul it P.length, .mul (P.length + 1) ib], P.length + 2)

/-- The value of a pushed product node is the product of the values. -/
theorem groupWordValue_push_mul {G : Type} [Group G] (ws : List GroupWordNode) (a b : ℕ) (leaf : ℕ → G) :
    groupWordValue (ws ++ [.mul a b]) leaf ws.length = groupWordValue ws leaf a * groupWordValue ws leaf b := by
  rw [groupWordValue_push]
  rfl

/-- The value of a pushed inverse node is the inverse of the value. -/
theorem groupWordValue_push_inv {G : Type} [Group G] (ws : List GroupWordNode) (a : ℕ) (leaf : ℕ → G) :
    groupWordValue (ws ++ [.inv a]) leaf ws.length = (groupWordValue ws leaf a)⁻¹ := by
  rw [groupWordValue_push]
  rfl

/-- The ratio word extends the program and gives an address whose value is the ratio. -/
theorem ratioWord_spec (P : List GroupWordNode) {it ia ib : ℕ} (ht : it < P.length) (hb : ib < P.length) :
    (∃ Q, (ratioWord P it ia ib).1 = P ++ Q) ∧ (ratioWord P it ia ib).2 < (ratioWord P it ia ib).1.length ∧
      ∀ {G : Type} [Group G] (leaf : ℕ → G), groupWordValue (ratioWord P it ia ib).1 leaf (ratioWord P it ia ib).2 =
        groupWordValue P leaf it * (groupWordValue P leaf ia)⁻¹ * groupWordValue P leaf ib := by
  refine ⟨⟨_, rfl⟩, by simp [ratioWord], fun leaf => ?_⟩
  have eF : P ++ [GroupWordNode.inv ia, .mul it P.length, .mul (P.length + 1) ib] =
      ((P ++ [GroupWordNode.inv ia]) ++ [.mul it P.length]) ++ [.mul (P.length + 1) ib] := by simp
  have l1 : (P ++ [GroupWordNode.inv ia]).length = P.length + 1 := by simp
  have l2 : ((P ++ [GroupWordNode.inv ia]) ++ [GroupWordNode.mul it P.length]).length = P.length + 2 := by simp
  have e2 : (P ++ [GroupWordNode.inv ia]) ++ [GroupWordNode.mul it P.length] =
      P ++ [GroupWordNode.inv ia, .mul it P.length] := by simp
  simp only [ratioWord]
  rw [eF, ← l2, groupWordValue_push_mul, ← l1, groupWordValue_push_mul, groupWordValue_push_inv, e2,
    groupWordValue_append leaf P _ hb, groupWordValue_append leaf P _ ht]

/-- **The group word of a member read at coordinates** of the word of the node `i` of a decorated program: the term
compiled, times the product of the decorations of the letter at the coordinate; a ratio by an inverse and two
products. -/
def memberWord (ext : DecoProgram) (i : ℕ) : List GroupWordNode → MemberAt → List GroupWordNode × ℕ
  | P, .coord x g =>
      ((prodWord (compileTerm P g).1 (decosAt ext i x)).1 ++
          [.mul (compileTerm P g).2 (prodWord (compileTerm P g).1 (decosAt ext i x)).2],
        (prodWord (compileTerm P g).1 (decosAt ext i x)).1.length)
  | P, .ratio t a b =>
      ratioWord (memberWord ext i (memberWord ext i (memberWord ext i P t).1 a).1 b).1 (memberWord ext i P t).2
        (memberWord ext i (memberWord ext i P t).1 a).2
        (memberWord ext i (memberWord ext i (memberWord ext i P t).1 a).1 b).2

/-- Appending to a program headed by the unit keeps it headed by the unit. -/
theorem getElem?_zero_of_prefix {P Q : List GroupWordNode} (hP : P[0]? = some .one) : (P ++ Q)[0]? = some .one := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hP).1]
  exact hP

/-- **The group word of a member read at coordinates has its value.** -/
theorem memberWord_spec {ext : DecoProgram} {i B : ℕ} (hB : ∀ x, ∀ h ∈ decosAt ext i x, h < B) :
    ∀ (m : MemberAt) (P : List GroupWordNode), P[0]? = some .one → B ≤ P.length →
      (∃ Q, (memberWord ext i P m).1 = P ++ Q) ∧ (memberWord ext i P m).2 < (memberWord ext i P m).1.length ∧
        ∀ {G : Type} [Group G] (leaf : ℕ → G), groupWordValue (memberWord ext i P m).1 leaf (memberWord ext i P m).2 =
          m.evalDecos ext i (groupWordValue P leaf) leaf := by
  intro m
  induction m with
  | coord x g =>
      intro P hP hBP
      obtain ⟨⟨Q1, hQ1⟩, hlt1, hv1⟩ := compileTerm_spec hP g
      have hP1 : (compileTerm P g).1[0]? = some .one := by rw [hQ1]; exact getElem?_zero_of_prefix hP
      have hd1 : ∀ h ∈ decosAt ext i x, h < (compileTerm P g).1.length := fun h hh => by
        rw [hQ1, List.length_append]; have := hB x h hh; omega
      obtain ⟨⟨Q2, hQ2⟩, hlt2, hv2⟩ := prodWord_spec hP1 (decosAt ext i x) hd1
      refine ⟨⟨Q1 ++ Q2 ++ [.mul (compileTerm P g).2 (prodWord (compileTerm P g).1 (decosAt ext i x)).2],
        by simp only [memberWord]; rw [hQ2, hQ1, List.append_assoc, List.append_assoc, List.append_assoc]⟩,
        by simp [memberWord], fun leaf => ?_⟩
      simp only [memberWord]
      rw [groupWordValue_push_mul, hv2 leaf, hQ2, groupWordValue_append leaf _ _ hlt1, hv1 leaf]
      simp only [MemberAt.evalDecos]
      congr 1
      congr 1
      refine List.map_congr_left fun h hh => ?_
      rw [hQ1, groupWordValue_append leaf _ _ (by have := hB x h hh; omega)]
  | ratio t a b iht iha ihb =>
      intro P hP hBP
      obtain ⟨⟨Qt, hQt⟩, hltt, hvt⟩ := iht P hP hBP
      have hPt : (memberWord ext i P t).1[0]? = some .one := by rw [hQt]; exact getElem?_zero_of_prefix hP
      have hBt : B ≤ (memberWord ext i P t).1.length := by rw [hQt, List.length_append]; omega
      obtain ⟨⟨Qa, hQa⟩, hlta, hva⟩ := iha _ hPt hBt
      have hPa : (memberWord ext i (memberWord ext i P t).1 a).1[0]? = some .one := by
        rw [hQa]; exact getElem?_zero_of_prefix hPt
      have hBa : B ≤ (memberWord ext i (memberWord ext i P t).1 a).1.length := by
        rw [hQa, List.length_append]; omega
      obtain ⟨⟨Qb, hQb⟩, hltb, hvb⟩ := ihb _ hPa hBa
      have hta : (memberWord ext i P t).2 <
          (memberWord ext i (memberWord ext i (memberWord ext i P t).1 a).1 b).1.length := by
        rw [hQb, hQa, List.length_append, List.length_append]; omega
      obtain ⟨⟨Qr, hQr⟩, hltr, hvr⟩ := ratioWord_spec _ hta hltb
      refine ⟨⟨Qt ++ Qa ++ Qb ++ Qr, ?_⟩, hltr, fun leaf => ?_⟩
      · simp only [memberWord]
        rw [hQr, hQb, hQa, hQt]
        simp only [List.append_assoc]
      · simp only [memberWord]
        rw [hvr leaf, hvb leaf, hQb, groupWordValue_append leaf _ _ hlta, hva leaf, hQa, List.append_assoc,
          groupWordValue_append leaf _ _ hltt, hvt leaf]
        simp only [MemberAt.evalDecos]
        have hdt : ∀ k < B, groupWordValue (memberWord ext i P t).1 leaf k = groupWordValue P leaf k := by
          intro k hk
          rw [hQt, groupWordValue_append leaf _ _ (by omega)]
        have hda : ∀ k < B, groupWordValue ((memberWord ext i P t).1 ++ Qa) leaf k = groupWordValue P leaf k := by
          intro k hk
          rw [groupWordValue_append leaf _ _ (by rw [hQt, List.length_append]; omega), hdt k hk]
        rw [MemberAt.evalDecos_congr hB hdt leaf a, MemberAt.evalDecos_congr hB hda leaf b]

/-- **The group words of members read at coordinates**, one after the other, with their addresses. -/
def memberWords (ext : DecoProgram) (i : ℕ) : List GroupWordNode → List MemberAt → List GroupWordNode × List ℕ
  | P, [] => (P, [])
  | P, m :: ms => ((memberWords ext i (memberWord ext i P m).1 ms).1,
      (memberWord ext i P m).2 :: (memberWords ext i (memberWord ext i P m).1 ms).2)

/-- **The group words of members read at coordinates have their values.** -/
theorem memberWords_spec {ext : DecoProgram} {i B : ℕ} (hB : ∀ x, ∀ h ∈ decosAt ext i x, h < B) :
    ∀ (ms : List MemberAt) (P : List GroupWordNode), P[0]? = some .one → B ≤ P.length →
      (∃ Q, (memberWords ext i P ms).1 = P ++ Q) ∧ (memberWords ext i P ms).2.length = ms.length ∧
        ∀ {G : Type} [Group G] (leaf : ℕ → G),
          (memberWords ext i P ms).2.map (groupWordValue (memberWords ext i P ms).1 leaf) =
          ms.map (MemberAt.evalDecos ext i (groupWordValue P leaf) leaf) := by
  intro ms
  induction ms with
  | nil => intro P _ _; exact ⟨⟨[], by simp [memberWords]⟩, rfl, fun leaf => rfl⟩
  | cons m ms ih =>
      intro P hP hBP
      obtain ⟨⟨Q1, hQ1⟩, hlt1, hv1⟩ := memberWord_spec hB m P hP hBP
      have hP1 : (memberWord ext i P m).1[0]? = some .one := by rw [hQ1]; exact getElem?_zero_of_prefix hP
      have hB1 : B ≤ (memberWord ext i P m).1.length := by rw [hQ1, List.length_append]; omega
      obtain ⟨⟨Q2, hQ2⟩, hlen, hw⟩ := ih _ hP1 hB1
      refine ⟨⟨Q1 ++ Q2, by simp only [memberWords]; rw [hQ2, hQ1, List.append_assoc]⟩,
        by simp only [memberWords, List.length_cons, hlen], fun leaf => ?_⟩
      simp only [memberWords, List.map_cons]
      have hd1 : ∀ k < B, groupWordValue (memberWord ext i P m).1 leaf k = groupWordValue P leaf k := by
        intro k hk
        rw [hQ1, groupWordValue_append leaf _ _ (by omega)]
      rw [hw leaf, hQ2, groupWordValue_append leaf _ _ hlt1, hv1 leaf]
      congr 1
      exact List.map_congr_left fun m' _ => MemberAt.evalDecos_congr hB hd1 leaf m'

/-! ## Concatenated terms and listed keys -/

/-- **The term of a list of terms**: the term itself for one, their concatenation otherwise (the empty literal for
none). -/
def joinSels {G : Type} : List (DecoSel R G) → DecoSel R G
  | [] => .lit []
  | [x] => x
  | x :: y :: rest => .cat x (joinSels (y :: rest))

/-- The denotation of joined selections is the concatenated denotation. -/
theorem den_joinSels (P : DecoProgram) (D : DecoReading R) :
    ∀ l : List (DecoSel R R.Perms), DecoSel.den P D (joinSels l) = l.flatMap (DecoSel.den P D)
  | [] => rfl
  | [x] => by simp [joinSels]
  | x :: y :: rest => by
      rw [joinSels, DecoSel.den, den_joinSels P D (y :: rest), List.flatMap_cons, List.flatMap_cons,
        List.flatMap_cons]

/-- Mapping joined selections is joining the mapped selections. -/
theorem map_joinSels {G G' : Type} (f : G → G') :
    ∀ l : List (DecoSel R G), (joinSels l).map f = joinSels (l.map (DecoSel.map f))
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      rw [joinSels, DecoSel.map, map_joinSels f (y :: rest)]
      rfl

/-- The slots of joined selections are the concatenated slots. -/
theorem slots_joinSels {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) :
    ∀ l : List (DecoSel R G), DecoSel.slots P dv (joinSels l) = l.flatMap (DecoSel.slots P dv)
  | [] => rfl
  | [x] => by simp [joinSels]
  | x :: y :: rest => by
      rw [joinSels, DecoSel.slots, slots_joinSels P dv (y :: rest), List.flatMap_cons, List.flatMap_cons,
        List.flatMap_cons]

/-- Joined selections with references below `n` have references below `n`. -/
theorem refsBelow_joinSels {G : Type} {n : ℕ} :
    ∀ l : List (DecoSel R G), (∀ x ∈ l, DecoSel.RefsBelow n x) → DecoSel.RefsBelow n (joinSels l)
  | [], _ => trivial
  | [x], h => h x List.mem_cons_self
  | x :: y :: rest, h => ⟨h x List.mem_cons_self,
      refsBelow_joinSels (y :: rest) fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

/-- Two lists with one list of keys: a key listed in one is listed in the other. -/
theorem exists_lookup_of_keys {β γ : Type} : ∀ (l : List (ℕ × β)) (l' : List (ℕ × γ)),
    l.map Prod.fst = l'.map Prod.fst → ∀ k y, l'.lookup k = some y → ∃ x, l.lookup k = some x
  | [], [], _, _, _, h => by simp [List.lookup] at h
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: l, b :: l', h, k, y, hy => by
      simp only [List.map_cons, List.cons.injEq] at h
      by_cases hk : k = b.1
      · refine ⟨a.2, ?_⟩
        have ha : (k == a.1) = true := by rw [h.1, hk]; exact beq_self_eq_true _
        simp [List.lookup, ha]
      · have hb : (k == b.1) = false := beq_false_of_ne hk
        have ha : (k == a.1) = false := by rw [h.1]; exact hb
        simp only [List.lookup, hb] at hy
        simp only [List.lookup, ha]
        exact exists_lookup_of_keys l l' h.2 k y hy

/-- A listed value is a value of the list. -/
theorem mem_of_lookup {β : Type} : ∀ (l : List (ℕ × β)) (k : ℕ) (y : β), l.lookup k = some y → (k, y) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | a :: l, k, y, h => by
      by_cases hk : k = a.1
      · have ha : (k == a.1) = true := by rw [hk]; exact beq_self_eq_true _
        simp only [List.lookup, ha, Option.some.injEq] at h
        subst h
        rw [hk]
        exact List.mem_cons_self
      · have ha : (k == a.1) = false := beq_false_of_ne hk
        simp only [List.lookup, ha] at h
        exact List.mem_cons_of_mem _ (mem_of_lookup l k y h)

/-- An element of a list is at its first index. -/
theorem getD_idxOf_of_mem {α : Type} [DecidableEq α] {l : List α} {a : α} (h : a ∈ l) (d : α) :
    l.idxOf a < l.length ∧ l.getD (l.idxOf a) d = a := by
  have hlt := List.idxOf_lt_length_of_mem h
  refine ⟨hlt, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf]

/-! ## The positions with sharing read off the values -/

namespace ReadSeg

/-- The slice of a run: its first coordinate and its length. -/
def key : ReadSeg R → Option (ℕ × ℕ)
  | .lit _ => none
  | .run st len _ _ _ => some (st, len)

/-- The group term of a run. -/
def term : ReadSeg R → Option AccTerm
  | .lit _ => none
  | .run _ _ _ _ g => some g

end ReadSeg

/-- **The data of the positions with sharing read off the values of the cut graph**: the function program of operation
2 and its value word with its root (the values in coordinate order), the segments read at the keys of the oracle and at
the inputs, and the members of the carried positions read at coordinates. -/
structure CutReads (R : RecordDatum L) where
  fp : List (FnNode CutCode)
  wp : WProg
  root : ℕ
  keys : List (ℕ × List (ReadSeg R))
  inputs : List (ℕ × ReadSeg R)
  carried : List (MemberAt × (ℕ × ℕ × Bool) × ℕ)

namespace CutReads

variable (c : CutReads R)

/-- All segments read. -/
def segs : List (ReadSeg R) := c.keys.flatMap Prod.snd ++ c.inputs.map Prod.snd

/-- The distinct slices of the runs read. -/
def runKeys : List (ℕ × ℕ) := (c.segs.filterMap ReadSeg.key).dedup

/-- The distinct group terms of the runs read. -/
def runTerms : List AccTerm := (c.segs.filterMap ReadSeg.term).dedup

/-- The normal forms of the functions, with their group words. -/
def nf : List GroupWordNode × List CutNF := compileFns c.fp

/-- The value word with the slices of the runs. -/
def sliced : WProg × List ℕ := WProg.sliceAll c.root c.wp c.runKeys

/-- The value word as decorated nodes. -/
def trans : DecoProgram × List (ℕ × ℕ × ℕ) := translate c.nf.2 c.sliced.1

/-- The node of the values in coordinate order. -/
def rootNode : ℕ := (c.trans.2.getD c.root (0, 0, 0)).1

/-- The group words of the terms of the runs. -/
def terms : List GroupWordNode × List ℕ := compileTerms c.nf.1 c.runTerms

/-- The group words of the members of the carried positions. -/
def members : List GroupWordNode × List ℕ := memberWords c.trans.1 c.rootNode c.terms.1 (c.carried.map Prod.fst)

/-- The entry of the slice of a run: the node of its values, the node of their duals, its length. -/
def runEntry (k : ℕ × ℕ) : ℕ × ℕ × ℕ := c.trans.2.getD (c.sliced.2.getD (c.runKeys.idxOf k) 0) (0, 0, 0)

/-- The address of the group word of a term of a run. -/
def termAddr (g : AccTerm) : ℕ := c.terms.2.getD (c.runTerms.idxOf g) 0

/-- **The term of a segment**: a literal letter, or one reference to a node of the slice of the run, under the group
word of its term. -/
def segSel : ReadSeg R → DecoSel R ℕ
  | .lit s => .lit [s]
  | .run st len rev dual g =>
      .ref (runNode (c.runEntry (st, len)).1 (c.runEntry (st, len)).2.1 rev dual) (c.termAddr g) (!rev)

/-- **The positions with sharing**: the value word as decorated nodes, the group words, the terms of the segments at the
keys and at the inputs, and the members of the carried positions. -/
def build : SharedPositions R :=
  (c.trans.1, c.members.1, c.keys.map (fun k => (k.1, joinSels (k.2.map c.segSel))),
    c.inputs.map (fun k => (k.1, c.segSel k.2)), List.zipWith (fun a m => (a, m.2)) c.members.2 c.carried)

/-- **The values in coordinate order** at a leaf assignment. -/
def vals {G : Type} [Group G] (leaf : ℕ → G) : List (CutValG G) :=
  WProg.word unitVal (fnEval (CutCode.eval leaf) c.fp) c.wp c.root

/-! ### The parts of the output -/

/-- The normal forms satisfy their invariant. -/
theorem nf_inv : NFInv c.fp c.nf := compileFns_spec c.fp

/-- The word of every normal form lies inside the normal form program. -/
theorem nf_word_lt (f : ℕ) : (c.nf.2.getD f (.act false 0)).word < c.nf.1.length := by
  have h := c.nf_inv
  by_cases hf : f < c.nf.2.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf, Option.getD_some]
    exact h.below _ (List.getElem_mem hf)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact (List.getElem?_eq_some_iff.mp h.unit).1

/-- The translated program has its decorations below the length of the normal form program. -/
theorem trans_decos : DecosBelow c.nf.1.length c.trans.1 := translate_decos c.nf_word_lt c.sliced.1

/-- The compiled terms extend the normal form program and give addresses of the run terms. -/
theorem terms_spec : (∃ Q, c.terms.1 = c.nf.1 ++ Q) ∧ c.terms.2.length = c.runTerms.length ∧
    ∀ t < c.runTerms.length, c.terms.2.getD t 0 < c.terms.1.length ∧
      (c.runTerms.getD t .one = .one → c.terms.2.getD t 0 = 0) ∧
      ∀ {G : Type} [Group G] (leaf : ℕ → G), groupWordValue c.terms.1 leaf (c.terms.2.getD t 0) =
        (c.runTerms.getD t .one).eval leaf (fun _ => 1) :=
  compileTerms_spec c.runTerms c.nf.1 c.nf_inv.unit

/-- The compiled terms extend the normal form program. -/
theorem terms_ext : ∃ Q, c.terms.1 = c.nf.1 ++ Q := c.terms_spec.1

/-- The compiled terms program is headed by the unit. -/
theorem terms_unit : c.terms.1[0]? = some .one := by
  obtain ⟨Q, hQ⟩ := c.terms_ext
  rw [hQ]
  exact getElem?_zero_of_prefix c.nf_inv.unit

/-- The normal form program is at most as long as the terms program. -/
theorem nf_le_terms : c.nf.1.length ≤ c.terms.1.length := by
  obtain ⟨Q, hQ⟩ := c.terms_ext
  rw [hQ, List.length_append]
  omega

/-- The members extend the terms program and give addresses of the carried members. -/
theorem members_spec : (∃ Q, c.members.1 = c.terms.1 ++ Q) ∧
    c.members.2.length = (c.carried.map Prod.fst).length ∧
    ∀ {G : Type} [Group G] (leaf : ℕ → G), c.members.2.map (groupWordValue c.members.1 leaf) =
      (c.carried.map Prod.fst).map (MemberAt.evalDecos c.trans.1 c.rootNode (groupWordValue c.terms.1 leaf) leaf) :=
  memberWords_spec (decosAt_below c.trans_decos c.rootNode) _ c.terms.1 c.terms_unit c.nf_le_terms

/-- The members program extends the normal form program. -/
theorem members_ext : ∃ Q, c.members.1 = c.nf.1 ++ Q := by
  obtain ⟨Q1, hQ1⟩ := c.terms_ext
  obtain ⟨Q2, hQ2⟩ := c.members_spec.1
  exact ⟨Q1 ++ Q2, by rw [hQ2, hQ1, List.append_assoc]⟩

/-- The functions of the normal forms read in the group words of the output are those of the function program. -/
theorem nfAct_members {G : Type} [Group G] (leaf : ℕ → G) :
    nfAct c.members.1 leaf c.nf.2 = fnEval (CutCode.eval leaf) c.fp := by
  funext f
  obtain ⟨Q, hQ⟩ := c.members_ext
  unfold nfAct
  rw [hQ, CutNF.eval_append Q leaf (c.nf_word_lt f), ← eval_getD_nf c.nf_inv leaf f]

/-- The sliced program extends the word program and gives addresses for the run keys. -/
theorem sliced_spec (hroot : c.root < c.wp.length) :
    (∃ extra, c.sliced.1 = c.wp ++ extra) ∧ c.sliced.2.length = c.runKeys.length ∧
      ∀ t < c.runKeys.length, c.sliced.2.getD t 0 < c.sliced.1.length ∧
        ∀ {V : Type} (val : ℕ → V) (act : ℕ → V → V),
          WProg.word val act c.sliced.1 (c.sliced.2.getD t 0) =
            ((WProg.word val act c.wp c.root).drop (c.runKeys.getD t (0, 0)).1).take (c.runKeys.getD t (0, 0)).2 :=
  WProg.sliceAll_spec c.root c.runKeys c.wp hroot

/-- The translation satisfies its invariant. -/
theorem trans_inv : TransInv c.members.1 c.nf.2 c.sliced.1 c.trans := translate_spec c.sliced.1

/-- The words of the value word in the extended program, at the group words of the output. -/
theorem word_sliced (hroot : c.root < c.wp.length) {G : Type} [Group G] (leaf : ℕ → G) :
    WProg.word unitVal (nfAct c.members.1 leaf c.nf.2) c.sliced.1 c.root = c.vals leaf := by
  obtain ⟨⟨e, he⟩, -, -⟩ := c.sliced_spec hroot
  rw [c.nfAct_members leaf, he, WProg.word_append _ _ _ _ hroot]
  rfl

/-- **The node of the values**: its decorated word reads the values in coordinate order. -/
theorem word_rootNode (hroot : c.root < c.wp.length) {G : Type} [Group G] (leaf : ℕ → G) :
    (c.trans.1.word c.rootNode).map (evalDeco (groupWordValue c.members.1 leaf)) = c.vals leaf := by
  rw [← c.word_sliced hroot leaf]
  exact ((c.trans_inv).getD leaf c.root).1

/-- **The slice of a run**: its nodes read its values and their duals. -/
theorem runEntry_spec (hroot : c.root < c.wp.length) {k : ℕ × ℕ} (hk : k ∈ c.runKeys) {G : Type} [Group G]
    (leaf : ℕ → G) :
    (c.trans.1.word (c.runEntry k).1).map (evalDeco (groupWordValue c.members.1 leaf)) =
        ((c.vals leaf).drop k.1).take k.2 ∧
      (c.trans.1.word (c.runEntry k).2.1).map (evalDeco (groupWordValue c.members.1 leaf)) =
        (((c.vals leaf).drop k.1).take k.2).map dualV ∧
      (c.runEntry k).1 < c.trans.1.length ∧ (c.runEntry k).2.1 < c.trans.1.length := by
  obtain ⟨hidx, hget⟩ := getD_idxOf_of_mem hk (0, 0)
  obtain ⟨-, -, hw⟩ := c.sliced_spec hroot
  obtain ⟨-, hword⟩ := hw _ hidx
  have hs : WProg.word unitVal (nfAct c.members.1 leaf c.nf.2) c.sliced.1
      (c.sliced.2.getD (c.runKeys.idxOf k) 0) = ((c.vals leaf).drop k.1).take k.2 := by
    rw [hword, hget, c.nfAct_members leaf]
    rfl
  obtain ⟨h1, h2, -, h4, h5⟩ := (c.trans_inv).getD leaf (c.sliced.2.getD (c.runKeys.idxOf k) 0)
  rw [hs] at h1 h2
  exact ⟨h1, h2, h4, h5⟩

/-- **The group word of a term of a run** has its value, and the unit its address `0`. -/
theorem termAddr_spec {g : AccTerm} (hg : g ∈ c.runTerms) :
    c.termAddr g < c.members.1.length ∧ (g = .one → c.termAddr g = 0) ∧
      ∀ {G : Type} [Group G] (leaf : ℕ → G),
        groupWordValue c.members.1 leaf (c.termAddr g) = g.eval leaf (fun _ => 1) := by
  obtain ⟨hidx, hget⟩ := getD_idxOf_of_mem hg .one
  obtain ⟨-, -, hw⟩ := c.terms_spec
  obtain ⟨hlt, hone, hval⟩ := hw _ hidx
  obtain ⟨Q2, hQ2⟩ := c.members_spec.1
  rw [hget] at hone hval
  refine ⟨by unfold termAddr; rw [hQ2, List.length_append]; omega, hone, fun leaf => ?_⟩
  unfold termAddr
  rw [hQ2, groupWordValue_append leaf _ _ hlt, hval leaf]

/-- The term of a segment refers to nodes of the output. -/
theorem refsBelow_segSel (hroot : c.root < c.wp.length) {sg : ReadSeg R} (hsg : sg ∈ c.segs) :
    DecoSel.RefsBelow c.trans.1.length (c.segSel sg) := by
  cases sg with
  | lit s => exact trivial
  | run st len rev dual g =>
      have hk : (st, len) ∈ c.runKeys := List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨_, hsg, rfl⟩)
      obtain ⟨-, -, h3, h4⟩ := c.runEntry_spec hroot hk (fun _ => (1 : R.Perms))
      show runNode _ _ rev dual < _
      unfold runNode
      split_ifs
      · exact h4
      · exact h3

/-- **A segment read off the output**: the term of a segment over the decorated nodes, its members the values of
their group words, reads the selected letters of the segment. -/
theorem den_segSel (hroot : c.root < c.wp.length) {sg : ReadSeg R} (hsg : sg ∈ c.segs) (leaf : ℕ → R.Perms)
    (D : DecoReading R) (hD : ∀ h, D.decoVal h = groupWordValue c.members.1 leaf h) :
    DecoSel.den c.trans.1 D ((c.segSel sg).map (groupWordValue c.members.1 leaf)) =
      segLetters D leaf (c.vals leaf) sg := by
  cases sg with
  | lit s => rfl
  | run st len rev dual g =>
      have hk : (st, len) ∈ c.runKeys := List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨_, hsg, rfl⟩)
      have hg : g ∈ c.runTerms := List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨_, hsg, rfl⟩)
      obtain ⟨h1, h2, -, -⟩ := c.runEntry_spec hroot hk leaf
      obtain ⟨-, -, hv⟩ := c.termAddr_spec hg
      simp only [segSel, DecoSel.map]
      rw [den_runRef h1 h2 D (funext hD) _ rev dual, hv leaf]
      rfl

/-- **The terms of the segments at a key** refer to nodes of the output and read their selected letters. -/
theorem joinSels_segSel (hroot : c.root < c.wp.length) {segs : List (ReadSeg R)} (hs : ∀ sg ∈ segs, sg ∈ c.segs) :
    DecoSel.RefsBelow c.trans.1.length (joinSels (segs.map c.segSel)) ∧
      ∀ (leaf : ℕ → R.Perms) (D : DecoReading R), (∀ h, D.decoVal h = groupWordValue c.members.1 leaf h) →
        DecoSel.den c.trans.1 D ((joinSels (segs.map c.segSel)).map (groupWordValue c.members.1 leaf)) =
          segs.flatMap (segLetters D leaf (c.vals leaf)) := by
  refine ⟨refsBelow_joinSels _ fun x hx => ?_, fun leaf D hD => ?_⟩
  · obtain ⟨sg, hsg, rfl⟩ := List.mem_map.mp hx
    exact c.refsBelow_segSel hroot (hs sg hsg)
  · rw [map_joinSels, den_joinSels, List.flatMap_map, List.flatMap_map]
    exact List.flatMap_congr fun sg hsg => c.den_segSel hroot (hs sg hsg) leaf D hD

/-- **A segment read off the output in any group**: the term of a segment over the decorated nodes, its members and
decorations the values of their group words, has the slots of the segment. -/
theorem slots_segSel (hroot : c.root < c.wp.length) {sg : ReadSeg R} (hsg : sg ∈ c.segs) {G : Type} [Group G]
    (leaf : ℕ → G) :
    DecoSel.slots c.trans.1 (groupWordValue c.members.1 leaf) ((c.segSel sg).map (groupWordValue c.members.1 leaf)) =
      segSlots leaf (c.vals leaf) sg := by
  cases sg with
  | lit s => rfl
  | run st len rev dual g =>
      have hk : (st, len) ∈ c.runKeys := List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨_, hsg, rfl⟩)
      have hg : g ∈ c.runTerms := List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨_, hsg, rfl⟩)
      obtain ⟨h1, h2, -, -⟩ := c.runEntry_spec hroot hk leaf
      obtain ⟨-, -, hv⟩ := c.termAddr_spec hg
      simp only [segSel, DecoSel.map]
      rw [slots_runRef h1 h2 _ rev dual, hv leaf]
      rfl

/-- **The terms of the segments at a key have the slots of the segments** in any group. -/
theorem slots_joinSels_segSel (hroot : c.root < c.wp.length) {segs : List (ReadSeg R)}
    (hs : ∀ sg ∈ segs, sg ∈ c.segs) {G : Type} [Group G] (leaf : ℕ → G) :
    DecoSel.slots c.trans.1 (groupWordValue c.members.1 leaf)
        ((joinSels (segs.map c.segSel)).map (groupWordValue c.members.1 leaf)) =
      segs.flatMap (segSlots leaf (c.vals leaf)) := by
  rw [map_joinSels, slots_joinSels, List.flatMap_map, List.flatMap_map]
  exact List.flatMap_congr fun sg hsg => c.slots_segSel hroot (hs sg hsg) leaf

/-- Zipping with the second components and projecting gives the two lists back. -/
theorem map_zipWith_pair {α β γ : Type} : ∀ (l₁ : List α) (l₂ : List (β × γ)), l₁.length = l₂.length →
    (List.zipWith (fun a m => (a, m.2)) l₁ l₂).map Prod.fst = l₁ ∧
      (List.zipWith (fun a m => (a, m.2)) l₁ l₂).map Prod.snd = l₂.map Prod.snd
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l₁, m :: l₂, h => by
      obtain ⟨h1, h2⟩ := map_zipWith_pair l₁ l₂ (by simpa using h)
      simp only [List.zipWith_cons_cons, List.map_cons, h1, h2, and_self]

/-- **The positions with sharing read off the values**: when the segments at the keys and at the inputs read,
off the summed letters, the selected letters of the oracle values and of the inputs, the strips are the two runs of one
slice under the unit, and the members of the carried positions off the rails are read at coordinates of the values, the
output holds the compact form of the instrumented elimination. -/
theorem positionsSharedAt_build {rail : Letter → Bool} {sm : Fin R.letters → Bool} {P : DecoProgram} {W : NodeW R}
    {isStrip : ℕ → Bool} {inp : List (ℕ × DecoSel R AccTerm)} (hroot : c.root < c.wp.length)
    (hkeys : c.keys.map Prod.fst = W.2.2.1.map Prod.fst)
    (hden : ∀ off σ segs, W.2.2.1.lookup off = some σ → c.keys.lookup off = some segs →
      ∀ (leaf : ℕ → R.Perms) (D : DecoReading R), (∀ a, rail a = true → sm (D.lo a) = true) →
        eraseSummed sm (DecoSel.den P D (σ.map (AccTerm.eval leaf (fun _ => 1)))) =
          eraseSummed sm (segs.flatMap (segLetters D leaf (c.vals leaf))))
    (hstrip : ∀ off l s t, StripAt isStrip W.1 off l s t → ∃ st len,
      c.keys.lookup off = some [.run st len false false .one, .run st len true true .one])
    (hcpos : c.carried.map (fun m => m.2) = (carriedOff rail P W.2.2.2).map (fun e => e.2))
    (hcval : ∀ leaf : ℕ → R.Perms, c.carried.map (fun m => m.1.eval (c.vals leaf) leaf) =
      (carriedOff rail P W.2.2.2).map (fun e => e.1.eval leaf (fun _ => 1)))
    (hcin : ∀ m ∈ c.carried, m.1.Below (WProg.wlen c.wp c.root))
    (hinp : c.inputs.map Prod.fst = inp.map Prod.fst)
    (hirun : ∀ t ∈ c.inputs, ∃ st len rev dual g, t.2 = .run st len rev dual g)
    (hiden : ∀ off σ sg, inp.lookup off = some σ → c.inputs.lookup off = some sg →
      ∀ (leaf : ℕ → R.Perms) (D : DecoReading R), (∀ a, rail a = true → sm (D.lo a) = true) →
        eraseSummed sm (DecoSel.den P D (σ.map (AccTerm.eval leaf (fun _ => 1)))) =
          eraseSummed sm (segLetters D leaf (c.vals leaf) sg)) :
    PositionsSharedAt rail sm P W isStrip inp c.build := by
  have hkseg : ∀ off segs, c.keys.lookup off = some segs → ∀ sg ∈ segs, sg ∈ c.segs := fun off segs h sg hsg =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨(off, segs), mem_of_lookup _ _ _ h, hsg⟩)
  have hiseg : ∀ off sg, c.inputs.lookup off = some sg → sg ∈ c.segs := fun off sg h =>
    List.mem_append_right _ (List.mem_map.mpr ⟨(off, sg), mem_of_lookup _ _ _ h, rfl⟩)
  have hturns : ∀ off, c.build.turns.lookup off = (c.keys.lookup off).map fun segs => joinSels (segs.map c.segSel) :=
    fun off => by
      show List.lookup off (c.keys.map fun t => (t.1, (fun segs => joinSels (segs.map c.segSel)) t.2)) = _
      exact lookup_map_snd (fun segs => joinSels (segs.map c.segSel)) off c.keys
  have hins : ∀ off, c.build.inputs.lookup off = (c.inputs.lookup off).map c.segSel :=
    fun off => by
      show List.lookup off (c.inputs.map fun t => (t.1, c.segSel t.2)) = _
      exact lookup_map_snd c.segSel off c.inputs
  have hex : c.build.extra = c.trans.1 := rfl
  have hwo : c.build.words = c.members.1 := rfl
  have hlen : c.members.2.length = c.carried.length := by rw [c.members_spec.2.1, List.length_map]
  obtain ⟨hz1, hz2⟩ := map_zipWith_pair c.members.2 c.carried hlen
  refine ⟨?_, ?_, fun off σ hσ => ?_, fun off l s t hst => ?_, ?_, fun leaf => ?_, ?_, fun off σ hσ => ?_⟩
  · obtain ⟨Q, hQ⟩ := c.members_ext
    show c.members.1[0]? = some .one
    rw [hQ]
    exact getElem?_zero_of_prefix c.nf_inv.unit
  · show (c.keys.map fun k => (k.1, joinSels (k.2.map c.segSel))).map Prod.fst = _
    rw [List.map_map]
    exact hkeys
  · obtain ⟨segs, hsegs⟩ := exists_lookup_of_keys c.keys W.2.2.1 hkeys off σ hσ
    obtain ⟨hrb, hdn⟩ := c.joinSels_segSel hroot (hkseg off segs hsegs)
    refine ⟨_, by rw [hturns, hsegs]; rfl, hrb, fun leaf D hD hR => ?_⟩
    rw [hex, hwo, hdn leaf D hD]
    exact (hden off σ segs hσ hsegs leaf D hR).symm
  · obtain ⟨st, len, hl⟩ := hstrip off l s t hst
    have hm : ReadSeg.run st len false false .one ∈ c.segs := hkseg off _ hl _ List.mem_cons_self
    have hk : (st, len) ∈ c.runKeys := List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
    have hg : AccTerm.one ∈ c.runTerms := List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
    obtain ⟨-, -, h3, -⟩ := c.runEntry_spec hroot hk (fun _ => (1 : R.Perms))
    obtain ⟨-, hone, -⟩ := c.termAddr_spec hg
    refine ⟨(c.runEntry (st, len)).1, true, h3, ?_⟩
    rw [hturns, hl]
    simp only [Option.map_some, List.map_cons, List.map_nil, joinSels, segSel, runNode, Bool.xor_false,
      Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hone rfl]
  · show (List.zipWith (fun a m => (a, m.2)) c.members.2 c.carried).map (fun e => e.2) = _
    rw [← hcpos]
    exact hz2
  · show (List.zipWith (fun a m => (a, m.2)) c.members.2 c.carried).map
        (fun e => groupWordValue c.members.1 leaf e.1) = _
    have hf : (fun e : ℕ × (ℕ × ℕ × Bool) × ℕ => groupWordValue c.members.1 leaf e.1) =
        groupWordValue c.members.1 leaf ∘ Prod.fst := rfl
    rw [← hcval leaf, hf, ← List.map_map, hz1, c.members_spec.2.2 leaf, List.map_map]
    obtain ⟨Q2, hQ2⟩ := c.members_spec.1
    have hd : ∀ k < c.nf.1.length, groupWordValue c.terms.1 leaf k = groupWordValue c.members.1 leaf k := by
      intro k hk
      rw [hQ2, groupWordValue_append leaf _ _ (by have := c.nf_le_terms; omega)]
    refine List.map_congr_left fun m hm => ?_
    simp only [Function.comp_apply]
    rw [MemberAt.evalDecos_congr (decosAt_below c.trans_decos c.rootNode) hd leaf m.1,
      MemberAt.evalDecos_eq_eval (c.word_rootNode hroot leaf) leaf m.1 ?_]
    have hb := hcin m hm
    have hl : (c.vals leaf).length = WProg.wlen c.wp c.root := WProg.length_word _ _ _ _
    rw [hl]
    exact hb
  · show (c.inputs.map fun k => (k.1, c.segSel k.2)).map Prod.fst = _
    rw [List.map_map]
    exact hinp
  · obtain ⟨sg, hsg⟩ := exists_lookup_of_keys c.inputs inp hinp off σ hσ
    obtain ⟨st, len, rev, dual, g, hsgr⟩ := hirun (off, sg) (mem_of_lookup _ _ _ hsg)
    have hmem := hiseg off sg hsg
    simp only at hsgr
    subst hsgr
    refine ⟨_, _, _, by rw [hins, hsg]; rfl, c.refsBelow_segSel hroot hmem, fun leaf D hD hR => ?_⟩
    rw [show (DecoSel.ref (runNode (c.runEntry (st, len)).1 (c.runEntry (st, len)).2.1 rev dual) (c.termAddr g)
        (!rev) : DecoSel R ℕ) = c.segSel (.run st len rev dual g) from rfl, hex, hwo, c.den_segSel hroot hmem leaf D hD]
    exact (hiden off σ _ hσ hsg leaf D hR).symm

end CutReads

end CutGraph

end SymPlGH.Record.Direct
