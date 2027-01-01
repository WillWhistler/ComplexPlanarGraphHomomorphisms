module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyData
public import SymPlGH.Paper.Section14PlusDiscFamilyTakeTreeProgram
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLegs

/-! Counting the top-level items of a symbolic body for the keys of a juxtaposition (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (takeP takeP_run mapWithProgram mapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (subP subP_run addP addP_run orBP_run isNatProgram isNatProgram_run)

variable {P : PlusData} {I : Type} {eI : BitEncoding I}

namespace KeyBody

/-- The first counter tracks pending trees. When only the outer body remains,
count its next item unless its tag is the terminator. -/
def bodyStep (s : ℕ × ℕ) (t : DTok P) : ℕ × ℕ :=
  (s.1 - 1 + dTreeArity t.1,
    if s.1 = 1 then (if t.1 = 6 then s.2 else s.2 + 1) else s.2)

/-- A complete inner tree consumes one pending tree and preserves the count. -/
private def Inner (ts : List (DTok P)) : Prop :=
  ∀ a b : ℕ, ts.foldl bodyStep (a + 2, b) = (a + 1, b)

private theorem leaf (t : DTok P) (h : dTreeArity t.1 = 0) : Inner [t] := by
  intro a b
  simp [bodyStep, h]

private theorem unary (t : DTok P) (h : dTreeArity t.1 = 1)
    {xs : List (DTok P)} (hx : Inner xs) : Inner (t :: xs) := by
  intro a b
  rw [List.foldl_cons, bodyStep]
  simpa [h] using hx a b

private theorem binary (t : DTok P) (h : dTreeArity t.1 = 2)
    {xs ys : List (DTok P)} (hx : Inner xs) (hy : Inner ys) : Inner (t :: (xs ++ ys)) := by
  intro a b
  rw [List.foldl_cons, bodyStep, List.foldl_append]
  simp only [h, Nat.succ.injEq, Nat.succ_ne_zero, ite_false]
  rw [show a + 2 - 1 = a + 1 by omega, hx (a + 1) b]
  exact hy a b

private theorem term : ∀ t : STerm P, Inner (Term.stoks t)
  | .atom _ => by rw [Term.stoks]; exact leaf _ rfl
  | .ident _ => by rw [Term.stoks]; exact leaf _ rfl
  | .comp f g => by rw [Term.stoks]; exact binary _ rfl (term f) (term g)
  | .tensor f g => by rw [Term.stoks]; exact binary _ rfl (term f) (term g)

variable (Cat : PlusCatalogue P) (ws : WordProgram)

mutual
private theorem disc : ∀ d : SDisc P, Inner (Disc.stoks Cat ws d)
  | .local _ none b => by rw [Disc.stoks]; exact unary _ rfl (body b)
  | .local _ (some l) b => by rw [Disc.stoks]; exact binary _ rfl (term l) (body b)
  | .wrap _ _ chi d => by rw [Disc.stoks]; exact binary _ rfl (term chi) (disc d)
  | .bend _ => by rw [Disc.stoks]; exact leaf _ rfl
  | .pairing d _ _ _ _ => by rw [Disc.stoks]; exact unary _ rfl (disc d)
  | .bendFront _ d _ => by rw [Disc.stoks]; exact unary _ rfl (disc d)

private theorem body : ∀ b : SBody P, Inner (Body.stoks Cat ws b)
  | .nil => by rw [Body.stoks]; exact leaf _ rfl
  | .disc d r => by rw [Body.stoks]; exact binary _ rfl (disc d) (body r)
  | .leg _ r => by rw [Body.stoks]; exact unary _ rfl (body r)
end

theorem bodyCount : ∀ (u : SBody P) (v : Body Letter (Piece P)),
    BodyRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws) u v →
    ∀ b : ℕ, (Body.stoks Cat ws u).foldl bodyStep (1, b) = (0, b + v.items.length)
  | .nil, .nil, _, _ => rfl
  | .disc d r, .disc _ s, h, b => by
    rw [Body.stoks, List.foldl_cons, List.foldl_append]
    change (Body.stoks Cat ws r).foldl bodyStep ((Disc.stoks Cat ws d).foldl bodyStep (2,b+1)) = _
    rw [disc Cat ws d 0 (b+1), bodyCount r s h.2 (b+1)]
    simp only [Body.items, List.length_cons, Prod.mk.injEq, true_and]
    omega
  | .leg _ r, .leg _ s, h, b => by
    rw [Body.stoks, List.foldl_cons]
    change (Body.stoks Cat ws r).foldl bodyStep (1,b+1) = _
    rw [bodyCount r s h.2 (b+1)]
    simp only [Body.items, List.length_cons, Prod.mk.injEq, true_and]
    omega
  | .nil, .disc _ _, h, _ => h.elim
  | .nil, .leg _ _, h, _ => h.elim
  | .disc _ _, .nil, h, _ => h.elim
  | .disc _ _, .leg _ _, h, _ => h.elim
  | .leg _ _, .nil, h, _ => h.elim
  | .leg _ _, .disc _ _, h, _ => h.elim

private theorem length_le (ts : List (DTok P)) (s : ℕ × ℕ) :
    (ts.foldl bodyStep s).2 ≤ s.2 + ts.length := by
  induction ts generalizing s with
  | nil => exact le_rfl
  | cons t ts ih =>
    rw [List.foldl_cons, List.length_cons]
    refine (ih _).trans ?_
    simp only [bodyStep]
    split_ifs <;> omega

def bodyStepP : Program ((ℕ × ℕ) × DTok P) (ℕ × ℕ)
    (prodBitEncoding dTreeStateBits (dtokBits P)) dTreeStateBits :=
  let s := projectFirst dTreeStateBits (dtokBits P)
  let a := (projectFirst NB NB).comp s
  let b := (projectSecond NB NB).comp s
  let tag := (projectFirst NB _).comp (projectSecond dTreeStateBits (dtokBits P))
  let one := constant _ NB 1
  let next := ifProgram (isNatProgram a 1) (ifProgram (isNatProgram tag 6) b (addP b one)) b
  (addP (subP a one) (dTreeArityP tag)).fanout next

private theorem arity_run (i : Program I ℕ eI NB) (x : I) :
    (dTreeArityP i).run x = dTreeArity (i.run x) := by
  simp only [dTreeArityP, dTreeArity, ifProgram_run, orBP_run, isNatProgram_run, constant_run,
    Bool.or_eq_true, decide_eq_true_eq]

private theorem stepP_run (s : ℕ × ℕ) (t : DTok P) : bodyStepP.run (s,t) = bodyStep s t := by
  simp only [bodyStepP, bodyStep, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, addP_run, subP_run, constant_run, arity_run,
    ifProgram_run, isNatProgram_run]
  split_ifs <;> simp_all

private theorem step_size (s : ℕ × ℕ) (t : DTok P) :
    dTreeStateBits.size (bodyStep s t) ≤ dTreeStateBits.size s + 5 := by
  have har : dTreeArity t.1 ≤ 2 := by unfold dTreeArity; split_ifs <;> decide
  have h₁ : NB.size (s.1 - 1 + dTreeArity t.1) ≤ NB.size s.1 + 2 :=
    (natBitEncoding_size_mono (show s.1 - 1 + dTreeArity t.1 ≤ s.1 + 2 by omega)).trans
      ((natBitEncoding_size_succ_le _).trans (Nat.add_le_add_right (natBitEncoding_size_succ_le _) _))
  have h₂ : NB.size (s.2 + 1) ≤ NB.size s.2 + 1 := natBitEncoding_size_succ_le _
  simp only [bodyStep, dTreeStateBits, prodBitEncoding_size]
  split_ifs <;> omega

def foldP : Program ((ℕ × ℕ) × List (DTok P)) (ℕ × ℕ)
    (prodBitEncoding dTreeStateBits (dtoksBits P)) dTreeStateBits :=
  linFold dTreeStateBits (dtokBits P) bodyStepP 0 5 (by
    intro s t
    rw [stepP_run, zero_mul, Nat.add_zero]
    exact step_size s t)

private theorem foldP_run (s : ℕ × ℕ) (ts : List (DTok P)) :
    foldP.run (s,ts) = ts.foldl bodyStep s := by
  simp only [foldP, linFold_run, stepP_run]

end KeyBody

variable (A : Program I (TokParts P) eI (tokPartsBits P))

/-- A list of placeholders whose length is the number of right tensor steps
needed to pass the outer items of the body. -/
def keyBodyP : Program I (List Item) eI ItemsB :=
  let body := (projectFirst (optionBitEncoding (dtoksBits P)) _).comp ((projectSecond _ _).comp A)
  let ts := (optionGetD (dtoksBits P) []).comp body
  let state := KeyBody.foldP.comp ((constant eI dTreeStateBits (1, 0)).fanout ts)
  let n := (projectSecond NB NB).comp state
  mapWithProgram (takeP n ts) (constant _ itemBits (.node 0 false))

theorem keyBodyP_run (x : I) (Cat : PlusCatalogue P) (ws : WordProgram)
    (sa : SNodeParts P) (na : NodeParts P)
    (ha : A.run x = sa.toks Cat ws) (hra : NPRel Cat ws sa na) :
    ((keyBodyP A).run x).length = (na.body.map fun bd => bd.items.length).getD 0 := by
  have hr := hra.2.1
  let ts := (sa.body.map (Body.stoks Cat ws)).getD []
  have hn : (ts.foldl KeyBody.bodyStep (1, 0)).2 ≤ ts.length := by
    simpa using KeyBody.length_le ts (1, 0)
  simp only [keyBodyP, mapWithProgram_run, List.length_map, takeP_run, List.length_take,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ha,
    SNodeParts.toks, constant_run, KeyBody.foldP_run, optionGetD_run]
  change min (ts.foldl KeyBody.bodyStep (1, 0)).2 ts.length = _
  rw [Nat.min_eq_left hn]
  unfold ts
  cases hu : sa.body <;> cases hv : na.body <;> rw [hu,hv] at hr
  · rfl
  · exact hr.elim
  · exact hr.elim
  · simp only [Option.map_some, Option.getD_some, KeyBody.bodyCount Cat ws _ _ hr, Nat.zero_add]


end SymPlGH.Paper.Section14Composite
