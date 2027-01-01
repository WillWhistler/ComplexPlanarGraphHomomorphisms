module

public import SymPlGH.Decision.Spaces.Graded.SymHsym
public import SymPlGH.Decision.Bounded.Fill
public import SymPlGH.Decision.Lists
public import SymPlGH.Decision.Compile.Bal.ProgPass

/-!
# The expression bound of the symmetric maps is computable (Theorem 45.2)

Theorem 45.2 (the universal diagram lists of Lemma 43.1 are computed first. That preliminary algorithm uses only
the integer shapes; Lemma 43.1): the universal symmetric shape `symShape p m` is a primitive recursive function of
`p` and `m` (`symShape_primrec`), the token lists of the words of depth at most `L` in two letters are a primitive
recursive function of `L` (`depthToks`, `depthToks_eq`), and the bound `symEs p m L` is the largest length of a token
list of the universal lists at their pairs, a computable function of `(p, m, L)` (`symEs_computable`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Compile.Bal.Univ SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

/-! ### The universal symmetric shape as integers -/

/-- The token of a letter: `2` for `D`, `3` for `D̄`. -/
def tokB (a : Bool) : ℕ := if a then 2 else 3

/-- **The tokens of the right-nested word on a list of letters.** -/
def canonToks : List Bool → List ℕ
  | [] => [0]
  | a :: l => (a :: l).map tokB ++ List.replicate l.length 1

/-- The token encoding of the canonical word of a list is its canonical tokens. -/
theorem tB_canonL : ∀ l : List Bool, tB (canonL l) = canonToks l
  | [] => rfl
  | [a] => by cases a <;> rfl
  | a :: b :: l => by
    have ih := tB_canonL (b :: l)
    have e1 : tB (canonL (a :: b :: l)) = [tokB a] ++ tB (canonL (b :: l)) ++ [1] := by
      cases a <;> rfl
    rw [e1, ih]
    simp only [canonToks, List.map_cons, List.length_cons, List.replicate_succ', List.cons_append, List.nil_append,
      List.append_assoc]

/-- The symmetric generators of the universal symmetric shape as integer lists. -/
def symGensL (p m : ℕ) : List (List ℕ × List ℕ × ℕ) :=
  [([0], [2, 3, 1], 0), ([0], [3, 2, 1], 0)] ++
    (boolLists m).flatMap fun l => List.replicate (p ^ l.length) ([0], canonToks l, 0)

/-- The symmetric generators of the symmetric shape are the listed generators. -/
theorem symGens_eq (p m : ℕ) : (symShape p m).symGens = symGensL p m := by
  rw [symShape_symGens, symIdx, List.map_append, List.map_flatMap]
  congr 1
  congr 1
  funext l
  rw [List.map_map]
  have e : ((fun g : Bool ⊕ (List Bool × ℕ) => (tB (symIdxW g).1, tB (symIdxW g).2, 0)) ∘
      fun i => (.inr (l, i) : Bool ⊕ (List Bool × ℕ))) = fun _ => ([0], canonToks l, 0) := by
    funext i
    simp only [Function.comp_apply, symIdxW, tB_canonL]
    rfl
  rw [e, List.map_const', List.length_range]

/-- The universal symmetric shape with its generators as integer lists. -/
def symShapeT (p m : ℕ) : Shape := ([p, p], 2, [], [], [], [], [], symGensL p m, [], [], [], 1, [], [])

/-- The symmetric shape is its token form. -/
theorem symShape_eq (p m : ℕ) : symShape p m = symShapeT p m := by
  have h := symGens_eq p m
  rw [symShape_symGens] at h
  unfold symShape symShapeT
  rw [h]

/-! ### Primitive recursion -/

/-- The boolean lists of length at most `n` unfold as a recursion. -/
theorem boolLists_eq_rec : ∀ n, boolLists n =
    Nat.rec ([[]] : List (List Bool)) (fun _ IH => [] :: IH.flatMap fun l => [false :: l, true :: l]) n
  | 0 => rfl
  | n + 1 => by rw [boolLists, boolLists_eq_rec n]

/-- The function `boolLists` is primitive recursive. -/
theorem boolLists_primrec : Primrec boolLists := by
  refine (Primrec.nat_rec₁ ([[]] : List (List Bool)) (f := fun _ (IH : List (List Bool)) =>
    [] :: IH.flatMap fun l => [false :: l, true :: l]) ?_).of_eq fun n => (boolLists_eq_rec n).symm
  have hg : Primrec₂ fun (_ : ℕ × List (List Bool)) (l : List Bool) => [false :: l, true :: l] :=
    (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
      (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)
        (Primrec.const ([] : List (List Bool))))).to₂
  have h1 : Primrec fun q : ℕ × List (List Bool) => ([] : List Bool) :: q.2.flatMap fun l => [false :: l, true :: l] :=
    Primrec.list_cons.comp (Primrec.const ([] : List Bool)) (Primrec.list_flatMap Primrec.snd hg)
  exact h1.to₂

/-- The function `canonToks` is primitive recursive. -/
theorem canonToks_primrec : Primrec canonToks := by
  refine (Primrec.list_casesOn (f := fun l : List Bool => l) (g := fun _ => [0])
    (h := fun _ (q : Bool × List Bool) => (q.1 :: q.2).map tokB ++ List.replicate q.2.length 1)
    Primrec.id (Primrec.const [0]) ?_).of_eq fun l => by cases l <;> rfl
  refine (Primrec.list_append.comp (Primrec.list_map (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)) ((Primrec.dom_bool tokB).comp Primrec.snd).to₂)
    (Primrec.list_replicate.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const 1))).to₂

/-- `symGensL` is primitive recursive as a function of the tuple of its arguments. -/
theorem symGensL_primrec : Primrec fun x : ℕ × ℕ => symGensL x.1 x.2 := by
  refine Primrec.list_append.comp (Primrec.const _) (Primrec.list_flatMap (boolLists_primrec.comp Primrec.snd) ?_)
  exact (Primrec.list_replicate.comp ((Primrec₂.unpaired'.1 Nat.Primrec.pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ)).comp
    (Primrec.fst.comp Primrec.fst)
    (Primrec.list_length.comp Primrec.snd)) (Primrec.pair (Primrec.const [0])
      (Primrec.pair (canonToks_primrec.comp Primrec.snd) (Primrec.const 0)))).to₂

open Expr in
/-- The universal symmetric shape as a program in `p` and `m`. -/
def symShapeE {Γ : List Ty} (p m : Expr Γ .nat) : Expr Γ Prog.shapeT :=
  .pair (cons p (cons p (.const []))) (.pair (.const 2) (.pair (.const []) (.pair (.const []) (.pair (.const [])
    (.pair (.const []) (.pair (.const []) (.pair (.prim (σ := .prod .nat .nat) (τ := .list Prog.genT)
      (fun x => symGensL x.1 x.2) symGensL_primrec (.pair p m)) (.pair (.const []) (.pair (.const [])
        (.pair (.const []) (.pair (.const 1) (.pair (.const []) (.const [])))))))))))))

/-! ### The words of bounded depth -/

/-- **The token lists of the words of depth at most `D` in two letters.** -/
def depthToks : ℕ → List (List ℕ)
  | 0 => [[0], [2], [3]]
  | D + 1 => [[0], [2], [3]] ++ (depthToks D).flatMap fun u => (depthToks D).map fun v => u ++ v ++ [1]

/-- The tokens of depth at most `D` are the encodings of the words of that depth. -/
theorem depthToks_eq : ∀ D, depthToks D = (wordsD 2 D).map encW
  | 0 => rfl
  | D + 1 => by
    rw [depthToks, depthToks_eq D, wordsD, List.map_append, List.map_flatMap, List.flatMap_map]
    congr 1
    congr 1
    funext U
    rw [List.map_map, List.map_map]
    rfl

/-- The tokens of depth at most `D` unfold as a recursion. -/
theorem depthToks_eq_rec : ∀ D, depthToks D = Nat.rec ([[0], [2], [3]] : List (List ℕ))
    (fun _ IH => [[0], [2], [3]] ++ IH.flatMap fun u => IH.map fun v => u ++ v ++ [1]) D
  | 0 => rfl
  | D + 1 => by rw [depthToks, depthToks_eq_rec D]

/-- The function `depthToks` is primitive recursive. -/
theorem depthToks_primrec : Primrec depthToks := by
  refine (Primrec.nat_rec₁ ([[0], [2], [3]] : List (List ℕ)) (f := fun _ (IH : List (List ℕ)) =>
    [[0], [2], [3]] ++ IH.flatMap fun u => IH.map fun v => u ++ v ++ [1]) ?_).of_eq fun D => (depthToks_eq_rec D).symm
  have hg : Primrec₂ fun (q : ℕ × List (List ℕ)) (u : List ℕ) => q.2.map fun v => u ++ v ++ [1] :=
    (Primrec.list_map ((Primrec.snd (α := ℕ) (β := List (List ℕ))).comp Primrec.fst)
      (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const ([1] : List ℕ))).to₂).to₂
  have h1 : Primrec fun q : ℕ × List (List ℕ) =>
      ([[0], [2], [3]] : List (List ℕ)) ++ q.2.flatMap fun u => q.2.map fun v => u ++ v ++ [1] :=
    Primrec.list_append.comp (Primrec.const _) (Primrec.list_flatMap Primrec.snd hg)
  exact h1.to₂

/-- The pairs of token lists of the words of depth at most `L`. -/
def pairsW (L : ℕ) : List (List ℕ × List ℕ) := (depthToks L).flatMap fun u => (depthToks L).map fun v => (u, v)

/-- The function `pairsW` is primitive recursive. -/
theorem pairsW_primrec : Primrec pairsW :=
  Primrec.list_flatMap depthToks_primrec
    (Primrec.list_map (depthToks_primrec.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

/-! ### The bound as a fold -/

/-- The maximum of an append is the larger maximum. -/
theorem foldr_max_append (A B : List ℕ) : (A ++ B).foldr max 0 = max (A.foldr max 0) (B.foldr max 0) := by
  induction A with
  | nil => simp
  | cons a A ih => simp [ih, max_assoc]

/-- Folding the maximum of the maxima of `F x` over a list from `a` gives the maximum of `a` and
    the maximum of the `flatMap`. -/
theorem foldl_max_eq {α : Type} (F : α → List ℕ) : ∀ (l : List α) (a : ℕ),
    l.foldl (fun acc x => max acc ((F x).foldr max 0)) a = max a ((l.flatMap F).foldr max 0)
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_max_eq F l, List.flatMap_cons, foldr_max_append, max_assoc]

/-- The largest length of a token list of a universal list. -/
def univMaxLen (x : Shape × (List ℕ × List ℕ)) : ℕ := ((x.1.univQ x.2.1 x.2.2).map List.length).foldr max 0

/-- The function `univMaxLen` is computable. -/
theorem univMaxLen_computable : Computable univMaxLen := by
  have h : Primrec fun ls : List (List ℕ) => (ls.map List.length).foldr max 0 :=
    (Primrec.list_foldr (Primrec.list_map Primrec.id (Primrec.list_length.comp Primrec.snd).to₂) (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl
  exact h.to_comp.comp Prog.univQ_computable

/-- The symmetric token bound is the largest universal length over the word pairs. -/
theorem symTok_eq_foldl (p m L : ℕ) :
    symTok p m L = (pairsW L).foldl (fun acc q => max acc (univMaxLen (symShape p m, q))) 0 := by
  have h := foldl_max_eq (fun q : List ℕ × List ℕ => ((symShape p m).univQ q.1 q.2).map List.length) (pairsW L) 0
  simp only [Nat.zero_max] at h
  simp only [univMaxLen]
  rw [h, symTok, pairsW, depthToks_eq, List.flatMap_map, List.flatMap_assoc]
  simp only [List.flatMap_map]

/-! ### The program -/

open Expr in
/-- **The bound `symTok` as a program**: a fold over the pairs of token lists of the words of depth at most `L`. -/
def symTokP : Expr [.prod .nat (.prod .nat .nat)] .nat :=
  .fold (.prim (σ := .nat) (τ := .list (.prod (.list .nat) (.list .nat))) pairsW pairsW_primrec (snd (snd v0)))
    (.const 0)
    (prim₂ (α := .nat) (β := .nat) (τ := .nat) max Primrec.nat_max v1
      (.comp (σ := .prod Prog.shapeT (.prod (.list .nat) (.list .nat))) (τ := .nat) univMaxLen univMaxLen_computable
        (.pair (symShapeE (fst v2) (fst (snd v2))) v0)))

/-- The program `symTokP` evaluates to the symmetric token bound. -/
theorem symTokP_eval (x : ℕ × ℕ × ℕ) :
    symTokP.eval (x, ()) = (pairsW x.2.2).foldl (fun acc q => max acc (univMaxLen (symShapeT x.1 x.2.1, q))) 0 := rfl

/-- `symTok` is computable as a function of the tuple of its arguments. -/
theorem symTok_computable : Computable fun x : ℕ × ℕ × ℕ => symTok x.1 x.2.1 x.2.2 :=
  Prog.tcomp_of symTokP rfl _ fun x => by
    rw [symTokP_eval, symTok_eq_foldl, symShape_eq]

/-- **The expression bound of the symmetric maps is computable.** -/
theorem symEs_computable : Computable fun x : ℕ × ℕ × ℕ => symEs x.1 x.2.1 x.2.2 :=
  ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)).to_comp.comp
    symTok_computable).of_eq fun _ => rfl

end SymPlGH.Decision.Spaces.Graded
