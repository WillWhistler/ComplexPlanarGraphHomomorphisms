module

public import SymPlGH.Decision.Compile.Bal.ProgSym

/-!
# Computable passages of symmetric words

See Theorem 45.2 and Lemma 43.2. Symmetric words are given by postfix tokens
(`Shape.canonS`); their code lists (`Shape.sl`) and the symbolic cabled passages (`Shape.scab`,
`Shape.spl`) and passages through symmetric words (`Shape.spassS`) are catamorphisms of the decoded
tokens (`sl_wdec`, `scab_wdec`, `spassS_wdec`), hence computable (`slT_computable`,
`splT_computable`, `spassST_computable`). The passage of a letter through a right-nested general word
(`Shape.spass` at `Shape.canonG`) is a right fold over its codes (`spassR_eq`, `spassR_computable`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

section Lean

variable (s : Shape)

/-- The code list of a letter number: invalid letters read as the empty word. -/
def slLeaf (c : ℕ) : List ℕ := if c < s.nsym then [c + 1] else [0]

/-- The symmetric letter list of a decoded word is computed leaf by leaf by `slLeaf`. -/
theorem sl_wdec : ∀ W : Word ℕ, s.sl (wdec s.decS W) = wcata [0] (slLeaf s) (· ++ ·) W
  | .empty => rfl
  | .letter c => by
    show wcode s.scode ((s.decS c).elim .empty .letter) = slLeaf s c
    unfold slLeaf Shape.decS
    by_cases h : c < s.nsym
    · rw [dite_of h, ite_of h]; rfl
    · rw [dite_of_not h, ite_of_not h]; rfl
  | .tensor U V => by
    show s.sl (wdec s.decS U) ++ s.sl (wdec s.decS V) = _
    rw [sl_wdec U, sl_wdec V]; rfl

/-- The code list of the symmetric word of a token list. -/
theorem sl_canonS (l : List ℕ) : s.sl (s.canonS l) = wcata [0] (slLeaf s) (· ++ ·) (decW l) :=
  sl_wdec s (decW l)

variable (Ms : ℕ → SM)

/-- The cabled passage of the empty word. -/
def scab0 (lX : List ℕ) : SM := s.scomp (0 :: lX) lX (lX ++ [0]) (s.sruI Ms lX) (s.slu Ms lX)

/-- The cabled passage of a product from those of its factors, with their code lists. -/
def scabNd (lX : List ℕ) (p q : List ℕ × SM) : List ℕ × SM :=
  (p.1 ++ q.1,
    s.scomp ((p.1 ++ q.1) ++ lX) (p.1 ++ (q.1 ++ lX)) (lX ++ (p.1 ++ q.1))
      (s.scomp (p.1 ++ (q.1 ++ lX)) (p.1 ++ (lX ++ q.1)) (lX ++ (p.1 ++ q.1))
        (s.scomp (p.1 ++ (lX ++ q.1)) ((p.1 ++ lX) ++ q.1) (lX ++ (p.1 ++ q.1))
          (s.scomp ((p.1 ++ lX) ++ q.1) ((lX ++ p.1) ++ q.1) (lX ++ (p.1 ++ q.1))
            (s.sA Ms lX p.1 q.1)
            (s.swr Ms (p.1 ++ lX) (lX ++ p.1) q.1 p.2))
          (s.sAI Ms p.1 lX q.1))
        (s.swl Ms p.1 (q.1 ++ lX) (lX ++ q.1) q.2))
      (s.sA Ms p.1 q.1 lX))

/-- The cabled passage of a letter number. -/
def scabLeaf (lX : List ℕ) (h : ℕ → SM) (c : ℕ) : List ℕ × SM :=
  if c < s.nsym then ([c + 1], h c) else ([0], scab0 s Ms lX)

/-- The cabling of a decoded word is a word fold. -/
theorem scab_wdec (lX : List ℕ) (h : ℕ → SM) : ∀ W : Word ℕ,
    (s.sl (wdec s.decS W), s.scab Ms lX (fun b => h b.val) (wdec s.decS W)) =
      wcata ([0], scab0 s Ms lX) (scabLeaf s Ms lX h) (scabNd s Ms lX) W
  | .empty => rfl
  | .letter c => by
    show (wcode s.scode ((s.decS c).elim .empty .letter),
      s.scab Ms lX (fun b => h b.val) ((s.decS c).elim .empty .letter)) = scabLeaf s Ms lX h c
    unfold scabLeaf Shape.decS
    by_cases hc : c < s.nsym
    · rw [dite_of hc, ite_of hc]; rfl
    · rw [dite_of_not hc, ite_of_not hc]; rfl
  | .tensor U V => by
    rw [wcata, ← scab_wdec lX h U, ← scab_wdec lX h V]
    rfl

/-- The index of the passage of the letter `c` through the general letter of index `n`. -/
def lidxN (n c : ℕ) : ℕ := if n < s.nsym then s.swapIdx c n else s.passIdx c (n - s.nsym)

/-- The letter index `lidx b L` is the computed index `lidxN` of the code of `L` and `b`. -/
theorem lidx_eq (b : s.Sym) (L : s.Sym ⊕ s.Rem) : s.lidx b L = lidxN s (s.gidx L) b.val := by
  cases L with
  | inl a => simp [Shape.lidx, lidxN, Shape.gidx, a.isLt]
  | inr l => simp [Shape.lidx, lidxN, Shape.gidx]

/-- The code of a letter of the shape is its index plus one. -/
theorem gc_eq (L : s.Sym ⊕ s.Rem) : s.gc L = s.gidx L + 1 := by
  cases L <;> rfl

/-- The passage of the word with tokens `l` through the general letter of index `n`. -/
def splN' (l : List ℕ) (n : ℕ) : SM :=
  (wcata ([0], scab0 s s.mvar [n + 1]) (scabLeaf s s.mvar [n + 1] fun c => s.mvar (lidxN s n c))
    (scabNd s s.mvar [n + 1]) (decW l)).2

/-- The passage of a canonical symmetric word past a letter is its computed form `splN'`. -/
theorem spl_canonS (l : List ℕ) (L : s.Sym ⊕ s.Rem) :
    s.spl s.mvar (s.canonS l) L = splN' s l (s.gidx L) := by
  have h := scab_wdec s s.mvar [s.gidx L + 1] (fun c => s.mvar (lidxN s (s.gidx L) c)) (decW l)
  unfold splN'
  rw [← h, Shape.spl, gc_eq]
  simp only [lidx_eq]
  rfl

end Lean

section LeanPass

variable (s : Shape) (Ms : ℕ → SM)

/-- The passage of the empty word through a word with code list `lW`. -/
def spass0 (lW : List ℕ) : SM := s.scomp (lW ++ [0]) lW (0 :: lW) (s.sluI Ms lW) (s.sru Ms lW)

/-- The passage through a symmetric product from those through its factors. -/
def spassSNd (lW : List ℕ) (p q : List ℕ × SM) : List ℕ × SM :=
  (p.1 ++ q.1,
    s.scomp (lW ++ (p.1 ++ q.1)) ((lW ++ p.1) ++ q.1) ((p.1 ++ q.1) ++ lW)
      (s.scomp ((lW ++ p.1) ++ q.1) ((p.1 ++ lW) ++ q.1) ((p.1 ++ q.1) ++ lW)
        (s.scomp ((p.1 ++ lW) ++ q.1) (p.1 ++ (lW ++ q.1)) ((p.1 ++ q.1) ++ lW)
          (s.scomp (p.1 ++ (lW ++ q.1)) (p.1 ++ (q.1 ++ lW)) ((p.1 ++ q.1) ++ lW)
            (s.sAI Ms p.1 q.1 lW)
            (s.swl Ms p.1 (lW ++ q.1) (q.1 ++ lW) q.2))
          (s.sA Ms p.1 lW q.1))
        (s.swr Ms (lW ++ p.1) (p.1 ++ lW) q.1 p.2))
      (s.sAI Ms lW p.1 q.1))

/-- The passage of the letter `a` through a letter number. -/
def spassSLeaf (a c : ℕ) : List ℕ × SM :=
  if c < s.nsym then ([c + 1], Ms (s.swapIdx a c)) else ([0], spass0 s Ms [a + 1])

/-- The letter list and passage of a decoded word are computed leaf by leaf. -/
theorem spassS_wdec (a : s.Sym) : ∀ W : Word ℕ,
    (s.sl (wdec s.decS W), s.spassS Ms (.letter a) (wdec s.decS W)) =
      wcata ([0], spass0 s Ms [a.val + 1]) (spassSLeaf s Ms a.val) (spassSNd s Ms [a.val + 1]) W
  | .empty => rfl
  | .letter c => by
    show (wcode s.scode ((s.decS c).elim .empty .letter),
      s.spassS Ms (.letter a) ((s.decS c).elim .empty .letter)) = spassSLeaf s Ms a.val c
    unfold spassSLeaf Shape.decS
    by_cases hc : c < s.nsym
    · rw [dite_of hc, ite_of hc]; rfl
    · rw [dite_of_not hc, ite_of_not hc]; rfl
  | .tensor U V => by
    rw [wcata, ← spassS_wdec a U, ← spassS_wdec a V]
    rfl

/-- The general passage of the letter `a` through a leaf. -/
def spassLeaf (a : s.Sym) : Option (s.Sym ⊕ s.Rem) → List ℕ × SM
  | none => ([0], spass0 s Ms [a.val + 1])
  | Option.some L => ([s.gc L], Ms (s.lidx a L))

/-- The passage through a general product from those through its factors. -/
def spassNd (lU : List ℕ) (p q : List ℕ × SM) : List ℕ × SM :=
  (p.1 ++ q.1,
    s.scomp (lU ++ (p.1 ++ q.1)) ((lU ++ p.1) ++ q.1) ((p.1 ++ q.1) ++ lU)
      (s.scomp ((lU ++ p.1) ++ q.1) ((p.1 ++ lU) ++ q.1) ((p.1 ++ q.1) ++ lU)
        (s.scomp ((p.1 ++ lU) ++ q.1) (p.1 ++ (lU ++ q.1)) ((p.1 ++ q.1) ++ lU)
          (s.scomp (p.1 ++ (lU ++ q.1)) (p.1 ++ (q.1 ++ lU)) ((p.1 ++ q.1) ++ lU)
            (s.sAI Ms p.1 q.1 lU)
            (s.swl Ms p.1 (lU ++ q.1) (q.1 ++ lU) q.2))
          (s.sA Ms p.1 lU q.1))
        (s.swr Ms (lU ++ p.1) (p.1 ++ lU) q.1 p.2))
      (s.sAI Ms lU p.1 q.1))

/-- The right fold of the passage of a letter through a right-nested word. -/
def spassStep (a : s.Sym) (x : Option (s.Sym ⊕ s.Rem)) (acc : List ℕ × SM) : List ℕ × SM :=
  if acc.1 = [] then spassLeaf s Ms a x else spassNd s Ms [a.val + 1] (spassLeaf s Ms a x) acc

/-- The passage of a letter through a nonempty right-nested word is a right fold over its leaves. -/
theorem spass_rnest (a : s.Sym) : ∀ xs : List (Option (s.Sym ⊕ s.Rem)), xs ≠ [] →
    (s.gl' (rnest xs), s.spass Ms (.letter a) (rnest xs)) = xs.foldr (spassStep s Ms a) ([], spass0 s Ms [a.val + 1])
  | [], h => absurd rfl h
  | [x], _ => by
    rw [List.foldr_cons, List.foldr_nil, spassStep, ite_of rfl]
    cases x with
    | none => rfl
    | some L => rfl
  | x :: y :: l, _ => by
    rw [List.foldr_cons, ← spass_rnest a (y :: l) (by simp), spassStep,
      ite_of_not (Shape.gl_ne s _)]
    cases x with
    | none => rfl
    | some L => rfl

end LeanPass

section LeanCodes

variable (s : Shape) (Ms : ℕ → SM)

/-- The passage of the letter number `a` through the leaf of the flat code `c`. -/
def leafCode (a c : ℕ) : List ℕ × SM :=
  if c = 0 then ([0], spass0 s Ms [a + 1])
  else if c - 1 < s.nsym then ([c], Ms (s.swapIdx a (c - 1)))
  else if c - 1 - s.nsym < s.nrem then ([c], Ms (s.passIdx a (c - 1 - s.nsym)))
  else ([0], spass0 s Ms [a + 1])

/-- The passage of a letter through a decoded leaf is its leaf code. -/
theorem spassLeaf_decG0 (a : s.Sym) (c : ℕ) : spassLeaf s Ms a (s.decG0 c) = leafCode s Ms a.val c := by
  unfold leafCode Shape.decG0
  by_cases h0 : c = 0
  · rw [ite_of h0, ite_of h0]; rfl
  · rw [ite_of_not h0, ite_of_not h0, Shape.decG]
    by_cases h1 : c - 1 < s.nsym
    · rw [dite_of h1, ite_of h1]
      simp only [spassLeaf, Shape.gc, Shape.lidx]
      congr 2; omega
    · rw [dite_of_not h1, ite_of_not h1]
      by_cases h2 : c - 1 - s.nsym < s.nrem
      · rw [dite_of h2, ite_of h2]
        simp only [spassLeaf, Shape.gc, Shape.lidx]
        congr 2; omega
      · rw [dite_of_not h2, ite_of_not h2]; rfl

/-- The right fold of the passage of the letter number `a` through a flat code list. -/
def spassCStep (a c : ℕ) (acc : List ℕ × SM) : List ℕ × SM :=
  if acc.1 = [] then leafCode s Ms a c else spassNd s Ms [a + 1] (leafCode s Ms a c) acc

/-- **The passage of a letter through a right-nested general word is a right fold.** -/
theorem spass_canonG (a : s.Sym) (l : List ℕ) :
    s.spass Ms (.letter a) (s.canonG l) =
      (l.foldr (spassCStep s Ms a.val) ([], spass0 s Ms [a.val + 1])).2 := by
  rcases l with _ | ⟨c, l⟩
  · rfl
  · have h := spass_rnest s Ms a ((c :: l).map s.decG0) (by simp)
    have e : ((c :: l).map s.decG0).foldr (spassStep s Ms a) ([], spass0 s Ms [a.val + 1]) =
        (c :: l).foldr (spassCStep s Ms a.val) ([], spass0 s Ms [a.val + 1]) := by
      rw [List.foldr_map]
      congr 1
      funext x acc
      simp only [spassStep, spassCStep, spassLeaf_decG0]
    rw [Shape.canonG, ← e, ← h]

/-- The code list of a nonempty right-nested word is the concatenation of the code lists of its
    leaves. -/
theorem gl_rnest : ∀ xs : List (Option (s.Sym ⊕ s.Rem)), xs ≠ [] →
    s.gl' (rnest xs) = xs.flatMap fun x => s.gl' (leafO x)
  | [], h => absurd rfl h
  | [x], _ => by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  | x :: y :: l, _ => by
    rw [rnest, List.flatMap_cons, ← gl_rnest (y :: l) (by simp)]; rfl

/-- The code list of the leaf of a flat code. -/
def glLeaf (c : ℕ) : List ℕ :=
  if c = 0 then [0] else if c - 1 < s.nsym then [c] else if c - 1 - s.nsym < s.nrem then [c] else [0]

/-- The letter list of the leaf of a decoded code is `glLeaf s c`. -/
theorem gl_leaf_decG0 (c : ℕ) : s.gl' (leafO (s.decG0 c)) = glLeaf s c := by
  unfold glLeaf Shape.decG0
  by_cases h0 : c = 0
  · rw [ite_of h0, ite_of h0]; rfl
  · rw [ite_of_not h0, ite_of_not h0, Shape.decG]
    by_cases h1 : c - 1 < s.nsym
    · rw [dite_of h1, ite_of h1]
      show [c - 1 + 1] = [c]; congr 1; omega
    · rw [dite_of_not h1, ite_of_not h1]
      by_cases h2 : c - 1 - s.nsym < s.nrem
      · rw [dite_of h2, ite_of h2]
        show [s.nsym + (c - 1 - s.nsym) + 1] = [c]; congr 1; omega
      · rw [dite_of_not h2, ite_of_not h2]; rfl

/-- **The code list of a right-nested general word.** -/
theorem gl_canonG (l : List ℕ) :
    s.gl' (s.canonG l) = if l = [] then [0] else l.flatMap (glLeaf s) := by
  rcases l with _ | ⟨c, l⟩
  · rfl
  · rw [ite_of_not (List.cons_ne_nil c l), Shape.canonG, gl_rnest s _ (by simp), List.flatMap_map]
    simp only [gl_leaf_decG0]

end LeanCodes

/-! ### Programs -/

/-- Computability between the denotations of types of the language, with their own codings. -/
abbrev TComputable (σ τ : Ty) (f : σ.denote → τ.denote) : Prop :=
  @Computable σ.denote τ.denote (Ty.instPrimcodable σ) (Ty.instPrimcodable τ) f

/-- A total program evaluating to `f` at every input shows `f` is computable in the embedded
    language. -/
theorem tcomp_of {σ τ : Ty} (e : Expr [σ] τ) (he : e.isTotal = true) (f : σ.denote → τ.denote)
    (h : ∀ x, e.eval (x, ()) = f x) : TComputable σ τ f :=
  (computable_closed e he).of_eq h

/-- A function equal at every point to a computable function is computable. -/
theorem TComputable.of_eq' {σ τ : Ty} {f g : σ.denote → τ.denote} (hf : TComputable σ τ f)
    (H : ∀ x, f x = g x) : TComputable σ τ g :=
  Computable.of_eq hf H

/-- `slLeaf`. -/
def slLeafP : Expr [.prod shapeT .nat] (.list .nat) :=
  .cond (natLt (snd v0) (nsymE (fst v0))) (cons (natAdd (snd v0) (.const 1)) nil) (.const [0])

/-- The program `slLeafP` evaluates to `slLeaf x.1 x.2`. -/
theorem eval_slLeafP (x : (Ty.prod shapeT .nat).denote) : slLeafP.eval (x, ()) = slLeaf x.1 x.2 := by
  by_cases h : x.2 < Shape.nsym x.1 <;> simp [slLeafP, slLeaf, h]

/-- The leaf code lists are computable. -/
theorem slLeaf_computable : TComputable (Ty.prod shapeT .nat) (.list .nat) fun x => slLeaf x.1 x.2 :=
  tcomp_of slLeafP rfl _ eval_slLeafP

/-- **Code lists of decoded symmetric words are computable.** -/
theorem slT_computable :
    TComputable (Ty.prod shapeT (.list .nat)) (.list .nat) fun x => Shape.sl x.1 (Shape.canonS x.1 x.2) := by
  have h := acata_computable (P := shapeT) (B := .list .nat) (fun _ => [0]) (Computable.const _)
    (fun x : (Ty.prod shapeT .nat).denote => slLeaf x.1 x.2) slLeaf_computable
    (fun x : (Ty.prod shapeT (.prod (.list .nat) (.list .nat))).denote => x.2.1 ++ x.2.2)
    ((Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to_comp)
  exact TComputable.of_eq' h fun x => (sl_canonS x.1 x.2).symm

/-- `lidxN` at the unknown index arguments. -/
def lidxNE {Γ : List Ty} (S : Expr Γ shapeT) (n c : Expr Γ .nat) : Expr Γ .nat :=
  .cond (natLt n (nsymE S)) (swapIdxE S c n) (passIdxE S c (natSub n (nsymE S)))

/-- The program `lidxNE` evaluates to `lidxN (S.eval env) (n.eval env) (c.eval env)`. -/
@[simp] theorem eval_lidxNE {Γ : List Ty} (env : Env Γ) (S : Expr Γ shapeT) (n c : Expr Γ .nat) :
    (lidxNE S n c).eval env = lidxN (S.eval env) (n.eval env) (c.eval env) := by
  by_cases h : n.eval env < Shape.nsym (S.eval env) <;> simp [lidxNE, lidxN, h]

/-- The cabled passage of the empty word through the letter of index `n`. -/
def scab0E {Γ : List Ty} (S : Expr Γ shapeT) (n : Expr Γ .nat) : Expr Γ (.prod (.list .nat) smT) :=
  .pair zeroL (scompE S (cons (.const 0) (cons (natAdd n (.const 1)) nil)) (cons (natAdd n (.const 1)) nil)
    (append (cons (natAdd n (.const 1)) nil) zeroL) (sruIE S (cons (natAdd n (.const 1)) nil))
    (sluE S (cons (natAdd n (.const 1)) nil)))

/-- The program `scab0E` evaluates to `([0], scab0 (S.eval env) (Shape.mvar (S.eval env)) [n.eval
    env + 1])`. -/
@[simp] theorem eval_scab0E {Γ : List Ty} (env : Env Γ) (S : Expr Γ shapeT) (n : Expr Γ .nat) :
    (scab0E S n).eval env = ([0], scab0 (S.eval env) (Shape.mvar (S.eval env)) [n.eval env + 1]) := by
  simp [scab0E, scab0]

/-- `e` of the cabled passage through the letter of index `n`. -/
def splEP : Expr [.prod shapeT .nat] (.prod (.list .nat) smT) := scab0E (fst v0) (snd v0)

/-- The argument types of the cabled passage algebra. -/
abbrev pnT : Ty := .prod shapeT .nat
/-- The language type of pairs of a number list and a symbolic matrix. -/
abbrev lsT : Ty := .prod (.list .nat) smT

set_option maxHeartbeats 1000000 in
/-- The empty passage start is computable. -/
theorem splE_computable :
    TComputable pnT lsT fun x => (([0] : List ℕ), scab0 x.1 (Shape.mvar x.1) [x.2 + 1]) :=
  tcomp_of splEP rfl _ fun x => by simp [splEP]

/-- `lf` of the cabled passage through the letter of index `n`. -/
def splLP : Expr [.prod pnT .nat] lsT :=
  .cond (natLt (snd v0) (nsymE (fst (fst v0))))
    (.pair (cons (natAdd (snd v0) (.const 1)) nil)
      (mvarE (fst (fst v0)) (lidxNE (fst (fst v0)) (snd (fst v0)) (snd v0))))
    (scab0E (fst (fst v0)) (snd (fst v0)))

set_option maxHeartbeats 1000000 in
/-- The leaf passage step is computable. -/
theorem splL_computable :
    TComputable (Ty.prod pnT .nat) lsT fun x =>
      scabLeaf x.1.1 (Shape.mvar x.1.1) [x.1.2 + 1] (fun c => Shape.mvar x.1.1 (lidxN x.1.1 x.1.2 c)) x.2 :=
  tcomp_of splLP rfl _ fun x => by
    by_cases h : x.2 < Shape.nsym x.1.1 <;> simp [splLP, scabLeaf, h]

/-- `nd` of the cabled passage through the letter of index `n`. -/
def splNP : Expr [.prod pnT (.prod lsT lsT)] lsT :=
  let S := fst (fst v0)
  let lX := cons (natAdd (snd (fst v0)) (.const 1)) nil
  let pl := fst (fst (snd v0))
  let pm := snd (fst (snd v0))
  let ql := fst (snd (snd v0))
  let qm := snd (snd (snd v0))
  .pair (append pl ql)
    (scompE S (append (append pl ql) lX) (append pl (append ql lX)) (append lX (append pl ql))
      (scompE S (append pl (append ql lX)) (append pl (append lX ql)) (append lX (append pl ql))
        (scompE S (append pl (append lX ql)) (append (append pl lX) ql) (append lX (append pl ql))
          (scompE S (append (append pl lX) ql) (append (append lX pl) ql) (append lX (append pl ql))
            (sAE S lX pl ql)
            (swrE S (append pl lX) (append lX pl) ql pm))
          (sAIE S pl lX ql))
        (swlE S pl (append ql lX) (append lX ql) qm))
      (sAE S pl ql lX))

/-- The node passage step is computable. -/
theorem splN_computable :
    TComputable (Ty.prod pnT (.prod lsT lsT)) lsT fun x =>
      scabNd x.1.1 (Shape.mvar x.1.1) [x.1.2 + 1] x.2.1 x.2.2 :=
  tcomp_of splNP rfl _ fun x => by simp [splNP, scabNd]

/-- **Passages of decoded symmetric words through letters are computable.** -/
theorem splT_computable :
    TComputable (Ty.prod shapeT (.prod (.list .nat) .nat)) smT fun x => splN' x.1 x.2.1 x.2.2 := by
  have h := acata_computable (P := pnT) (B := lsT)
    (fun x : pnT.denote => (([0] : List ℕ), scab0 x.1 (Shape.mvar x.1) [x.2 + 1])) splE_computable
    (fun x : (Ty.prod pnT .nat).denote =>
      scabLeaf x.1.1 (Shape.mvar x.1.1) [x.1.2 + 1] (fun c => Shape.mvar x.1.1 (lidxN x.1.1 x.1.2 c)) x.2)
    splL_computable
    (fun x : (Ty.prod pnT (.prod lsT lsT)).denote => scabNd x.1.1 (Shape.mvar x.1.1) [x.1.2 + 1] x.2.1 x.2.2)
    splN_computable
  have h2 := Computable.snd.comp (h.comp ((Computable.pair Computable.fst (Computable.snd.comp Computable.snd)).pair
    (Computable.fst.comp Computable.snd)))
  exact h2.of_eq fun x => rfl

end SymPlGH.Decision.Compile.Bal.Prog

namespace SymPlGH.Decision.Compile.Bal.Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

variable {Γ : List Ty}

/-- `spass0` at the code list `[a + 1]`. -/
def spass0E (S : Expr Γ shapeT) (a : Expr Γ .nat) : Expr Γ smT :=
  scompE S (append (cons (natAdd a (.const 1)) nil) zeroL) (cons (natAdd a (.const 1)) nil)
    (cons (.const 0) (cons (natAdd a (.const 1)) nil)) (sluIE S (cons (natAdd a (.const 1)) nil))
    (sruE S (cons (natAdd a (.const 1)) nil))

/-- The program `spass0E` evaluates to `spass0 (S.eval env) (Shape.mvar (S.eval env)) [a.eval env +
    1]`. -/
@[simp] theorem eval_spass0E (env : Env Γ) (S : Expr Γ shapeT) (a : Expr Γ .nat) :
    (spass0E S a).eval env = spass0 (S.eval env) (Shape.mvar (S.eval env)) [a.eval env + 1] := by
  simp [spass0E, spass0]

/-- The passage through a product from those through its factors, at the code list `[a + 1]`. -/
def spassNdP : Expr [.prod pnT (.prod lsT lsT)] lsT :=
  let S := fst (fst v0)
  let lU := cons (natAdd (snd (fst v0)) (.const 1)) nil
  let pl := fst (fst (snd v0))
  let pm := snd (fst (snd v0))
  let ql := fst (snd (snd v0))
  let qm := snd (snd (snd v0))
  .pair (append pl ql)
    (scompE S (append lU (append pl ql)) (append (append lU pl) ql) (append (append pl ql) lU)
      (scompE S (append (append lU pl) ql) (append (append pl lU) ql) (append (append pl ql) lU)
        (scompE S (append (append pl lU) ql) (append pl (append lU ql)) (append (append pl ql) lU)
          (scompE S (append pl (append lU ql)) (append pl (append ql lU)) (append (append pl ql) lU)
            (sAIE S pl ql lU)
            (swlE S pl (append lU ql) (append ql lU) qm))
          (sAE S pl lU ql))
        (swrE S (append lU pl) (append pl lU) ql pm))
      (sAIE S lU pl ql))

set_option maxHeartbeats 1000000 in
/-- The node passage of symmetric words is computable. -/
theorem spassNd_computable :
    TComputable (Ty.prod pnT (.prod lsT lsT)) lsT fun x =>
      spassNd x.1.1 (Shape.mvar x.1.1) [x.1.2 + 1] x.2.1 x.2.2 :=
  tcomp_of spassNdP rfl _ fun x => by simp [spassNdP, spassNd]

set_option maxHeartbeats 1000000 in
/-- The empty symbolic passage is computable. -/
theorem spassS0_computable :
    TComputable pnT lsT fun x => (([0] : List ℕ), spass0 x.1 (Shape.mvar x.1) [x.2 + 1]) :=
  tcomp_of (.pair zeroL (spass0E (fst v0) (snd v0))) rfl _ fun x => by simp

/-- `spassSLeaf`. -/
def spassSLeafP : Expr [.prod pnT .nat] lsT :=
  .cond (natLt (snd v0) (nsymE (fst (fst v0))))
    (.pair (cons (natAdd (snd v0) (.const 1)) nil)
      (mvarE (fst (fst v0)) (swapIdxE (fst (fst v0)) (snd (fst v0)) (snd v0))))
    (.pair zeroL (spass0E (fst (fst v0)) (snd (fst v0))))

set_option maxHeartbeats 1000000 in
/-- The leaf symbolic passage is computable. -/
theorem spassSLeaf_computable :
    TComputable (Ty.prod pnT .nat) lsT fun x => spassSLeaf x.1.1 (Shape.mvar x.1.1) x.1.2 x.2 :=
  tcomp_of spassSLeafP rfl _ fun x => by
    by_cases h : x.2 < Shape.nsym x.1.1 <;> simp [spassSLeafP, spassSLeaf, h]

/-- **Passages of a letter through decoded symmetric words are computable.** -/
theorem spassST_computable :
    TComputable (Ty.prod pnT (.list .nat)) smT fun x =>
      (wcata (([0] : List ℕ), spass0 x.1.1 (Shape.mvar x.1.1) [x.1.2 + 1])
        (spassSLeaf x.1.1 (Shape.mvar x.1.1) x.1.2) (spassSNd x.1.1 (Shape.mvar x.1.1) [x.1.2 + 1])
        (decW x.2)).2 := by
  have h := acata_computable (P := pnT) (B := lsT)
    (fun x : pnT.denote => (([0] : List ℕ), spass0 x.1 (Shape.mvar x.1) [x.2 + 1])) spassS0_computable
    (fun x : (Ty.prod pnT .nat).denote => spassSLeaf x.1.1 (Shape.mvar x.1.1) x.1.2 x.2) spassSLeaf_computable
    (fun x : (Ty.prod pnT (.prod lsT lsT)).denote => spassNd x.1.1 (Shape.mvar x.1.1) [x.1.2 + 1] x.2.1 x.2.2)
    spassNd_computable
  exact Computable.snd.comp h

/-- `leafCode` in a program. -/
def leafCodeE (S : Expr Γ shapeT) (a c : Expr Γ .nat) : Expr Γ lsT :=
  .cond (natEq c (.const 0)) (.pair zeroL (spass0E S a))
    (.cond (natLt (natSub c (.const 1)) (nsymE S))
      (.pair (cons c nil) (mvarE S (swapIdxE S a (natSub c (.const 1)))))
      (.cond (natLt (natSub (natSub c (.const 1)) (nsymE S)) (nremE S))
        (.pair (cons c nil) (mvarE S (passIdxE S a (natSub (natSub c (.const 1)) (nsymE S)))))
        (.pair zeroL (spass0E S a))))

/-- The program `leafCodeE` evaluates to `leafCode` at the values of its arguments. -/
@[simp] theorem eval_leafCodeE (env : Env Γ) (S : Expr Γ shapeT) (a c : Expr Γ .nat) :
    (leafCodeE S a c).eval env = leafCode (S.eval env) (Shape.mvar (S.eval env)) (a.eval env) (c.eval env) := by
  unfold leafCodeE leafCode
  by_cases h0 : c.eval env = 0
  · simp [h0]
  · by_cases h1 : c.eval env - 1 < Shape.nsym (S.eval env)
    · simp [h0, h1]
    · by_cases h2 : c.eval env - 1 - Shape.nsym (S.eval env) < Shape.nrem (S.eval env) <;> simp [h0, h1, h2]

set_option maxHeartbeats 1000000 in
/-- The leaf passage code is computable. -/
theorem leafCode_computable :
    TComputable (Ty.prod pnT .nat) lsT fun x => leafCode x.1.1 (Shape.mvar x.1.1) x.1.2 x.2 :=
  tcomp_of (leafCodeE (fst (fst v0)) (snd (fst v0)) (snd v0)) rfl _ fun x => by simp

/-- The right fold of the passage of the letter number `a` through a flat code list. -/
def spassCP : Expr [.prod pnT (.list .nat)] smT :=
  snd (foldr (snd v0)
    (.pair nil (snd (.comp (σ := pnT) (τ := lsT)
      (fun x => (([0] : List ℕ), spass0 x.1 (Shape.mvar x.1) [x.2 + 1])) spassS0_computable (fst v0))))
    (.cond (natEq (length (fst v1)) (.const 0))
      (.comp (σ := .prod pnT .nat) (τ := lsT) (fun x => leafCode x.1.1 (Shape.mvar x.1.1) x.1.2 x.2)
        leafCode_computable (.pair (fst v2) v0))
      (.comp (σ := .prod pnT (.prod lsT lsT)) (τ := lsT)
        (fun x => spassNd x.1.1 (Shape.mvar x.1.1) [x.1.2 + 1] x.2.1 x.2.2) spassNd_computable
        (.pair (fst v2) (.pair (.comp (σ := .prod pnT .nat) (τ := lsT)
          (fun x => leafCode x.1.1 (Shape.mvar x.1.1) x.1.2 x.2) leafCode_computable (.pair (fst v2) v0)) v1)))))

/-- **Passages of a letter through right-nested general words are computable.** -/
theorem spassC_computable :
    TComputable (Ty.prod pnT (.list .nat)) smT fun x =>
      (x.2.foldr (spassCStep x.1.1 (Shape.mvar x.1.1) x.1.2) ([], spass0 x.1.1 (Shape.mvar x.1.1) [x.1.2 + 1])).2 :=
  tcomp_of spassCP rfl _ fun x => by
    simp only [spassCP, eval_snd, eval_foldr, eval_pair, eval_nil, eval_compE, eval_fst, eval_v0]
    congr 1
    congr 1
    funext c acc
    simp only [eval_cond, eval_natEq, eval_length, eval_fst, eval_v0, eval_v1, eval_v2, eval_const,
      eval_compE, eval_pair, eval_snd]
    by_cases h : acc.1 = []
    · simp [spassCStep, h]
    · have h' : acc.1.length ≠ 0 := by simpa using h
      simp [spassCStep, h, h']

/-- `glLeaf` in a program. -/
def glLeafE (S : Expr Γ shapeT) (c : Expr Γ .nat) : Expr Γ (.list .nat) :=
  .cond (natEq c (.const 0)) zeroL
    (.cond (natLt (natSub c (.const 1)) (nsymE S)) (cons c nil)
      (.cond (natLt (natSub (natSub c (.const 1)) (nsymE S)) (nremE S)) (cons c nil) zeroL))

/-- The program `glLeafE` evaluates to `glLeaf (S.eval env) (c.eval env)`. -/
@[simp] theorem eval_glLeafE (env : Env Γ) (S : Expr Γ shapeT) (c : Expr Γ .nat) :
    (glLeafE S c).eval env = glLeaf (S.eval env) (c.eval env) := by
  unfold glLeafE glLeaf
  by_cases h0 : c.eval env = 0
  · simp [h0]
  · by_cases h1 : c.eval env - 1 < Shape.nsym (S.eval env)
    · simp [h0, h1]
    · by_cases h2 : c.eval env - 1 - Shape.nsym (S.eval env) < Shape.nrem (S.eval env) <;> simp [h0, h1, h2]

/-- The code list of the right-nested general word of a flat code list. -/
def glCE (S : Expr Γ shapeT) (l : Expr Γ (.list .nat)) : Expr Γ (.list .nat) :=
  .cond (natEq (length l) (.const 0)) zeroL (flatMap l (glLeafE S.weaken v0))

/-- The program `glCE` evaluates to `Shape.gl' (S.eval env) (Shape.canonG (S.eval env) (l.eval
    env))`. -/
@[simp] theorem eval_glCE (env : Env Γ) (S : Expr Γ shapeT) (l : Expr Γ (.list .nat)) :
    (glCE S l).eval env = Shape.gl' (S.eval env) (Shape.canonG (S.eval env) (l.eval env)) := by
  rw [gl_canonG]
  by_cases h : l.eval env = [] <;> simp [glCE, h]

end SymPlGH.Decision.Compile.Bal.Prog
