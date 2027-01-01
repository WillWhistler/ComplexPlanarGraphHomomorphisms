module

public import SymPlGH.Decision.Compile.Bal.EncTok

/-!
# The forward pass of the encoding blocks as a program

See Theorem 45.2. Programs computing the forward pass of the encoding blocks on data
(`sencTT`): normalized tokens (`nrm_computable`), the leaf blocks (`leafEncT_computable`), frames,
completion by frames, the steps, and the whole pass (`sencTT_computable`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

/-- Blocks, frames and partial blocks on data. -/
abbrev tbT : Ty := .prod .nat (.prod (.list .nat) smT)
/-- The language type of frames of the encoding blocks. -/
abbrev frT : Ty := .prod (.list .nat) (.prod (.list .nat) (.prod (.list .nat) (.prod (.list .nat) smT)))
/-- The language type of the forward-pass tables. -/
abbrev ttT : Ty := .prod .nat (.prod (.list .nat) (.list frT))

example : tbT.denote = TB := rfl
example : ttT.denote = TT := rfl

/-! ### Normalized tokens -/

/-- The normalized leaf codes are computable. -/
theorem nrmLeaf_computable :
    TComputable (.prod shapeT .nat) (.list .nat) fun x => if x.2 < Shape.nsym x.1 then [x.2 + 2] else [0] :=
  tcomp_of (.cond (natLt (snd v0) (nsymE (fst v0))) (cons (natAdd (snd v0) (.const 2)) nil) (.const [0])) rfl _
    fun x => by by_cases h : x.2 < Shape.nsym x.1 <;> simp [h]

/-- The normalized node codes are computable. -/
theorem nrmNd_computable :
    TComputable (.prod shapeT (.prod (.list .nat) (.list .nat))) (.list .nat) fun x => x.2.1 ++ x.2.2 ++ [1] :=
  tcomp_of (append (append (fst (snd v0)) (snd (snd v0))) (cons (.const 1) nil)) rfl _ fun x => by simp

/-- **Normalized tokens are computable.** -/
theorem nrm_computable : TComputable (.prod shapeT (.list .nat)) (.list .nat) fun x => nrm x.1 x.2 :=
  acata_computable (P := shapeT) (B := .list .nat) (fun _ => [0]) (Computable.const _)
    (fun x : (Ty.prod shapeT .nat).denote => if x.2 < Shape.nsym x.1 then [x.2 + 2] else [0]) nrmLeaf_computable
    (fun x : (Ty.prod shapeT (.prod (.list .nat) (.list .nat))).denote => x.2.1 ++ x.2.2 ++ [1]) nrmNd_computable

variable {Γ : List Ty}

/-- `nrm` in a program. -/
def nrmE (S : Expr Γ shapeT) (u : Expr Γ (.list .nat)) : Expr Γ (.list .nat) :=
  .comp (σ := .prod shapeT (.list .nat)) (τ := .list .nat) (fun x => nrm x.1 x.2) nrm_computable (.pair S u)

/-- The program `nrmE` evaluates to `nrm (S.eval env) (u.eval env)`. -/
@[simp] theorem eval_nrmE (env : Env Γ) (S : Expr Γ shapeT) (u : Expr Γ (.list .nat)) :
    (nrmE S u).eval env = nrm (S.eval env) (u.eval env) := rfl

/-- The code list of a symmetric word given by tokens in a program. -/
def slTE (S : Expr Γ shapeT) (u : Expr Γ (.list .nat)) : Expr Γ (.list .nat) :=
  .comp (σ := .prod shapeT (.list .nat)) (τ := .list .nat) (fun x => Shape.sl x.1 (Shape.canonS x.1 x.2))
    slT_computable (.pair S u)

/-- The program `slTE` evaluates to `Shape.sl (S.eval env) (Shape.canonS (S.eval env) (u.eval
    env))`. -/
@[simp] theorem eval_slTE (env : Env Γ) (S : Expr Γ shapeT) (u : Expr Γ (.list .nat)) :
    (slTE S u).eval env = Shape.sl (S.eval env) (Shape.canonS (S.eval env) (u.eval env)) := rfl

/-- The passage of a token word through the letter of index `n` in a program. -/
def splTE (S : Expr Γ shapeT) (u : Expr Γ (.list .nat)) (n : Expr Γ .nat) : Expr Γ smT :=
  .comp (σ := .prod shapeT (.prod (.list .nat) .nat)) (τ := smT) (fun x => splN' x.1 x.2.1 x.2.2)
    splT_computable (.pair S (.pair u n))

/-- The program `splTE` evaluates to `splN' (S.eval env) (u.eval env) (n.eval env)`. -/
@[simp] theorem eval_splTE (env : Env Γ) (S : Expr Γ shapeT) (u : Expr Γ (.list .nat)) (n : Expr Γ .nat) :
    (splTE S u n).eval env = splN' (S.eval env) (u.eval env) (n.eval env) := rfl

/-- A nonzero code below `nrem + 1` decodes to the remainder letter of index `k - 1`. -/
theorem odec_of (s : Shape) {k : ℕ} (h0 : k ≠ 0) (h1 : k - 1 < s.nrem) : s.odec k = some ⟨k - 1, h1⟩ := by
  simp [Shape.odec, h0, h1]

/-- Every other code decodes to no remainder letter. -/
theorem odec_none (s : Shape) {k : ℕ} (h : ¬ (k ≠ 0 ∧ k - 1 < s.nrem)) : s.odec k = none := by
  unfold Shape.odec
  by_cases h0 : k = 0
  · simp [h0]
  · have h1 : ¬ k - 1 < s.nrem := fun h1 => h ⟨h0, h1⟩
    simp [h0, h1]

/-- `rl (odec k)`. -/
def rlNE (S : Expr Γ shapeT) (k : Expr Γ .nat) : Expr Γ (.list .nat) :=
  .cond (and (not (natEq k (.const 0))) (natLt (natSub k (.const 1)) (nremE S)))
    (cons (natAdd (nsymE S) k) nil) (cons (.const 0) nil)

/-- The letter list of the remainder decoded from `k` is `[nsym + k]` for a remainder code and
    `[0]` otherwise. -/
theorem rl_odec (s : Shape) (k : ℕ) :
    s.rl (s.odec k) = if k ≠ 0 ∧ k - 1 < s.nrem then [s.nsym + k] else [0] := by
  by_cases h : k ≠ 0 ∧ k - 1 < s.nrem
  · rw [odec_of s h.1 h.2, ite_of h]
    show [s.nsym + (k - 1) + 1] = _
    congr 1; omega
  · rw [odec_none s h, ite_of_not h]; rfl

/-- Decoding a code and coding again gives `k` for a remainder code and `0` otherwise. -/
theorem ocode_odec' (s : Shape) (k : ℕ) :
    s.ocode (s.odec k) = if k ≠ 0 ∧ k - 1 < s.nrem then k else 0 := by
  by_cases h : k ≠ 0 ∧ k - 1 < s.nrem
  · rw [odec_of s h.1 h.2, ite_of h]
    show k - 1 + 1 = k
    omega
  · rw [odec_none s h, ite_of_not h]; rfl

/-- The program `rlNE` evaluates to `Shape.rl (S.eval env) (Shape.odec (S.eval env) (k.eval env))`. -/
@[simp] theorem eval_rlNE (env : Env Γ) (S : Expr Γ shapeT) (k : Expr Γ .nat) :
    (rlNE S k).eval env = Shape.rl (S.eval env) (Shape.odec (S.eval env) (k.eval env)) := by
  rw [rl_odec]
  by_cases h0 : k.eval env = 0
  · simp [rlNE, h0]
  · by_cases h1 : k.eval env - 1 < Shape.nrem (S.eval env) <;> simp [rlNE, h0, h1]

/-- `ocode (odec k)`. -/
def ocodeNE (S : Expr Γ shapeT) (k : Expr Γ .nat) : Expr Γ .nat :=
  .cond (and (not (natEq k (.const 0))) (natLt (natSub k (.const 1)) (nremE S))) k (.const 0)

/-- The program `ocodeNE` evaluates to `Shape.ocode (S.eval env) (Shape.odec (S.eval env) (k.eval
    env))`. -/
@[simp] theorem eval_ocodeNE (env : Env Γ) (S : Expr Γ shapeT) (k : Expr Γ .nat) :
    (ocodeNE S k).eval env = Shape.ocode (S.eval env) (Shape.odec (S.eval env) (k.eval env)) := by
  rw [ocode_odec']
  by_cases h0 : k.eval env = 0
  · simp [ocodeNE, h0]
  · by_cases h1 : k.eval env - 1 < Shape.nrem (S.eval env) <;> simp [ocodeNE, h0, h1]

/-- `eblk` in a program. -/
def eblkE (S : Expr Γ shapeT) (i l : Expr Γ .nat) : Expr Γ (.list eblT) :=
  getD (getD (eblocksE S) i []) l []

/-- The program `eblkE` evaluates to `Shape.eblk (S.eval env) (i.eval env) (l.eval env)`. -/
@[simp] theorem eval_eblkE (env : Env Γ) (S : Expr Γ shapeT) (i l : Expr Γ .nat) :
    (eblkE S i l).eval env = Shape.eblk (S.eval env) (i.eval env) (l.eval env) := rfl

/-! ### Leaf blocks -/

/-- The arguments of a leaf block: shape, leaf code, remainder code, word tokens. -/
abbrev leafArgT : Ty := .prod shapeT (.prod .nat (.prod .nat (.list .nat)))

/-- `leafEncT`. -/
def leafEncP : Expr [leafArgT] (.list tbT) :=
  let S := fst v0
  let c := fst (snd v0)
  let k := fst (snd (snd v0))
  let u := snd (snd (snd v0))
  .cond (natEq c (.const 0))
    (cons (.pair k (.pair (nrmE S u) (sruE S (append (rlNE S k) (slTE S u))))) nil)
    (.cond (natLt (natSub c (.const 1)) (nsymE S))
      (cons (.pair k (.pair (append (append (cons (natAdd c (.const 1)) nil) (nrmE S u)) (cons (.const 1) nil))
        (scompE S (append (append (rlNE S k) (slTE S u)) (cons c nil))
          (append (rlNE S k) (append (slTE S u) (cons c nil)))
          (append (rlNE S k) (append (cons c nil) (slTE S u)))
          (swlE S (rlNE S k) (append (slTE S u) (cons c nil)) (append (cons c nil) (slTE S u))
            (splTE S u (natSub c (.const 1))))
          (sAE S (rlNE S k) (slTE S u) (cons c nil))))) nil)
      (.cond (natLt (natSub (natSub c (.const 1)) (nsymE S)) (nremE S))
        (map (eblkE S (ocodeNE S k) (natSub (natSub c (.const 1)) (nsymE S)))
          (.pair (fst v0) (.pair (append (append (nrmE (fst v1) (fst (snd v0))) (nrmE (fst v1) (snd (snd (snd v1)))))
              (cons (.const 1) nil))
            (stransE (fst v1) (rlNE (fst v1) (fst (snd (snd v1)))) (slTE (fst v1) (snd (snd (snd v1))))
              (cons (fst (snd v1)) nil)
              (rlNE (fst v1) (fst v0)) (slTE (fst v1) (fst (snd v0)))
              (splTE (fst v1) (snd (snd (snd v1))) (natSub (fst (snd v1)) (.const 1))) (mvarE (fst v1) (snd (snd v0)))))))
        (cons (.pair k (.pair (nrmE S u) (sruE S (append (rlNE S k) (slTE S u))))) nil)))

set_option maxHeartbeats 2000000 in
/-- The token leaf encoding is computable. -/
theorem leafEncT_computable :
    TComputable leafArgT (.list tbT) fun x => leafEncT x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  tcomp_of leafEncP rfl _ fun x => by
    obtain ⟨s, c, k, u⟩ := x
    unfold leafEncT
    by_cases h0 : c = 0
    · simp [leafEncP, h0]
    · by_cases h1 : c - 1 < Shape.nsym s
      · have e : c - 1 + 2 = c + 1 := by
          cases c with
          | zero => exact absurd rfl h0
          | succ n => rfl
        simp [leafEncP, h0, h1, e]
      · by_cases h2 : c - 1 - Shape.nsym s < Shape.nrem s
        · simp [leafEncP, h0, h1, h2]
        · simp [leafEncP, h0, h1, h2]

/-! ### Frames and the pass -/

/-- The arguments of a step: shape, leaf code, the codes of the later leaves, a partial block. -/
abbrev stepArgT : Ty := .prod shapeT (.prod .nat (.prod (.list .nat) ttT))

/-- `stepTT`. -/
def stepP : Expr [stepArgT] (.list ttT) :=
  map (.comp (σ := leafArgT) (τ := .list tbT) (fun x => leafEncT x.1 x.2.1 x.2.2.1 x.2.2.2) leafEncT_computable
      (.pair (fst v0) (.pair (fst (snd v0)) (.pair (fst (snd (snd (snd v0)))) (fst (snd (snd (snd (snd v0)))))))))
    (.pair (fst v0) (.pair (fst (snd v0))
      (cons (.pair (append (rlNE (fst v1) (fst (snd (snd (snd v1))))) (slTE (fst v1) (fst (snd (snd (snd (snd v1)))))))
        (.pair (glLeafE (fst v1) (fst (snd v1))) (.pair (glCE (fst v1) (fst (snd (snd v1))))
          (.pair (append (rlNE (fst v1) (fst v0)) (slTE (fst v1) (fst (snd v0)))) (snd (snd v0))))))
        (snd (snd (snd (snd (snd v1))))))))

set_option maxHeartbeats 1000000 in
/-- The token encoding step is computable. -/
theorem stepTT_computable :
    TComputable stepArgT (.list ttT) fun x => stepTT x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  tcomp_of stepP rfl _ fun x => by
    obtain ⟨s, c, rest, k, u, fs⟩ := x
    simp [stepP, stepTT, frameT]

/-- The arguments of a completion: shape, frame, block. -/
abbrev postArgT : Ty := .prod shapeT (.prod frT tbT)

/-- `encPostT`. -/
def postP : Expr [postArgT] tbT :=
  let S := fst v0
  let f1 := fst (fst (snd v0))
  let f2 := fst (snd (fst (snd v0)))
  let f3 := fst (snd (snd (fst (snd v0))))
  let f4 := fst (snd (snd (snd (fst (snd v0)))))
  let f5 := snd (snd (snd (snd (fst (snd v0)))))
  let q1 := fst (snd (snd v0))
  let q2 := fst (snd (snd (snd v0)))
  let q3 := snd (snd (snd (snd v0)))
  let lq := append (rlNE S q1) (slTE S q2)
  .pair q1 (.pair q2
    (scompE S (append f1 (append f2 f3)) (append (append f1 f2) f3) lq
      (scompE S (append (append f1 f2) f3) (append f4 f3) lq q3 (swrE S (append f1 f2) f4 f3 f5))
      (sAIE S f1 f2 f3)))

set_option maxHeartbeats 1000000 in
/-- The token encoding post-processing is computable. -/
theorem encPostT_computable : TComputable postArgT tbT fun x => encPostT x.1 x.2.1 x.2.2 :=
  tcomp_of postP rfl _ fun x => by simp [postP, encPostT]

/-- `applyFT`. -/
def applyP : Expr [.prod shapeT (.prod (.list frT) tbT)] tbT :=
  .fold (fst (snd v0)) (snd (snd v0))
    (.comp (σ := postArgT) (τ := tbT) (fun x => encPostT x.1 x.2.1 x.2.2) encPostT_computable
      (.pair (fst v2) (.pair v0 v1)))

/-- Applying frames to token blocks is computable. -/
theorem applyFT_computable :
    TComputable (.prod shapeT (.prod (.list frT) tbT)) tbT fun x => applyFT x.1 x.2.1 x.2.2 :=
  tcomp_of applyP rfl _ fun x => by simp [applyP, applyFT]

/-- `finalT`. -/
def finalP : Expr [.prod shapeT (.prod .nat ttT)] (.list tbT) :=
  map (.comp (σ := leafArgT) (τ := .list tbT) (fun x => leafEncT x.1 x.2.1 x.2.2.1 x.2.2.2) leafEncT_computable
      (.pair (fst v0) (.pair (fst (snd v0)) (.pair (fst (snd (snd v0))) (fst (snd (snd (snd v0))))))))
    (.comp (σ := .prod shapeT (.prod (.list frT) tbT)) (τ := tbT) (fun x => applyFT x.1 x.2.1 x.2.2)
      applyFT_computable (.pair (fst v1) (.pair (snd (snd (snd (snd v1)))) v0)))

/-- The final token encoding step is computable. -/
theorem finalT_computable :
    TComputable (.prod shapeT (.prod .nat ttT)) (.list tbT) fun x => finalT x.1 x.2.1 x.2.2 :=
  tcomp_of finalP rfl _ fun x => by simp [finalP, finalT]

/-- The leaves other than the last, each with the leaves after it. -/
def pairsInit : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | [_] => []
  | c :: d :: l => (c, d :: l) :: pairsInit (d :: l)

/-- Folding the pair initialization over a list gives the list and its consecutive pairs. -/
theorem foldr_pairsInit : ∀ l : List ℕ,
    l.foldr (fun c (acc : List ℕ × List (ℕ × List ℕ)) =>
      (c :: acc.1, if acc.1 = [] then acc.2 else (c, acc.1) :: acc.2)) ([], []) = (l, pairsInit l)
  | [] => rfl
  | [_] => rfl
  | c :: d :: l => by
    rw [List.foldr_cons, foldr_pairsInit (d :: l)]
    rfl

/-- The initial pairs of a list start with the head paired with the tail unless the tail is empty. -/
theorem pairsInit_cons (c : ℕ) (l : List ℕ) :
    pairsInit (c :: l) = if l = [] then pairsInit l else (c, l) :: pairsInit l := by
  rcases l with _ | ⟨d, l⟩
  · rfl
  · rfl

/-- The last leaf. -/
def lastL (l : List ℕ) : ℕ := l.foldl (fun _ c => c) 0

/-- The token encoding of a nonempty list is the fold of the steps over its initial pairs followed
    by the final step. -/
theorem sencTT_fold (s : Shape) : ∀ (l : List ℕ) (ts : List TT), l ≠ [] →
    sencTT s l ts = ((pairsInit l).foldl (fun ts p => ts.flatMap (stepTT s p.1 p.2)) ts).flatMap
      (finalT s (lastL l))
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | c :: d :: l, ts, _ => by
    rw [sencTT, sencTT_fold s (d :: l) _ (by simp), pairsInit, List.foldl_cons]
    rfl

/-- The forward pass on data. -/
def sencP : Expr [.prod shapeT (.prod (.list .nat) (.list ttT))] (.list tbT) :=
  .cond (natEq (length (fst (snd v0))) (.const 0))
    (flatMap (snd (snd v0))
      (cons (.comp (σ := .prod shapeT (.prod (.list frT) tbT)) (τ := tbT) (fun x => applyFT x.1 x.2.1 x.2.2)
        applyFT_computable (.pair (fst v1) (.pair (snd (snd v0)) (.pair (fst v0)
          (.pair (nrmE (fst v1) (fst (snd v0)))
            (sruE (fst v1) (append (rlNE (fst v1) (fst v0)) (slTE (fst v1) (fst (snd v0)))))))))) nil))
    (flatMap
      (.fold (snd (foldr (fst (snd v0)) (.const (([] : List ℕ), ([] : List (ℕ × List ℕ))))
          (.pair (cons v0 (fst v1))
            (.cond (natEq (length (fst v1)) (.const 0)) (snd v1) (cons (.pair v0 (fst v1)) (snd v1))))))
        (snd (snd v0))
        (flatMap v1 (.comp (σ := stepArgT) (τ := .list ttT) (fun x => stepTT x.1 x.2.1 x.2.2.1 x.2.2.2)
          stepTT_computable (.pair (fst v3) (.pair (fst v1) (.pair (snd v1) v0))))))
      (.comp (σ := .prod shapeT (.prod .nat ttT)) (τ := .list tbT) (fun x => finalT x.1 x.2.1 x.2.2)
        finalT_computable (.pair (fst v1) (.pair (.fold (fst (snd v1)) (.const 0) v0) v0))))

set_option maxHeartbeats 1000000 in
/-- **The forward pass of the encoding blocks on data is computable.** -/
theorem sencTT_computable :
    TComputable (.prod shapeT (.prod (.list .nat) (.list ttT))) (.list tbT) fun x => sencTT x.1 x.2.1 x.2.2 :=
  tcomp_of sencP rfl _ fun x => by
    obtain ⟨s, l, ts⟩ := x
    rcases l with _ | ⟨c, l⟩
    · simp [sencP, sencTT]
    · rw [sencTT_fold s _ _ (by simp)]
      simp [sencP, lastL, foldr_pairsInit, pairsInit_cons c l]

end SymPlGH.Decision.Compile.Bal.Prog
