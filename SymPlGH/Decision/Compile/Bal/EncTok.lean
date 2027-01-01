module

public import SymPlGH.Decision.Compile.Bal.EncFwd
public import SymPlGH.Decision.Compile.Bal.ProgPass
public import SymPlGH.Decision.Compile.Bal.Queries

/-!
# Encoding blocks on tokens

Lemma 43.2 and Theorem 45.2. The forward pass of the encoding blocks of a
right-nested general word (`Shape.sencT`) run on data: remainder indices as codes, symmetric words as
normalized postfix tokens (`nrm`), frames as lists and matrices. Decoding the blocks of the pass on
data gives the blocks of the pass on words (`sencTT_dec`), so the encoding blocks of the generators
of the whole category are decoded from data (`senc_canonG_tok`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Prog

open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

variable (s : Shape)

/-- The normalized tokens of the symmetric word of a token list. -/
def nrm (u : List ℕ) : List ℕ :=
  wcata [0] (fun c => if c < s.nsym then [c + 2] else [0]) (fun a b => a ++ b ++ [1]) (decW u)

/-- The code of a word over the naturals decoded in the shape is computed letter by letter:
    symmetric letters get `c + 2`, the rest `0`, and tensors are closed by `1`. -/
theorem encW_wN_wdec : ∀ W : Word ℕ, encW (wN (wdec s.decS W)) =
    wcata [0] (fun c => if c < s.nsym then [c + 2] else [0]) (fun a b => a ++ b ++ [1]) W
  | .empty => rfl
  | .letter c => by
    show encW (wN ((s.decS c).elim .empty .letter)) = _
    unfold Shape.decS
    by_cases h : c < s.nsym
    · rw [dite_of h]; simp [wcata, h]; rfl
    · rw [dite_of_not h]; simp [wcata, h]; rfl
  | .tensor U V => by
    show encW (wN (wdec s.decS U)) ++ encW (wN (wdec s.decS V)) ++ [1] = _
    rw [encW_wN_wdec U, encW_wN_wdec V]; rfl

/-- The normalized code `nrm s u` is the code of the canonical symmetric word of `u`. -/
theorem nrm_eq (u : List ℕ) : nrm s u = encW (wN (s.canonS u)) := (encW_wN_wdec s (decW u)).symm

/-- Normalizing a code does not change its canonical symmetric word. -/
theorem canonS_nrm (u : List ℕ) : s.canonS (nrm s u) = s.canonS u := by
  rw [nrm_eq, Shape.canonS_encW]

/-- The canonical symmetric word of the joined normalized codes of `e` and `u` is the tensor of the
    two canonical words. -/
theorem canonS_cat (e u : List ℕ) : s.canonS (nrm s e ++ nrm s u ++ [1]) = .tensor (s.canonS e) (s.canonS u) := by
  rw [nrm_eq, nrm_eq, Shape.canonS, show encW (wN (s.canonS e)) ++ encW (wN (s.canonS u)) ++ [1] =
    encW (.tensor (wN (s.canonS e)) (wN (s.canonS u))) from rfl, decW_encW]
  show Word.tensor (s.wS (wN _)) (s.wS (wN _)) = _
  rw [wS_wN, wS_wN]

/-- The canonical symmetric word of a symmetric letter joined with the normalized code of `u` is
    the tensor of the letter with the canonical word of `u`. -/
theorem canonS_letter (a : ℕ) (h : a < s.nsym) (u : List ℕ) :
    s.canonS ([a + 2] ++ nrm s u ++ [1]) = .tensor (.letter ⟨a, h⟩) (s.canonS u) := by
  rw [nrm_eq, Shape.canonS, show [a + 2] ++ encW (wN (s.canonS u)) ++ [1] =
    encW (.tensor (.letter a) (wN (s.canonS u))) from rfl, decW_encW]
  show Word.tensor ((s.decS a).elim .empty .letter) (s.wS (wN _)) = _
  rw [wS_wN, Shape.decS, dite_of h]; rfl

/-- Blocks on data: a remainder code, word tokens and a matrix. -/
abbrev TB := ℕ × List ℕ × SM

/-- The block decoded from data. -/
def decB (b : TB) : Option s.Rem × Word s.Sym × SM := (s.odec b.1, s.canonS b.2.1, b.2.2)

/-- **The encoding blocks of a leaf on data.** -/
def leafEncT (c k : ℕ) (u : List ℕ) : List TB :=
  if c = 0 then [(k, nrm s u, s.sru s.mvar (s.rl (s.odec k) ++ s.sl (s.canonS u)))]
  else if c - 1 < s.nsym then
    [(k, [c - 1 + 2] ++ nrm s u ++ [1],
      s.scomp ((s.rl (s.odec k) ++ s.sl (s.canonS u)) ++ [c])
        (s.rl (s.odec k) ++ (s.sl (s.canonS u) ++ [c])) (s.rl (s.odec k) ++ ([c] ++ s.sl (s.canonS u)))
        (s.swl s.mvar (s.rl (s.odec k)) (s.sl (s.canonS u) ++ [c]) ([c] ++ s.sl (s.canonS u))
          (splN' s u (c - 1)))
        (s.sA s.mvar (s.rl (s.odec k)) (s.sl (s.canonS u)) [c]))]
  else if c - 1 - s.nsym < s.nrem then
    (s.eblk (s.ocode (s.odec k)) (c - 1 - s.nsym)).map fun x =>
      (x.1, nrm s x.2.1 ++ nrm s u ++ [1],
        s.strans s.mvar (s.rl (s.odec k)) (s.sl (s.canonS u)) [c] (s.rl (s.odec x.1))
          (s.sl (s.canonS x.2.1)) (splN' s u (c - 1)) (s.mvar x.2.2))
  else [(k, nrm s u, s.sru s.mvar (s.rl (s.odec k) ++ s.sl (s.canonS u)))]

/-- Decoding the token leaf encoding gives the symbolic leaf encoding. -/
theorem leafEncT_dec (c k : ℕ) (u : List ℕ) :
    (leafEncT s c k u).map (decB s) = s.senc s.mvar (leafO (s.decG0 c)) (s.odec k) (s.canonS u) := by
  unfold leafEncT Shape.decG0
  by_cases h0 : c = 0
  · rw [ite_of h0, ite_of h0]
    simp only [List.map_cons, List.map_nil, decB, canonS_nrm]; rfl
  · obtain ⟨a, rfl⟩ : ∃ a, c = a + 1 := ⟨c - 1, by omega⟩
    rw [ite_of_not h0, ite_of_not h0, Nat.add_sub_cancel, Shape.decG]
    by_cases h1 : a < s.nsym
    · rw [ite_of h1, dite_of h1]
      have hs : splN' s u a = s.spl s.mvar (s.canonS u) (.inl ⟨a, h1⟩) := by
        rw [spl_canonS]; rfl
      simp only [List.map_cons, List.map_nil, decB, canonS_letter s a h1]
      rw [hs]; rfl
    · rw [ite_of_not h1, dite_of_not h1]
      obtain ⟨l, rfl⟩ : ∃ l, a = s.nsym + l := ⟨a - s.nsym, by omega⟩
      rw [Nat.add_sub_cancel_left]
      by_cases h2 : l < s.nrem
      · rw [ite_of h2, dite_of h2, List.map_map]
        have hs : splN' s u (s.nsym + l) = s.spl s.mvar (s.canonS u) (.inr ⟨l, h2⟩) := by
          rw [spl_canonS]; rfl
        refine List.map_congr_left fun x _ => ?_
        simp only [Function.comp, decB, canonS_cat]
        rw [hs]; rfl
      · rw [ite_of_not h2, dite_of_not h2]
        simp only [List.map_cons, List.map_nil, decB, canonS_nrm]; rfl

/-- Frames on data. -/
def frameT (k : ℕ) (u : List ℕ) (c : ℕ) (rest : List ℕ) (p : TB) : Shape.Frame :=
  (s.rl (s.odec k) ++ s.sl (s.canonS u), glLeaf s c, s.gl' (s.canonG rest),
    s.rl (s.odec p.1) ++ s.sl (s.canonS p.2.1), p.2.2)

/-- The token frame is the symbolic frame at the decoded data. -/
theorem frameT_dec (k : ℕ) (u : List ℕ) (c : ℕ) (rest : List ℕ) (p : TB) :
    frameT s k u c rest p = s.frameOf (s.odec k) (s.canonS u) (s.decG0 c) (rest.map s.decG0) (decB s p) := by
  simp only [frameT, Shape.frameOf, decB, gl_leaf_decG0, Shape.canonG]

/-- Completing a block on data by a frame. -/
def encPostT (f : Shape.Frame) (q : TB) : TB :=
  (q.1, q.2.1, s.scomp (f.1 ++ (f.2.1 ++ f.2.2.1)) ((f.1 ++ f.2.1) ++ f.2.2.1)
      (s.rl (s.odec q.1) ++ s.sl (s.canonS q.2.1))
    (s.scomp ((f.1 ++ f.2.1) ++ f.2.2.1) (f.2.2.2.1 ++ f.2.2.1) (s.rl (s.odec q.1) ++ s.sl (s.canonS q.2.1))
      q.2.2 (s.swr s.mvar (f.1 ++ f.2.1) f.2.2.2.1 f.2.2.1 f.2.2.2.2))
    (s.sAI s.mvar f.1 f.2.1 f.2.2.1))

/-- Applying frames on data, innermost first. -/
def applyFT (fs : List Shape.Frame) (q : TB) : TB := fs.foldl (fun q f => encPostT s f q) q

/-- Decoding commutes with applying a list of frames. -/
theorem applyFT_dec : ∀ (fs : List Shape.Frame) (q : TB),
    decB s (applyFT s fs q) = s.applyF s.mvar fs (decB s q)
  | [], _ => rfl
  | f :: fs, q => by
    rw [applyFT, List.foldl_cons, ← applyFT, applyFT_dec fs]
    rfl

/-- Partial blocks on data. -/
abbrev TT := ℕ × List ℕ × List Shape.Frame

/-- The partial block decoded from data. -/
def decT (t : TT) : s.Thread := (s.odec t.1, s.canonS t.2.1, t.2.2)

/-- One forward step on data. -/
def stepTT (c : ℕ) (rest : List ℕ) (t : TT) : List TT :=
  (leafEncT s c t.1 t.2.1).map fun p => (p.1, p.2.1, frameT s t.1 t.2.1 c rest p :: t.2.2)

/-- The final step on data at the last leaf. -/
def finalT (c : ℕ) (t : TT) : List TB := (leafEncT s c t.1 t.2.1).map (applyFT s t.2.2)

/-- **The forward pass on data.** -/
def sencTT : List ℕ → List TT → List TB
  | [], ts => ts.flatMap fun t => [applyFT s t.2.2 (t.1, nrm s t.2.1,
      s.sru s.mvar (s.rl (s.odec t.1) ++ s.sl (s.canonS t.2.1)))]
  | [c], ts => ts.flatMap (finalT s c)
  | c :: d :: l, ts => sencTT (d :: l) (ts.flatMap (stepTT s c (d :: l)))

/-- Decoding the token encoding of a word gives its symbolic encoding. -/
theorem sencTT_dec : ∀ (l : List ℕ) (ts : List TT),
    (sencTT s l ts).map (decB s) = s.sencT s.mvar (l.map s.decG0) (ts.map (decT s))
  | [], ts => by
    rw [sencTT, List.map_flatMap, List.map_nil, Shape.sencT, List.flatMap_map]
    refine List.flatMap_congr fun t _ => ?_
    rw [List.map_cons, List.map_nil, applyFT_dec]
    simp only [decB, decT, canonS_nrm]
    rfl
  | [c], ts => by
    rw [sencTT, List.map_flatMap, List.map_cons, List.map_nil, Shape.sencT, List.flatMap_map]
    refine List.flatMap_congr fun t _ => ?_
    rw [finalT, List.map_map, decT, ← leafEncT_dec, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp, applyFT_dec]
  | c :: d :: l, ts => by
    rw [sencTT, sencTT_dec (d :: l),
      show (c :: d :: l).map s.decG0 = s.decG0 c :: s.decG0 d :: l.map s.decG0 from rfl, Shape.sencT,
      ← List.map_cons, List.map_flatMap]
    congr 1
    rw [List.flatMap_map]
    refine List.flatMap_congr fun t _ => ?_
    rw [stepTT, List.map_map, Shape.stepT, decT, ← leafEncT_dec, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp, decT, frameT_dec, List.map_cons]
    rfl

/-- **The encoding blocks of a generator's word, decoded from data.** -/
theorem senc_canonG_tok (l : List ℕ) (k : ℕ) :
    s.senc s.mvar (s.canonG l) (s.odec k) .empty = (sencTT s l [(k, [0], [])]).map (decB s) := by
  rw [sencTT_dec, Shape.senc_canonG, Shape.sencT_eq]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, decT]
  simp only [Shape.sencM_eq]
  rfl

end SymPlGH.Decision.Compile.Bal.Prog
