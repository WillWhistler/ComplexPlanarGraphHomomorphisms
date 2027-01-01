module

public import SymPlGH.Decision.Compile.Bal.RNest
public import SymPlGH.Decision.Compile.Bal.SymTerms

/-!
# Encoding blocks of right-nested words by a forward pass

See Lemma 43.2. On a right-nested general word the symbolic encoding blocks (`Shape.senc`)
are computed leaf by leaf from the left: every partial block carries the frames of the products it
lies in, and each finished block is completed by applying its frames, innermost first
(`sencM_eq`). Running all partial blocks together gives a tail recursion over the leaves
(`sencT_eq`), which a program computes by a fold.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Compile

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- A frame of a product: the code lists of the start, of the first and of the second factor, of
the block reached after the first factor, and that block's matrix. -/
abbrev Frame := List ℕ × List ℕ × List ℕ × List ℕ × SM

/-- **Completing a block of the second factor by a frame**, as in the product case of `senc`. -/
def encPost (f : Frame) (q : Option s.Rem × Word s.Sym × SM) : Option s.Rem × Word s.Sym × SM :=
  (q.1, q.2.1, s.scomp (f.1 ++ (f.2.1 ++ f.2.2.1)) ((f.1 ++ f.2.1) ++ f.2.2.1) (s.rl q.1 ++ s.sl q.2.1)
    (s.scomp ((f.1 ++ f.2.1) ++ f.2.2.1) (f.2.2.2.1 ++ f.2.2.1) (s.rl q.1 ++ s.sl q.2.1) q.2.2
      (s.swr Ms (f.1 ++ f.2.1) f.2.2.2.1 f.2.2.1 f.2.2.2.2))
    (s.sAI Ms f.1 f.2.1 f.2.2.1))

/-- Applying frames, innermost first. -/
def applyF (fs : List Frame) (q : Option s.Rem × Word s.Sym × SM) : Option s.Rem × Word s.Sym × SM :=
  fs.foldl (fun q f => s.encPost Ms f q) q

/-- The frame of the product of the leaf `x` and the word `rest`, at the start `i, U` and the block
`p` reached after `x`. -/
def frameOf (i : Option s.Rem) (U : Word s.Sym) (x : Option (s.Sym ⊕ s.Rem)) (rest : List (Option (s.Sym ⊕ s.Rem)))
    (p : Option s.Rem × Word s.Sym × SM) : Frame :=
  (s.rl i ++ s.sl U, s.gl' (leafO x), s.gl' (rnest rest), s.rl p.1 ++ s.sl p.2.1, p.2.2)

/-- **The encoding blocks of a right-nested word with pending frames.** -/
def sencM : List (Option (s.Sym ⊕ s.Rem)) → Option s.Rem → Word s.Sym → List Frame →
    List (Option s.Rem × Word s.Sym × SM)
  | [], i, U, fs => (s.senc Ms .empty i U).map (s.applyF Ms fs)
  | [x], i, U, fs => (s.senc Ms (leafO x) i U).map (s.applyF Ms fs)
  | x :: y :: l, i, U, fs => (s.senc Ms (leafO x) i U).flatMap fun p =>
      sencM (y :: l) p.1 p.2.1 (s.frameOf i U x (y :: l) p :: fs)

/-- The forward encoding of a right-nested word through a list of frames is the symbolic encoding
    of the word with each frame applied. -/
theorem sencM_eq : ∀ (xs : List (Option (s.Sym ⊕ s.Rem))) (i : Option s.Rem) (U : Word s.Sym)
    (fs : List Frame), s.sencM Ms xs i U fs = (s.senc Ms (rnest xs) i U).map (s.applyF Ms fs)
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | x :: y :: l, i, U, fs => by
    rw [sencM, rnest, senc, List.map_flatMap]
    refine List.flatMap_congr fun p _ => ?_
    rw [sencM_eq (y :: l), List.map_map]
    rfl

/-- **The encoding blocks of a right-nested word.** -/
theorem senc_canonG (l : List ℕ) (i : Option s.Rem) (U : Word s.Sym) :
    s.senc Ms (s.canonG l) i U = s.sencM Ms (l.map s.decG0) i U [] := by
  rw [sencM_eq, canonG]
  exact (List.map_id' _).symm

/-- A partial block: its index, word and pending frames. -/
abbrev Thread (s : Shape) := Option s.Rem × Word s.Sym × List Frame

/-- One forward step at the leaf `x` followed by the leaves `rest`. -/
def stepT (x : Option (s.Sym ⊕ s.Rem)) (rest : List (Option (s.Sym ⊕ s.Rem))) (t : s.Thread) :
    List s.Thread :=
  (s.senc Ms (leafO x) t.1 t.2.1).map fun p => (p.1, p.2.1, s.frameOf t.1 t.2.1 x rest p :: t.2.2)

/-- **All partial blocks run together**, leaf by leaf. -/
def sencT : List (Option (s.Sym ⊕ s.Rem)) → List s.Thread → List (Option s.Rem × Word s.Sym × SM)
  | [], ts => ts.flatMap fun t => (s.senc Ms .empty t.1 t.2.1).map (s.applyF Ms t.2.2)
  | [x], ts => ts.flatMap fun t => (s.senc Ms (leafO x) t.1 t.2.1).map (s.applyF Ms t.2.2)
  | x :: y :: l, ts => sencT (y :: l) (ts.flatMap (s.stepT Ms x (y :: l)))

/-- The forward encoding of a list of threads is the concatenation of the forward encodings of the
    threads. -/
theorem sencT_eq : ∀ (xs : List (Option (s.Sym ⊕ s.Rem))) (ts : List s.Thread),
    s.sencT Ms xs ts = ts.flatMap fun t => s.sencM Ms xs t.1 t.2.1 t.2.2
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: l, ts => by
    rw [sencT, sencT_eq (y :: l), List.flatMap_assoc]
    refine List.flatMap_congr fun t _ => ?_
    rw [sencM, stepT, List.flatMap_map]

end Shape

end SymPlGH.Decision.Compile.Bal
