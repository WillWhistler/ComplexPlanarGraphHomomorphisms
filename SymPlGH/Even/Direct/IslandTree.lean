module

public import SymPlGH.Even.Direct.IslandRecipe
public import SymPlGH.Even.Direct.Degree.DegreeTwo
public import SymPlGH.Even.Direct.Seed.SeedSums

/-!
# The island state of a pure closed root tree

Lemmas 14.7 and 14.22.

A pure closed root tree of the shore `s` is a COPY node of the strand `A_s` whose every leg carries a grafted decoder
(a chain of strips ending at a decoder, `GraftedDecoder`). Its island state is a plane recipe on the contour word of
the tree: the COPY state of the legs followed, on each leg, by the branch of its graft, a branch being the strips of
the chain in turn (each a strip state capped with the leg it reads) and the decoder state at its end. A strip read
towards the root is the strip of the dual word read from the root, by the mates of the dual letters (Theorem 14.1).

* `Expr.eval_comp_mid`: a map inserted between two parts of the output of a recipe.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Calculus

variable {K : Type} [CommRing K] (A : Alphabet K) (ws : WordProgram)

/-- The value of an expression between two identities is the value of the middle with Kronecker
deltas. -/
theorem eval_midStep (g : Expr) (a b : ℕ) (o ma mg mb : List ℕ) (lma : ma.length = (ws.word a).length)
    (lmg : mg.length = (g.src ws).length) :
    (Expr.tensor (.identity a) (.tensor g (.identity b))).eval A ws o (ma ++ (mg ++ mb)) =
      (if o.take (ws.word a).length = ma then 1 else 0) *
        (g.eval A ws ((o.drop (ws.word a).length).take (g.tgt ws).length) mg *
          (if (o.drop (ws.word a).length).drop (g.tgt ws).length = mb then 1 else 0)) := by
  simp only [Expr.eval_tensor_def,Expr.eval_identity_def,Expr.tgt,Expr.src]
  rw [← lma,List.take_left,List.drop_left,← lmg,List.take_left,List.drop_left]

/-- **A map inserted between two parts of the output of a recipe**: the composite sums the map against the recipe
over the assignments of its source word. -/
theorem Expr.eval_comp_mid (f g : Expr) (a b : ℕ) (typed : f.tgt ws = ws.word a ++ (g.src ws ++ ws.word b))
    (o i : List ℕ) (vo : Valid A.dim (ws.word a ++ (g.tgt ws ++ ws.word b)) o) :
    (Expr.comp f (.tensor (.identity a) (.tensor g (.identity b)))).eval A ws o i =
      sumOver A.dim (g.src ws) (fun mg =>
        g.eval A ws ((o.drop (ws.word a).length).take (g.tgt ws).length) mg *
          f.eval A ws (o.take (ws.word a).length ++ (mg ++ (o.drop (ws.word a).length).drop (g.tgt ws).length)) i) := by
  have srcG : (Expr.tensor (.identity a) (.tensor g (.identity b))).src ws = ws.word a ++ (g.src ws ++ ws.word b) := by
    simp [Expr.src]
  have voA := vo.take_append
  have voB := vo.drop_append.drop_append
  rw [Expr.eval_comp_def,ite_eq_left_iff.mpr (fun h => absurd (typed.trans srcG.symm) h),typed,sumOver_append_words]
  have inner : ∀ ma, Valid A.dim (ws.word a) ma → sumOver A.dim (g.src ws ++ ws.word b) (fun x =>
      (Expr.tensor (.identity a) (.tensor g (.identity b))).eval A ws o (ma ++ x) * f.eval A ws (ma ++ x) i) =
      (if o.take (ws.word a).length = ma then 1 else 0) *
        sumOver A.dim (g.src ws) (fun mg =>
          g.eval A ws ((o.drop (ws.word a).length).take (g.tgt ws).length) mg *
            f.eval A ws (ma ++ (mg ++ (o.drop (ws.word a).length).drop (g.tgt ws).length)) i) := by
    intro ma vma
    rw [sumOver_append_words,← sumOver_mul_left]
    refine sumOver_congr A.dim _ fun mg vmg => ?_
    have step : ∀ mb, Valid A.dim (ws.word b) mb →
        (Expr.tensor (.identity a) (.tensor g (.identity b))).eval A ws o (ma ++ (mg ++ mb)) *
            f.eval A ws (ma ++ (mg ++ mb)) i =
          (if (o.drop (ws.word a).length).drop (g.tgt ws).length = mb then 1 else 0) *
            ((if o.take (ws.word a).length = ma then 1 else 0) *
              (g.eval A ws ((o.drop (ws.word a).length).take (g.tgt ws).length) mg *
                f.eval A ws (ma ++ (mg ++ mb)) i)) := by
      intro mb _
      rw [eval_midStep A ws g a b o ma mg mb (valid_length vma) (valid_length vmg)]
      ring
    rw [sumOver_congr A.dim _ step,MagicBlocks.sumOver_delta A.dim _ _ voB]
  rw [sumOver_congr A.dim _ inner,MagicBlocks.sumOver_delta A.dim _ _ voA]

end Calculus

/-! ## Pure closed root trees -/

/-- **A pure closed root tree** (for Lemma 14.13): the legs of a detached COPY node of the strand of
the shore `shore`, each
carrying a grafted decoder, in the order of the legs. -/
structure RootTree where
  shore : Bool
  legs : List ℕ
  grafts : List GraftedDecoder

/-- The contour ports of a chain of strips ending at the input of a decoder (for Lemma 14.13): out
along the chain past the
first `Y` ribbon of a strip read from the root (the second, flagged, of a strip read towards the root), around the
decoder at its input, and back past the other `Y` ribbon of every strip. -/
def graftPorts : List StripLink → ℕ → List (ℕ × Bool)
  | [], input => [(input,false)]
  | (y₁,y₂,_,fr) :: rest, input =>
      if fr then (y₁,false) :: (graftPorts rest input ++ [(y₂,true)])
      else (y₂,true) :: (graftPorts rest input ++ [(y₁,false)])

/-- The contour ports of a root tree, leg after leg. -/
def RootTree.ports (t : RootTree) : List (ℕ × Bool) := t.grafts.flatMap fun g => graftPorts g.links g.input

/-- The contour word of a root tree: the words read at its ports. -/
def RootTree.portWord (t : RootTree) (word : ℕ → Word) : Word := t.ports.flatMap (SymPlGH.Record.Direct.portWord word)

section State

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state of a chain of strips ending at a decoder** on its contour word, at the colour `x` of its first leg
(for Lemma 14.13): the decoder at the input part, and for each strip the block of the passage of its word, read from the
root (`h^Y_(v x)`) or towards it (`h^Y_(x v)`), summed over the colour `v` of the next leg. The parts of the contour
list are read off by the lengths of the words. -/
def graftState (s : Bool) (word : ℕ → Word) (dec input : ℕ) : List StripLink → List ℕ → ℕ → K
  | [], u, x => T.old.coupon dec [] (word input ++ [(T.L.strand s,false)]) (u ++ [x]) []
  | (y₁,_,_,fr) :: rest, u, x =>
      let n := (word y₁).length
      let inner := (u.drop n).take (u.length - 2 * n)
      let first := u.take n
      let last := u.drop (u.length - n)
      ∑ v : Fin T.q,
        (if fr then wordBlock T.q (T.pass s) (word y₁) v x first last.reverse
          else wordBlock T.q (T.pass s) (word y₁) x v last first.reverse) * graftState s word dec input rest inner v

/-- The consecutive parts of a list of the given lengths. -/
def islandSplit : List ℕ → List ℕ → List (List ℕ)
  | [], _ => []
  | n :: ns, u => u.take n :: islandSplit ns (u.drop n)

/-- **The island state of a root tree** on its contour word (for Lemma 14.13): the COPY node of the strand gives one
colour `x` to all legs, and the chains of the legs are read on consecutive parts of the contour list. -/
def RootTree.state (t : RootTree) (word : ℕ → Word) (u : List ℕ) : K :=
  ∑ x : Fin T.q, ((t.grafts.zip (islandSplit (t.grafts.map fun g =>
      ((graftPorts g.links g.input).flatMap (SymPlGH.Record.Direct.portWord word)).length) u)).map fun p =>
    graftState T t.shore word p.1.decoder p.1.input p.1.links p.2 x.val).prod

end State

/-! ## The recipe of the island state -/

/-- The word addresses read by the recipe of the island state of a root tree, for the graft `j` and its strip `k`:
the strip word `[A] Y' [A^v] Y'^v` (`Y'` the word of the strip read from the root, its dual for a strip read towards
the root), the rest `Y' [A^v] Y'^v` after the leg in, the parts `Y'` and `Y'^v`; for the decoder of the graft `j` its
word `Z [A]` and its input word `Z`; the strand, its dual, the empty word and the legs `[A^v]^n` of the COPY node. -/
structure TreeAddrs where
  strand : ℕ
  dualStrand : ℕ
  empty : ℕ
  legs : ℕ
  stripWord : ℕ → ℕ → ℕ
  stripRest : ℕ → ℕ → ℕ
  yFirst : ℕ → ℕ → ℕ
  yLast : ℕ → ℕ → ℕ
  decWord : ℕ → ℕ
  input : ℕ → ℕ

namespace TreeAddrs

variable (ta : TreeAddrs)

/-- **One strip of a branch** as a map `[A^v] → Y' [A^v] Y'^v`: the strip state capped with the leg it reads. -/
def stripStep (stripL j k : ℕ) : Expr :=
  .comp (.tensor (.identity ta.dualStrand) (.coupon stripL ta.empty (ta.stripWord j k)))
    (.tensor (.identity ta.empty) (.tensor (.cap ta.strand) (.identity (ta.stripRest j k))))

/-- **The decoder at the end of a branch** as a map `[A^v] → Z`: the decoder state capped with its leg. -/
def decoderStep (dec j : ℕ) : Expr :=
  .comp (.tensor (.coupon dec ta.empty (ta.decWord j)) (.identity ta.dualStrand))
    (.tensor (.identity (ta.input j)) (.tensor (.cap ta.dualStrand) (.identity ta.empty)))

/-- **The branch of a graft** as a map from its leg to its contour word: the strips of its chain in turn, then its
decoder. -/
def branch (stripL dec j : ℕ) : ℕ → List StripLink → Expr
  | _, [] => ta.decoderStep dec j
  | k, _ :: rest => .comp (ta.stripStep stripL j k)
      (.tensor (.identity (ta.yFirst j k)) (.tensor (branch stripL dec j (k+1) rest) (.identity (ta.yLast j k))))

/-- The branches of the grafts side by side, the graft `j` on the leg `j`. -/
def branches (stripL : ℕ) : ℕ → List GraftedDecoder → Expr
  | _, [] => .identity ta.empty
  | j, g :: gs => .tensor (ta.branch stripL g.decoder j 0 g.links) (branches stripL (j+1) gs)

/-- **The recipe of the island state of a root tree** (Section 42): the COPY state on the legs, then the branches. -/
def treeExpr (copyL stripL : ℕ) (gs : List GraftedDecoder) : Expr :=
  .comp (.coupon copyL ta.empty ta.legs) (ta.branches stripL 0 gs)

/-- The word of a strip of a chain as the branch reads it: the word of the strip read from the root, its dual for a
strip read towards the root. -/
def stripPart (word : ℕ → Word) (l : StripLink) : Word :=
  if l.2.2.2 then word l.1 else WordNode.dualWord (word l.1)

/-- **The words at the addresses of a branch** (graft `j`, strips from `k` on), the strand letter `A`. -/
def ChainFits (ws : WordProgram) (A : ℕ) (word : ℕ → Word) (j : ℕ) : ℕ → List StripLink → ℕ → Prop
  | _, [], input => ws.word (ta.decWord j) = word input ++ [(A,false)] ∧ ws.word (ta.input j) = word input
  | k, l :: rest, input =>
      ws.word (ta.stripWord j k) = [(A,false)] ++ (stripPart word l ++ ([(A,true)] ++ WordNode.dualWord (stripPart word l))) ∧
      ws.word (ta.stripRest j k) = stripPart word l ++ ([(A,true)] ++ WordNode.dualWord (stripPart word l)) ∧
      ws.word (ta.yFirst j k) = stripPart word l ∧ ws.word (ta.yLast j k) = WordNode.dualWord (stripPart word l) ∧
      ChainFits ws A word j (k+1) rest input

end TreeAddrs

section Branch

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (ws : WordProgram) (ta : TreeAddrs)

/-- The strand words of the recipe of a root tree of the shore `s`. -/
structure TreeAddrs.StrandFits (ta : TreeAddrs) (ws : WordProgram) (A : ℕ) : Prop where
  strand : ws.word ta.strand = [(A,false)]
  dualStrand : ws.word ta.dualStrand = [(A,true)]
  empty : ws.word ta.empty = []

/-- **The decoder at the end of a branch** (Lemma 14.22): read on its input and at the colour `x` of its leg, the
decoder step is the decoder coupon. -/
theorem TreeAddrs.decoderStep_eval {s : Bool} {word : ℕ → Word} {dec j k input : ℕ} (member : dec ∈ T.decoders s)
    (sf : ta.StrandFits ws (T.L.strand s)) (fits : ta.ChainFits ws (T.L.strand s) word j k [] input)
    (u : List ℕ) (x : ℕ) (vu : Valid T.alphabet.dim (word input) u) (hx : x < T.q) :
    (ta.decoderStep dec j).eval T.alphabet ws u [x] =
      T.old.coupon dec [] (word input ++ [(T.L.strand s,false)]) (u ++ [x]) [] := by
  obtain ⟨fd,fi⟩ := fits
  have typed : (Expr.tensor (.coupon dec ta.empty (ta.decWord j)) (.identity ta.dualStrand)).tgt ws =
      ws.word (ta.input j) ++ ((WordNode.dualWord (ws.word ta.dualStrand) ++ ws.word ta.dualStrand) ++
        ws.word ta.empty) := by
    simp [Expr.tgt,fd,fi,sf.dualStrand,sf.empty,WordNode.dualWord]
  have vo : Valid T.alphabet.dim (ws.word (ta.input j) ++ ws.word ta.empty) u := by
    rw [fi,sf.empty,List.append_nil]
    exact vu
  have lu : u.length = (word input).length := (List.Forall₂.length_eq vu).symm
  have hd : ∀ a b : ℕ, List.drop ((word input).length + 1) (u ++ [a, b]) = [b] := by
    intro a b
    have e : u ++ [a, b] = (u ++ [a]) ++ [b] := by simp
    have l : (word input).length + 1 = (u ++ [a]).length := by simp [lu]
    rw [e,l,List.drop_left]
  have ht : ∀ a b : ℕ, List.take ((word input).length + 1) (u ++ [a, b]) = u ++ [a] := by
    intro a b
    have e : u ++ [a, b] = (u ++ [a]) ++ [b] := by simp
    have l : (word input).length + 1 = (u ++ [a]).length := by simp [lu]
    rw [e,l,List.take_left]
  unfold TreeAddrs.decoderStep
  rw [Expr.eval_comp_cap T.alphabet ws _ (ta.input j) ta.dualStrand ta.empty typed u [x] vo,fi,sf.dualStrand,
    dualWord_singleton_letter]
  simp only [← lu,List.take_length,List.drop_length,List.append_nil,sumOver]
  have hx' : x < T.alphabet.dim (T.L.strand s) := by rw [T.dim_strand s]; exact hx
  rw [Finset.sum_eq_single ⟨x,hx'⟩]
  · simp [Expr.eval,Expr.tgt,Expr.src,fd,sf.empty,T.alphabet_coupon_decoder member,hd,ht]
  · intro v _ hv
    have : v.val ≠ x := fun h => hv (Fin.ext h)
    simp [Expr.eval,Expr.tgt,Expr.src,fd,sf.empty,hd,this]
  · simp

/-- **One strip of a branch** (Section 14): read at the colour `x` of the leg it reads, the colour `w` of the
next leg and the index lists `y` of its first part `Y'` and `y''` of its last part `Y'^v`, the strip step is the block
`h^(Y')_(w x)(y, y''^r)` of the passage of `Y'`. -/
theorem TreeAddrs.stripStep_eval {s : Bool} {j k : ℕ} (Y' : Word)
    (sf : ta.StrandFits ws (T.L.strand s))
    (hw : ws.word (ta.stripWord j k) = [(T.L.strand s,false)] ++ (Y' ++ ([(T.L.strand s,true)] ++ WordNode.dualWord Y')))
    (hr : ws.word (ta.stripRest j k) = Y' ++ ([(T.L.strand s,true)] ++ WordNode.dualWord Y'))
    (y y'' : List ℕ) (w x : ℕ) (vy : Valid T.alphabet.dim Y' y) (vy'' : Valid T.alphabet.dim (WordNode.dualWord Y') y'')
    (hw' : w < T.q) (hx : x < T.q) :
    (ta.stripStep (T.strip s) j k).eval T.alphabet ws (y ++ ([w] ++ y'')) [x] =
      wordBlock T.q (T.pass s) Y' w x y y''.reverse := by
  have typed : (Expr.tensor (.identity ta.dualStrand) (.coupon (T.strip s) ta.empty (ta.stripWord j k))).tgt ws =
      ws.word ta.empty ++ ((WordNode.dualWord (ws.word ta.strand) ++ ws.word ta.strand) ++
        ws.word (ta.stripRest j k)) := by
    simp [Expr.tgt,sf.dualStrand,sf.empty,sf.strand,hw,hr,WordNode.dualWord]
  have hx' : x < T.alphabet.dim (T.L.strand s) := by rw [T.dim_strand s]; exact hx
  have hw'' : w < T.alphabet.dim (T.L.strand s) := by rw [T.dim_strand s]; exact hw'
  have vo : Valid T.alphabet.dim (ws.word ta.empty ++ ws.word (ta.stripRest j k)) (y ++ ([w] ++ y'')) := by
    rw [sf.empty,hr,List.nil_append]
    exact List.rel_append vy (List.rel_append (valid_singleton_lt hw'') vy'')
  unfold TreeAddrs.stripStep
  rw [Expr.eval_comp_cap T.alphabet ws _ ta.empty ta.strand (ta.stripRest j k) typed _ [x] vo,sf.empty,sf.strand,
    dualWord_singleton_letter]
  simp only [List.length_nil,List.take_zero,List.drop_zero,List.nil_append,sumOver]
  rw [Finset.sum_eq_single ⟨x,hx'⟩]
  · have ly : y.length = Y'.length := (List.Forall₂.length_eq vy).symm
    have ly'' : y''.reverse.length = Y'.length := by
      rw [List.length_reverse,← (List.Forall₂.length_eq vy'')]
      simp [WordNode.dualWord]
    simp only [Expr.eval_tensor_def,Expr.eval_identity_def,Expr.tgt,Expr.src,sf.dualStrand,List.length_singleton]
    simp only [List.reverse_singleton,List.cons_append,List.take_succ_cons,List.take_zero,
      List.drop_succ_cons,List.drop_zero,↓reduceIte,one_mul,Expr.eval]
    rw [T.alphabet_coupon_strip,hw]
    have := stripEntry_eq' T.q (T.pass s) (T.L.strand s,false) (T.L.strand s,true) Y' x w y y''.reverse ly ly''
    rw [List.reverse_reverse] at this
    simpa using this
  · intro v _ hv
    have : v.val ≠ x := fun h => hv (Fin.ext h)
    simp [Expr.eval,Expr.tgt,Expr.src,sf.dualStrand,sf.empty,hw,this]
  · simp

/-- The source of a branch is the single dual letter `A`. -/
theorem TreeAddrs.branch_src {A : ℕ} (stripL dec j : ℕ) (sf : ta.StrandFits ws A) :
    ∀ (k : ℕ) (links : List StripLink), (ta.branch stripL dec j k links).src ws = [(A,true)]
  | _, [] => by simp [TreeAddrs.branch,TreeAddrs.decoderStep,Expr.src,sf.empty,sf.dualStrand]
  | _, _ :: _ => by simp [TreeAddrs.branch,TreeAddrs.stripStep,Expr.src,sf.empty,sf.dualStrand]

/-- The contour word of a chain: the words read at its contour ports. -/
def graftWord (word : ℕ → Word) (links : List StripLink) (input : ℕ) : Word :=
  (graftPorts links input).flatMap (portWord word)

/-- The graft word of links headed by `l` wraps the rest by the strip part of `l`. -/
theorem graftWord_cons (word : ℕ → Word) (l : StripLink) (rest : List StripLink) (input : ℕ)
    (same : word l.2.1 = word l.1) :
    graftWord word (l :: rest) input =
      TreeAddrs.stripPart word l ++ (graftWord word rest input ++ WordNode.dualWord (TreeAddrs.stripPart word l)) := by
  obtain ⟨y₁,y₂,nx,fr⟩ := l
  simp only at same
  cases fr
  · simp [graftWord,graftPorts,TreeAddrs.stripPart,portWord,same,dualWord_dualWord]
  · simp [graftWord,graftPorts,TreeAddrs.stripPart,portWord,same]

/-- The target of a branch is its graft word. -/
theorem TreeAddrs.branch_tgt {A : ℕ} (stripL dec j input : ℕ) (word : ℕ → Word) (sf : ta.StrandFits ws A) :
    ∀ (k : ℕ) (links : List StripLink), ta.ChainFits ws A word j k links input → (∀ l ∈ links, word l.2.1 = word l.1) →
      (ta.branch stripL dec j k links).tgt ws = graftWord word links input
  | _, [], fits, _ => by
      obtain ⟨-,fi⟩ := fits
      simp [TreeAddrs.branch,TreeAddrs.decoderStep,Expr.tgt,fi,sf.empty,graftWord,graftPorts,portWord]
  | k, l :: rest, fits, same => by
      obtain ⟨-,-,hf,hl,frest⟩ := fits
      rw [graftWord_cons word l rest input (same l List.mem_cons_self)]
      simp only [TreeAddrs.branch,Expr.tgt,hf,hl]
      rw [TreeAddrs.branch_tgt stripL dec j input word sf (k+1) rest frest fun l' hl' => same l' (List.mem_cons_of_mem _ hl')]

/-- **The branch of a graft** (Lemma 14.22): read on the contour list of its chain, at the colour `x` of its leg, the
branch is the state of the chain. -/
theorem TreeAddrs.branch_eval {s : Bool} {word : ℕ → Word} {dec j input : ℕ} (member : dec ∈ T.decoders s)
    (sf : ta.StrandFits ws (T.L.strand s)) :
    ∀ (links : List StripLink) (k : ℕ), ta.ChainFits ws (T.L.strand s) word j k links input →
      (∀ l ∈ links, word l.2.1 = word l.1 ∧ ∀ a ∈ word l.1, a.1 ∈ T.oldLetters) →
      ∀ (u : List ℕ) (x : ℕ), Valid T.alphabet.dim (graftWord word links input) u → x < T.q →
      (ta.branch (T.strip s) dec j k links).eval T.alphabet ws u [x] = graftState T s word dec input links u x
  | [], k, fits, _, u, x, vu, hx => by
      have vu' : Valid T.alphabet.dim (word input) u := by
        simpa [graftWord,graftPorts,portWord] using vu
      exact ta.decoderStep_eval T ws member sf fits u x vu' hx
  | l :: rest, k, fits, words, u, x, vu, hx => by
      obtain ⟨y₁,y₂,nx,fr⟩ := l
      obtain ⟨hw,hr,hf,hl,frest⟩ := fits
      have same : word y₂ = word y₁ := (words _ List.mem_cons_self).1
      have oldY : ∀ a ∈ word y₁, a.1 ∈ T.oldLetters := (words _ List.mem_cons_self).2
      set Y' := TreeAddrs.stripPart word (y₁,y₂,nx,fr) with hY'
      have restWords : ∀ l ∈ rest, word l.2.1 = word l.1 ∧ ∀ a ∈ word l.1, a.1 ∈ T.oldLetters :=
        fun l hl => words l (List.mem_cons_of_mem _ hl)
      have tgtRest := ta.branch_tgt ws (T.strip s) dec j input word sf (k+1) rest frest fun l hl => (restWords l hl).1
      have srcRest := ta.branch_src ws (T.strip s) dec j sf (k+1) rest
      have cw := graftWord_cons word (y₁,y₂,nx,fr) rest input same
      rw [cw] at vu
      have lY' : Y'.length = (word y₁).length := by
        rw [hY']; unfold TreeAddrs.stripPart; split_ifs <;> simp [WordNode.dualWord]
      have typed : (ta.stripStep (T.strip s) j k).tgt ws =
          ws.word (ta.yFirst j k) ++ ((ta.branch (T.strip s) dec j (k+1) rest).src ws ++ ws.word (ta.yLast j k)) := by
        simp [TreeAddrs.stripStep,Expr.tgt,sf.empty,hr,hf,hl,srcRest]
      have vo : Valid T.alphabet.dim (ws.word (ta.yFirst j k) ++
          ((ta.branch (T.strip s) dec j (k+1) rest).tgt ws ++ ws.word (ta.yLast j k))) u := by
        rw [hf,tgtRest,hl]; exact vu
      have vfirst := vu.take_append
      have vmid := vu.drop_append.take_append
      have vlast := vu.drop_append.drop_append
      simp only [TreeAddrs.branch]
      rw [Expr.eval_comp_mid T.alphabet ws _ _ (ta.yFirst j k) (ta.yLast j k) typed u [x] vo,srcRest,hf,tgtRest]
      simp only [sumOver]
      -- the chain state, unfolded
      have lu : u.length = Y'.length + ((graftWord word rest input).length + Y'.length) := by
        rw [← (List.Forall₂.length_eq vu),hY']
        simp [WordNode.dualWord]
      unfold graftState
      dsimp only
      have dS : T.alphabet.dim (T.L.strand s) = T.q := T.dim_strand s
      refine Fintype.sum_equiv (finCongr dS) _ _ fun v => ?_
      simp only [finCongr_apply,Fin.val_cast]
      have e1 : u.take (word y₁).length = u.take Y'.length := by rw [lY']
      have e2 : (u.drop (word y₁).length).take (u.length - 2 * (word y₁).length) =
          (u.drop Y'.length).take (graftWord word rest input).length := by
        rw [lY',lu,lY']; congr 1; omega
      have e3 : u.drop (u.length - (word y₁).length) = (u.drop Y'.length).drop (graftWord word rest input).length := by
        rw [List.drop_drop,lu,lY']; congr 1; omega
      rw [e1,e2,e3]
      have vfirst' : Valid T.alphabet.dim Y' (u.take Y'.length) := by simpa using vfirst
      have vlast' : Valid T.alphabet.dim (WordNode.dualWord Y') ((u.drop Y'.length).drop
          (graftWord word rest input).length) := by
        simpa using vlast
      have hv : v.val < T.q := by rw [← dS]; exact v.isLt
      rw [TreeAddrs.branch_eval member sf rest (k+1) frest restWords _ v.val (by simpa using vmid) hv,
        ta.stripStep_eval T ws Y' sf hw hr _ _ v.val x vfirst' vlast' hv hx]
      cases fr
      · -- a strip read towards the root: the strip on the dual word, by the mates
        have mate : ∀ a ∈ word y₁, ∀ j' i' a' b', T.pass s (a.1,!a.2) j' i' a' b' = T.pass s a i' j' b' a' :=
          fun a ha j' i' a' b' => T.mate s a (oldY a ha) j' i' a' b'
        have lf : ((u.take Y'.length).reverse).length = (word y₁).length := by
          rw [List.length_reverse,← lY']; exact (List.Forall₂.length_eq vfirst').symm
        have ll : ((u.drop Y'.length).drop (graftWord word rest input).length).length = (word y₁).length := by
          rw [← (List.Forall₂.length_eq vlast')]; simp [hY',TreeAddrs.stripPart,WordNode.dualWord]
        have := wordBlock_dualWord T.q (T.pass s) (word y₁) mate v.val x ((u.take Y'.length).reverse)
          ((u.drop Y'.length).drop (graftWord word rest input).length) hv hx lf ll
        rw [List.reverse_reverse] at this
        simp only [hY',TreeAddrs.stripPart,Bool.false_eq_true,↓reduceIte] at this ⊢
        rw [this]
        ring
      · simp only [hY',TreeAddrs.stripPart,↓reduceIte]
        ring

/-- **The words of the grafts of a tree at the addresses of its recipe**, from the graft `j` on. -/
def TreeAddrs.GraftsFit (ws : WordProgram) (A : ℕ) (word : ℕ → Word) : ℕ → List GraftedDecoder → Prop
  | _, [] => True
  | j, g :: gs => ta.ChainFits ws A word j 0 g.links g.input ∧ TreeAddrs.GraftsFit ws A word (j+1) gs

/-- The sources of the branches are dual letters `A`, one per graft. -/
theorem TreeAddrs.branches_src {A : ℕ} (stripL : ℕ) (sf : ta.StrandFits ws A) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), (ta.branches stripL j gs).src ws = List.replicate gs.length (A,true)
  | _, [] => by simp [TreeAddrs.branches,Expr.src,sf.empty]
  | j, g :: gs => by
      simp only [TreeAddrs.branches,Expr.src,ta.branch_src ws stripL g.decoder j sf 0 g.links,
        TreeAddrs.branches_src stripL sf (j+1) gs,List.length_cons,List.replicate_succ,List.singleton_append]

/-- The contour word of the grafts. -/
def graftsWord (word : ℕ → Word) (gs : List GraftedDecoder) : Word :=
  gs.flatMap fun g => graftWord word g.links g.input

/-- The targets of the branches are their graft words. -/
theorem TreeAddrs.branches_tgt {A : ℕ} (stripL : ℕ) (word : ℕ → Word) (sf : ta.StrandFits ws A) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), ta.GraftsFit ws A word j gs →
      (∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1) →
      (ta.branches stripL j gs).tgt ws = graftsWord word gs
  | _, [], _, _ => by simp [TreeAddrs.branches,Expr.tgt,sf.empty,graftsWord]
  | j, g :: gs, fits, same => by
      obtain ⟨fg,frest⟩ := fits
      simp only [TreeAddrs.branches,Expr.tgt,graftsWord,List.flatMap_cons]
      rw [ta.branch_tgt ws stripL g.decoder j g.input word sf 0 g.links fg (same g List.mem_cons_self),
        TreeAddrs.branches_tgt stripL word sf (j+1) gs frest fun g' hg' => same g' (List.mem_cons_of_mem _ hg')]
      rfl

/-- **The branches side by side** (Lemma 14.22): read on the contour list of the grafts and at the colour `x` of every
leg, the branches are the product of the states of the chains on consecutive parts of the list. -/
theorem TreeAddrs.branches_eval {s : Bool} {word : ℕ → Word} (sf : ta.StrandFits ws (T.L.strand s)) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), ta.GraftsFit ws (T.L.strand s) word j gs →
      (∀ g ∈ gs, g.decoder ∈ T.decoders s ∧ ∀ l ∈ g.links, word l.2.1 = word l.1 ∧ ∀ a ∈ word l.1, a.1 ∈ T.oldLetters) →
      ∀ (u : List ℕ) (x : ℕ), Valid T.alphabet.dim (graftsWord word gs) u → x < T.q →
      (ta.branches (T.strip s) j gs).eval T.alphabet ws u (List.replicate gs.length x) =
        ((gs.zip (islandSplit (gs.map fun g => (graftWord word g.links g.input).length) u)).map fun p =>
          graftState T s word p.1.decoder p.1.input p.1.links p.2 x).prod
  | _, [], _, _, u, x, vu, _ => by
      have : u = [] := by
        cases vu with
        | nil => rfl
      subst this
      simp [TreeAddrs.branches,Expr.eval,islandSplit]
  | j, g :: gs, fits, good, u, x, vu, hx => by
      obtain ⟨fg,frest⟩ := fits
      have sameG : ∀ l ∈ g.links, word l.2.1 = word l.1 := fun l hl => ((good g List.mem_cons_self).2 l hl).1
      have tgtG := ta.branch_tgt ws (T.strip s) g.decoder j g.input word sf 0 g.links fg sameG
      have srcG := ta.branch_src ws (T.strip s) g.decoder j sf 0 g.links
      have vu' : Valid T.alphabet.dim (graftWord word g.links g.input ++ graftsWord word gs) u := by
        simpa [graftsWord] using vu
      simp only [TreeAddrs.branches,Expr.eval_tensor_def,tgtG,srcG,List.length_cons,List.length_nil,
        List.replicate_succ,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,List.map_cons,
        islandSplit,List.zip_cons_cons,List.prod_cons]
      rw [ta.branch_eval T ws (good g List.mem_cons_self).1 sf g.links 0 fg
          (fun l hl => (good g List.mem_cons_self).2 l hl) _ x vu'.take_append hx,
        TreeAddrs.branches_eval sf (j+1) gs frest (fun g' hg' => good g' (List.mem_cons_of_mem _ hg')) _ x
          vu'.drop_append hx]

/-- **A COPY node summed over its legs** gives one colour to all of them. -/
theorem sumOver_replicate_allEqual {R : Type} [CommRing R] (dim : ℕ → ℕ) (a : Letter) (F : List ℕ → R) :
    ∀ k : ℕ, sumOver dim (List.replicate (k+1) a) (fun o => F o * (if AllEqual o then 1 else 0)) =
      ∑ x : Fin (dim a.1), F (List.replicate (k+1) x.val) := by
  intro k
  rw [List.replicate_succ]
  simp only [sumOver]
  refine Finset.sum_congr rfl fun x _ => ?_
  have valid : Valid dim (List.replicate k a) (List.replicate k x.val) := by
    induction k with
    | zero => exact List.Forall₂.nil
    | succ k ih => exact List.Forall₂.cons x.isLt ih
  have step : ∀ o, Valid dim (List.replicate k a) o →
      F (x.val :: o) * (if AllEqual (x.val :: o) then 1 else 0) =
        (if List.replicate k x.val = o then 1 else 0) * F (x.val :: o) := by
    intro o vo
    have lo : o.length = k := by rw [← (List.Forall₂.length_eq vo)]; simp
    by_cases e : List.replicate k x.val = o
    · subst e
      have : AllEqual (x.val :: List.replicate k x.val) := by
        intro p hp r hr
        rw [← List.replicate_succ] at hp hr
        rw [List.eq_of_mem_replicate hp,List.eq_of_mem_replicate hr]
      simp [this]
    · have : ¬ AllEqual (x.val :: o) := by
        intro h
        apply e
        refine (List.eq_replicate_iff.mpr ⟨lo,fun d hd => ?_⟩).symm
        exact h d (List.mem_cons_of_mem _ hd) x.val List.mem_cons_self
      simp [this,e]
  rw [sumOver_congr dim _ step,MagicBlocks.sumOver_delta dim _ _ valid]
  rfl

/-- **The recipe of the island state reads the state of the tree** (Section 42): at every valid assignment of the
contour word of a root tree with at least one leg. -/
theorem TreeAddrs.treeExpr_eval {word : ℕ → Word} (t : RootTree) (sf : ta.StrandFits ws (T.L.strand t.shore))
    (hlegs : ws.word ta.legs = List.replicate t.grafts.length (T.L.strand t.shore,true))
    (fits : ta.GraftsFit ws (T.L.strand t.shore) word 0 t.grafts)
    (good : ∀ g ∈ t.grafts, g.decoder ∈ T.decoders t.shore ∧
      ∀ l ∈ g.links, word l.2.1 = word l.1 ∧ ∀ a ∈ word l.1, a.1 ∈ T.oldLetters)
    (ne : t.grafts ≠ []) (u : List ℕ) (vu : Valid T.alphabet.dim (graftsWord word t.grafts) u) :
    (ta.treeExpr T.L.copy (T.strip t.shore) t.grafts).eval T.alphabet ws u [] = t.state T word u := by
  have srcB := ta.branches_src ws (T.strip t.shore) sf 0 t.grafts
  obtain ⟨k,hk⟩ : ∃ k, t.grafts.length = k + 1 := ⟨t.grafts.length - 1,by
    have := List.length_pos_of_ne_nil ne; omega⟩
  unfold TreeAddrs.treeExpr
  have tg : (Expr.coupon T.L.copy ta.empty ta.legs).tgt ws = (ta.branches (T.strip t.shore) 0 t.grafts).src ws := by
    simp [Expr.tgt,hlegs,srcB]
  rw [Expr.eval_comp_def,ite_eq_left tg]
  simp only [Expr.tgt,hlegs]
  have copy_e : ∀ o, (Expr.coupon T.L.copy ta.empty ta.legs).eval T.alphabet ws o [] = if AllEqual o then 1 else 0 := by
    intro o
    simp only [Expr.eval,sf.empty,hlegs]
    exact T.physical.copy _ o
  simp only [copy_e]
  rw [hk,sumOver_replicate_allEqual T.alphabet.dim _ _ k,← hk]
  have dS : T.alphabet.dim (T.L.strand t.shore) = T.q := T.dim_strand t.shore
  unfold RootTree.state
  refine Fintype.sum_equiv (finCongr dS) _ _ fun x => ?_
  simp only [finCongr_apply,Fin.val_cast]
  have hx : x.val < T.q := by rw [← dS]; exact x.isLt
  exact ta.branches_eval T ws sf 0 t.grafts fits good u x.val vu hx

end Branch

/-! ## The region of a graft in the drawing -/

section Region

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The contour ports of a chain are its decoder input and the `Y` ribbons of its strips. -/
theorem graftPorts_fst (input : ℕ) :
    ∀ (links : List StripLink) (p : ℕ × Bool), p ∈ graftPorts links input →
      p.1 = input ∨ p.1 ∈ links.flatMap (fun l => [l.1,l.2.1])
  | [], p, hp => by
      simp only [graftPorts,List.mem_singleton] at hp
      exact Or.inl (by rw [hp])
  | (a₁,a₂,nx,fr) :: rest, p, hp => by
      have key : p = (a₁,false) ∨ p = (a₂,true) ∨ p ∈ graftPorts rest input := by
        cases fr <;> simp only [graftPorts,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.mem_append,
          List.not_mem_nil,or_false] at hp <;> tauto
      rcases key with rfl | rfl | h
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)
      · rcases graftPorts_fst input rest p h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (by simp only [List.flatMap_cons,List.mem_append]; exact Or.inr h')

/-- **A grafted decoder in the drawing** (Lemma 14.22): the chain of strips from the leg `prev` at
the colour `x` and the
decoder at its end, summed over the leg ribbons after `prev`, is the state of the chain read at the colours of its
contour ports. -/
theorem graftRegion_state (s : Bool) (ws : WordProgram) (word : ℕ → Word) (dec input : ℕ)
    (member : dec ∈ T.decoders s) :
    ∀ (links : List StripLink) (prev x : ℕ) (c : ℕ → List ℕ),
      (linkLegs prev links).Nodup → input ∉ linkLegs prev links →
      (∀ l ∈ links, l.1 ∉ linkLegs prev links ∧ l.2.1 ∉ linkLegs prev links) →
      ChainWords word T.oldLetters T.letterPath (T.L.strand s) prev links →
      (∀ l ∈ links, Valid T.alphabet.dim (word l.1) (c l.1) ∧ Valid T.alphabet.dim (word l.1) (c l.2.1)) →
      c prev = [x] → x < T.q →
      regionValue T.alphabet ws word (linkLegs prev links).tail
          (linkNodes (T.strip s) prev links ++ [decoderNode dec input (linkEnd prev links)]) c =
        graftState T s word dec input links ((graftPorts links input).flatMap (portColour c)) x := by
  intro links
  induction links with
  | nil =>
      intro prev x c _ _ _ cw _ cp _
      have wp : word prev = [(T.L.strand s,false)] := cw.1 prev List.mem_cons_self
      simp only [linkLegs,List.tail_cons,linkNodes,linkEnd,List.nil_append,regionValue,sumCol,List.map_cons,
        List.map_nil,List.prod_cons,List.prod_nil,mul_one,graftPorts,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,portColour,Bool.false_eq_true,↓reduceIte,graftState]
      rw [T.vertexTensor_decoder member ws word c input prev,wp,cp]
  | cons link rest ih =>
      obtain ⟨y₁,y₂,next,fr⟩ := link
      intro prev x c legsNd inLegs ysLegs cw vl cp hx
      set J := linkLegs next rest with hJ
      set F := rest.flatMap fun l => [l.1,l.2.1] with hF
      have legsEq : linkLegs prev ((y₁,y₂,next,fr) :: rest) = prev :: J := rfl
      rw [legsEq] at legsNd inLegs
      have prevN : prev ∉ J := (List.nodup_cons.mp legsNd).1
      have Jnd : J.Nodup := (List.nodup_cons.mp legsNd).2
      have inN : input ∉ J := fun h => inLegs (List.mem_cons_of_mem _ h)
      have ys := ysLegs (y₁,y₂,next,fr) List.mem_cons_self
      rw [legsEq] at ys
      have y₁J : y₁ ∉ J := fun h => ys.1 (List.mem_cons_of_mem _ h)
      have y₂J : y₂ ∉ J := fun h => ys.2 (List.mem_cons_of_mem _ h)
      have nextJ : next ∈ J := ReplayTable.head_mem_linkLegs next rest
      have ny₁ : next ≠ y₁ := fun h => y₁J (h ▸ nextJ)
      have ny₂ : next ≠ y₂ := fun h => y₂J (h ▸ nextJ)
      have pn : prev ≠ next := fun h => prevN (h ▸ nextJ)
      have inNext : input ≠ next := fun h => inN (h ▸ nextJ)
      have ysRest : ∀ l ∈ rest, l.1 ∉ J ∧ l.2.1 ∉ J := fun l hl => by
        have := ysLegs l (List.mem_cons_of_mem _ hl)
        rw [legsEq] at this
        exact ⟨fun h => this.1 (List.mem_cons_of_mem _ h),fun h => this.2 (List.mem_cons_of_mem _ h)⟩
      have FJ : ∀ y ∈ F, y ∉ J := by
        intro y hy
        obtain ⟨l,hl,hy⟩ := List.mem_flatMap.mp hy
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl | rfl
        · exact (ysRest l hl).1
        · exact (ysRest l hl).2
      have cwRest : ChainWords word T.oldLetters T.letterPath (T.L.strand s) next rest :=
        ⟨fun e he => cw.1 e (List.mem_cons_of_mem _ he),fun l hl => cw.2 l (List.mem_cons_of_mem _ hl)⟩
      have wp : word prev = [(T.L.strand s,false)] := cw.1 prev List.mem_cons_self
      have wn : word next = [(T.L.strand s,false)] := cw.1 next (List.mem_cons_of_mem _ nextJ)
      obtain ⟨w₂,-,-⟩ := cw.2 (y₁,y₂,next,fr) List.mem_cons_self
      obtain ⟨v₁,v₂⟩ := vl (y₁,y₂,next,fr) List.mem_cons_self
      have hJc : J = next :: J.tail := hJ.trans (linkLegs_eq_cons_tail next rest)
      have tailJ : ∀ e ∈ J.tail, e ∈ J := fun e he => List.mem_of_mem_tail he
      have nextNot : next ∉ J.tail := (List.nodup_cons.mp (hJc ▸ Jnd)).1
      have stripAway : ∀ e ∈ J.tail, e ∉ (if fr then stripNode (T.strip s) prev y₁ y₂ next
          else stripNode (T.strip s) next y₁ y₂ prev).2.map Prod.fst := by
        intro e he hp
        have eJ := tailJ e he
        cases fr <;>
        · simp only [stripNode,Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
            or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          all_goals first
            | exact prevN eJ
            | exact y₁J eJ
            | exact nextNot he
            | exact y₂J eJ
      rw [show linkLegs prev ((y₁,y₂,next,fr) :: rest) = prev :: J from rfl,List.tail_cons,hJc]
      unfold regionValue
      rw [sumCol_cons_single T.alphabet.dim word next (T.L.strand s) wn]
      -- the ports of the rest of the chain are not the next leg
      have portsRest : ∀ p ∈ graftPorts rest input, p.1 = input ∨ p.1 ∈ F := fun p hp => by
        rw [hF]; exact graftPorts_fst input rest p hp
      have restPorts : ∀ v : ℕ, (graftPorts rest input).flatMap (portColour (Function.update c next [v])) =
          (graftPorts rest input).flatMap (portColour c) := by
        intro v
        refine List.flatMap_congr fun p hp => ?_
        have : p.1 ≠ next := by
          rcases portsRest p hp with h | h
          · rw [h]; exact inNext
          · intro e; rw [e] at h; exact FJ next h nextJ
        simp [portColour,Function.update_of_ne this]
      have each : ∀ i : Fin (T.alphabet.dim (T.L.strand s)),
          sumCol T.alphabet.dim word J.tail
            (fun c' => ((linkNodes (T.strip s) prev ((y₁,y₂,next,fr) :: rest) ++
              [decoderNode dec input (linkEnd prev ((y₁,y₂,next,fr) :: rest))]).map
                (vertexTensor T.alphabet ws word c')).prod) (Function.update c next [i.val]) =
            (if fr then wordBlock T.q (T.pass s) (word y₁) i.val x (c y₁) (c y₂)
              else wordBlock T.q (T.pass s) (word y₁) x i.val (c y₁) (c y₂)) *
              graftState T s word dec input rest ((graftPorts rest input).flatMap (portColour c)) i.val := by
        intro i
        have hi : i.val < T.q := (T.dim_strand s) ▸ i.isLt
        simp only [linkNodes,linkEnd,List.cons_append,List.map_cons,List.prod_cons]
        rw [sumCol_mul_left T.alphabet.dim word J.tail _ _
          (fun c' e l he => vertexTensor_update T.alphabet ws word c' _ e l (stripAway e he))]
        congr 1
        · cases fr
          · simp only [Bool.false_eq_true,↓reduceIte]
            exact T.vertexTensor_strip ws word (Function.update c next [i.val]) s next y₁ y₂ prev (word y₁)
              i.val x (c y₁) (c y₂) wn wp rfl w₂ (Function.update_self ..) (by rw [Function.update_of_ne pn]; exact cp)
              (Function.update_of_ne (Ne.symm ny₁) ..) (Function.update_of_ne (Ne.symm ny₂) ..)
              (valid_length v₁) (valid_length v₂)
          · simp only [↓reduceIte]
            exact T.vertexTensor_strip ws word (Function.update c next [i.val]) s prev y₁ y₂ next (word y₁)
              x i.val (c y₁) (c y₂) wp wn rfl w₂ (by rw [Function.update_of_ne pn]; exact cp) (Function.update_self ..)
              (Function.update_of_ne (Ne.symm ny₁) ..) (Function.update_of_ne (Ne.symm ny₂) ..)
              (valid_length v₁) (valid_length v₂)
        · have step := ih next i.val (Function.update c next [i.val]) Jnd inN ysRest cwRest
            (fun l hl => by
              have hy : l.1 ≠ next ∧ l.2.1 ≠ next :=
                ⟨fun h => (ysRest l hl).1 (h ▸ nextJ),fun h => (ysRest l hl).2 (h ▸ nextJ)⟩
              rw [Function.update_of_ne hy.1,Function.update_of_ne hy.2]
              exact vl l (List.mem_cons_of_mem _ hl))
            (Function.update_self ..) hi
          unfold regionValue at step
          first | rw [step,restPorts] | (rw [step]; dsimp only; rw [restPorts])
      simp only [each]
      -- the state of the chain, unfolded at its first strip
      have l₁ : (c y₁).length = (word y₁).length := valid_length v₁
      have l₂ : (c y₂).length = (word y₁).length := valid_length v₂
      set U := (graftPorts rest input).flatMap (portColour c) with hU
      have dS : T.alphabet.dim (T.L.strand s) = T.q := T.dim_strand s
      cases fr
      · have u : (graftPorts ((y₁,y₂,next,false) :: rest) input).flatMap (portColour c) =
            (c y₂).reverse ++ (U ++ c y₁) := by
          simp [graftPorts,portColour,hU]
        rw [u]
        simp only [graftState,Bool.false_eq_true,↓reduceIte]
        have l₂r : ((c y₂).reverse).length = (word y₁).length := by rw [List.length_reverse]; exact l₂
        have e1 : ((c y₂).reverse ++ (U ++ c y₁)).take (word y₁).length = (c y₂).reverse := by
          rw [← l₂r,List.take_left]
        have e2 : (((c y₂).reverse ++ (U ++ c y₁)).drop (word y₁).length).take
            (((c y₂).reverse ++ (U ++ c y₁)).length - 2 * (word y₁).length) = U := by
          rw [← l₂r,List.drop_left]
          simp only [List.length_append,List.length_reverse,l₁,l₂]
          rw [show (word y₁).length + (U.length + (word y₁).length) - 2 * (word y₁).length = U.length by omega,
            List.take_left]
        have e3 : ((c y₂).reverse ++ (U ++ c y₁)).drop (((c y₂).reverse ++ (U ++ c y₁)).length - (word y₁).length) =
            c y₁ := by
          rw [show ((c y₂).reverse ++ (U ++ c y₁)).length - (word y₁).length = ((c y₂).reverse ++ U).length by
            simp only [List.length_append,List.length_reverse,l₁,l₂]; omega]
          rw [← List.append_assoc,List.drop_left]
        rw [e1,e2,e3,List.reverse_reverse]
        refine Fintype.sum_equiv (finCongr dS) _ _ fun i => ?_
        simp [finCongr_apply,Fin.val_cast]
      · have u : (graftPorts ((y₁,y₂,next,true) :: rest) input).flatMap (portColour c) =
            c y₁ ++ (U ++ (c y₂).reverse) := by
          simp [graftPorts,portColour,hU]
        rw [u]
        simp only [graftState,↓reduceIte]
        have e1 : (c y₁ ++ (U ++ (c y₂).reverse)).take (word y₁).length = c y₁ := by
          rw [← l₁,List.take_left]
        have e2 : ((c y₁ ++ (U ++ (c y₂).reverse)).drop (word y₁).length).take
            ((c y₁ ++ (U ++ (c y₂).reverse)).length - 2 * (word y₁).length) = U := by
          rw [← l₁,List.drop_left]
          simp only [List.length_append,List.length_reverse,l₁,l₂]
          rw [show (word y₁).length + (U.length + (word y₁).length) - 2 * (word y₁).length = U.length by omega,
            List.take_left]
        have e3 : (c y₁ ++ (U ++ (c y₂).reverse)).drop ((c y₁ ++ (U ++ (c y₂).reverse)).length - (word y₁).length) =
            (c y₂).reverse := by
          rw [show (c y₁ ++ (U ++ (c y₂).reverse)).length - (word y₁).length = (c y₁ ++ U).length by
            simp only [List.length_append,List.length_reverse,l₁,l₂]; omega]
          rw [← List.append_assoc,List.drop_left]
        rw [e1,e2,e3,List.reverse_reverse]
        refine Fintype.sum_equiv (finCongr dS) _ _ fun i => ?_
        simp [finCongr_apply,Fin.val_cast]

/-- **Legs held at one colour**: summing distinct one-letter legs against the indicator that all of them read the
colour `i` evaluates the summand with the legs at `i`. -/
theorem sumCol_legs_delta {R : Type} [CommRing R] (dim : ℕ → ℕ) (word : ℕ → Word) (A i : ℕ) (hi : i < dim A) :
    ∀ (legs : List ℕ), legs.Nodup → (∀ e ∈ legs, word e = [(A,false)]) → ∀ (F : (ℕ → List ℕ) → R) (c : ℕ → List ℕ),
      sumCol dim word legs (fun c₁ => (if ∀ e ∈ legs, c₁ e = [i] then 1 else 0) * F c₁) c =
        F (fun e => if e ∈ legs then [i] else c e)
  | [], _, _, F, c => by
      simp only [sumCol,List.not_mem_nil,IsEmpty.forall_iff,implies_true,↓reduceIte,one_mul]
  | e :: legs, nd, words, F, c => by
      have eN : e ∉ legs := (List.nodup_cons.mp nd).1
      have ndL : legs.Nodup := (List.nodup_cons.mp nd).2
      rw [sumCol_cons_single dim word e A (words e List.mem_cons_self)]
      have split : ∀ c₁ : ℕ → List ℕ,
          (if ∀ e' ∈ e :: legs, c₁ e' = [i] then (1 : R) else 0) * F c₁ =
            (if c₁ e = [i] then 1 else 0) * ((if ∀ e' ∈ legs, c₁ e' = [i] then 1 else 0) * F c₁) := by
        intro c₁
        by_cases h₁ : c₁ e = [i] <;> by_cases h₂ : ∀ e' ∈ legs, c₁ e' = [i] <;> simp [h₁,h₂]
      simp only [split]
      have each : ∀ j : Fin (dim A),
          sumCol dim word legs (fun c₁ => (if c₁ e = [i] then (1 : R) else 0) *
            ((if ∀ e' ∈ legs, c₁ e' = [i] then 1 else 0) * F c₁)) (Function.update c e [j.val]) =
          (if j.val = i then 1 else 0) *
            F (fun e' => if e' ∈ e :: legs then [i] else c e') := by
        intro j
        rw [sumCol_mul_left dim word legs _ _ (fun c₁ e' l he' => by
          rw [Function.update_of_ne (fun h => eN (by rw [h]; exact he'))])]
        rw [sumCol_legs_delta dim word A i hi legs ndL (fun e' he' => words e' (List.mem_cons_of_mem _ he'))]
        simp only [Function.update_self,List.cons.injEq,and_true]
        by_cases hj : j.val = i
        · simp only [hj,↓reduceIte,one_mul]
          congr 1
          funext e'
          by_cases h₁ : e' ∈ legs
          · have : e' ∈ e :: legs := List.mem_cons_of_mem _ h₁
            simp [h₁,this]
          · by_cases h₂ : e' = e
            · subst h₂; simp
            · simp [h₁,h₂]
        · simp [hj]
      simp only [each]
      rw [Finset.sum_eq_single ⟨i,hi⟩ (fun j _ hj => by
        have : j.val ≠ i := fun h => hj (Fin.ext h)
        simp [this]) (by simp)]
      simp

/-- **A COPY node summed over its legs** (Section 14): its legs read one colour. -/
theorem sumCol_copy_legs {R : Type} [CommRing R] (dim : ℕ → ℕ) (word : ℕ → Word) (A : ℕ) :
    ∀ (legs : List ℕ), legs ≠ [] → legs.Nodup → (∀ e ∈ legs, word e = [(A,false)]) →
      ∀ (F : (ℕ → List ℕ) → R) (c : ℕ → List ℕ),
      sumCol dim word legs (fun c₁ => (if AllEqual (legs.flatMap c₁) then 1 else 0) * F c₁) c =
        ∑ i : Fin (dim A), F (fun e => if e ∈ legs then [i.val] else c e)
  | [], ne, _, _, _, _ => absurd rfl ne
  | e :: legs, _, nd, words, F, c => by
      have eN : e ∉ legs := (List.nodup_cons.mp nd).1
      have ndL : legs.Nodup := (List.nodup_cons.mp nd).2
      rw [sumCol_cons_single dim word e A (words e List.mem_cons_self)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have same : ∀ c₁ : ℕ → List ℕ, (∀ e' ∈ legs, Valid dim (word e') (c₁ e')) →
          (∀ e' ∉ legs, c₁ e' = Function.update c e [j.val] e') →
          (if AllEqual ((e :: legs).flatMap c₁) then (1 : R) else 0) * F c₁ =
            (if ∀ e' ∈ legs, c₁ e' = [j.val] then 1 else 0) * F c₁ := by
        intro c₁ valid outside
        have ce : c₁ e = [j.val] := by rw [outside e eN,Function.update_self]
        congr 1
        have iff : AllEqual ((e :: legs).flatMap c₁) ↔ ∀ e' ∈ legs, c₁ e' = [j.val] := by
          constructor
          · intro h e' he'
            obtain ⟨k,hk,-⟩ : ∃ k, c₁ e' = [k] ∧ k < dim A := by
              have v := valid e' he'
              rw [words e' (List.mem_cons_of_mem _ he')] at v
              obtain ⟨k,hk,hk'⟩ := singleton_valid_iff.mp v
              exact ⟨k,hk',hk⟩
            rw [hk]
            have := h k (List.mem_flatMap.mpr ⟨e',List.mem_cons_of_mem _ he',by simp [hk]⟩) j.val
              (List.mem_flatMap.mpr ⟨e,List.mem_cons_self,by simp [ce]⟩)
            rw [this]
          · intro h a ha b hb
            have toJ : ∀ x ∈ (e :: legs).flatMap c₁, x = j.val := by
              intro x hx
              obtain ⟨e₁,he₁,hx₁⟩ := List.mem_flatMap.mp hx
              rcases List.mem_cons.mp he₁ with h₀ | h₀
              · rw [h₀,ce] at hx₁; simpa using hx₁
              · rw [h e₁ h₀] at hx₁; simpa using hx₁
            rw [toJ a ha,toJ b hb]
        simp only [iff]
      rw [sumCol_congr dim word legs ndL _ _ _ same,
        sumCol_legs_delta dim word A j.val j.isLt legs ndL (fun e' he' => words e' (List.mem_cons_of_mem _ he'))]
      congr 1
      funext e'
      by_cases h₁ : e' ∈ legs
      · simp [h₁]
      · by_cases h₂ : e' = e
        · subst h₂; simp
        · simp [h₁,h₂]

/-- The nodes of a root tree in the drawing: the COPY node of its legs and its grafts. -/
def RootTree.nodes (T : ReplayTable K) (t : RootTree) : List MacroVertex :=
  copyNode T.L t.legs :: t.grafts.flatMap (GraftedDecoder.nodes T)

/-- The leg ribbons of the grafts after their roots. -/
def RootTree.tails (t : RootTree) : List ℕ := t.grafts.flatMap fun g => (linkLegs g.root g.links).tail

/-- The ribbons of a root tree summed inside it: its legs, then the leg ribbons of the chains. -/
def RootTree.inner (t : RootTree) : List ℕ := t.legs ++ t.tails

/-- The leg ribbons of all grafts of a root tree. -/
def RootTree.allLegs (t : RootTree) : List ℕ := t.grafts.flatMap fun g => linkLegs g.root g.links

/-- **A root tree is well placed in the drawing** (for Lemma 14.13): one graft on each leg in order, every graft of
the shore of the tree with its decoder in the table, its chain on the strand of the shore and its input on old
letters; the leg ribbons of the grafts distinct; the tree has a leg. -/
structure RootTree.Good (T : ReplayTable K) (t : RootTree) (word : ℕ → Word) : Prop where
  roots : t.grafts.map GraftedDecoder.root = t.legs
  shores : ∀ g ∈ t.grafts, g.shore = t.shore
  decoders : ∀ g ∈ t.grafts, g.decoder ∈ T.decoders t.shore
  chains : ∀ g ∈ t.grafts, ChainWords word T.oldLetters T.letterPath (T.L.strand t.shore) g.root g.links
  inputsOld : ∀ g ∈ t.grafts, ∀ a ∈ word g.input, a.1 ∈ T.oldLetters
  legsDistinct : t.allLegs.Nodup
  nonempty : t.grafts ≠ []

/-- **An old ribbon is not a leg**: a ribbon of old letters is not a ribbon of the strand. -/
theorem ReplayTable.old_ne_strand (T : ReplayTable K) {word : ℕ → Word} {e ℓ : ℕ} (s : Bool)
    (hold : ∀ a ∈ word e, a.1 ∈ T.oldLetters) (hℓ : word ℓ = [(T.L.strand s,false)]) : e ≠ ℓ := by
  rintro rfl
  have h := hold (T.L.strand s,false) (by rw [hℓ]; exact List.mem_singleton_self _)
  cases s
  · exact T.physicalLetters.1 (by simpa [PhysicalLabels.strand] using h)
  · exact T.physicalLetters.2.1 (by simpa [PhysicalLabels.strand] using h)

/-- The consecutive parts of a concatenation are its pieces. -/
theorem islandSplit_flatMap {α : Type} (f : α → List ℕ) :
    ∀ (xs : List α), islandSplit (xs.map fun x => (f x).length) (xs.flatMap f) = xs.map f
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons,List.flatMap_cons,islandSplit,List.take_left,List.drop_left,islandSplit_flatMap f xs]

/-- A product of node tensors does not read the ribbons that are ports of none of its nodes. -/
theorem indep_awayNodes (ws : WordProgram) (word : ℕ → Word) (vs : List MacroVertex) (S : List ℕ)
    (away : ∀ v ∈ vs, ∀ e ∈ S, e ∉ v.2.map Prod.fst) :
    Indep (fun c' => (vs.map (vertexTensor T.alphabet ws word c')).prod) S := by
  intro c e l he
  exact prod_update T.alphabet ws word vs c e l fun v hv => away v hv e he

/-- The ports of the nodes of a graft are its leg ribbons, the `Y` ribbons of its strips and its input. -/
theorem graftNode_ports (g : GraftedDecoder) :
    ∀ v ∈ GraftedDecoder.nodes T g, ∀ p ∈ v.2,
      p.1 = g.input ∨ p.1 ∈ linkLegs g.root g.links ∨ p.1 ∈ g.links.flatMap fun l => [l.1,l.2.1] := by
  intro v hv p hp
  unfold GraftedDecoder.nodes at hv
  rcases List.mem_append.mp hv with hv | hv
  · -- a strip of the chain
    have key : ∀ (links : List StripLink) (prev : ℕ), v ∈ linkNodes (T.strip g.shore) prev links →
        p ∈ v.2 → p.1 ∈ linkLegs prev links ∨ p.1 ∈ links.flatMap fun l => [l.1,l.2.1] := by
      intro links
      induction links with
      | nil => intro prev h; simp [linkNodes] at h
      | cons l rest ih =>
          obtain ⟨y₁,y₂,nx,fr⟩ := l
          intro prev h hp'
          simp only [linkNodes,List.mem_cons] at h
          rcases h with rfl | h
          · cases fr <;> simp [stripNode] at hp' <;> rcases hp' with rfl | rfl | rfl | rfl <;> simp [linkLegs,ReplayTable.head_mem_linkLegs]
          · rcases ih nx h hp' with h' | h'
            · exact Or.inl (by simp only [linkLegs]; exact List.mem_cons_of_mem _ h')
            · exact Or.inr (by simp only [List.flatMap_cons,List.mem_append]; exact Or.inr h')
    rcases key g.links g.root hv hp with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · simp only [List.mem_singleton] at hv
    subst hv
    simp only [decoderNode,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (ReplayTable.linkEnd_mem g.root g.links))

/-- In a list of blocks with distinct entries, a common entry lies in one block. -/
theorem block_eq_of_mem {α : Type} (B : α → List ℕ) :
    ∀ (gs : List α), (gs.flatMap B).Nodup → ∀ g ∈ gs, ∀ g' ∈ gs, ∀ e, e ∈ B g → e ∈ B g' → g = g'
  | [], _, g, hg, _, _, _, _, _ => absurd hg List.not_mem_nil
  | a :: gs, nd, g, hg, g', hg', e, he, he' => by
      simp only [List.flatMap_cons] at nd
      obtain ⟨-,ndRest,disj⟩ := List.nodup_append.mp nd
      rcases List.mem_cons.mp hg with h₁ | h₁ <;> rcases List.mem_cons.mp hg' with h₂ | h₂
      · rw [h₁,h₂]
      · rw [h₁] at he
        exact absurd rfl (disj e he e (List.mem_flatMap.mpr ⟨g',h₂,he'⟩))
      · rw [h₂] at he'
        exact absurd rfl (disj e he' e (List.mem_flatMap.mpr ⟨g,h₁,he⟩))
      · exact block_eq_of_mem B gs ndRest g h₁ g' h₂ e he he'

/-- A list zipped with an image of itself. -/
theorem map_zip_map_self {α β γ : Type} (F : α × β → γ) (f : α → β) :
    ∀ l : List α, (l.zip (l.map f)).map F = l.map fun a => F (a,f a)
  | [] => rfl
  | a :: l => by simp only [List.map_cons,List.zip_cons_cons,map_zip_map_self F f l]

/-- The legs of a root tree are the roots of its grafts, in order among the leg ribbons of the grafts. -/
theorem roots_sublist : ∀ (gs : List GraftedDecoder),
    (gs.map GraftedDecoder.root).Sublist (gs.flatMap fun g => linkLegs g.root g.links)
  | [] => List.Sublist.slnil
  | g :: gs => by
      simp only [List.map_cons,List.flatMap_cons]
      rw [linkLegs_eq_cons_tail g.root g.links]
      simp only [List.cons_append]
      exact List.Sublist.cons_cons _ ((roots_sublist gs).trans (List.sublist_append_right _ _))

/-- **No tail leg of a graft is a leg of the tree.** -/
theorem tail_notRoot {gs : List GraftedDecoder} (distinct : (gs.flatMap fun g => linkLegs g.root g.links).Nodup)
    {g : GraftedDecoder} (hg : g ∈ gs) {e : ℕ} (he : e ∈ (linkLegs g.root g.links).tail) :
    e ∉ gs.map GraftedDecoder.root := by
  intro hr
  obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hr
  have eq := block_eq_of_mem (fun g => linkLegs g.root g.links) gs distinct g hg g' hg' g'.root
    (List.mem_of_mem_tail he) (ReplayTable.head_mem_linkLegs g'.root g'.links)
  subst eq
  have nd : (linkLegs g.root g.links).Nodup := (List.nodup_flatMap.mp distinct).1 g hg
  rw [linkLegs_eq_cons_tail g.root g.links] at nd he
  exact (List.nodup_cons.mp nd).1 he

/-- The leg ribbons of the grafts carry the strand of the shore. -/
theorem RootTree.Good.legWord {t : RootTree} {word : ℕ → Word} (good : t.Good T word) {g : GraftedDecoder}
    (hg : g ∈ t.grafts) {e : ℕ} (he : e ∈ linkLegs g.root g.links) : word e = [(T.L.strand t.shore,false)] :=
  (good.chains g hg).1 e he

/-- The `Y` ribbons of the grafts carry old letters. -/
theorem RootTree.Good.y_old {t : RootTree} {word : ℕ → Word} (good : t.Good T word) {g : GraftedDecoder}
    (hg : g ∈ t.grafts) {l : StripLink} (hl : l ∈ g.links) :
    (∀ a ∈ word l.1, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ word l.2.1, a.1 ∈ T.oldLetters := by
  obtain ⟨w₂,old,-⟩ := (good.chains g hg).2 l hl
  exact ⟨old,by rw [w₂]; exact old⟩

/-- The colours read at the contour ports of a chain have the lengths of the words read there. -/
theorem graftPorts_lengths (dim : ℕ → ℕ) (word : ℕ → Word) (c : ℕ → List ℕ) (input : ℕ)
    (vin : Valid dim (word input) (c input)) :
    ∀ (links : List StripLink), (∀ l ∈ links, Valid dim (word l.1) (c l.1) ∧ Valid dim (word l.1) (c l.2.1)) →
      (∀ l ∈ links, word l.2.1 = word l.1) →
      ((graftPorts links input).flatMap (portColour c)).length = ((graftPorts links input).flatMap (portWord word)).length
  | [], _, _ => by
      simp [graftPorts,portColour,portWord,valid_length vin]
  | (y₁,y₂,nx,fr) :: rest, vl, same => by
      have ih := graftPorts_lengths dim word c input vin rest (fun l hl => vl l (List.mem_cons_of_mem _ hl))
        (fun l hl => same l (List.mem_cons_of_mem _ hl))
      obtain ⟨v₁,v₂⟩ := vl _ List.mem_cons_self
      have s₂ : word y₂ = word y₁ := same _ List.mem_cons_self
      cases fr <;> simp [graftPorts,portColour,portWord,ih,valid_length v₁,valid_length v₂,s₂,WordNode.dualWord]

/-- **The region of a root tree in the drawing is its island state** (Section 42): the COPY node and the grafts,
summed over the leg ribbons, read at the colours of the contour ports. -/
theorem RootTree.region_state {word : ℕ → Word} (t : RootTree) (good : t.Good T word) (ws : WordProgram)
    (c : ℕ → List ℕ)
    (valid : ∀ g ∈ t.grafts, ∀ l ∈ g.links, Valid T.alphabet.dim (word l.1) (c l.1) ∧
      Valid T.alphabet.dim (word l.1) (c l.2.1))
    (validIn : ∀ g ∈ t.grafts, Valid T.alphabet.dim (word g.input) (c g.input)) :
    regionValue T.alphabet ws word t.inner (t.nodes T) c = t.state T word (t.ports.flatMap (portColour c)) := by
  have good' := good
  obtain ⟨roots,shores,decs,chains,inputsOld,legsDistinct,ne⟩ := good
  set s := t.shore with hs
  -- an old ribbon of a graft is no leg ribbon of any graft
  have oldNotLeg : ∀ g ∈ t.grafts, ∀ g' ∈ t.grafts, ∀ e, (∀ a ∈ word e, a.1 ∈ T.oldLetters) →
      e ∉ linkLegs g'.root g'.links := fun g _ g' hg' e old he =>
    T.old_ne_strand s old (good'.legWord T hg' he) rfl
  -- the grafts of a sublist, summed over their tails, at legs of fixed colours
  have blocks : ∀ (gs : List GraftedDecoder), (∀ g ∈ gs, g ∈ t.grafts) →
      (gs.flatMap fun g => linkLegs g.root g.links).Nodup →
      ∀ c₁ : ℕ → List ℕ, (∀ g ∈ gs, ∃ x, x < T.q ∧ c₁ g.root = [x]) →
        (∀ g ∈ gs, ∀ l ∈ g.links, c₁ l.1 = c l.1 ∧ c₁ l.2.1 = c l.2.1) →
        (∀ g ∈ gs, c₁ g.input = c g.input) →
        sumCol T.alphabet.dim word (gs.flatMap fun g => (linkLegs g.root g.links).tail)
            (fun c' => ((gs.flatMap (GraftedDecoder.nodes T)).map (vertexTensor T.alphabet ws word c')).prod) c₁ =
          (gs.map fun g => graftState T s word g.decoder g.input g.links
            ((graftPorts g.links g.input).flatMap (portColour c)) ((c₁ g.root).headD 0)).prod := by
    intro gs
    induction gs with
    | nil => intro _ _ c₁ _ _ _; rfl
    | cons g gs ih =>
        intro sub nd c₁ cols same sameIn
        have gT := sub g List.mem_cons_self
        obtain ⟨x,hx,cx⟩ := cols g List.mem_cons_self
        simp only [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons] at nd ⊢
        obtain ⟨ndG,ndRest,disj⟩ := List.nodup_append.mp nd
        have away : ∀ e ∈ gs.flatMap (fun g => (linkLegs g.root g.links).tail), e ∉ (linkLegs g.root g.links).tail := by
          intro e he he'
          obtain ⟨g',hg',he⟩ := List.mem_flatMap.mp he
          exact disj e (List.mem_of_mem_tail he') e
            (List.mem_flatMap.mpr ⟨g',hg',List.mem_of_mem_tail he⟩) rfl
        -- a port of a node of a graft is its input, one of its legs or one of its `Y` ribbons
        have portOld : ∀ g₀ ∈ t.grafts, ∀ v ∈ GraftedDecoder.nodes T g₀, ∀ p ∈ v.2,
            p.1 ∈ linkLegs g₀.root g₀.links ∨ ∀ a ∈ word p.1, a.1 ∈ T.oldLetters := by
          intro g₀ hg₀ v hv p hp
          rcases graftNode_ports T g₀ v hv p hp with h | h | h
          · exact Or.inr (by rw [h]; exact inputsOld g₀ hg₀)
          · exact Or.inl h
          · obtain ⟨l,hl,hp'⟩ := List.mem_flatMap.mp h
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp'
            rcases hp' with h' | h'
            · exact Or.inr (by rw [h']; exact (good'.y_old T hg₀ hl).1)
            · exact Or.inr (by rw [h']; exact (good'.y_old T hg₀ hl).2)
        have indepG : Indep (fun c' => ((GraftedDecoder.nodes T g).map (vertexTensor T.alphabet ws word c')).prod)
            (gs.flatMap fun g => (linkLegs g.root g.links).tail) := by
          refine indep_awayNodes T ws word _ _ fun v hv e he hp => ?_
          obtain ⟨p,hp₁,rfl⟩ := List.mem_map.mp hp
          obtain ⟨g',hg',he⟩ := List.mem_flatMap.mp he
          rcases portOld g gT v hv p hp₁ with h | h
          · exact disj p.1 h p.1 (List.mem_flatMap.mpr ⟨g',hg',List.mem_of_mem_tail he⟩) rfl
          · exact oldNotLeg g gT g' (sub g' (List.mem_cons_of_mem _ hg')) p.1 h (List.mem_of_mem_tail he)
        have indepRest : Indep (fun c' => ((gs.flatMap (GraftedDecoder.nodes T)).map
            (vertexTensor T.alphabet ws word c')).prod) (linkLegs g.root g.links).tail := by
          refine indep_awayNodes T ws word _ _ fun v hv e he hp => ?_
          obtain ⟨p,hp₁,rfl⟩ := List.mem_map.mp hp
          obtain ⟨g',hg',hv₁⟩ := List.mem_flatMap.mp hv
          rcases portOld g' (sub g' (List.mem_cons_of_mem _ hg')) v hv₁ p hp₁ with h | h
          · exact disj p.1 (List.mem_of_mem_tail he) p.1 (List.mem_flatMap.mpr ⟨g',hg',h⟩) rfl
          · exact oldNotLeg g' (sub g' (List.mem_cons_of_mem _ hg')) g gT p.1 h (List.mem_of_mem_tail he)
        rw [sumCol_mul_split T.alphabet.dim word _ _ _ _ indepG indepRest (fun e he he' => away e he' he)]
        congr 1
        · -- the graft `g`
          have region := graftRegion_state T s ws word g.decoder g.input (decs g gT) g.links g.root x c₁
            ndG (oldNotLeg g gT g gT g.input (inputsOld g gT))
            (fun l hl => ⟨oldNotLeg g gT g gT l.1 (good'.y_old T gT hl).1,oldNotLeg g gT g gT l.2.1 (good'.y_old T gT hl).2⟩)
            (chains g gT)
            (fun l hl => by
              rw [(same g List.mem_cons_self l hl).1,(same g List.mem_cons_self l hl).2]
              exact valid g gT l hl) cx hx
          unfold regionValue at region
          unfold GraftedDecoder.nodes
          rw [shores g gT]
          rw [region,cx]
          simp only [List.headD_cons]
          congr 1
          refine List.flatMap_congr fun p hp => ?_
          rcases graftPorts_fst g.input g.links p hp with h | h
          · simp [portColour,h,sameIn g List.mem_cons_self]
          · obtain ⟨l,hl,hlp⟩ := List.mem_flatMap.mp h
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hlp
            rcases hlp with h' | h' <;> simp [portColour,h',(same g List.mem_cons_self l hl).1,
              (same g List.mem_cons_self l hl).2]
        · exact ih (fun g' hg' => sub g' (List.mem_cons_of_mem _ hg')) ndRest c₁
            (fun g' hg' => cols g' (List.mem_cons_of_mem _ hg'))
            (fun g' hg' => same g' (List.mem_cons_of_mem _ hg'))
            (fun g' hg' => sameIn g' (List.mem_cons_of_mem _ hg'))
  -- the legs: roots of the grafts, one-letter strand ribbons, distinct from everything else of the tree
  have legsEq : t.legs = t.grafts.map GraftedDecoder.root := roots.symm
  have rootMem : ∀ g ∈ t.grafts, g.root ∈ t.legs := fun g hg => by rw [legsEq]; exact List.mem_map_of_mem hg
  have legWord : ∀ e ∈ t.legs, word e = [(T.L.strand s,false)] := by
    intro e he
    rw [legsEq] at he
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
    have := (chains g hg).1 g.root (ReplayTable.head_mem_linkLegs g.root g.links)
    rw [this]
  have legsNd : t.legs.Nodup := by
    rw [legsEq]; exact legsDistinct.sublist (roots_sublist t.grafts)
  have legsNe : t.legs ≠ [] := by rw [legsEq]; simpa using ne
  unfold regionValue RootTree.inner RootTree.nodes
  rw [sumCol_append]
  have summand : ∀ c₁ : ℕ → List ℕ, (∀ e ∈ t.legs, Valid T.alphabet.dim (word e) (c₁ e)) →
      (∀ e ∉ t.legs, c₁ e = c e) →
      sumCol T.alphabet.dim word t.tails (fun c' => ((copyNode T.L t.legs :: t.grafts.flatMap
          (GraftedDecoder.nodes T)).map (vertexTensor T.alphabet ws word c')).prod) c₁ =
        (if AllEqual (t.legs.flatMap c₁) then 1 else 0) *
          (t.grafts.map fun g => graftState T s word g.decoder g.input g.links
            ((graftPorts g.links g.input).flatMap (portColour c)) ((c₁ g.root).headD 0)).prod := by
    intro c₁ vleg outside
    simp only [List.map_cons,List.prod_cons]
    rw [sumCol_mul_left T.alphabet.dim word t.tails _ _ (fun c' e l he => by
      refine vertexTensor_update T.alphabet ws word c' _ e l fun hp => ?_
      simp only [copyNode,List.map_map,Function.comp_def,List.map_id'] at hp
      obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp he
      exact tail_notRoot legsDistinct hg he (legsEq ▸ hp))]
    congr 1
    · simp only [vertexTensor,copyNode]
      rw [flatMap_portColour_false c₁ t.legs]
      exact T.physical.copy _ _
    · refine blocks t.grafts (fun g hg => hg) legsDistinct c₁ (fun g hg => ?_) (fun g hg l hl => ?_) (fun g hg => ?_)
      · have v := vleg g.root (rootMem g hg)
        rw [legWord g.root (rootMem g hg)] at v
        obtain ⟨k,hk,hk'⟩ := singleton_valid_iff.mp v
        exact ⟨k,(T.dim_strand s) ▸ hk,hk'⟩
      · exact ⟨outside _ (fun h => T.old_ne_strand s (good'.y_old T hg hl).1 (legWord _ h) rfl),
          outside _ (fun h => T.old_ne_strand s (good'.y_old T hg hl).2 (legWord _ h) rfl)⟩
      · exact outside _ (fun h => T.old_ne_strand s (inputsOld g hg) (legWord _ h) rfl)
  rw [sumCol_congr T.alphabet.dim word t.legs legsNd _ _ c summand]
  rw [sumCol_copy_legs T.alphabet.dim word (T.L.strand s) t.legs legsNe legsNd legWord]
  unfold RootTree.state
  have dS : T.alphabet.dim (T.L.strand s) = T.q := T.dim_strand s
  refine Fintype.sum_equiv (finCongr dS) _ _ fun i => ?_
  simp only [finCongr_apply,Fin.val_cast]
  -- the contour list splits into the contour lists of the grafts
  have ports : t.ports.flatMap (portColour c) =
      t.grafts.flatMap fun g => (graftPorts g.links g.input).flatMap (portColour c) := by
    simp [RootTree.ports,List.flatMap_assoc]
  have lens : (t.grafts.map fun g => ((graftPorts g.links g.input).flatMap (SymPlGH.Record.Direct.portWord word)).length) =
      t.grafts.map fun g => ((graftPorts g.links g.input).flatMap (portColour c)).length := by
    refine List.map_congr_left fun g hg => ?_
    exact (graftPorts_lengths T.alphabet.dim word c g.input (validIn g hg) g.links (fun l hl => valid g hg l hl)
      (fun l hl => ((chains g hg).2 l hl).1)).symm
  rw [ports,lens,islandSplit_flatMap,map_zip_map_self]
  congr 1
  refine List.map_congr_left fun g hg => ?_
  simp only [rootMem g hg,↓reduceIte,List.headD_cons]
  rfl

/-- **The equality candidate of every island exists in the bank** (for Lemma 14.13): for the island
state of every pure closed root tree of the shore `s` on old ribbons, read on its contour word, the individual range
lies in the current of a vacuum of the bank of the shore `s`. -/
def ReplayTable.IslandCandidates (T : ReplayTable K) (X : T.FoldedExtraction) (s : Bool) (I : T.IslandCompletion X s) :
    Prop :=
  ∀ (word : ℕ → Word) (t : RootTree), t.shore = s → t.Good T word →
    ∃ ω ∈ T.vacua s, IslandRangeConj T X s I.chart ω (t.portWord word) (t.state T word)

end Region

end SymPlGH.Record.Direct
