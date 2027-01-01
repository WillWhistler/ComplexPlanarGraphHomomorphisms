module

public import SymPlGH.Even.Direct.IslandTransparent
public import SymPlGH.Even.Direct.RetireTree

/-!
# The Gram matrix of the reader of an island state, by the tree

Lemma 14.22 (one range test for all candidates, bounded messages). The range test of
the island state `ψ` of a root tree uses the Gram matrix `G = F F^*` of its reader `F((z, x), u) = (h^W_(z x) ψ)(u)` on
the contour word `W`. It is computed bottom-up on the tree. For a state `f_i` with a parent colour `i` on an interval
`U` of the contour, the array `D((i, z, x), u) = (h^U_(z x) f_i)(u)` (`ReplayTable.gramArray`) has the Gram matrix
`G_f = D D^*` on `q^3` coordinates (`gramOn`), and:

* at a COPY branch on consecutive intervals the state is a product, and the Gram matrix of the product is the contraction
  `Σ_(j, j') G_f((i, j, x), (i', j', x')) G_g((i, z, j), (i', z', j'))` (`ReplayTable.gramOn_append`);
* a strip on the word `Y` wraps the interval as `Y U Y^v`, and the Gram matrix of the wrapped state is
  `Σ_(b, c) C_(b c) G_f C_(b c)^*` with the coefficients `C_(b c)` of the strip (`ReplayTable.gramOn_strip`);
* the empty product has the Gram matrix `[z = x][z' = x']`, and the counit sums the root colour.

So the Gram matrix computed on the tree (`RootTree.gram`) is the Gram matrix of the reader of the island state
(`RootTree.gram_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Gram

variable {K : Type} [Field K] [StarRing K]

/-- The Gram matrix of an array over the assignments of a word. -/
def gramOn (dim : ℕ → ℕ) (U : Word) {ι : Type} (D : ι → List ℕ → K) : Matrix ι ι K :=
  fun r r' => sumOver dim U (fun u => D r u * star (D r' u))

/-- The contraction of the Gram matrices of two consecutive intervals at a COPY branch (for Lemma 13.9). -/
def gramCopy {q : ℕ} (G₁ G₂ : Matrix (Fin q × Fin q × Fin q) (Fin q × Fin q × Fin q) K) :
    Matrix (Fin q × Fin q × Fin q) (Fin q × Fin q × Fin q) K :=
  fun r r' => ∑ j : Fin q, ∑ j' : Fin q, G₁ (r.1,j,r.2.2) (r'.1,j',r'.2.2) * G₂ (r.1,r.2.1,j) (r'.1,r'.2.1,j')

variable (T : ReplayTable K)

/-- **The array of a state with a parent colour** (for Lemma 14.13):
`D((i, z, x), u) = (h^U_(z x) f_i)(u)` for the passage of
the strand of the shore `s`, the parent colour `i`, the output colour `z` and the input colour `x`. -/
def ReplayTable.gramArray (s : Bool) (U : Word) (Φ : List ℕ → ℕ → K) (r : Fin T.q × Fin T.q × Fin T.q)
    (u : List ℕ) : K :=
  sumOver T.old.dim U (fun u' => wordBlock T.q (T.pass s) U r.2.1.val r.2.2.val u u' * Φ u' r.1.val)

/-- **The coefficients of a strip** (for Lemma 14.13): `C_(b c)((i, z, x), (j, k, l)) =
Σ_(p, r) h^Y_(l x)(b, p) h^(Y^v)_(z k)(c, r) h^Y_(j i)(p, r^rev)` on the outer coordinates `b` of `Y` and `c` of
`Y^v`. -/
def ReplayTable.stripCoeff (s : Bool) (Y : Word) (b c : List ℕ) (r r₀ : Fin T.q × Fin T.q × Fin T.q) : K :=
  sumOver T.old.dim Y (fun p => sumOver T.old.dim (WordNode.dualWord Y) (fun c' =>
    wordBlock T.q (T.pass s) Y r₀.2.2.val r.2.2.val b p *
      wordBlock T.q (T.pass s) (WordNode.dualWord Y) r.2.1.val r₀.2.1.val c c' *
        wordBlock T.q (T.pass s) Y r₀.1.val r.1.val p c'.reverse))

/-- **The Gram matrix of a state wrapped by a strip** (for Lemma 14.13): `Σ_(b, c) C_(b c) G C_(b c)^*`. -/
def ReplayTable.stripGram (s : Bool) (Y : Word) (G : Matrix (Fin T.q × Fin T.q × Fin T.q) (Fin T.q × Fin T.q × Fin T.q) K) :
    Matrix (Fin T.q × Fin T.q × Fin T.q) (Fin T.q × Fin T.q × Fin T.q) K :=
  fun r r' => sumOver T.old.dim Y (fun b => sumOver T.old.dim (WordNode.dualWord Y) (fun c =>
    ∑ r₀ : Fin T.q × Fin T.q × Fin T.q, ∑ r₀' : Fin T.q × Fin T.q × Fin T.q,
      T.stripCoeff s Y b c r r₀ * star (T.stripCoeff s Y b c r' r₀') * G r₀ r₀'))

variable {T}

/-- The Gram array is unchanged when `Φ` is replaced by `Φ'` agreeing with it at every valid
    assignment of `U` and every index below `q`. -/
theorem ReplayTable.gramArray_congr {s : Bool} {U : Word} {Φ Φ' : List ℕ → ℕ → K}
    (same : ∀ u, Valid T.old.dim U u → ∀ i, i < T.q → Φ u i = Φ' u i) (r : Fin T.q × Fin T.q × Fin T.q) (u : List ℕ) :
    T.gramArray s U Φ r u = T.gramArray s U Φ' r u :=
  sumOver_congr T.old.dim U fun u' vu' => by rw [same u' vu' r.1.val r.1.isLt]

/-- **The array of a product state on consecutive intervals** (Lemma 14.22, a COPY branch): the passage through `U V`
chains the two arrays at an intermediate colour. -/
theorem ReplayTable.gramArray_append {s : Bool} {U V : Word} (Φ₁ Φ₂ : List ℕ → ℕ → K)
    (r : Fin T.q × Fin T.q × Fin T.q) (u v : List ℕ) (vu : Valid T.old.dim U u) :
    T.gramArray s (U ++ V) (fun w i => Φ₁ (w.take U.length) i * Φ₂ (w.drop U.length) i) r (u ++ v) =
      ∑ j : Fin T.q, T.gramArray s U Φ₁ (r.1,j,r.2.2) u * T.gramArray s V Φ₂ (r.1,r.2.1,j) v := by
  have point : ∀ u', Valid T.old.dim U u' → ∀ v', Valid T.old.dim V v' →
      wordBlock T.q (T.pass s) (U ++ V) r.2.1.val r.2.2.val (u ++ v) (u' ++ v') *
          (Φ₁ ((u' ++ v').take U.length) r.1.val * Φ₂ ((u' ++ v').drop U.length) r.1.val) =
        ∑ j : Fin T.q, (wordBlock T.q (T.pass s) U j.val r.2.2.val u u' * Φ₁ u' r.1.val) *
          (wordBlock T.q (T.pass s) V r.2.1.val j.val v v' * Φ₂ v' r.1.val) := by
    intro u' vu' v' _
    have lu' := valid_length vu'
    rw [List.take_left' lu',List.drop_left' lu',
      wordBlock_append T.q (T.pass s) V r.2.1.val v v' U r.2.2.val u u' r.2.2.isLt (valid_length vu) lu',
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold ReplayTable.gramArray
  rw [sumOver_append_words]
  refine (sumOver_congr T.old.dim U fun u' vu' => sumOver_congr T.old.dim V fun v' vv' => point u' vu' v' vv').trans ?_
  simp only [sumOver_finset_sum]
  exact Finset.sum_congr rfl fun j _ => sumOver_sep2 U V _ _

/-- **The Gram matrix at a COPY branch** (Lemma 14.22): the contraction of the Gram matrices of the two intervals. -/
theorem ReplayTable.gramOn_append {s : Bool} {U V : Word} (Φ₁ Φ₂ : List ℕ → ℕ → K) :
    gramOn T.old.dim (U ++ V) (T.gramArray s (U ++ V) (fun w i => Φ₁ (w.take U.length) i * Φ₂ (w.drop U.length) i)) =
      gramCopy (gramOn T.old.dim U (T.gramArray s U Φ₁)) (gramOn T.old.dim V (T.gramArray s V Φ₂)) := by
  funext r r'
  unfold gramOn gramCopy
  rw [sumOver_append_words]
  refine (sumOver_congr T.old.dim U fun u vu => sumOver_congr T.old.dim V fun v _ => by
    rw [T.gramArray_append Φ₁ Φ₂ r u v vu,T.gramArray_append Φ₁ Φ₂ r' u v vu]).trans ?_
  simp only [star_sum,Finset.sum_mul_sum,sumOver_finset_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [← sumOver_sep2]
  exact sumOver_congr T.old.dim U fun u _ => sumOver_congr T.old.dim V fun v _ => by rw [star_mul']; ring

/-- The Gram matrix of the empty state on the empty word. -/
theorem ReplayTable.gramOn_nil (s : Bool) :
    gramOn T.old.dim [] (T.gramArray s [] (fun _ _ => (1 : K))) =
      fun r r' => (if r.2.1 = r.2.2 then 1 else 0) * (if r'.2.1 = r'.2.2 then 1 else 0) := by
  funext r r'
  have e : ∀ r₁ : Fin T.q × Fin T.q × Fin T.q, T.gramArray s [] (fun _ _ => (1 : K)) r₁ [] =
      if r₁.2.1 = r₁.2.2 then 1 else 0 := by
    intro r₁
    show wordBlock T.q (T.pass s) [] r₁.2.1.val r₁.2.2.val [] [] * 1 = _
    simp only [wordBlock,mul_one]
    by_cases h : r₁.2.1 = r₁.2.2
    · rw [ite_eq_left h,ite_eq_left (congrArg Fin.val h)]
    · rw [ite_eq_right h,ite_eq_right (fun h' => h (Fin.ext h'))]
  show T.gramArray s [] (fun _ _ => (1 : K)) r [] * star (T.gramArray s [] (fun _ _ => (1 : K)) r' []) = _
  rw [e r,e r']
  by_cases h : r'.2.1 = r'.2.2
  · rw [ite_eq_left h,star_one]
  · rw [ite_eq_right h,star_zero]


omit [StarRing K] in
/-- A sum over three colours, read in the reversed order. -/
theorem sum_triple_rev {q : ℕ} (g : Fin q × Fin q × Fin q → K) :
    ∑ r₀ : Fin q × Fin q × Fin q, g r₀ = ∑ l : Fin q, ∑ j : Fin q, ∑ k : Fin q, g (j,k,l) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  calc
    _ = ∑ j : Fin q, ∑ l : Fin q, ∑ k : Fin q, g (j,k,l) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- **The array of a state wrapped by a strip** (Lemma 14.22): the passage of the contour word `Y U Y^v` in its three
parts, with the strip between the parent colour and the colour of the state inside, is the array of the state inside
moved by the coefficients of the strip. -/
theorem ReplayTable.gramArray_strip {s : Bool} {Y U : Word} (Φ : List ℕ → ℕ → K) (r : Fin T.q × Fin T.q × Fin T.q)
    (b u c : List ℕ) (vb : Valid T.old.dim Y b) (vu : Valid T.old.dim U u) :
    T.gramArray s (Y ++ (U ++ WordNode.dualWord Y)) (T.stripLeg s Y Φ) r (b ++ (u ++ c)) =
      ∑ r₀ : Fin T.q × Fin T.q × Fin T.q, T.stripCoeff s Y b c r r₀ * T.gramArray s U Φ r₀ u := by
  have lenD : (WordNode.dualWord Y).length = Y.length := by simp [WordNode.dualWord]
  have lb := valid_length vb
  have point : ∀ p, Valid T.old.dim Y p → ∀ u', Valid T.old.dim U u' → ∀ c',
      Valid T.old.dim (WordNode.dualWord Y) c' →
      wordBlock T.q (T.pass s) (Y ++ (U ++ WordNode.dualWord Y)) r.2.1.val r.2.2.val (b ++ (u ++ c)) (p ++ (u' ++ c')) *
          T.stripLeg s Y Φ (p ++ (u' ++ c')) r.1.val =
        ∑ l : Fin T.q, ∑ j : Fin T.q, ∑ k : Fin T.q,
          (wordBlock T.q (T.pass s) Y l.val r.2.2.val b p *
            wordBlock T.q (T.pass s) (WordNode.dualWord Y) r.2.1.val k.val c c' *
              wordBlock T.q (T.pass s) Y j.val r.1.val p c'.reverse) *
          (wordBlock T.q (T.pass s) U k.val l.val u u' * Φ u' j.val) := by
    intro p vp u' vu' c' vc'
    have lp := valid_length vp
    have lc' : c'.length = Y.length := (valid_length vc').trans lenD
    obtain ⟨e₁,e₂,e₃⟩ := strip_parts p u' c' lp lc'
    simp only [ReplayTable.stripLeg,e₁,e₂,e₃]
    rw [wordBlock_append T.q (T.pass s) (U ++ WordNode.dualWord Y) r.2.1.val (u ++ c) (u' ++ c') Y r.2.2.val b p
      r.2.2.isLt lb lp,Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [wordBlock_append T.q (T.pass s) (WordNode.dualWord Y) r.2.1.val c c' U l.val u u' l.isLt (valid_length vu)
      (valid_length vu')]
    simp only [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  unfold ReplayTable.gramArray
  simp only [sumOver_append_words]
  refine (sumOver_congr T.old.dim Y fun p vp => sumOver_congr T.old.dim U fun u' vu' =>
    sumOver_congr T.old.dim (WordNode.dualWord Y) fun c' vc' => point p vp u' vu' c' vc').trans ?_
  rw [sumOver3_sep (dim := T.old.dim) Y U (WordNode.dualWord Y)
    (fun (l j k : Fin T.q) (p c' : List ℕ) => wordBlock T.q (T.pass s) Y l.val r.2.2.val b p *
      wordBlock T.q (T.pass s) (WordNode.dualWord Y) r.2.1.val k.val c c' *
        wordBlock T.q (T.pass s) Y j.val r.1.val p c'.reverse)
    (fun (l j k : Fin T.q) (u' : List ℕ) => wordBlock T.q (T.pass s) U k.val l.val u u' * Φ u' j.val),sum_triple_rev]
  rfl

/-- **The Gram matrix of a state wrapped by a strip** (Lemma 14.22): `Σ_(b, c) C_(b c) G C_(b c)^*`
for the Gram matrix `G`
of the state inside. -/
theorem ReplayTable.gramOn_strip {s : Bool} {Y U : Word} (Φ : List ℕ → ℕ → K) :
    gramOn T.old.dim (Y ++ (U ++ WordNode.dualWord Y))
        (T.gramArray s (Y ++ (U ++ WordNode.dualWord Y)) (T.stripLeg s Y Φ)) =
      T.stripGram s Y (gramOn T.old.dim U (T.gramArray s U Φ)) := by
  funext r r'
  unfold gramOn ReplayTable.stripGram
  simp only [sumOver_append_words]
  refine (sumOver_congr T.old.dim Y fun b vb => sumOver_congr T.old.dim U fun u vu =>
    sumOver_congr T.old.dim (WordNode.dualWord Y) fun c _ => by
      rw [T.gramArray_strip Φ r b u c vb vu,T.gramArray_strip Φ r' b u c vb vu]).trans ?_
  refine sumOver_congr T.old.dim Y fun b _ => ?_
  rw [sumOver_comm]
  refine sumOver_congr T.old.dim _ fun c _ => ?_
  simp only [star_sum,Finset.sum_mul_sum,sumOver_finset_sum]
  refine Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun r₀' _ => ?_
  rw [← sumOver_mul_left]
  exact sumOver_congr T.old.dim U fun u _ => by rw [star_mul']; ring

end Gram


section Tree

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The Gram matrix of a chain of strips ending at a decoder** (Lemma 14.22): the Gram matrix of the decoder on its
input word, wrapped by the strips of the chain from the decoder outwards. -/
def ReplayTable.chainGram (s : Bool) (word : ℕ → Word) (dec input : ℕ) :
    List StripLink → Matrix (Fin T.q × Fin T.q × Fin T.q) (Fin T.q × Fin T.q × Fin T.q) K
  | [] => gramOn T.old.dim (word input) (T.gramArray s (word input)
      (fun u i => T.old.coupon dec [] (word input ++ [(T.L.strand s,false)]) (u ++ [i]) []))
  | l :: rest => T.stripGram s (TreeAddrs.stripPart word l) (ReplayTable.chainGram s word dec input rest)

/-- **The Gram matrix of the grafts of a root tree** (Lemma 14.22): the COPY contraction of the Gram matrices of their
chains, in contour order, from the empty product. -/
def ReplayTable.graftsGram (s : Bool) (word : ℕ → Word) :
    List GraftedDecoder → Matrix (Fin T.q × Fin T.q × Fin T.q) (Fin T.q × Fin T.q × Fin T.q) K
  | [] => fun r r' => (if r.2.1 = r.2.2 then 1 else 0) * (if r'.2.1 = r'.2.2 then 1 else 0)
  | g :: gs => gramCopy (T.chainGram s word g.decoder g.input g.links) (ReplayTable.graftsGram s word gs)

/-- **The Gram matrix of the reader of the island state of a root tree, computed on the tree** (Lemma 14.22): the counit
of the COPY node sums the root colour. -/
def RootTree.gram (t : RootTree) (word : ℕ → Word) : Matrix (Fin T.q × Fin T.q) (Fin T.q × Fin T.q) K :=
  fun r r' => ∑ i : Fin T.q, ∑ i' : Fin T.q, T.graftsGram t.shore word t.grafts (i,r.1,r.2) (i',r'.1,r'.2)

variable {T}

/-- The chain Gram of links with old words, in closed form. -/
theorem ReplayTable.chainGram_eq {s : Bool} {word : ℕ → Word} {dec input : ℕ} :
    ∀ links : List StripLink, (∀ l ∈ links, word l.2.1 = word l.1 ∧ ∀ a ∈ word l.1, a.1 ∈ T.oldLetters) →
      T.chainGram s word dec input links =
        gramOn T.old.dim (graftWord word links input)
          (T.gramArray s (graftWord word links input) (graftState T s word dec input links))
  | [], _ => by
      have e : graftWord word [] input = word input := by simp [graftWord,graftPorts,portWord]
      rw [e]
      rfl
  | l :: rest, hl => by
      have ih := ReplayTable.chainGram_eq (s := s) (dec := dec) (input := input) rest
        fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')
      obtain ⟨same,oldY⟩ := hl l List.mem_cons_self
      rw [graftWord_cons word l rest input same]
      have harr : T.gramArray s (TreeAddrs.stripPart word l ++
          (graftWord word rest input ++ WordNode.dualWord (TreeAddrs.stripPart word l)))
            (graftState T s word dec input (l :: rest)) =
          T.gramArray s (TreeAddrs.stripPart word l ++
            (graftWord word rest input ++ WordNode.dualWord (TreeAddrs.stripPart word l)))
            (T.stripLeg s (TreeAddrs.stripPart word l) (graftState T s word dec input rest)) :=
        funext fun r => funext fun u => ReplayTable.gramArray_congr
          (fun u' vu' i hi => (T.graftState_cons l rest oldY u' vu' i hi).symm) r u
      rw [harr,T.gramOn_strip,← ih]
      rfl

/-- The graft Gram of grafts with old words, in closed form. -/
theorem ReplayTable.graftsGram_eq {s : Bool} {word : ℕ → Word} :
    ∀ gs : List GraftedDecoder, (∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1 ∧ ∀ a ∈ word l.1, a.1 ∈ T.oldLetters) →
      T.graftsGram s word gs = gramOn T.old.dim (graftsWord word gs) (T.gramArray s (graftsWord word gs)
        (fun u x => ((gs.zip (islandSplit (gs.map fun g => (graftWord word g.links g.input).length) u)).map fun p =>
          graftState T s word p.1.decoder p.1.input p.1.links p.2 x).prod))
  | [], _ => (T.gramOn_nil s).symm
  | g :: gs, hl => by
      have hstate : (fun u x => (((g :: gs).zip (islandSplit ((g :: gs).map fun g =>
            (graftWord word g.links g.input).length) u)).map fun p =>
              graftState T s word p.1.decoder p.1.input p.1.links p.2 x).prod) =
          (fun w i => graftState T s word g.decoder g.input g.links (w.take (graftWord word g.links g.input).length) i *
            (fun u x => ((gs.zip (islandSplit (gs.map fun g => (graftWord word g.links g.input).length) u)).map fun p =>
              graftState T s word p.1.decoder p.1.input p.1.links p.2 x).prod)
                (w.drop (graftWord word g.links g.input).length) i) := by
        funext w i
        simp only [List.map_cons,islandSplit,List.zip_cons_cons,List.prod_cons]
      have hword : graftsWord word (g :: gs) = graftWord word g.links g.input ++ graftsWord word gs := rfl
      rw [hword,hstate,T.gramOn_append (s := s) (graftState T s word g.decoder g.input g.links)
        (fun u x => ((gs.zip (islandSplit (gs.map fun g => (graftWord word g.links g.input).length) u)).map fun p =>
          graftState T s word p.1.decoder p.1.input p.1.links p.2 x).prod),
        ← ReplayTable.chainGram_eq (s := s) g.links (hl g List.mem_cons_self),
        ← ReplayTable.graftsGram_eq (s := s) gs fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')]
      rfl

/-- **The Gram matrix computed on the tree is the Gram matrix of the reader of the island state** (Lemma 14.22): at the
strand colours `(z, x)` and `(z', x')`, the sum over the assignments `y` of the contour word of
`(h^W_(z x) ψ)(y) conj (h^W_(z' x') ψ)(y)`. -/
theorem RootTree.gram_eq {t : RootTree} {word : ℕ → Word} (good : t.Good T word) :
    t.gram T word = fun r r' => sumOver T.old.dim (t.portWord word) (fun y =>
      sumOver T.old.dim (t.portWord word) (fun u =>
          wordBlock T.q (T.pass t.shore) (t.portWord word) r.1.val r.2.val y u * t.state T word u) *
        star (sumOver T.old.dim (t.portWord word) (fun u =>
          wordBlock T.q (T.pass t.shore) (t.portWord word) r'.1.val r'.2.val y u * t.state T word u))) := by
  funext r r'
  have chains : ∀ g ∈ t.grafts, ∀ l ∈ g.links, word l.2.1 = word l.1 ∧ ∀ a ∈ word l.1, a.1 ∈ T.oldLetters :=
    fun g hg l hl => ⟨((good.chains g hg).2 l hl).1,((good.chains g hg).2 l hl).2.1⟩
  have hG := ReplayTable.graftsGram_eq (s := t.shore) t.grafts chains
  set P : List ℕ → ℕ → K := fun u x => ((t.grafts.zip (islandSplit (t.grafts.map fun g =>
    (graftWord word g.links g.input).length) u)).map fun p =>
      graftState T t.shore word p.1.decoder p.1.input p.1.links p.2 x).prod with hP
  have hstate : ∀ u, t.state T word u = ∑ i : Fin T.q, P u i.val := fun u => rfl
  have hW : t.portWord word = graftsWord word t.grafts := (graftsWord_eq_portWord word t).symm
  have row : ∀ (z x : Fin T.q) (y : List ℕ),
      sumOver T.old.dim (t.portWord word) (fun u =>
          wordBlock T.q (T.pass t.shore) (t.portWord word) z.val x.val y u * t.state T word u) =
        ∑ i : Fin T.q, T.gramArray t.shore (graftsWord word t.grafts) P (i,z,x) y := by
    intro z x y
    simp only [hstate,Finset.mul_sum]
    rw [sumOver_finset_sum,hW]
    rfl
  unfold RootTree.gram
  rw [hG]
  simp only [row]
  unfold gramOn
  rw [hW]
  simp only [star_sum,Finset.sum_mul_sum,sumOver_finset_sum]

end Tree

end SymPlGH.Record.Direct
