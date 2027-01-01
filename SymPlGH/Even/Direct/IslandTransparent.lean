module

public import SymPlGH.Even.Direct.StripCube
public import SymPlGH.Even.Direct.IslandTree
public import SymPlGH.Even.Direct.DualWordPath
public import SymPlGH.Even.Direct.ChainWalk
public import SymPlGH.Even.Direct.Compile.CompileRotate
public import SymPlGH.Even.Direct.BentMaps
public import SymPlGH.Even.Direct.Even.EvenReplayCubes

/-!
# The island state of a root tree is natural for the opposite strand

Lemma 14.22 (a pure closed root tree is transparent for the opposite strand),
with Theorem 14.1 (the crossing `s_1`, the mates of the dual letters, the source cube
of a word) and Lemma 14.20 (the opposite square of a decoder).

A state `Φ(z, x)` on a word `W` with one more colour `x`, on a leg of the strand `A_s`, **lets the opposite strand
pass** (`ReplayTable.OppositeLeg`) when the opposite strand crossing the leg with the coefficients `legKappa` equals the
opposite strand crossing `W`: `Σ_x κ(f, c; y, x) Φ(z, x) = Σ_z' h^W_(y c)(z, z') Φ(z', f)`, `h` the passage of the
opposite strand. A decoder lets it pass by its opposite square (`ReplayTable.oppositeLeg_decoder`); a strip read from
the root on a state that lets it pass does too, by the source cube of the word of the strip
(`ReplayTable.stripPass`, `ReplayTable.oppositeLeg_strip`), and a strip read towards the root is the strip of the dual
word read from the root; two states side by side on legs of one colour let it pass as one leg
(`ReplayTable.oppositeLeg_append`). So the chain of every graft and the grafts of a root tree side by side let the
opposite strand pass, and the counit of the COPY node of the tree gives the naturality of its island state for the
passage of the opposite strand (`RootTree.state_natural`).

The source cube of the words of the strips is that of the old words based at the source one
(`ReplayTable.OldWordCubes`, Theorem 14.1); the contour word of a root tree is based at the source one
(`RootTree.portWord_based`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Sums

variable {K : Type} [Field K] {dim : ℕ → ℕ}

/-- A sum over two words of a product of a function of each. -/
theorem sumOver_sep2 (A B : Word) (F G : List ℕ → K) :
    sumOver dim A (fun a => sumOver dim B (fun b => F a * G b)) = sumOver dim A F * sumOver dim B G := by
  rw [← sumOver_mul_right']
  exact sumOver_congr dim A fun a _ => sumOver_mul_left dim B (F a) G

/-- A sum over three words of products whose second factor reads only the middle word. -/
theorem sumOver_sep3 (A B C : Word) (F : List ℕ → List ℕ → K) (G : List ℕ → K) :
    sumOver dim A (fun a => sumOver dim B (fun b => sumOver dim C (fun d => F a d * G b))) =
      sumOver dim A (fun a => sumOver dim C (fun d => F a d)) * sumOver dim B G := by
  rw [← sumOver_mul_right']
  refine sumOver_congr dim A fun a _ => ?_
  rw [← sumOver_mul_left]
  exact sumOver_congr dim B fun b _ => sumOver_mul_right' C (F a) (G b)

/-- Three sums over words of a triple sum of products whose second factor reads only the middle word. -/
theorem sumOver3_sep {ι : Type} [Fintype ι] (A B C : Word) (F : ι → ι → ι → List ℕ → List ℕ → K)
    (G : ι → ι → ι → List ℕ → K) :
    sumOver dim A (fun a => sumOver dim B (fun b => sumOver dim C (fun d =>
        ∑ i : ι, ∑ j : ι, ∑ k : ι, F i j k a d * G i j k b))) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι,
        sumOver dim A (fun a => sumOver dim C (fun d => F i j k a d)) * sumOver dim B (G i j k) := by
  simp only [sumOver_finset_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    sumOver_sep3 A B C (F i j k) (G i j k)

end Sums

/-- The parts of a contour list around a strip: the first and the last `n` entries, and the middle. -/
theorem strip_parts {n : ℕ} (a b d : List ℕ) (la : a.length = n) (ld : d.length = n) :
    (a ++ (b ++ d)).take n = a ∧ (a ++ (b ++ d)).drop ((a ++ (b ++ d)).length - n) = d ∧
      ((a ++ (b ++ d)).drop n).take ((a ++ (b ++ d)).length - 2 * n) = b := by
  have len : (a ++ (b ++ d)).length = n + b.length + n := by
    simp only [List.length_append,la,ld]
    omega
  refine ⟨List.take_left' la,?_,?_⟩
  · rw [len,show n + b.length + n - n = (a ++ b).length by rw [List.length_append,la]; omega,
      ← List.append_assoc,List.drop_left]
  · rw [List.drop_left' la,len,show n + b.length + n - 2 * n = b.length by omega,List.take_left]

/-- The letters of a dual word are the letters of the word. -/
theorem forall_dualWord_fst {P : ℕ → Prop} {W : Word} (h : ∀ a ∈ W, P a.1) :
    ∀ a ∈ WordNode.dualWord W, P a.1 := by
  intro a ha
  unfold WordNode.dualWord at ha
  obtain ⟨⟨e,fl⟩,hb,rfl⟩ := List.mem_map.mp ha
  exact h (e,fl) (List.mem_reverse.mp hb)

section Transparent

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A state with a leg lets the opposite strand pass** (Lemma 14.22): a state `Φ(z, x)` on the word `W` and the colour
`x` of a leg of the strand `A_s`, such that the opposite strand crossing the leg with the coefficients `legKappa`
equals the opposite strand crossing `W`: `Σ_x κ(f, c; y, x) Φ(z, x) = Σ_z' h^W_(y c)(z, z') Φ(z', f)`. -/
def ReplayTable.OppositeLeg (s : Bool) (W : Word) (Φ : List ℕ → ℕ → K) : Prop :=
  ∀ y f c : Fin T.q, ∀ z, Valid T.old.dim W z →
    ∑ x : Fin T.q, legKappa T.H s f.val c.val y.val x.val * Φ z x.val =
      sumOver T.old.dim W (fun z' => wordBlock T.q (T.pass (!s)) W y.val c.val z z' * Φ z' f.val)

/-- **The strip read from the root on a state with a leg** (Lemma 14.22): the block `h^Y_(v x)` of the own passage
between the leg in `x` and the leg out `v`, on the parts `Y` and `Y^v` of the contour list around the state. -/
def ReplayTable.stripLeg (s : Bool) (Y : Word) (Φ : List ℕ → ℕ → K) (u : List ℕ) (x : ℕ) : K :=
  let n := Y.length
  let inner := (u.drop n).take (u.length - 2 * n)
  let first := u.take n
  let last := u.drop (u.length - n)
  ∑ v : Fin T.q, wordBlock T.q (T.pass s) Y v x first last.reverse * Φ inner v

variable {T}

/-- The opposite leg property passes from `Φ` to `Φ'` when the two agree at every valid assignment
    and every index below `q`. -/
theorem ReplayTable.OppositeLeg.congr {s : Bool} {W : Word} {Φ Φ' : List ℕ → ℕ → K}
    (same : ∀ z, Valid T.old.dim W z → ∀ x, x < T.q → Φ z x = Φ' z x) (h : T.OppositeLeg s W Φ) :
    T.OppositeLeg s W Φ' := by
  intro y f c z vz
  have e : ∀ x : Fin T.q, legKappa T.H s f.val c.val y.val x.val * Φ' z x.val =
      legKappa T.H s f.val c.val y.val x.val * Φ z x.val := fun x => by rw [same z vz x.val x.isLt]
  rw [Finset.sum_congr rfl fun x _ => e x,h y f c z vz]
  exact sumOver_congr T.old.dim W fun z' vz' => by rw [same z' vz' f.val f.isLt]

/-- **A decoder lets the opposite strand pass** (Lemmas 14.7 and 14.20): its opposite square. -/
theorem ReplayTable.oppositeLeg_decoder {s : Bool} {dec : ℕ} (member : dec ∈ T.decoders s) (Z : Word)
    (old : ∀ a ∈ Z, a.1 ∈ T.oldLetters) :
    T.OppositeLeg s Z (fun z x => T.old.coupon dec [] (Z ++ [(T.L.strand s,false)]) (z ++ [x]) []) := by
  intro y f c z vz
  cases s
  · exact T.oppositeSquareL dec member Z old y f c y.isLt f.isLt c.isLt z vz
  · exact T.oppositeSquareR dec member Z old y f c y.isLt f.isLt c.isLt z vz

/-- **The opposite strand passes a strip** (Lemmas 14.7 and 14.22), for either shore: the source cube of the word of the
strip with the crossing at both ends. -/
theorem ReplayTable.stripPass {Y : Word}
    (cube : WordCube T.old.dim T.q (T.pass false) (T.pass true) Y (crossingEntry T.H) (crossingEntry T.H))
    (old : ∀ a ∈ Y, a.1 ∈ T.oldLetters) (s : Bool) (f c y x' : Fin T.q) (t w : List ℕ) (vt : Valid T.old.dim Y t)
    (vw : Valid T.old.dim Y w) :
    ∑ k₁ : Fin T.q, ∑ k₂ : Fin T.q, ∑ v : Fin T.q, legKappa T.H s v.val k₁.val k₂.val x'.val *
        wmul T.old.dim Y (wmul T.old.dim Y (wordBlock T.q (T.pass (!s)) Y k₁.val c.val)
          (wordBlock T.q (T.pass s) Y v.val f.val)) (wordBlock T.q (T.pass (!s)) Y k₂.val y.val) t w =
      ∑ x : Fin T.q, legKappa T.H s f.val c.val y.val x.val * wordBlock T.q (T.pass s) Y x'.val x.val t w := by
  cases s
  · exact stripPass_false T.hadamard T.q_nonzero (T.magic true) old cube f c y x' t w vt vw
  · exact stripPass_true T.hadamard T.q_nonzero (T.magic false) old cube f c y x' t w vt vw

/-- **A strip read from the root on a state that lets the opposite strand pass lets it pass** (Lemmas 14.7 and 14.22):
the opposite strand crosses the contour word `Y U Y^v` in its three parts; its passage through `U` moves onto the leg of
the state, its passage through `Y^v` is the mate of its passage through `Y`, and the strip between them passes by the
source cube of `Y` (`ReplayTable.stripPass`). -/
theorem ReplayTable.oppositeLeg_strip {s : Bool} {Y U : Word} {Φ : List ℕ → ℕ → K}
    (cube : WordCube T.old.dim T.q (T.pass false) (T.pass true) Y (crossingEntry T.H) (crossingEntry T.H))
    (oldY : ∀ a ∈ Y, a.1 ∈ T.oldLetters) (h : T.OppositeLeg s U Φ) :
    T.OppositeLeg s (Y ++ (U ++ WordNode.dualWord Y)) (T.stripLeg s Y Φ) := by
  intro y f c z vz
  obtain ⟨a,r,rfl,va,vr⟩ := valid_append_iff.mp vz
  obtain ⟨b,d,rfl,vb,vd⟩ := valid_append_iff.mp vr
  have lenD : (WordNode.dualWord Y).length = Y.length := by simp [WordNode.dualWord]
  have la : a.length = Y.length := valid_length va
  have ld : d.length = Y.length := (valid_length vd).trans lenD
  have vdr : Valid T.old.dim Y d.reverse := valid_reverse_of_dualWord vd
  -- the strip leg on the parts of the contour list
  have leg : ∀ a' b' d' : List ℕ, a'.length = Y.length → d'.length = Y.length → ∀ x,
      T.stripLeg s Y Φ (a' ++ (b' ++ d')) x =
        ∑ v : Fin T.q, wordBlock T.q (T.pass s) Y v.val x a' d'.reverse * Φ b' v.val := by
    intro a' b' d' la' ld' x
    obtain ⟨e₁,e₂,e₃⟩ := strip_parts a' b' d' la' ld'
    simp only [ReplayTable.stripLeg,e₁,e₂,e₃]
  -- the opposite passage of the contour word in its three parts, the last read by the mates on `Y`
  have block : ∀ a' b' d', Valid T.old.dim Y a' → Valid T.old.dim U b' → Valid T.old.dim (WordNode.dualWord Y) d' →
      wordBlock T.q (T.pass (!s)) (Y ++ (U ++ WordNode.dualWord Y)) y.val c.val (a ++ (b ++ d)) (a' ++ (b' ++ d')) =
        ∑ k₁ : Fin T.q, ∑ k₂ : Fin T.q, wordBlock T.q (T.pass (!s)) Y k₁.val c.val a a' *
          (wordBlock T.q (T.pass (!s)) U k₂.val k₁.val b b' *
            wordBlock T.q (T.pass (!s)) Y k₂.val y.val d'.reverse d.reverse) := by
    intro a' b' d' va' vb' vd'
    rw [wordBlock_append T.q (T.pass (!s)) (U ++ WordNode.dualWord Y) y.val (b ++ d) (b' ++ d') Y c.val a a' c.isLt la
      (valid_length va')]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [wordBlock_append T.q (T.pass (!s)) (WordNode.dualWord Y) y.val d d' U k₁.val b b' k₁.isLt (valid_length vb)
      (valid_length vb'),Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    have mt := wordBlock_dualWord T.q (T.pass (!s)) Y (fun x hx j i a₀ b₀ => T.mate (!s) x (oldY x hx) j i a₀ b₀)
      y.val k₂.val d.reverse d'.reverse y.isLt k₂.isLt (by rw [List.length_reverse,ld])
      (by rw [List.length_reverse,valid_length vd',lenD])
    rw [List.reverse_reverse,List.reverse_reverse] at mt
    rw [mt]
  have point : ∀ a', Valid T.old.dim Y a' → ∀ b', Valid T.old.dim U b' → ∀ d',
      Valid T.old.dim (WordNode.dualWord Y) d' →
      wordBlock T.q (T.pass (!s)) (Y ++ (U ++ WordNode.dualWord Y)) y.val c.val (a ++ (b ++ d)) (a' ++ (b' ++ d')) *
          T.stripLeg s Y Φ (a' ++ (b' ++ d')) f.val =
        ∑ k₁ : Fin T.q, ∑ k₂ : Fin T.q, ∑ v : Fin T.q,
          wordBlock T.q (T.pass (!s)) Y k₁.val c.val a a' *
              (wordBlock T.q (T.pass s) Y v.val f.val a' d'.reverse *
                wordBlock T.q (T.pass (!s)) Y k₂.val y.val d'.reverse d.reverse) *
            (wordBlock T.q (T.pass (!s)) U k₂.val k₁.val b b' * Φ b' v.val) := by
    intro a' va' b' vb' d' vd'
    rw [block a' b' d' va' vb' vd',leg a' b' d' (valid_length va') ((valid_length vd').trans lenD) f.val,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  -- the strip between the two passages, by the source cube
  have core : ∀ k₁ k₂ v : Fin T.q,
      sumOver T.old.dim Y (fun a' => sumOver T.old.dim (WordNode.dualWord Y) (fun d' =>
          wordBlock T.q (T.pass (!s)) Y k₁.val c.val a a' *
            (wordBlock T.q (T.pass s) Y v.val f.val a' d'.reverse *
              wordBlock T.q (T.pass (!s)) Y k₂.val y.val d'.reverse d.reverse))) =
        wmul T.old.dim Y (wmul T.old.dim Y (wordBlock T.q (T.pass (!s)) Y k₁.val c.val)
          (wordBlock T.q (T.pass s) Y v.val f.val)) (wordBlock T.q (T.pass (!s)) Y k₂.val y.val) a d.reverse := by
    intro k₁ k₂ v
    rw [wmul_assoc]
    simp only [wmul]
    refine sumOver_congr T.old.dim Y fun a' _ => ?_
    rw [sumOver_dualWord,← sumOver_mul_left]
    simp only [List.reverse_reverse]
  simp only [leg a b d la ld,sumOver_append_words]
  rw [sumOver_congr T.old.dim Y fun a' va' => sumOver_congr T.old.dim U fun b' vb' =>
    sumOver_congr T.old.dim (WordNode.dualWord Y) fun d' vd' => point a' va' b' vb' d' vd']
  rw [sumOver3_sep (dim := T.old.dim) Y U (WordNode.dualWord Y)
    (fun (k₁ k₂ v : Fin T.q) (a' d' : List ℕ) => wordBlock T.q (T.pass (!s)) Y k₁.val c.val a a' *
      (wordBlock T.q (T.pass s) Y v.val f.val a' d'.reverse *
        wordBlock T.q (T.pass (!s)) Y k₂.val y.val d'.reverse d.reverse))
    (fun (k₁ k₂ v : Fin T.q) (b' : List ℕ) => wordBlock T.q (T.pass (!s)) U k₂.val k₁.val b b' * Φ b' v.val)]
  rw [Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun v _ =>
    congrArg₂ (· * ·) (core k₁ k₂ v) (h k₂ v k₁ b vb).symm]
  symm
  calc
    _ = ∑ k₁ : Fin T.q, ∑ k₂ : Fin T.q, ∑ x' : Fin T.q, ∑ v : Fin T.q,
          legKappa T.H s v.val k₁.val k₂.val x'.val *
            wmul T.old.dim Y (wmul T.old.dim Y (wordBlock T.q (T.pass (!s)) Y k₁.val c.val)
              (wordBlock T.q (T.pass s) Y v.val f.val)) (wordBlock T.q (T.pass (!s)) Y k₂.val y.val) a d.reverse *
            Φ b x'.val := by
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x' _ => by ring
    _ = ∑ x' : Fin T.q, ∑ k₁ : Fin T.q, ∑ k₂ : Fin T.q, ∑ v : Fin T.q,
          legKappa T.H s v.val k₁.val k₂.val x'.val *
            wmul T.old.dim Y (wmul T.old.dim Y (wordBlock T.q (T.pass (!s)) Y k₁.val c.val)
              (wordBlock T.q (T.pass s) Y v.val f.val)) (wordBlock T.q (T.pass (!s)) Y k₂.val y.val) a d.reverse *
            Φ b x'.val := sum_comm_12_island _
    _ = ∑ x' : Fin T.q, (∑ x : Fin T.q, legKappa T.H s f.val c.val y.val x.val *
          wordBlock T.q (T.pass s) Y x'.val x.val a d.reverse) * Φ b x'.val := by
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [← T.stripPass cube oldY s f c y x' a d.reverse va vdr]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring

/-- The strip of a link on the state after it: the strip read from the root on the word of the link, or, for a link
read towards the root, the strip of the dual word read from the root (the mates, Theorem 14.1). -/
theorem ReplayTable.graftState_cons {s : Bool} {word : ℕ → Word} {dec input : ℕ} (l : StripLink)
    (rest : List StripLink) (oldY : ∀ a ∈ word l.1, a.1 ∈ T.oldLetters) (u : List ℕ)
    (vu : Valid T.old.dim (TreeAddrs.stripPart word l ++
      (graftWord word rest input ++ WordNode.dualWord (TreeAddrs.stripPart word l))) u) (x : ℕ) (hx : x < T.q) :
    T.stripLeg s (TreeAddrs.stripPart word l) (graftState T s word dec input rest) u x =
      graftState T s word dec input (l :: rest) u x := by
  obtain ⟨y₁,y₂,nx,fr⟩ := l
  cases fr
  · simp only [TreeAddrs.stripPart,Bool.false_eq_true,↓reduceIte] at vu ⊢
    obtain ⟨a,r,rfl,va,vr⟩ := valid_append_iff.mp vu
    obtain ⟨b,d,rfl,vb,vd⟩ := valid_append_iff.mp vr
    have lenD : (WordNode.dualWord (word y₁)).length = (word y₁).length := by simp [WordNode.dualWord]
    have la : a.length = (word y₁).length := (valid_length va).trans lenD
    have ld : d.length = (word y₁).length := by rw [valid_length vd,dualWord_dualWord]
    obtain ⟨e₁,e₂,e₃⟩ := strip_parts a b d la ld
    obtain ⟨e₁',e₂',e₃'⟩ := strip_parts a b d (la.trans lenD.symm) (ld.trans lenD.symm)
    simp only [graftState,ReplayTable.stripLeg,Bool.false_eq_true,↓reduceIte,e₁,e₂,e₃,e₁',e₂',e₃']
    refine Finset.sum_congr rfl fun v _ => ?_
    have mt := wordBlock_dualWord T.q (T.pass s) (word y₁) (fun z hz j i a₀ b₀ => T.mate s z (oldY z hz) j i a₀ b₀)
      v.val x a.reverse d v.isLt hx (by rw [List.length_reverse,la]) ld
    rw [List.reverse_reverse] at mt
    rw [mt]
  · rfl

/-- **The chain of a graft lets the opposite strand pass** (Lemma 14.22): its decoder, then its strips in turn. -/
theorem ReplayTable.oppositeLeg_graftState (cubes : T.OldWordCubes) {s : Bool} {word : ℕ → Word} {dec input : ℕ}
    (member : dec ∈ T.decoders s) (inputOld : ∀ a ∈ word input, a.1 ∈ T.oldLetters) :
    ∀ links : List StripLink, (∀ l ∈ links, word l.2.1 = word l.1 ∧ (∀ a ∈ word l.1, a.1 ∈ T.oldLetters) ∧
        PathChain T.letterPath 1 (word l.1)) →
      T.OppositeLeg s (graftWord word links input) (graftState T s word dec input links)
  | [], _ => by
      have e : graftWord word [] input = word input := by simp [graftWord,graftPorts,portWord]
      rw [e]
      exact T.oppositeLeg_decoder member (word input) inputOld
  | l :: rest, hl => by
      obtain ⟨same,oldY,based⟩ := hl l List.mem_cons_self
      have ih := ReplayTable.oppositeLeg_graftState cubes member inputOld rest
        fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')
      have oldP : ∀ a ∈ TreeAddrs.stripPart word l, a.1 ∈ T.oldLetters := by
        unfold TreeAddrs.stripPart
        split
        · exact oldY
        · exact forall_dualWord_fst oldY
      have basedP : PathChain T.letterPath 1 (TreeAddrs.stripPart word l) := by
        unfold TreeAddrs.stripPart
        split
        · exact based
        · exact pathChain_dualWord _ _ based
      rw [graftWord_cons word l rest input same]
      exact ReplayTable.OppositeLeg.congr (fun u vu x hx => T.graftState_cons l rest oldY u vu x hx)
        (T.oppositeLeg_strip (cubes _ oldP basedP) oldP ih)

/-- No leg: the empty state lets the opposite strand pass (the crossing summed over the colour of the leg). -/
theorem ReplayTable.oppositeLeg_nil (s : Bool) : T.OppositeLeg s [] (fun _ _ => 1) := by
  intro y f c z vz
  have ez : z = [] := List.forall₂_nil_left_iff.mp vz
  subst ez
  simp only [mul_one]
  rw [legKappa_xsum T.hadamard T.q_nonzero s f c y]
  show _ = wordBlock T.q (T.pass (!s)) [] y.val c.val [] []
  simp only [wordBlock]
  by_cases e : c = y
  · subst e
    simp
  · have e' : y.val ≠ c.val := fun h => e (Fin.ext h).symm
    simp [e,e']

/-- **Two states side by side on legs of one colour let the opposite strand pass** (Lemma 14.22, the COPY node of the
strand): the opposite strand passes the two legs as one (`legKappa_merge`). -/
theorem ReplayTable.oppositeLeg_append {s : Bool} {A B : Word} {Φ₁ Φ₂ : List ℕ → ℕ → K}
    (h₁ : T.OppositeLeg s A Φ₁) (h₂ : T.OppositeLeg s B Φ₂) :
    T.OppositeLeg s (A ++ B) (fun u x => Φ₁ (u.take A.length) x * Φ₂ (u.drop A.length) x) := by
  intro y f c z vz
  obtain ⟨a,b,rfl,va,vb⟩ := valid_append_iff.mp vz
  have la : a.length = A.length := valid_length va
  have point : ∀ a', Valid T.old.dim A a' → ∀ b', Valid T.old.dim B b' →
      wordBlock T.q (T.pass (!s)) (A ++ B) y.val c.val (a ++ b) (a' ++ b') *
          (Φ₁ ((a' ++ b').take A.length) f.val * Φ₂ ((a' ++ b').drop A.length) f.val) =
        ∑ k : Fin T.q, (wordBlock T.q (T.pass (!s)) A k.val c.val a a' * Φ₁ a' f.val) *
          (wordBlock T.q (T.pass (!s)) B y.val k.val b b' * Φ₂ b' f.val) := by
    intro a' va' b' _
    have la' : a'.length = A.length := valid_length va'
    rw [List.take_left' la',List.drop_left' la',
      wordBlock_append T.q (T.pass (!s)) B y.val b b' A c.val a a' c.isLt la la',Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [List.take_left' la,List.drop_left' la]
  symm
  calc
    _ = sumOver T.old.dim A (fun a' => sumOver T.old.dim B (fun b' => ∑ k : Fin T.q,
          (wordBlock T.q (T.pass (!s)) A k.val c.val a a' * Φ₁ a' f.val) *
            (wordBlock T.q (T.pass (!s)) B y.val k.val b b' * Φ₂ b' f.val))) := by
      rw [sumOver_append_words]
      exact sumOver_congr T.old.dim A fun a' va' => sumOver_congr T.old.dim B fun b' vb' => point a' va' b' vb'
    _ = ∑ k : Fin T.q, sumOver T.old.dim A (fun a' => wordBlock T.q (T.pass (!s)) A k.val c.val a a' * Φ₁ a' f.val) *
          sumOver T.old.dim B (fun b' => wordBlock T.q (T.pass (!s)) B y.val k.val b b' * Φ₂ b' f.val) := by
      simp only [sumOver_finset_sum]
      exact Finset.sum_congr rfl fun k _ => sumOver_sep2 A B _ _
    _ = ∑ k : Fin T.q, (∑ x₁ : Fin T.q, legKappa T.H s f.val c.val k.val x₁.val * Φ₁ a x₁.val) *
          (∑ x₂ : Fin T.q, legKappa T.H s f.val k.val y.val x₂.val * Φ₂ b x₂.val) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h₁ k f c a va,h₂ y f k b vb]
    _ = ∑ k : Fin T.q, ∑ x₁ : Fin T.q, ∑ x₂ : Fin T.q, legKappa T.H s f.val c.val k.val x₁.val *
          legKappa T.H s f.val k.val y.val x₂.val * (Φ₁ a x₁.val * Φ₂ b x₂.val) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
    _ = ∑ x₁ : Fin T.q, ∑ x₂ : Fin T.q, ∑ k : Fin T.q, legKappa T.H s f.val c.val k.val x₁.val *
          legKappa T.H s f.val k.val y.val x₂.val * (Φ₁ a x₁.val * Φ₂ b x₂.val) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
    _ = ∑ x₁ : Fin T.q, ∑ x₂ : Fin T.q, (if x₁ = x₂ then legKappa T.H s f.val c.val y.val x₁.val else 0) *
          (Φ₁ a x₁.val * Φ₂ b x₂.val) := by
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
      rw [← Finset.sum_mul,legKappa_merge T.hadamard T.q_nonzero s f c y x₁ x₂]
    _ = _ := by
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single x₁]
      · simp
      · intro x₂ _ hx
        simp [Ne.symm hx]
      · simp

/-- **The grafts side by side let the opposite strand pass** (Lemma 14.22), at one colour of their legs. -/
theorem ReplayTable.oppositeLeg_grafts (cubes : T.OldWordCubes) {s : Bool} {word : ℕ → Word} :
    ∀ gs : List GraftedDecoder, (∀ g ∈ gs, g.decoder ∈ T.decoders s) →
      (∀ g ∈ gs, ∀ a ∈ word g.input, a.1 ∈ T.oldLetters) →
      (∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1 ∧ (∀ a ∈ word l.1, a.1 ∈ T.oldLetters) ∧
        PathChain T.letterPath 1 (word l.1)) →
      T.OppositeLeg s (graftsWord word gs) (fun u x => ((gs.zip (islandSplit (gs.map fun g =>
        (graftWord word g.links g.input).length) u)).map fun p =>
          graftState T s word p.1.decoder p.1.input p.1.links p.2 x).prod)
  | [], _, _, _ => by
      simpa [graftsWord,islandSplit] using T.oppositeLeg_nil s
  | g :: gs, dec, inp, ch => by
      have h₁ := T.oppositeLeg_graftState cubes (dec g List.mem_cons_self) (inp g List.mem_cons_self) g.links
        (ch g List.mem_cons_self)
      have h₂ := ReplayTable.oppositeLeg_grafts cubes gs (fun g' hg' => dec g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' => inp g' (List.mem_cons_of_mem _ hg')) (fun g' hg' => ch g' (List.mem_cons_of_mem _ hg'))
      have e : graftsWord word (g :: gs) = graftWord word g.links g.input ++ graftsWord word gs := by
        simp [graftsWord]
      rw [e]
      refine ReplayTable.OppositeLeg.congr (fun u _ x _ => ?_) (T.oppositeLeg_append h₁ h₂)
      simp only [List.map_cons,islandSplit,List.zip_cons_cons,List.prod_cons]

/-- **A state that lets the opposite strand pass, summed over the colour of its leg, is natural for the opposite
passage** (Lemma 14.22): the counit of the leg (`legKappa_counit`). -/
theorem ReplayTable.natural_of_oppositeLeg {s : Bool} {W : Word} {Φ : List ℕ → ℕ → K} (h : T.OppositeLeg s W Φ) :
    IsNaturalState T.old.dim T.q (T.pass (!s)) W (fun u => ∑ x : Fin T.q, Φ u x.val) := by
  intro i j hi hj y' vy'
  calc
    sumOver T.old.dim W (fun y => wordBlock T.q (T.pass (!s)) W j i y' y * ∑ x : Fin T.q, Φ y x.val)
      = ∑ x : Fin T.q, sumOver T.old.dim W (fun y => wordBlock T.q (T.pass (!s)) W j i y' y * Φ y x.val) := by
        simp only [Finset.mul_sum]
        exact sumOver_finset_sum T.old.dim Finset.univ W _
    _ = ∑ x : Fin T.q, ∑ x₁ : Fin T.q, legKappa T.H s x.val (⟨i,hi⟩ : Fin T.q).val (⟨j,hj⟩ : Fin T.q).val x₁.val *
          Φ y' x₁.val :=
        Finset.sum_congr rfl fun x _ => (h ⟨j,hj⟩ x ⟨i,hi⟩ y' vy').symm
    _ = ∑ x₁ : Fin T.q, (∑ x : Fin T.q, legKappa T.H s x.val (⟨i,hi⟩ : Fin T.q).val (⟨j,hj⟩ : Fin T.q).val x₁.val) *
          Φ y' x₁.val := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x₁ _ => by rw [Finset.sum_mul]
    _ = ∑ x₁ : Fin T.q, (if (⟨i,hi⟩ : Fin T.q) = ⟨j,hj⟩ then 1 else 0) * Φ y' x₁.val :=
        Finset.sum_congr rfl fun x₁ _ => by rw [legKappa_counit T.hadamard T.q_nonzero s ⟨i,hi⟩ ⟨j,hj⟩ x₁]
    _ = _ := by
      by_cases e : j = i
      · subst e
        simp
      · have e' : (⟨i,hi⟩ : Fin T.q) ≠ ⟨j,hj⟩ := fun h => e (congrArg Fin.val h).symm
        simp [e,e']

/-- **The island state of a root tree is natural for the passage of the opposite strand** (Lemma 14.22): the opposite
strand passes the grafts side by side as one leg, closed by the counit of the COPY node. -/
theorem RootTree.state_natural (cubes : T.OldWordCubes) {t : RootTree} {word : ℕ → Word} (good : t.Good T word) :
    IsNaturalState T.old.dim T.q (T.pass (!t.shore)) (t.portWord word) (t.state T word) := by
  have e : t.portWord word = graftsWord word t.grafts := by
    simp only [RootTree.portWord,RootTree.ports,graftsWord,graftWord,List.flatMap_assoc]
  rw [e]
  exact T.natural_of_oppositeLeg (T.oppositeLeg_grafts cubes t.grafts good.decoders good.inputsOld
    fun g hg l hl => (good.chains g hg).2 l hl)

/-- **The contour word of a root tree is based at the source one** (Section 14): its ports read the inputs of the
decoders and the words of the strips, each based at the source one. -/
theorem RootTree.portWord_based {t : RootTree} {word : ℕ → Word} (good : t.Good T word)
    (inputsBased : ∀ g ∈ t.grafts, PathChain T.letterPath 1 (word g.input)) :
    PathChain T.letterPath 1 (t.portWord word) := by
  refine pathChain_crossWord T.letterPath word t.ports fun e he => ?_
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨g,hg,hpg⟩ := List.mem_flatMap.mp hp
  rcases graftPorts_fst g.input g.links p hpg with h | h
  · rw [h]
    exact inputsBased g hg
  · obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp h
    have cw := (good.chains g hg).2 l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h' | h'
    · rw [h']
      exact cw.2.2
    · rw [h',cw.1]
      exact cw.2.2

end Transparent

end SymPlGH.Record.Direct
