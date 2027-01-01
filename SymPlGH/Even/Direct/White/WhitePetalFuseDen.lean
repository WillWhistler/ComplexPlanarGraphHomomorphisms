module

public import SymPlGH.Even.Direct.White.WhitePetalNaturalMaps
public import SymPlGH.Even.Direct.RecipeCalculus
public import SymPlGH.Even.Direct.DualWordPath
public import SymPlGH.Even.Direct.Compile.CompileRecipes

/-!
# Recipes as maps between words

Section 14: a recipe is a map from the word of its source to the
word of its target, built from coupons, identities, the genuine cups and caps of words, composition and juxtaposition.
`Expr.Den e U V G` says that the recipe `e` has the words `U`, `V` and that its entries agree with `G` on assignments of
these words. Composition denotes the composite summed over the middle word, juxtaposition the product of the entries
read on the two parts, and the identity of a list of words (`idsE`) the Kronecker delta. A denotation survives appending
nodes to the word program (`Expr.Den.append`) and carries naturality to the entries of the recipe
(`Expr.Den.natural`).

* `Expr.Den`, `Expr.den_comp`, `Expr.den_tensor`, `Expr.den_identity`, `Expr.den_cup`, `Expr.den_cap`,
  `Expr.den_coupon`, `idsE`, `den_idsE`.
* `Expr.NDen`: a denotation natural for a list of passages, with the same constructors (`Expr.ndn_comp`, ...), the
  genuine cup and cap being natural for a passage whose dual letters carry the mates (`ndn_cup`, `ndn_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- A valid index list has the length of the word. -/
theorem fuseValid_length {dim : ℕ → ℕ} {W : Word} {l : List ℕ} (h : Valid dim W l) : l.length = W.length :=
  h.length_eq.symm

/-- Two Kronecker deltas on the two parts of a split are the delta of the whole lists. -/
theorem fuse_delta_split {K : Type} [CommRing K] (o i : List ℕ) (n : ℕ) :
    ((if o.take n = i.take n then (1 : K) else 0) * (if o.drop n = i.drop n then 1 else 0)) =
      if o = i then 1 else 0 := by
  by_cases h : o = i
  · subst h; simp
  · rw [ite_eq_right h]
    by_cases h1 : o.take n = i.take n
    · have h2 : ¬o.drop n = i.drop n := fun h2 => h (by rw [← List.take_append_drop n o, h1, h2,
        List.take_append_drop])
      simp [h2]
    · simp [h1]

section Den

variable {K : Type} [CommRing K] (A : Alphabet K) (ws : WordProgram)

/-- **A recipe denotes a map** from the word `U` to the word `V` (Section 14): its source and target words are `U` and
`V`, its entries agree with `G` on assignments of `V` (output) and `U` (input), and every composition in it joins equal
words. -/
def Expr.Den (e : Expr) (U V : Word) (G : List ℕ → List ℕ → K) : Prop :=
  e.src ws = U ∧ e.tgt ws = V ∧ (∀ o i, Valid A.dim V o → Valid A.dim U i → e.eval A ws o i = G o i) ∧ e.Typed ws

variable {A ws}

/-- A denotation depends only on the values of the map at valid indices. -/
theorem Expr.Den.congr {e : Expr} {U V : Word} {G G' : List ℕ → List ℕ → K} (h : e.Den A ws U V G)
    (same : ∀ o i, Valid A.dim V o → Valid A.dim U i → G o i = G' o i) : e.Den A ws U V G' :=
  ⟨h.1,h.2.1,fun o i vo vi => (h.2.2.1 o i vo vi).trans (same o i vo vi),h.2.2.2⟩

/-- A denotation can be transported along equal words. -/
theorem Expr.Den.cast {e : Expr} {U V U' V' : Word} {G : List ℕ → List ℕ → K} (h : e.Den A ws U V G)
    (hU : U = U') (hV : V = V') : e.Den A ws U' V' G := by
  subst hU hV
  exact h

/-- **Composition** denotes the composite, summed over the assignments of the middle word. -/
theorem Expr.den_comp {f g : Expr} {U W V : Word} {F G : List ℕ → List ℕ → K} (hf : f.Den A ws U W F)
    (hg : g.Den A ws W V G) :
    (Expr.comp f g).Den A ws U V (fun o i => sumOver A.dim W (fun m => G o m * F m i)) := by
  refine ⟨hf.1,hg.2.1,fun o i vo vi => ?_,hf.2.2.2,hg.2.2.2,hf.2.1.trans hg.1.symm⟩
  rw [Expr.eval_comp_def,ite_eq_left (hf.2.1.trans hg.1.symm),hf.2.1]
  exact sumOver_congr A.dim W fun m vm => by rw [hg.2.2.1 o m vo vm,hf.2.2.1 m i vm vi]

/-- **Juxtaposition** denotes the product of the entries read on the two parts. -/
theorem Expr.den_tensor {f g : Expr} {U₁ V₁ U₂ V₂ : Word} {F G : List ℕ → List ℕ → K} (hf : f.Den A ws U₁ V₁ F)
    (hg : g.Den A ws U₂ V₂ G) :
    (Expr.tensor f g).Den A ws (U₁ ++ U₂) (V₁ ++ V₂)
      (fun o i => F (o.take V₁.length) (i.take U₁.length) * G (o.drop V₁.length) (i.drop U₁.length)) := by
  refine ⟨by simp only [Expr.src,hf.1,hg.1],by simp only [Expr.tgt,hf.2.1,hg.2.1],fun o i vo vi => ?_,hf.2.2.2,
    hg.2.2.2⟩
  rw [Expr.eval_tensor_def,hf.2.1,hf.1,hf.2.2.1 _ _ vo.take_append vi.take_append,
    hg.2.2.1 _ _ vo.drop_append vi.drop_append]

/-- The denotation of an identity is the delta. -/
theorem Expr.den_identity (w : ℕ) :
    (Expr.identity w).Den A ws (ws.word w) (ws.word w) (fun o i => if o = i then 1 else 0) :=
  ⟨rfl,rfl,fun _ _ _ _ => rfl,trivial⟩

/-- **The genuine cup** of the word at `w`: a state of `W Wᵛ` reading the second half as the reversed first. -/
theorem Expr.den_cup (w : ℕ) :
    (Expr.cup w).Den A ws [] (ws.word w ++ WordNode.dualWord (ws.word w))
      (fun o _ => if o.drop (ws.word w).length = (o.take (ws.word w).length).reverse then 1 else 0) := by
  refine ⟨rfl,rfl,fun o i _ vi => ?_,trivial⟩
  cases vi
  simp [Expr.eval]

/-- **The genuine cap** of the word at `w`, from `Wᵛ W`. -/
theorem Expr.den_cap (w : ℕ) :
    (Expr.cap w).Den A ws (WordNode.dualWord (ws.word w) ++ ws.word w) []
      (fun _ i => if i.drop (ws.word w).length = (i.take (ws.word w).length).reverse then 1 else 0) := by
  refine ⟨rfl,rfl,fun o i vo _ => ?_,trivial⟩
  cases vo
  simp [Expr.eval_cap_def]

/-- The denotation of a coupon is the coupon map. -/
theorem Expr.den_coupon (l s t : ℕ) :
    (Expr.coupon l s t).Den A ws (ws.word s) (ws.word t) (A.coupon l (ws.word s) (ws.word t)) :=
  ⟨rfl,rfl,fun _ _ _ _ => rfl,trivial⟩

/-- **A denotation survives appending nodes to the word program**, for a recipe on old addresses. -/
theorem Expr.Den.append {e : Expr} {U V : Word} {G : List ℕ → List ℕ → K} (h : e.Den A ws U V G)
    (inside : e.Within ws.length) (more : WordProgram) : e.Den A (ws ++ more) U V G := by
  obtain ⟨hs,ht⟩ := Expr.words_append ws more e inside
  refine ⟨hs.trans h.1,ht.trans h.2.1,fun o i vo vi => ?_,typed_append ws more e inside h.2.2.2⟩
  rw [Expr.eval_append A ws more e inside]
  exact h.2.2.1 o i vo vi

/-- **A denotation carries naturality**: if the denoted map is natural, so are the entries of the recipe. -/
theorem Expr.Den.natural {e : Expr} {U V : Word} {G : List ℕ → List ℕ → K} (h : e.Den A ws U V G) {n : ℕ}
    {hb : Blocks K} (nat : IsNaturalMap A.dim n hb U V G) :
    IsNaturalMap A.dim n hb (e.src ws) (e.tgt ws) (e.eval A ws) := by
  rw [h.1,h.2.1]
  intro i j hi hj y' x vy vx
  have l1 : sumOver A.dim V (fun y => wordBlock n hb V j i y' y * e.eval A ws y x) =
      sumOver A.dim V (fun y => wordBlock n hb V j i y' y * G y x) :=
    sumOver_congr A.dim V fun y vy' => by rw [h.2.2.1 y x vy' vx]
  have l2 : sumOver A.dim U (fun x' => e.eval A ws y' x' * wordBlock n hb U j i x' x) =
      sumOver A.dim U (fun x' => G y' x' * wordBlock n hb U j i x' x) :=
    sumOver_congr A.dim U fun x' vx' => by rw [h.2.2.1 y' x' vy vx']
  rw [l1,l2]
  exact nat i j hi hj y' x vy vx

/-- The identity of the concatenation of the words at a list of addresses; the empty list reads the address `e₀`. -/
def idsE (e₀ : ℕ) : List ℕ → Expr
  | [] => .identity e₀
  | a :: as => .tensor (.identity a) (idsE e₀ as)

/-- The identities of a list of addresses below `n` read addresses below `n`. -/
theorem idsE_within {e₀ n : ℕ} (h₀ : e₀ < n) : ∀ as : List ℕ, (∀ a ∈ as, a < n) → (idsE e₀ as).Within n
  | [], _ => h₀
  | a :: as, h => ⟨h a List.mem_cons_self,idsE_within h₀ as fun b hb => h b (List.mem_cons_of_mem a hb)⟩

/-- **The identity of a list of words.** -/
theorem den_idsE {e₀ : ℕ} (empty : ws.word e₀ = []) :
    ∀ as : List ℕ, (idsE e₀ as).Den A ws (as.flatMap ws.word) (as.flatMap ws.word)
      (fun o i => if o = i then 1 else 0)
  | [] => (Expr.den_identity (A := A) (ws := ws) e₀).cast (by simp [empty]) (by simp [empty])
  | a :: as => by
    have t := Expr.den_tensor (Expr.den_identity (A := A) (ws := ws) a) (den_idsE empty as)
    refine (t.cast (by simp) (by simp)).congr fun o i vo vi => ?_
    have lo := fuseValid_length vo
    have li := fuseValid_length vi
    simp only [List.flatMap_cons,List.length_append] at lo li
    exact fuse_delta_split o i (ws.word a).length

end Den

section Natural

variable {K : Type} [CommRing K] {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K}

/-- Naturality depends only on the entries at assignments of the two words. -/
theorem fuseNatural_congr {U V : Word} {G G' : List ℕ → List ℕ → K} (nat : IsNaturalMap dim n h U V G)
    (same : ∀ o i, Valid dim V o → Valid dim U i → G o i = G' o i) : IsNaturalMap dim n h U V G' := by
  intro i j hi hj y' x vy vx
  have l1 : sumOver dim V (fun y => wordBlock n h V j i y' y * G' y x) =
      sumOver dim V (fun y => wordBlock n h V j i y' y * G y x) :=
    sumOver_congr dim V fun y vy' => by rw [same y x vy' vx]
  have l2 : sumOver dim U (fun x' => G' y' x' * wordBlock n h U j i x' x) =
      sumOver dim U (fun x' => G y' x' * wordBlock n h U j i x' x) :=
    sumOver_congr dim U fun x' vx' => by rw [same y' x' vy vx']
  rw [l1,l2]
  exact nat i j hi hj y' x vy vx

/-- Naturality of a map can be transported along equal words. -/
theorem fuseNatural_cast {U V U' V' : Word} {G : List ℕ → List ℕ → K} (nat : IsNaturalMap dim n h U V G)
    (hU : U = U') (hV : V = V') : IsNaturalMap dim n h U' V' G := by
  subst hU hV
  exact nat

end Natural

section NDen

variable {K : Type} [CommRing K] (A : Alphabet K) (ws : WordProgram)

/-- **A recipe denotes a natural map**: it denotes `G`, and `G` is natural for each listed passage, given by its number
of colours and its blocks. -/
def Expr.NDen (ps : List (ℕ × Blocks K)) (e : Expr) (U V : Word) (G : List ℕ → List ℕ → K) : Prop :=
  e.Den A ws U V G ∧ ∀ p ∈ ps, IsNaturalMap A.dim p.1 p.2 U V G

variable {A ws} {ps : List (ℕ × Blocks K)}

/-- Two denotations of an expression agree at valid indices. -/
theorem Expr.Den.unique {e : Expr} {U V : Word} {G G' : List ℕ → List ℕ → K} (h : e.Den A ws U V G)
    (h' : e.Den A ws U V G') : ∀ o i, Valid A.dim V o → Valid A.dim U i → G o i = G' o i :=
  fun o i vo vi => (h.2.2.1 o i vo vi).symm.trans (h'.2.2.1 o i vo vi)

/-- A normal denotation depends only on the values of the map at valid indices. -/
theorem Expr.NDen.congr {e : Expr} {U V : Word} {G G' : List ℕ → List ℕ → K} (h : e.NDen A ws ps U V G)
    (same : ∀ o i, Valid A.dim V o → Valid A.dim U i → G o i = G' o i) : e.NDen A ws ps U V G' :=
  ⟨h.1.congr same,fun p hp => fuseNatural_congr (h.2 p hp) same⟩

/-- A normal denotation can be transported along equal words. -/
theorem Expr.NDen.cast {e : Expr} {U V U' V' : Word} {G : List ℕ → List ℕ → K} (h : e.NDen A ws ps U V G)
    (hU : U = U') (hV : V = V') : e.NDen A ws ps U' V' G := by
  subst hU hV
  exact h

/-- **A natural denotation from a denotation and the naturality of another one of the same recipe.** -/
theorem Expr.Den.ndn {e : Expr} {U V : Word} {G G' : List ℕ → List ℕ → K} (h : e.Den A ws U V G)
    (h' : e.NDen A ws ps U V G') : e.NDen A ws ps U V G :=
  ⟨h,fun p hp => fuseNatural_congr (h'.2 p hp) (h'.1.unique h)⟩

/-- The normal denotation of a composition is the sum of products. -/
theorem Expr.ndn_comp {f g : Expr} {U W V : Word} {F G : List ℕ → List ℕ → K} (hf : f.NDen A ws ps U W F)
    (hg : g.NDen A ws ps W V G) :
    (Expr.comp f g).NDen A ws ps U V (fun o i => sumOver A.dim W (fun m => G o m * F m i)) :=
  ⟨Expr.den_comp hf.1 hg.1,fun p hp => isNaturalMap_comp (hf.2 p hp) (hg.2 p hp)⟩

/-- The normal denotation of a tensor is the product of the denotations. -/
theorem Expr.ndn_tensor {f g : Expr} {U₁ V₁ U₂ V₂ : Word} {F G : List ℕ → List ℕ → K} (hf : f.NDen A ws ps U₁ V₁ F)
    (hg : g.NDen A ws ps U₂ V₂ G) :
    (Expr.tensor f g).NDen A ws ps (U₁ ++ U₂) (V₁ ++ V₂)
      (fun o i => F (o.take V₁.length) (i.take U₁.length) * G (o.drop V₁.length) (i.drop U₁.length)) :=
  ⟨Expr.den_tensor hf.1 hg.1,fun p hp => isNaturalMap_tensor (hf.2 p hp) (hg.2 p hp)⟩

/-- The normal denotation of an identity is the delta. -/
theorem Expr.ndn_identity (w : ℕ) :
    (Expr.identity w).NDen A ws ps (ws.word w) (ws.word w) (fun o i => if o = i then 1 else 0) :=
  ⟨Expr.den_identity w,fun _ _ => isNaturalMap_identity _⟩

/-- The normal denotation of the identities of a list of addresses is the delta. -/
theorem ndn_idsE {e₀ : ℕ} (empty : ws.word e₀ = []) (as : List ℕ) :
    (idsE e₀ as).NDen A ws ps (as.flatMap ws.word) (as.flatMap ws.word) (fun o i => if o = i then 1 else 0) :=
  ⟨den_idsE empty as,fun _ _ => isNaturalMap_identity _⟩

/-- **A coupon read as a state** (source word empty) denotes a natural map from the empty word when its state is
natural. -/
theorem Expr.ndn_couponState (l s t : ℕ) (hs : ws.word s = [])
    (nat : ∀ p ∈ ps, IsNaturalState A.dim p.1 p.2 (ws.word t) (fun y => A.coupon l [] (ws.word t) y [])) :
    (Expr.coupon l s t).NDen A ws ps [] (ws.word t) (A.coupon l [] (ws.word t)) := by
  have d := Expr.den_coupon (A := A) (ws := ws) l s t
  rw [hs] at d
  exact ⟨d,fun p hp => isNaturalMap_ofState (nat p hp)⟩

end NDen

section Turns

variable {K : Type} [CommRing K] [StarRing K] {A : Alphabet K} {ws : WordProgram} {ps : List (ℕ × Blocks K)}

/-- **A passage with mates** on a list of letters: a magic array whose dual letters carry the mates (Theorem 14.1). -/
def PassageMates (dim : ℕ → ℕ) (letters : List ℕ) (p : ℕ × Blocks K) : Prop :=
  MagicBlocks dim letters p.1 p.2 ∧ ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, p.2 (x.1,!x.2) j i a b = p.2 x i j b a

/-- **The genuine cup is natural** (Theorem 14.1). -/
theorem ndn_cup {letters : List ℕ} (pm : ∀ p ∈ ps, PassageMates A.dim letters p) (w : ℕ)
    (old : MagicBlocks.OnWord letters (ws.word w)) :
    (Expr.cup w).NDen A ws ps [] (ws.word w ++ WordNode.dualWord (ws.word w))
      (fun o _ => if o.drop (ws.word w).length = (o.take (ws.word w).length).reverse then 1 else 0) :=
  ⟨Expr.den_cup w,fun p hp => isNaturalMap_ofState
    (isNaturalState_cup (pm p hp).1 (ws.word w) old fun x hx => (pm p hp).2 x (old x hx))⟩

/-- **The genuine cap is natural** (Theorem 14.1). -/
theorem ndn_cap {letters : List ℕ} (pm : ∀ p ∈ ps, PassageMates A.dim letters p) (w : ℕ)
    (old : MagicBlocks.OnWord letters (ws.word w)) :
    (Expr.cap w).NDen A ws ps (WordNode.dualWord (ws.word w) ++ ws.word w) []
      (fun _ i => if i.drop (ws.word w).length = (i.take (ws.word w).length).reverse then 1 else 0) := by
  refine ⟨Expr.den_cap w,fun p hp => ?_⟩
  have oldD : MagicBlocks.OnWord letters (WordNode.dualWord (ws.word w)) := by
    intro x hx
    simp only [WordNode.dualWord,List.mem_map,List.mem_reverse] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact old y hy
  have cap := (pm p hp).1.cap_natural (ws.word w) oldD fun x hx => (pm p hp).2 x (by
    rcases List.mem_append.mp hx with h | h
    · exact oldD x h
    · exact old x h)
  refine fuseNatural_congr cap fun o i vo _ => ?_
  cases vo
  simp

end Turns

end SymPlGH.Record.Direct
