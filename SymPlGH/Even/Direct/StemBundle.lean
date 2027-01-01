module

public import SymPlGH.Even.Direct.ShorePass
public import SymPlGH.Even.Direct.StripCat

/-!
# One strip for all the crossings of a corner pass

Theorem 14.1 and Lemma 14.11 (a composite
stem passage on a word `V`) and Lemma 14.23 (ordered grouping junctions). When a
corner passes a host path, its stem crosses the old ribbons `ξ` of the path, those running into a
leaf read from the root, those running out of a leaf read towards the root. Read through the
genuine mates of the passages of the dual letters (`h^{X^v}_{j i}(ȳ', ȳ) = h^X_{i j}(y, y')`,
Theorem 14.1), the strip of a crossing read from the corner side is a strip of the dual word read from
the root side. So the crossings are one strip on the concatenated word `V = Π_e X_e^{±}` of the
crossed ribbons in the order of the stem (`crossWord`: the word of the port of each crossed ribbon),
between two grouping junctions in the plane order: the genuine cup of `V` gathering the outside parts
of the crossed ribbons, listed against the order of the stem (`bundleNode`), and the genuine cup of
`V` sending the leaf parts out in the order of the stem (`unbundleNode`). The bundle `B` of the
outside parts is the flagged port `Y out` of the strip, the bundle `B'` of the leaf parts its port
`Y in`.

* `ReplayTable.wordBlock_crossWord`: the passage of the concatenated word is the crossing block
  `shoreCross`.
* `bundleNode`, `unbundleNode`, `ReplayTable.bundle_region`: the bundled strip of the crossings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The concatenated word of the crossings `ξ`, the word the strand of the stem crosses from the
root side: a crossing `(e, true)` with the dual word of `e`, a crossing `(e, false)` with the word
of `e` (Lemma 14.11 and Theorem 14.1). -/
def crossWord (word : ℕ → Word) (ξ : List (ℕ × Bool)) : Word :=
  ξ.flatMap (portWord word)

/-- The index list of the concatenated word read on the ribbons of `ξ` at the assignment `c`. -/
def crossColour (c : ℕ → List ℕ) (ξ : List (ℕ × Bool)) : List ℕ :=
  ξ.flatMap (portColour c)

/-- The port colouring is a valid assignment of the port word. -/
theorem valid_portColour_word (dim : ℕ → ℕ) (word : ℕ → Word) (c : ℕ → List ℕ) (e : ℕ) (b : Bool)
    (valid : Valid dim (word e) (c e)) : Valid dim (portWord word (e,b)) (portColour c (e,b)) := by
  cases b
  · simpa [portWord,portColour] using valid
  · simp only [portWord,portColour,↓reduceIte,WordNode.dualWord]
    unfold Valid at *
    rw [List.forall₂_map_left_iff]
    exact List.forall₂_reverse_iff.mpr valid

/-- The crossing colouring is a valid assignment of the crossing word. -/
theorem valid_crossColour (dim : ℕ → ℕ) (word : ℕ → Word) (c : ℕ → List ℕ) :
    ∀ ξ : List (ℕ × Bool), (∀ e ∈ ξ.map Prod.fst, Valid dim (word e) (c e)) →
      Valid dim (crossWord word ξ) (crossColour c ξ)
  | [], _ => List.Forall₂.nil
  | (e,b) :: ξ, valid => by
      simp only [crossWord,crossColour,List.flatMap_cons]
      exact List.rel_append (valid_portColour_word dim word c e b (valid e (by simp)))
        (valid_crossColour dim word c ξ fun e' he' => valid e' (by simp [he']))

/-- Renaming the crossings is renaming the colouring. -/
theorem crossColour_map (c : ℕ → List ℕ) (σ : ℕ → ℕ) (ξ : List (ℕ × Bool)) :
    crossColour c (ξ.map fun p => (σ p.1,p.2)) = crossColour (fun e => c (σ e)) ξ := by
  induction ξ with
  | nil => rfl
  | cons p ξ ih =>
      simp only [List.map_cons,crossColour,List.flatMap_cons] at *
      rw [ih]
      simp [portColour]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The genuine mates of the passages of the two strands on the letters of a word (Theorem 14.1). -/
def MatesOn (W : Word) : Prop :=
  ∀ s, ∀ x ∈ W, ∀ j i a b, T.pass s (x.1,!x.2) j i a b = T.pass s x i j b a

/-- **The passage of the concatenated word of the crossings is the chain of its strips** (Theorem 14.1):
`h^V_{u i}(c' ξ, c ξ)` is the crossing block of the crossings read with the wire of every crossed
ribbon reversed, `shoreCross (negCross ξ) i u c c'`. -/
theorem wordBlock_crossWord (s : Bool) (word : ℕ → Word) (c c' : ℕ → List ℕ) :
    ∀ (ξ : List (ℕ × Bool)) (i u : ℕ), i < T.q → u < T.q →
      (∀ e ∈ ξ.map Prod.fst, T.MatesOn (word e)) →
      (∀ e ∈ ξ.map Prod.fst, (c e).length = (word e).length ∧ (c' e).length = (word e).length) →
      wordBlock T.q (T.pass s) (crossWord word ξ) u i (crossColour c' ξ) (crossColour c ξ) =
        T.shoreCross s word (negCross ξ) i u c c'
  | [], i, u, _, _, _, _ => by
      simp only [crossWord,crossColour,List.flatMap_nil,wordBlock,negCross,List.map_nil,shoreCross]
      by_cases e : u = i
      · simp [e]
      · simp [e,Ne.symm e]
  | (e,b) :: ξ, i, u, hi, hu, mates, len => by
      have lenE := len e (by simp)
      have lenRest : ∀ e' ∈ ξ.map Prod.fst, (c e').length = (word e').length ∧ (c' e').length = (word e').length :=
        fun e' he' => len e' (by simp [he'])
      rw [show crossWord word ((e,b) :: ξ) = portWord word (e,b) ++ crossWord word ξ by simp [crossWord],
        show crossColour c ((e,b) :: ξ) = portColour c (e,b) ++ crossColour c ξ by simp [crossColour],
        show crossColour c' ((e,b) :: ξ) = portColour c' (e,b) ++ crossColour c' ξ by simp [crossColour]]
      have lenPart : ∀ d : ℕ → List ℕ, (d e).length = (word e).length →
          (portColour d (e,b)).length = (portWord word (e,b)).length := by
        intro d ld
        cases b <;> simp [portColour,portWord,WordNode.dualWord,ld]
      rw [wordBlock_append T.q (T.pass s) (crossWord word ξ) u (crossColour c' ξ) (crossColour c ξ)
        (portWord word (e,b)) i (portColour c' (e,b)) (portColour c (e,b)) hi (lenPart c' lenE.2) (lenPart c lenE.1)]
      simp only [negCross,List.map_cons,shoreCross]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [wordBlock_crossWord s word c c' ξ x.val u x.isLt hu (fun e' he' => mates e' (by simp [he'])) lenRest]
      congr 1
      cases b
      · simp [portWord,portColour]
      · simp only [Bool.not_true,portWord,portColour,↓reduceIte,Bool.false_eq_true]
        exact wordBlock_dualWord T.q (T.pass s) (word e) (fun y hy j i a b => mates e (by simp) s y hy j i a b)
          x.val i (c' e) (c e) x.isLt hi lenE.2 lenE.1

end ReplayTable

/-- **A grouping junction as an owner** (for Lemma 14.13): the genuine cup of the word at `w` on the two empty
vacuum factors at `e₀`. -/
def junctionRecipe (e₀ w : ℕ) : Expr := .comp (.tensor (.identity e₀) (.identity e₀)) (.cup w)

/-- The junction recipe evaluates as the cup on its word. -/
theorem junctionRecipe_eval {K : Type} [CommRing K] (A : Alphabet K) (ws : WordProgram) (e₀ w : ℕ)
    (empty : ws.word e₀ = []) (o : List ℕ) :
    (junctionRecipe e₀ w).eval A ws o [] = (Expr.cup w).eval A ws o [] := by
  simp [junctionRecipe,Expr.eval,Expr.tgt,Expr.src,empty,sumOver]

/-- **The bundling junction** of the crossings `ξ` (Lemma 14.23): the genuine cup of the concatenated word
(at the address `w`), sending the bundle `B` and reading the outside parts of the crossed ribbons,
each with the flag its strip gave it, in the plane order (against the order of the stem). -/
def bundleNode (e₀ w B : ℕ) (ξ : List (ℕ × Bool)) : MacroVertex :=
  (.inr (junctionRecipe e₀ w),(B,false) :: ξ.reverse.map (fun p => (p.1,!p.2)))

/-- **The unbundling junction** (Lemma 14.23): the genuine cup of the concatenated word, sending the leaf
parts `σ e` of the crossed ribbons in the order of the stem and reading the bundle `B'`. -/
def unbundleNode (e₀ w B' : ℕ) (σ : ℕ → ℕ) (ξ : List (ℕ × Bool)) : MacroVertex :=
  (.inr (junctionRecipe e₀ w),ξ.map (fun p => (σ p.1,p.2)) ++ [(B',true)])

section Junctions

variable {K : Type} [CommRing K] (A : Alphabet K) (ws : WordProgram) (word : ℕ → Word)

/-- The value of a cup is one exactly on mirrored outputs. -/
theorem cup_eval (w : ℕ) (o : List ℕ) :
    (Expr.cup w).eval A ws o [] =
      if o.drop (ws.word w).length = (o.take (ws.word w).length).reverse then 1 else 0 := by
  simp [Expr.eval]

/-- The outside parts in the plane order, each with the flag its strip gave it, read the reversed
index list of the crossings. -/
theorem flatMap_portColour_neg_reverse (c : ℕ → List ℕ) (ξ : List (ℕ × Bool)) :
    (ξ.reverse.map (fun p => (p.1,!p.2))).flatMap (portColour c) = (crossColour c ξ).reverse := by
  induction ξ with
  | nil => rfl
  | cons p ξ ih =>
      obtain ⟨e,b⟩ := p
      simp only [List.reverse_cons,List.map_append,List.flatMap_append,ih,List.map_cons,List.map_nil,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,crossColour,List.reverse_append]
      congr 1
      cases b <;> simp [portColour]

/-- The bundling junction is the delta `[c B = c ξ]`. -/
theorem vertexTensor_bundle (e₀ w B : ℕ) (ξ : List (ℕ × Bool)) (c : ℕ → List ℕ) (empty : ws.word e₀ = [])
    (len : (c B).length = (ws.word w).length) :
    vertexTensor A ws word c (bundleNode e₀ w B ξ) = if c B = crossColour c ξ then 1 else 0 := by
  unfold vertexTensor bundleNode
  simp only
  rw [junctionRecipe_eval A ws e₀ w empty,cup_eval]
  have ports : ((B,false) :: ξ.reverse.map (fun p => (p.1,!p.2))).flatMap (portColour c) =
      c B ++ (crossColour c ξ).reverse := by
    rw [List.flatMap_cons,flatMap_portColour_neg_reverse]
    simp [portColour]
  rw [ports,← len,List.drop_left,List.take_left]
  by_cases e : c B = crossColour c ξ
  · simp [e]
  · have : ¬((crossColour c ξ).reverse = (c B).reverse) := fun h => e (List.reverse_inj.mp h).symm
    simp [e,this]

/-- The unbundling junction is the delta `[c B' = c (σ ξ)]`. -/
theorem vertexTensor_unbundle (e₀ w B' : ℕ) (σ : ℕ → ℕ) (ξ : List (ℕ × Bool)) (c : ℕ → List ℕ)
    (empty : ws.word e₀ = [])
    (len : (crossColour c (ξ.map fun p => (σ p.1,p.2))).length = (ws.word w).length) :
    vertexTensor A ws word c (unbundleNode e₀ w B' σ ξ) =
      if c B' = crossColour c (ξ.map fun p => (σ p.1,p.2)) then 1 else 0 := by
  unfold vertexTensor unbundleNode
  simp only
  rw [junctionRecipe_eval A ws e₀ w empty,cup_eval]
  have ports : ((ξ.map fun p => (σ p.1,p.2)) ++ [(B',true)]).flatMap (portColour c) =
      crossColour c (ξ.map fun p => (σ p.1,p.2)) ++ (c B').reverse := by
    simp [crossColour,portColour]
  rw [ports,← len,List.drop_left,List.take_left]
  by_cases e : c B' = crossColour c (ξ.map fun p => (σ p.1,p.2))
  · simp [e]
  · have : ¬((c B').reverse = (crossColour c (ξ.map fun p => (σ p.1,p.2))).reverse) :=
      fun h => e (List.reverse_inj.mp h)
    simp [e,this]

end Junctions

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The bundled strip, summed over the bundle of the outside parts first. -/
private theorem bundle_region_aux (s : Bool) (ws : WordProgram) (word : ℕ → Word) (e₀ w B B' ℓ g : ℕ) (σ : ℕ → ℕ)
    (ξ : List (ℕ × Bool)) (c : ℕ → List ℕ) (i u : ℕ) (hi : i < T.q) (hu : u < T.q)
    (hw : ws.word w = crossWord word ξ) (empty : ws.word e₀ = []) (wB : word B = crossWord word ξ)
    (wB' : word B' = crossWord word ξ)
    (wℓ : word ℓ = [(T.L.strand s,false)]) (wg : word g = [(T.L.strand s,false)])
    (cℓ : c ℓ = [i]) (cg : c g = [u]) (BB' : B ≠ B') (Bℓ : B ≠ ℓ) (Bg : B ≠ g) (B'ℓ : B' ≠ ℓ) (B'g : B' ≠ g)
    (apart : ∀ e ∈ ξ.map Prod.fst, e ≠ B ∧ e ≠ B' ∧ σ e ≠ B ∧ σ e ≠ B')
    (mates : ∀ e ∈ ξ.map Prod.fst, T.MatesOn (word e))
    (valid : ∀ e ∈ ξ.map Prod.fst, Valid T.alphabet.dim (word e) (c e) ∧ Valid T.alphabet.dim (word e) (c (σ e))) :
    regionValue T.alphabet ws word [B,B'] [bundleNode e₀ w B ξ,stripNode (T.strip s) ℓ B' B g,unbundleNode e₀ w B' σ ξ] c =
      T.shoreCross s word (negCross ξ) i u c (fun e => c (σ e)) := by
  set V := crossWord word ξ with hV
  set X := crossColour c ξ with hX
  set X' := crossColour (fun e => c (σ e)) ξ with hX'
  have vX : Valid T.alphabet.dim V X := valid_crossColour _ word c ξ fun e he => (valid e he).1
  have vX' : Valid T.alphabet.dim V X' := valid_crossColour _ word (fun e => c (σ e)) ξ fun e he => (valid e he).2
  have readξ : ∀ (l l' : List ℕ), crossColour (Function.update (Function.update c B l) B' l') ξ = X := by
    intro l l'
    simp only [hX,crossColour]
    refine List.flatMap_congr fun p hp => ?_
    have ap := apart p.1 (List.mem_map_of_mem hp)
    simp only [portColour,Function.update_of_ne ap.2.1,Function.update_of_ne ap.1]
  have readσ : ∀ (l l' : List ℕ), crossColour (Function.update (Function.update c B l) B' l')
      (ξ.map fun p => (σ p.1,p.2)) = X' := by
    intro l l'
    rw [crossColour_map]
    simp only [hX',crossColour]
    refine List.flatMap_congr fun p hp => ?_
    have ap := apart p.1 (List.mem_map_of_mem hp)
    simp only [portColour,Function.update_of_ne ap.2.2.2,Function.update_of_ne ap.2.2.1]
  have lenX : X.length = V.length := (List.Forall₂.length_eq vX).symm
  unfold regionValue
  simp only [sumCol,wB,wB']
  have inner : ∀ l, Valid T.alphabet.dim V l → sumOver T.alphabet.dim V (fun l' =>
      ([bundleNode e₀ w B ξ,stripNode (T.strip s) ℓ B' B g,unbundleNode e₀ w B' σ ξ].map
        (vertexTensor T.alphabet ws word (Function.update (Function.update c B l) B' l'))).prod) =
      (if X = l then 1 else 0) * wordBlock T.q (T.pass s) V u i X' l := by
    intro l vl
    rw [← MagicBlocks.sumOver_delta T.alphabet.dim V X' vX' (fun l' => (if X = l then 1 else 0) * wordBlock T.q (T.pass s) V u i l' l)]
    refine sumOver_congr T.alphabet.dim V fun l' vl' => ?_
    set c₂ := Function.update (Function.update c B l) B' l' with hc₂
    have cB : c₂ B = l := by rw [hc₂,Function.update_of_ne BB',Function.update_self]
    have cB' : c₂ B' = l' := by rw [hc₂,Function.update_self]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [vertexTensor_bundle T.alphabet ws word e₀ w B ξ c₂ empty (by rw [cB,hw,List.Forall₂.length_eq vl]),
      vertexTensor_unbundle T.alphabet ws word e₀ w B' σ ξ c₂ empty
        (by rw [readσ,hw,← List.Forall₂.length_eq vX']),
      readξ,readσ,cB,cB']
    rw [vertexTensor_strip T ws word c₂ s ℓ B' B g V i u l' l wℓ wg wB' wB
      (by rw [hc₂,Function.update_of_ne (Ne.symm B'ℓ),Function.update_of_ne (Ne.symm Bℓ)]; exact cℓ)
      (by rw [hc₂,Function.update_of_ne (Ne.symm B'g),Function.update_of_ne (Ne.symm Bg)]; exact cg)
      cB' cB (List.Forall₂.length_eq vl').symm (List.Forall₂.length_eq vl).symm]
    by_cases e₁ : l = X <;> by_cases e₂ : l' = X' <;> simp [e₁,e₂,eq_comm]
  rw [sumOver_congr T.alphabet.dim V inner,MagicBlocks.sumOver_delta T.alphabet.dim V X vX]
  rw [T.wordBlock_crossWord s word c (fun e => c (σ e)) ξ i u hi hu mates fun e he =>
    ⟨(List.Forall₂.length_eq (valid e he).1).symm,(List.Forall₂.length_eq (valid e he).2).symm⟩]


/-- **The bundled strip of the crossings of a corner pass** (Theorem 14.1 and Lemmas 14.11 and 14.23): the
bundling junction of the crossings `ξ` sending the bundle `B'` of the outside parts, one strip of the
strand of `s` on the concatenated word from the leg `ℓ` (colour `i`) to the leg `g` (colour `u`), its port
`Y in` on the bundle `B` of the leaf parts and its port `Y out` on `B'`, and the unbundling junction from
`B` to the leaf parts `σ e`, summed over the bundles, are the chain of the stem strips,
`shoreCross (negCross ξ) i u c (c ∘ σ)`. -/
theorem bundle_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (e₀ w B B' ℓ g : ℕ) (σ : ℕ → ℕ)
    (ξ : List (ℕ × Bool)) (c : ℕ → List ℕ) (i u : ℕ) (hi : i < T.q) (hu : u < T.q)
    (hw : ws.word w = crossWord word ξ) (empty : ws.word e₀ = []) (wB : word B = crossWord word ξ)
    (wB' : word B' = crossWord word ξ)
    (wℓ : word ℓ = [(T.L.strand s,false)]) (wg : word g = [(T.L.strand s,false)])
    (cℓ : c ℓ = [i]) (cg : c g = [u]) (BB' : B ≠ B') (Bℓ : B ≠ ℓ) (Bg : B ≠ g) (B'ℓ : B' ≠ ℓ) (B'g : B' ≠ g)
    (apart : ∀ e ∈ ξ.map Prod.fst, e ≠ B ∧ e ≠ B' ∧ σ e ≠ B ∧ σ e ≠ B')
    (mates : ∀ e ∈ ξ.map Prod.fst, T.MatesOn (word e))
    (valid : ∀ e ∈ ξ.map Prod.fst, Valid T.alphabet.dim (word e) (c e) ∧ Valid T.alphabet.dim (word e) (c (σ e))) :
    regionValue T.alphabet ws word [B,B'] [bundleNode e₀ w B' ξ,stripNode (T.strip s) ℓ B B' g,unbundleNode e₀ w B σ ξ] c =
      T.shoreCross s word (negCross ξ) i u c (fun e => c (σ e)) := by
  rw [regionValue_perm_internal T.alphabet ws word _ (List.Perm.swap B' B []) (by simp [BB']) c]
  exact T.bundle_region_aux s ws word e₀ w B' B ℓ g σ ξ c i u hi hu hw empty wB' wB wℓ wg cℓ cg (Ne.symm BB') B'ℓ B'g Bℓ Bg
    (fun e he => ⟨(apart e he).2.1,(apart e he).1,(apart e he).2.2.2,(apart e he).2.2.1⟩) mates valid
end ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A chain of strips on one leg is one bundled strip** (Theorem 14.1 and Lemmas 14.11 and 14.23): the strips
`stemLinks σ ξ gs` of the strand of `s` from the leg `prev` (colour `i`) to the last leg (colour `u`),
summed over the inner legs, equal the bundling junction, one strip on the concatenated word of `ξ`
from `prev` to the last leg (`Y in` on the leaf bundle `B`, `Y out` on the outside bundle `B'`), and
the unbundling junction, summed over the two bundles. -/
theorem chainBundle_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (σ : ℕ → ℕ) (ξ : List (ℕ × Bool))
    (gs : List ℕ) (prev e₀ w B B' i u : ℕ) (c : ℕ → List ℕ) (hi : i < T.q) (hu : u < T.q)
    (ξne : ξ ≠ []) (len : ξ.length = gs.length) (ndg : (prev :: gs).Nodup)
    (apart : ∀ e ∈ ξ.map Prod.fst, e ∉ prev :: gs ∧ σ e ∉ prev :: gs)
    (nd : (ξ.map Prod.fst).Nodup) (σinj : ∀ e ∈ ξ.map Prod.fst, ∀ e' ∈ ξ.map Prod.fst, σ e = σ e' → e = e')
    (σapart : ∀ e ∈ ξ.map Prod.fst, ∀ e' ∈ ξ.map Prod.fst, σ e ≠ e')
    (wp : word prev = [(T.L.strand s,false)]) (wg : ∀ g ∈ gs, word g = [(T.L.strand s,false)])
    (wσ : ∀ e ∈ ξ.map Prod.fst, word (σ e) = word e)
    (valid : ∀ e ∈ ξ.map Prod.fst, Valid T.alphabet.dim (word e) (c e) ∧ Valid T.alphabet.dim (word e) (c (σ e)))
    (cp : c prev = [i]) (cu : c (gs.getLastD prev) = [u])
    (hw : ws.word w = crossWord word ξ) (empty : ws.word e₀ = []) (wB : word B = crossWord word ξ)
    (wB' : word B' = crossWord word ξ) (BB' : B ≠ B') (Bp : B ≠ prev) (Bg : B ≠ gs.getLastD prev) (B'p : B' ≠ prev) (B'g : B' ≠ gs.getLastD prev)
    (Bapart : ∀ e ∈ ξ.map Prod.fst, e ≠ B ∧ e ≠ B' ∧ σ e ≠ B ∧ σ e ≠ B')
    (mates : ∀ e ∈ ξ.map Prod.fst, T.MatesOn (word e)) :
    regionValue T.alphabet ws word gs.dropLast (linkNodes (T.strip s) prev (stemLinks σ ξ gs)) c =
      regionValue T.alphabet ws word [B,B']
        [bundleNode e₀ w B' ξ,stripNode (T.strip s) prev B B' (gs.getLastD prev),unbundleNode e₀ w B σ ξ] c := by
  have gsne : gs ≠ [] := by
    intro h; rw [h] at len; exact ξne (List.eq_nil_of_length_eq_zero len)
  have lastMem : gs.getLastD prev ∈ gs := by
    obtain ⟨g₀,gs₀,rfl⟩ := List.exists_cons_of_ne_nil gsne
    exact getLastD_mem_cons g₀ gs₀ prev
  rw [T.shoreStem_region s ws word σ u hu ξ gs prev i c ξne len ndg apart nd σinj σapart wp wg wσ valid cp cu,
    T.bundle_region s ws word e₀ w B B' prev (gs.getLastD prev) σ ξ c i u hi hu hw empty wB wB' wp (wg _ lastMem) cp cu BB' Bp Bg
      B'p B'g Bapart mates valid]
  exact T.shoreCross_congr s word c _ _ (negCross ξ) (fun e he => by
    rw [negCross_fst] at he; simp [relabel,he]) i u

end ReplayTable

end SymPlGH.Record.Direct
