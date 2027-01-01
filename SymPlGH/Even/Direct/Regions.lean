module

public import SymPlGH.Even.Direct.PassageAlgebra
public import SymPlGH.Even.Direct.White.WhiteBigonShape

/-!
# Regions of the drawing and strip coupons

See Section 14.

Every move of Lemma 14.22 replaces a region of the drawing by another with the same boundary
ribbons. The calculus of such replacements:

* `regionValue`: the contraction of a list of nodes over a list of internal ribbons, at an
  assignment of the other ribbons; `macroDenote` is the region value of all nodes over all
  ribbons (`macroDenote_eq_regionValue`).
* `regionValue_congr_word`: the value reads the words only on internal and port ribbons.
* `regionValue_replace`: **substitution inside a region**: replacing a sub-region by `λ`
  times another at every valid assignment of its boundary multiplies the value by `λ`.
* `macroDenote_rename`: renaming the ribbons of a drawing injectively keeps its value.

A **strip** is the passage `p_Y` of a whole old word `Y` through a
root edge of the strand of one shore; on the drawing it is a coupon of the replay table
(`ReplayTable.strip s`) with the four ports `[leg in, Y in, Y out, leg out]`.

* `stripNode`, `vertexTensor_strip`: the tensor of a strip at an assignment is the block
  `h^Y_{j i}(y, y')` of the passage of `Y` (`wordBlock`), input colour `i` on the leg in and output
  colour `j` on the leg out, the old wire entering at `Y out` (index `y'`) and leaving at `Y in` (index `y`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The strand letter of a shore (`false` the shore L, strand `A_L`). -/
def PhysicalLabels.strand (L : PhysicalLabels) (s : Bool) : ℕ := if s then L.strandR else L.strandL

/-- A strip node with ports `[leg in, Y in, leg out, Y out]`: in this cyclic order the old wire
crosses the leg, so that a strip is a plane crossing of the stem (Section 14). Every port of a node is an
output; the port `Y out` is read flagged, the genuine bend of the input of the passage, so that the old
wire enters the strip at `Y out` and leaves it at `Y in`, and the two ends of every old wire carry
opposite flags (`Macro.OppositeEnds`). -/
def stripNode (label legIn yIn yOut legOut : ℕ) : MacroVertex :=
  (.inl label,[(legIn,false),(yIn,false),(legOut,false),(yOut,true)])

/-- A valid assignment has the length of the word. -/
theorem valid_length {dim : ℕ → ℕ} {W : Word} {l : List ℕ} (valid : Valid dim W l) : l.length = W.length :=
  (List.Forall₂.length_eq valid).symm

/-- The entry of a strip coupon on its port word `[a] Y [a] Y^v`, the `Y out` indices reversed: the
output index on `Y in`, the input index on `Y out`. -/
theorem stripEntry_eq {K : Type} [CommRing K] (n : ℕ) (h : Blocks K) (a : Letter) (Y : Word) (i j : ℕ)
    (y y' : List ℕ) (ly : y.length = Y.length) (ly' : y'.length = Y.length) :
    ReplayTable.stripEntry n h ([a] ++ (Y ++ ([a] ++ WordNode.dualWord Y))) ([i] ++ (y ++ ([j] ++ y'.reverse))) =
      wordBlock n h Y j i y y' := by
  have dl : (WordNode.dualWord Y).length = Y.length := by simp [WordNode.dualWord]
  have m : (([a] ++ (Y ++ ([a] ++ WordNode.dualWord Y))).length - 2) / 2 = Y.length := by
    simp only [List.length_append,List.length_singleton,dl]
    omega
  have readY : (([a] ++ (Y ++ ([a] ++ WordNode.dualWord Y))).drop 1).take Y.length = Y := by simp
  have rest1 : (y ++ j :: y'.reverse).drop Y.length = j :: y'.reverse := by
    rw [← ly,List.drop_left]
  have rest2 : (y ++ j :: y'.reverse).drop (Y.length + 1) = y'.reverse := by
    rw [← ly]
    simp
  have rest3 : (y ++ j :: y'.reverse).take Y.length = y := by
    rw [← ly,List.take_left]
  unfold ReplayTable.stripEntry
  dsimp only
  rw [m,readY]
  simp only [List.cons_append,List.nil_append]
  rw [rest1,rest2,rest3,List.reverse_reverse]
  rfl

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The coupon of a strip label is its strip entry. -/
theorem alphabet_coupon_strip (s : Bool) (U V : Word) (o i : List ℕ) :
    T.alphabet.coupon (T.strip s) U V o i = stripEntry T.q (T.pass s) V o := by
  cases s
  · simp [alphabet]
  · simp [alphabet,T.stripDistinct.1.symm]

/-- **The tensor of a strip** (Section 14): at colours `i` on the leg in and `j` on
the leg out and index lists `y`, `y'` of the word `Y` on the two `Y` ribbons, the strip of the
shore `s` is the block `h^Y_{j i}(y, y')` of the passage of `Y` (the wire enters at `Y out`):
the output index `y` on `Y in`, the input index `y'` on `Y out`. -/
theorem vertexTensor_strip (ws : WordProgram) (word : ℕ → Word) (c : ℕ → List ℕ) (s : Bool)
    (legIn yIn yOut legOut : ℕ) (Y : Word) (i j : ℕ) (y y' : List ℕ)
    (wIn : word legIn = [(T.L.strand s,false)]) (wOut : word legOut = [(T.L.strand s,false)])
    (wY : word yIn = Y) (wY' : word yOut = Y)
    (ci : c legIn = [i]) (cj : c legOut = [j]) (cy : c yIn = y) (cy' : c yOut = y')
    (ly : y.length = Y.length) (ly' : y'.length = Y.length) :
    vertexTensor T.alphabet ws word c (stripNode (T.strip s) legIn yIn yOut legOut) =
      wordBlock T.q (T.pass s) Y j i y y' := by
  unfold vertexTensor stripNode
  simp only [List.flatMap_cons,List.flatMap_nil,portWord,portColour,Bool.false_eq_true,↓reduceIte,
    List.append_nil,wIn,wOut,wY,wY',ci,cj,cy,cy']
  rw [alphabet_coupon_strip]
  exact stripEntry_eq T.q (T.pass s) _ Y i j y y' ly ly'

end ReplayTable

/-! ## The region calculus -/

section Region

variable {K : Type} [CommRing K] (A : Alphabet K)

/-- **The value of a region** (for Lemma 14.13): the contraction of the nodes `R` over the
internal ribbons `I`, at the assignment `c` of the other ribbons. -/
def regionValue (ws : WordProgram) (word : ℕ → Word) (I : List ℕ) (R : List MacroVertex) (c : ℕ → List ℕ) : K :=
  sumCol A.dim word I (fun c' => (R.map (vertexTensor A ws word c')).prod) c

/-- The tensor of a node reads the word only at its ports. -/
theorem vertexTensor_congr_word (ws : WordProgram) (word word' : ℕ → Word) (c : ℕ → List ℕ) (v : MacroVertex)
    (same : ∀ port ∈ v.2, word' port.1 = word port.1) :
    vertexTensor A ws word' c v = vertexTensor A ws word c v := by
  have words : v.2.flatMap (portWord word') = v.2.flatMap (portWord word) :=
    List.flatMap_congr fun port member => by simp only [portWord,same port member]
  unfold vertexTensor
  rw [words]

/-- A region reads the words only on its internal ribbons and at its ports. -/
theorem regionValue_congr_word (ws : WordProgram) (word word' : ℕ → Word) (I : List ℕ) (R : List MacroVertex)
    (same : ∀ e, e ∈ I ∨ e ∈ portList R → word' e = word e) (c : ℕ → List ℕ) :
    regionValue A ws word' I R c = regionValue A ws word I R c := by
  unfold regionValue
  rw [sumCol_congr_word A.dim word word' I (fun e h => same e (Or.inl h))]
  congr 1
  funext c'
  congr 1
  refine List.map_congr_left fun v hv => vertexTensor_congr_word A ws word word' c' v fun port hport => ?_
  exact same _ (Or.inr (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hport⟩))

/-- The value of a region does not depend on the order of its nodes. -/
theorem regionValue_perm_nodes (ws : WordProgram) (word : ℕ → Word) (I : List ℕ) {R R' : List MacroVertex}
    (perm : R.Perm R') (c : ℕ → List ℕ) :
    regionValue A ws word I R c = regionValue A ws word I R' c := by
  unfold regionValue
  congr 1
  funext c'
  exact (perm.map _).prod_eq

/-- The value of a region does not depend on the order of its internal ribbons. -/
theorem regionValue_perm_internal (ws : WordProgram) (word : ℕ → Word) {I I' : List ℕ} (R : List MacroVertex)
    (perm : I.Perm I') (distinct : I.Nodup) (c : ℕ → List ℕ) :
    regionValue A ws word I R c = regionValue A ws word I' R c :=
  sumCol_perm A.dim word perm distinct _ c

/-- A constant factor leaves the sum. -/
theorem sumCol_const_mul (dim : ℕ → ℕ) (word : ℕ → Word) (es : List ℕ) (lam : K) (f : (ℕ → List ℕ) → K)
    (c : ℕ → List ℕ) : sumCol dim word es (fun c' => lam * f c') c = lam * sumCol dim word es f c :=
  sumCol_mul_left dim word es (fun _ => lam) f (fun _ _ _ _ => rfl) c

/-- **Substitution inside a region** (Section 14). The region `R ++ R₂` over `I ++ J` and the
region `R ++ R₂'` over `I ++ J'`: the nodes `R` avoid the ribbons `J` and `J'`; if `R₂` over
`J` is `λ` times `R₂'` over `J'` at every assignment valid on `B` and `I`, the two regions differ
by `λ` at every assignment valid on `B`. -/
theorem regionValue_replace (ws : WordProgram) (word : ℕ → Word) (B I J J' : List ℕ)
    (R R₂ R₂' : List MacroVertex) (lam : K) (distinctI : I.Nodup)
    (away : ∀ v ∈ R, ∀ e, e ∈ J ∨ e ∈ J' → e ∉ v.2.map Prod.fst)
    (local_ : ∀ c : ℕ → List ℕ, (∀ e, e ∈ B ∨ e ∈ I → Valid A.dim (word e) (c e)) →
      regionValue A ws word J R₂ c = lam * regionValue A ws word J' R₂' c)
    (c : ℕ → List ℕ) (valid : ∀ e ∈ B, Valid A.dim (word e) (c e)) :
    regionValue A ws word (I ++ J) (R ++ R₂) c = lam * regionValue A ws word (I ++ J') (R ++ R₂') c := by
  unfold regionValue
  rw [sumCol_append,sumCol_append,← sumCol_const_mul]
  refine sumCol_congr A.dim word I distinctI _ _ _ fun c' validI outside => ?_
  simp only [List.map_append,List.prod_append]
  have restOut : ∀ (L : List ℕ), (∀ e ∈ L, e ∈ J ∨ e ∈ J') → ∀ c e l, e ∈ L →
      (R.map (vertexTensor A ws word (Function.update c e l))).prod = (R.map (vertexTensor A ws word c)).prod :=
    fun L inL c e l member => prod_update A ws word R c e l fun v hv => away v hv e (inL e member)
  rw [sumCol_mul_left A.dim word J _ _ (restOut J fun e h => Or.inl h),
    sumCol_mul_left A.dim word J' _ _ (restOut J' fun e h => Or.inr h)]
  have validC : ∀ e, e ∈ B ∨ e ∈ I → Valid A.dim (word e) (c' e) := by
    intro e member
    by_cases inI : e ∈ I
    · exact validI e inI
    · rcases member with inB | inI'
      · rw [outside e inI]
        exact valid e inB
      · exact absurd inI' inI
  change _ * regionValue A ws word J R₂ c' = lam * (_ * regionValue A ws word J' R₂' c')
  rw [local_ c' validC]
  ring

end Region

/-! ## Renaming ribbons -/

section Rename

variable {K : Type} [CommRing K] (A : Alphabet K) (σ : ℕ → ℕ)

/-- Rename the ribbons at the ports of a node. -/
def renameNode (v : MacroVertex) : MacroVertex := (v.1,v.2.map fun p => (σ p.1,p.2))

/-- Rename the ribbons of a drawing (the word program and the nodes are kept). -/
def Macro.rename (m : Macro) : Macro := (m.1,(m.2.1.map fun r => (σ r.1,r.2),m.2.2.map (renameNode σ)))

variable {σ}

/-- Looking up a renamed key in a renamed table is looking up the key. -/
theorem lookup_rename (inj : Function.Injective σ) (l : List (ℕ × ℕ)) (e : ℕ) :
    (l.map fun r => (σ r.1,r.2)).lookup (σ e) = l.lookup e := by
  induction l with
  | nil => rfl
  | cons r rest ih =>
      obtain ⟨k,v⟩ := r
      by_cases same : e = k
      · subst same
        simp [List.lookup]
      · have differ : (σ e == σ k) = false := beq_false_of_ne fun h => same (inj h)
        have differ' : (e == k) = false := beq_false_of_ne same
        simp only [List.map_cons,List.lookup,differ,differ',ih]

/-- Renaming moves the ribbon words with the names. -/
theorem macroWord_rename (inj : Function.Injective σ) (m : Macro) (e : ℕ) :
    macroWord (m.rename σ) (σ e) = macroWord m e := by
  unfold macroWord Macro.rename
  simp only [lookup_rename inj]

/-- Renaming a node with the renamed words and colours keeps its tensor. -/
theorem vertexTensor_rename (ws : WordProgram) (word word' : ℕ → Word) (c c' : ℕ → List ℕ) (v : MacroVertex)
    (words : ∀ e, word' (σ e) = word e) (colours : ∀ e, c' (σ e) = c e) :
    vertexTensor A ws word' c' (renameNode σ v) = vertexTensor A ws word c v := by
  have pw : (renameNode σ v).2.flatMap (portWord word') = v.2.flatMap (portWord word) := by
    simp only [renameNode,List.flatMap_map]
    exact List.flatMap_congr fun p _ => by simp only [portWord,words]
  have pc : (renameNode σ v).2.flatMap (portColour c') = v.2.flatMap (portColour c) := by
    simp only [renameNode,List.flatMap_map]
    exact List.flatMap_congr fun p _ => by simp only [portColour,colours]
  unfold vertexTensor
  rw [pw,pc]
  rfl

/-- The column sum over renamed ribbons with the renamed colours is the column sum. -/
theorem sumCol_rename (inj : Function.Injective σ) (dim : ℕ → ℕ) (word word' : ℕ → Word)
    (words : ∀ e, word' (σ e) = word e) (f : (ℕ → List ℕ) → K) (g : (ℕ → List ℕ) → K)
    (fg : ∀ c c' : ℕ → List ℕ, (∀ e, c' (σ e) = c e) → g c' = f c) (es : List ℕ) :
    ∀ c c' : ℕ → List ℕ, (∀ e, c' (σ e) = c e) → sumCol dim word' (es.map σ) g c' = sumCol dim word es f c := by
  induction es with
  | nil => exact fun c c' h => fg c c' h
  | cons e es ih =>
      intro c c' h
      simp only [List.map_cons,sumCol,words]
      congr 1
      funext l
      refine ih _ _ fun x => ?_
      by_cases same : x = e
      · subst same
        simp
      · rw [Function.update_of_ne (fun h' => same (inj h')),Function.update_of_ne same,h]

/-- **Renaming the ribbons injectively keeps the value.** -/
theorem macroDenote_rename (inj : Function.Injective σ) (m : Macro) :
    macroDenote A (m.rename σ) = macroDenote A m := by
  unfold macroDenote netValue
  have names : (m.rename σ).2.1.map Prod.fst = (m.2.1.map Prod.fst).map σ := by
    simp [Macro.rename]
  rw [names]
  refine sumCol_rename inj A.dim (macroWord m) (macroWord (m.rename σ)) (macroWord_rename inj m) _ _ ?_ _ _ _
    fun _ => rfl
  intro c c' h
  simp only [Macro.rename,List.map_map]
  congr 1
  exact List.map_congr_left fun v _ =>
    vertexTensor_rename A m.1 (macroWord m) (macroWord (m.rename σ)) c c' v (macroWord_rename inj m) h

end Rename

end SymPlGH.Record.Direct
