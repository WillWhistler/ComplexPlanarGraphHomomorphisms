module

public import SymPlGH.Paper.Section14RecordDetachedReal
public import SymPlGH.Paper.Section14RecordKitWhite
public import SymPlGH.Even.Direct.Table.TableTransfer

/-!
# A closed tree of the kit read on the strings of the wires (Lemma 14.22)

A tree of the diagram (`CTree`) lives on the wire types of the kit at the matrix of the datum; each wire type is a
string of wires. Read on the wires, the tree is a tree of `GTree` (`ctreeG`), whose contour string is the dual of the
expansion of the contour of the tree (`ctreeG_word`), with the equality tensors read in the opposite order and every
crossing by a string `W` read as the crossing by the dual of its expansion. The value of the tree at the colour of
its root is the value of its vector at the reversed expansion of its index list (`ctreeG_val`), and the value of the
closed tree is the vector `ψ` of Lemma 14.22 (`ctreeG_closed`).

Lemma 14.22.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Decision.Even.Open
  SymPlGH.Decision.Even.Exist
open SymPlGH.Decision.Even.Cert (dimsOf)
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

variable (B : KitBlocks X) (s : Bool)

mutual
/-- **A tree of the kit read on the wires.** -/
def ctreeG : CTree → GTree
  | .copy cs => cforestG cs .unit
  | .strip W _ _ c => .strip (WordNode.dualWord (expandW B.wl W)) (ctreeG c)
  | .decoder d _ => .dec (B.label s d) (B.wl (B.block s d))
  | .leaf _ => .unit

/-- The trees of a forest read on the wires, in the opposite order, in front of `acc`. -/
def cforestG : CForest → GTree → GTree
  | .nil, acc => acc
  | .cons t rest, acc => cforestG rest (.prod (ctreeG t) acc)
end

mutual
/-- A closed tree with its legs fitting its strings: every crossing has as many legs on each side as letters, every
readout one leg and a listed readout of the side, and there is no leaf. -/
def ctreeFits : CTree → Prop
  | .copy cs => cforestFits cs
  | .strip W a b c => a.length = W.length ∧ b.length = W.length ∧ ctreeFits c
  | .decoder d a => a.length = 1 ∧ d ∈ B.decs s
  | .leaf _ => False

/-- A closed forest with its legs fitting its strings. -/
def cforestFits : CForest → Prop
  | .nil => True
  | .cons t rest => ctreeFits t ∧ cforestFits rest
end

/-- The strand data of the kit at the side `s`. -/
abbrev Ks : StrandKit := (kit B).strand s

mutual
theorem ctreeG_word : ∀ t : CTree,
    (ctreeG B s t).word = WordNode.dualWord (expandW B.wl (t.word (Ks B s)))
  | .copy cs => by
      simp only [ctreeG, CTree.word]
      rw [cforestG_word cs .unit]
      simp [GTree.word]
  | .strip W _ _ c => by
      simp only [ctreeG, CTree.word, GTree.word, Section14RecordKit.expandW_append, Section14RecordKit.expandW_dualWord, WordNode.dualWord_append,
        dualWord_dualWord_eq, ctreeG_word c, List.append_assoc]
  | .decoder d _ => by
      simp [ctreeG, CTree.word, GTree.word, Ks, OpenKit.strand, kit, expandW, wholeWord, dualWord_dualWord_eq]
  | .leaf _ => by simp [ctreeG, CTree.word, GTree.word, expandW, WordNode.dualWord]

theorem cforestG_word : ∀ (cs : CForest) (acc : GTree),
    (cforestG B s cs acc).word = WordNode.dualWord (expandW B.wl (cs.word (Ks B s))) ++ acc.word
  | .nil, acc => by simp [cforestG, CForest.word, expandW, WordNode.dualWord]
  | .cons t rest, acc => by
      simp only [cforestG, CForest.word]
      rw [cforestG_word rest, GTree.word, ctreeG_word t, Section14RecordKit.expandW_append, WordNode.dualWord_append,
        List.append_assoc]
end

mutual
theorem ctree_legs_length : ∀ t : CTree, ctreeFits B s t → t.legs.length = (t.word (Ks B s)).length
  | .copy cs, h => cforest_legs_length cs h
  | .strip W a b c, ⟨ha, hb, hc⟩ => by
      simp [CTree.legs, CTree.word, ha, hb, ctree_legs_length c hc, SymPlGH.Record.Direct.length_dualWord]
  | .decoder d a, ⟨ha, _⟩ => by simp [CTree.legs, CTree.word, ha, Ks, OpenKit.strand, kit]
  | .leaf _, h => absurd h id

theorem cforest_legs_length : ∀ cs : CForest, cforestFits B s cs → cs.legs.length = (cs.word (Ks B s)).length
  | .nil, _ => rfl
  | .cons t rest, ⟨ht, hr⟩ => by
      simp [CForest.legs, CForest.word, ctree_legs_length t ht, cforest_legs_length rest hr]
end

mutual
theorem ctreeG_good : ∀ t : CTree, ctreeFits B s t → (ctreeG B s t).Good (𝕋) s
  | .copy cs, h => cforestG_good cs h .unit trivial
  | .strip W _ _ c, ⟨_, _, hc⟩ => by
      refine ⟨forall_dualWord_fst (expandW_old B W), ?_, ctreeG_good c hc⟩
      rw [← Section14RecordKit.expandW_dualWord]
      exact expandW_based B _
  | .decoder d _, ⟨_, hd⟩ => ⟨B.labelMem s d hd, B.old _⟩
  | .leaf _, h => absurd h id

theorem cforestG_good : ∀ cs : CForest, cforestFits B s cs → ∀ acc : GTree, acc.Good (𝕋) s →
    (cforestG B s cs acc).Good (𝕋) s
  | .nil, _, _, h => h
  | .cons t rest, ⟨ht, hr⟩, acc, h => cforestG_good rest hr _ ⟨ctreeG_good t ht, h⟩
end

/-- The index list on the wires of an index list of a string of wire types: its expansion, reversed. -/
def wireIdx (W : Word) (o : List ℕ) : List ℕ := (expandI (routeLetters X).dim B.wl W o).reverse

theorem length_wireIdx {W : Word} {o : List ℕ} (h : o.length = W.length) :
    (wireIdx B W o).length = (WordNode.dualWord (expandW B.wl W)).length := by
  rw [wireIdx, List.length_reverse, length_expandI W o h, SymPlGH.Record.Direct.length_dualWord]

theorem wireIdx_append {U V : Word} {a b : List ℕ} (h : a.length = U.length) :
    wireIdx B (U ++ V) (a ++ b) = wireIdx B V b ++ wireIdx B U a := by
  rw [wireIdx, Section14RecordKit.expandI_append U V a b h, List.reverse_append]
  rfl

mutual
/-- **The value of a tree of the kit is the value of its vector on the wires**, at the reversed expansion of its
index list. -/
theorem ctreeG_val : ∀ t : CTree, ctreeFits B s t → ∀ (p : ℕ), p < (𝕋).q → ∀ (κ' ℓ : ℕ → ℕ),
    CTree.val (Ks B s) t p κ' ℓ =
      (routeLetters X).K.complexEmbedding ((ctreeG B s t).state (𝕋) s (wireIdx B (t.word (Ks B s)) (t.legs.map ℓ)) p)
  | .copy cs, h, p, hp, κ', ℓ => by
      have e := cforestG_val cs h .unit [] p hp κ' ℓ
      simp only [GTree.state, map_one, mul_one, List.append_nil] at e
      exact e.symm
  | .strip W a b c, ⟨ha, hb, hc⟩, p, hp, κ', ℓ => by
      have la : (a.map ℓ).length = (WordNode.dualWord W).length := by
        rw [List.length_map, ha, SymPlGH.Record.Direct.length_dualWord]
      have lc : (c.legs.map ℓ).length = (c.word (Ks B s)).length := by
        rw [List.length_map, ctree_legs_length B s c hc]
      have lb : (b.map ℓ).length = W.length := by rw [List.length_map, hb]
      simp only [CTree.val, CTree.word, CTree.legs, List.map_append, ctreeG]
      rw [wireIdx_append B la, wireIdx_append B lc, List.append_assoc]
      have l1 : (wireIdx B W (b.map ℓ)).length = (WordNode.dualWord (expandW B.wl W)).length := length_wireIdx B lb
      have l3 : (wireIdx B (WordNode.dualWord W) (a.map ℓ)).length =
          (WordNode.dualWord (expandW B.wl W)).length := by
        rw [length_wireIdx B la, Section14RecordKit.expandW_dualWord, SymPlGH.Record.Direct.length_dualWord,
          SymPlGH.Record.Direct.length_dualWord]
      obtain ⟨e₁, e₂, e₃⟩ := strip_parts _ (wireIdx B (c.word (Ks B s)) (c.legs.map ℓ)) _ l1 l3
      simp only [GTree.state, ReplayTable.stripLeg, e₁, e₂, e₃, map_sum, map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ctreeG_val c hc i.val i.isLt κ' ℓ]
      congr 1
      have mateC : ∀ c', ∀ x ∈ B.wl c', ∀ j i u v, tableBlocksC (routeLetters X) s (x.1, !x.2) j i u v =
          tableBlocksC (routeLetters X) s x i j v u := fun c' x hx => mate_C (routeLetters X) s x (B.old c' x hx)
      have hra : (a.map ℓ).reverse.length = W.length := by rw [List.length_reverse, List.length_map, ha]
      show wordBlock (𝕋).q (wholeBlocks (routeLetters X).dim B.wl q (tableBlocksC (routeLetters X) s)) W p i.val
        (a.map ℓ).reverse (b.map ℓ) = _
      refine (wholeBlocks_word (dimE := (routeLetters X).dim) (n := q) (tableBlocksC (routeLetters X) s) mateC W p
        i.val _ _ hp i.isLt hra lb).trans ?_
      rw [show tableBlocksC (routeLetters X) s = mapBlocks (routeLetters X).K.complexEmbedding ((𝕋).pass s) from rfl,
        ← map_wordBlock]
      congr 1
      have eA : expandI (routeLetters X).dim B.wl (WordNode.dualWord W) (a.map ℓ) =
          (expandI (routeLetters X).dim B.wl W (a.map ℓ).reverse).reverse := by
        rw [← Section14RecordKit.expandI_dualWord W (a.map ℓ).reverse hra, List.reverse_reverse]
      have mate : ∀ x ∈ expandW B.wl W, ∀ j i a b, (𝕋).pass s (x.1, !x.2) j i a b = (𝕋).pass s x i j b a :=
        fun x hx => (𝕋).mate s x (expandW_old B W x hx)
      simp only [wireIdx, eA, List.reverse_reverse]
      rw [wordBlock_dualWord (𝕋).q ((𝕋).pass s) (expandW B.wl W) mate i.val p
        (expandI (routeLetters X).dim B.wl W (b.map ℓ)) (expandI (routeLetters X).dim B.wl W (a.map ℓ).reverse)
        i.isLt hp (length_expandI W _ lb) (length_expandI W _ hra)]
      rfl
  | .decoder d a, ⟨ha, hd⟩, p, hp, κ', ℓ => by
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ha
      simp only [CTree.val, CTree.word, CTree.legs, ctreeG, GTree.state, List.map_cons, List.map_nil]
      show B.decEntry s d p [ℓ x] = _
      simp [KitBlocks.decEntry, wireIdx, expandI, wholeIdx, Ks, OpenKit.strand, kit, PhysicalLabels.strand]
  | .leaf _, h, _, _, _, _ => absurd h id

/-- The forest form, in front of a tree `acc` on the index list `v`. -/
theorem cforestG_val : ∀ cs : CForest, cforestFits B s cs → ∀ (acc : GTree) (v : List ℕ) (p : ℕ), p < (𝕋).q →
    ∀ (κ' ℓ : ℕ → ℕ),
    (routeLetters X).K.complexEmbedding
        ((cforestG B s cs acc).state (𝕋) s (wireIdx B (cs.word (Ks B s)) (cs.legs.map ℓ) ++ v) p) =
      CForest.val (Ks B s) cs p κ' ℓ * (routeLetters X).K.complexEmbedding (acc.state (𝕋) s v p)
  | .nil, _, acc, v, p, _, κ', ℓ => by
      simp [cforestG, CForest.word, CForest.legs, CForest.val, wireIdx, expandI]
  | .cons t rest, ⟨ht, hr⟩, acc, v, p, hp, κ', ℓ => by
      have lt : (t.legs.map ℓ).length = (t.word (Ks B s)).length := by
        rw [List.length_map, ctree_legs_length B s t ht]
      simp only [cforestG, CForest.word, CForest.legs, CForest.val, List.map_append]
      rw [wireIdx_append B lt, List.append_assoc, cforestG_val rest hr _ _ p hp κ' ℓ]
      have lw : (wireIdx B (t.word (Ks B s)) (t.legs.map ℓ)).length = (ctreeG B s t).word.length := by
        rw [length_wireIdx B lt, ctreeG_word]
      simp only [GTree.state, ← lw, List.take_left, List.drop_left, map_mul]
      rw [← ctreeG_val t ht p hp κ' ℓ]
      ring
end

/-- **The value of the closed tree is the vector `ψ` of Lemma 14.22**, read in `ℂ`. -/
theorem ctreeG_closed (t : CTree) (h : ctreeFits B s t) (κ' ℓ : ℕ → ℕ) :
    ∑ p : Fin (kit B).q, CTree.val (Ks B s) t p.val κ' ℓ =
      (routeLetters X).K.complexEmbedding ((ctreeG B s t).psi (𝕋) s (wireIdx B (t.word (Ks B s)) (t.legs.map ℓ))) := by
  rw [GTree.psi, map_sum]
  exact Finset.sum_congr rfl fun p _ => ctreeG_val B s t h p.val p.isLt κ' ℓ

mutual
/-- A well-formed closed tree with the listed readouts of the side fits its strings. -/
theorem ctreeFits_of : ∀ (letters : List ℕ) (t : CTree), t.WF (Ks B s) letters → t.DecsIn (B.decs s) →
    t.leaves = [] → ctreeFits B s t
  | letters, .copy cs, hw, hd, hl => cforestFits_of letters cs hw hd hl
  | letters, .strip W a b c, ⟨ha, hb, _, hc⟩, hd, hl => ⟨ha, hb, ctreeFits_of letters c hc hd hl⟩
  | _, .decoder d a, hw, hd, _ => ⟨by simpa [CTree.WF, Ks, OpenKit.strand, kit] using hw, hd⟩
  | _, .leaf _, _, _, hl => by simp [CTree.leaves] at hl

theorem cforestFits_of : ∀ (letters : List ℕ) (cs : CForest), cs.WF (Ks B s) letters → cs.DecsIn (B.decs s) →
    cs.leaves = [] → cforestFits B s cs
  | _, .nil, _, _, _ => trivial
  | letters, .cons t rest, ⟨hwt, hwr⟩, ⟨hdt, hdr⟩, hl => by
      simp only [CForest.leaves, List.append_eq_nil_iff] at hl
      exact ⟨ctreeFits_of letters t hwt hdt hl.1, cforestFits_of letters rest hwr hdr hl.2⟩
end

/-- A valid index list of a string of wire types gives a valid index list of the wires. -/
theorem valid_wireIdx {W : Word} {o : List ℕ} (h : Valid (kit B).dim W o) :
    Valid (𝕋).old.dim (WordNode.dualWord (expandW B.wl W)) (wireIdx B W o) :=
  valid_dualWord_reverse (valid_expandI (dimE := (routeLetters X).dim) h)

end Route

end SymPlGH.Paper.Section14Record
