module

public import SymPlGH.Paper.Section14RecordDetachedBridge
public import SymPlGH.Paper.Section14RecordKitRoute
public import SymPlGH.Paper.Section14RecordDenotes

/-!
# Lemma 14.22 on records: the test of a detached tree and its box

A closed tree of a record, of the side `s`, is read on the wires (`detachedG`): its value is the vector `ψ` of
Lemma 14.22. The test (`detachedTest`) computes the line of `A_ψ A_ψ^*` on the tree and returns `none` when it is
zero, and otherwise the wire type of the first base vector of the side whose projection fixes the line. The box of the
tree is the map `φ_ψ` of the system on that displacement wire (`detachedMap`), the candidate of the completion of the
island, applied to the base vector (`detachedBase`).

* `detachedTest_eq_none`: the test returns `none` exactly when the value of the tree vanishes.
* `detachedMap_value`: when it returns a wire, the box applied to the base vector has the value of the tree.
* `detachedMap_natural`: the box is a map of the system, commuting with the passages of both colours.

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

/-! ## The tree of the diagram does not depend on the names of its legs, apart from its legs -/

section Names

variable (B' : ℕ → Word) (ws : WordProgram)

theorem readoutC_word (K : StrandKit) (nm nm' : Naming) (key key' k : ℕ) :
    ∀ (Xs : List Word) (start start' len len' : ℕ),
      (readoutC nm key k Xs start len).word K = (readoutC nm' key' k Xs start' len').word K
  | [], _, _, _, _ => rfl
  | X :: Xs, start, start', len, len' => by
      simp only [readoutC, CTree.word]
      rw [readoutC_word K nm nm' key key' k Xs]

mutual
theorem toCTree_word (K : StrandKit) (nm nm' : Naming) : ∀ t : RTree,
    (t.toCTree ws nm).word K = (t.toCTree ws nm').word K
  | .equality cs => by simp only [RTree.toCTree, CTree.word]; exact toCForest_word K nm nm' cs
  | .crossing _ _ _ c => by simp only [RTree.toCTree, CTree.word]; rw [toCTree_word K nm nm' c]
  | .readout _ _ _ _ => by simp only [RTree.toCTree]; exact readoutC_word K nm nm' _ _ _ _ _ _ _ _
  | .corner _ => rfl

theorem toCForest_word (K : StrandKit) (nm nm' : Naming) : ∀ cs : RForest,
    (cs.toCForest ws nm).word K = (cs.toCForest ws nm').word K
  | .nil => rfl
  | .cons t rest => by
      simp only [RForest.toCForest, CForest.word]
      rw [toCTree_word K nm nm' t, toCForest_word K nm nm' rest]
end

end Names

/-! ## Index lists of the wires come from index lists of the wire types -/

section Surj

variable {dimE : ℕ → ℕ} {wl : ℕ → Word}

theorem forall₂_dimsOf {W : Word} {y : List ℕ} (h : Valid dimE W y) :
    List.Forall₂ (fun d a => a < d) (dimsOf dimE W) y := by
  unfold dimsOf
  exact List.forall₂_map_left_iff.mpr h

/-- **Every valid index list of the expansion of a string of wire types is the expansion of a valid index list.** -/
theorem exists_expandI : ∀ (W : Word) {y : List ℕ}, Valid dimE (expandW wl W) y →
    ∃ A, Valid (wholeDim dimE wl) W A ∧ expandI dimE wl W A = y
  | [], y, h => ⟨[], List.Forall₂.nil, by rw [List.forall₂_nil_left_iff.mp h]; rfl⟩
  | (c, o) :: W, y, h => by
      obtain ⟨u, v, rfl, hu, hv⟩ := valid_append_iff.mp h
      obtain ⟨A, hA, eA⟩ := exists_expandI W hv
      have hu' : Valid dimE (wl c) (if o then u.reverse else u) := by
        cases o
        · exact hu
        · have := valid_dualWord_reverse hu
          simpa [wholeWord, dualWord_dualWord_eq] using this
      have f := forall₂_dimsOf hu'
      refine ⟨SymPlGH.Decision.Even.Cert.flatOf (dimsOf dimE (wl c)) (if o then u.reverse else u) :: A,
        List.Forall₂.cons (SymPlGH.Decision.Even.Cert.flatOf_lt f) hA, ?_⟩
      simp only [expandI, eA, wholeIdx, unflat_flatOf f]
      cases o <;> simp

/-- With distinct legs, every index list is read by some colouring of the names. -/
theorem exists_map_eq {legs : List ℕ} (hn : legs.Nodup) {A : List ℕ} (hl : A.length = legs.length) :
    ∃ ℓ : ℕ → ℕ, legs.map ℓ = A := by
  refine ⟨fun n => A.getD (legs.idxOf n) 0, ?_⟩
  refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getD_eq_getElem?_getD]
  rw [List.Nodup.idxOf_getElem hn, List.getElem?_eq_getElem h₂]
  rfl

end Surj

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
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

attribute [local instance] Classical.propDecidable

variable {X} in
theorem readoutC_G (B : KitBlocks X) (s : Bool) (nm nm' : Naming) (key key' k : ℕ) :
    ∀ (Xs : List Word) (start start' len len' : ℕ),
      ctreeG B s (readoutC nm key k Xs start len) = ctreeG B s (readoutC nm' key' k Xs start' len')
  | [], _, _, _, _ => rfl
  | X' :: Xs, start, start', len, len' => by
      simp only [readoutC, ctreeG]
      rw [readoutC_G B s nm nm' key key' k Xs]

variable {X} in
mutual
theorem toCTree_G (B : KitBlocks X) (s : Bool) (ws : WordProgram) (nm nm' : Naming) : ∀ t : RTree,
    ctreeG B s (t.toCTree ws nm) = ctreeG B s (t.toCTree ws nm')
  | .equality cs => by simp only [RTree.toCTree, ctreeG]; rw [toCForest_G B s ws nm nm' cs]
  | .crossing _ _ _ c => by simp only [RTree.toCTree, ctreeG]; rw [toCTree_G B s ws nm nm' c]
  | .readout _ _ _ _ => by simp only [RTree.toCTree]; exact readoutC_G B s nm nm' _ _ _ _ _ _ _ _
  | .corner _ => rfl

theorem toCForest_G (B : KitBlocks X) (s : Bool) (ws : WordProgram) (nm nm' : Naming) : ∀ (cs : RForest),
    ∀ acc, cforestG B s (cs.toCForest ws nm) acc = cforestG B s (cs.toCForest ws nm') acc
  | .nil, _ => rfl
  | .cons t rest, acc => by
      simp only [RForest.toCForest, cforestG]
      rw [toCTree_G B s ws nm nm' t, toCForest_G B s ws nm nm' rest]
end

/-- A fixed naming of the legs, for the parts of a tree that do not read its legs. -/
def nm0 : Naming := fun _ _ _ => 0

/-- **A closed tree of a record read on the wires**, at the side `s`. -/
def detachedG (s : Bool) (t : RTree) (ws : WordProgram) : GTree := ctreeG (routeBlocks X) s (t.toCTree ws nm0)

/-- **The test of Lemma 14.22**: `none` when the line of `A_ψ A_ψ^*` is zero, and otherwise the wire type of the
first base vector of the side whose projection fixes it. -/
def detachedTest (x : Bool × RTree × WordProgram) : Option ℕ :=
  (GTree.chooseWire (𝕋) x.1 (routeIslands X x.1) (detachedG X x.1 x.2.1 x.2.2)).map (bankBlock x.1)

/-- **The base vector of a displacement wire** `N`, on its string `[N]`. -/
def detachedBase (N : ℕ) : NVal :=
  ⟨[], [(N, false)], fun o i => if i = [] then (routeBanks X).vac (N, false) (o.headD 0) else 0⟩

/-- **The map `φ_ψ` of a detached tree on the displacement wire `N`, with its scalar** (Lemma 14.22): the candidate of
the completion of the island at the base vector of `N`, `d^{-1/2} Σ_{x,z} T(x,z) P_{zx}[Y] ψ`, read on the wire
types. -/
def detachedMapScaled (t : RTree) (ws : WordProgram) (N : ℕ) : NVal :=
  let s := sideOf (N / 4)
  let ω := N / 4 / 2
  let g := detachedG X s t ws
  let W := (t.toCTree ws nm0).word (Ks (routeBlocks X) s)
  ⟨[(N, false)], W, fun o i => (routeLetters X).K.complexEmbedding
    (islandCandidate (𝕋) (routeExtraction X) s (routeIslands X s).chart ((routeIslands X s).candidateScale ω : _) ω
      g.word (g.psi (𝕋) s) (i.headD 0) (wireIdx (routeBlocks X) W o))⟩

/-- **The map `φ_ψ` of a detached tree on the displacement wire `N`**, without its fixed scalar `d^{-1/2}`:
`Σ_{x,z} T(x,z) P_{zx}[Y] ψ`, read on the wire types. The scalar is the constant `detachedScale N` of the kit. -/
def detachedMap (t : RTree) (ws : WordProgram) (N : ℕ) : NVal :=
  let s := sideOf (N / 4)
  let ω := N / 4 / 2
  let g := detachedG X s t ws
  let W := (t.toCTree ws nm0).word (Ks (routeBlocks X) s)
  ⟨[(N, false)], W, fun o i => (routeLetters X).K.complexEmbedding
    (islandCandidate (𝕋) (routeExtraction X) s (routeIslands X s).chart 1 ω
      g.word (g.psi (𝕋) s) (i.headD 0) (wireIdx (routeBlocks X) W o))⟩

/-- **The fixed scalar `d^{-1/2}` of the map `φ_ψ`** on the displacement wire `N`. -/
def detachedScale (N : ℕ) : ℂ :=
  (routeLetters X).K.complexEmbedding ((routeIslands X (sideOf (N / 4))).candidateScale (N / 4 / 2) : _)

theorem islandCandidate_scale {K : Type} [Field K] [StarRing K] {Tb : ReplayTable K} {Xf : Tb.FoldedExtraction}
    (s : Bool) (chart : ℕ → ℕ) (c : K) (ω : ℕ) (Y : Word) (ψ : List ℕ → K) (t : ℕ) (y : List ℕ) :
    islandCandidate Tb Xf s chart c ω Y ψ t y = c * islandCandidate Tb Xf s chart 1 ω Y ψ t y := by
  simp only [islandCandidate, one_mul]

/-- The scalar times the box without it is the box with it. -/
theorem detachedScale_mul (t : RTree) (ws : WordProgram) (N : ℕ) (o : List ℕ) :
    detachedScale X N * (NVal.comp (kit (routeBlocks X)).dim (detachedBase X N) (detachedMap X t ws N)).f o [] =
      (NVal.comp (kit (routeBlocks X)).dim (detachedBase X N) (detachedMapScaled X t ws N)).f o [] := by
  simp only [NVal.comp, detachedBase, detachedMap, detachedMapScaled, ite_true, detachedScale]
  rw [← sumOver_mul_left]
  refine sumOver_congr _ _ fun m _ => ?_
  rw [islandCandidate_scale (c := (((routeIslands X (sideOf (N / 4))).candidateScale (N / 4 / 2) :
    (routeLetters X).K.Kˣ) : (routeLetters X).K.K)), map_mul]
  ring

section Main

variable {X}

/-- The closed tree of a record and its reading on the wires, under the hypotheses of Lemma 14.22. -/
theorem detached_setup (s : Bool) (t : RTree) (ws : WordProgram) (nm : Naming) (letters : List ℕ)
    (hw : (t.toCTree ws nm).WF (Ks (routeBlocks X) s) letters)
    (hd : (t.toCTree ws nm).DecsIn ((routeBlocks X).decs s)) (hl : (t.toCTree ws nm).leaves = []) :
    ctreeFits (routeBlocks X) s (t.toCTree ws nm) ∧ ctreeG (routeBlocks X) s (t.toCTree ws nm) = detachedG X s t ws ∧
      (detachedG X s t ws).Good (𝕋) s ∧
      (detachedG X s t ws).word = WordNode.dualWord (expandW (routeBlocks X).wl
        ((t.toCTree ws nm).word (Ks (routeBlocks X) s))) := by
  have fits := ctreeFits_of (routeBlocks X) s letters _ hw hd hl
  have e : ctreeG (routeBlocks X) s (t.toCTree ws nm) = detachedG X s t ws := toCTree_G _ s ws nm nm0 t
  refine ⟨fits, e, e ▸ ctreeG_good _ s _ fits, ?_⟩
  rw [← e, ctreeG_word]

/-- **Lemma 14.22, the test**: it returns `none` exactly when the value of the closed tree vanishes at every valid
index list of its legs. -/
theorem detachedTest_eq_none (s : Bool) (t : RTree) (ws : WordProgram) (nm : Naming) (letters : List ℕ)
    (hw : (t.toCTree ws nm).WF (Ks (routeBlocks X) s) letters)
    (hd : (t.toCTree ws nm).DecsIn ((routeBlocks X).decs s)) (hl : (t.toCTree ws nm).leaves = [])
    (hn : (t.toCTree ws nm).legs.Nodup) :
    detachedTest X (s, t, ws) = none ↔ ∀ ℓ : ℕ → ℕ,
      Valid (kit (routeBlocks X)).dim ((t.toCTree ws nm).word (Ks (routeBlocks X) s)) ((t.toCTree ws nm).legs.map ℓ) →
      ∑ p : Fin (kit (routeBlocks X)).q, CTree.val (Ks (routeBlocks X) s) (t.toCTree ws nm) p.val (fun _ => 0) ℓ = 0 := by
  obtain ⟨fits, eG, good, eW⟩ := detached_setup s t ws nm letters hw hd hl
  have old := (detachedG X s t ws).good_word (𝕋) s good
  unfold detachedTest
  rw [Option.map_eq_none_iff, GTree.chooseWire_eq_none (𝕋) s (routeLetters X).K.complexEmbedding
    (routeLetters X).star_emb (routeIslands X s) _ old
    fun nz => exists_wire_of_realisable s old (GTree.psi_real s _ good) nz]
  simp only [ctreeG_closed (routeBlocks X) s _ fits, eG]
  constructor
  · intro h ℓ vℓ
    rw [h _ (eW ▸ valid_wireIdx (routeBlocks X) vℓ), map_zero]
  · intro h y vy
    rw [eW] at vy
    have vr := valid_dualWord_reverse vy
    rw [dualWord_dualWord_eq] at vr
    obtain ⟨A, vA, eA⟩ := exists_expandI (dimE := (routeLetters X).dim) _ vr
    have lA : A.length = (t.toCTree ws nm).legs.length := by
      rw [valid_length vA, ctree_legs_length _ s _ fits]
    obtain ⟨ℓ, hℓ⟩ := exists_map_eq hn lA
    have := h ℓ (by rw [hℓ]; exact vA)
    rw [hℓ, wireIdx, eA, List.reverse_reverse] at this
    exact (map_eq_zero_iff _ (routeLetters X).K.complexEmbedding.injective).mp this

/-- **Lemma 14.22, the box**: when the test returns a wire `N`, the map `φ_ψ` on `N` applied to the base vector of
`N` has the value of the closed tree at every valid index list of its legs. -/
theorem detachedMapScaled_value (s : Bool) (t : RTree) (ws : WordProgram) (nm : Naming) (letters : List ℕ)
    (hw : (t.toCTree ws nm).WF (Ks (routeBlocks X) s) letters)
    (hd : (t.toCTree ws nm).DecsIn ((routeBlocks X).decs s)) (hl : (t.toCTree ws nm).leaves = [])
    {N : ℕ} (hN : detachedTest X (s, t, ws) = some N) (ℓ : ℕ → ℕ)
    (vℓ : Valid (kit (routeBlocks X)).dim ((t.toCTree ws nm).word (Ks (routeBlocks X) s))
      ((t.toCTree ws nm).legs.map ℓ)) :
    (NVal.comp (kit (routeBlocks X)).dim (detachedBase X N) (detachedMapScaled X t ws N)).f
        ((t.toCTree ws nm).legs.map ℓ) [] =
      ∑ p : Fin (kit (routeBlocks X)).q, CTree.val (Ks (routeBlocks X) s) (t.toCTree ws nm) p.val (fun _ => 0) ℓ := by
  obtain ⟨fits, eG, good, eW⟩ := detached_setup s t ws nm letters hw hd hl
  have old := (detachedG X s t ws).good_word (𝕋) s good
  unfold detachedTest at hN
  obtain ⟨ω, hω, rfl⟩ := Option.map_eq_some_iff.mp hN
  obtain ⟨hvac, range, -⟩ := GTree.chooseWire_spec (𝕋) s (routeLetters X).K.complexEmbedding
    (routeLetters X).star_emb (routeIslands X s) _ hω
  obtain ⟨-, d₂, d₃⟩ := bankBlock_digits s ω
  rw [ctreeG_closed (routeBlocks X) s _ fits, eG]
  have eWord : (t.toCTree ws nm0).word (Ks (routeBlocks X) s) = (t.toCTree ws nm).word (Ks (routeBlocks X) s) :=
    toCTree_word ws _ nm0 nm t
  have bw : (routeBanks X).BankWord [(bankBlock s ω, false)] := by
    intro M hM
    rw [List.mem_singleton.mp hM]
    exact ⟨rfl, s, List.mem_map_of_mem hvac⟩
  have vy := eW ▸ valid_wireIdx (routeBlocks X) vℓ
  have eMap : detachedMapScaled X t ws (bankBlock s ω) = ⟨[(bankBlock s ω, false)],
      (t.toCTree ws nm).word (Ks (routeBlocks X) s), fun o i => (routeLetters X).K.complexEmbedding
        (islandCandidate (𝕋) (routeExtraction X) s (routeIslands X s).chart ((routeIslands X s).candidateScale ω : _) ω
          (detachedG X s t ws).word ((detachedG X s t ws).psi (𝕋) s) (i.headD 0)
            (wireIdx (routeBlocks X) ((t.toCTree ws nm).word (Ks (routeBlocks X) s)) o))⟩ := by
    unfold detachedMapScaled
    rw [d₃, d₂]
    dsimp only
    rw [eWord]
  rw [eMap]
  simp only [NVal.comp, detachedBase, ite_true]
  rw [(routeBanks X).sumOver_bank bw]
  have hv : (routeBanks X).vacOf (bankBlock s ω) = ω := d₂
  have hwl : (routeBlocks X).wl (bankBlock s ω) = [((routeExtraction X).vacLetter ω, true)] := routeWl_bank hvac
  simp only [List.map_cons, List.map_nil, hv, baseWord, sumOver, List.headD, KitBanks.vac, hwl, dimsOf,
    unflat_single, ← map_mul, ← map_sum]
  congr 1
  rw [← (routeIslands X s).reconstruct ω hvac _ old _ range _ vy]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _


/-- **Lemma 14.22, the box**: when the test returns a wire `N`, the fixed scalar of `N` times the map `φ_ψ` on `N`
applied to the base vector of `N` has the value of the closed tree at every valid index list of its legs. -/
theorem detachedMap_value (s : Bool) (t : RTree) (ws : WordProgram) (nm : Naming) (letters : List ℕ)
    (hw : (t.toCTree ws nm).WF (Ks (routeBlocks X) s) letters)
    (hd : (t.toCTree ws nm).DecsIn ((routeBlocks X).decs s)) (hl : (t.toCTree ws nm).leaves = [])
    {N : ℕ} (hN : detachedTest X (s, t, ws) = some N) (ℓ : ℕ → ℕ)
    (vℓ : Valid (kit (routeBlocks X)).dim ((t.toCTree ws nm).word (Ks (routeBlocks X) s))
      ((t.toCTree ws nm).legs.map ℓ)) :
    detachedScale X N * (NVal.comp (kit (routeBlocks X)).dim (detachedBase X N) (detachedMap X t ws N)).f
        ((t.toCTree ws nm).legs.map ℓ) [] =
      ∑ p : Fin (kit (routeBlocks X)).q, CTree.val (Ks (routeBlocks X) s) (t.toCTree ws nm) p.val (fun _ => 0) ℓ := by
  rw [detachedScale_mul]
  exact detachedMapScaled_value s t ws nm letters hw hd hl hN ℓ vℓ

/-- **The box is a map of the system** (Lemma 14.22): on the wires, the map `φ_ψ` from the dual of the current of the
base vector to the contour string of the tree commutes with the passages of both colours. -/
theorem detachedMap_natural (s : Bool) (t : RTree) (ws : WordProgram) (nm : Naming) (letters : List ℕ)
    (hw : (t.toCTree ws nm).WF (Ks (routeBlocks X) s) letters)
    (hd : (t.toCTree ws nm).DecsIn ((routeBlocks X).decs s)) (hl : (t.toCTree ws nm).leaves = [])
    {ω : ℕ} (hN : detachedTest X (s, t, ws) = some (bankBlock s ω)) (s' : Bool) :
    IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s') [((routeExtraction X).vacLetter ω, true)]
      (detachedG X s t ws).word (fun y i => islandCandidate (𝕋) (routeExtraction X) s (routeIslands X s).chart
        ((routeIslands X s).candidateScale ω : _) ω (detachedG X s t ws).word ((detachedG X s t ws).psi (𝕋) s)
          (i.headD 0) y) := by
  obtain ⟨-, -, good, eW⟩ := detached_setup s t ws nm letters hw hd hl
  have old := (detachedG X s t ws).good_word (𝕋) s good
  unfold detachedTest at hN
  obtain ⟨ω', hω', e⟩ := Option.map_eq_some_iff.mp hN
  have eω : ω' = ω := by
    have h1 := (bankBlock_digits s ω').2.1
    rw [e, (bankBlock_digits s ω).2.1] at h1
    exact h1.symm
  subst eω
  obtain ⟨hvac, range, -⟩ := GTree.chooseWire_spec (𝕋) s (routeLetters X).K.complexEmbedding
    (routeLetters X).star_emb (routeIslands X s) _ hω'
  have based : PathChain (𝕋).letterPath 1 (detachedG X s t ws).word := by
    rw [eW, ← Section14RecordKit.expandW_dualWord]
    exact expandW_based (routeBlocks X) _
  exact ((routeIslands X s).completes ω' hvac _ old (routeOldWordCubes X _ old based) _
    ((detachedG X s t ws).psi_natural (𝕋) s (routeOldWordCubes X) good) range).2 s'

end Main

end Route

end SymPlGH.Paper.Section14Record
