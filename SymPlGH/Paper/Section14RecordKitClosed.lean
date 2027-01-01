module

public import SymPlGH.Paper.Section14RecordKitClosedRail
public import SymPlGH.Decision.Even.Open.OpenLaws
public import SymPlGH.Decision.Even.Open.LPRegion

/-!
# Closed trees of the kit at the matrix of the datum are plane

At the kit of the evaluation at the matrix `W` of the datum (`Section14RecordKit.kit`), a root tree of one shore with
named legs (`CTree`), well formed on the listed wire types, with listed readouts and without leaves, is a realisable
vector of the wire system: its tensor at a colour `p` of its root leg, on the indices of its legs, is the image in `ℂ`
of a realisable vector on the dual of the expansion of its contour word followed by the strand, read at the reversed
expansion of the indices and the colour `p` (`TreeRep`, `CTree.treeRep`). The readouts are the readouts of the table
on the strings of their wire types (`treeRep_decoder`); a strip is the strip of the strand on the expansion of its word
with the tree on its inner leg (`treeRep_strip`); COPY is the product at a common colour (`treeRep_nil`,
`treeRep_cons`).

A closed tree (a root tree and a graft at a common root colour, summed) is the two vectors glued along the strand, so
its state on the dual of its word is a box of the kit (`closedPlane`): this is the law `ClosedPlane` of the kit, with the
boxes of the kit (`Section14RecordKit.plane`) as plane maps.

Lemma 14.13 ((B6): the values of the closed trees are boxes), proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even.Cert (dimsOf)
open SymPlGH.Decision.Even (PlaneMaps)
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

variable (B : KitBlocks X)

/-- **A tree of the shore `s` read in the wire system**: a realisable vector `ψ` on the dual of the expansion of the
contour word `W` followed by the strand `A_s`, whose image in `ℂ` at the reversed expansion of the indices of the legs
and a colour `p` is the value `val p ℓ` of the tree. -/
def TreeRep (s : Bool) (W : Word) (legs : List ℕ) (val : ℕ → (ℕ → ℕ) → ℂ) : Prop :=
  ∃ ψ : List ℕ → (routeLetters X).K.K,
    IsRealisable X (WordNode.dualWord (expandW B.wl W) ++ [((𝕋).L.strand s, false)]) ψ ∧
    ∀ ℓ : ℕ → ℕ, Valid (kit B).dim W (legs.map ℓ) → ∀ p, p < (𝕋).q →
      val p ℓ = (routeLetters X).K.complexEmbedding
        (ψ ((expandI (routeLetters X).dim B.wl W (legs.map ℓ)).reverse ++ [p]))

variable {B}

theorem dualWord_app (A B : Word) : WordNode.dualWord (A ++ B) = WordNode.dualWord B ++ WordNode.dualWord A := by
  simp [WordNode.dualWord]

theorem onRail_dualExpand (W : Word) : OnRail X (WordNode.dualWord (expandW B.wl W)) :=
  (onRail_old (expandW_old B W)).dual

/-- The reversed expansion of a valid index list of a string of wire types is a valid index list of the dual of the
expansion. -/
theorem valid_rev {W : Word} {I : List ℕ} (v : Valid (kit B).dim W I) :
    Valid (𝕋).alphabet.dim (WordNode.dualWord (expandW B.wl W)) (expandI (routeLetters X).dim B.wl W I).reverse :=
  valid_dualWord_reverse ((𝕋).valid_alphabet_of_old (expandW_old B W) (valid_expandI v))

theorem valid_split {dim : ℕ → ℕ} {W₁ W₂ : Word} {l₁ l₂ : List ℕ} (h : l₁.length = W₁.length)
    (v : Valid dim (W₁ ++ W₂) (l₁ ++ l₂)) : Valid dim W₁ l₁ ∧ Valid dim W₂ l₂ := by
  obtain ⟨x, y, e, vx, vy⟩ := valid_append_iff.mp v
  obtain ⟨rfl, rfl⟩ := List.append_inj e (h.trans (valid_length vx).symm)
  exact ⟨vx, vy⟩

/-- The block of the passage of the strand through a string of wire types, read in `ℂ`, is the image of the block of
the passage through its expansion. -/
theorem kit_wordBlock (s : Bool) (W : Word) {j i : ℕ} (hj : j < (𝕋).q) (hi : i < (𝕋).q) {A' A : List ℕ}
    (l' : A'.length = W.length) (l : A.length = W.length) :
    wordBlock (kit B).q ((kit B).pass s) W j i A' A = (routeLetters X).K.complexEmbedding
      (wordBlock (𝕋).q ((𝕋).pass s) (expandW B.wl W) j i (expandI (routeLetters X).dim B.wl W A')
        (expandI (routeLetters X).dim B.wl W A)) := by
  rw [map_wordBlock]
  exact wholeBlocks_word (tableBlocksC (routeLetters X) s)
    (fun c x hx j i u v => mate_C (routeLetters X) s x (B.old c x hx) j i u v) W j i A' A hj hi l' l

/-- **A listed readout** is read in the wire system. -/
theorem treeRep_decoder (s : Bool) {d : ℕ} (hd : d ∈ B.decs s) (a : List ℕ) (ha : a.length = 1) :
    TreeRep B s [(B.block s d, true)] a (fun p ℓ => (kit B).decEntry s d p (a.map ℓ)) := by
  have r := real_dec (X := X) s (B.labelMem s d hd) (B.wl (B.block s d)) (B.old _)
  refine ⟨_, real_cast r (by simp [expandW, wholeWord, dualWord_dualWord]), fun ℓ _ p _ => ?_⟩
  match a, ha with
  | [n], _ =>
    simp only [List.map_cons, List.map_nil, expandI, wholeIdx, ↓reduceIte, List.append_nil, List.reverse_reverse]
    rfl

/-- **The empty forest** is read in the wire system: COPY of the strand on its root leg. -/
theorem treeRep_nil (s : Bool) : TreeRep B s [] [] (fun _ _ => 1) := by
  obtain ⟨χ, r, e⟩ := real_unit (X := X) s
  refine ⟨χ, real_cast r (by simp [expandW, WordNode.dualWord]), fun ℓ _ p _ => ?_⟩
  simp [expandI, e]

/-- **A forest with a first tree** is read in the wire system: the product of the tree and the rest at the colour of
the root. -/
theorem treeRep_cons (s : Bool) {tw rw : Word} {tl rl : List ℕ} {tv rv : ℕ → (ℕ → ℕ) → ℂ}
    (ht : TreeRep B s tw tl tv) (hr : TreeRep B s rw rl rv) (hl : tl.length = tw.length) :
    TreeRep B s (tw ++ rw) (tl ++ rl) (fun p ℓ => tv p ℓ * rv p ℓ) := by
  obtain ⟨ψt, rt, et⟩ := ht
  obtain ⟨ψr, rr, er⟩ := hr
  obtain ⟨χ, rχ, eχ⟩ := real_mul s (onRail_dualExpand (B := B) rw) (onRail_dualExpand (B := B) tw) rr rt
  refine ⟨χ, real_cast rχ (by simp [expandW_append, WordNode.dualWord]), fun ℓ v p hp => ?_⟩
  have lt : (tl.map ℓ).length = tw.length := by simp [hl]
  beta_reduce at et er ⊢
  rw [List.map_append] at v ⊢
  obtain ⟨vt, vr⟩ := valid_split lt v
  rw [expandI_append _ _ _ _ lt, List.reverse_append, eχ _ _ _ (valid_rev vr) (valid_rev vt) hp, map_mul,
    et ℓ vt p hp, er ℓ vr p hp, mul_comm]

/-- **A strip** is read in the wire system: the strip of the strand on the expansion of its word, with the tree on its
inner leg. -/
theorem treeRep_strip (s : Bool) (W : Word) {a b cl : List ℕ} {cw : Word} {cv : ℕ → (ℕ → ℕ) → ℂ}
    (ha : a.length = W.length) (hb : b.length = W.length) (hcl : cl.length = cw.length) (hc : TreeRep B s cw cl cv) :
    TreeRep B s (WordNode.dualWord W ++ (cw ++ W)) (a ++ (cl ++ b))
      (fun p ℓ => ∑ i : Fin (kit B).q, wordBlock (kit B).q ((kit B).pass s) W p i.val (a.map ℓ).reverse (b.map ℓ) *
        cv i.val ℓ) := by
  obtain ⟨ψ, rψ, eψ⟩ := hc
  obtain ⟨χ, rχ, eχ⟩ := real_strip s (expandW B.wl W) (expandW_old B W) (onRail_dualExpand (B := B) cw) rψ
  refine ⟨χ, real_cast rχ (by
    rw [expandW_append, expandW_append, expandW_dualWord, dualWord_app, dualWord_app, dualWord_dualWord]),
    fun ℓ v p hp => ?_⟩
  have la : (a.map ℓ).length = (WordNode.dualWord W).length := by simp [ha, length_dualWord]
  have lc : (cl.map ℓ).length = cw.length := by simp [hcl]
  have lb : (b.map ℓ).length = W.length := by simp [hb]
  beta_reduce at eψ ⊢
  rw [List.map_append, List.map_append] at v ⊢
  obtain ⟨va, vcb⟩ := valid_split la v
  obtain ⟨vc, vb⟩ := valid_split lc vcb
  have va' : Valid (kit B).dim W (a.map ℓ).reverse := by
    simpa [dualWord_dualWord] using valid_dualWord_reverse va
  have ea : expandI (routeLetters X).dim B.wl (WordNode.dualWord W) (a.map ℓ) =
      (expandI (routeLetters X).dim B.wl W (a.map ℓ).reverse).reverse := by
    have := expandI_dualWord (dimE := (routeLetters X).dim) (wl := B.wl) W (a.map ℓ).reverse
      (by rw [List.length_reverse]; simpa [length_dualWord] using la)
    rwa [List.reverse_reverse] at this
  rw [expandI_append _ _ _ _ la, expandI_append _ _ _ _ lc, ea]
  have hy : Valid (𝕋).alphabet.dim (expandW B.wl W) (expandI (routeLetters X).dim B.wl W (a.map ℓ).reverse) :=
    (𝕋).valid_alphabet_of_old (expandW_old B W) (valid_expandI va')
  rw [show ((expandI (routeLetters X).dim B.wl W (a.map ℓ).reverse).reverse ++
      (expandI (routeLetters X).dim B.wl cw (cl.map ℓ) ++ expandI (routeLetters X).dim B.wl W (b.map ℓ))).reverse ++ [p] =
      (expandI (routeLetters X).dim B.wl W (b.map ℓ)).reverse ++ (expandI (routeLetters X).dim B.wl cw (cl.map ℓ)).reverse ++
        expandI (routeLetters X).dim B.wl W (a.map ℓ).reverse ++ [p] by simp,
    eχ _ _ _ _ (valid_rev vb) (valid_rev vc) hy hp, List.reverse_reverse, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← eψ ℓ vc i.val i.isLt, kit_wordBlock s W hp i.isLt (by simpa using la.trans (length_dualWord W)) lb]

variable (B)

mutual
/-- **Every tree of a shore without leaves, well formed with listed readouts, is read in the wire system.** -/
theorem CTree.treeRep (s : Bool) (κ : ℕ → ℕ) : ∀ t : CTree, t.WF ((kit B).strand s) B.letters →
    t.DecsIn (B.decs s) → t.leaves = [] →
      TreeRep B s (t.word ((kit B).strand s)) t.legs (fun p ℓ => t.val ((kit B).strand s) p κ ℓ)
  | .copy cs, hw, hd, hl => by
      simp only [CTree.word, CTree.legs, CTree.val]
      exact CForest.treeRep s κ cs hw hd hl
  | .strip W a b c, hw, hd, hl => by
      obtain ⟨ha, hb, -, hc⟩ := hw
      simp only [CTree.word, CTree.legs, CTree.val]
      exact treeRep_strip s W ha hb (CTree.legs_length B.letters c hc) (CTree.treeRep s κ c hc hd hl)
  | .decoder d a, hw, hd, _ => by
      simp only [CTree.word, CTree.legs, CTree.val]
      exact treeRep_decoder s hd a hw
  | .leaf k, _, _, hl => by simp [CTree.leaves] at hl

/-- **Every forest of a shore without leaves, well formed with listed readouts, is read in the wire system.** -/
theorem CForest.treeRep (s : Bool) (κ : ℕ → ℕ) : ∀ cs : CForest, cs.WF ((kit B).strand s) B.letters →
    cs.DecsIn (B.decs s) → cs.leaves = [] →
      TreeRep B s (cs.word ((kit B).strand s)) cs.legs (fun p ℓ => cs.val ((kit B).strand s) p κ ℓ)
  | .nil, _, _, _ => by
      simp only [CForest.word, CForest.legs, CForest.val]
      exact treeRep_nil s
  | .cons t rest, hw, hd, hl => by
      obtain ⟨hwt, hwr⟩ := hw
      obtain ⟨hdt, hdr⟩ := hd
      obtain ⟨hlt, hlr⟩ := List.append_eq_nil_iff.mp hl
      simp only [CForest.word, CForest.legs, CForest.val]
      exact treeRep_cons s (CTree.treeRep s κ t hwt hdt hlt) (CForest.treeRep s κ rest hwr hdr hlr)
        (CTree.legs_length B.letters t hwt)
end

/-- **Closed trees are plane** (law (B6) of Lemma 14.13) at the kit of the evaluation at the matrix of the datum: the
state of a closed tree of either shore, on the dual of its word, is a box of the kit. -/
theorem closedPlane : ClosedPlane (kit B) B.letters B.decs (plane B) := by
  intro s Tt g hT hg dT dg lT lg nd
  obtain ⟨ψT, rT, eT⟩ := CTree.treeRep B s (fun _ => 0) Tt hT dT lT
  obtain ⟨ψg, rg, eg⟩ := CTree.treeRep B s (fun _ => 0) g hg dg lg
  beta_reduce at eT eg
  set Tw := Tt.word ((kit B).strand s)
  set gw := g.word ((kit B).strand s)
  obtain ⟨ψT', rT', eT'⟩ := real_rot (W := WordNode.dualWord (expandW B.wl Tw)) (R := [((𝕋).L.strand s, true)])
    (onRail_dualExpand (B := B) Tw) (onRail_strand s true) (real_flipLast s false rT)
  obtain ⟨χ, rχ, eχ⟩ := real_glue s (onRail_dualExpand (B := B) gw) (onRail_dualExpand (B := B) Tw) rg rT'
  refine (plane_mem B _ _).2 ⟨1, _, ⟨χ, real_cast rχ (by
    rw [expandW_dualWord, expandW_append, dualWord_app]), fun A vA => ?_⟩, fun _ _ => (one_mul _).symm⟩
  have vR : Valid (kit B).dim (Tw ++ gw) A.reverse := by
    simpa [dualWord_dualWord] using valid_dualWord_reverse vA
  set N := Tt.legs ++ g.legs
  set ℓ := assign (fun _ => 0) N A.reverse
  have lN : A.reverse.length = N.length := by
    rw [valid_length vR, List.length_append, List.length_append, CTree.legs_length B.letters Tt hT,
      CTree.legs_length B.letters g hg]
  have hN : N.map ℓ = A.reverse := map_assign (fun _ => 0) N A.reverse nd lN
  have lT' : (Tt.legs.map ℓ).length = Tw.length := by simp [CTree.legs_length B.letters Tt hT, Tw]
  have vR' : Valid (kit B).dim (Tw ++ gw) (Tt.legs.map ℓ ++ g.legs.map ℓ) := by
    rw [← List.map_append]; exact hN ▸ vR
  obtain ⟨vT, vg⟩ := valid_split lT' vR'
  have eA : expandI (routeLetters X).dim B.wl (WordNode.dualWord (Tw ++ gw)) A =
      (expandI (routeLetters X).dim B.wl gw (g.legs.map ℓ)).reverse ++
        (expandI (routeLetters X).dim B.wl Tw (Tt.legs.map ℓ)).reverse := by
    have e := expandI_dualWord (dimE := (routeLetters X).dim) (wl := B.wl) (Tw ++ gw) A.reverse (valid_length vR)
    rw [List.reverse_reverse] at e
    rw [e, ← hN, List.map_append, expandI_append _ _ _ _ lT', List.reverse_append]
  rw [eA, eχ _ _ (valid_rev vg), map_sum]
  show ∑ c : Fin (𝕋).q, Tt.val ((kit B).strand s) c.val (fun _ => 0) ℓ * g.val ((kit B).strand s) c.val (fun _ => 0) ℓ = _
  refine Finset.sum_congr rfl fun c _ => ?_
  have vc : Valid (𝕋).alphabet.dim [((𝕋).L.strand s, true)] [c.val] :=
    List.Forall₂.cons (by rw [(𝕋).dim_strand s]; exact c.isLt) List.Forall₂.nil
  have e₂ := eT' [c.val] (expandI (routeLetters X).dim B.wl Tw (Tt.legs.map ℓ)).reverse vc
  rw [List.singleton_append] at e₂
  rw [eT ℓ vT c.val c.isLt, eg ℓ vg c.val c.isLt, map_mul, e₂, mul_comm]

end Route

end SymPlGH.Paper.Section14RecordKit
