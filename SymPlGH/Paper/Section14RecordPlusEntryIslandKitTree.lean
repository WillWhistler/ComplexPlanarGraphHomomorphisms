module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandTreeForest
public import SymPlGH.Paper.Section14RecordPlusEvalTreeProgramKit
public import SymPlGH.Paper.Section14RecordPlusCovered

/-!
# The tree induction of the island comparison (Lemma 14.37, Section 14.10)

The tree of a detached tree in `D⁺` (`PlusCatalogue.treeMap`) and the enlarged recursion of its tree of the strand
(`islandBody` of `PlusCatalogue.detachedP`) are built by the same recursion on the tree: an equality tensor of several
legs is a forest nested on the left in `D⁺` and on the right in the island core, a crossing by the string of a node is
the crossing of the colour wire after a cup in `D⁺` and an enlarged strip in the island core, and a readout leaf is its
absorbed crossings, each a crossing node, around its listed readout. The words written for the island core sit at
consecutive ports (`IslandPlaced`), each subtree at its own offset. When the product, bracketing, crossing and leaf
steps hold, the tree matches the enlarged tree (`treeMatch_treeMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

/-! ## The words of the island core at their ports -/

section Placed

variable {n : ℕ} {S : CouponSignature n}

/-- **The written words of a tree of the strand sit at the ports from `k` on**: the port `wp (k + i)` reads the
`i`-th port list of the tree. -/
def IslandPlaced (I : IslandPorts S) (ws : WordProgram) (W : ℕ → Word) (leafP : Letter → ℕ × Bool) (A : Letter)
    (Zw : ℕ → Word) (k : ℕ) (g : GPTree) : Prop :=
  ∀ (i : ℕ) (ξ : List (ℕ × Bool)), (islandLists leafP A Zw g)[i]? = some ξ →
    portWordAt ws (I.wp (k + i)) = SymPlGH.Record.Direct.crossWord W ξ

variable {I : IslandPorts S} {ws : WordProgram} {W : ℕ → Word} {leafP : Letter → ℕ × Bool} {A : Letter}
  {Zw : ℕ → Word}

theorem islandPlaced_prod {k : ℕ} {a b : GPTree} (h : IslandPlaced I ws W leafP A Zw k (.prod a b)) :
    IslandPlaced I ws W leafP A Zw k a ∧ IslandPlaced I ws W leafP A Zw (k + a.islandWords) b := by
  refine ⟨fun i ξ hi => h i ξ ?_, fun i ξ hi => ?_⟩
  · have hlt : i < (islandLists leafP A Zw a).length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hi
      cases hi
    simp only [islandLists]
    rw [List.getElem?_append_left hlt]
    exact hi
  · have hl := length_islandLists leafP A Zw a
    have := h (a.islandWords + i) ξ (by
      simp only [islandLists]
      rw [List.getElem?_append_right (by omega), show a.islandWords + i - (islandLists leafP A Zw a).length = i by
        omega]
      exact hi)
    rwa [← Nat.add_assoc] at this

theorem islandPlaced_strip {k : ℕ} {y : ℕ × Bool} {c : GPTree}
    (h : IslandPlaced I ws W leafP A Zw k (.strip y c)) :
    IslandPlaced I ws W leafP A Zw (k + 3) c ∧ portWordAt ws (I.wp k) = SymPlGH.Record.Direct.crossWord W [y] ∧
      portWordAt ws (I.wp (k + 1)) = SymPlGH.Record.Direct.crossWord W [(y.1, !y.2)] ∧
      portWordAt ws (I.wp (k + 2)) = SymPlGH.Record.Direct.crossWord W ([y] ++ (legPorts leafP A ++ [(y.1, !y.2)])) := by
  refine ⟨fun i ξ hi => ?_, h 0 _ rfl, h 1 _ rfl, h 2 _ rfl⟩
  have := h (3 + i) ξ (by
    simp only [islandLists]
    rw [List.getElem?_append_right (by simp)]; simp only [List.length_cons, List.length_nil]; rw [show 3 + i - (0 + 1 + 1 + 1) = i by omega]
    exact hi)
  rwa [show k + (3 + i) = k + 3 + i by omega] at this

theorem islandPlaced_dec {k j : ℕ} (h : IslandPlaced I ws W leafP A Zw k (.dec j)) :
    portWordAt ws (I.wp k) = SymPlGH.Record.Direct.crossWord W (wordPorts leafP (Zw j)) ∧
      portWordAt ws (I.wp (k + 1)) = SymPlGH.Record.Direct.crossWord W ([leafP (A.1, !A.2)] ++ (wordPorts leafP (Zw j) ++ [leafP A])) :=
  ⟨h 0 _ rfl, h 1 _ rfl⟩

end Placed

/-! ## The forests of the tree of the strand -/

section Forests

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws : WordProgram)

theorem islandLists_detachedPF (leafP : Letter → ℕ × Bool) (A : Letter) (Zw : ℕ → Word) :
    ∀ (cs : RForest) (acc : GPTree), islandLists leafP A Zw (Cat.detachedPF ws cs acc) =
      islandLists leafP A Zw (Cat.detachedPF ws cs .unit) ++ islandLists leafP A Zw acc
  | .nil, acc => by simp [PlusCatalogue.detachedPF, islandLists]
  | .cons t rest, acc => by
      rw [PlusCatalogue.detachedPF, PlusCatalogue.detachedPF, islandLists_detachedPF leafP A Zw rest,
        islandLists_detachedPF leafP A Zw rest (.prod _ .unit)]
      simp [islandLists]

theorem islandWords_detachedPF : ∀ (cs : RForest) (acc : GPTree),
    (Cat.detachedPF ws cs acc).islandWords = (Cat.detachedPF ws cs .unit).islandWords + acc.islandWords
  | .nil, acc => by simp [PlusCatalogue.detachedPF, GPTree.islandWords]
  | .cons t rest, acc => by
      rw [PlusCatalogue.detachedPF, PlusCatalogue.detachedPF, islandWords_detachedPF rest,
        islandWords_detachedPF rest (.prod _ .unit)]
      simp only [GPTree.islandWords]
      omega

variable {n : ℕ} {S : CouponSignature n}

theorem islandPlaced_detachedPF_acc {I : IslandPorts S} {ws' : WordProgram} {W : ℕ → Word}
    {leafP : Letter → ℕ × Bool} {A : Letter} {Zw : ℕ → Word} {k : ℕ} {cs : RForest} {acc : GPTree}
    (h : IslandPlaced I ws' W leafP A Zw k (Cat.detachedPF ws cs acc)) :
    IslandPlaced I ws' W leafP A Zw (k + (Cat.detachedPF ws cs .unit).islandWords) acc := by
  intro i ξ hi
  have hl := length_islandLists leafP A Zw (Cat.detachedPF ws cs .unit)
  have := h ((Cat.detachedPF ws cs .unit).islandWords + i) ξ (by
    rw [islandLists_detachedPF Cat ws leafP A Zw cs acc, List.getElem?_append_right (by omega),
      show (Cat.detachedPF ws cs .unit).islandWords + i - (islandLists leafP A Zw (Cat.detachedPF ws cs .unit)).length
        = i by omega]
    exact hi)
  rwa [← Nat.add_assoc] at this

end Forests

/-! ## The enlarged recursion of products -/

section Bodies

variable {n : ℕ} {S : CouponSignature n}

/-- **One step of the accumulated enlarged forest**: a tree in front of the accumulated one, joined by the split of
the enlarged COPY, or alone when nothing is accumulated yet. -/
def accStep (dp : CExpr S) : Option (CExpr S) → CExpr S → Option (CExpr S)
  | none, e => some e
  | some x, e => some (.comp dp (.tensor e x))

theorem foldl_accStep_some (dp : CExpr S) : ∀ (es : List (CExpr S)) (x : CExpr S),
    es.foldl (accStep dp) (some x) = some (privAcc dp x es)
  | [], _ => rfl
  | _ :: es, _ => foldl_accStep_some dp es _

theorem islandBody_prod_of_left (I : IslandPorts S) {a b : GTree} {k : ℕ} {ea : CExpr S}
    (ha : islandBody I a k = some ea) :
    islandBody I (.prod a b) k = accStep (.table I.labDp I.leg I.leg2) (islandBody I b (k + a.islandWords)) ea := by
  rw [islandBody, ha]
  cases islandBody I b (k + a.islandWords) <;> rfl

/-- **The enlarged strip** on the word `Y` at the written words from `k` on, around the enlarged tree `e`. -/
def stripNodeC (I : IslandPorts S) (Y : Word) (k : ℕ) (e : CExpr S) : CExpr S :=
  .comp (.table (I.labSl Y) I.leg (I.wp (k + 2))) (.tensor (.identity (I.wp k)) (.tensor e (.identity (I.wp (k + 1)))))

theorem islandBody_strip (I : IslandPorts S) (Y : Word) (c : GTree) (k : ℕ) :
    islandBody I (.strip Y c) k = (islandBody I c (k + 3)).map (stripNodeC I Y k) := by
  rw [islandBody]
  rfl

end Bodies

/-! ## The crossing nodes of the tree of a detached tree -/

section Crossing

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature)

/-- **A crossing node of the tree of a detached tree**: the cup `Y Yd` beside the colour wire, the crossing of the
colour wire with `Y` from its left, and the subtree between the identities of `Y` and `Yd`. -/
def PlusCatalogue.crossNodeC (s : Bool) (Y Yd : ℕ × Bool) (c : CExpr Q.R.signature) : CExpr Q.R.signature :=
  .comp (.tensor (.identity (Cat.colourPort ws s false)) (.cup Y))
    (.comp (.tensor (Cat.crossRight ws s false [Y]) (.identity Yd)) (.tensor (.identity Y) (.tensor c (.identity Yd))))

theorem treeMap_crossing (i : ℕ) (s : Bool) (key p : ℕ) (inv : Bool) (c : RTree) (j : ℕ) :
    Cat.treeMap ws leg i s (.crossing key p inv c) j = (Cat.treeMap ws leg i s c j).map fun cj =>
      (Cat.crossNodeC ws s (Cat.flatAddr ws p, !inv) (Cat.flatAddr ws p, !!inv) cj.1, cj.2) := by
  rw [PlusCatalogue.treeMap]
  cases inv <;> rfl

theorem readoutMap_succ (i : ℕ) (s : Bool) (k d p j : ℕ) {x z : ℕ} (h : readoutSplit ws p = some (x, z)) :
    Cat.readoutMap ws leg i s k (d + 1) p j = (Cat.readoutMap ws leg i s k d z j).map
      (Cat.crossNodeC ws s (Cat.flatAddr ws x, true) (Cat.flatAddr ws x, !true)) := by
  rw [PlusCatalogue.readoutMap, h]
  rfl

theorem absorbedNodes_succ_of_split {p x z : ℕ} (h : readoutSplit ws p = some (x, z)) (d : ℕ) :
    absorbedNodes ws p (d + 1) = x :: absorbedNodes ws z d := by
  rw [absorbedNodes, h]

/-- **The counter reached by the tree of a detached tree** is the end of the numbering of its local tensors. -/
theorem treeMap_snd_eq_localWords (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ) (F : CExpr Q.R.signature) (j' : ℕ),
    Cat.treeMap ws leg i s t j = some (F, j') → j' = (RTree.localWords Cat s t j).2 := by
  intro t
  refine RTree.rec
    (motive_1 := fun t => ∀ (j : ℕ) (F : CExpr Q.R.signature) (j' : ℕ),
      Cat.treeMap ws leg i s t j = some (F, j') → j' = (RTree.localWords Cat s t j).2)
    (motive_2 := fun cs => ∀ (j : ℕ) (F : CExpr Q.R.signature) (j' : ℕ),
      Cat.forestMap ws leg i s cs j = some (F, j') → j' = (RForest.localWords Cat s cs j).2)
    ?equality ?crossing ?readout ?corner ?nil ?cons t
  case equality =>
    intro cs ih j F j' h
    rw [PlusCatalogue.treeMap] at h
    rw [RTree.localWords]
    exact ih j F j' h
  case crossing =>
    intro key p inv c ih j F j' h
    rw [treeMap_crossing] at h
    obtain ⟨cj, hcj, hcF⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hcF
    rw [RTree.localWords, ← hcF.2]
    exact ih j cj.1 cj.2 hcj
  case readout =>
    intro key k p d j F j' h
    rw [PlusCatalogue.treeMap] at h
    obtain ⟨e₀, -, hcF⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hcF
    rw [RTree.localWords, ← hcF.2]
  case corner =>
    intro c j F j' h
    rw [PlusCatalogue.treeMap] at h
    cases h
  case nil =>
    intro j F j' h
    rw [PlusCatalogue.forestMap] at h
    cases h
  case cons =>
    intro t₀ rest iht ihr j F j' h
    cases rest with
    | nil =>
        rw [PlusCatalogue.forestMap] at h
        rw [RForest.localWords]
        exact iht j F j' h
    | cons t₁ rest' =>
        simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨dc, -, tj, htj, rj, hrj, hFeq⟩ := h
        simp only [Prod.mk.injEq] at hFeq
        rw [RForest.localWords, ← hFeq.2, ← iht (j + 1) tj.1 tj.2 htj]
        exact ihr tj.2 rj.1 rj.2 hrj

end Crossing

/-! ## The induction -/

section Induction

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature)
  (i : ℕ) (s : Bool) (I : IslandPorts Q.R.signature) (word : ℕ → Word) (lab : ℕ → ℕ) (Zw : ℕ → Word)
  (leafP : Letter → ℕ × Bool) (W : ℕ → Word)

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin Q.R.letters → ℕ} {σ : Fin Q.R.letters → H}
  {Pa : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (Q.R.signature.output k)) (WordIdx dim (Q.R.signature.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin Q.R.letters → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {X Xe : CompressedExpansion Q.R.signature} {ws₁ ws₂ : WordProgram} {fc : Fin Q.R.signature.coupons → Bool}
  {c₁ : Fin d} {aV a : Fin Q.R.letters}
  {R : ∀ v : List (Fin Q.R.letters), WordIdx dim v → WordIdx dim ([aV] ++ (v ++ [a])) → 𝕜}
  {cp : Expr Q.R.signature [aV] [a]}

local notation "TM" => TreeMatch A dim σ Pa mat Pi readers Θ code hr X Xe ws₁ ws₂ fc c₁ aV a R cp

/-- **A tree matched as a tree reads the colour wire with the variables of its local tensors.** -/
theorem varsAcc_of_treeMatch {F e : CExpr Q.R.signature} (h : TM F e) : VarsAcc X ws₁ a F := by
  intro u v E ps hE
  obtain ⟨hu, -, -, -, -, hl, -⟩ := h E ps hE
  refine ⟨hu, ?_⟩
  have h₀ := length_unitsForced_eq fc c₁ (wrapUnits F)
  simp only [islandSites] at hl
  omega

set_option maxHeartbeats 1000000 in
/-- **A relation closed under the steps of the tree holds between the tree of a detached tree and the enlarged
recursion of its tree of the strand**; in the matching instance, when the
equality tensor of three legs is one expression `dupC` at every counter, the product and bracketing steps hold for it
and the split of the enlarged COPY, every crossing node matches the enlarged strip on its word, and every listed readout
leaf matches its enlarged leaf. -/
theorem rel_treeMap (Rel : CExpr Q.R.signature → CExpr Q.R.signature → Prop) (hb : Backward ws) (Lw : List (ℕ × Word × Word)) (dupC : CExpr Q.R.signature)
    (hdup : ∀ (j : ℕ) (c : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], [Cat.colourLetter s false, Cat.colourLetter s false]) ∈ Lw → Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some c → c = dupC)
    (hforest : ∀ (F₁ e₁ : CExpr Q.R.signature) (L : List (CExpr Q.R.signature × CExpr Q.R.signature)),
      Rel F₁ e₁ → (∀ q ∈ L, Rel q.1 q.2) →
      Rel (pubForest dupC F₁ (L.map Prod.fst)) (privAcc (.table I.labDp I.leg I.leg2) e₁ (L.map Prod.snd)))
    (hstrip : ∀ (p : ℕ) (b : Bool) (c : GPTree) (kk : ℕ) (cj e : CExpr Q.R.signature), p < ws.length →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (.strip (Cat.nodePort ws p b) c) → Rel cj e →
      Rel (Cat.crossNodeC ws s (Cat.flatAddr ws p, b) (Cat.flatAddr ws p, !b) cj)
        (stripNodeC I (SymPlGH.Record.Direct.portWord word (Cat.nodePort ws p b)) kk e))
    (hleaf : ∀ (k p j kk : ℕ) (F : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ Lw → Cat.readoutMap ws leg i s k 0 p j = some F →
      Cat.ReadoutCovered ws s k 0 p → IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (.dec k) →
      ∃ e, islandBody I (.dec (lab k) (Zw k)) kk = some e ∧ Rel F e) :
    ∀ (t : RTree) (j kk : ℕ) (F : CExpr Q.R.signature) (j' : ℕ), Cat.treeMap ws leg i s t j = some (F, j') →
      (RTree.localWords Cat s t j).1 ⊆ Lw → Cat.TreeCovered ws s t → IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (Cat.detachedP ws t) →
      ∃ e, islandBody I ((Cat.detachedP ws t).toG word lab Zw) kk = some e ∧ Rel F e := by
  -- the readout leaves with their absorbed crossings
  have hread : ∀ (k d p j kk : ℕ) (F : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ Lw → Cat.readoutMap ws leg i s k d p j = some F →
      Cat.ReadoutCovered ws s k d p →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk
        ((absorbedNodes ws p d).foldr (fun x acc => GPTree.strip (Cat.nodePort ws x true) acc) (.dec k)) →
      ∃ e, islandBody I (((absorbedNodes ws p d).foldr (fun x acc => GPTree.strip (Cat.nodePort ws x true) acc)
        (.dec k)).toG word lab Zw) kk = some e ∧ Rel F e := by
    intro k d
    induction d with
    | zero =>
        intro p j kk F hm hF hcov hpl
        exact hleaf k p j kk F hm hF hcov hpl
    | succ d ih =>
        intro p j kk F hm hF hcov hpl
        obtain ⟨x, z, hsp, hx, -, hz⟩ := (Cat.readoutCovered_succ ws s k d p).mp hcov
        rw [absorbedNodes_succ_of_split ws hsp] at hpl ⊢
        rw [readoutMap_succ Cat ws leg i s k d p j hsp] at hF
        obtain ⟨inner, hin, rfl⟩ := Option.map_eq_some_iff.mp hF
        simp only [List.foldr_cons] at hpl ⊢
        obtain ⟨e, he, hT⟩ := ih z j (kk + 3) inner hm hin hz (islandPlaced_strip hpl).1
        refine ⟨_, ?_, hstrip x true _ kk inner e hx hpl hT⟩
        rw [GPTree.toG, islandBody_strip, he]
        rfl
  intro t
  refine RTree.rec
    (motive_1 := fun t => ∀ (j kk : ℕ) (F : CExpr Q.R.signature) (j' : ℕ),
      Cat.treeMap ws leg i s t j = some (F, j') → (RTree.localWords Cat s t j).1 ⊆ Lw → Cat.TreeCovered ws s t →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (Cat.detachedP ws t) →
      ∃ e, islandBody I ((Cat.detachedP ws t).toG word lab Zw) kk = some e ∧ Rel F e)
    (motive_2 := fun cs => ∀ (j : ℕ) (F : CExpr Q.R.signature) (j' : ℕ) (acc : GPTree) (kk : ℕ),
      Cat.forestMap ws leg i s cs j = some (F, j') → (RForest.localWords Cat s cs j).1 ⊆ Lw →
      Cat.ForestCovered ws s cs →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (Cat.detachedPF ws cs acc) →
      ∃ (F₁ e₁ : CExpr Q.R.signature) (L : List (CExpr Q.R.signature × CExpr Q.R.signature)),
        F = pubForest dupC F₁ (L.map Prod.fst) ∧ Rel F₁ e₁ ∧ (∀ q ∈ L, Rel q.1 q.2) ∧
        islandBody I ((Cat.detachedPF ws cs acc).toG word lab Zw) kk =
          (e₁ :: L.map Prod.snd).foldl (accStep (.table I.labDp I.leg I.leg2))
            (islandBody I (acc.toG word lab Zw) (kk + (Cat.detachedPF ws cs .unit).islandWords)))
    ?equality ?crossing ?readout ?corner ?nil ?cons t
  case equality =>
    intro cs ih j kk F j' hF hsub hcov hpl
    rw [PlusCatalogue.treeMap] at hF
    rw [RTree.localWords] at hsub
    rw [PlusCatalogue.TreeCovered] at hcov
    rw [PlusCatalogue.detachedP] at hpl ⊢
    obtain ⟨F₁, e₁, L, rfl, h₁, hL, hbody⟩ := ih j F j' .unit kk hF hsub hcov hpl
    refine ⟨privAcc (.table I.labDp I.leg I.leg2) e₁ (L.map Prod.snd), ?_, ?_⟩
    · rw [hbody]
      simp only [GPTree.toG, islandBody, List.foldl_cons, accStep]
      exact foldl_accStep_some _ _ _
    · exact hforest F₁ e₁ L h₁ hL
  case crossing =>
    intro key p inv c ih j kk F j' hF hsub hcov hpl
    rw [RTree.localWords] at hsub
    rw [treeMap_crossing] at hF
    obtain ⟨cj, hcj, hcF⟩ := Option.map_eq_some_iff.mp hF
    simp only [Prod.mk.injEq] at hcF
    obtain ⟨rfl, -⟩ := hcF
    rw [PlusCatalogue.TreeCovered] at hcov
    rw [PlusCatalogue.detachedP] at hpl ⊢
    obtain ⟨e, he, hT⟩ := ih j (kk + 3) cj.1 cj.2 hcj hsub hcov.2 (islandPlaced_strip hpl).1
    refine ⟨_, ?_, hstrip p (!inv) _ kk cj.1 e hcov.1 hpl hT⟩
    rw [GPTree.toG, islandBody_strip, he]
    rfl
  case readout =>
    intro key k p dd j kk F j' hF hsub hcov hpl
    rw [RTree.localWords] at hsub
    rw [PlusCatalogue.treeMap] at hF
    obtain ⟨e₀, he₀, hcF⟩ := Option.map_eq_some_iff.mp hF
    simp only [Prod.mk.injEq] at hcF
    obtain ⟨rfl, -⟩ := hcF
    rw [PlusCatalogue.TreeCovered] at hcov
    rw [PlusCatalogue.detachedP, PlusCatalogue.readoutP, absorbedNodes_min ws hb] at hpl ⊢
    exact hread k dd p j kk e₀ (hsub (List.mem_singleton_self _)) he₀ hcov.2 hpl
  case corner =>
    intro _ j kk F j' _ _ hcov
    rw [PlusCatalogue.TreeCovered] at hcov
    exact hcov.elim
  case nil =>
    intro j F j' acc kk _ _ hcov
    rw [PlusCatalogue.ForestCovered] at hcov
    exact hcov.elim
  case cons =>
    intro t₀ rest iht ihr j F j' acc kk hF hsub hcov hpl
    cases rest with
    | nil =>
        rw [PlusCatalogue.forestMap] at hF
        rw [RForest.localWords] at hsub
        rw [PlusCatalogue.ForestCovered] at hcov
        simp only [PlusCatalogue.detachedPF] at hpl ⊢
        obtain ⟨e, he, hT⟩ := iht j kk F j' hF hsub hcov (islandPlaced_prod hpl).1
        refine ⟨F, e, [], rfl, hT, fun q hq => by simp at hq, ?_⟩
        rw [GPTree.toG, islandBody_prod_of_left I he]
        simp only [List.map_nil, List.foldl_cons, List.foldl_nil, GPTree.islandWords, Nat.add_zero,
          GPTree.islandWords_toG]
    | cons t₁ rest' =>
        simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hF
        obtain ⟨dc, hdc, tj, htj, rj, hrj, hFeq⟩ := hF
        have hsub' := hsub
        rw [RForest.localWords] at hsub'
        obtain rfl := hdup j dc (hsub' List.mem_cons_self) hdc
        have hend := treeMap_snd_eq_localWords Cat ws leg i s t₀ (j + 1) tj.1 tj.2 htj
        simp only [Prod.mk.injEq] at hFeq
        obtain ⟨rfl, -⟩ := hFeq
        obtain ⟨-, hct, hcr⟩ : (Cat.eqDup s).isSome ∧ Cat.TreeCovered ws s t₀ ∧
            Cat.ForestCovered ws s (.cons t₁ rest') := by
          rw [PlusCatalogue.ForestCovered] at hcov <;> first | exact hcov | (intro h; cases h)
        rw [PlusCatalogue.detachedPF] at hpl
        obtain ⟨F₁', e₁', L', hFr, hT₁', hL', hbody⟩ := ihr tj.2 rj.1 rj.2 (.prod (Cat.detachedP ws t₀) acc) kk
          hrj (fun x hx => hsub' (List.mem_cons_of_mem _ (List.mem_append_right _ (hend ▸ hx)))) hcr hpl
        have hpa := islandPlaced_detachedPF_acc Cat ws hpl
        obtain ⟨et, het, hTt⟩ := iht (j + 1) _ tj.1 tj.2 htj
          (fun x hx => hsub' (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) hct (islandPlaced_prod hpa).1
        refine ⟨tj.1, et, (F₁', e₁') :: L', by rw [hFr]; rfl, hTt, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hT₁'
          · exact hL' q hq
        · have e1 : Cat.detachedPF ws (.cons t₀ (.cons t₁ rest')) acc =
              Cat.detachedPF ws (.cons t₁ rest') (.prod (Cat.detachedP ws t₀) acc) := by
            rw [PlusCatalogue.detachedPF]
          have e2 : Cat.detachedPF ws (.cons t₀ (.cons t₁ rest')) .unit =
              Cat.detachedPF ws (.cons t₁ rest') (.prod (Cat.detachedP ws t₀) .unit) := by
            rw [PlusCatalogue.detachedPF]
          have hw := islandWords_detachedPF Cat ws (.cons t₁ rest') (.prod (Cat.detachedP ws t₀) .unit)
          have hoff : kk + (Cat.detachedPF ws (.cons t₁ rest') .unit).islandWords +
              ((Cat.detachedP ws t₀).toG word lab Zw).islandWords =
              kk + (Cat.detachedPF ws (.cons t₁ rest') (.prod (Cat.detachedP ws t₀) .unit)).islandWords := by
            rw [hw, GPTree.islandWords_toG]
            simp only [GPTree.islandWords]
            omega
          rw [e1, e2, hbody, GPTree.toG, islandBody_prod_of_left I het, hoff]
          simp only [List.map_cons, List.foldl_cons]

/-- **The tree of a detached tree matches the enlarged recursion of its tree of the strand**, when the
equality tensor of three legs is one expression `dupC` at every counter, the product and bracketing steps hold for it
and the split of the enlarged COPY, every crossing node matches the enlarged strip on its word, and every listed readout
leaf matches its enlarged leaf. -/
theorem treeMatch_treeMap (hb : Backward ws) (Lw : List (ℕ × Word × Word)) (dupC : CExpr Q.R.signature)
    (hdup : ∀ (j : ℕ) (c : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], [Cat.colourLetter s false, Cat.colourLetter s false]) ∈ Lw →
      Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some c → c = dupC)
    (hprod : ∀ {Fa Fb ea eb : CExpr Q.R.signature}, TM Fa ea → TM Fb eb →
      TM (.comp dupC (.tensor Fa Fb)) (.comp (.table I.labDp I.leg I.leg2) (.tensor ea eb)))
    (hassoc : ∀ {FA FB FC e : CExpr Q.R.signature}, VarsAcc X ws₁ a FA → VarsAcc X ws₁ a FB → VarsAcc X ws₁ a FC →
      TM (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e →
      TM (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e)
    (hvacc : ∀ {FA FB : CExpr Q.R.signature}, VarsAcc X ws₁ a FA → VarsAcc X ws₁ a FB →
      VarsAcc X ws₁ a (.comp dupC (.tensor FA FB)))
    (hstrip : ∀ (p : ℕ) (b : Bool) (c : GPTree) (kk : ℕ) (cj e : CExpr Q.R.signature), p < ws.length →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (.strip (Cat.nodePort ws p b) c) → TM cj e →
      TM (Cat.crossNodeC ws s (Cat.flatAddr ws p, b) (Cat.flatAddr ws p, !b) cj)
        (stripNodeC I (SymPlGH.Record.Direct.portWord word (Cat.nodePort ws p b)) kk e))
    (hleaf : ∀ (k p j kk : ℕ) (F : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ Lw → Cat.readoutMap ws leg i s k 0 p j = some F →
      Cat.ReadoutCovered ws s k 0 p → IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (.dec k) →
      ∃ e, islandBody I (.dec (lab k) (Zw k)) kk = some e ∧ TM F e) :
    ∀ (t : RTree) (j kk : ℕ) (F : CExpr Q.R.signature) (j' : ℕ), Cat.treeMap ws leg i s t j = some (F, j') →
      (RTree.localWords Cat s t j).1 ⊆ Lw → Cat.TreeCovered ws s t →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (Cat.detachedP ws t) →
      ∃ e, islandBody I ((Cat.detachedP ws t).toG word lab Zw) kk = some e ∧ TM F e :=
  rel_treeMap Cat ws leg i s I word lab Zw leafP W TM hb Lw dupC hdup
    (fun F₁ e₁ L h₁ hL => treeMatch_forest dupC _ hprod hassoc hvacc F₁ e₁ L h₁ (varsAcc_of_treeMatch h₁)
      fun q hq => ⟨hL q hq, varsAcc_of_treeMatch (hL q hq)⟩) hstrip hleaf

end Induction

end SymPlGH.Paper.Section14Record
