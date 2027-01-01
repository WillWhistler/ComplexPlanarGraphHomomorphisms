module

public import SymPlGH.Even.Direct.Route.RouteIslandCores
public import SymPlGH.Even.Direct.RecipeAnchorsShape
public import SymPlGH.Even.Direct.PortsInFuse
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandEnlarge

/-!
# The island cores of the owner recipes from their shapes

Lemma 14.37 (the island cores; at the root of the tree the enlarged disk is `u`),
Lemma 14.22 (the island owner fed by its vacuum), Lemma 14.23.

Every owner recipe with a shape of the route (`RouteRecipeShape`) has, at each of its islands (`Expr.IslandsR`), an
island core whose decoders are decoders of a shore read at coupons of the core (`RouteRecipeShape.islandsR`): the
completed owners and the junctions have no closure coupon; the owner of a retired island is its vacuum, no closure
coupon, followed by its enlarged recipe, an island core at the labels of its strand (`islandCoreR_islandJE`); the
ungluing keeps the islands of the owner it unglues, the current cup being no closure coupon; and the fusion keeps the
islands of the owners of its disk, its own coupons, the coupons of the disk, the vacua, the transports and the adjoint
products, being no closure coupons (`ReplayTable.FoldedExtraction.fusedOwner_islandsR`). The property at the islands
passes to every property implied at the islands by the coupons of the recipe (`Expr.islandsR_mono`); in particular an
island core whose decoders are admitted at the coupons of the recipe is an island core for the test admitting them
(`islandCoreR_mono_dec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Monotonicity -/

section Mono

variable {closeL localL stripL leafL : ℕ → Bool}

/-- **The enlarged form holds for a weaker decoder test.** -/
theorem enlargedR_mono_dec {decOK decOK' : ℕ → ℕ → ℕ → Prop} (hd : ∀ d s t, decOK d s t → decOK' d s t)
    {U : SymPlGH.Record.Direct.Expr} (h : EnlargedR localL stripL leafL decOK U) :
    EnlargedR localL stripL leafL decOK' U := by
  induction h with
  | node hl _ ih => exact .node hl ih
  | tensor _ _ ihf ihg => exact .tensor ihf ihg
  | strip hl _ ih => exact .strip hl ih
  | leaf hl => exact .leaf hl
  | decLeaf hdec hl => exact .decLeaf (hd _ _ _ hdec) hl

/-- **An island core is one for a weaker decoder test.** -/
theorem islandCoreR_mono_dec {decOK decOK' : ℕ → ℕ → ℕ → Prop} (hd : ∀ d s t, decOK d s t → decOK' d s t)
    {e : SymPlGH.Record.Direct.Expr} (h : IslandCoreR closeL localL stripL leafL decOK e) :
    IslandCoreR closeL localL stripL leafL decOK' e := by
  cases e with
  | comp f U =>
      cases f with
      | coupon l s t => exact ⟨h.1, enlargedR_mono_dec hd h.2⟩
      | identity _ => exact h.elim
      | cup _ => exact h.elim
      | cap _ => exact h.elim
      | comp _ _ => exact h.elim
      | tensor _ _ => exact h.elim
  | coupon _ _ _ => exact h.elim
  | identity _ => exact h.elim
  | cup _ => exact h.elim
  | cap _ => exact h.elim
  | tensor _ _ => exact h.elim

/-- **A property at the islands passes to a weaker one** at the islands whose coupons are coupons of the recipe. -/
theorem Expr.islandsR_mono {P Q : SymPlGH.Record.Direct.Expr → Prop} :
    ∀ {r : SymPlGH.Record.Direct.Expr}, Expr.IslandsR closeL P r →
      (∀ e, (∀ c ∈ recipeTriples e, c ∈ recipeTriples r) → P e → Q e) → Expr.IslandsR closeL Q r
  | .comp _ _, h, hPQ => ⟨fun hi => hPQ _ (fun _ hc => hc) (h.1 hi),
      Expr.islandsR_mono h.2.1 fun e he hP => hPQ e (fun c hc => List.mem_append_left _ (he c hc)) hP,
      Expr.islandsR_mono h.2.2 fun e he hP => hPQ e (fun c hc => List.mem_append_right _ (he c hc)) hP⟩
  | .tensor _ _, h, hPQ =>
    ⟨Expr.islandsR_mono h.1 fun e he hP => hPQ e (fun c hc => List.mem_append_left _ (he c hc)) hP,
      Expr.islandsR_mono h.2 fun e he hP => hPQ e (fun c hc => List.mem_append_right _ (he c hc)) hP⟩
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial

/-- A composite failing the island test has the property at its islands when both arms do. -/
theorem Expr.IslandsR.comp_of {P : SymPlGH.Record.Direct.Expr → Prop} {f g : SymPlGH.Record.Direct.Expr}
    (hi : isIslandR closeL (.comp f g) = false) (hf : Expr.IslandsR closeL P f) (hg : Expr.IslandsR closeL P g) :
    Expr.IslandsR closeL P (.comp f g) :=
  ⟨fun h => absurd (hi.symm.trans h) Bool.false_ne_true, hf, hg⟩

/-- A composite whose first arm is no closure coupon fails the island test. -/
theorem isIslandR_comp_of_head {f g : SymPlGH.Record.Direct.Expr}
    (hf : ∀ l s t, f = .coupon l s t → closeL l = false) : isIslandR closeL (.comp f g) = false := by
  cases f with
  | coupon l s t => exact hf l s t rfl
  | _ => rfl

end Mono

/-! ## The enlarged recipe of an island owner -/

section Island

variable (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ) (A : ℕ)

/-- The decoder of an enlarged branch is a coupon of the branch, on the empty word and the decoder word of its graft. -/
theorem mem_triples_enlargedBranch (dec j : ℕ) :
    ∀ (k : ℕ) (links : List StripLink),
      (dec, ta.empty, ta.decWord j) ∈ recipeTriples (ta.enlargedBranch ea ws lab A dec j k links)
  | _, [] => by
      simp [TreeAddrs.enlargedBranch, TreeAddrs.enlargedLeaf, TreeAddrs.decoderStep, recipeTriples]
  | k, _ :: rest => by
      have h := mem_triples_enlargedBranch dec j (k + 1) rest
      simp [TreeAddrs.enlargedBranch, recipeTriples, h]

/-- The decoders of the grafts are coupons of the enlarged COPY, on the empty word and their decoder words. -/
theorem mem_triples_enlargedComb :
    ∀ (j : ℕ) (gs : List GraftedDecoder) (i : ℕ) (hi : i < gs.length),
      ((gs.get ⟨i, hi⟩).decoder, ta.empty, ta.decWord (j + i)) ∈ recipeTriples (ta.enlargedComb ea ws lab A j gs)
  | _, [], _, hi => absurd hi (by simp)
  | j, [g], i, hi => by
      obtain rfl : i = 0 := by simpa using hi
      exact mem_triples_enlargedBranch ta ea ws lab A g.decoder j 0 g.links
  | j, g :: g' :: gs, i, hi => by
      simp only [TreeAddrs.enlargedComb, recipeTriples, List.mem_append]
      cases i with
      | zero => exact Or.inr (Or.inl (mem_triples_enlargedBranch ta ea ws lab A g.decoder j 0 g.links))
      | succ i =>
          refine Or.inr (Or.inr ?_)
          have := mem_triples_enlargedComb (j + 1) (g' :: gs) i (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- The decoders of the grafts are coupons of the enlarged recipe of the island owner. -/
theorem mem_triples_islandJE (ad : IslandAddrs) (N chartL : ℕ) (gs : List GraftedDecoder) (i : ℕ)
    (hi : i < gs.length) :
    ((gs.get ⟨i, hi⟩).decoder, ta.empty, ta.decWord i) ∈ recipeTriples (islandJE ta ea ws lab A ad N chartL gs) := by
  have h := mem_triples_enlargedComb ta ea ws lab A 0 gs i hi
  simp only [Nat.zero_add] at h
  simp only [islandJE, TreeAddrs.enlargedTree, recipeTriples, List.mem_append]
  exact Or.inr (Or.inr h)

end Island

/-! ## The islands of the shapes -/

section Shape

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A decoder of a shore at a coupon of the recipe `e`**, on its words. -/
def DecIn (e : SymPlGH.Record.Direct.Expr) (d s t : ℕ) : Prop :=
  (d, s, t) ∈ recipeTriples e ∧ d ∈ T.decoders false ++ T.decoders true

variable (closeL localL stripL leafL : ℕ → Bool)

/-- **The island property of the shapes**: an island core whose decoders are decoders of a shore at its own coupons. -/
def ShapeIsland (e : SymPlGH.Record.Direct.Expr) : Prop :=
  IslandCoreR closeL localL stripL leafL (DecIn T e) e

variable (listOne : ℕ → Bool)

/-- **The label facts of the island cores**: the closure labels are tables, none of them is an old label, the transport
label or a decoder, the local, strip and leaf labels are no closure labels, and the labels of the island shapes on the
strand of a shore are closure (at a chart of the shore), local, strip and leaf labels. -/
structure IslandLabelFacts : Prop where
  one : ∀ l, closeL l = true → listOne l = true
  old : ∀ l ∈ T.oldLabels, closeL l = false
  tr : closeL T.transportLabel = false
  dec : ∀ s, ∀ d ∈ T.decoders s, closeL d = false
  loc : ∀ l, localL l = true → closeL l = false
  str : ∀ l, stripL l = true → closeL l = false
  leaf : ∀ l, leafL l = true → closeL l = false
  cl : ∀ s, ∀ ch ∈ T.charts s, ∀ N, closeL (T.islandLabel (.cl (T.L.strand s) N ch)) = true
  cu : ∀ s, localL (T.islandLabel (.cu (T.L.strand s))) = true
  dp : ∀ s, localL (T.islandLabel (.dp (T.L.strand s))) = true
  sl : ∀ s Y, stripL (T.islandLabel (.sl (T.L.strand s) Y)) = true
  dl : ∀ s Z, leafL (T.islandLabel (.dl (T.L.strand s) Z)) = true

variable {T closeL localL stripL leafL listOne}

/-- A label not of list one is not a closing label. -/
theorem IslandLabelFacts.of_listOne (F : IslandLabelFacts T closeL localL stripL leafL listOne) {l : ℕ}
    (h : listOne l = false) : closeL l = false := by
  cases hc : closeL l
  · rfl
  · rw [F.one l hc] at h
    cases h

/-- A recipe of occurrences, identities and caps has no closure coupon. -/
theorem noCloseCoupon_of_occTree (F : IslandLabelFacts T closeL localL stripL leafL listOne) {decoder : ℕ → Bool} :
    ∀ {r : SymPlGH.Record.Direct.Expr}, r.OccTreeShape listOne decoder → NoCloseCoupon closeL r
  | .coupon _ _ _, h => F.of_listOne h.1
  | .identity _, _ => trivial
  | .cup _, h => h.elim
  | .cap _, _ => trivial
  | .comp _ _, h => ⟨noCloseCoupon_of_occTree F h.1, noCloseCoupon_of_occTree F h.2⟩
  | .tensor _ _, h => ⟨noCloseCoupon_of_occTree F h.1, noCloseCoupon_of_occTree F h.2⟩

/-- The leg through the current cup has no closure coupon when the cup is none. -/
theorem noCloseCoupon_cupSnake {κ e₀ w z : ℕ} (h : closeL κ = false) : NoCloseCoupon closeL (cupSnake κ e₀ w z) :=
  ⟨⟨h, trivial⟩, trivial, trivial⟩

/-- **The enlarged recipe of a retired island is an island core** (Lemmas 14.22 and 14.37) at the labels of the strand
of its shore, its closure at a chart of the shore, its decoders the decoders of its grafts. -/
theorem shapeIsland_islandJE (F : IslandLabelFacts T closeL localL stripL leafL listOne) (s : Bool)
    {ta : TreeAddrs} {ea : EnlargedAddrs} {ws : WordProgram} {ad : IslandAddrs} {N chartL : ℕ}
    {gs : List GraftedDecoder} (hgs : ∀ g ∈ gs, g.decoder ∈ T.decoders s) (hne : gs ≠ [])
    (hch : chartL ∈ T.charts s) :
    ShapeIsland T closeL localL stripL leafL (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs) := by
  have hdecIn : ∀ i (hi : i < gs.length), DecIn T (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)
      (gs.get ⟨i, hi⟩).decoder ta.empty (ta.decWord i) := by
    intro i hi
    refine ⟨mem_triples_islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs i hi, ?_⟩
    have hd := hgs _ (List.get_mem gs ⟨i, hi⟩)
    cases s
    · exact List.mem_append_left _ hd
    · exact List.mem_append_right _ hd
  exact islandCoreR_islandJE closeL localL stripL leafL
    (DecIn T (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)) ta ea ws T.islandLabel (T.L.strand s)
    ad N chartL (F.cl s chartL hch N) (F.cu s) (F.dp s) (F.sl s) (F.dl s) hne hdecIn

/-- **The owner of a retired island has its islands at its island core** (Lemmas 14.22 and 14.37): its vacuum is no
closure coupon, and its enlarged recipe is an island core at the labels of the strand of its shore
(`shapeIsland_islandJE`). -/
theorem islandsR_islandOwner (F : IslandLabelFacts T closeL localL stripL leafL listOne) (s : Bool) {e ω src tgt : ℕ}
    {ta : TreeAddrs} {ea : EnlargedAddrs} {ws : WordProgram} {ad : IslandAddrs} {N chartL : ℕ}
    {gs : List GraftedDecoder} (hω : listOne ω = false) (hgs : ∀ g ∈ gs, g.decoder ∈ T.decoders s) (hne : gs ≠ [])
    (hch : chartL ∈ T.charts s) :
    Expr.IslandsR closeL (ShapeIsland T closeL localL stripL leafL)
      (.comp (islandVacua s e (.coupon ω src tgt))
        (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)) := by
  have hV : NoCloseCoupon closeL (islandVacua s e (.coupon ω src tgt)) := by
    cases s
    · exact ⟨trivial, F.of_listOne hω⟩
    · exact ⟨F.of_listOne hω, trivial⟩
  have hc := shapeIsland_islandJE (ta := ta) (ea := ea) (ws := ws) (ad := ad) (N := N) F s hgs hne hch
  refine Expr.islandsR_owner F.loc F.str F.leaf (fun d _ _ h => ?_) hV hc hc
  rcases List.mem_append.mp h.2 with h' | h'
  · exact F.dec false d h'
  · exact F.dec true d h'

end Shape

/-! ## The pieces of the fusion -/

section Pieces

variable {closeL : ℕ → Bool} {P : SymPlGH.Record.Direct.Expr → Prop}

/-- Identity expressions have admissible islands. -/
theorem islandsR_idsE (e₀ : ℕ) : ∀ as : List ℕ, Expr.IslandsR closeL P (idsE e₀ as)
  | [] => trivial
  | _ :: as => ⟨trivial, islandsR_idsE e₀ as⟩

/-- A bend has admissible islands when its body does. -/
theorem islandsR_bendE {e₀ s₁ : ℕ} {is os : List ℕ} {β : SymPlGH.Record.Direct.Expr}
    (hβ : Expr.IslandsR closeL P β) : Expr.IslandsR closeL P (bendE e₀ s₁ is os β) :=
  Expr.IslandsR.comp_of rfl ⟨islandsR_idsE e₀ is, hβ⟩ ⟨trivial, islandsR_idsE e₀ os⟩

/-- An input bend has admissible islands when its body does. -/
theorem islandsR_bendInE {e₀ c d : ℕ} {us : List ℕ} {g : SymPlGH.Record.Direct.Expr}
    (hg : Expr.IslandsR closeL P g) : Expr.IslandsR closeL P (bendInE e₀ c d us g) :=
  Expr.IslandsR.comp_of rfl ⟨islandsR_idsE e₀ us, trivial⟩ ⟨hg, trivial⟩

/-- An output bend has admissible islands when its body does. -/
theorem islandsR_bendOutE {e₀ c d : ℕ} {vs : List ℕ} {f : SymPlGH.Record.Direct.Expr}
    (hf : Expr.IslandsR closeL P f) : Expr.IslandsR closeL P (bendOutE e₀ c d vs f) :=
  Expr.IslandsR.comp_of rfl ⟨trivial, hf⟩ ⟨trivial, islandsR_idsE e₀ vs⟩

/-- Rotating past has admissible islands when its parts do. -/
theorem islandsR_rotPastE {e₀ a a' : ℕ} {us rs : List ℕ} {T J : SymPlGH.Record.Direct.Expr}
    (hT : Expr.IslandsR closeL P T) (hJ : Expr.IslandsR closeL P J) :
    Expr.IslandsR closeL P (rotPastE e₀ a a' us rs T J) :=
  Expr.IslandsR.comp_of rfl (Expr.IslandsR.comp_of rfl (Expr.IslandsR.comp_of rfl ⟨islandsR_idsE e₀ us, trivial⟩
    ⟨hT, trivial⟩) ⟨trivial, hJ, trivial⟩) ⟨trivial, islandsR_idsE e₀ rs, trivial⟩

/-- Capping has admissible islands when its body does and is not headed by a closing coupon. -/
theorem islandsR_capAtE {e₀ a' : ℕ} {ls rs : List ℕ} {J : SymPlGH.Record.Direct.Expr}
    (hJ : Expr.IslandsR closeL P J) (hhead : ∀ l s t, J = .coupon l s t → closeL l = false) :
    Expr.IslandsR closeL P (capAtE e₀ a' ls rs J) :=
  Expr.IslandsR.comp_of (isIslandR_comp_of_head hhead) hJ ⟨islandsR_idsE e₀ ls, trivial, islandsR_idsE e₀ rs⟩

/-- The transition has admissible islands. -/
theorem islandsR_tauE {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {e₀ x a b c m c' m' : ℕ} :
    Expr.IslandsR closeL P (T.tauE e₀ x a b c m c' m') :=
  islandsR_bendOutE (islandsR_bendInE trivial)

/-- The current split has admissible islands. -/
theorem islandsR_currentSplitE {e₀ c s₁ pw l r lab : ℕ} :
    Expr.IslandsR closeL P (ReplayTable.currentSplitE e₀ c s₁ pw l r lab) :=
  islandsR_bendE trivial

end Pieces

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} {closeL : ℕ → Bool} {P : SymPlGH.Record.Direct.Expr → Prop}

/-- The optional identity has admissible islands. -/
theorem islandsR_idOpt (o : Option ℕ) : Expr.IslandsR closeL P (X.idOpt F o) := by
  cases o <;> trivial

/-- The optional vacuum expression has admissible islands. -/
theorem islandsR_vexprE (o : Option ℕ) : Expr.IslandsR closeL P (X.vexprE F o) := by
  cases o <;> trivial

/-- The optional transition has admissible islands. -/
theorem islandsR_tauOpt (x : ℕ) (o : Option ℕ) : Expr.IslandsR closeL P (X.tauOpt F ws x o) := by
  cases o with
  | none => trivial
  | some ω =>
    by_cases hE : ws.word x = []
    · rw [X.tauOpt_nil hE]
      trivial
    · rw [X.tauOpt_of_ne hE]
      exact islandsR_tauE T

/-- The pair transition has admissible islands. -/
theorem islandsR_pairTransE (x : ℕ) (fb fa : Option ℕ) : Expr.IslandsR closeL P (X.pairTransE F ws x fb fa) :=
  Expr.IslandsR.comp_of rfl ⟨X.islandsR_idOpt _, X.islandsR_tauOpt x _⟩ ⟨X.islandsR_tauOpt x _, X.islandsR_idOpt _⟩

/-- Joining a vacuum has admissible islands. -/
theorem islandsR_vjoinE (ω : ℕ) (o : Option ℕ) : Expr.IslandsR closeL P (X.vjoinE F ω o) := by
  cases o with
  | none => exact X.islandsR_idOpt (some ω)
  | some ω₂ => exact islandsR_currentSplitE

/-- Prepending a vacuum has admissible islands. -/
theorem islandsR_vprependE (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) :
    Expr.IslandsR closeL P (X.vprependE F ws o s fb fa) := by
  cases o with
  | none => exact ⟨X.islandsR_idOpt _, X.islandsR_idOpt _⟩
  | some ω =>
    cases s with
    | true => exact ⟨X.islandsR_vjoinE ω _, X.islandsR_idOpt _⟩
    | false =>
      exact Expr.IslandsR.comp_of rfl ⟨X.islandsR_idOpt _, X.islandsR_vjoinE ω _⟩
        ⟨X.islandsR_tauOpt _ _, X.islandsR_idOpt _⟩

/-- A composite headed by a vacuum prepend is not an island. -/
theorem isIslandR_vprependE (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) (g : SymPlGH.Record.Direct.Expr) :
    isIslandR closeL (.comp (X.vprependE F ws o s fb fa) g) = false := by
  cases o with
  | none => rfl
  | some ω => cases s <;> rfl

/-- The vacuum normal form has admissible islands. -/
theorem islandsR_vnormE : ∀ fs : List (Option ℕ × Bool), Expr.IslandsR closeL P (X.vnormE F ws fs)
  | [] => trivial
  | (_, _) :: fs => Expr.IslandsR.comp_of (X.isIslandR_vprependE _ _ _ _ _) (X.islandsR_vprependE _ _ _ _)
      ⟨X.islandsR_idOpt _, islandsR_vnormE fs⟩

variable (closeL P) in
/-- **The payload of a node of the fusion with the property at its islands**: its map has it and is no closure
coupon. -/
def PayIslands (pay : NFPay K) : Prop :=
  Expr.IslandsR closeL P pay.map ∧ ∀ l s t, pay.map = .coupon l s t → closeL l = false

variable {pa : ℕ × Bool → ℕ}

/-- Rotating a payload keeps its islands admissible. -/
theorem islandsR_rotPay (p : ℕ × Bool) (rest : List (ℕ × Bool)) {pay : NFPay K} (h : PayIslands closeL P pay) :
    PayIslands closeL P (X.rotPay F ws pa p rest pay) :=
  ⟨islandsR_rotPastE (X.islandsR_pairTransE _ _ _) h.1, fun _ _ _ e => by
    simp [FoldedExtraction.rotPay, rotPastE] at e⟩

omit [Field K] [StarRing K] in
/-- Capping a payload keeps its islands admissible. -/
theorem islandsR_capNFPay (q' : ℕ × Bool) (L R : List (ℕ × Bool)) {pay : NFPay K} (h : PayIslands closeL P pay) :
    PayIslands closeL P (capNFPay F pa q' L R pay) :=
  ⟨islandsR_capAtE h.1 h.2, fun _ _ _ e => by simp [capNFPay, capAtE] at e⟩

/-- The tensor of payloads keeps their islands admissible. -/
theorem islandsR_tensorPay {pay₁ pay₂ : NFPay K} (h₁ : PayIslands closeL P pay₁) (h₂ : PayIslands closeL P pay₂) :
    PayIslands closeL P (X.tensorPay F ws pay₁ pay₂) :=
  ⟨Expr.IslandsR.comp_of rfl (X.islandsR_vnormE _) ⟨h₁.1, h₂.1⟩, fun _ _ _ e => by
    simp [FoldedExtraction.tensorPay] at e⟩

/-- Iterated rotation keeps the islands admissible. -/
theorem PayIslands.rotKNF : ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), PayIslands closeL P x.2 →
    PayIslands closeL P (X.rotKNF F ws pa k x).2
  | 0, _, h => h
  | _ + 1, ([],_), h => h
  | k + 1, (p :: row,pay), h => by
    rw [FoldedExtraction.rotKNF]
    exact PayIslands.rotKNF k _ (X.islandsR_rotPay p row h)

/-- Fusion keeps the islands admissible. -/
theorem PayIslands.fuseNF (p : ℕ × Bool) {x y : List (ℕ × Bool) × NFPay K} (hx : PayIslands closeL P x.2)
    (hy : PayIslands closeL P y.2) : PayIslands closeL P (X.fuseNF F ws pa p x y).2 :=
  islandsR_capNFPay _ _ _ (X.islandsR_tensorPay (PayIslands.rotKNF X _ y hy) (PayIslands.rotKNF X _ x hx))

/-- Capping a loop keeps the islands admissible. -/
theorem PayIslands.capLoopNF (p : ℕ × Bool) {x : List (ℕ × Bool) × NFPay K} (hx : PayIslands closeL P x.2) :
    PayIslands closeL P (X.capLoopNF F ws pa p x).2 :=
  islandsR_capNFPay _ _ _ (PayIslands.rotKNF X _ x hx)

/-- An elimination step keeps the islands admissible. -/
theorem PayIslands.elimStepNF {nodes : List (List (ℕ × Bool) × NFPay K)} (h : ∀ x ∈ nodes, PayIslands closeL P x.2) :
    ∀ x ∈ X.elimStepNF F ws pa nodes, PayIslands closeL P x.2 := by
  unfold FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p,x,y,rest⟩ := q
    obtain ⟨perm,-,-⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact PayIslands.fuseNF X p (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p,x,rest⟩ := q
      obtain ⟨perm,-,-⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact PayIslands.capLoopNF X p (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

/-- Elimination keeps the islands admissible. -/
theorem PayIslands.eliminateNF :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, PayIslands closeL P x.2) →
      ∀ x ∈ X.eliminateNF F ws pa k nodes, PayIslands closeL P x.2
  | 0, _, h => h
  | k + 1, _, h => PayIslands.eliminateNF k _ (PayIslands.elimStepNF X h)

/-- Closing the nodes keeps the islands admissible. -/
theorem PayIslands.closeNF : ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, PayIslands closeL P x.2) →
    PayIslands closeL P (X.closeNF F ws nodes).2
  | [], _ => ⟨trivial, fun _ _ _ e => by simp [FoldedExtraction.closeNF] at e⟩
  | x :: xs, h => X.islandsR_tensorPay (h x List.mem_cons_self)
      (PayIslands.closeNF xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The owner recipe of a payload with admissible islands has admissible islands. -/
theorem islandsR_ownerRecipe {pay : NFPay K} (h : PayIslands closeL P pay) :
    Expr.IslandsR closeL P (X.ownerRecipe F pay) :=
  Expr.IslandsR.comp_of rfl ⟨X.islandsR_vexprE _, X.islandsR_vexprE _⟩ h.1

end ReplayTable.FoldedExtraction

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {closeL : ℕ → Bool}
  {P : SymPlGH.Record.Direct.Expr → Prop}

/-- The second part of a factor split keeps the islands admissible. -/
theorem islandsR_factorSplit {e : SymPlGH.Record.Direct.Expr} (h : Expr.IslandsR closeL P e) :
    Expr.IslandsR closeL P (factorSplit e).2 := by
  cases e with
  | coupon l x y => trivial
  | identity w => exact h
  | cup w => exact h
  | cap w => exact h
  | comp f g => exact h
  | tensor f g => exact h

/-- **A node of a disk starts the fusion with the property at its islands**: a coupon not of a closure label and a
vacuum have no island, an owner keeps the islands of its map, its first arm a juxtaposition. -/
theorem payIslands_initPay {F : FuseAddrs} {pa : ℕ × Bool → ℕ} {rowAddr : ℕ → ℕ} {v : MacroVertex} {i : ℕ}
    (hcoup : ∀ l, v.1 = .inl l → l ∉ T.vacua true → l ∉ T.vacua false → closeL l = false)
    (hrec : ∀ recipe, v.1 = .inr recipe → Expr.IslandsR closeL P recipe ∧
      ∀ l s t, recipe = .coupon l s t → closeL l = false) :
    PayIslands closeL P (initPay T F pa rowAddr i v) := by
  obtain ⟨kind, ports⟩ := v
  cases kind with
  | inl l =>
    by_cases ht : l ∈ T.vacua true
    · have e : initPay T F pa rowAddr i (.inl l, ports) =
          ⟨.identity (pa (ports.headD (0,false))), some l, none, 1⟩ := by
        simp [initPay, ht]
      rw [e]
      exact ⟨trivial, fun _ _ _ e => by cases e⟩
    · by_cases hf : l ∈ T.vacua false
      · have e : initPay T F pa rowAddr i (.inl l, ports) =
            ⟨.identity (pa (ports.headD (0,false))), none, some l, 1⟩ := by
          simp [initPay, ht, hf]
        rw [e]
        exact ⟨trivial, fun _ _ _ e => by cases e⟩
      · have e : initPay T F pa rowAddr i (.inl l, ports) = ⟨.coupon l F.e₀ (rowAddr i), none, none, 1⟩ := by
          simp [initPay, ht, hf]
        rw [e]
        refine ⟨trivial, fun l' _ _ e' => ?_⟩
        cases e'
        exact hcoup l rfl ht hf
  | inr r =>
    obtain ⟨hI, hH⟩ := hrec r rfl
    cases r with
    | comp f J₀ =>
      cases f with
      | tensor vb va =>
        refine ⟨Expr.IslandsR.comp_of rfl ⟨islandsR_factorSplit hI.2.1.1, islandsR_factorSplit hI.2.1.2⟩ hI.2.2,
          fun _ _ _ e => by cases e⟩
      | coupon l s t => exact ⟨hI, fun _ _ _ e => by cases e⟩
      | identity _ => exact ⟨hI, fun _ _ _ e => by cases e⟩
      | cup _ => exact ⟨hI, fun _ _ _ e => by cases e⟩
      | cap _ => exact ⟨hI, fun _ _ _ e => by cases e⟩
      | comp _ _ => exact ⟨hI, fun _ _ _ e => by cases e⟩
    | coupon l s t => exact ⟨hI, hH⟩
    | identity _ => exact ⟨hI, hH⟩
    | cup _ => exact ⟨hI, hH⟩
    | cap _ => exact ⟨hI, hH⟩
    | tensor _ _ => exact ⟨hI, hH⟩

variable (T) in
/-- **The fused owner of a disk has the property at its islands** (Lemmas 14.23 and 14.37) when the owners of its disk
have it and are no closure coupons, and its coupon nodes are none: the fusion keeps the maps of the nodes whole and
writes no closure coupon. -/
theorem fusedOwner_islandsR (X : T.FoldedExtraction) (m : Macro) (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool))
    (hcoup : ∀ v ∈ O, ∀ l, v.1 = .inl l → l ∉ T.vacua true → l ∉ T.vacua false → closeL l = false)
    (hrec : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe → Expr.IslandsR closeL P recipe ∧
      ∀ l s t, recipe = .coupon l s t → closeL l = false) :
    Expr.IslandsR closeL P (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2) := by
  have start : ∀ x ∈ X.fuseStart m O IO Bd, PayIslands closeL P x.2 := by
    intro x hx
    obtain ⟨n, hn', rfl⟩ := List.mem_mapIdx.mp hx
    have hvO : O[n] ∈ O := List.getElem_mem hn'
    exact payIslands_initPay (hcoup _ hvO) (hrec _ hvO)
  have closed := PayIslands.closeNF X (F := X.fuseF m O IO Bd) (ws := m.1 ++ X.fuseMoreOf m O IO Bd) _
    (PayIslands.eliminateNF X (F := X.fuseF m O IO Bd) (ws := m.1 ++ X.fuseMoreOf m O IO Bd)
      (pa := X.fusePA m O IO Bd) IO.length _ start)
  exact X.islandsR_ownerRecipe (PayIslands.rotKNF X (F := X.fuseF m O IO Bd) (ws := m.1 ++ X.fuseMoreOf m O IO Bd)
    (pa := X.fusePA m O IO Bd) _ _ closed)

end ReplayTable.FoldedExtraction

/-! ## The shapes -/

section Shapes

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {listOne decoder : ℕ → Bool}
  {closeL localL stripL leafL : ℕ → Bool}

/-- An owner recipe with a shape of the route that is a coupon is an occurrence, no closure coupon. -/
theorem RouteRecipeShape.head_coupon (F : IslandLabelFacts T closeL localL stripL leafL listOne) :
    ∀ {r : SymPlGH.Record.Direct.Expr}, RouteRecipeShape T X listOne decoder r →
      ∀ l s t, r = .coupon l s t → closeL l = false := by
  intro r h l s t e
  cases h with
  | occTree hs =>
    subst e
    exact F.of_listOne hs.1
  | island => cases e
  | junction => cases e
  | unglueLast => cases e
  | unglueFirst => cases e
  | fused => simp [ReplayTable.FoldedExtraction.ownerRecipe] at e

/-- **Every owner recipe with a shape of the route has, at each of its islands, an island core whose decoders are
decoders of a shore at its coupons** (Lemmas 14.22, 14.23 and 14.37). -/
theorem RouteRecipeShape.islandsR (F : IslandLabelFacts T closeL localL stripL leafL listOne) :
    ∀ {r : SymPlGH.Record.Direct.Expr}, RouteRecipeShape T X listOne decoder r →
      Expr.IslandsR closeL (ShapeIsland T closeL localL stripL leafL) r := by
  intro r h
  induction h with
  | occTree hs => exact Expr.islandsR_of_noCloseCoupon (noCloseCoupon_of_occTree F hs)
  | island s e ω src tgt ta ea ws ad N chartL gs hω hgs hne hch =>
    exact islandsR_islandOwner F s hω hgs hne hch
  | junction e₀ w => exact Expr.islandsR_of_noCloseCoupon ⟨⟨trivial, trivial⟩, trivial⟩
  | unglueLast _ hκ ih =>
    exact Expr.IslandsR.comp_of rfl ⟨ih.2.1.1, trivial⟩
      ⟨ih.2.2, Expr.islandsR_of_noCloseCoupon (noCloseCoupon_cupSnake (F.old _ hκ))⟩
  | unglueFirst _ hκ ih =>
    exact Expr.IslandsR.comp_of rfl ⟨trivial, ih.2.1.2⟩
      ⟨Expr.islandsR_of_noCloseCoupon (noCloseCoupon_cupSnake (F.old _ hκ)), ih.2.2⟩
  | fused m O IO Bd hcoup hsh _ _ _ ih =>
    exact ReplayTable.FoldedExtraction.fusedOwner_islandsR T X m O IO Bd
      (fun v hv l hl _ _ => F.of_listOne (hcoup v hv l hl))
      fun v hv r hr => ⟨ih v hv r hr, RouteRecipeShape.head_coupon F (hsh v hv r hr)⟩

/-- **The owner recipes with shapes of the route have island cores for every decoder test admitting their decoders**
(Lemma 14.37): at each island of the recipe, the enlarged form holds with the decoder test `decOK` when every
decoder of a shore at a coupon of the recipe is admitted. -/
theorem RouteRecipeShape.islandsR_dec (F : IslandLabelFacts T closeL localL stripL leafL listOne)
    {decOK : ℕ → ℕ → ℕ → Prop} {r : SymPlGH.Record.Direct.Expr} (h : RouteRecipeShape T X listOne decoder r)
    (hdec : ∀ c ∈ recipeTriples r, c.1 ∈ T.decoders false ++ T.decoders true → decOK c.1 c.2.1 c.2.2) :
    Expr.IslandsR closeL (IslandCoreR closeL localL stripL leafL decOK) r :=
  Expr.islandsR_mono (RouteRecipeShape.islandsR F h) fun _ he hP =>
    islandCoreR_mono_dec (fun d s t hd => hdec (d, s, t) (he _ hd.1) hd.2) hP

end Shapes

end SymPlGH.Record.Direct
