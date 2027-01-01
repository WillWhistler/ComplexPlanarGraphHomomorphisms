module

public import SymPlGH.Paper.Section14RecordKitEntrance
public import SymPlGH.Paper.Section14RecordKitPlane
public import SymPlGH.Paper.WireSystemRouteRealisableForm
public import SymPlGH.Even.Direct.IslandRanges
public import SymPlGH.Even.Direct.Route.RouteActual
public import SymPlGH.Even.Direct.Compile.CompileRecipes
public import SymPlGH.Decision.Even.Open.SeedState
public import SymPlGH.Decision.Even.Open.SeedCoords

/-!
# The boxes of the entrance are boxes of the kit (Lemma 14.21)

The diagram of an instance (Lemma 14.21) carries the boxes of the entrance at the kit of the matrix of the datum
(`routeEntKit`, `routeVCoupon`). This file proves the facts of the kit on them that the open state of the diagram
reads:

* every old coupon of the table of the route is realisable at its type (`realisable_oldCoupon`), and so is every
  recipe of old coupons at their types (`realisable_recipe`);
* the boxes `J_j` of the class wires, `B_f` of the vertex states and the box of an edge are boxes of the kit
  (`routeEntKit_jn_plane`, `routeVCoupon_plane`, `routeEntKit_edge_plane`);
* the readout of `B_f` is a listed readout of its side (`routeVCoupon_dec`), and the grades of the chain of a vertex
  of half-degree `m` whose box has the grade `m mod N` are the grades of its corners (`routeVCoupon_chainGrades`).

Lemma 14.21, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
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

/-! ## The dimensions of the wire types -/

/-- **Every wire type of the kit has a positive dimension**: its string is of old letters, each of positive
dimension. -/
theorem kit_dim_pos (B : KitBlocks X) (c : ℕ) : 0 < (kit B).dim c := by
  show 0 < (dimsOf (routeLetters X).dim (B.wl c)).prod
  refine List.prod_pos fun a ha => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact (routeLetters X).dim_pos x.1 (B.old c x hx)

/-- **The listed letters of the kit have positive dimensions.** -/
theorem kit_letters_dim_pos (B : KitBlocks X) : ∀ x ∈ B.letters, 0 < (kit B).dim x := fun x _ => kit_dim_pos B x

/-! ## Recipes of old coupons are realisable -/

/-- On an old label the coupon of the alphabet is the old coupon. -/
theorem alphabet_coupon_old {l : ℕ} (hl : l ∈ (𝕋).oldLabels) : (𝕋).alphabet.coupon l = (𝕋).old.coupon l := by
  have h₁ : l ≠ (𝕋).strip false := fun e => (𝕋).strip_not_old false (e ▸ hl)
  have h₂ : l ≠ (𝕋).strip true := fun e => (𝕋).strip_not_old true (e ▸ hl)
  have h₃ : l ≠ (𝕋).L.copy := fun e => (𝕋).physicalLabels.1 (e ▸ hl)
  have h₄ : l ≠ (𝕋).L.cornerP := fun e => (𝕋).physicalLabels.2.1 (e ▸ hl)
  have h₅ : l ≠ (𝕋).L.cornerQ := fun e => (𝕋).physicalLabels.2.2 (e ▸ hl)
  rw [(𝕋).alphabet_coupon_physical h₁ h₂]
  funext U V o i
  simp [physicalAlphabet, h₃, h₄, h₅]

/-- **An old coupon of the table of the route is realisable at its type**: placed on the ranges at the coordinates of
the table with its strands. -/
theorem realisable_oldCoupon {l : ℕ} (hl : l ∈ (𝕋).oldLabels) :
    RouteRailPlaced X ((routeTableInputs X).couponType l).1 ((routeTableInputs X).couponType l).2
      ((𝕋).alphabet.coupon l ((routeTableInputs X).couponType l).1 ((routeTableInputs X).couponType l).2) := by
  obtain ⟨G, σ, hσ, hG⟩ := (routeActualFor X (routeTyping X)).coupons l hl
  obtain ⟨hU, hV⟩ := (routeActualFor X (routeTyping X)).typeLetters l hl
  have rc := (routeTableInputs X).replayTable_railCoords (route_fd X) (routeTyping X)
  have proj : ∀ W : Word, (∀ a ∈ W, a.1 ∈ (𝕋).oldLetters) →
      RouteWirePlaced X W W (fun o i => if o = i then 1 else 0) := fun W hW =>
    RangeMap.projector rc.empty (fun x hx => (routeActualLetter hx).currentLength)
      (fun x hx => (routeActualLetter hx).projection) W hW
  have P := (RangeMap.ofCompress G (proj _ hU) (proj _ hV)).smul hσ
  refine (rangeMap_tableRail_iff hU hV _).mpr (P.congr_valid fun o i vo vi => ?_)
  rw [alphabet_coupon_old hl]
  exact (hG o i ((𝕋).valid_alphabet_of_old hV vo) ((𝕋).valid_alphabet_of_old hU vi)).symm

/-- The coupons of a recipe satisfy a property when every coupon triple of it does. -/
theorem couponsAll_of_triples {ws : WordProgram} {p : ℕ → Word → Word → Prop} :
    ∀ r : Expr, (∀ c ∈ recipeTriples r, p c.1 (ws.word c.2.1) (ws.word c.2.2)) → r.CouponsAll ws p
  | .coupon l s t, h => h (l, s, t) (by simp [recipeTriples])
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .comp f g, h => ⟨couponsAll_of_triples f fun c hc => h c (by simp [recipeTriples, hc]),
      couponsAll_of_triples g fun c hc => h c (by simp [recipeTriples, hc])⟩
  | .tensor f g, h => ⟨couponsAll_of_triples f fun c hc => h c (by simp [recipeTriples, hc]),
      couponsAll_of_triples g fun c hc => h c (by simp [recipeTriples, hc])⟩

/-- **A recipe of old coupons at their types is realisable**: a typed recipe from the empty word to `W`, whose words
are of old letters and whose coupons are old at their types, is a realisable vector on `W`. -/
theorem realisable_recipe (ws : WordProgram) (r : Expr) (W : Word) (hty : RecipeTyped ws r W)
    (hold : ∀ w ∈ r.addresses, ∀ a ∈ ws.word w, a.1 ∈ (𝕋).oldLetters)
    (hcp : ∀ c ∈ recipeTriples r, c.1 ∈ (𝕋).oldLabels ∧
      (ws.word c.2.1, ws.word c.2.2) = (routeTableInputs X).couponType c.1) :
    IsRealisable X W (fun o => r.eval (𝕋).alphabet ws o []) := by
  have rc := routeRailCoords X
  have onL : r.OnRangeLetters ws (railLetters X) :=
    Expr.onRangeLetters_of_addresses r fun w hw a ha => List.mem_append_left _ (hold w hw a ha)
  have cps : r.CouponsAll ws (fun l U V => RouteRailPlaced X U V ((𝕋).alphabet.coupon l U V)) := by
    refine couponsAll_of_triples r fun c hc => ?_
    obtain ⟨hl, ht⟩ := hcp c hc
    have e₁ : ws.word c.2.1 = ((routeTableInputs X).couponType c.1).1 := congrArg Prod.fst ht
    have e₂ : ws.word c.2.2 = ((routeTableInputs X).couponType c.1).2 := congrArg Prod.snd ht
    rw [e₁, e₂]
    exact realisable_oldCoupon hl
  have RM := Expr.rangeMap (𝕋).alphabet ws rc.empty rc.currentLength rc.projection rc.iso r hty.1 onL cps
  rw [hty.2.1, hty.2.2] at RM
  refine Or.inl (RM.congr_valid fun o i _ vi => ?_)
  cases vi
  rfl

/-! ## The boxes of the entrance are boxes of the kit -/

/-- The fixed words of the entrance at the addresses of a recipe within them are words of old letters. -/
theorem fixedWords_old {r : Expr} (hr : r.Within (routeEnt X).fixedWords.length) :
    ∀ w ∈ r.addresses, ∀ a ∈ (routeEnt X).fixedWords.word w, a.1 ∈ (𝕋).oldLetters :=
  fun w hw => (routeEnt X).fixedOld w (addresses_lt _ r hr w hw)

/-- The coupon triples of the fixed recipes are old at their types. -/
theorem oldTriple {r : Expr}
    (h : ∀ c ∈ recipeTriples r, (routeTableInputs X).OldTripleAt (routeEnt X).fixedWords c) :
    ∀ c ∈ recipeTriples r, c.1 ∈ (𝕋).oldLabels ∧
      ((routeEnt X).fixedWords.word c.2.1, (routeEnt X).fixedWords.word c.2.2) =
        (routeTableInputs X).couponType c.1 :=
  fun c hc => h c hc

/-- The expansion of one wire type of the kit, in its own orientation. -/
theorem kitExpandW_own (c : ℕ) : expandW (routeBlocks X).wl [(c, false)] = routeWl X c := by
  simp [expandW, wholeWord, routeBlocks]

/-- The expansion of one wire type of the kit, in the dual orientation. -/
theorem kitExpandW_dual (c : ℕ) : expandW (routeBlocks X).wl [(c, true)] = WordNode.dualWord (routeWl X c) := by
  simp [expandW, wholeWord, routeBlocks]

theorem dualWord_own (c : ℕ) : WordNode.dualWord [(c, false)] = [(c, true)] := by
  simp [WordNode.dualWord]

/-- An index of a word of one letter. -/
theorem valid_one {dim : ℕ → ℕ} {x : Letter} {y : List ℕ} (h : Valid dim [x] y) : y = [y.headD 0] := by
  obtain ⟨y₀, rfl, -⟩ := valid_single h
  rfl

theorem valid_two {dim : ℕ → ℕ} {x x' : Letter} {y : List ℕ} (h : Valid dim [x, x'] y) :
    y = [y.headD 0, (y.drop 1).headD 0] := by
  cases h with
  | cons _ h' => cases h' with
    | cons _ h'' => cases h''; rfl

theorem valid_three {dim : ℕ → ℕ} {x x' x'' : Letter} {y : List ℕ} (h : Valid dim [x, x', x''] y) :
    y = [y.headD 0, (y.drop 1).headD 0, (y.drop 2).headD 0] := by
  cases h with
  | cons _ h' => cases h' with
    | cons _ h'' => cases h'' with
      | cons _ h''' => cases h'''; rfl

variable (X)

/-- **The boxes `J_j` of the class wires are boxes of the kit** (Lemma 14.21, (E2)). -/
theorem routeEntKit_jn_plane (s : Bool) (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ (routeEntKit X).N) :
    (plane (routeBlocks X)).mem ((routeEntKit X).str s j ++ (WordNode.dualWord ((routeEntKit X).str s 1) ++
      WordNode.dualWord ((routeEntKit X).str s (predGrade (routeEntKit X).N j)))) ((routeEntKit X).jn s j) := by
  have hN : 0 < (routeEnt X).N := (routeEnt X).N_pos
  have hj : j ≤ (routeEnt X).N := h₂
  have hp : 1 ≤ predGrade (routeEnt X).N j ∧ predGrade (routeEnt X).N j ≤ (routeEnt X).N :=
    ⟨predGrade_pos _ _ hN h₁, predGrade_le _ _ hj⟩
  have ty := (routeEnt_spec X).2.2.2.1.jn s j h₁ hj
  have re := realisable_recipe (X := X) _ _ _ ty (fixedWords_old ((routeEnt X).jnWithin s j))
    (oldTriple ((routeEnt_spec X).2.2.2.2.2.1.jn s j h₁ hj))
  refine ⟨1, _, ⟨fun o => ((routeEnt X).jn s j).eval (𝕋).alphabet (routeEnt X).fixedWords o [], ?_,
    fun A vA => ?_⟩, fun _ _ => (one_mul _).symm⟩
  · refine planeMem_cast (B := routeBlocks X) re ?_
    show _ = expandW (routeBlocks X).wl ([(strBlock s j, false)] ++ (WordNode.dualWord [(strBlock s 1, false)] ++
      WordNode.dualWord [(strBlock s (predGrade (routeEnt X).N j), false)]))
    rw [dualWord_own, dualWord_own, expandW_append, expandW_append, kitExpandW_own, kitExpandW_dual, kitExpandW_dual,
      routeWl_str h₁ hj, routeWl_str le_rfl (routeEnt X).N_pos, routeWl_str hp.1 hp.2]
  · have e : (routeEntKit X).str s j ++ (WordNode.dualWord ((routeEntKit X).str s 1) ++
        WordNode.dualWord ((routeEntKit X).str s (predGrade (routeEntKit X).N j))) =
        [(strBlock s j, false), (strBlock s 1, true), (strBlock s (predGrade (routeEnt X).N j), true)] := by
      simp [routeEntKit, WordNode.dualWord]
    rw [e] at vA ⊢
    rw [valid_three vA]
    simp only [routeEntKit, expandI, wholeIdx, routeBlocks, Bool.false_eq_true, ↓reduceIte,
      routeWl_str h₁ hj, routeWl_str le_rfl (routeEnt X).N_pos, routeWl_str hp.1 hp.2, List.headD_cons,
      List.drop_succ_cons, List.drop_zero, List.append_nil]

/-- **The box of an edge is a box of the kit** (Lemma 14.21, (E4)). -/
theorem routeEntKit_edge_plane :
    (plane (routeBlocks X)).mem ((routeEntKit X).str true 1 ++ (routeEntKit X).str false 1) (routeEntKit X).edge := by
  have ty := (routeEnt_spec X).2.2.2.1.edge
  have re := realisable_recipe (X := X) _ _ _ ty (fixedWords_old (routeEnt X).edgeWithin)
    (oldTriple (routeEnt_spec X).2.2.2.2.2.1.edge)
  refine ⟨1, _, ⟨fun o => (routeEnt X).edge.eval (𝕋).alphabet (routeEnt X).fixedWords o [], ?_,
    fun A vA => ?_⟩, fun _ _ => (one_mul _).symm⟩
  · refine planeMem_cast (B := routeBlocks X) re ?_
    show _ = expandW (routeBlocks X).wl ([(strBlock true 1, false)] ++ [(strBlock false 1, false)])
    rw [expandW_append, kitExpandW_own, kitExpandW_own, routeWl_str le_rfl (routeEnt X).N_pos,
      routeWl_str le_rfl (routeEnt X).N_pos]
  · have e : (routeEntKit X).str true 1 ++ (routeEntKit X).str false 1 =
        [(strBlock true 1, false), (strBlock false 1, false)] := rfl
    rw [e] at vA ⊢
    rw [valid_two vA]
    simp only [routeEntKit, expandI, wholeIdx, routeBlocks, Bool.false_eq_true, ↓reduceIte,
      routeWl_str le_rfl (routeEnt X).N_pos, List.headD_cons, List.drop_succ_cons, List.drop_zero, List.append_nil]

/-- **The box `B_f` of a vertex state is a box of the kit** (Lemma 14.21, (E3)), on the dual of the class wire of its
grade followed by the dual of the wire type of its readout. -/
theorem routeVCoupon_plane (s : Bool) {n : ℕ} (hn : n < (routeEnt X).fieldCount s) :
    (plane (routeBlocks X)).mem (WordNode.dualWord ((routeEntKit X).str s (routeVCoupon X s n).grade) ++
      (kit (routeBlocks X)).decWord s (routeVCoupon X s n).dec) (routeVCoupon X s n).B := by
  have g₁ := (routeEnt X).grade_pos s n
  have g₂ := (routeEnt X).grade_le s n
  have hb : (routeBlocks X).block s (2 * n) = zBlock s n := by
    show (if 2 * n % 2 = 0 then _ else _) = _
    rw [if_pos (by omega), show 2 * n / 2 = n by omega]
  have ty := (routeEnt_spec X).2.2.2.1.vnode s n hn
  have re := realisable_recipe (X := X) _ _ _ ty (fixedWords_old ((routeEnt X).vnodeWithin s n))
    (oldTriple ((routeEnt_spec X).2.2.2.2.2.1.vnode s n hn))
  have e : WordNode.dualWord ((routeEntKit X).str s (routeVCoupon X s n).grade) ++
      (kit (routeBlocks X)).decWord s (routeVCoupon X s n).dec =
      [(strBlock s ((routeEnt X).grade s n), true), (zBlock s n, true)] := by
    show WordNode.dualWord [(strBlock s ((routeEnt X).grade s n), false)] ++ [((routeBlocks X).block s (2 * n), true)] = _
    rw [hb, dualWord_own]
    rfl
  refine ⟨1, _, ⟨fun o => ((routeEnt X).vnode s n).eval (𝕋).alphabet (routeEnt X).fixedWords o [], ?_,
    fun A vA => ?_⟩, fun _ _ => (one_mul _).symm⟩
  · refine planeMem_cast (B := routeBlocks X) re ?_
    rw [e, show [(strBlock s ((routeEnt X).grade s n), true), (zBlock s n, true)] =
      [(strBlock s ((routeEnt X).grade s n), true)] ++ [(zBlock s n, true)] from rfl,
      expandW_append, kitExpandW_dual, kitExpandW_dual, routeWl_str g₁ g₂, routeWl_z hn]
  · rw [e] at vA ⊢
    rw [valid_two vA]
    simp only [routeVCoupon, expandI, wholeIdx, routeBlocks, ↓reduceIte, routeWl_str g₁ g₂, routeWl_z hn,
      List.headD_cons, List.drop_succ_cons, List.drop_zero, List.append_nil]

/-- **The readout of the box `B_f` is a listed readout of its side.** -/
theorem routeVCoupon_dec (s : Bool) {n : ℕ} (hn : n < (routeEnt X).fieldCount s) :
    (routeVCoupon X s n).dec ∈ (routeBlocks X).decs s :=
  List.mem_append_left _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)

/-! ## The grades of the chains -/

/-- **The grades of the chain of a vertex** (Lemma 14.21): at a vertex of half-degree `m` whose box `B_f` has the
grade `m mod N`, the grade of the corner `i` is `i mod N`. -/
theorem routeVCoupon_chainGrades {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) (vcp : V → VCoupon) (v : V)
    (hg : (vcp v).grade = gradeOf (routeEntKit X).N (SM.half v)) :
    ChainGrades (routeEntKit X).N (SM.gr (routeEntKit X) vcp v) (SM.half v) := by
  have h := chainGrades_gradeOf (routeEnt X).N_pos (SM.half_pos v)
  have e : SM.gr (routeEntKit X) vcp v = fun i => (predGrade (routeEnt X).N)^[SM.half v - i]
      (gradeOf (routeEnt X).N (SM.half v)) := by
    funext i
    simp only [SeedMap.gr, hg]
    rfl
  rw [e]
  exact h

/-- **The vertex state of a vertex** (Lemma 14.21, (E3)): for the marks of a vertex at a legal half-degree `m`, a vertex
state of its side of the grade `m mod N` whose field is the product of the marked weights up to a nonzero scalar. -/
def routeState (s : Bool) (marks : List ℕ) (m : ℕ) (h : framedLegal D s marks m) : ℕ :=
  Classical.choose (routeVCoupon_weight (X := X) h)

theorem routeState_spec (s : Bool) (marks : List ℕ) (m : ℕ) (h : framedLegal D s marks m) :
    routeState X s marks m h < (routeEnt X).fieldCount s ∧
      (routeVCoupon X s (routeState X s marks m h)).grade = gradeOf (routeEnt X).N m ∧
      ∃ lam : ℂ, lam ≠ 0 ∧ ∀ a, a < q →
        D.presentation.field.complexEmbedding ((marks.map fun k => ((framedFieldsOf D s).getD k fun _ => 0) a).prod) =
          lam * (routeVCoupon X s (routeState X s marks m h)).field a :=
  Classical.choose_spec (routeVCoupon_weight (X := X) h)

/-- **The facts of the kit at the vertex coupons of a seed map** whose vertex states are chosen at legal half-degrees
(the hypotheses of the invariant of the seed): every readout is listed at its side, every box `B_f` is a box of the
kit, and the grades of the chains are those of the corners. -/
theorem routeSeed_facts {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) (marks : V → List ℕ)
    (h : ∀ v, framedLegal D (SM.shore v) (marks v) (SM.half v)) :
    (∀ v, (routeVCoupon X (SM.shore v) (routeState X (SM.shore v) (marks v) (SM.half v) (h v))).dec ∈
        (routeBlocks X).decs (SM.shore v)) ∧
      (∀ v, (plane (routeBlocks X)).mem (WordNode.dualWord ((routeEntKit X).str (SM.shore v)
          (routeVCoupon X (SM.shore v) (routeState X (SM.shore v) (marks v) (SM.half v) (h v))).grade) ++
        (kit (routeBlocks X)).decWord (SM.shore v)
          (routeVCoupon X (SM.shore v) (routeState X (SM.shore v) (marks v) (SM.half v) (h v))).dec)
        (routeVCoupon X (SM.shore v) (routeState X (SM.shore v) (marks v) (SM.half v) (h v))).B) ∧
      ∀ v, ChainGrades (routeEntKit X).N
        (SM.gr (routeEntKit X) (fun v => routeVCoupon X (SM.shore v) (routeState X (SM.shore v) (marks v)
          (SM.half v) (h v))) v) (SM.half v) :=
  ⟨fun v => routeVCoupon_dec X _ (routeState_spec X _ _ _ (h v)).1,
    fun v => routeVCoupon_plane X _ (routeState_spec X _ _ _ (h v)).1,
    fun v => routeVCoupon_chainGrades X SM _ v (routeState_spec X _ _ _ (h v)).2.1⟩

end Route

end SymPlGH.Paper.Section14RecordKit
