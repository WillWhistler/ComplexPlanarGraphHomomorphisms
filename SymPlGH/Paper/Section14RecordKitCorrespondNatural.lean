module

public import SymPlGH.Paper.Section14RecordKitCorrespondEntrance
public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue
public import SymPlGH.Paper.Section14RecordKitWhite
public import SymPlGH.Paper.WireSystemRouteBoxJuxtaposition
public import SymPlGH.Even.Direct.Route.RouteTypingAt
public import SymPlGH.Even.Direct.Route.RouteMoveTable
public import SymPlGH.Even.Direct.ExprNaturality
public import SymPlGH.Even.Direct.JunctionNatural

/-!
# The maps of the entrance are maps of the system at the kit (Lemma 14.21)

A map between strings of wires of the table that commutes with the passages of both colours is, read on the wire
types of the kit, natural for the passages of the kit (`kit_natural_of_table`); so is the cup of a string of listed
wire types (`kit_cup_natural`). Every box of the entrance (`J_j`, `B_f` and the box of an edge) is in the owner normal
form `J(β_B ⊗ β_A)`: read on the wire types of the kit, it is the map `J`, natural for both passages, applied to the
base vectors of at most one bank wire type of each side (`routeEnt_kitForm`, and `routeEntKit_jn_form`,
`routeVCoupon_form`, `routeEntKit_edge_form` for the three boxes).

Lemma 14.21, proof of Lemma 14.23 (the base-vector forms of the entrance).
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

/-! ## Naturality at the kit -/

/-- **A map of the table natural for a passage is natural at the kit**: read on the wire types through the expansion
of the indices and in `ℂ`. -/
theorem kit_natural_of_table (B : KitBlocks X) (s : Bool) {U V : Word} {J : List ℕ → List ℕ → (routeLetters X).K.K}
    (hJ : IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s) (expandW B.wl U) (expandW B.wl V) J) :
    IsNaturalMap (kit B).dim (kit B).q ((kit B).pass s) U V (fun y x => (routeLetters X).K.complexEmbedding
      (J (expandI (routeLetters X).dim B.wl V y) (expandI (routeLetters X).dim B.wl U x))) :=
  isNaturalMap_whole (dimE := (routeLetters X).dim) (wl := B.wl) (n := q) (tableBlocksC (routeLetters X) s)
    (fun c x hx j i u v => mate_C (routeLetters X) s x (B.old c x hx) j i u v) U V _
    (isNaturalMap_map (routeLetters X).K.complexEmbedding hJ)

/-- **The cup of a string of listed wire types is natural at the kit** for both passages. -/
theorem kit_cup_natural (B : KitBlocks X) (s : Bool) {W : Word} (hW : ∀ a ∈ W, a.1 ∈ B.letters) :
    IsNaturalMap (kit B).dim (kit B).q ((kit B).pass s) [] (W ++ WordNode.dualWord W)
      (fun o i => if i = [] ∧ o.drop W.length = (o.take W.length).reverse then (1 : ℂ) else 0) := by
  apply isNaturalMap_ofState
  intro i j hi hj y' vy
  have h := (kit_magic B s).cup_natural W hW (fun x _ j i a b => kit_mate B s x j i a b) i j hi hj y' vy
  simp only [true_and]
  rw [h]
  by_cases e : j = i <;> simp [e]

/-! ## The vacuum factors of the entrance -/

/-- The type of the vacuum of a bank: the dual of its current. -/
theorem couponType_vac {s : Bool} {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) :
    (routeTableInputs X).couponType ω = (([] : Word), [((routeExtraction X).vacLetter ω, true)]) := by
  obtain ⟨M, rfl⟩ := EvenTableInputs.exists_vacuum_of_mem_vacua (route_fd X) (routeTyping X) hω
  rw [(routeTableInputs X).couponType_vacuum s M, routeExtraction_vacLetter X s M]

/-- The string of the base vectors of an optional bank wire type. -/
def optWord (o : Option ℕ) : Word := o.toList.map fun b => (b, false)

theorem optWord_eq (o : Option ℕ) : optWord o = (o.map fun b => (b, false)).toList := by
  cases o <;> rfl

/-- **A vacuum factor of the entrance read at the kit**: the empty string, or the base vector of the bank wire type of
its vacuum. -/
theorem vacFactor_kit (ws : WordProgram) (s : Bool) (e : Expr) (he : (𝕋).VacuumFactor ws s e)
    (ht : ∀ c ∈ recipeTriples e, (routeTableInputs X).OldTripleAt ws c) :
    ∃ o : Option ℕ, (∀ b ∈ o, b ∈ (routeBanks X).banks s) ∧ e.src ws = [] ∧
      e.tgt ws = expandW (routeBlocks X).wl (optWord o) ∧
      ∀ m, Valid (kit (routeBlocks X)).dim (optWord o) m →
        (routeLetters X).K.complexEmbedding (e.eval (𝕋).alphabet ws
          (expandI (routeLetters X).dim (routeBlocks X).wl (optWord o) m) []) =
          vacProd (routeBanks X).vac (optWord o) m := by
  rcases he with ⟨w, rfl, hw⟩ | ⟨l, hl, x, y, rfl⟩
  · refine ⟨none, fun b hb => absurd hb (by simp), hw, hw, fun m vm => ?_⟩
    cases vm
    simp [Expr.eval, optWord, expandI, vacProd]
  · have hT := ht (l, x, y) (by simp [recipeTriples])
    have hty : (ws.word x, ws.word y) = (([] : Word), [((routeExtraction X).vacLetter l, true)]) :=
      hT.2.trans (couponType_vac hl)
    have hx : ws.word x = [] := congrArg Prod.fst hty
    have hy : ws.word y = [((routeExtraction X).vacLetter l, true)] := congrArg Prod.snd hty
    have hb : bankBlock s l ∈ (routeBanks X).banks s := List.mem_map_of_mem hl
    have hv : (routeBanks X).vacOf (bankBlock s l) = l := (bankBlock_digits s l).2.1
    have hwl : (routeBlocks X).wl (bankBlock s l) = [((routeExtraction X).vacLetter l, true)] :=
      routeWl_bank hl
    refine ⟨some (bankBlock s l), fun b hb' => by cases hb'; exact hb, hx, ?_, fun m vm => ?_⟩
    · show ws.word y = expandW (routeBlocks X).wl [(bankBlock s l, false)]
      rw [kitExpandW_own, hy]
      exact (routeWl_bank hl).symm
    · obtain ⟨a, rfl, -⟩ := valid_single vm
      have hold : l ∈ (𝕋).oldLabels := (𝕋).vacuaOld s l hl
      show (routeLetters X).K.complexEmbedding ((𝕋).alphabet.coupon l (ws.word x) (ws.word y)
        (wholeIdx (routeLetters X).dim (routeBlocks X).wl (bankBlock s l, false) a ++ []) []) =
          (routeBanks X).vac (bankBlock s l, false) a * 1
      rw [mul_one, alphabet_coupon_old hold, hx, hy, List.append_nil]
      show _ = (routeLetters X).K.complexEmbedding ((𝕋).old.coupon ((routeBanks X).vacOf (bankBlock s l)) []
        ((routeBlocks X).wl (bankBlock s l)) (unflat (dimsOf (routeLetters X).dim ((routeBlocks X).wl (bankBlock s l))) a) [])
      rw [hv, hwl]
      simp only [wholeIdx, Bool.false_eq_true, ↓reduceIte, hwl]

theorem vacProd_append (vac : Letter → ℕ → ℂ) :
    ∀ (U W : Word) (m : List ℕ), m.length = U.length + W.length →
      vacProd vac (U ++ W) m = vacProd vac U (m.take U.length) * vacProd vac W (m.drop U.length)
  | [], W, m, _ => by simp [vacProd]
  | M :: U, W, [], h => by simp only [List.length_nil, List.length_cons] at h; omega
  | M :: U, W, a :: m, h => by
      simp only [List.cons_append, vacProd, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
      rw [vacProd_append vac U W m (by simp at h; omega), mul_assoc]

/-! ## The owner normal form at the kit -/

/-- **The completed map of an entrance box is a map of the system** (Lemma 14.13, Step 7): realisable, and natural
for the passages of both colours. -/
theorem entMap_system (ws : WordProgram) (r : Expr) (hn : (𝕋).OwnerNormalForm ws r) (hty : r.Typed ws)
    (hold : ∀ w ∈ r.addresses, ∀ a ∈ ws.word w, a.1 ∈ (𝕋).oldLetters)
    (ht : ∀ c ∈ recipeTriples r, (routeTableInputs X).OldTripleAt ws c) :
    IsSystemMap X ((Section14Record.entMap r).src ws) ((Section14Record.entMap r).tgt ws)
      ((Section14Record.entMap r).eval (𝕋).alphabet ws) := by
  obtain ⟨vb, va, J, rfl, -, -, hnat⟩ := hn
  have holdJ : ∀ w ∈ J.addresses, ∀ a ∈ ws.word w, a.1 ∈ (𝕋).oldLetters :=
    fun w hw => hold w (by simp [Expr.addresses, hw])
  have htJ : ∀ c ∈ recipeTriples J, (routeTableInputs X).OldTripleAt ws c :=
    fun c hc => ht c (by simp [recipeTriples, hc])
  have rc := routeRailCoords X
  have onL : J.OnRangeLetters ws (railLetters X) :=
    Expr.onRangeLetters_of_addresses J fun w hw a ha => List.mem_append_left _ (holdJ w hw a ha)
  have cps : J.CouponsAll ws (fun l U V => RouteRailPlaced X U V ((𝕋).alphabet.coupon l U V)) := by
    refine couponsAll_of_triples J fun c hc => ?_
    obtain ⟨hl, hty'⟩ := htJ c hc
    have e₁ : ws.word c.2.1 = ((routeTableInputs X).couponType c.1).1 := congrArg Prod.fst hty'
    have e₂ : ws.word c.2.2 = ((routeTableInputs X).couponType c.1).2 := congrArg Prod.snd hty'
    rw [e₁, e₂]
    exact realisable_oldCoupon hl
  have oldS : ∀ a ∈ J.src ws, a.1 ∈ (𝕋).oldLetters := fun a ha => by
    obtain ⟨w, hw, b, hb, e⟩ := (letters_recipe ws J).1 a ha
    exact e ▸ holdJ w hw b hb
  have oldT : ∀ a ∈ J.tgt ws, a.1 ∈ (𝕋).oldLetters := fun a ha => by
    obtain ⟨w, hw, b, hb, e⟩ := (letters_recipe ws J).2 a ha
    exact e ▸ holdJ w hw b hb
  exact ⟨Or.inl (Expr.rangeMap (𝕋).alphabet ws rc.empty rc.currentLength rc.projection rc.iso J hty.2.1 onL cps),
    fun s => isNaturalMap_old_of_alphabet oldS oldT (hnat s)⟩

/-- **An entrance box in the owner normal form, read at the kit** (Lemma 14.21): a typed recipe `J(β_B ⊗ β_A)` of old
coupons at their types on the expansion of a string `Y` of wire types. Its completed map `J` (`entMap`) goes from the
expansion of the string of the base vectors of at most one bank wire type of each side to that of `Y`, it is natural
for both passages at the kit, and the recipe is, on the indices of `Y`, the map applied to the base vectors. -/
theorem routeEnt_kitMap (ws : WordProgram) (r : Expr) (Y : Word) (hn : (𝕋).OwnerNormalForm ws r)
    (hty : RecipeTyped ws r (expandW (routeBlocks X).wl Y))
    (ht : ∀ c ∈ recipeTriples r, (routeTableInputs X).OldTripleAt ws c) :
    ∃ oR oL : Option ℕ, (∀ b ∈ oR, b ∈ (routeBanks X).banks true) ∧ (∀ b ∈ oL, b ∈ (routeBanks X).banks false) ∧
      (Section14Record.entMap r).src ws = expandW (routeBlocks X).wl (optWord oR ++ optWord oL) ∧
      (Section14Record.entMap r).tgt ws = expandW (routeBlocks X).wl Y ∧
      (∀ s, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass s)
        (optWord oR ++ optWord oL) Y (fun y x => (routeLetters X).K.complexEmbedding
          ((Section14Record.entMap r).eval (𝕋).alphabet ws (expandI (routeLetters X).dim (routeBlocks X).wl Y y)
            (expandI (routeLetters X).dim (routeBlocks X).wl (optWord oR ++ optWord oL) x)))) ∧
      ∀ y, Valid (kit (routeBlocks X)).dim Y y →
        (routeLetters X).K.complexEmbedding (r.eval (𝕋).alphabet ws
          (expandI (routeLetters X).dim (routeBlocks X).wl Y y) []) =
          sumOver (kit (routeBlocks X)).dim (optWord oR ++ optWord oL) (fun x =>
            (routeLetters X).K.complexEmbedding ((Section14Record.entMap r).eval (𝕋).alphabet ws
              (expandI (routeLetters X).dim (routeBlocks X).wl Y y)
              (expandI (routeLetters X).dim (routeBlocks X).wl (optWord oR ++ optWord oL) x)) *
              vacProd (routeBanks X).vac (optWord oR ++ optWord oL) x) := by
  obtain ⟨vb, va, J, rfl, hvb, hva, hnat⟩ := hn
  obtain ⟨⟨⟨-, -⟩, -, heq⟩, -, htgt⟩ := hty
  have htB : ∀ c ∈ recipeTriples vb, (routeTableInputs X).OldTripleAt ws c :=
    fun c hc => ht c (by simp [recipeTriples, hc])
  have htA : ∀ c ∈ recipeTriples va, (routeTableInputs X).OldTripleAt ws c :=
    fun c hc => ht c (by simp [recipeTriples, hc])
  obtain ⟨oR, hR, -, tR, vR⟩ := vacFactor_kit ws true vb hvb htB
  obtain ⟨oL, hL, -, tL, vL⟩ := vacFactor_kit ws false va hva htA
  have eW : expandW (routeBlocks X).wl (optWord oR ++ optWord oL) = J.src ws := by
    rw [← heq]
    show _ = vb.tgt ws ++ va.tgt ws
    rw [expandW_append, tR, tL]
  have eY : J.tgt ws = expandW (routeBlocks X).wl Y := htgt
  have oldW := expandW_old (routeBlocks X) (optWord oR ++ optWord oL)
  have oldY := expandW_old (routeBlocks X) Y
  refine ⟨oR, oL, hR, hL, eW.symm, eY, fun s => ?_, fun y vy => ?_⟩
  · have n₁ := hnat s
    rw [← eW, eY] at n₁
    exact kit_natural_of_table (routeBlocks X) s (isNaturalMap_old_of_alphabet oldW oldY n₁)
  · show (routeLetters X).K.complexEmbedding (if (Expr.tensor vb va).tgt ws = J.src ws then
      sumOver (𝕋).alphabet.dim ((Expr.tensor vb va).tgt ws)
      (fun m => J.eval (𝕋).alphabet ws _ m * (Expr.tensor vb va).eval (𝕋).alphabet ws m []) else 0) = _
    rw [if_pos heq, heq, ← eW, (𝕋).sumOver_old_dim _ oldW, map_sumOver]
    refine Eq.trans (sumOver_whole (dimE := (routeLetters X).dim) (wl := (routeBlocks X).wl)
      (optWord oR ++ optWord oL) _).symm ?_
    refine sumOver_congr _ _ fun x vx => ?_
    have lR : (expandI (routeLetters X).dim (routeBlocks X).wl (optWord oR) (x.take (optWord oR).length)).length =
        (vb.tgt ws).length := by
      rw [tR]; exact length_expandI_valid vx.take_append
    have e1 : expandI (routeLetters X).dim (routeBlocks X).wl (optWord oR ++ optWord oL) x =
        expandI (routeLetters X).dim (routeBlocks X).wl (optWord oR) (x.take (optWord oR).length) ++
          expandI (routeLetters X).dim (routeBlocks X).wl (optWord oL) (x.drop (optWord oR).length) :=
      expandI_append_valid vx
    have e2 : (Expr.tensor vb va).eval (𝕋).alphabet ws
        (expandI (routeLetters X).dim (routeBlocks X).wl (optWord oR ++ optWord oL) x) [] =
        vb.eval (𝕋).alphabet ws (expandI (routeLetters X).dim (routeBlocks X).wl (optWord oR)
            (x.take (optWord oR).length)) [] *
          va.eval (𝕋).alphabet ws (expandI (routeLetters X).dim (routeBlocks X).wl (optWord oL)
            (x.drop (optWord oR).length)) [] := by
      simp only [Expr.eval, e1, List.take_nil, List.drop_nil]
      rw [List.take_left' lR, List.drop_left' lR]
    rw [map_mul, e2, map_mul, vR _ vx.take_append, vL _ vx.drop_append,
      vacProd_append _ _ _ _ (by rw [← List.length_append]; exact (valid_length vx))]
    show _ = (routeLetters X).K.complexEmbedding (J.eval (𝕋).alphabet ws _ _) * _
    ring

/-- **An entrance box in the owner normal form at the kit, as a term** (`NFTerm`, the one-term old normal form). -/
theorem routeEnt_kitForm (ws : WordProgram) (r : Expr) (Y : Word) (hn : (𝕋).OwnerNormalForm ws r)
    (hty : RecipeTyped ws r (expandW (routeBlocks X).wl Y))
    (ht : ∀ c ∈ recipeTriples r, (routeTableInputs X).OldTripleAt ws c) :
    ∃ τ : NFTerm, (∀ M ∈ τ.B, (routeBanks X).bank true M) ∧ (∀ M ∈ τ.A, (routeBanks X).bank false M) ∧
      (∀ s, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass s)
        τ.word Y τ.J) ∧
      ∀ y, Valid (kit (routeBlocks X)).dim Y y →
        (routeLetters X).K.complexEmbedding (r.eval (𝕋).alphabet ws
          (expandI (routeLetters X).dim (routeBlocks X).wl Y y) []) =
          τ.state (kit (routeBlocks X)).dim (routeBanks X).vac y := by
  obtain ⟨oR, oL, hR, hL, -, -, hnat, hval⟩ := routeEnt_kitMap ws r Y hn hty ht
  have hτ : ∀ J : List ℕ → List ℕ → ℂ,
      NFTerm.word ⟨oR.map fun b => (b, false), oL.map fun b => (b, false), J⟩ = optWord oR ++ optWord oL := by
    intro J; simp [NFTerm.word, optWord_eq]
  refine ⟨⟨oR.map fun b => (b, false), oL.map fun b => (b, false), fun y x => (routeLetters X).K.complexEmbedding
      ((Section14Record.entMap r).eval (𝕋).alphabet ws (expandI (routeLetters X).dim (routeBlocks X).wl Y y)
        (expandI (routeLetters X).dim (routeBlocks X).wl (optWord oR ++ optWord oL) x))⟩, ?_, ?_,
    fun s => ?_, fun y vy => ?_⟩
  · intro M hM
    obtain ⟨b, hb, rfl⟩ := Option.mem_map.mp hM
    exact ⟨rfl, hR b hb⟩
  · intro M hM
    obtain ⟨b, hb, rfl⟩ := Option.mem_map.mp hM
    exact ⟨rfl, hL b hb⟩
  · rw [hτ]; exact hnat s
  · unfold NFTerm.state
    rw [hτ, hval y vy]

/-! ## The strings and the values of the three boxes at the kit -/

variable (X)

/-- The string of wire types of the box `J_j`: `W_{s,j} W_{s,1}^∨ W_{s,p(j)}^∨`, one wire type each. -/
def jnWord (s : Bool) (j : ℕ) : Word :=
  [(strBlock s j, false), (strBlock s 1, true), (strBlock s (predGrade (routeEnt X).N j), true)]

/-- The string of wire types of the box of an edge: `W_{R,1} W_{L,1}`. -/
def entEdgeWord : Word := [(strBlock true 1, false), (strBlock false 1, false)]

/-- The string of wire types of the box `B_f` of the vertex state `n` of the side `s`: `W_{s,g}^∨ Z_f^∨`. -/
def vboxWord (s : Bool) (n : ℕ) : Word := [(strBlock s ((routeEnt X).grade s n), true), (zBlock s n, true)]

theorem jnWord_eq (s : Bool) (j : ℕ) : (routeEntKit X).str s j ++ (WordNode.dualWord ((routeEntKit X).str s 1) ++
    WordNode.dualWord ((routeEntKit X).str s (predGrade (routeEntKit X).N j))) = jnWord X s j := by
  simp [jnWord, routeEntKit, WordNode.dualWord]

theorem edgeWord_eq : (routeEntKit X).str true 1 ++ (routeEntKit X).str false 1 = entEdgeWord := rfl

theorem vboxWord_eq (s : Bool) (n : ℕ) : WordNode.dualWord ((routeEntKit X).str s (routeVCoupon X s n).grade) ++
    (kit (routeBlocks X)).decWord s (routeVCoupon X s n).dec = vboxWord X s n := by
  have hb : (routeBlocks X).block s (2 * n) = zBlock s n := by
    show (if 2 * n % 2 = 0 then _ else _) = _
    rw [if_pos (by omega), show 2 * n / 2 = n by omega]
  show WordNode.dualWord [(strBlock s ((routeEnt X).grade s n), false)] ++ [((routeBlocks X).block s (2 * n), true)] = _
  rw [hb, dualWord_own]
  rfl

theorem expandW_jnWord (s : Bool) (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ (routeEnt X).N) :
    expandW (routeBlocks X).wl (jnWord X s j) = (routeEnt X).str s j ++ (WordNode.dualWord ((routeEnt X).str s 1) ++
      WordNode.dualWord ((routeEnt X).str s (predGrade (routeEnt X).N j))) := by
  have hN : 0 < (routeEnt X).N := (routeEnt X).N_pos
  have hp : 1 ≤ predGrade (routeEnt X).N j ∧ predGrade (routeEnt X).N j ≤ (routeEnt X).N :=
    ⟨predGrade_pos _ _ hN h₁, predGrade_le _ _ h₂⟩
  show expandW (routeBlocks X).wl ([(strBlock s j, false)] ++ ([(strBlock s 1, true)] ++
    [(strBlock s (predGrade (routeEnt X).N j), true)])) = _
  rw [expandW_append, expandW_append, kitExpandW_own, kitExpandW_dual, kitExpandW_dual,
    routeWl_str h₁ h₂, routeWl_str le_rfl hN, routeWl_str hp.1 hp.2]

theorem expandW_edgeWord :
    expandW (routeBlocks X).wl (entEdgeWord) = (routeEnt X).str true 1 ++ (routeEnt X).str false 1 := by
  have hN : 0 < (routeEnt X).N := (routeEnt X).N_pos
  show expandW (routeBlocks X).wl ([(strBlock true 1, false)] ++ [(strBlock false 1, false)]) = _
  rw [expandW_append, kitExpandW_own, kitExpandW_own, routeWl_str le_rfl hN, routeWl_str le_rfl hN]

theorem expandW_vboxWord (s : Bool) {n : ℕ} (hn : n < (routeEnt X).fieldCount s) :
    expandW (routeBlocks X).wl (vboxWord X s n) = WordNode.dualWord ((routeEnt X).str s ((routeEnt X).grade s n)) ++
      WordNode.dualWord ((routeEnt X).zword s n) := by
  show expandW (routeBlocks X).wl ([(strBlock s ((routeEnt X).grade s n), true)] ++ [(zBlock s n, true)]) = _
  rw [expandW_append, kitExpandW_dual, kitExpandW_dual, routeWl_str ((routeEnt X).grade_pos s n)
    ((routeEnt X).grade_le s n), routeWl_z hn]

/-- **The box `J_j` of the kit is its recipe at the expanded indices**, read in `ℂ`. -/
theorem routeEntKit_jn_eval (s : Bool) (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ (routeEnt X).N) (y : List ℕ)
    (vy : Valid (kit (routeBlocks X)).dim (jnWord X s j) y) :
    (routeEntKit X).jn s j y = (routeLetters X).K.complexEmbedding (((routeEnt X).jn s j).eval (𝕋).alphabet
      (routeEnt X).fixedWords (expandI (routeLetters X).dim (routeBlocks X).wl (jnWord X s j) y) []) := by
  have hN : 0 < (routeEnt X).N := (routeEnt X).N_pos
  have hp : 1 ≤ predGrade (routeEnt X).N j ∧ predGrade (routeEnt X).N j ≤ (routeEnt X).N :=
    ⟨predGrade_pos _ _ hN h₁, predGrade_le _ _ h₂⟩
  rw [valid_three vy]
  simp only [jnWord, routeEntKit, expandI, wholeIdx, routeBlocks, Bool.false_eq_true, ↓reduceIte,
    routeWl_str h₁ h₂, routeWl_str le_rfl hN, routeWl_str hp.1 hp.2, List.headD_cons,
    List.drop_succ_cons, List.drop_zero, List.append_nil]

/-- **The box of an edge of the kit is its recipe at the expanded indices**, read in `ℂ`. -/
theorem routeEntKit_edge_eval (y : List ℕ) (vy : Valid (kit (routeBlocks X)).dim (entEdgeWord) y) :
    (routeEntKit X).edge y = (routeLetters X).K.complexEmbedding ((routeEnt X).edge.eval (𝕋).alphabet
      (routeEnt X).fixedWords (expandI (routeLetters X).dim (routeBlocks X).wl (entEdgeWord) y) []) := by
  have hN : 0 < (routeEnt X).N := (routeEnt X).N_pos
  rw [valid_two vy]
  simp only [entEdgeWord, routeEntKit, expandI, wholeIdx, routeBlocks, Bool.false_eq_true, ↓reduceIte,
    routeWl_str le_rfl hN, List.headD_cons, List.drop_succ_cons, List.drop_zero, List.append_nil]

/-- **The box `B_f` of the kit is its recipe at the expanded indices**, read in `ℂ`. -/
theorem routeVCoupon_eval (s : Bool) {n : ℕ} (hn : n < (routeEnt X).fieldCount s) (y : List ℕ)
    (vy : Valid (kit (routeBlocks X)).dim (vboxWord X s n) y) :
    (routeVCoupon X s n).B y = (routeLetters X).K.complexEmbedding (((routeEnt X).vnode s n).eval (𝕋).alphabet
      (routeEnt X).fixedWords (expandI (routeLetters X).dim (routeBlocks X).wl (vboxWord X s n) y) []) := by
  have g₁ := (routeEnt X).grade_pos s n
  have g₂ := (routeEnt X).grade_le s n
  rw [valid_two vy]
  simp only [vboxWord, routeVCoupon, expandI, wholeIdx, routeBlocks, ↓reduceIte, routeWl_str g₁ g₂, routeWl_z hn,
    List.headD_cons, List.drop_succ_cons, List.drop_zero, List.append_nil]

/-! ## The three boxes of the entrance -/

/-- The coupon triples of a fixed recipe of the entrance are old at their types, its words of old letters. -/
theorem fixed_facts {r : Expr} (hr : r.Within (routeEnt X).fixedWords.length) :
    ∀ w ∈ r.addresses, ∀ a ∈ (routeEnt X).fixedWords.word w, a.1 ∈ (𝕋).oldLetters :=
  fixedWords_old hr

/-- **The box `J_j` is in the owner normal form at the kit** (Lemma 14.21). -/
theorem routeEntKit_jn_form (s : Bool) (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ (routeEntKit X).N) :
    ∃ τ : NFTerm, (∀ M ∈ τ.B, (routeBanks X).bank true M) ∧ (∀ M ∈ τ.A, (routeBanks X).bank false M) ∧
      (∀ sh, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass sh)
        τ.word ((routeEntKit X).str s j ++ (WordNode.dualWord ((routeEntKit X).str s 1) ++
          WordNode.dualWord ((routeEntKit X).str s (predGrade (routeEntKit X).N j)))) τ.J) ∧
      ∀ y, Valid (kit (routeBlocks X)).dim ((routeEntKit X).str s j ++ (WordNode.dualWord ((routeEntKit X).str s 1) ++
          WordNode.dualWord ((routeEntKit X).str s (predGrade (routeEntKit X).N j)))) y →
        (routeEntKit X).jn s j y = τ.state (kit (routeBlocks X)).dim (routeBanks X).vac y := by
  have hj : j ≤ (routeEnt X).N := h₂
  have ty := (routeEnt_spec X).2.2.2.1.jn s j h₁ hj
  rw [← expandW_jnWord X s j h₁ hj] at ty
  obtain ⟨τ, hB, hA, hnat, hval⟩ := routeEnt_kitForm _ _ (jnWord X s j) ((routeEnt X).jnNormal s j) ty
    ((routeEnt_spec X).2.2.2.2.2.1.jn s j h₁ hj)
  refine ⟨τ, hB, hA, fun sh => by rw [jnWord_eq]; exact hnat sh, fun y vy => ?_⟩
  rw [jnWord_eq] at vy
  rw [routeEntKit_jn_eval X s j h₁ hj y vy]
  exact hval y vy

/-- **The box of an edge is in the owner normal form at the kit** (Lemma 14.21). -/
theorem routeEntKit_edge_form :
    ∃ τ : NFTerm, (∀ M ∈ τ.B, (routeBanks X).bank true M) ∧ (∀ M ∈ τ.A, (routeBanks X).bank false M) ∧
      (∀ sh, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass sh)
        τ.word ((routeEntKit X).str true 1 ++ (routeEntKit X).str false 1) τ.J) ∧
      ∀ y, Valid (kit (routeBlocks X)).dim ((routeEntKit X).str true 1 ++ (routeEntKit X).str false 1) y →
        (routeEntKit X).edge y = τ.state (kit (routeBlocks X)).dim (routeBanks X).vac y := by
  have ty := (routeEnt_spec X).2.2.2.1.edge
  rw [← expandW_edgeWord X] at ty
  obtain ⟨τ, hB, hA, hnat, hval⟩ := routeEnt_kitForm _ _ entEdgeWord (routeEnt X).edgeNormal ty
    (routeEnt_spec X).2.2.2.2.2.1.edge
  refine ⟨τ, hB, hA, fun sh => by rw [edgeWord_eq]; exact hnat sh, fun y vy => ?_⟩
  rw [edgeWord_eq] at vy
  rw [routeEntKit_edge_eval X y vy]
  exact hval y vy

/-- **The box `B_f` of a vertex state is in the owner normal form at the kit** (Lemma 14.21). -/
theorem routeVCoupon_form (s : Bool) {n : ℕ} (hn : n < (routeEnt X).fieldCount s) :
    ∃ τ : NFTerm, (∀ M ∈ τ.B, (routeBanks X).bank true M) ∧ (∀ M ∈ τ.A, (routeBanks X).bank false M) ∧
      (∀ sh, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass sh)
        τ.word (WordNode.dualWord ((routeEntKit X).str s (routeVCoupon X s n).grade) ++
          (kit (routeBlocks X)).decWord s (routeVCoupon X s n).dec) τ.J) ∧
      ∀ y, Valid (kit (routeBlocks X)).dim (WordNode.dualWord ((routeEntKit X).str s (routeVCoupon X s n).grade) ++
          (kit (routeBlocks X)).decWord s (routeVCoupon X s n).dec) y →
        (routeVCoupon X s n).B y = τ.state (kit (routeBlocks X)).dim (routeBanks X).vac y := by
  have ty := (routeEnt_spec X).2.2.2.1.vnode s n hn
  rw [← expandW_vboxWord X s hn] at ty
  obtain ⟨τ, hB, hA, hnat, hval⟩ := routeEnt_kitForm _ _ (vboxWord X s n) ((routeEnt X).vnodeNormal s n) ty
    ((routeEnt_spec X).2.2.2.2.2.1.vnode s n hn)
  refine ⟨τ, hB, hA, fun sh => by rw [vboxWord_eq]; exact hnat sh, fun y vy => ?_⟩
  rw [vboxWord_eq] at vy
  rw [routeVCoupon_eval X s hn y vy]
  exact hval y vy

end Route

end SymPlGH.Paper.Section14RecordKit
