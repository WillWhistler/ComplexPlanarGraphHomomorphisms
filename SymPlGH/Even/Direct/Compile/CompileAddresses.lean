module

public import SymPlGH.Even.Direct.Compile.CompileDatum

/-!
# The compilation over another word program

Lemma 14.23 (the forward replay writes its own word program,
whose words carry the entrance labels) and Lemma 14.34. The compressed expression of a drawing may
read its words in a word program other than that of the drawing: every ribbon `e` at an address
`addr e` whose word is the word of the ribbon, every address `w` of an owner recipe at an address
`ra w` with the same word. The closed expression and its value are unchanged
(`closeNodes_drawing_at`, `expand_compressAt`); an owner recipe is translated through the address
map (`translateRecipeAt`, `nodeRep_ownerAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S} {e0 : ℕ}

/-- Over a word program carrying the ribbon words at their addresses, the row word of a node is the
concatenation of its port words. -/
theorem rowWord_drawing_at {m : Macro} (well : m.WellFormed) {ws : WordProgram} {addr : ℕ → ℕ}
    (hword : ∀ e ∈ m.ribbonNames, ws.word (addr e) = macroWord m e) {v : MacroVertex} (hv : v ∈ m.2.2) :
    rowWord ws addr v.2 = v.2.flatMap (portWord (macroWord m)) := by
  unfold rowWord
  refine List.flatMap_congr fun p hp => ?_
  rw [portWordAt_portAt]
  unfold portWord ribbonWord
  rw [hword _ (well.ports v hv p hp)]

/-- **The nodes of a drawing, read in another word program, are the initial state of the
elimination**, with scaled node functions. -/
theorem netState_drawing_at (A : Alphabet K) {m : Macro} (well : m.WellFormed) (opposite : m.OppositeEnds)
    {ws : WordProgram} {addr : ℕ → ℕ} (hword : ∀ e ∈ m.ribbonNames, ws.word (addr e) = macroWord m e)
    (expr : MacroVertex → CExpr S) (scale : MacroVertex → K)
    (fit : ∀ e ∈ m.ribbonNames, ∀ b : Bool, Fits dim X.letterOf A.dim (portWordAt ws (addr e,b)))
    (reps : ∀ v ∈ m.2.2, NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := A.dim)
      (addr := addr) v.2 (expr v) fun col => scale v * vertexTensor A m.1 (macroWord m) col v) :
    NetState dim mat X ws A.dim addr (drawingNodes m expr) m.ribbonNames
      ((m.2.2.map scale).prod * macroDenote A m) := by
  refine ⟨well.names,?_,?_,?_⟩
  · have := ports_perm_bothEnds well opposite
    simpa [drawingNodes, List.flatMap_map] using this
  · intro x hx q hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    have he := well.ports v hv q hq
    exact ⟨fit _ he _,fit _ he _⟩
  · refine ⟨m.2.2.map fun v => (v.2,(expr v,fun col => scale v * vertexTensor A m.1 (macroWord m) col v)),?_,?_,?_⟩
    · simp [drawingNodes, List.map_map, Function.comp_def]
    · intro a ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      refine ⟨reps v hv,fun col col' agree => ?_⟩
      have ports : v.2.flatMap (portColour col) = v.2.flatMap (portColour col') :=
        List.flatMap_congr fun p hp => by simp only [portColour, agree p hp]
      show scale v * vertexTensor A m.1 (macroWord m) col v = scale v * vertexTensor A m.1 (macroWord m) col' v
      unfold vertexTensor
      rw [ports]
    · unfold macroDenote netValue
      rw [← sumCol_congr_word A.dim (macroWord m) (ribbonWord ws addr) m.ribbonNames
        (fun e he => hword e he)]
      have prod : ∀ col : ℕ → List ℕ, ((m.2.2.map fun v => (v.2,(expr v,fun col =>
          scale v * vertexTensor A m.1 (macroWord m) col v))).map fun a => a.2.2 col).prod =
          (m.2.2.map scale).prod * (m.2.2.map (vertexTensor A m.1 (macroWord m) col)).prod := by
        intro col
        simp only [List.map_map, Function.comp_def]
        rw [List.prod_map_mul]
      simp only [prod]
      rw [sumCol_mul_left A.dim _ m.ribbonNames (fun _ => (m.2.2.map scale).prod) _ (fun _ _ _ _ => rfl)]

/-- **The closed expression of a plane drawing read in another word program.** -/
theorem closeNodes_drawing_at (A : Alphabet K) (turns : GenuineTurns dim mat X A.dim) {m : Macro}
    (well : m.WellFormed) (opposite : m.OppositeEnds) (plane : m.toMap.IsPlanar)
    {ws : WordProgram} {addr : ℕ → ℕ} (hword : ∀ e ∈ m.ribbonNames, ws.word (addr e) = macroWord m e)
    (empty : ws.word e0 = []) (expr : MacroVertex → CExpr S) (scale : MacroVertex → K)
    (fit : ∀ e ∈ m.ribbonNames, ∀ b : Bool, Fits dim X.letterOf A.dim (portWordAt ws (addr e,b)))
    (reps : ∀ v ∈ m.2.2, NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := A.dim)
      (addr := addr) v.2 (expr v) fun col => scale v * vertexTensor A m.1 (macroWord m) col v) :
    WDenotes dim mat X ws (closeNodes e0 (eliminate e0 addr m.ribbonNames.length (drawingNodes m expr))) [] []
      fun _ _ => (m.2.2.map scale).prod * macroDenote A m := by
  refine closeNodes_eliminate turns empty (netState_drawing_at A well opposite hword expr scale fit reps) ?_
  have := planarRows_drawing well opposite plane
  simpa [drawingNodes, List.map_map, Function.comp_def] using this

/-! ## Owner recipes through an address map -/

/-- An owner recipe translated constructor by constructor, its addresses read through `ra`. -/
def translateRecipeAt (ra : ℕ → ℕ) (couponOf : ℕ → ℕ → ℕ → CExpr S) : SymPlGH.Record.Direct.Expr → CExpr S
  | .coupon l s t => couponOf l (ra s) (ra t)
  | .identity w => .identity (ra w,false)
  | .cup w => .cup (ra w,false)
  | .cap w => .cap (ra w,false)
  | .comp f g => .comp (translateRecipeAt ra couponOf f) (translateRecipeAt ra couponOf g)
  | .tensor f g => .tensor (translateRecipeAt ra couponOf f) (translateRecipeAt ra couponOf g)

/-- **A translated typed recipe denotes its value** (Section 14), its words read through an address map
into another word program. -/
theorem wdenotes_translateRecipeAt (A : Alphabet K) (turns : GenuineTurns dim mat X A.dim)
    {ws ws₀ : WordProgram} (ra : ℕ → ℕ) (couponOf : ℕ → ℕ → ℕ → CExpr S) (good : ℕ → Prop)
    (fitGood : ∀ a : Letter, good a.1 → dim (X.letterOf a) = A.dim a.1) :
    ∀ e : SymPlGH.Record.Direct.Expr, e.Typed ws₀ → (∀ w ∈ e.addresses, ws.word (ra w) = ws₀.word w) →
      (∀ w ∈ e.addresses, ∀ a ∈ ws₀.word w, good a.1) →
      (∀ c ∈ recipeTriples e, WDenotes dim mat X ws (couponOf c.1 (ra c.2.1) (ra c.2.2)) (ws₀.word c.2.1)
        (ws₀.word c.2.2) (A.coupon c.1 (ws₀.word c.2.1) (ws₀.word c.2.2))) →
      WDenotes dim mat X ws (translateRecipeAt ra couponOf e) (e.src ws₀) (e.tgt ws₀) (e.eval A ws₀)
  | .coupon l s t, _, _, _, cpn => cpn (l,s,t) (by simp [recipeTriples])
  | .identity w, _, hra, _, _ => by
    have := wdenotes_identity (dim := dim) (mat := mat) (X := X) (ws := ws) (ra w,false)
    rw [portWordAt_false, hra w (by simp [Expr.addresses])] at this
    exact this
  | .cup w, _, hra, hg, _ => by
    have hw : portWordAt ws (ra w,false) = ws₀.word w := by rw [portWordAt_false, hra w (by simp [Expr.addresses])]
    have fit : Fits dim X.letterOf A.dim (portWordAt ws (ra w,false)) := fun a ha =>
      fitGood a (hg w (by simp [Expr.addresses]) a (hw ▸ ha))
    have c := wdenotes_cup turns (ra w,false) fit
    rw [hw] at c
    have fitD : Fits dim X.letterOf A.dim (WordNode.dualWord (ws₀.word w)) := by
      intro a ha
      simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
      obtain ⟨b,hb,rfl⟩ := ha
      exact fitGood _ (hg w (by simp [Expr.addresses]) b hb)
    refine c.congr_valid (D := A.dim) (fun a h => absurd h List.not_mem_nil)
      ((hw ▸ fit).append fitD) ?_
    intro o i _ _
    rfl
  | .cap w, _, hra, hg, _ => by
    have hw : portWordAt ws (ra w,false) = ws₀.word w := by rw [portWordAt_false, hra w (by simp [Expr.addresses])]
    have fit : Fits dim X.letterOf A.dim (portWordAt ws (ra w,false)) := fun a ha =>
      fitGood a (hg w (by simp [Expr.addresses]) a (hw ▸ ha))
    have c := wdenotes_cap turns (ra w,false) fit
    rw [hw] at c
    have fitD : Fits dim X.letterOf A.dim (WordNode.dualWord (ws₀.word w)) := by
      intro a ha
      simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
      obtain ⟨b,hb,rfl⟩ := ha
      exact fitGood _ (hg w (by simp [Expr.addresses]) b hb)
    refine c.congr_valid (D := A.dim) (fitD.append (hw ▸ fit)) (fun a h => absurd h List.not_mem_nil) ?_
    intro o i _ _
    rfl
  | .comp f g, typed, hra, hg, cpn => by
    obtain ⟨tf,tg,same⟩ := typed
    have ihf := wdenotes_translateRecipeAt A turns ra couponOf good fitGood f tf
      (fun w hw => hra w (List.mem_append_left _ hw)) (fun w hw => hg w (List.mem_append_left _ hw))
      (fun c hc => cpn c (List.mem_append_left _ hc))
    have ihg := wdenotes_translateRecipeAt A turns ra couponOf good fitGood g tg
      (fun w hw => hra w (List.mem_append_right _ hw)) (fun w hw => hg w (List.mem_append_right _ hw))
      (fun c hc => cpn c (List.mem_append_right _ hc))
    have fitM : Fits dim X.letterOf A.dim (f.tgt ws₀) := fun a ha => by
      obtain ⟨w,hw,b,hb,e⟩ := (letters_recipe ws₀ f).2 a ha
      exact fitGood a (e ▸ hg w (List.mem_append_left _ hw) b hb)
    have c := wdenotes_comp ihf (ihg.cast same.symm rfl) fitM
    refine c.congr (fun y x => ?_)
    show _ = (if f.tgt ws₀ = g.src ws₀ then _ else _)
    simp only [same, ↓reduceIte]
  | .tensor f g, typed, hra, hg, cpn => by
    obtain ⟨tf,tg⟩ := typed
    have ihf := wdenotes_translateRecipeAt A turns ra couponOf good fitGood f tf
      (fun w hw => hra w (List.mem_append_left _ hw)) (fun w hw => hg w (List.mem_append_left _ hw))
      (fun c hc => cpn c (List.mem_append_left _ hc))
    have ihg := wdenotes_translateRecipeAt A turns ra couponOf good fitGood g tg
      (fun w hw => hra w (List.mem_append_right _ hw)) (fun w hw => hg w (List.mem_append_right _ hw))
      (fun c hc => cpn c (List.mem_append_right _ hc))
    exact wdenotes_tensor ihf ihg

/-- **An owner whose typed recipe is translated through an address map represents its tensor**
(Section 14). -/
theorem nodeRep_ownerAt (A : Alphabet K) (turns : GenuineTurns dim mat X A.dim)
    (couponOf : ℕ → ℕ → ℕ → CExpr S) (good : ℕ → Prop)
    (fitGood : ∀ a : Letter, good a.1 → dim (X.letterOf a) = A.dim a.1)
    {m : Macro} (well : m.WellFormed) {ws : WordProgram} {addr : ℕ → ℕ}
    (hword : ∀ e ∈ m.ribbonNames, ws.word (addr e) = macroWord m e) (ra : ℕ → ℕ)
    {recipe : SymPlGH.Record.Direct.Expr} {ports : List (ℕ × Bool)} (hv : (Sum.inr recipe,ports) ∈ m.2.2)
    (typed : RecipeTyped m.1 recipe (ports.flatMap (portWord (macroWord m))))
    (hra : ∀ w ∈ recipe.addresses, ws.word (ra w) = m.1.word w)
    (goodW : ∀ w ∈ recipe.addresses, ∀ a ∈ m.1.word w, good a.1)
    (fitRow : Fits dim X.letterOf A.dim (ports.flatMap (portWord (macroWord m))))
    (cpn : ∀ c ∈ recipeTriples recipe, WDenotes dim mat X ws (couponOf c.1 (ra c.2.1) (ra c.2.2))
      (m.1.word c.2.1) (m.1.word c.2.2) (A.coupon c.1 (m.1.word c.2.1) (m.1.word c.2.2))) :
    NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := A.dim) (addr := addr) ports
      (translateRecipeAt ra couponOf recipe) fun col => vertexTensor A m.1 (macroWord m) col (Sum.inr recipe,ports) := by
  obtain ⟨tp,src,tgt⟩ := typed
  have W := wdenotes_translateRecipeAt (ws := ws) (ws₀ := m.1) A turns ra couponOf good fitGood recipe tp hra goodW cpn
  have hrow := rowWord_drawing_at well hword hv
  rw [src, tgt, ← hrow] at W
  have fitR : Fits dim X.letterOf A.dim (rowWord ws addr ports) := by rw [hrow]; exact fitRow
  refine ⟨fun o => recipe.eval A m.1 o [],W.congr_valid (D := A.dim) (fun a h => absurd h List.not_mem_nil) fitR ?_,
    fun col _ => rfl⟩
  intro o i _ hi
  rw [valid_nil_iff] at hi
  subst hi
  rfl

/-- **An occurrence coupon node represents its tensor**, read in another word program. -/
theorem nodeRep_occurrenceAt (A : Alphabet K) {m : Macro} (well : m.WellFormed) {ws : WordProgram} {addr : ℕ → ℕ}
    (hword : ∀ e ∈ m.ribbonNames, ws.word (addr e) = macroWord m e)
    {label : ℕ} {ports : List (ℕ × Bool)} (hv : (Sum.inl label,ports) ∈ m.2.2) (k : Fin S.coupons)
    (hin : S.input k = []) (hout : S.output k = (ports.flatMap (portWord (macroWord m))).map X.letterOf)
    (fitRow : Fits dim X.letterOf A.dim (ports.flatMap (portWord (macroWord m))))
    (rep : MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) k)
      fun o _ => A.coupon label [] (ports.flatMap (portWord (macroWord m))) o []) :
    NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := A.dim) (addr := addr) ports
      (occExpr k) fun col => vertexTensor A m.1 (macroWord m) col (Sum.inl label,ports) := by
  have hrow := rowWord_drawing_at well hword hv
  have d := (denotes_occExpr (X := X) (ws := ws) k rep).cast hin
    (hout.trans (congrArg (List.map X.letterOf) hrow.symm))
  have fitR : Fits dim X.letterOf A.dim (rowWord ws addr ports) := by rw [hrow]; exact fitRow
  exact ⟨fun o => A.coupon label [] (ports.flatMap (portWord (macroWord m))) o [],
    (show WDenotes dim mat X ws (occExpr k) [] (rowWord ws addr ports) _ from d).congr_valid
      (D := A.dim) (fun a h => absurd h List.not_mem_nil) fitR fun o i _ _ => rfl,fun col _ => rfl⟩

end SymPlGH.Record.Direct
