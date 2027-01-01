module

public import SymPlGH.Even.Direct.Seed.SeedIdentities
public import SymPlGH.Even.Direct.Compile.CompileRecipes

/-!
# The owners of the seed are typed

Lemma 14.23 (an owner is read as a state of the words at its
ports) and Lemma 14.20: the owners of the seed drawing are the completed
vertex states, the completed junctions and the edge coupons of the entrance. Each is a typed
recipe over the fixed recipes of the entrance on the words of its ports (`EntranceTyped`): the
vertex state on the dual of the string of its grade and the dual of its decoder input word, the
junction of grade `j` on the string `W_(-j)`, the dual of `W_(-1)` and the dual of the string of the
predecessor grade, the edge coupon on `W_R(-1) W_L(-1)`. Then every owner of a good seed drawing is
typed (`SeedPlan.ownersTyped`), in particular that of an input (`seed_ownersTyped`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}

/-- **The recipes of the entrance are typed** on the words of the ports at which the seed places
them (for Lemma 14.13). -/
structure EntranceTyped (E : EntranceCoupons T ι block field) : Prop where
  vnode : ∀ s n, n < E.fieldCount s → RecipeTyped E.fixedWords (E.vnode s n)
    (WordNode.dualWord (E.str s (E.grade s n)) ++ WordNode.dualWord (E.zword s n))
  jn : ∀ s j, 1 ≤ j → j ≤ E.N → RecipeTyped E.fixedWords (E.jn s j)
    (E.str s j ++ (WordNode.dualWord (E.str s 1) ++ WordNode.dualWord (E.str s (predGrade E.N j))))
  edge : RecipeTyped E.fixedWords E.edge (E.str true 1 ++ E.str false 1)

variable (E : EntranceCoupons T ι block field)

/-- A typed recipe over the fixed recipes stays typed over a longer word program. -/
theorem recipeTyped_append (more : WordProgram) (r : Expr) (within : r.Within E.fixedWords.length) (W : Word)
    (h : RecipeTyped E.fixedWords r W) : RecipeTyped (E.fixedWords ++ more) r W := by
  obtain ⟨typed,src,tgt⟩ := h
  have w := Expr.words_append E.fixedWords more r within
  exact ⟨typed_append E.fixedWords more r within typed,w.1.trans src,w.2.trans tgt⟩

variable (nm : ℕ → ℕ → ℕ)

/-- Every owner of a tail is typed. -/
theorem tailNodes_typed (ty : EntranceTyped T E) (more : WordProgram) (word : ℕ → Word) (s : Bool) :
    ∀ (g d : ℕ) (ds : List ℕ), 1 ≤ g → g ≤ E.N → TailWords T E s nm word g d ds →
      ∀ v ∈ tailNodes T E s nm g d ds, ∀ recipe, v.1 = .inr recipe →
        RecipeTyped (E.fixedWords ++ more) recipe (v.2.flatMap (portWord word))
  | _, _, [], _, _, _ => by simp [tailNodes]
  | g, d, e :: rest, g1, gN, h => by
      intro v hv recipe hr
      simp only [tailNodes,List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · cases hr
        obtain ⟨h0,h1,h2,_,_,_⟩ := h
        simp only [junctionNode,List.flatMap_cons,List.flatMap_nil,portWord,Bool.false_eq_true,ite_false,ite_true,
          List.append_nil,h0,h1,h2]
        exact recipeTyped_append T E more _ (E.jnWithin s g) _ (ty.jn s g g1 gN)
      · cases hr
      · exact tailNodes_typed ty more word s _ e rest (predGrade_pos E.N g E.N_pos g1) (predGrade_le E.N g gN)
          h.2.2.2.2.2 v hv recipe hr

variable {T E nm}

/-- **Every owner of a good seed drawing is typed** (for Lemma 14.13). -/
theorem SeedPlan.ownersTyped (S : SeedPlan) (ty : EntranceTyped T E)
    (good : S.Good T E nm (macroWord (S.macro T E nm))) (pairing : S.Pairing) :
    (S.macro T E nm).OwnersTyped := by
  intro v hv recipe hr
  have more : (S.macro T E nm).1 = E.fixedWords ++ spellAll E.fixedWords.length (seedWordList T E) := rfl
  rw [more]
  change v ∈ S.nodes T E nm at hv
  simp only [SeedPlan.nodes,SeedPlan.gadgets,SeedPlan.others,SeedPlan.edgeNodes,List.mem_append,List.mem_flatMap,
    List.mem_map] at hv
  rcases hv with ⟨u,hu,hv⟩ | ⟨u,hu,c,hc,rfl⟩ | ⟨e,he,rfl⟩
  · simp only [gadgetNodes,List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | hv
    · cases hr
    · cases hr
    · cases hr
    · cases hr
      have piece := tailWords_head T E nm u.shore _ (good.wTail u hu)
      simp only [vstateNode,List.flatMap_cons,List.flatMap_nil,portWord,ite_true,List.append_nil,piece,
        good.wDecIn u hu,← good.grades u hu]
      exact recipeTyped_append T E _ _ (E.vnodeWithin _ _) _ (ty.vnode _ _ (good.states u hu))
    · cases hr
    · exact tailNodes_typed T E nm ty _ _ u.shore _ u.first u.rest (gradeOf_pos _ _) (gradeOf_le _ _ E.N_pos)
        (good.wTail u hu) v hv recipe hr
  · simp [SeedPlan.otherCorner,cornerNode] at hr
  · cases hr
    have mem := fun d (h : d ∈ [e.1,e.2]) =>
      pairing.perm.subset (List.mem_flatMap.mpr ⟨e,he,h⟩)
    have w1 := S.dropWord_dart good (mem e.1 (by simp))
    have w2 := S.dropWord_dart good (mem e.2 (by simp))
    rw [pairing.shoreR e he] at w1
    rw [pairing.shoreL e he] at w2
    simp only [SeedPlan.edgeNode,List.flatMap_cons,List.flatMap_nil,portWord,Bool.false_eq_true,ite_false,
      List.append_nil,w1,w2]
    exact recipeTyped_append T E _ _ E.edgeWithin _ ty.edge

end SymPlGH.Record.Direct
