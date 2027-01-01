module

public import SymPlGH.Even.Direct.Route.RouteIslandLabels
public import SymPlGH.Even.Direct.Even.EvenRouteCompile
public import SymPlGH.Even.Direct.Route.RouteTyped

/-!
# The words of the leaves of the island cores

For Lemma 14.37: the enlarged leaf `[Aᵛ] Z [A] → Z` after the decoder step at the end of a chain, the
representatives taken from realized rows with their nonzero restrictions added to the finite input
lines; with Lemma 14.22 (fixed tables) and Lemma 14.34.

The leaf coupons of the compressed expression of a state are the leaf coupons of its owners, read at their words. Three
facts give their words:

* **The table nodes of the compilation are those of the nodes** (`CExpr.TablesAll`): the elimination, the closing
  product and the readers add no table node and keep those of the nodes (`tablesAll_compressReplay`). A coupon node
  writes the node of its node tables, an owner the table node of every coupon of list `1` of its recipe at the
  translated addresses of its words. So the leaf nodes of the compressed expression read the words of the leaf
  coupons of the owners (`leafNodesAt_compressReplay`), and so do those of every subexpression (`LeafNodesAt.subAt`).
* **A leaf follows a decoder step** (`LeafPatternOf`): a leaf coupon `[Aᵛ] Z [A] → Z` is the right factor of an enlarged
  leaf whose decoder step is the decoder state capped with its leg `d`, followed by the identity of the input word
  `Z` of the decoder (Section 14).
* **The input word of a decoder step is a prefix of the output word of its decoder state**: in a typed decoder step,
  `word(dw) ++ word(d) = Z ++ (word(d)ᵛ ++ word(d)) ++ word(e)`, so `Z` is a prefix of `word(dw)`
  (`mem_inits_of_leafPattern`). At a state whose occurrences sit at listed types, the output word of every leaf coupon
  of an owner is a prefix of the output word of a listed type of a decoder (`leafWords_of_pattern`): a fixed finite
  list of words (`decoderLeafWords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The table nodes of an expression -/

section Tables

variable {n : ℕ} {S : CouponSignature n} (P : ℕ → ℕ × Bool → ℕ × Bool → Prop)

/-- **Every table node of a compressed expression satisfies `P`.** -/
def CExpr.TablesAll : CExpr S → Prop
  | .table l s t => P l s t
  | .comp f g => f.TablesAll ∧ g.TablesAll
  | .tensor f g => f.TablesAll ∧ g.TablesAll
  | _ => True

/-- **The leaf nodes of an expression on given words** are its table nodes of a leaf label with their output word among
the words. -/
theorem leafNodesAt_iff_tablesAll (leafL : ℕ → Bool) (Zs : List Word) (ws : WordProgram) :
    ∀ c : CExpr S, LeafNodesAt leafL Zs ws c ↔ c.TablesAll fun l _ t => leafL l = true → portWordAt ws t ∈ Zs
  | .table _ _ _ => Iff.rfl
  | .comp f g => and_congr (leafNodesAt_iff_tablesAll leafL Zs ws f) (leafNodesAt_iff_tablesAll leafL Zs ws g)
  | .tensor f g => and_congr (leafNodesAt_iff_tablesAll leafL Zs ws f) (leafNodesAt_iff_tablesAll leafL Zs ws g)
  | .occ _ => Iff.rfl
  | .read _ => Iff.rfl
  | .identity _ => Iff.rfl
  | .cup _ => Iff.rfl
  | .cap _ => Iff.rfl
  | .select _ => Iff.rfl

/-- **The leaf nodes of a subexpression are leaf nodes of the expression.** -/
theorem LeafNodesAt.subAt {leafL : ℕ → Bool} {Zs : List Word} {ws : WordProgram} {c : CExpr S} {q v : ℕ}
    (hc : LeafNodesAt leafL Zs ws c) :
    ∀ {J : CExpr S} {q' v' : ℕ}, SubAt c q v J q' v' → LeafNodesAt leafL Zs ws J
  | _, _, _, .refl => hc
  | _, _, _, .compL h => (LeafNodesAt.subAt hc h).1
  | _, _, _, .compR h => (LeafNodesAt.subAt hc h).2
  | _, _, _, .tens_l h => (LeafNodesAt.subAt hc h).1
  | _, _, _, .tens_r h => (LeafNodesAt.subAt hc h).2

variable {P}

/-! ### The moves of the elimination and the readers keep the table nodes -/

/-- An identity row has all its tables in `P`. -/
theorem tablesAll_idRow (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ row : List (ℕ × Bool), (idRow (S := S) e0 addr row).TablesAll P
  | [] => trivial
  | _ :: row => ⟨trivial, tablesAll_idRow e0 addr row⟩

/-- Rotating an expression keeps all its tables in `P`. -/
theorem tablesAll_rotateExpr (w : ℕ × Bool) {c idRest : CExpr S} (hc : c.TablesAll P) (hi : idRest.TablesAll P) :
    (rotateExpr w c idRest).TablesAll P :=
  ⟨⟨trivial, ⟨⟨trivial, hc⟩, trivial⟩⟩, ⟨⟨trivial, hi⟩, trivial⟩⟩

/-- Capping keeps all tables in `P`. -/
theorem tablesAll_capNode (e0 : ℕ) (addr : ℕ → ℕ) (p' : ℕ × Bool) (row : List (ℕ × Bool)) {c : CExpr S}
    (hc : c.TablesAll P) : (capNode e0 addr p' row c).TablesAll P :=
  ⟨hc, ⟨trivial, tablesAll_idRow e0 addr row⟩⟩

/-- Iterated rotation keeps all tables in `P`. -/
theorem tablesAll_rotK (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr S), x.2.TablesAll P → (rotK e0 addr k x).2.TablesAll P
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => by
      rw [rotK]
      exact tablesAll_rotK e0 addr k _ (tablesAll_rotateExpr _ h (tablesAll_idRow e0 addr row))

/-- Fusion keeps all tables in `P`. -/
theorem tablesAll_fuseNodes (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × CExpr S}
    (hx : x.2.TablesAll P) (hy : y.2.TablesAll P) : (fuseNodes e0 addr e b x y).2.TablesAll P :=
  tablesAll_capNode e0 addr _ _ (tablesAll_rotK e0 addr _ _
    ⟨tablesAll_rotK e0 addr _ x hx, tablesAll_rotK e0 addr _ y hy⟩)

/-- Capping a loop keeps all tables in `P`. -/
theorem tablesAll_capLoop (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × CExpr S}
    (hx : x.2.TablesAll P) : (capLoop e0 addr e b x).2.TablesAll P :=
  tablesAll_capNode e0 addr _ _ (tablesAll_rotK e0 addr _ x hx)

/-- **One step of the elimination keeps the table nodes.** -/
theorem tablesAll_elimStep (e0 : ℕ) (addr : ℕ → ℕ) {nodes : List (List (ℕ × Bool) × CExpr S)}
    (h : ∀ x ∈ nodes, x.2.TablesAll P) : ∀ x ∈ elimStep e0 addr nodes, x.2.TablesAll P := by
  unfold elimStep
  cases hf : fuseSplit nodes with
  | some q =>
      obtain ⟨p, x, y, rest⟩ := q
      obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
      have hx := h x (perm.symm.subset List.mem_cons_self)
      have hy := h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact tablesAll_fuseNodes e0 addr _ _ hx hy
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
      cases hc : capSplit nodes with
      | some q =>
          obtain ⟨p, x, rest⟩ := q
          obtain ⟨perm, -, -⟩ := capSplit_spec hc
          have hx := h x (perm.symm.subset List.mem_cons_self)
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact tablesAll_capLoop e0 addr _ _ hx
          · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
      | none => exact h

/-- **The elimination keeps the table nodes.** -/
theorem tablesAll_eliminate (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × CExpr S)), (∀ x ∈ nodes, x.2.TablesAll P) →
      ∀ x ∈ eliminate e0 addr k nodes, x.2.TablesAll P
  | 0, _, h => h
  | k + 1, _, h => tablesAll_eliminate e0 addr k _ (tablesAll_elimStep e0 addr h)

/-- **The closing product keeps the table nodes.** -/
theorem tablesAll_closeNodes (e0 : ℕ) :
    ∀ nodes : List (List (ℕ × Bool) × CExpr S), (∀ x ∈ nodes, x.2.TablesAll P) → (closeNodes e0 nodes).TablesAll P
  | [], _ => trivial
  | x :: rest, h => ⟨h x List.mem_cons_self, tablesAll_closeNodes e0 rest fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- A read piece has all its tables in `P`. -/
theorem tablesAll_readPiece (a : Fin n) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    (readPiece (S := S) a u).TablesAll P :=
  ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩

/-- A read layer over a piece with tables in `P` has all its tables in `P`. -/
theorem tablesAll_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) {piece : CExpr S} (hp : piece.TablesAll P) :
    ∀ row : List (ℕ × Bool), (readLayer e0 addr q0 piece row).TablesAll P
  | [] => trivial
  | q :: row => by
      refine ⟨?_, tablesAll_readLayer e0 addr q0 hp row⟩
      split
      · exact hp
      · trivial

/-- **The readers of the strand starts of a node keep its table nodes.** -/
theorem tablesAll_withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S), c.TablesAll P →
      (withReads letter endOf e0 addr row pieces c).TablesAll P
  | [], _, h => h
  | st :: pieces, c, h => by
      have h' : (if readPort endOf st ∈ row then
          CExpr.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c).TablesAll
            P := by
        split
        · exact ⟨h, tablesAll_readLayer e0 addr _ (tablesAll_readPiece _ _) row⟩
        · exact h
      exact tablesAll_withReads letter endOf e0 addr row pieces _ h'

/-! ### The node expressions -/

/-- A tensor of expressions with tables in `P` has all its tables in `P`. -/
theorem tablesAll_tensorList :
    ∀ (cs : List (CExpr S)) (r : CExpr S), (∀ c ∈ cs, c.TablesAll P) → tensorList cs = some r → r.TablesAll P
  | [], _, _, h => absurd h (by simp [tensorList])
  | [c], r, hc, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hc _ List.mem_cons_self
  | c :: c' :: cs, r, hc, h => by
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      exact ⟨hc c List.mem_cons_self, tablesAll_tensorList (c' :: cs) r'
        (fun d hd => hc d (List.mem_cons_of_mem _ hd)) hr'⟩

/-- Fresh pieces have all their tables in `P`. -/
theorem tablesAll_zipFresh (rl : Letter → Fin n) (ws : WordProgram) :
    ∀ (fs : List Bool) (cs : List ℕ), ∀ c ∈ List.zipWith (freshPiece (S := S) rl ws) fs cs, c.TablesAll P
  | [], _, c, hc => absurd hc (by simp)
  | _ :: _, [], c, hc => absurd hc (by simp)
  | f :: fs, x :: cs, c, hc => by
      simp only [List.zipWith_cons_cons, List.mem_cons] at hc
      rcases hc with rfl | hc
      · unfold freshPiece
        split
        · exact ⟨trivial, trivial⟩
        · trivial
      · exact tablesAll_zipFresh rl ws fs cs c hc

/-- **The readers of the fresh outputs of a table hold no table node.** -/
theorem tablesAll_freshReadOf (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) {r : CExpr S}
    (h : freshReadOf NT ws l s t = some r) : r.TablesAll P := by
  unfold freshReadOf at h
  split at h
  · exact tablesAll_tensorList _ _ (tablesAll_zipFresh NT.readLetter ws _ _) h
  · exact absurd h (by simp)

/-- **The readers of the read inputs of a table hold no table node.** -/
theorem tablesAll_inReadOf (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) {r : CExpr S}
    (h : inReadOf NT ws l s t = some r) : r.TablesAll P := by
  unfold inReadOf at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact tablesAll_tensorList _ _ (tablesAll_zipFresh NT.readLetter ws _ _) h
    · exact absurd h (by simp)

/-- **A table of list `1` with the readers of its fresh outputs writes a table node only at its words.** -/
theorem tablesAll_tableExpr (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) (hl : P l (s, false) (t, false)) :
    (tableExpr NT ws l s t).TablesAll P := by
  unfold tableExpr
  split
  · rename_i r hr
    exact ⟨hl, tablesAll_freshReadOf NT ws l s t hr⟩
  · exact hl

/-- **A coupon of a recipe writes a table node only at its words, when it is of list `1`.** -/
theorem tablesAll_couponExpr (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ)
    (hl : NT.listOne l = true → P l (s, false) (t, false)) : (couponExpr NT ws l s t).TablesAll P := by
  unfold couponExpr
  split
  · rename_i h1
    cases hri : inReadOf NT ws l s t with
    | some ri => exact ⟨tablesAll_inReadOf NT ws l s t hri, tablesAll_tableExpr NT ws l s t (hl h1)⟩
    | none => exact tablesAll_tableExpr NT ws l s t (hl h1)
  · split
    · split
      · exact ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
      · exact ⟨trivial, ⟨trivial, trivial⟩⟩
    · trivial

/-- **A translated recipe writes the table nodes of its coupons of list `1`** at their translated words. -/
theorem tablesAll_translateRecipeAt (NT : NodeTables S) (ws : WordProgram) (ra : ℕ → ℕ) :
    ∀ recipe : Expr, (∀ c ∈ recipeTriples recipe, NT.listOne c.1 = true → P c.1 (ra c.2.1, false) (ra c.2.2, false)) →
      (translateRecipeAt ra (couponExpr NT ws) recipe).TablesAll P
  | .coupon l s t, h => tablesAll_couponExpr NT ws l _ _ (h (l, s, t) List.mem_cons_self)
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .comp f g, h => ⟨tablesAll_translateRecipeAt NT ws ra f fun c hc => h c (List.mem_append_left _ hc),
      tablesAll_translateRecipeAt NT ws ra g fun c hc => h c (List.mem_append_right _ hc)⟩
  | .tensor f g, h => ⟨tablesAll_translateRecipeAt NT ws ra f fun c hc => h c (List.mem_append_left _ hc),
      tablesAll_translateRecipeAt NT ws ra g fun c hc => h c (List.mem_append_right _ hc)⟩

variable {K : Type} [Field K] [StarRing K]

/-- **The expression of a node writes the table nodes of its node tables or of its recipe.** -/
theorem tablesAll_nodeExpr (NT : NodeTables S) (T : ReplayTable K) (ws₀ ws : WordProgram) (addr ra : ℕ → ℕ)
    (v : MacroVertex) (hNT : ∀ ws' addr' l row, (NT.listOneNode ws' addr' l row).TablesAll P)
    (hrec : ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, NT.listOne c.1 = true →
      P c.1 (ra c.2.1, false) (ra c.2.2, false)) :
    (nodeExpr NT T ws₀ ws addr ra v).TablesAll P := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      unfold nodeExpr
      dsimp only
      split
      · exact hNT _ _ _ _
      · split
        · exact ⟨trivial, ⟨trivial, trivial⟩⟩
        · trivial
  | inr recipe => exact tablesAll_translateRecipeAt NT ws ra recipe (hrec recipe rfl)

/-- **The table nodes of the compressed expression of a state are those of its nodes** (Lemma 14.34): the
readers, the elimination and the closing product keep them. -/
theorem tablesAll_compressReplay (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (p : MacroState)
    (hNT : ∀ ws' addr' l row, (NT.listOneNode ws' addr' l row).TablesAll P)
    (hrec : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, NT.listOne c.1 = true →
      P c.1 (raOf p c.2.1, false) (raOf p c.2.2, false)) :
    (compressReplay X NT T progOf addrOf raOf p).TablesAll P := by
  unfold compressReplay
  refine tablesAll_closeNodes _ _ (tablesAll_eliminate _ _ _ _ fun x hx => ?_)
  unfold drawingNodes at hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact tablesAll_withReads _ _ _ _ _ _ _ (tablesAll_nodeExpr NT T _ _ _ _ v hNT (hrec v hv))

/-- **The leaf nodes of the compressed expression of a state read the words of the leaf coupons of its owners**
(Lemma 14.37): at the translated words, with node tables writing no table node at a coupon node. -/
theorem leafNodesAt_compressReplay (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (p : MacroState) (leafL : ℕ → Bool)
    (Zs : List Word) (hNT : ∀ ws' addr' l row, (NT.listOneNode ws' addr' l row).TablesAll
      fun l _ t => leafL l = true → portWordAt (compressWords progOf addrOf p) t ∈ Zs)
    (hrec : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, NT.listOne c.1 = true →
      leafL c.1 = true → (compressWords progOf addrOf p).word (raOf p c.2.2) ∈ Zs) :
    LeafNodesAt leafL Zs (compressWords progOf addrOf p) (compressReplay X NT T progOf addrOf raOf p) :=
  (leafNodesAt_iff_tablesAll leafL Zs _ _).mpr (tablesAll_compressReplay X NT T progOf addrOf raOf p hNT hrec)

end Tables

/-! ## The leaves after their decoder steps -/

section Pattern

variable (decL leafL : ℕ → Bool)

/-- **An enlarged leaf after its decoder step** (Lemma 14.37): the decoder state of the label `dec` capped with its leg
`d`, beside the identities of the two rails, followed by the leaf coupon `l` reading the input word `inp` of the
decoder. -/
def leafPatternE (d st dec x dw inp l y e : ℕ) : Expr :=
  .comp (.tensor (.identity d) (.tensor (.comp (.tensor (.coupon dec x dw) (.identity d))
    (.tensor (.identity inp) (.tensor (.cap d) (.identity e)))) (.identity st))) (.coupon l y inp)

/-- **The leaves of a recipe follow decoder steps**: every coupon of a leaf label is the leaf coupon of an enlarged leaf
whose decoder is of a decoder label and of no leaf label. -/
def LeafPatternOf : Expr → Prop
  | .coupon l _ _ => leafL l = false
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | .comp f g => (LeafPatternOf f ∧ LeafPatternOf g) ∨
      ∃ d st dec x dw inp l y e, decL dec = true ∧ leafL dec = false ∧
        Expr.comp f g = leafPatternE d st dec x dw inp l y e
  | .tensor f g => LeafPatternOf f ∧ LeafPatternOf g

variable {decL leafL}

/-- A recipe with no coupon of a leaf label has its leaves after decoder steps. -/
theorem leafPatternOf_of_free : ∀ r : Expr, (∀ c ∈ recipeTriples r, leafL c.1 = false) → LeafPatternOf decL leafL r
  | .coupon l s t, h => h (l, s, t) List.mem_cons_self
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .comp f g, h => Or.inl ⟨leafPatternOf_of_free f fun c hc => h c (List.mem_append_left _ hc),
      leafPatternOf_of_free g fun c hc => h c (List.mem_append_right _ hc)⟩
  | .tensor f g, h => ⟨leafPatternOf_of_free f fun c hc => h c (List.mem_append_left _ hc),
      leafPatternOf_of_free g fun c hc => h c (List.mem_append_right _ hc)⟩

/-- A composite of recipes following the leaf pattern follows it. -/
theorem leafPatternOf_comp {f g : Expr} (hf : LeafPatternOf decL leafL f) (hg : LeafPatternOf decL leafL g) :
    LeafPatternOf decL leafL (.comp f g) :=
  Or.inl ⟨hf, hg⟩

/-- A tensor of recipes following the leaf pattern follows it. -/
theorem leafPatternOf_tensor {f g : Expr} (hf : LeafPatternOf decL leafL f) (hg : LeafPatternOf decL leafL g) :
    LeafPatternOf decL leafL (.tensor f g) :=
  ⟨hf, hg⟩

/-- **The input word of a typed decoder step is a prefix of the output word of its decoder state** (Lemma 14.37):
`word(dw) ++ word(d) = Z ++ (word(d)ᵛ ++ word(d)) ++ word(e)`. -/
theorem mem_inits_of_leafPattern {ws : WordProgram} {d st dec x dw inp l y e : ℕ}
    (h : (leafPatternE d st dec x dw inp l y e).Typed ws) : ws.word inp ∈ (ws.word dw).inits := by
  obtain ⟨⟨-, ⟨⟨-, -, hj⟩, -⟩⟩, -, -⟩ := h
  simp only [Expr.tgt, Expr.src] at hj
  rw [List.mem_inits]
  have hpre : ws.word inp <+: ws.word dw ++ ws.word d := by
    rw [hj]
    exact List.prefix_append _ _
  refine List.prefix_of_prefix_length_le hpre (List.prefix_append _ _) ?_
  have hlen := congrArg List.length hj
  simp only [List.length_append, length_dualWord] at hlen
  omega

/-- **The output word of every leaf coupon of a typed recipe whose leaves follow decoder steps is a prefix of the
output word of a decoder state of the recipe** (Lemma 14.37). -/
theorem exists_dec_of_leafPattern {ws : WordProgram} :
    ∀ r : Expr, LeafPatternOf decL leafL r → r.Typed ws → ∀ c ∈ recipeTriples r, leafL c.1 = true →
      ∃ c' ∈ recipeTriples r, decL c'.1 = true ∧ ws.word c.2.2 ∈ (ws.word c'.2.2).inits
  | .coupon l s t, h, _, c, hc, hl => by
      rw [recipeTriples, List.mem_singleton] at hc
      subst hc
      exact absurd hl (by simp [show leafL l = false from h])
  | .identity _, _, _, c, hc, _ => absurd hc List.not_mem_nil
  | .cup _, _, _, c, hc, _ => absurd hc List.not_mem_nil
  | .cap _, _, _, c, hc, _ => absurd hc List.not_mem_nil
  | .comp f g, h, ht, c, hc, hl => by
      rcases h with ⟨hf, hg⟩ | ⟨d, st, dec, x, dw, inp, l, y, e, hdec, hdl, he⟩
      · rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨c', hc', h1, h2⟩ := exists_dec_of_leafPattern f hf ht.1 c hc hl
          exact ⟨c', List.mem_append_left _ hc', h1, h2⟩
        · obtain ⟨c', hc', h1, h2⟩ := exists_dec_of_leafPattern g hg ht.2.1 c hc hl
          exact ⟨c', List.mem_append_right _ hc', h1, h2⟩
      · have hc' : c ∈ recipeTriples (leafPatternE d st dec x dw inp l y e) := he ▸ hc
        have ht' : (leafPatternE d st dec x dw inp l y e).Typed ws := he ▸ ht
        simp only [leafPatternE, recipeTriples, List.nil_append, List.append_nil, List.cons_append, List.mem_cons,
          List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl
        · exact absurd hl (by simp [hdl])
        · refine ⟨(dec, x, dw), he ▸ ?_, hdec, mem_inits_of_leafPattern ht'⟩
          simp [leafPatternE, recipeTriples]
  | .tensor f g, h, ht, c, hc, hl => by
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨c', hc', h1, h2⟩ := exists_dec_of_leafPattern f h.1 ht.1 c hc hl
        exact ⟨c', List.mem_append_left _ hc', h1, h2⟩
      · obtain ⟨c', hc', h1, h2⟩ := exists_dec_of_leafPattern g h.2 ht.2 c hc hl
        exact ⟨c', List.mem_append_right _ hc', h1, h2⟩

variable (decs : List ℕ) (types : ℕ → List (Word × Word))

/-- **The words of the leaves** (the fixed tables of Lemma 14.22): the prefixes of the output words of the listed
types of the decoders. -/
def decoderLeafWords : List Word := decs.flatMap fun dec => (types dec).flatMap fun t => t.2.inits

variable {decs types}

/-- **The leaves of the owners of a state read words of the decoders** (Lemmas 14.22 and 14.37):
when the owners are typed,
their leaves follow decoder steps of decoder labels not of list `1`, and the occurrences sit at listed types. -/
theorem leafWords_of_pattern {listOne : ℕ → Bool} {m : MacroState} (typed : m.TypedOccurrences listOne types)
    (owners : m.1.OwnersTyped) (hdecs : ∀ dec, decL dec = true → dec ∈ decs ∧ listOne dec = false)
    (pattern : ∀ v ∈ m.1.2.2, ∀ r, v.1 = .inr r → LeafPatternOf decL leafL r) :
    ∀ v ∈ m.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, leafL c.1 = true →
      m.1.1.word c.2.2 ∈ decoderLeafWords decs types := by
  intro v hv r hr c hc hl
  obtain ⟨c', hc', hdec, hpre⟩ := exists_dec_of_leafPattern r (pattern v hv r hr) (owners v hv r hr).1 c hc hl
  obtain ⟨hmem, hlo⟩ := hdecs c'.1 hdec
  have ht := typed _ (mem_macroTypedCoupons_recipe hv hr hc') hlo
  exact List.mem_flatMap.mpr ⟨c'.1, hmem, List.mem_flatMap.mpr ⟨_, ht, hpre⟩⟩

end Pattern

end SymPlGH.Record.Direct
