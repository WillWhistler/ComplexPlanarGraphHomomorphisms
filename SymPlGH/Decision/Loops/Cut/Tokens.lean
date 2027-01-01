module

public import SymPlGH.Decision.Loops.Cut.Rows
public import SymPlGH.Decision.Loops.Chains

/-!
# Chain lengths from tokens with objects (Section 44)

Section 44. In a `ℂ`-linear monoidal dagger category with orthogonal sums, a type of tokens with
objects (`obj`), duals (`dual`) and edge letters (`lab`) gives the operations of `ChainLengths`: the cut path of
a word of tokens is the product of their objects nested to the right (`listObj`), `X A Y^∨` is
`path X ⊗ (A ⊗ path Y^∨)` with `Y^∨` the reversed word of duals (`dualW`), `P C Q` is `path P ⊗ (C ⊗ path Q)`,
sums are the orthogonal sums of lists (`sumL`), and embeddings are isometries. The unit, associativity and peeling
fields hold by the coherence isomorphisms, which are unitary. That products add the bounds (`chainL`,
`chainR`) and the compression in the proof of the length bound (`split`) hold because `⊗` distributes over
orthogonal sums and a sum of sums is a sum (`RowIso`). The remaining facts are stated for tokens
(`TokenData`): the corner
exchange (Section 44) for one pair of corners around one chain word (`TokenData.exch`), and the insertion
and deletion of a listed relator or a free pair (`TokenData.ins`, `TokenData.del`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Coherence isometries -/

/-- Identities are isometries. -/
theorem isIso_id (X : C) : IsIsometry d (𝟙 X) := by
  simp [IsIsometry, d.adjoint_id]

/-- Associators are isometries. -/
theorem isIso_αh (X Y Z : C) : IsIsometry d (α_ X Y Z).hom := (LetterPassages.isUnitary_assoc_hom X Y Z).1
/-- Inverse associators are isometries. -/
theorem isIso_αi (X Y Z : C) : IsIsometry d (α_ X Y Z).inv := (LetterPassages.isUnitary_assoc_inv X Y Z).1
/-- Left unitors are isometries. -/
theorem isIso_lh (X : C) : IsIsometry d (λ_ X).hom := (LetterPassages.isUnitary_leftUnitor_hom X).1
/-- The inverse left unitor is an isometry. -/
theorem isIso_li (X : C) : IsIsometry d (λ_ X).inv := (LetterPassages.isUnitary_leftUnitor_inv X).1
/-- Right unitors are isometries. -/
theorem isIso_rh (X : C) : IsIsometry d (ρ_ X).hom := (LetterPassages.isUnitary_rightUnitor_hom X).1
/-- Inverse right unitors are isometries. -/
theorem isIso_ri (X : C) : IsIsometry d (ρ_ X).inv := (LetterPassages.isUnitary_rightUnitor_inv X).1

/-- Isometry of a composite of coherence maps, whiskered maps and isometries in the context. -/
macro "isom" : tactic => `(tactic| repeat' (first
  | exact isIso_id _ | exact isIso_αh _ _ _ | exact isIso_αi _ _ _ | exact isIso_lh _ | exact isIso_li _
  | exact isIso_rh _ | exact isIso_ri _ | assumption
  | refine IsIsometry.comp ?_ ?_ | refine IsIsometry.whiskerLeft _ ?_ | refine IsIsometry.whiskerRight ?_ _))

/-! ### Words of objects -/

/-- The reversed word of duals of a word of tokens: the dual of a cut path. -/
def dualW {T : Type*} (dual : T → T) (Y : List T) : List T := (Y.map dual).reverse

/-- The dual of a word with a last token starts with the dual of that token. -/
theorem dualW_concat {T : Type*} (dual : T → T) (Y : List T) (y : T) :
    dualW dual (Y ++ [y]) = dual y :: dualW dual Y := by
  simp [dualW]

/-- The dual word of a concatenation is the concatenation of the dual words in reverse order. -/
theorem dualW_append {T : Type*} (dual : T → T) (X Y : List T) :
    dualW dual (X ++ Y) = dualW dual Y ++ dualW dual X := by
  simp [dualW]

/-- The dual word has the length of the word. -/
theorem length_dualW {T : Type*} (dual : T → T) (Y : List T) : (dualW dual Y).length = Y.length := by
  simp [dualW]

/-- For an involutive dual, taking the dual word twice gives the word back. -/
theorem dualW_dualW {T : Type*} (dual : T → T) (h : ∀ t, dual (dual t) = t) (Y : List T) :
    dualW dual (dualW dual Y) = Y := by
  simp [dualW, List.map_reverse, List.map_map, Function.comp_def, h]

/-- The product of a word of objects split at a concatenation. -/
def listObjAppend {T : Type} (F : T → C) : ∀ X Y : List T, listObj F (X ++ Y) ⟶ listObj F X ⊗ listObj F Y
  | [], _ => (λ_ _).inv
  | x :: X, Y => F x ◁ listObjAppend F X Y ≫ (α_ _ _ _).inv

/-- The identification of the object of a concatenated list is unitary. -/
theorem listObjAppend_unitary {T : Type} (F : T → C) :
    ∀ X Y : List T, IsUnitary d (listObjAppend F X Y)
  | [], _ => LetterPassages.isUnitary_leftUnitor_inv _
  | _ :: X, Y => LetterPassages.isUnitary_comp
      (LetterPassages.isUnitary_whiskerLeft _ (listObjAppend_unitary F X Y))
      (LetterPassages.isUnitary_assoc_inv _ _ _)

/-- The identification of the object of a concatenated list is an isometry. -/
theorem listObjAppend_iso {T : Type} (F : T → C) (X Y : List T) : IsIsometry d (listObjAppend F X Y) :=
  (listObjAppend_unitary F X Y).1

/-- The adjoint of the identification of the object of a concatenated list is an isometry. -/
theorem listObjAppend_adj_iso {T : Type} (F : T → C) (X Y : List T) :
    IsIsometry d (d.adjoint (listObjAppend F X Y)) := by
  unfold IsIsometry; rw [d.adjoint_adjoint]; exact (listObjAppend_unitary F X Y).2

/-! ### Token data -/

variable (d) in
/-- **Tokens with objects** in a `ℂ`-linear monoidal dagger category with orthogonal sums, with the corner
exchange and the insertion and deletion of loops (Section 44), stated for tokens. -/
structure TokenData (g : LoopGraph) (k ℓ : ℕ) where
  /-- Orthogonal sums of finite families (a finite sum of words). -/
  sums : HasOrthSums d
  /-- Occurrences in cut paths. -/
  Tok : Type
  /-- The edge letter of a cut letter; `none` for a chain factor. -/
  lab : Tok → Option g.Letter
  /-- The object of an occurrence. -/
  obj : Tok → C
  /-- The dual occurrence. -/
  dual : Tok → Tok
  lab_dual : ∀ t, lab t = none → lab (dual t) = none
  /-- **The corner exchange** (Section 44): two corners with equal edge letters
  around a chain word `V` embed in a sum of chain words of length at most `|V| + 2`. -/
  exch : ∀ (t t' : Tok) (x : g.Letter) (V : List Tok), lab t = some x → lab t' = some x →
    (∀ v ∈ V, lab v = none) → ∃ Ws : List (List Tok),
      (∀ W ∈ Ws, W.length ≤ V.length + 2 ∧ ∀ w ∈ W, lab w = none) ∧
      RowIso d (listObj obj [t] ⊗ (listObj obj V ⊗ listObj obj [dual t'])) (listObj obj) Ws
  /-- **Insertion** (for the neutral bound): insert `B Z_r B^∨` at a cut whose vertex is fixed by the letters
  of the context. -/
  ins : ∀ (s t : Fin g.nv) (P Q : List Tok) (r : List g.Letter), (r ∈ g.rels ∨ ∃ a, r = [a, g.inv1 a]) →
    edgeStr lab P ++ edgeStr lab Q ≠ [] →
    g.Path s t (edgeStr lab P ++ edgeStr lab Q) → g.Path s t (edgeStr lab P ++ r ++ edgeStr lab Q) →
    ∃ B B' Z : List Tok, (∀ b ∈ B ++ B', lab b = none) ∧ B.length ≤ k - 1 ∧ B'.length ≤ k - 1 ∧
      Z.length ≤ ℓ ∧ edgeStr lab Z = r ∧
      ∃ e : listObj obj (P ++ Q) ⟶ listObj obj (P ++ B ++ Z ++ B' ++ Q), IsIsometry d e
  /-- **Deletion** (for the neutral bound): `H ↪ H B Z_r^∨ B^∨` in its context. -/
  del : ∀ (s t : Fin g.nv) (P H Q : List Tok) (r : List g.Letter), (r ∈ g.rels ∨ ∃ a, r = [a, g.inv1 a]) →
    edgeStr lab H = r → g.Path s t (edgeStr lab P ++ r ++ edgeStr lab Q) →
    g.Path s t (edgeStr lab P ++ edgeStr lab Q) →
    ∃ B Z : List Tok, (∀ b ∈ B, lab b = none) ∧ B.length ≤ k - 1 ∧ Z.length ≤ ℓ ∧ edgeStr lab Z = r ∧
      ∃ e : listObj obj (P ++ H ++ Q) ⟶
          listObj obj P ⊗ ((listObj obj H ⊗ (listObj obj B ⊗ listObj obj (dualW dual (B ++ Z)))) ⊗
            listObj obj Q), IsIsometry d e

namespace TokenData

variable {g : LoopGraph} {k ℓ : ℕ} (T : TokenData d g k ℓ)

/-- The cut path of a word of tokens. -/
abbrev path (X : List T.Tok) : C := listObj T.obj X

/-- `X A Y^∨`. -/
abbrev sand (X : List T.Tok) (A : C) (Y : List T.Tok) : C := T.path X ⊗ (A ⊗ T.path (dualW T.dual Y))

/-- `P C Q`. -/
abbrev ctx (P : List T.Tok) (A : C) (Q : List T.Tok) : C := T.path P ⊗ (A ⊗ T.path Q)

/-- Isometric embeddings. -/
abbrev Emb (_ : TokenData d g k ℓ) (A B : C) : Prop := ∃ e : A ⟶ B, IsIsometry d e

/-- The orthogonal sum of a list. -/
abbrev sum (L : List C) : C := sumL d T.sums L

/-- An object embeds isometrically in a sum of paths exactly when it has an isometric row on those
    words. -/
theorem emb_iff {A : C} {Ws : List (List T.Tok)} :
    T.Emb A (T.sum (Ws.map T.path)) ↔ RowIso d A T.path Ws :=
  emb_sumL_iff T.sums

/-- `P ⊗ (W ⊗ Q)` embeds unitarily in the path `P W Q`. -/
theorem ctx_path (P W Q : List T.Tok) :
    ∃ e : T.path P ⊗ (T.path W ⊗ T.path Q) ⟶ T.path (P ++ W ++ Q), IsIsometry d e := by
  rw [List.append_assoc]
  exact ⟨T.path P ◁ d.adjoint (listObjAppend T.obj W Q) ≫ d.adjoint (listObjAppend T.obj P (W ++ Q)),
    IsIsometry.comp (IsIsometry.whiskerLeft _ (listObjAppend_adj_iso _ _ _)) (listObjAppend_adj_iso _ _ _)⟩

/-- The unit embeds into the sum over the empty path. -/
theorem one_emb : T.Emb (𝟙_ C) (T.sum [T.path []]) := by
  have h : RowIso d (𝟙_ C) T.path [[]] := ⟨[⟨[], 𝟙 _⟩], rfl, by simp [gram, d.adjoint_id]⟩
  exact (T.emb_iff (Ws := [[]])).2 h

/-- The path object of `X` embeds into the sandwich of the unit by `X`. -/
theorem path_eq (X : List T.Tok) : T.Emb (T.path X) (T.sand X (𝟙_ C) []) :=
  ⟨(ρ_ _).inv ≫ _ ◁ (λ_ _).inv, by isom⟩

/-- The empty sandwich of `A` embeds into `A`. -/
theorem sand_nil (A : C) : T.Emb (T.sand [] A []) A :=
  ⟨(λ_ _).hom ≫ (ρ_ A).hom, by isom⟩

/-- A sandwich with last tokens on both sides embeds into the nested sandwich. -/
theorem peel (X Y : List T.Tok) (x y : T.Tok) (A : C) :
    T.Emb (T.sand (X ++ [x]) A (Y ++ [y])) (T.sand X (T.sand [x] A [y]) Y) := by
  show ∃ e : T.path (X ++ [x]) ⊗ (A ⊗ T.path (dualW T.dual (Y ++ [y]))) ⟶ _, IsIsometry d e
  rw [dualW_concat]
  have h1 := listObjAppend_iso (d := d) T.obj X [x]
  exact ⟨listObjAppend T.obj X [x] ▷ _ ≫ (α_ _ _ _).hom ≫
    T.path X ◁ (T.path [x] ◁ (A ◁ (ρ_ _).inv ▷ _) ≫ T.path [x] ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv),
    by isom⟩

/-- A sandwich with a last token on the left embeds into the nested sandwich. -/
theorem peel_l (X Y : List T.Tok) (x : T.Tok) (A : C) :
    T.Emb (T.sand (X ++ [x]) A Y) (T.sand X (T.sand [x] A []) Y) := by
  have h1 := listObjAppend_iso (d := d) T.obj X [x]
  exact ⟨listObjAppend T.obj X [x] ▷ _ ≫ (α_ _ _ _).hom ≫
    T.path X ◁ (T.path [x] ◁ ((ρ_ A).inv ▷ _) ≫ (α_ _ _ _).inv), by isom⟩

/-- A sandwich with a last token on the right embeds into the nested sandwich. -/
theorem peel_r (X Y : List T.Tok) (y : T.Tok) (A : C) :
    T.Emb (T.sand X A (Y ++ [y])) (T.sand X (T.sand [] A [y]) Y) := by
  show ∃ e : T.path X ⊗ (A ⊗ T.path (dualW T.dual (Y ++ [y]))) ⟶ _, IsIsometry d e
  rw [dualW_concat]
  exact ⟨T.path X ◁ ((A ◁ ((ρ_ _).inv ▷ _) ≫ (α_ _ _ _).inv) ≫ (λ_ _).inv ▷ _), by isom⟩

/-- Sandwiching a chain decomposition on the left by an unlabelled token keeps it a chain
    decomposition with words one longer. -/
theorem chainL (t : T.Tok) (A : C) (a : ℕ) (ht : T.lab t = none)
    (h : ∃ Ws : List (List T.Tok), (∀ W ∈ Ws, W.length ≤ a ∧ ∀ w ∈ W, T.lab w = none) ∧
      T.Emb A (T.sum (Ws.map T.path))) :
    ∃ Ws : List (List T.Tok), (∀ W ∈ Ws, W.length ≤ a + 1 ∧ ∀ w ∈ W, T.lab w = none) ∧
      T.Emb (T.sand [t] A []) (T.sum (Ws.map T.path)) := by
  obtain ⟨Ws, hW, hE⟩ := h
  have hr := (T.emb_iff.1 hE).whiskerLeft (T.obj t)
  have hr' : RowIso d (T.sand [t] A []) (fun W => T.obj t ⊗ T.path W) Ws :=
    hr.comp (e := (ρ_ _).hom ▷ _ ≫ _ ◁ (ρ_ A).hom) (by isom)
  refine ⟨Ws.map (t :: ·), ?_, T.emb_iff.2 (hr'.map (t :: ·) (fun _ => 𝟙 _) fun _ _ => isIso_id _)⟩
  intro W hW'
  obtain ⟨W₀, hW₀, rfl⟩ := List.mem_map.1 hW'
  refine ⟨by simpa using (hW W₀ hW₀).1, ?_⟩
  intro w hw
  rcases List.mem_cons.1 hw with rfl | hw
  · exact ht
  · exact (hW W₀ hW₀).2 w hw

/-- Sandwiching a chain decomposition on the right by an unlabelled token keeps it a chain
    decomposition with words one longer. -/
theorem chainR (t : T.Tok) (A : C) (a : ℕ) (ht : T.lab t = none)
    (h : ∃ Ws : List (List T.Tok), (∀ W ∈ Ws, W.length ≤ a ∧ ∀ w ∈ W, T.lab w = none) ∧
      T.Emb A (T.sum (Ws.map T.path))) :
    ∃ Ws : List (List T.Tok), (∀ W ∈ Ws, W.length ≤ a + 1 ∧ ∀ w ∈ W, T.lab w = none) ∧
      T.Emb (T.sand [] A [t]) (T.sum (Ws.map T.path)) := by
  obtain ⟨Ws, hW, hE⟩ := h
  have hr := (T.emb_iff.1 hE).whiskerRight (T.path [T.dual t])
  have hr' : RowIso d (T.sand [] A [t]) (fun W => T.path W ⊗ T.path [T.dual t]) Ws :=
    hr.comp (e := (λ_ _).hom) (by isom)
  refine ⟨Ws.map (· ++ [T.dual t]), ?_, T.emb_iff.2 (hr'.map (· ++ [T.dual t])
    (fun W => d.adjoint (listObjAppend T.obj W [T.dual t])) fun _ _ => listObjAppend_adj_iso _ _ _)⟩
  intro W hW'
  obtain ⟨W₀, hW₀, rfl⟩ := List.mem_map.1 hW'
  refine ⟨by simpa using (hW W₀ hW₀).1, ?_⟩
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · exact (hW W₀ hW₀).2 w hw
  · rw [List.mem_singleton.1 hw]; exact T.lab_dual t ht

/-- Sandwiching a bounded unlabelled object between two tokens with the same label gives an object
    of chain length two more. -/
theorem exch' (t t' : T.Tok) (x : g.Letter) (P : C) (j : ℕ) (ht : T.lab t = some x)
    (ht' : T.lab t' = some x)
    (h : ∃ Ws : List (List T.Tok), (∀ W ∈ Ws, W.length ≤ j ∧ ∀ w ∈ W, T.lab w = none) ∧
      T.Emb P (T.sum (Ws.map T.path))) :
    ∃ Ws : List (List T.Tok), (∀ W ∈ Ws, W.length ≤ j + 2 ∧ ∀ w ∈ W, T.lab w = none) ∧
      T.Emb (T.sand [t] P [t']) (T.sum (Ws.map T.path)) := by
  obtain ⟨Ws, hW, hE⟩ := h
  have hr := ((T.emb_iff.1 hE).whiskerRight (T.path [T.dual t'])).whiskerLeft (T.path [t])
  obtain ⟨Vs, hV, hr'⟩ := hr.bind (fun W : List T.Tok => W.length ≤ j + 2 ∧ ∀ w ∈ W, T.lab w = none) fun W hW' => by
    obtain ⟨Vs, hV, hR⟩ := T.exch t t' x W ht ht' (hW W hW').2
    exact ⟨Vs, fun V hV' => ⟨(hV V hV').1.trans (by have := (hW W hW').1; omega), (hV V hV').2⟩, hR⟩
  exact ⟨Vs, hV, T.emb_iff.2 hr'⟩

/-- A chain decomposition of `A` sandwiched by `P` and `Q` gives one of the sandwich with words
    longer by the sandwich lengths. -/
theorem split (P : List T.Tok) (A : C) (Q : List T.Tok) (c a : ℕ)
    (h : ∃ Ws : List (List T.Tok), (∀ W ∈ Ws, W.length ≤ c ∧ ∀ w ∈ W, T.lab w = none) ∧
      T.Emb A (T.sum (Ws.map T.path)))
    (hs : ∀ W : List T.Tok, (∀ w ∈ W, T.lab w = none) → W.length ≤ c →
      ∃ Ws : List (List T.Tok), (∀ V ∈ Ws, V.length ≤ a ∧ ∀ w ∈ V, T.lab w = none) ∧
        T.Emb (T.path (P ++ W ++ Q)) (T.sum (Ws.map T.path))) :
    ∃ Ws : List (List T.Tok), (∀ V ∈ Ws, V.length ≤ a ∧ ∀ w ∈ V, T.lab w = none) ∧
      T.Emb (T.ctx P A Q) (T.sum (Ws.map T.path)) := by
  obtain ⟨Ws, hW, hE⟩ := h
  have hr := ((T.emb_iff.1 hE).whiskerRight (T.path Q)).whiskerLeft (T.path P)
  obtain ⟨Vs, hV, hr'⟩ := hr.bind (fun V : List T.Tok => V.length ≤ a ∧ ∀ w ∈ V, T.lab w = none) fun W hW' => by
    obtain ⟨Vs, hV, hR⟩ := hs W (hW W hW').2 (hW W hW').1
    obtain ⟨e, he⟩ := T.ctx_path P W Q
    exact ⟨Vs, hV, (T.emb_iff.1 hR).comp he⟩
  exact ⟨Vs, hV, T.emb_iff.2 hr'⟩

/-- **The chain lengths of the tokens** (Section 44). -/
def toChainLengths : ChainLengths.{u, 0} g k ℓ where
  Obj := C
  Tok := T.Tok
  lab := T.lab
  one := 𝟙_ C
  path := T.path
  sand := T.sand
  ctx := T.ctx
  sum := T.sum
  Emb := T.Emb
  emb_refl A := ⟨𝟙 A, isIso_id A⟩
  emb_trans := fun ⟨e, he⟩ ⟨f, hf⟩ => ⟨e ≫ f, he.comp hf⟩
  one_emb := T.one_emb
  path_eq := T.path_eq
  sand_nil := T.sand_nil
  peel := T.peel
  peel_l := T.peel_l
  peel_r := T.peel_r
  chainL := T.chainL
  chainR := T.chainR
  exch := T.exch'
  ins := T.ins
  del := T.del
  split := T.split

/-- The chain lengths of tokens with objects have those tokens. -/
@[simp] theorem toChainLengths_Tok : T.toChainLengths.Tok = T.Tok := rfl
/-- The chain lengths of tokens with objects have their labels. -/
@[simp] theorem toChainLengths_lab : T.toChainLengths.lab = T.lab := rfl

/-- The chain length of the instance: an isometry into an orthogonal sum of chain words. -/
theorem CL_iff {A : C} {a : ℕ} : T.toChainLengths.CL A a ↔
    ∃ Ws : List (List T.Tok), (∀ W ∈ Ws, W.length ≤ a ∧ ∀ w ∈ W, T.lab w = none) ∧ RowIso d A T.path Ws := by
  constructor
  · rintro ⟨Ws, hW, hE⟩; exact ⟨Ws, hW, T.emb_iff.1 hE⟩
  · rintro ⟨Ws, hW, hR⟩; exact ⟨Ws, hW, T.emb_iff.2 hR⟩

end TokenData

end SymPlGH.Decision.Loops.Cut
