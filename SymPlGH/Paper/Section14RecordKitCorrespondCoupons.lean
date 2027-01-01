module

public import SymPlGH.Paper.Section14RecordKitValues
public import SymPlGH.Paper.Section14RecordPlusDatumReadings

/-!
# The fixed tensors of the kit are the coupons of the table (proof of Lemma 14.23)

The fixed tensors of the kit at the matrix of the datum (`recordAlphabet`) are read off the coupons of the datum of
the expansion. This file reads them back on the table of the route: a coupon of the datum that names a key of the
route catalogue has, at the index lists of its strings, the entries of that key in `ℂ` (`couponVal_oldAt`), and a
coupon of the datum that names an added key the entries of the added key (`couponVal_keyAt`). Hence a fixed tensor of
the kit at a label of the table between two strings of wire types is, at the valid indices, the coupon of the label
between the spelled strings at the expanded indices, read in `ℂ` (`recordAlphabet_coupon`); the base vector of a bank
wire type is the vacuum of its bank (`recordKit_base`).

Section 14.10 and the proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Cert (dimsOf)
open SymPlGH.Evaluation.Odd.Record (WordIdx)
open scoped BigOperators Classical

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
  (R : RouteTyping) (ex : List PlusKey)

/-- An assignment of a string of names of the route is an index list of the coordinates of its letters in the datum
of the expansion. -/
theorem exists_idxList_plus {W : Word} (hW : ∀ a ∈ W, a.1 ∈ (routeKeyData X R).names) {o : List ℕ}
    (vo : Valid (routeTable X R).alphabet.dim W o) :
    ∃ y : WordIdx (plusRD X R ex).letterDim (W.map (plusLo X R ex)), idxList _ _ y = o :=
  exists_idxList W (fun a ha => plus_letterDim_lo X R ex (hW a ha)) o vo

/-- **A coupon of the datum of the expansion that names a key of the route catalogue**, between strings of names, has
at their assignments the entries of the key, read in `ℂ`. -/
theorem couponVal_oldAt {key : CouponKey} {u v : Word} {k : Fin (plusRD X R ex).signature.coupons}
    (hk : oldAt X R ex key u v = some k) (hu : ∀ a ∈ u, a.1 ∈ (routeKeyData X R).names)
    (hv : ∀ a ∈ v, a.1 ∈ (routeKeyData X R).names) {o i : List ℕ}
    (vo : Valid (routeTable X R).alphabet.dim v o) (vi : Valid (routeTable X R).alphabet.dim u i) :
    (couponVal (P := plusDataAt X R ex) k u v).f o i =
      (routeLetters X).K.complexEmbedding ((routeKeyData X R).table (T := routeTable X R) key o i) := by
  have hw := oldAt_words X R ex hk
  have hm := oldAt_mapRep X R ex hk
  have e1 := datumFun_eq_of_mapRep (lo := plusLo X R ex) (D := (routeTable X R).alphabet.dim) _ hw.1 hw.2
    (plus_fits X R ex hu) (plus_fits X R ex hv) hm o i vo vi
  simp only [couponVal]
  erw [e1]

/-- **A coupon of the datum of the expansion that names an added key**, between strings of names, has at their
assignments the entries of the added key, read in `ℂ`. -/
theorem couponVal_keyAt {key : PlusKey} {u v : Word} {k : Fin (plusRD X R ex).signature.coupons}
    (hk : Section14Record.keyAt X R ex key u v = some k) (hu : ∀ a ∈ u, a.1 ∈ (routeKeyData X R).names)
    (hv : ∀ a ∈ v, a.1 ∈ (routeKeyData X R).names) {o i : List ℕ}
    (vo : Valid (routeTable X R).alphabet.dim v o) (vi : Valid (routeTable X R).alphabet.dim u i) :
    (couponVal (P := plusDataAt X R ex) k u v).f o i =
      (routeLetters X).K.complexEmbedding (plusTable (routeTable X R) (routeKeyData X R) key o i) := by
  have hw := Section14Record.keyAt_words X R ex hk
  have hm := keyAt_mapRep X R ex hk
  have e1 := datumFun_eq_of_mapRep (lo := plusLo X R ex) (D := (routeTable X R).alphabet.dim) _ hw.1 hw.2
    (plus_fits X R ex hu) (plus_fits X R ex hv) hm o i vo vi
  simp only [couponVal]
  erw [e1]

/-! ## The fixed tensors of the kit -/

variable {X}

/-- The spelled string of a string of wire types is its expansion. -/
theorem kitFlatW_eq (B : KitBlocks X) (V : KitBanks B) (W : Word) :
    (plusCatalogue X B V).flatW W = expandW B.wl W := by
  induction W with
  | nil => rfl
  | cons a W ih =>
      show flatLetter B.wl a ++ (plusCatalogue X B V).flatW W = _
      rw [ih]
      rfl

theorem flatWord_eq (B : KitBlocks X) (W : Word) : flatWord B.wl W = expandW B.wl W := by
  induction W with
  | nil => rfl
  | cons a W ih => rw [flatWord_cons, ih]; rfl

/-- The expansion of a string of wire types is a string of names of the route. -/
theorem expandW_names (B : KitBlocks X) (W : Word) :
    ∀ a ∈ expandW B.wl W, a.1 ∈ (routeKeyData X (routeTyping X)).names :=
  fun a ha => routeNames_old X (routeTyping X) _ (expandW_old B W a ha)

variable (X)

/-- **A fixed tensor of the kit at a label of the table** (Section 14.10): between strings `U`, `W` of wire types whose
expansions carry the label in the catalogue of the route, at valid indices, the coupon of the label of the table
between the expansions at the expanded indices, read in `ℂ`. -/
theorem recordAlphabet_coupon_occ (r t : ℕ) (U W : Word) (hg : gatherOf X t = none) (hent : entRecipe X t = none)
    (hkey : CouponKey.occ t (expandW (routeBlocks X).wl U) (expandW (routeBlocks X).wl W) ∈
      (routeKeyData X (routeTyping X)).keys (T := routeTable X (routeTyping X))) {o i : List ℕ}
    (vo : Valid (recordKit X r).A.dim W o) (vi : Valid (recordKit X r).A.dim U i) :
    (recordKit X r).A.coupon t U W o i = (routeLetters X).K.complexEmbedding
      ((routeTable X (routeTyping X)).alphabet.coupon t (expandW (routeBlocks X).wl U)
        (expandW (routeBlocks X).wl W)
        (expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl W o)
        (expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl U i)) := by
  have hfix : (plusCatalogue X (routeBlocks X) (routeBanks X)).fixed t U W =
      oldAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
        (.occ t (expandW (routeBlocks X).wl U) (expandW (routeBlocks X).wl W))
        (expandW (routeBlocks X).wl U) (expandW (routeBlocks X).wl W) := by
    rw [plusCatalogue_fixed_eq, hg]
    show (match entRecipe X t with | some e => _ | none => _) = _
    rw [hent]
    show oldAt _ _ _ (.occ t (flatWord _ U) (flatWord _ W)) (flatWord _ U) (flatWord _ W) = _
    rw [flatWord_eq, flatWord_eq]
  have hsome : oldAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
      (.occ t (expandW (routeBlocks X).wl U) (expandW (routeBlocks X).wl W))
      (expandW (routeBlocks X).wl U) (expandW (routeBlocks X).wl W) =
      some (oldCoupon X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) _ hkey) := by
    unfold oldAt
    rw [dif_pos ⟨hkey, rfl⟩]
  show (match (plusCatalogue X (routeBlocks X) (routeBanks X)).fixed t U W with
    | some k => (couponVal k ((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW U)
        ((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW W)).f
          (expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl W o)
          (expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl U i)
    | none => 0) = _
  rw [hfix, hsome, kitFlatW_eq, kitFlatW_eq]
  exact couponVal_oldAt X (routeTyping X) _ hsome (expandW_names _ U) (expandW_names _ W)
    (valid_expandI vo) (valid_expandI vi)


/-- **A fixed tensor of the kit at a label of the entrance** (Lemma 14.21): a box of the entrance or its completed map,
between strings `U`, `W` of wire types whose expansions are the words of its recipe, is at valid indices the recipe
at the expanded indices, read in `ℂ`. -/
theorem recordAlphabet_coupon_ent (r t : ℕ) {e : Expr} (he : entRecipe X t = some e) (hmem : entKey X e ∈ entKeys X)
    (U W : Word) (hw : (e.src (routeEnt X).fixedWords, e.tgt (routeEnt X).fixedWords) =
      (expandW (routeBlocks X).wl U, expandW (routeBlocks X).wl W)) {o i : List ℕ}
    (vo : Valid (recordKit X r).A.dim W o) (vi : Valid (recordKit X r).A.dim U i) :
    (recordKit X r).A.coupon t U W o i = (routeLetters X).K.complexEmbedding
      (e.eval (routeTable X (routeTyping X)).alphabet (routeEnt X).fixedWords
        (expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl W o)
        (expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl U i)) := by
  have hk := extra_mem_plusKeys (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X))
    (kitExtra X (routeBlocks X) (routeBanks X)) (entKey_mem_kitExtra X (routeBlocks X) (routeBanks X) hmem)
  have hsome : Section14Record.keyAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) (entKey X e)
      (expandW (routeBlocks X).wl U) (expandW (routeBlocks X).wl W) =
      some (keyCoupon X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) _ hk) := by
    unfold Section14Record.keyAt
    rw [dif_pos ⟨hk, hw⟩]
  have hfix : (plusCatalogue X (routeBlocks X) (routeBanks X)).fixed t U W =
      Section14Record.keyAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) (entKey X e)
        (expandW (routeBlocks X).wl U) (expandW (routeBlocks X).wl W) := by
    rw [plusCatalogue_fixed_eq, gatherOf_none_of_entRecipe X he]
    show (match entRecipe X t with | some e => _ | none => _) = _
    rw [he]
    show Section14Record.keyAt _ _ _ _ (flatWord _ U) (flatWord _ W) = _
    rw [flatWord_eq, flatWord_eq]
  show (match (plusCatalogue X (routeBlocks X) (routeBanks X)).fixed t U W with
    | some k => (couponVal k ((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW U)
        ((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW W)).f
          (expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl W o)
          (expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl U i)
    | none => 0) = _
  rw [hfix, hsome, kitFlatW_eq, kitFlatW_eq]
  exact couponVal_keyAt X (routeTyping X) _ hsome (expandW_names _ U) (expandW_names _ W)
    (valid_expandI vo) (valid_expandI vi)

/-- **A fixed tensor of the kit at the label of a gather map** (proof of Lemma 14.23, juxtaposition): between strings
`U`, `W` of wire types whose expansions are the words of the gather map, at valid indices, the gather map at the
expanded indices, read in `ℂ`. -/
theorem recordAlphabet_coupon_gather (r : ℕ) {oR₁ oL₁ oR₂ oL₂ : Option ℕ} (h₁ : oR₁ ∈ gatherOptVacua X true)
    (h₂ : oL₁ ∈ gatherOptVacua X false) (h₃ : oR₂ ∈ gatherOptVacua X true) (h₄ : oL₂ ∈ gatherOptVacua X false) (U W : Word)
    (hw : ((gatherExpr X oR₁ oL₁ oR₂ oL₂).src (gatherWords X), (gatherExpr X oR₁ oL₁ oR₂ oL₂).tgt (gatherWords X)) =
      (expandW (routeBlocks X).wl U, expandW (routeBlocks X).wl W)) {o i : List ℕ}
    (vo : Valid (recordKit X r).A.dim W o) (vi : Valid (recordKit X r).A.dim U i) :
    (recordKit X r).A.coupon (entGatherTag X oR₁ oL₁ oR₂ oL₂) U W o i = (routeLetters X).K.complexEmbedding
      ((gatherExpr X oR₁ oL₁ oR₂ oL₂).eval (routeTable X (routeTyping X)).alphabet (gatherWords X)
        (expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl W o)
        (expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl U i)) := by
  have hk := extra_mem_plusKeys (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X))
    (kitExtra X (routeBlocks X) (routeBanks X))
    (gatherKey_mem_kitExtra X (routeBlocks X) (routeBanks X) (gatherKey_mem X h₁ h₂ h₃ h₄))
  have hsome : Section14Record.keyAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) (gatherKey X oR₁ oL₁ oR₂ oL₂)
      (expandW (routeBlocks X).wl U) (expandW (routeBlocks X).wl W) =
      some (keyCoupon X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) _ hk) := by
    unfold Section14Record.keyAt
    rw [dif_pos ⟨hk, hw⟩]
  have hfix : (plusCatalogue X (routeBlocks X) (routeBanks X)).fixed (entGatherTag X oR₁ oL₁ oR₂ oL₂) U W =
      Section14Record.keyAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) (gatherKey X oR₁ oL₁ oR₂ oL₂)
        (expandW (routeBlocks X).wl U) (expandW (routeBlocks X).wl W) := by
    rw [plusCatalogue_fixed_eq, gatherOf_tag]
    show Section14Record.keyAt _ _ _ _ (flatWord _ U) (flatWord _ W) = _
    rw [flatWord_eq, flatWord_eq]
  show (match (plusCatalogue X (routeBlocks X) (routeBanks X)).fixed (entGatherTag X oR₁ oL₁ oR₂ oL₂) U W with
    | some k => (couponVal k ((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW U)
        ((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW W)).f
          (expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl W o)
          (expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl U i)
    | none => 0) = _
  rw [hfix, hsome, kitFlatW_eq, kitFlatW_eq]
  exact couponVal_keyAt X (routeTyping X) _ hsome (expandW_names _ U) (expandW_names _ W)
    (valid_expandI vo) (valid_expandI vi)

/-- **The number `1` on the empty string is a fixed tensor of the kit**, at the label `unitTag`. -/
theorem recordKit_unit (r : ℕ) : (recordKit X r).A.coupon (unitTag X) [] [] [] [] = 1 := by
  have hk := extra_mem_plusKeys (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X))
    (kitExtra X (routeBlocks X) (routeBanks X)) (unitKey_mem_kitExtra X (routeBlocks X) (routeBanks X))
  have hsome : Section14Record.keyAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) unitKey [] [] =
      some (keyCoupon X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) _ hk) := by
    unfold Section14Record.keyAt
    rw [dif_pos ⟨hk, rfl⟩]
  have hfix : (plusCatalogue X (routeBlocks X) (routeBanks X)).fixed (unitTag X) [] [] =
      Section14Record.keyAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) unitKey [] [] := by
    rw [plusCatalogue_fixed_eq, gatherOf_unit]
    rfl
  show (match (plusCatalogue X (routeBlocks X) (routeBanks X)).fixed (unitTag X) [] [] with
    | some k => (couponVal k ((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW [])
        ((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW [])).f
          (expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl [] [])
          (expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl [] [])
    | none => 0) = _
  rw [hfix, hsome]
  show (couponVal (P := plusDataAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
    (keyCoupon X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) unitKey hk) [] []).f [] [] = 1
  rw [couponVal_keyAt X (routeTyping X) _ hsome (by simp) (by simp) List.Forall₂.nil List.Forall₂.nil]
  show (routeLetters X).K.complexEmbedding (Expr.eval (routeTable X (routeTyping X)).alphabet [] (.identity 0) [] []) = 1
  simp [Expr.eval]

/-- **The base vector of a bank wire type is the vacuum of its bank** (Lemma 14.13, (B2)). -/
theorem recordKit_base (r b : ℕ) :
    (recordKit X r).base b =
      ⟨[], [(b, false)], fun o i => if i = [] then (routeBanks X).vac (b, false) (o.headD 0) else 0⟩ := rfl

/-- The base vector of a bank wire type at an index of the wire type: the vacuum coupon of its bank, read in `ℂ`. -/
theorem recordKit_base_entry (r : ℕ) {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (a : ℕ) :
    ((recordKit X r).base b).f [a] [] = (routeLetters X).K.complexEmbedding
      ((routeTable X (routeTyping X)).old.coupon ((routeBanks X).vacOf b) []
        [((routeExtraction X).vacLetter ((routeBanks X).vacOf b), true)]
        (unflat (dimsOf (routeLetters X).dim [((routeExtraction X).vacLetter ((routeBanks X).vacOf b), true)]) a)
        []) := by
  show (if ([] : List ℕ) = [] then (routeBanks X).vac (b, false) a else 0) = _
  rw [if_pos rfl]
  show (routeLetters X).K.complexEmbedding ((routeTable X (routeTyping X)).old.coupon _ [] ((routeBlocks X).wl b)
    (unflat (dimsOf (routeLetters X).dim ((routeBlocks X).wl b)) a) []) = _
  rw [(routeBanks X).bankWord s b hb]

/-- **The base vectors of the kit are the vacua of the banks** (Lemma 14.13, (B2)), at the letter `(N, false)` of each
wire type `N`: the base vector goes from the empty string to that letter, with the entries of the vacuum. -/
theorem recordKit_hbase (r : ℕ) (N : ℕ) :
    ((recordKit X r).base N).src = [] ∧ ((recordKit X r).base N).tgt = [(N, false)] ∧
      ∀ a, ((recordKit X r).base N).f [a] [] = (routeBanks X).vac (N, false) a :=
  ⟨rfl, rfl, fun a => by
    show (if ([] : List ℕ) = [] then (routeBanks X).vac (N, false) ([a].headD 0) else 0) = _
    rw [if_pos rfl]; rfl⟩

end Route

end SymPlGH.Paper.Section14RecordKit
