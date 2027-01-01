module

public import SymPlGH.Even.Direct.IslandLive
public import SymPlGH.Even.Direct.OwnerCutStarts
public import SymPlGH.Even.Direct.Replay.ReplayLiveKinds

/-!
# The carried positions and the starts of the nodes read reader variables

See Section 12. The segment of a cut of a cap is one letter,
the letter of the cut (`decoWordAt_cut`).

At the nodes of a state: the carried positions of an owner typed by segments, and of a coupon node, an occurrence of
empty input on its port word, read decorated letters of the program at reader variables of the node expression with
its reads (`coverI_owner`, `coverI_coupon`), and their starts are reader variables (`marksI_owner`, `marksI_coupon`).
These are the node facts of the carried positions and of the starts of the compiled state (`CarriedCover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The carried variables of an owner with cut circles -/

section Readers

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (D : DecoReading R)

include hws

end Readers

/-! ## The nodes of a state -/

/-- Two pointwise relations on the same lists combine into their conjunction. -/
theorem forall₂_and {α β : Type} {r₁ r₂ : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r₁ l₁ l₂ → List.Forall₂ r₂ l₁ l₂ →
      List.Forall₂ (fun a b => r₁ a b ∧ r₂ a b) l₁ l₂
  | _, _, .nil, .nil => .nil
  | _, _, .cons h t, .cons h' t' => .cons ⟨h, h'⟩ (forall₂_and t t')

section Nodes

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (cwOf cvOf : MacroState → MacroVertex → ℕ → List AccTerm)
  (rdOf : MacroState → ℕ × Bool → List Bool) (carries : Fin R.signature.coupons → Bool)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop) (D : DecoReading R)

/-- The expression of an owner with compiled caps is the expression of its recipe with its cuts. -/
theorem nodeExprC_owner (p : MacroState) (v : MacroVertex) (recipe : Recipe) (hrec : v.1 = .inr recipe) :
    nodeExprC NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p)
      (cutCapsOf NT progOf addrOf raOf cutsAtOf p) v =
      recipeC NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) recipe := by
  simp only [nodeExprC, hrec]
  rfl

/-- **The starts of an owner are reader variables** (Lemma 14.34): the carried positions of its recipe but
the returns of its circles whose variables are starts, and the read variables of its strand starts. -/
theorem marksI_owner (p : MacroState) (v : MacroVertex) (recipe : Recipe) (hrec : v.1 = .inr recipe)
    (hlo : D.lo = X.letterOf)
    (hws : ∀ a, ((compressDeco progOf addrOf p).word a).map Prod.fst = (compressWords progOf addrOf p).word a)
    (hW : WordsOK NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p) (compressDeco progOf addrOf p) X
      carries recipe)
    (hA : AtomsOK NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p) (cwOf p v) (cvOf p v) tabV rail
      TableOK recipe 0 0 [])
    (hsrc : recipe.segSrc (segsAt p) (raOf p) = []) (nd : v.2.Nodup) (isStart : ℕ → Bool) :
    ∀ s ∈ startMarks (compressDeco progOf addrOf p) (passCarriedR NT (compressWords progOf addrOf p) (raOf p)
        (cutsAtOf p) (segsAt p) (cwOf p v) (cvOf p v) (compressDeco progOf addrOf p) recipe 0 0 []) isStart ++
      readsMarks (compressDeco progOf addrOf p) (readEnd (compressDeco progOf addrOf p)) v.2
        (nVars (recipeC NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) recipe)) (startPieces progOf addrOf p),
      ∃ a, (CExpr.varKinds (nodeExprReadsC X NT T progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf) p
        v))[s.2]? = some (some a) := by
  have hC := nodeExprC_owner NT T progOf addrOf raOf cutsAtOf p v recipe hrec
  have hl0 : ([] : List AccTerm).length = (recipe.segSrc (segsAt p) (raOf p)).length := by rw [hsrc]; rfl
  intro s hs
  unfold nodeExprReadsC
  rw [show (fun q => X.letterOf ((portWordAt (compressWords progOf addrOf p) q).headD (0, false))) =
    readLetterOf X progOf addrOf p from rfl, hC]
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨e, he, -, rfl⟩ := (mem_startMarks _).mp hs
    have he' := passCarriedR_sub NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p) (cwOf p v)
      (cvOf p v) (compressDeco progOf addrOf p) recipe 0 0 [] e he
    obtain ⟨-, -, -, b, hk⟩ := passCarried_readers NT (compressWords progOf addrOf p) (raOf p)
      (cutsAtOf p) (segsAt p) (compressDeco progOf addrOf p) X carries (cwOf p v) (cvOf p v) tabV rail TableOK hws D
      hlo recipe 0 0 [] hW hA hl0 e he'
    have hlt := (passCarried_vars NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p) (cwOf p v)
      (cvOf p v) tabV rail (compressDeco progOf addrOf p) X carries TableOK hws recipe 0 0 [] hW hA hl0 e he').2
    obtain ⟨tail, htail⟩ := varKinds_withReads (readLetterOf X progOf addrOf p) (readEnd (compressDeco progOf addrOf p))
      (progOf p).length (addrOf p) v.2 (startPieces progOf addrOf p)
      (recipeC NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) recipe)
    refine ⟨b, ?_⟩
    rw [htail, List.getElem?_append_left (by simp only [nVars] at hlt; omega)]
    simpa using hk
  · obtain ⟨st, -, -, hk⟩ := readsMarks_kinds (compressDeco progOf addrOf p) (readLetterOf X progOf addrOf p)
      (readEnd (compressDeco progOf addrOf p)) (progOf p).length (addrOf p) v.2 nd (startPieces progOf addrOf p)
      (recipeC NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) recipe) s hs
    exact ⟨_, hk⟩

/-- The expression of a coupon node not of list `1` is its occurrence. -/
theorem nodeExprC_coupon (p : MacroState) (v : MacroVertex) (l : ℕ) (k : Fin R.signature.coupons) (hl : v.1 = .inl l)
    (hL1 : NT.listOne l = false) (hk : NT.occNode l (rowWord (compressWords progOf addrOf p) (addrOf p) v.2) = some k)
    (capOf : ℕ → CExpr R.signature) :
    nodeExprC NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) capOf v = occExpr k := by
  simp only [nodeExprC, nodeExpr, hl, hL1, hk, Bool.false_eq_true, ↓reduceIte]

/-- The leaving letters of a coupon node are as many as the outputs of its occurrence. -/
theorem length_letterRefs_coupon (p : MacroState) (v : MacroVertex) (k : Fin R.signature.coupons)
    (hout : R.signature.output k = (rowWord (compressWords progOf addrOf p) (addrOf p) v.2).map X.letterOf)
    (ev : AccTerm → R.Perms)
    (hletters : List.Forall₂ (fun q ms => SelWord.letters (DecoSel.den (compressDeco progOf addrOf p) D
      ((segSel (portSegsAt (segsAt p) (addrOf p) q) ms).map ev)) =
        (portWordAt (compressWords progOf addrOf p) (portAt (addrOf p) q)).map X.letterOf) v.2
      (couponMembers (segsAt p) (addrOf p) (rdOf p) v.2)) :
    (letterRefs (compressDeco progOf addrOf p) (v.2.flatMap (portSegsAt (segsAt p) (addrOf p)))
      (couponMembers (segsAt p) (addrOf p) (rdOf p) v.2).flatten).length = (R.signature.output k).length := by
  have hmem := forall₂_couponMembers (segsAt p) (addrOf p) (rdOf p) v.2
  rw [length_letterRefs (compressDeco progOf addrOf p) D _ _ ev,
    den_segSel_flatMap (compressDeco progOf addrOf p) D _ _ v.2 _ (forall₂_flip_length hmem)]
  have := congrArg List.length (letters_zipWith_ports X (compressWords progOf addrOf p) (compressDeco progOf addrOf p)
    D (segsAt p) (addrOf p) ev v.2 _ hletters)
  simp only [List.length_map] at this
  rw [this, hout, List.length_map]

/-- **The starts of a coupon node are reader variables** (Lemma 14.34): the readers of its leaving letters and the read
variables of its strand starts, when it is an occurrence of empty input on its port word. -/
theorem marksI_coupon (p : MacroState) (v : MacroVertex) (l : ℕ) (k : Fin R.signature.coupons) (hl : v.1 = .inl l)
    (hL1 : NT.listOne l = false) (hk : NT.occNode l (rowWord (compressWords progOf addrOf p) (addrOf p) v.2) = some k)
    (hin : R.signature.input k = [])
    (hout : R.signature.output k = (rowWord (compressWords progOf addrOf p) (addrOf p) v.2).map X.letterOf)
    (ev : AccTerm → R.Perms)
    (hletters : List.Forall₂ (fun q ms => SelWord.letters (DecoSel.den (compressDeco progOf addrOf p) D
      ((segSel (portSegsAt (segsAt p) (addrOf p) q) ms).map ev)) =
        (portWordAt (compressWords progOf addrOf p) (portAt (addrOf p) q)).map X.letterOf) v.2
      (couponMembers (segsAt p) (addrOf p) (rdOf p) v.2))
    (nd : v.2.Nodup) :
    ∀ s ∈ (couponNodeMarks NT T progOf addrOf raOf segsAt p v).1,
      ∃ a, (CExpr.varKinds (nodeExprReadsC X NT T progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf) p
        v))[s.2]? = some (some a) := by
  have hC := nodeExprC_coupon NT T progOf addrOf raOf p v l k hl hL1 hk (cutCapsOf NT progOf addrOf raOf cutsAtOf p)
  have hE : nodeExpr NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) v = occExpr k := by
    simp only [nodeExpr, hl, hL1, hk, Bool.false_eq_true, ↓reduceIte]
  have hmem := forall₂_couponMembers (segsAt p) (addrOf p) (rdOf p) v.2
  intro s hs
  unfold nodeExprReadsC
  rw [show (fun q => X.letterOf ((portWordAt (compressWords progOf addrOf p) q).headD (0, false))) =
    readLetterOf X progOf addrOf p from rfl, hC]
  simp only [couponNodeMarks, List.mem_append] at hs
  rcases hs with hs | hs
  · have hv := couponMarks_vars (compressDeco progOf addrOf p) 1 _ s hs
    rw [← length_letterRefs_segDecoWord (compressDeco progOf addrOf p) _ _ (length_flatMap_of_forall₂ _ hmem),
      length_letterRefs_coupon X progOf addrOf segsAt rdOf D p v k hout ev hletters] at hv
    rw [show s.2 = 1 + (s.2 - 1) by omega]
    exact ⟨_, varKinds_coupon k hin _ _ _ _ _ _ (s.2 - 1) (by omega)⟩
  · rw [hE] at hs
    obtain ⟨st, -, -, hk'⟩ := readsMarks_kinds (compressDeco progOf addrOf p) (readLetterOf X progOf addrOf p)
      (readEnd (compressDeco progOf addrOf p)) (progOf p).length (addrOf p) v.2 nd (startPieces progOf addrOf p)
      (occExpr k) s hs
    exact ⟨_, hk'⟩

end Nodes

end SymPlGH.Record.Direct
