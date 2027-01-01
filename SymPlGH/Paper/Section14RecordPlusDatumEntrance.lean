module

public import SymPlGH.Paper.Section14RecordPlusDatumReadings
public import SymPlGH.Paper.Section14RecordKitEntrance

/-!
# The boxes of the entrance read in `ℂ`

A box of the entrance (Lemma 14.21) is an owner recipe over the word program of the fixed recipes of the entrance; in
the datum of the expansion it is the coupon of its recipe at its own words (`entKey`). Read on the wire types of the
kit, at the expansion of an index of the kit word into the indices of its spelled string, the coupon is the recipe
read in `ℂ` (`reading_entBox`); in particular the box `B_f` of a vertex state, the split box `J_j` and the box of an
edge are the boxes of the kit of the entrance (`reading_vbox`, `reading_split`, `reading_edge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open SymPlGH.Decision.Even.Exist
open SymPlGH.Decision.Even.Cert (dimsOf)

theorem expandW_eq_flatWord (wl : ℕ → Word) : ∀ W : Word, expandW wl W = flatWord wl W
  | [] => rfl
  | a :: W => by
      rw [expandW, flatWord_cons, expandW_eq_flatWord wl W]
      rfl

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

local notation "𝕋" => routeTable X (routeTyping X)
local notation "κR" => routeKeyData X (routeTyping X)

/-- **A box of the entrance read on the wire types of the kit**: at an index of the kit word, the coupon of its
recipe is the recipe read in `ℂ` at the expansion of the index. -/
theorem reading_entBox (e : Expr) {Vk : Word}
    {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : keyAt X (routeTyping X) (kitExtra X B V) (entKey X e) [] (flatWord B.wl Vk) = some k)
    (hold : ∀ a ∈ flatWord B.wl Vk, a.1 ∈ (κR).names) :
    NVal.ReadsAs (RingHom.id ℂ) (𝕋).alphabet.dim B.wl
      ⟨[], Vk, fun o _ => (routeLetters X).K.complexEmbedding (Expr.eval (𝕋).alphabet (routeEnt X).fixedWords e
        (expandI (𝕋).alphabet.dim B.wl Vk o) [])⟩ 1
      (couponVal (P := plusDataAt X (routeTyping X) (kitExtra X B V)) k [] (flatWord B.wl Vk)).f := by
  have hw := keyAt_words X (routeTyping X) (kitExtra X B V) h
  have hm := keyAt_mapRep X (routeTyping X) (kitExtra X B V) h
  intro o i ho hi
  cases hi
  have hv : Valid (𝕋).alphabet.dim (flatWord B.wl Vk) (expandI (𝕋).alphabet.dim B.wl Vk o) := by
    rw [← expandW_eq_flatWord]
    exact valid_expandI ho
  have e1 := datumFun_eq_of_mapRep (lo := plusLo X (routeTyping X) (kitExtra X B V)) (D := (𝕋).alphabet.dim) _
    hw.1 hw.2 (plus_fits X (routeTyping X) (kitExtra X B V) (W := []) (fun a ha => absurd ha List.not_mem_nil))
    (plus_fits X (routeTyping X) (kitExtra X B V) hold) hm _ _ hv List.Forall₂.nil
  simp only [couponVal, one_mul, RingHom.id_apply, expandI_nil]
  erw [e1]
  rfl

/-- **The dimensions of the table and of the letters agree on words of old letters.** -/
theorem dimsOf_old {W : Word} (hW : ∀ a ∈ W, a.1 ∈ (𝕋).oldLetters) :
    dimsOf (𝕋).alphabet.dim W = dimsOf (routeLetters X).dim W := by
  unfold dimsOf
  refine List.map_congr_left fun a ha => ?_
  rw [← routeName_dim_key X (routeTyping X) (hW a ha), (routeLetters X).index_keyOf (hW a ha)]

/-- The letters of a wire type of the route kit are old letters. -/
theorem routeBlocks_old (c : ℕ) : ∀ a ∈ routeWl X c, a.1 ∈ (𝕋).oldLetters :=
  fun a ha => (routeBlocks X).old c a ha

/-- **The expansion of an index of two dual wire types.** -/
theorem expandI_two_dual (c₁ c₂ : ℕ) (l₁ l₂ : ℕ) :
    expandI (𝕋).alphabet.dim (routeBlocks X).wl [(c₁, true), (c₂, true)] [l₁, l₂] =
      (unflat (dimsOf (routeLetters X).dim (routeWl X c₁)) l₁).reverse ++
        (unflat (dimsOf (routeLetters X).dim (routeWl X c₂)) l₂).reverse := by
  simp only [expandI, wholeIdx, ↓reduceIte, List.append_nil]
  rw [show (routeBlocks X).wl = routeWl X from rfl, dimsOf_old X (routeBlocks_old X c₁),
    dimsOf_old X (routeBlocks_old X c₂)]

/-- **The box `B_f` of a vertex state** (Lemma 14.21, (E3)): the coupon of its recipe on `W_g^∨ Z_f^∨` read on the
wire types of the kit is the box `B_f` of the kit of the entrance. -/
theorem reading_vbox (s : Bool) {n : ℕ} (hn : n < (routeEnt X).fieldCount s)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.coupons}
    (h : keyAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) (entKey X ((routeEnt X).vnode s n)) []
      (flatWord (routeBlocks X).wl [(strBlock s ((routeEnt X).grade s n), true), (zBlock s n, true)]) = some k) :
    NVal.ReadsAs (RingHom.id ℂ) (𝕋).alphabet.dim (routeBlocks X).wl
      ⟨[], [(strBlock s ((routeEnt X).grade s n), true), (zBlock s n, true)],
        fun o _ => (routeVCoupon X s n).B o⟩ 1
      (couponVal (P := plusDataAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) k []
        (flatWord (routeBlocks X).wl [(strBlock s ((routeEnt X).grade s n), true), (zBlock s n, true)])).f := by
  have base := reading_entBox X (routeBlocks X) (routeBanks X) _ h
    (fun a ha => routeNames_old X (routeTyping X) _ (by
      obtain ⟨b, hb, hab⟩ := List.mem_flatMap.mp ha
      exact flatLetter_old X (routeBlocks X) b a hab))
  intro o i ho hi
  rw [← base o i ho hi]
  obtain ⟨l₁, l₂, rfl⟩ : ∃ l₁ l₂, o = [l₁, l₂] := by
    rcases ho with _ | ⟨_, ho⟩
    rcases ho with _ | ⟨_, ho⟩
    cases ho
    exact ⟨_, _, rfl⟩
  show (routeVCoupon X s n).B [l₁, l₂] = (routeLetters X).K.complexEmbedding (Expr.eval (𝕋).alphabet
    (routeEnt X).fixedWords ((routeEnt X).vnode s n) (expandI (𝕋).alphabet.dim (routeBlocks X).wl
      [(strBlock s ((routeEnt X).grade s n), true), (zBlock s n, true)] [l₁, l₂]) [])
  rw [expandI_two_dual, routeWl_str ((routeEnt X).grade_pos s n) ((routeEnt X).grade_le s n), routeWl_z hn]
  rfl

/-- **The split box `J_j`** (Lemma 14.21): the coupon of its recipe on `W_j W_1^∨ W_{j-1}^∨` read on the wire types of
the kit is the split box of the kit of the entrance. -/
theorem reading_split (s : Bool) {j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ (routeEnt X).N)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.coupons}
    (h : keyAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) (entKey X ((routeEnt X).jn s j)) []
      (flatWord (routeBlocks X).wl [(strBlock s j, false), (strBlock s 1, true),
        (strBlock s (predGrade (routeEnt X).N j), true)]) = some k) :
    NVal.ReadsAs (RingHom.id ℂ) (𝕋).alphabet.dim (routeBlocks X).wl
      ⟨[], [(strBlock s j, false), (strBlock s 1, true), (strBlock s (predGrade (routeEnt X).N j), true)],
        fun o _ => (routeEntKit X).jn s j o⟩ 1
      (couponVal (P := plusDataAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) k []
        (flatWord (routeBlocks X).wl [(strBlock s j, false), (strBlock s 1, true),
          (strBlock s (predGrade (routeEnt X).N j), true)])).f := by
  have base := reading_entBox X (routeBlocks X) (routeBanks X) _ h
    (fun a ha => routeNames_old X (routeTyping X) _ (by
      obtain ⟨b, hb, hab⟩ := List.mem_flatMap.mp ha
      exact flatLetter_old X (routeBlocks X) b a hab))
  have hN : 0 < (routeEnt X).N := by have := (routeEnt X).N_pos; omega
  intro o i ho hi
  rw [← base o i ho hi]
  obtain ⟨l₁, l₂, l₃, rfl⟩ : ∃ l₁ l₂ l₃, o = [l₁, l₂, l₃] := by
    rcases ho with _ | ⟨_, ho⟩
    rcases ho with _ | ⟨_, ho⟩
    rcases ho with _ | ⟨_, ho⟩
    cases ho
    exact ⟨_, _, _, rfl⟩
  show (routeEntKit X).jn s j [l₁, l₂, l₃] = (routeLetters X).K.complexEmbedding (Expr.eval (𝕋).alphabet
    (routeEnt X).fixedWords ((routeEnt X).jn s j) (expandI (𝕋).alphabet.dim (routeBlocks X).wl
      [(strBlock s j, false), (strBlock s 1, true), (strBlock s (predGrade (routeEnt X).N j), true)] [l₁, l₂, l₃]) [])
  simp only [expandI, wholeIdx, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  rw [show (routeBlocks X).wl = routeWl X from rfl, dimsOf_old X (routeBlocks_old X _),
    dimsOf_old X (routeBlocks_old X _), dimsOf_old X (routeBlocks_old X _), routeWl_str h₁ h₂,
    routeWl_str (le_refl 1) (str_one_le (X := X)),
    routeWl_str (predGrade_pos _ _ hN h₁) (predGrade_le _ _ h₂)]
  rfl

/-- **The box of an edge** (Lemma 14.21): the coupon of its recipe on `W_{R,1} W_{L,1}` read on the wire types of the
kit is the box of an edge of the kit of the entrance. -/
theorem reading_edge
    {k : Fin (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.coupons}
    (h : keyAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) (entKey X (routeEnt X).edge) []
      (flatWord (routeBlocks X).wl [(strBlock true 1, false), (strBlock false 1, false)]) = some k) :
    NVal.ReadsAs (RingHom.id ℂ) (𝕋).alphabet.dim (routeBlocks X).wl
      ⟨[], [(strBlock true 1, false), (strBlock false 1, false)], fun o _ => (routeEntKit X).edge o⟩ 1
      (couponVal (P := plusDataAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) k []
        (flatWord (routeBlocks X).wl [(strBlock true 1, false), (strBlock false 1, false)])).f := by
  have base := reading_entBox X (routeBlocks X) (routeBanks X) _ h
    (fun a ha => routeNames_old X (routeTyping X) _ (by
      obtain ⟨b, hb, hab⟩ := List.mem_flatMap.mp ha
      exact flatLetter_old X (routeBlocks X) b a hab))
  intro o i ho hi
  rw [← base o i ho hi]
  obtain ⟨l₁, l₂, rfl⟩ : ∃ l₁ l₂, o = [l₁, l₂] := by
    rcases ho with _ | ⟨_, ho⟩
    rcases ho with _ | ⟨_, ho⟩
    cases ho
    exact ⟨_, _, rfl⟩
  show (routeEntKit X).edge [l₁, l₂] = (routeLetters X).K.complexEmbedding (Expr.eval (𝕋).alphabet
    (routeEnt X).fixedWords (routeEnt X).edge (expandI (𝕋).alphabet.dim (routeBlocks X).wl
      [(strBlock true 1, false), (strBlock false 1, false)] [l₁, l₂]) [])
  simp only [expandI, wholeIdx, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  rw [show (routeBlocks X).wl = routeWl X from rfl, dimsOf_old X (routeBlocks_old X _),
    dimsOf_old X (routeBlocks_old X _), routeWl_str (le_refl 1) (str_one_le (X := X)),
    routeWl_str (le_refl 1) (str_one_le (X := X))]
  rfl

end SymPlGH.Paper.Section14Record
