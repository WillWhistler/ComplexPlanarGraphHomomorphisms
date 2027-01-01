module

public import SymPlGH.Even.Direct.White.WhitePetalFuseState

/-!
# The coupons the fusion writes

Lemma 14.34 (: the coupons of an owner recipe sit at the
types of the table). The fusion of a disk writes, besides the coupons of the nodes of the disk, three kinds of coupons
(`ReplayTable.FoldedExtraction.FuseAtom`): the transport of the current of a vacuum through an old word based at the
source one, on its map type; the adjoint product of the currents of two vacua of one bank; the vacuum coupon of a vacuum
on its flagged current. A predicate holds at every coupon of a recipe (`TriplesIn`) through compositions, juxtapositions
and bends; the recipes the fusion builds from vacua of their banks carry only these coupons
(`ReplayTable.FoldedExtraction.triplesIn_vnormE`, `ReplayTable.FoldedExtraction.triplesIn_pairTransE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **Every coupon of a recipe satisfies `P`.** -/
def TriplesIn (P : ℕ × ℕ × ℕ → Prop) (e : Expr) : Prop := ∀ c ∈ recipeTriples e, P c

section Triples

variable {P : ℕ × ℕ × ℕ → Prop}

/-- The coupons of a composition satisfy `P` when those of both factors do. -/
theorem triplesIn_comp {f g : Expr} : TriplesIn P (.comp f g) ↔ TriplesIn P f ∧ TriplesIn P g := by
  simp only [TriplesIn,recipeTriples,List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (Or.inl hc),fun c hc => h c (Or.inr hc)⟩,fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

/-- The coupons of a tensor satisfy `P` when those of both factors do. -/
theorem triplesIn_tensor {f g : Expr} : TriplesIn P (.tensor f g) ↔ TriplesIn P f ∧ TriplesIn P g := by
  simp only [TriplesIn,recipeTriples,List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (Or.inl hc),fun c hc => h c (Or.inr hc)⟩,fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

/-- An identity has no coupons. -/
theorem triplesIn_identity (w : ℕ) : TriplesIn P (.identity w) := by simp [TriplesIn,recipeTriples]

/-- A cup has no coupons. -/
theorem triplesIn_cup (w : ℕ) : TriplesIn P (.cup w) := by simp [TriplesIn,recipeTriples]

/-- A cap has no coupons. -/
theorem triplesIn_cap (w : ℕ) : TriplesIn P (.cap w) := by simp [TriplesIn,recipeTriples]

/-- A coupon satisfies `P` when its triple does. -/
theorem triplesIn_coupon {l s t : ℕ} : TriplesIn P (.coupon l s t) ↔ P (l,s,t) := by
  simp [TriplesIn,recipeTriples]

/-- Identities of addresses have no coupons. -/
theorem triplesIn_idsE (e₀ : ℕ) : ∀ as : List ℕ, TriplesIn P (idsE e₀ as)
  | [] => triplesIn_identity e₀
  | _ :: as => triplesIn_tensor.mpr ⟨triplesIn_identity _,triplesIn_idsE e₀ as⟩

/-- Rotating past keeps the coupons in `P`. -/
theorem triplesIn_rotPastE {e₀ a a' : ℕ} {us rs : List ℕ} {T J : Expr} (hT : TriplesIn P T) (hJ : TriplesIn P J) :
    TriplesIn P (rotPastE e₀ a a' us rs T J) :=
  triplesIn_comp.mpr ⟨triplesIn_comp.mpr ⟨triplesIn_comp.mpr ⟨triplesIn_tensor.mpr ⟨triplesIn_idsE e₀ us,
    triplesIn_cup a'⟩,triplesIn_tensor.mpr ⟨hT,triplesIn_identity a⟩⟩,triplesIn_tensor.mpr ⟨triplesIn_identity a',
    triplesIn_tensor.mpr ⟨hJ,triplesIn_identity a⟩⟩⟩,triplesIn_tensor.mpr ⟨triplesIn_cap a,
    triplesIn_tensor.mpr ⟨triplesIn_idsE e₀ rs,triplesIn_identity a⟩⟩⟩

/-- Capping keeps the coupons in `P`. -/
theorem triplesIn_capAtE {e₀ a' : ℕ} {ls rs : List ℕ} {J : Expr} (hJ : TriplesIn P J) :
    TriplesIn P (capAtE e₀ a' ls rs J) :=
  triplesIn_comp.mpr ⟨hJ,triplesIn_tensor.mpr ⟨triplesIn_idsE e₀ ls,
    triplesIn_tensor.mpr ⟨triplesIn_cap a',triplesIn_idsE e₀ rs⟩⟩⟩

/-- Bending keeps the coupons in `P`. -/
theorem triplesIn_bendE {e₀ s₁ : ℕ} {is os : List ℕ} {β : Expr} (hβ : TriplesIn P β) :
    TriplesIn P (bendE e₀ s₁ is os β) :=
  triplesIn_comp.mpr ⟨triplesIn_tensor.mpr ⟨triplesIn_idsE e₀ is,hβ⟩,
    triplesIn_tensor.mpr ⟨triplesIn_cap s₁,triplesIn_idsE e₀ os⟩⟩

/-- Inward bending keeps the coupons in `P`. -/
theorem triplesIn_bendInE {e₀ c d : ℕ} {us : List ℕ} {g : Expr} (hg : TriplesIn P g) :
    TriplesIn P (bendInE e₀ c d us g) :=
  triplesIn_comp.mpr ⟨triplesIn_tensor.mpr ⟨triplesIn_idsE e₀ us,triplesIn_cup c⟩,
    triplesIn_tensor.mpr ⟨hg,triplesIn_identity d⟩⟩

/-- Outward bending keeps the coupons in `P`. -/
theorem triplesIn_bendOutE {e₀ c d : ℕ} {vs : List ℕ} {f : Expr} (hf : TriplesIn P f) :
    TriplesIn P (bendOutE e₀ c d vs f) :=
  triplesIn_comp.mpr ⟨triplesIn_tensor.mpr ⟨triplesIn_identity d,hf⟩,
    triplesIn_tensor.mpr ⟨triplesIn_cap c,triplesIn_idsE e₀ vs⟩⟩

/-- Coupons in `P` are in a weaker predicate. -/
theorem TriplesIn.mono {Q : ℕ × ℕ × ℕ → Prop} {e : Expr} (h : TriplesIn P e) (hPQ : ∀ c, P c → Q c) :
    TriplesIn Q e :=
  fun c hc => hPQ c (h c hc)

end Triples

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **A coupon the fusion writes** (Section 14): the transport of the current of a vacuum through an old
word based at the source one that is not empty (the empty word gives the identity), on its map type
`W (M, false) → (M', false) W`, the new current `M'` the first piece of its output word
(Lemma 14.34) and the current `M`
the last piece of its input word (Lemma 14.24); the adjoint product of the currents of two vacua of one bank, on
`(C, false) (L, true) (R, true)`; or the vacuum coupon of a vacuum on its flagged current. -/
def FuseAtom (ws : WordProgram) (c : ℕ × ℕ × ℕ) : Prop :=
  (∃ s, ∃ ω ∈ T.vacua s, ∃ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 W ∧
    c.1 = T.transportLabel ∧ ws.word c.2.1 = W ++ [(X.vacLetter ω,false)] ∧
    ws.word c.2.2 = (X.transported W (X.vacLetter ω),false) :: W ∧ TransportEnds ws c ∧ W ≠ []) ∨
  (∃ s, ∃ ωL ∈ T.vacua s, ∃ ωR ∈ T.vacua s, c.1 = X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL) ∧
    ws.word c.2.1 = [] ∧ ws.word c.2.2 = [(X.productLetter (X.vacLetter ωR) (X.vacLetter ωL),false),
      (X.vacLetter ωL,true),(X.vacLetter ωR,true)]) ∨
  (∃ s, ∃ ω ∈ T.vacua s, c.1 = ω ∧ ws.word c.2.1 = [] ∧ ws.word c.2.2 = [(X.vacLetter ω,true)])

variable {F : FuseAddrs} {ws : WordProgram} {cross : List ℕ}

/-- The optional identity has coupons in `P`. -/
theorem triplesIn_idOpt {P : ℕ × ℕ × ℕ → Prop} (o : Option ℕ) : TriplesIn P (X.idOpt F o) := by
  cases o with
  | none => exact triplesIn_identity _
  | some _ => exact triplesIn_identity _

/-- **The transport of a factor across a crossable word writes a transport coupon** when the word is not empty, and
nothing across the empty word. -/
theorem triplesIn_tauOpt (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool} {o : Option ℕ}
    (h : T.FactorOK s o) : TriplesIn (X.FuseAtom ws) (X.tauOpt F ws x o) := by
  cases o with
  | none => exact triplesIn_identity _
  | some ω =>
    have hω := h ω rfl
    by_cases hX : ws.word x = []
    · rw [X.tauOpt_nil hX]
      exact triplesIn_identity _
    rw [X.tauOpt_of_ne hX]
    obtain ⟨oldX,basedX⟩ := fits.crossOld x hx
    refine triplesIn_bendOutE (triplesIn_bendInE (triplesIn_coupon.mpr ?_))
    exact Or.inl ⟨s,ω,hω,ws.word x,oldX,basedX,rfl,fits.transCut x hx s ω hω,fits.transWord x hx s ω hω,
      ⟨fits.transHead x hx s ω hω,fits.transLast x hx s ω hω⟩,hX⟩

/-- **The transport of the two factors writes transport coupons.** -/
theorem triplesIn_pairTransE (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {fb fa : Option ℕ}
    (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) : TriplesIn (X.FuseAtom ws) (X.pairTransE F ws x fb fa) :=
  triplesIn_comp.mpr ⟨triplesIn_tensor.mpr ⟨X.triplesIn_idOpt _,X.triplesIn_tauOpt fits hx ha⟩,
    triplesIn_tensor.mpr ⟨X.triplesIn_tauOpt fits hx hb,X.triplesIn_idOpt _⟩⟩

/-- **The splitting of a joined factor writes an adjoint product.** -/
theorem triplesIn_vjoinE (fits : T.FuseFits X F ws cross) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) {o : Option ℕ}
    (h : T.FactorOK s o) : TriplesIn (X.FuseAtom ws) (X.vjoinE F ω o) := by
  cases o with
  | none =>
    show TriplesIn _ (X.idOpt F (some ω))
    exact X.triplesIn_idOpt _
  | some ω₂ =>
    have hω₂ := h ω₂ rfl
    refine triplesIn_bendE (triplesIn_coupon.mpr ?_)
    exact Or.inr (Or.inl ⟨s,ω,hω,ω₂,hω₂,rfl,fits.empty,fits.prodWord s ω hω ω₂ hω₂⟩)

/-- **Prepending a factor writes transports and adjoint products.** -/
theorem triplesIn_vprependE (fits : T.FuseFits X F ws cross) {o : Option ℕ} {s : Bool} (ho : T.FactorOK s o)
    {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    TriplesIn (X.FuseAtom ws) (X.vprependE F ws o s fb fa) := by
  cases o with
  | none => exact triplesIn_tensor.mpr ⟨X.triplesIn_idOpt _,X.triplesIn_idOpt _⟩
  | some ω =>
    have hω := ho ω rfl
    cases s with
    | true => exact triplesIn_tensor.mpr ⟨X.triplesIn_vjoinE fits hω hb,X.triplesIn_idOpt _⟩
    | false =>
      exact triplesIn_comp.mpr ⟨triplesIn_tensor.mpr ⟨X.triplesIn_idOpt _,X.triplesIn_vjoinE fits hω ha⟩,
        triplesIn_tensor.mpr ⟨X.triplesIn_tauOpt fits (fits.crossLetter false ω hω) hb,X.triplesIn_idOpt _⟩⟩

/-- **The normalization of factors of their banks writes transports and adjoint products.** -/
theorem triplesIn_vnormE (fits : T.FuseFits X F ws cross) :
    ∀ fs : List (Option ℕ × Bool), FactorsOK T fs → TriplesIn (X.FuseAtom ws) (X.vnormE F ws fs)
  | [], _ => triplesIn_identity _
  | (o,s) :: fs, h => by
    have ih := triplesIn_vnormE fits fs fun p hp => h p (List.mem_cons_of_mem _ hp)
    have hf := X.factorOK_vnormF fits fs fun p hp => h p (List.mem_cons_of_mem _ hp)
    exact triplesIn_comp.mpr ⟨X.triplesIn_vprependE fits (h (o,s) List.mem_cons_self) hf.1 hf.2,
      triplesIn_tensor.mpr ⟨X.triplesIn_idOpt _,ih⟩⟩

/-- **The vacuum of a factor writes a vacuum coupon.** -/
theorem triplesIn_vexprE (fits : T.FuseFits X F ws cross) {s : Bool} {o : Option ℕ} (h : T.FactorOK s o) :
    TriplesIn (X.FuseAtom ws) (X.vexprE F o) := by
  cases o with
  | none => exact triplesIn_identity _
  | some ω =>
    have hω := h ω rfl
    exact triplesIn_coupon.mpr (Or.inr (Or.inr ⟨s,ω,hω,rfl,fits.empty,fits.letter s ω hω true⟩))

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
