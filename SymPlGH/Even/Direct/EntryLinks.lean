module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreProbe
public import SymPlGH.Even.Direct.StrandAgree
public import SymPlGH.Even.Direct.Route.RouteTies
public import SymPlGH.Even.Direct.Route.RouteTypedImage

/-!
# The links of an entry: the strands of a leaf and of a read gate

See Section 14.

The links of a table (`TableAgree`) are a statement about its entry: at a consistent compatible reading the position at
an output letter is the value of its origin, a letter of the input or a reader slot, and the two ends of every link
have the same value (`EntryLinks`). This module proves the links of the two entries of the island cores, the leaf of the
left rail and the read gate of a word, over any datum and with the words of every tensor product rewritten along
equalities (`Bend.castExpr`), as the typed image of an expression at a right lift has them
(`LiftedLetters.typedImage`).

* The leaf (Section 14). The passage of the left rail through a letter is a read cup of the letter, the passage of the
  rail through its dual and a read cap of the letter. The read cup reads one slot at its two legs (`ReadCupFacts`), the
  rail passage keeps the position of the passed letter (`PassLaw`), the read cap reads its input on its diagonal
  (`ReadCapFacts`); so the four slots of the passage and the position of the letter at its output are its position at
  the input (`passFacts_shape`). Passage after passage, the four slots of the letter `j` of a leaf and its position at
  the output are the position of the letter `j + 1` of its input (`leafFacts_step`): the origins `dlOrig` and the links
  `dlSteps` (`entryLinks_leaf`).
* The read gate (Section 14). A gate fold without readers, then reader layers on its far and dual words beside its inner
  port: its far and dual letters leave at the values of their slots, and a compatible read gate has its slots on the
  diagonal of the read cup of its far word (`ReadGateDiag`): the origins `readFoldOrig` and the links `readFoldSteps`
  (`entryLinks_readGate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The compatibility at a node -/

section Split

variable {laws : R.Laws} {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool} {u v w : List (Fin R.letters)}

/-- **The compatibility of a composite that is not a read block** is that of its factors. -/
theorem exprCompat_comp_split {f : OExpr R.signature u v} {g : OExpr R.signature v w}
    {ℓ : Expr.Labels R.Perms R.readerCount (SymPlGH.Evaluation.Odd.Record.Expr.comp f g)} {σ : SelWord R}
    (h₁ : ¬ (Expr.occHead carries f = true ∧ Expr.IsReads g)) (h₂ : ¬ (Expr.IsReads f ∧ Expr.IsCoupon g))
    (h₃ : ¬ (readSlots f = [] ∧ Expr.IsGateReads g)) (h₄ : ¬ Expr.BoundedAfter carries f g)
    (h : ExprCompat laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) ℓ σ) :
    ExprCompat laws couponOut carries f ℓ.2.1 σ ∧
      ExprCompat laws couponOut carries g ℓ.2.2 (outSel couponOut f ℓ.2.1 σ) := by
  simp only [ExprCompat, h₁, h₂, h₃, h₄, ↓reduceIte] at h
  exact h

/-- **The compatibility of an occurrence read at its output**: it does not vanish on the selection at its input. -/
theorem exprCompat_occ_split {f : OExpr R.signature u v} {g : OExpr R.signature v w}
    {ℓ : Expr.Labels R.Perms R.readerCount (SymPlGH.Evaluation.Odd.Record.Expr.comp f g)} {σ : SelWord R}
    (h₁ : Expr.occHead carries f = true ∧ Expr.IsReads g)
    (h : ExprCompat laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) ℓ σ) :
    R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) ℓ * R.selAt laws u (R.posOf σ) ≠ 0 := by
  simp only [ExprCompat, h₁, and_self, ↓reduceIte] at h
  exact h

/-- **The compatibility of a coupon read at its input**: its readers read the input on the diagonal. -/
theorem exprCompat_cap_split {f : OExpr R.signature u v} {g : OExpr R.signature v w}
    {ℓ : Expr.Labels R.Perms R.readerCount (SymPlGH.Evaluation.Odd.Record.Expr.comp f g)} {σ : SelWord R}
    (h₁ : ¬ (Expr.occHead carries f = true ∧ Expr.IsReads g)) (h₂ : Expr.IsReads f ∧ Expr.IsCoupon g)
    (h : ExprCompat laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) ℓ σ) :
    ReadCapDiag f ℓ.2.1 σ := by
  simp only [ExprCompat, h₁, h₂, and_self, ↓reduceIte] at h
  exact h

/-- **The compatibility of a read gate**: its slots are on the diagonal. -/
theorem exprCompat_gate_split {f : OExpr R.signature u v} {g : OExpr R.signature v w}
    {ℓ : Expr.Labels R.Perms R.readerCount (SymPlGH.Evaluation.Odd.Record.Expr.comp f g)} {σ : SelWord R}
    (h₁ : ¬ (Expr.occHead carries f = true ∧ Expr.IsReads g)) (h₂ : ¬ (Expr.IsReads f ∧ Expr.IsCoupon g))
    (h₃ : readSlots f = [] ∧ Expr.IsGateReads g)
    (h : ExprCompat laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) ℓ σ) :
    ReadGateDiag g ℓ.2.2 := by
  simp only [ExprCompat, h₁, h₂, h₃, and_self, ↓reduceIte] at h
  exact h

end Split

/-- A reader layer is not an occurrence. -/
theorem occHead_readsOn (carries : Fin R.signature.coupons → Bool) :
    ∀ ls : List (Fin R.letters), Expr.occHead carries (readsOn (S := R.signature) ls) = false
  | [] => rfl
  | _ :: _ => by
      rw [readsOn, occHead_castSource']
      rfl

/-- The position of an appended selected word past a first part of known length. -/
theorem posOf_append_right_of {s₁ s₂ : SelWord R} {n : ℕ} (h : s₁.length = n) (k : ℕ) :
    R.posOf (s₁ ++ s₂) (n + k) = R.posOf s₂ k := by
  subst h
  exact SymPlGH.Evaluation.Odd.Record.posOf_append_right s₁ s₂ k

/-- The positions of a selected word appended. -/
theorem posList_append (a b : SelWord R) : posList (a ++ b) = posList a ++ posList b :=
  List.map_append

/-- There is one position per letter. -/
theorem length_posList (a : SelWord R) : (posList a).length = a.length :=
  List.length_map _

/-- The position of a selected word at a letter is the entry of its list of positions. -/
theorem posOf_eq_getD_posList (sw : SelWord R) (k : ℕ) : R.posOf sw k = (posList sw).getD k 0 := by
  simp [RecordDatum.posOf, posList, List.getD_eq_getElem?_getD, List.getElem?_map]

/-- The value of a turn slot is the entry of the list of slot values. -/
theorem slotVal_eq_getD {d : ℕ} (t : List (Fin d)) (k : ℕ) : slotVal t k = (t.map Fin.val).getD k 0 := by
  simp [slotVal, List.getD_eq_getElem?_getD, List.getElem?_map]

/-- An identity reads no values. -/
theorem readVals_id {w : List (Fin R.letters)} (ℓ : Expr.Labels R.Perms R.readerCount
    (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) w)) :
    readVals (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) w) ℓ = [] := rfl

/-- An expression without read slots reads no values. -/
theorem readVals_of_readSlots_nil {u v : List (Fin R.letters)} {e : OExpr R.signature u v} (h : readSlots e = [])
    (ℓ : Expr.Labels R.Perms R.readerCount e) : readVals e ℓ = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_readVals, h]; rfl)

/-- Moving the empty selected word gives the empty word. -/
theorem move_nil (t : R.Perms) : SelWord.move t ([] : SelWord R) = [] := rfl

/-- The length of a selected word is the length of its letters. -/
theorem selLength_of_letters {x : SelWord R} {w : List (Fin R.letters)} (h : x.letters = w) : x.length = w.length := by
  have := congrArg List.length h
  simpa [SelWord.letters] using this

/-! ## Words rewritten along equalities -/

section Syntax

variable {n : ℕ} {S : CouponSignature n}

/-- Casting an expression does not change its occurrence head. -/
theorem occHead_castExpr (carries : Fin S.coupons → Bool) {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (e : OExpr S u v) : Expr.occHead carries (Bend.castExpr hu hv e) = Expr.occHead carries e := by
  subst hu hv
  rfl

/-- Casting an expression does not change whether it is a read. -/
theorem isReads_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : OExpr S u v) :
    Expr.IsReads (Bend.castExpr hu hv e) ↔ Expr.IsReads e := by
  subst hu hv
  exact Iff.rfl

/-- Casting an expression does not change whether it is a coupon. -/
theorem isCoupon_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : OExpr S u v) :
    Expr.IsCoupon (Bend.castExpr hu hv e) ↔ Expr.IsCoupon e := by
  subst hu hv
  exact Iff.rfl

/-- Casting an expression does not change whether it is a gate read. -/
theorem isGateReads_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : OExpr S u v) :
    Expr.IsGateReads (Bend.castExpr hu hv e) ↔ Expr.IsGateReads e := by
  subst hu hv
  exact Iff.rfl

/-- A reader layer of a read gate whose second arm is rewritten along equalities of its words. -/
theorem isGateReads_tensor_castExpr {u₁ v₁ u v u' v' : List (Fin n)} (g₁ : OExpr S u₁ v₁) (hu : u = u')
    (hv : v = v') (e : OExpr S u v) :
    Expr.IsGateReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor g₁ (Bend.castExpr hu hv e)) ↔
      Expr.IsGateReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor g₁ e) := by
  subst hu hv
  exact Iff.rfl

/-- Casting an expression does not change its read slots. -/
theorem readSlots_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : OExpr S u v) :
    readSlots (Bend.castExpr hu hv e) = readSlots e := by
  subst hu hv
  rfl

/-- A tensor product rewritten along equalities of its words is not an occurrence. -/
theorem occHead_castTensor (carries : Fin S.coupons → Bool) {u v u' v' U V : List (Fin n)} (hu : u ++ u' = U)
    (hv : v ++ v' = V) (f : OExpr S u v) (g : OExpr S u' v') :
    Expr.occHead carries (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g)) = false := by
  rw [occHead_castExpr]
  rfl

/-- Casting an expression does not change whether it is a bounded layer. -/
theorem isBoundedLayer_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : OExpr S u v) :
    Expr.IsBoundedLayer (Bend.castExpr hu hv e) ↔ Expr.IsBoundedLayer e := by
  subst hu hv
  exact Iff.rfl

/-- A tensor product with an identity as first arm, rewritten along equalities of its words, is not a bounded layer. -/
theorem not_isBoundedLayer_castTensor_id {W u' v' U V : List (Fin n)} (hu : W ++ u' = U) (hv : W ++ v' = V)
    (g : OExpr S u' v') :
    ¬ Expr.IsBoundedLayer (Bend.castExpr hu hv
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W) g)) := fun h =>
  ((isBoundedLayer_castExpr hu hv _).mp h).1

/-- A tensor product rewritten along equalities of its words is not a coupon. -/
theorem not_isCoupon_castTensor {u v u' v' U V : List (Fin n)} (hu : u ++ u' = U) (hv : v ++ v' = V)
    (f : OExpr S u v) (g : OExpr S u' v') :
    ¬ Expr.IsCoupon (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g)) := fun h =>
  (isCoupon_castExpr hu hv _).mp h

/-- The reader slots of a tensor product rewritten along equalities of its words: those of its two arms. -/
theorem length_readSlots_castTensor {u v u' v' U V : List (Fin n)} (hu : u ++ u' = U) (hv : v ++ v' = V)
    (f : OExpr S u v) (g : OExpr S u' v') :
    (readSlots (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g))).length =
      (readSlots f).length + (readSlots g).length := by
  rw [readSlots_castExpr]
  simp [readSlots]

end Syntax

section CastFacts

variable (laws : R.Laws) (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)

/-- **A tensor product with its words rewritten along equalities** reads as the tensor product of its arms: the labels
of the arms, the consistency, the top label, the slot values, the output selected word and the compatibility. -/
theorem castTensor_facts {u v u' v' U V : List (Fin R.letters)} (hu : u ++ u' = U) (hv : v ++ v' = V)
    (f : OExpr R.signature u v) (g : OExpr R.signature u' v')
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g))) :
    ∃ (ℓf : Expr.Labels R.Perms R.readerCount f) (ℓg : Expr.Labels R.Perms R.readerCount g),
      (R.ConsistentNode laws (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g)) ℓ →
        R.ConsistentNode laws f ℓf ∧ R.ConsistentNode laws g ℓg ∧
          R.topLabel (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g)) ℓ =
            R.topLabel f ℓf * R.topLabel g ℓg) ∧
      readVals (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g)) ℓ =
        readVals f ℓf ++ readVals g ℓg ∧
      (∀ σ, outSel couponOut (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g)) ℓ σ =
        outSel couponOut f ℓf (SelWord.move (R.topLabel g ℓg) (σ.take u.length)) ++
          outSel couponOut g ℓg (σ.drop u.length)) ∧
      ∀ σ, ExprCompat laws couponOut carries (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g)) ℓ
          σ →
        ExprCompat laws couponOut carries f ℓf (SelWord.move (R.topLabel g ℓg) (σ.take u.length)) ∧
          ExprCompat laws couponOut carries g ℓg (σ.drop u.length) := by
  subst hu hv
  exact ⟨ℓ.2.1, ℓ.2.2, fun h => h, rfl, fun _ => rfl, fun _ h => h⟩

end CastFacts

/-! ## The facts of the pieces of a leaf -/

section Facts

variable (laws : R.Laws) (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)

/-- **A read cup reads one slot at its two legs** and outputs its two slots: at a consistent compatible labelling its
two slots are equal and are the positions of its two output letters. -/
def ReadCupFacts {v : List (Fin R.letters)} (e : OExpr R.signature [] v) : Prop :=
  ∀ ℓ, R.ConsistentNode laws e ℓ → ExprCompat laws couponOut carries e ℓ [] →
    (readVals e ℓ).getD 0 0 = (readVals e ℓ).getD 1 0 ∧
      R.posOf (outSel couponOut e ℓ []) 0 = (readVals e ℓ).getD 0 0 ∧
      R.posOf (outSel couponOut e ℓ []) 1 = (readVals e ℓ).getD 1 0

/-- **A passage keeps the position of the passed letter** (Lemma 14.34): at a consistent labelling the letter at the
second output carries the position of the first input. -/
def PassLaw {u v : List (Fin R.letters)} (e : OExpr R.signature u v) : Prop :=
  ∀ ℓ (su : SelWord R), su.letters = u → R.ConsistentNode laws e ℓ →
    R.posOf (outSel couponOut e ℓ su) 1 = R.posOf su 0

/-- **A read cap reads its input on its diagonal** (Section 14): at a consistent compatible labelling its two slots are
the positions of its two input letters, and they are equal. -/
def ReadCapFacts {u : List (Fin R.letters)} (e : OExpr R.signature u []) : Prop :=
  ∀ ℓ (σ : SelWord R), σ.letters = u → R.ConsistentNode laws e ℓ → ExprCompat laws couponOut carries e ℓ σ →
    (readVals e ℓ).getD 0 0 = R.posOf σ 0 ∧ (readVals e ℓ).getD 1 0 = R.posOf σ 1 ∧
      (readVals e ℓ).getD 0 0 = (readVals e ℓ).getD 1 0

/-- **The strand of a letter through a passage of the rail** (Lemmas 14.34 and 14.37): at a consistent compatible
labelling the four slots of the passage and the position of the letter at its output are the position of the letter at
its input. -/
def PassFacts {u v : List (Fin R.letters)} (e : OExpr R.signature u v) : Prop :=
  ∀ ℓ (σ : SelWord R), σ.letters = u → R.ConsistentNode laws e ℓ → ExprCompat laws couponOut carries e ℓ σ →
    (readVals e ℓ).getD 0 0 = R.posOf σ 1 ∧ (readVals e ℓ).getD 1 0 = R.posOf σ 1 ∧
      (readVals e ℓ).getD 2 0 = R.posOf σ 1 ∧ (readVals e ℓ).getD 3 0 = R.posOf σ 1 ∧
      R.posOf (outSel couponOut e ℓ σ) 0 = R.posOf σ 1

/-- **The strands of the letters through a leaf** (Lemmas 14.34 and 14.37): at a consistent compatible labelling the
four slots of the letter `j` and its position at the output are the position of the letter `j + 1` of the input. -/
def LeafFacts {u v : List (Fin R.letters)} (e : OExpr R.signature u v) : Prop :=
  ∀ ℓ (σ : SelWord R), σ.letters = u → R.ConsistentNode laws e ℓ → ExprCompat laws couponOut carries e ℓ σ →
    ∀ j < v.length,
      (readVals e ℓ).getD (4 * j) 0 = R.posOf σ (j + 1) ∧ (readVals e ℓ).getD (4 * j + 1) 0 = R.posOf σ (j + 1) ∧
        (readVals e ℓ).getD (4 * j + 2) 0 = R.posOf σ (j + 1) ∧
        (readVals e ℓ).getD (4 * j + 3) 0 = R.posOf σ (j + 1) ∧
        R.posOf (outSel couponOut e ℓ σ) j = R.posOf σ (j + 1)

/-- **A reader layer outputs its slot values**: it is a reader layer, its output selected word carries the values of
its slots at every input with its letters, and it has one slot for every letter. -/
def ReadLayerFacts {u v : List (Fin R.letters)} (e : OExpr R.signature u v) : Prop :=
  Expr.IsReads e ∧ (∀ ℓ (x : SelWord R), x.letters = u → posList (outSel couponOut e ℓ x) = readVals e ℓ) ∧
    (readSlots e).length = u.length

end Facts

/-- The readers on a word output their slot values. -/
theorem readLayerFacts_readsOn (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
    (ls : List (Fin R.letters)) : ReadLayerFacts couponOut (readsOn (S := R.signature) ls) := by
  refine ⟨isReads_readsOn ls, fun ℓ x hx => ?_, by rw [readSlots_readsOn, length_readsSlots]⟩
  rw [outSel_readsOn_append couponOut ls ℓ x, List.drop_eq_nil_of_le (le_of_eq (selLength_of_letters hx)),
    List.append_nil, posList_outSel_readsOn_nil]

/-- A leaf without letters has no strands to carry. -/
theorem leafFacts_nil (laws : R.Laws) (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
    (carries : Fin R.signature.coupons → Bool) {u : List (Fin R.letters)} (e : OExpr R.signature u []) :
    LeafFacts laws couponOut carries e :=
  fun _ _ _ _ _ j hj => absurd hj (Nat.not_lt_zero j)

/-! ## The origins and links of an entry -/

/-- **The value of an origin of an entry** at the slot values `rv` and the input `σ`: a letter of the input at its
position, a reader slot at its value. -/
def PosSrc.valE (rv : List ℕ) (σ : SelWord R) : PosSrc → ℕ
  | .inp j => R.posOf σ j
  | .turn i => rv.getD i 0
  | .var _ => 0
  | .occOut => 0

/-- **The origins an entry may use**: its input letters and its reader slots. -/
def EntrySrcOK {u v : List (Fin R.letters)} (e : OExpr R.signature u v) : PosSrc → Prop
  | .var _ => False
  | .turn i => i < (readSlots e).length
  | .inp j => j < u.length
  | .occOut => True

section Links

variable (laws : R.Laws) (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)

/-- **The links of an entry** (Lemma 14.34): its origins and links use its input letters and its reader slots, no link
ends at the output of an occurrence, and at a consistent compatible labelling the position at an output letter whose
origin is not the output of an occurrence is the value of the origin, and the two ends of every link have the same
value. -/
def EntryLinks {u v : List (Fin R.letters)} (e : OExpr R.signature u v) (orig : List PosSrc)
    (steps : List (PosSrc × PosSrc)) : Prop :=
  orig.length = v.length ∧ (∀ o ∈ orig, EntrySrcOK e o) ∧
    (∀ p ∈ steps, EntrySrcOK e p.1 ∧ EntrySrcOK e p.2 ∧ p.1 ≠ .occOut ∧ p.2 ≠ .occOut) ∧
    ∀ ℓ (σ : SelWord R), σ.letters = u → R.ConsistentNode laws e ℓ → ExprCompat laws couponOut carries e ℓ σ →
      (∀ k < v.length, orig.getD k .occOut ≠ .occOut →
        R.posOf (outSel couponOut e ℓ σ) k = (orig.getD k .occOut).valE (readVals e ℓ) σ) ∧
      ∀ p ∈ steps, p.1.valE (readVals e ℓ) σ = p.2.valE (readVals e ℓ) σ

/-- Casting the source does not change the entry links. -/
theorem entryLinks_castSource {u u' v : List (Fin R.letters)} (h : u = u') (e : OExpr R.signature u v)
    (orig : List PosSrc) (steps : List (PosSrc × PosSrc)) :
    EntryLinks laws couponOut carries (castSource h e) orig steps ↔ EntryLinks laws couponOut carries e orig steps := by
  subst h
  exact Iff.rfl

/-- Casting the target does not change the entry links. -/
theorem entryLinks_castTarget {u v v' : List (Fin R.letters)} (h : v = v') (e : OExpr R.signature u v)
    (orig : List PosSrc) (steps : List (PosSrc × PosSrc)) :
    EntryLinks laws couponOut carries (castTarget h e) orig steps ↔ EntryLinks laws couponOut carries e orig steps := by
  subst h
  exact Iff.rfl

end Links

/-! ## The origins and links of a read gate and of a leaf -/

/-- **The origins at the output of a read gate** of a word of `m` letters with an inner port of `k` letters: its far
letters at their own turn slots, its inner port at outputs of occurrences, its dual letters at the turn slots after the
far ones. -/
def readFoldOrig (m k : ℕ) : List PosSrc :=
  (List.range m).map PosSrc.turn ++ (List.replicate k PosSrc.occOut ++ (List.range m).map fun j => PosSrc.turn (m + j))

/-- The original positions of a read fold have `m + (k + m)` entries. -/
theorem length_readFoldOrig (m k : ℕ) : (readFoldOrig m k).length = m + (k + m) := by
  simp [readFoldOrig]

/-- **The links of a read gate** of a word of `m` letters: the turn slot of every far letter with the turn slot of its
dual letter, the bend of the strand through its gate (Lemma 14.37), in the order of the read cup of the far word. -/
def readFoldSteps (m : ℕ) : List (PosSrc × PosSrc) :=
  (List.range m).map fun j => (PosSrc.turn j, PosSrc.turn (m + m - 1 - j))

/-- **An origin of a read gate is a turn slot or the output of an occurrence**: a turn slot of a far letter at its own
index, of a dual letter at its index past the inner port. -/
theorem readFoldOrig_getD (m k i : ℕ) :
    (readFoldOrig m k).getD i .occOut = .occOut ∨
      (i < m ∧ (readFoldOrig m k).getD i .occOut = .turn i) ∨
      (m + k ≤ i ∧ i < m + k + m ∧ (readFoldOrig m k).getD i .occOut = .turn (m + (i - (m + k)))) := by
  unfold readFoldOrig
  rcases Nat.lt_or_ge i m with h₁ | h₁
  · right; left
    refine ⟨h₁, ?_⟩
    rw [List.getD_append _ _ _ _ (by simpa using h₁)]
    simp [List.getD_eq_getElem?_getD, h₁]
  rw [List.getD_append_right _ _ _ _ (by simpa using h₁)]
  simp only [List.length_map, List.length_range]
  rcases Nat.lt_or_ge (i - m) k with h₂ | h₂
  · left
    rw [List.getD_append _ _ _ _ (by simpa using h₂)]
    simp [List.getD_eq_getElem?_getD, h₂]
  rw [List.getD_append_right _ _ _ _ (by simpa using h₂)]
  simp only [List.length_replicate]
  rcases Nat.lt_or_ge (i - m - k) m with h₃ | h₃
  · right; right
    refine ⟨by omega, by omega, ?_⟩
    simp [List.getD_eq_getElem?_getD, h₃]
    omega
  · left
    simp [List.getD_eq_getElem?_getD, h₃]

/-- At an origin of a read gate that is a turn slot, the positions of the far letters, the inner port and the dual
letters read the list of slot values of the far and the dual letters. -/
theorem getD_readFoldOrig_turn (rv₁ mid rv₃ : List ℕ) {m k i o : ℕ} (h₁ : rv₁.length = m) (hm : mid.length = k)
    (ho : (readFoldOrig m k).getD i .occOut = .turn o) :
    (rv₁ ++ (mid ++ rv₃)).getD i 0 = (rv₁ ++ rv₃).getD o 0 := by
  rcases readFoldOrig_getD m k i with h | ⟨hi, h⟩ | ⟨hi₁, hi₂, h⟩
  · rw [h] at ho
    cases ho
  · rw [h] at ho
    cases ho
    have a : i < rv₁.length := by omega
    rw [List.getD_append _ _ _ _ a, List.getD_append _ _ _ _ a]
  · rw [h] at ho
    cases ho
    have a₁ : rv₁.length ≤ i := by omega
    have a₂ : mid.length ≤ i - rv₁.length := by omega
    have a₃ : rv₁.length ≤ m + (i - (m + k)) := by omega
    rw [List.getD_append_right _ _ _ _ a₁, List.getD_append_right _ _ _ _ a₂, List.getD_append_right _ _ _ _ a₃]
    congr 1
    omega

/-- **The origins at the output of a leaf of `m` letters**: every letter at the slot of its read cup. -/
def dlOrig (m : ℕ) : List PosSrc := (List.range m).map fun j => PosSrc.turn (4 * j)

/-- **The links of a leaf of `m` letters**: the strand of the letter `j` through the slots of its read cup, the rail
passage, the slots of its read cap, to the letter `j` of the input after the rail. -/
def dlSteps (m : ℕ) : List (PosSrc × PosSrc) :=
  (List.range m).flatMap fun j => [(PosSrc.turn (4 * j), PosSrc.turn (4 * j + 1)),
    (PosSrc.turn (4 * j + 1), PosSrc.turn (4 * j + 2)), (PosSrc.turn (4 * j + 2), PosSrc.turn (4 * j + 3)),
    (PosSrc.turn (4 * j + 3), PosSrc.inp (j + 1))]

section Shapes

variable {laws : R.Laws} {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}

/-- **The links of a read gate** (Lemmas 14.34 and 14.37): a gate fold `F` without readers that is not an occurrence,
then reader layers on its far and dual words beside the identity of its inner port, the words of the tensor products
rewritten along equalities. Its far letters have their own turn slots as origins, its dual letters the turn slots after
them and its inner port the outputs of occurrences, and the slot of every far letter is linked to the slot of its dual
letter. -/
theorem entryLinks_readGate
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {Q uf ud I U₂ U₂' G₁ G₂ : List (Fin R.letters)} {F : OExpr R.signature Q G₁}
    {Rf : OExpr R.signature uf uf} {Rd : OExpr R.signature ud ud}
    (c : I ++ ud = U₂) (d : I ++ ud = U₂') (a : uf ++ U₂ = G₁) (b : uf ++ U₂' = G₂)
    (hFR : readSlots F = []) (hFocc : Expr.occHead carries F = false) (hRf : ReadLayerFacts couponOut Rf)
    (hRd : ReadLayerFacts couponOut Rd) (hm : uf.length = ud.length) :
    EntryLinks laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp F
        (Bend.castExpr a b (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rf
          (Bend.castExpr c d (SymPlGH.Evaluation.Odd.Record.Expr.tensor
            (SymPlGH.Evaluation.Odd.Record.Expr.id I) Rd)))))
      (readFoldOrig uf.length I.length) (readFoldSteps uf.length) := by
  have hG₂ : G₂.length = uf.length + (I.length + ud.length) := by
    rw [← b, ← d, List.length_append, List.length_append]
  -- the reader slots
  have hR : (readSlots (SymPlGH.Evaluation.Odd.Record.Expr.comp F
      (Bend.castExpr a b (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rf
        (Bend.castExpr c d (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.id I) Rd)))))).length = uf.length + uf.length := by
    have h₁ := length_readSlots_castTensor a b Rf (Bend.castExpr c d (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) I) Rd))
    have h₂ := length_readSlots_castTensor c d (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) I) Rd
    simp only [readSlots, List.length_append, List.length_map, hFR, List.length_nil, zero_add] at h₁ h₂ ⊢
    rw [h₁, h₂, hRf.2.2, hRd.2.2, hm]
  -- the slot values and the positions at the output
  have hslots : ∀ ℓ : Expr.Labels R.Perms R.readerCount (SymPlGH.Evaluation.Odd.Record.Expr.comp F
      (Bend.castExpr a b (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rf
        (Bend.castExpr c d (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id I) Rd))))),
      ∃ (ℓf : Expr.Labels R.Perms R.readerCount Rf) (ℓd : Expr.Labels R.Perms R.readerCount Rd),
        readVals (SymPlGH.Evaluation.Odd.Record.Expr.comp F
          (Bend.castExpr a b (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rf
            (Bend.castExpr c d (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id I)
              Rd))))) ℓ = readVals Rf ℓf ++ readVals Rd ℓd ∧
        readVals (Bend.castExpr a b (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rf
          (Bend.castExpr c d (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id I) Rd))))
            ℓ.2.2 = readVals Rf ℓf ++ readVals Rd ℓd ∧
        ∀ x : SelWord R, x.letters = G₁ →
          ∃ mid : List ℕ, mid.length = I.length ∧
            posList (outSel couponOut (Bend.castExpr a b (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rf
              (Bend.castExpr c d (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id I)
                Rd)))) ℓ.2.2 x) = readVals Rf ℓf ++ (mid ++ readVals Rd ℓd) := by
    intro ℓ
    obtain ⟨ℓf, ℓ₂, -, hrv, hout, -⟩ := castTensor_facts laws couponOut carries a b Rf _ ℓ.2.2
    obtain ⟨ℓI, ℓd, -, hrv₂, hout₂, -⟩ := castTensor_facts laws couponOut carries c d _ Rd ℓ₂
    have hrvG : readVals (Bend.castExpr a b (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rf
        (Bend.castExpr c d (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id I) Rd))))
          ℓ.2.2 = readVals Rf ℓf ++ readVals Rd ℓd := by
      rw [hrv, hrv₂, readVals_id, List.nil_append]
    refine ⟨ℓf, ℓd, ?_, hrvG, fun x hx => ?_⟩
    · change readVals F ℓ.2.1 ++ _ = _
      rw [readVals_of_readSlots_nil hFR, List.nil_append, hrvG]
    · have hx₁ : SelWord.letters (SelWord.move (R.topLabel (Bend.castExpr c d
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id I) Rd)) ℓ₂)
            (x.take uf.length)) = uf := by
        rw [SelWord.letters_move, SelWord.letters_take, hx, ← a, List.take_left' rfl]
      have hx₃ : SelWord.letters ((x.drop uf.length).drop I.length) = ud := by
        rw [SelWord.letters_drop, SelWord.letters_drop, hx, ← a, List.drop_left' rfl, ← c, List.drop_left' rfl]
      refine ⟨posList (SelWord.move (R.topLabel Rd ℓd) ((x.drop uf.length).take I.length)), ?_, ?_⟩
      · have hxl : x.length = uf.length + (I.length + ud.length) := by
          rw [selLength_of_letters hx, ← a, ← c, List.length_append, List.length_append]
        rw [length_posList, length_move_sel, List.length_take, List.length_drop]
        omega
      · rw [hout x, hout₂ (x.drop uf.length), posList_append, posList_append, hRf.2.1 ℓf _ hx₁,
          hRd.2.1 ℓd _ hx₃]
        rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [length_readFoldOrig, hG₂, hm]
  · intro o ho
    simp only [readFoldOrig, List.mem_append, List.mem_map, List.mem_range, List.mem_replicate] at ho
    rcases ho with ⟨j, hj, rfl⟩ | ⟨-, rfl⟩ | ⟨j, hj, rfl⟩
    · show j < _
      rw [hR]
      omega
    · trivial
    · show uf.length + j < _
      rw [hR]
      omega
  · intro p hp
    simp only [readFoldSteps, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    refine ⟨?_, ?_, by simp, by simp⟩
    · show j < _
      rw [hR]
      omega
    · show uf.length + uf.length - 1 - j < _
      rw [hR]
      omega
  · intro ℓ σ hσ _ hE
    obtain ⟨ℓf, ℓd, hrv, hrvG, hpos⟩ := hslots ℓ
    have hlf : (readVals Rf ℓf).length = uf.length := by rw [length_readVals, hRf.2.2]
    have hld : (readVals Rd ℓd).length = uf.length := by rw [length_readVals, hRd.2.2, hm]
    -- the diagonal of the read gate
    have hG : Expr.IsGateReads (Bend.castExpr a b (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rf
        (Bend.castExpr c d (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) I) Rd)))) :=
      (isGateReads_castExpr a b _).mpr ((isGateReads_tensor_castExpr Rf c d
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) I) Rd)).mpr
          ⟨hRf.1, hRd.1⟩)
    have hgate := exprCompat_gate_split (by rw [hFocc]; simp) (fun h => not_isCoupon_castTensor a b _ _ h.2)
      ⟨hFR, hG⟩ hE
    unfold ReadGateDiag at hgate
    rw [hrvG, List.length_append, hlf, hld, show (uf.length + uf.length) / 2 = uf.length by omega] at hgate
    refine ⟨fun k _ hne => ?_, fun p hp => ?_⟩
    · obtain ⟨mid, hmid, hp⟩ := hpos (outSel couponOut F ℓ.2.1 σ) (letters_outSel couponLetters F ℓ.2.1 σ hσ)
      have ho : ∃ o, (readFoldOrig uf.length I.length).getD k .occOut = .turn o := by
        rcases readFoldOrig_getD uf.length I.length k with h | ⟨-, h⟩ | ⟨-, -, h⟩
        · exact absurd h hne
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      obtain ⟨o, ho⟩ := ho
      rw [ho]
      change R.posOf (outSel couponOut (Bend.castExpr a b _) ℓ.2.2 (outSel couponOut F ℓ.2.1 σ)) k = _
      rw [posOf_eq_getD_posList, hp, getD_readFoldOrig_turn _ mid _ hlf hmid ho, hrv]
      rfl
    · simp only [readFoldSteps, List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      change (readVals _ ℓ).getD j 0 = (readVals _ ℓ).getD (uf.length + uf.length - 1 - j) 0
      rw [hrv]
      exact hgate j hj

/-- **A read cup of an occurrence** (Section 14): an occurrence without readers, read at its two output letters by a
reader layer, reads one slot at its two legs when its value at the unit does not vanish only on the diagonal, and
outputs its two slots. -/
theorem readCupFacts_of_occ
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {v : List (Fin R.letters)} {c : OExpr R.signature [] v} {Rr : OExpr R.signature v v}
    (hcO : Expr.occHead carries c = true) (hcR : readSlots c = []) (hRr : ReadLayerFacts couponOut Rr)
    (hD : ∀ ℓ : Expr.Labels R.Perms R.readerCount (SymPlGH.Evaluation.Odd.Record.Expr.comp c Rr),
      R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.comp c Rr) ℓ →
      R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.comp c Rr) ℓ * R.selAt laws [] (R.posOf []) ≠ 0 →
      (readVals Rr ℓ.2.2).getD 0 0 = (readVals Rr ℓ.2.2).getD 1 0) :
    ReadCupFacts laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp c Rr) := by
  intro ℓ hc hE
  have hne := exprCompat_occ_split ⟨hcO, hRr.1⟩ hE
  have hrv : readVals (SymPlGH.Evaluation.Odd.Record.Expr.comp c Rr) ℓ = readVals Rr ℓ.2.2 := by
    change readVals c ℓ.2.1 ++ readVals Rr ℓ.2.2 = _
    rw [readVals_of_readSlots_nil hcR, List.nil_append]
  have hpos : posList (outSel couponOut (SymPlGH.Evaluation.Odd.Record.Expr.comp c Rr) ℓ []) = readVals Rr ℓ.2.2 :=
    hRr.2.1 ℓ.2.2 _ (letters_outSel couponLetters c ℓ.2.1 [] rfl)
  rw [hrv, posOf_eq_getD_posList, posOf_eq_getD_posList, hpos]
  exact ⟨hD ℓ hc hne, rfl, rfl⟩

/-- **A read cap of a coupon** (Section 14): a reader layer on two letters followed by a coupon without readers reads
its input on its diagonal at a compatible labelling. -/
theorem readCapFacts_of_cap {u : List (Fin R.letters)} {Rr : OExpr R.signature u u} {k : OExpr R.signature u []}
    (hRrO : Expr.occHead carries Rr = false) (hRrR : Expr.IsReads Rr) (hkC : Expr.IsCoupon k)
    (hkR : readSlots k = []) (hu : u.length = 2) :
    ReadCapFacts laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp Rr k) := by
  intro ℓ σ _ _ hE
  obtain ⟨hAg, hTD⟩ := exprCompat_cap_split (by rw [hRrO]; simp) ⟨hRrR, hkC⟩ hE
  have hrv : readVals (SymPlGH.Evaluation.Odd.Record.Expr.comp Rr k) ℓ = readVals Rr ℓ.2.1 := by
    change readVals Rr ℓ.2.1 ++ readVals k ℓ.2.2 = _
    rw [readVals_of_readSlots_nil hkR, List.append_nil]
  rw [hrv]
  have h₀ := hAg 0 (by omega)
  have h₁ := hAg 1 (by omega)
  have hT := hTD 0 (by rw [hu]; omega)
  rw [hu] at hT
  exact ⟨h₀.symm, h₁.symm, hT⟩

/-- **The strand of a letter through a passage of the rail** (Lemmas 14.34 and 14.37): a read cup beside the input, the
rail passage beside the letter, a read cap beside the output, the words of the tensor products rewritten along
equalities. When the read cup reads one slot at its legs, the passage keeps the position of the passed letter and the
read cap reads its input on its diagonal, the four slots and the position of the letter at the output are the position
of the letter at the input. -/
theorem passFacts_shape
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {vC W₁ W₂ W₃ W₄ uR vR uK X₁ Y₁ Y₂ Y₃ Z₃ Z₃' : List (Fin R.letters)}
    {Cr : OExpr R.signature [] vC} {Rt : OExpr R.signature uR vR} {Kr : OExpr R.signature uK []}
    (a₁ : [] ++ W₁ = X₁) (b₁ : vC ++ W₁ = Y₁) (a₃ : uR ++ W₃ = Z₃) (b₃ : vR ++ W₃ = Z₃')
    (a₂ : W₂ ++ Z₃ = Y₁) (b₂ : W₂ ++ Z₃' = Y₂) (a₄ : W₄ ++ uK = Y₂) (b₄ : W₄ ++ [] = Y₃)
    (hvC : vC.length = 2) (hW₂ : W₂.length = 1) (huR : uR.length = 2) (hvR : vR.length = 2)
    (hW₄ : W₄.length = 2) (hCR : (readSlots Cr).length = 2) (hRtF : Forced R laws Rt) (hKF : ForcedR R laws Kr)
    (hKG : ¬ Expr.IsGateReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) W₄) Kr))
    (hC : ReadCupFacts laws couponOut carries Cr) (hR : PassLaw laws couponOut Rt)
    (hK : ReadCapFacts laws couponOut carries Kr) :
    PassFacts laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (Bend.castExpr a₁ b₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Cr (SymPlGH.Evaluation.Odd.Record.Expr.id W₁)))
      (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (Bend.castExpr a₂ b₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₂)
          (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
            (SymPlGH.Evaluation.Odd.Record.Expr.id W₃)))))
        (Bend.castExpr a₄ b₄ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₄)
          Kr)))) := by
  intro ℓ σ hσ hc hE
  -- the read cup beside the input
  obtain ⟨hE₁, hE₂⟩ := exprCompat_comp_split (by rw [occHead_castTensor]; simp) (by exact fun h => h.2)
    (by exact fun h => h.2) (by exact fun h => h.1) hE
  obtain ⟨ℓC, ℓW₁, hcon₁, hrv₁, hout₁, hcomp₁⟩ := castTensor_facts laws couponOut carries a₁ b₁ Cr
    (SymPlGH.Evaluation.Odd.Record.Expr.id W₁) ℓ.2.1
  obtain ⟨hcC, -, -⟩ := hcon₁ hc.1
  have hECr : ExprCompat laws couponOut carries Cr ℓC [] := by
    have h := (hcomp₁ σ hE₁).1
    rwa [List.length_nil, List.take_zero, move_nil] at h
  obtain ⟨c01, pC0, pC1⟩ := hC ℓC hcC hECr
  have hCl : (outSel couponOut Cr ℓC []).length = 2 := by
    rw [selLength_of_letters (letters_outSel couponLetters Cr ℓC [] rfl), hvC]
  have hx : outSel couponOut (Bend.castExpr a₁ b₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Cr
      (SymPlGH.Evaluation.Odd.Record.Expr.id W₁))) ℓ.2.1 σ = outSel couponOut Cr ℓC [] ++ σ := by
    rw [hout₁ σ, List.length_nil, List.take_zero, move_nil, List.drop_zero]
    rfl
  rw [hx] at hE₂
  set x := outSel couponOut Cr ℓC [] ++ σ with hxd
  have hxL : x.letters = Y₁ := by
    rw [hxd, SelWord.letters_append, letters_outSel couponLetters Cr ℓC [] rfl, hσ, ← a₁, List.nil_append, b₁]
  have hxl : x.length = 2 + σ.length := by rw [hxd, List.length_append, hCl]
  -- the passage of the rail
  obtain ⟨hE₂₁, hE₂₂⟩ := exprCompat_comp_split (by rw [occHead_castTensor]; simp)
    (fun h => not_isCoupon_castTensor a₄ b₄ _ _ h.2) (fun h => hKG ((isGateReads_castExpr a₄ b₄ _).mp h.2))
    (fun h => not_isBoundedLayer_castTensor_id a₄ b₄ _ h.1) hE₂
  obtain ⟨ℓW₂, ℓ₃, hcon₂, -, hout₂, -⟩ := castTensor_facts laws couponOut carries a₂ b₂
    (SymPlGH.Evaluation.Odd.Record.Expr.id W₂) (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
      (SymPlGH.Evaluation.Odd.Record.Expr.id W₃))) ℓ.2.2.2.1
  obtain ⟨-, hc₃, -⟩ := hcon₂ hc.2.1.1
  obtain ⟨ℓRt, ℓW₃, hcon₃, -, hout₃, -⟩ := castTensor_facts laws couponOut carries a₃ b₃ Rt
    (SymPlGH.Evaluation.Odd.Record.Expr.id W₃) ℓ₃
  obtain ⟨hcRt, hcW₃, ht₃⟩ := hcon₃ hc₃
  have tW₃ : R.topLabel (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) W₃) ℓW₃ = 1 := hcW₃
  have t₃ : R.topLabel (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
      (SymPlGH.Evaluation.Odd.Record.Expr.id W₃))) ℓ₃ = 1 := by
    rw [ht₃, forced_topLabel Rt hRtF ℓRt hcRt, tW₃, mul_one]
  have hx₂ : outSel couponOut (Bend.castExpr a₂ b₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.id W₂) (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
        (SymPlGH.Evaluation.Odd.Record.Expr.id W₃))))) ℓ.2.2.2.1 x =
      x.take 1 ++ (outSel couponOut Rt ℓRt ((x.drop 1).take 2) ++ (x.drop 1).drop 2) := by
    rw [hout₂ x, t₃, SelWord.move_one, hW₂, hout₃ (x.drop 1), tW₃, SelWord.move_one, huR]
    rfl
  have hRtL : SelWord.letters ((x.drop 1).take 2) = uR := by
    rw [SelWord.letters_take, SelWord.letters_drop, hxL, ← a₂, List.drop_left' hW₂, ← a₃, List.take_left' huR]
  have hpass := hR ℓRt ((x.drop 1).take 2) hRtL hcRt
  have hrl : (outSel couponOut Rt ℓRt ((x.drop 1).take 2)).length = 2 := by
    rw [selLength_of_letters (letters_outSel couponLetters Rt ℓRt _ hRtL), hvR]
  rw [hx₂] at hE₂₂
  set rout := outSel couponOut Rt ℓRt ((x.drop 1).take 2) with hroutd
  -- the read cap beside the output
  obtain ⟨ℓW₄, ℓK, hcon₄, hrv₄, hout₄, hcomp₄⟩ := castTensor_facts laws couponOut carries a₄ b₄
    (SymPlGH.Evaluation.Odd.Record.Expr.id W₄) Kr ℓ.2.2.2.2
  obtain ⟨-, hcK, -⟩ := hcon₄ hc.2.1.2.1
  have hEK := (hcomp₄ _ hE₂₂).2
  rw [hW₄] at hEK
  have hx₂L : SelWord.letters ((x.take 1 ++ (rout ++ (x.drop 1).drop 2)).drop 2) = uK := by
    have hl : SelWord.letters (x.take 1 ++ (rout ++ (x.drop 1).drop 2)) = W₄ ++ uK := by
      rw [SelWord.letters_append, SelWord.letters_append, SelWord.letters_take, SelWord.letters_drop,
        SelWord.letters_drop, hroutd, letters_outSel couponLetters Rt ℓRt _ hRtL, hxL, ← a₂, List.take_left' hW₂,
        List.drop_left' hW₂, ← a₃, List.drop_left' huR, b₃, b₂, a₄]
    rw [SelWord.letters_drop, hl, List.drop_left' hW₄]
  obtain ⟨k0, k1, k01⟩ := hK ℓK _ hx₂L hcK hEK
  have l1 : (x.take 1).length = 1 := by rw [List.length_take, hxl]; omega
  have hd₂ : R.posOf ((x.take 1 ++ (rout ++ (x.drop 1).drop 2)).drop 2) 0 = R.posOf x 1 := by
    have e2 : 2 + 0 = (x.take 1).length + 1 := by rw [l1]
    have h1 : 1 < rout.length := by rw [hrl]; omega
    rw [SymPlGH.Evaluation.Odd.Record.posOf_drop', e2, SymPlGH.Evaluation.Odd.Record.posOf_append_right,
      SymPlGH.Evaluation.Odd.Record.posOf_append_left _ _ h1, hpass,
      SymPlGH.Evaluation.Odd.Record.posOf_take' _ (show 0 < 2 by omega), SymPlGH.Evaluation.Odd.Record.posOf_drop']
  have px3 : R.posOf x 3 = R.posOf σ 1 := by
    have e3 : (3 : ℕ) = (outSel couponOut Cr ℓC []).length + 1 := by rw [hCl]
    rw [hxd, e3, SymPlGH.Evaluation.Odd.Record.posOf_append_right]
  have hd₃ : R.posOf ((x.take 1 ++ (rout ++ (x.drop 1).drop 2)).drop 2) 1 = R.posOf x 3 := by
    have e2 : 2 + 1 = (x.take 1).length + (rout.length + 0) := by rw [l1, hrl]
    rw [SymPlGH.Evaluation.Odd.Record.posOf_drop', e2, SymPlGH.Evaluation.Odd.Record.posOf_append_right,
      SymPlGH.Evaluation.Odd.Record.posOf_append_right, SymPlGH.Evaluation.Odd.Record.posOf_drop',
      SymPlGH.Evaluation.Odd.Record.posOf_drop']
  have px1 : R.posOf x 1 = (readVals Cr ℓC).getD 1 0 := by
    rw [hxd, SymPlGH.Evaluation.Odd.Record.posOf_append_left _ _ (by rw [hCl]; omega), pC1]
  have px0 : R.posOf x 0 = (readVals Cr ℓC).getD 0 0 := by
    rw [hxd, SymPlGH.Evaluation.Odd.Record.posOf_append_left _ _ (by rw [hCl]; omega), pC0]
  have eK1 : (readVals Kr ℓK).getD 1 0 = R.posOf σ 1 := by rw [k1, hd₃, px3]
  have eK0 : (readVals Kr ℓK).getD 0 0 = R.posOf σ 1 := by rw [k01, eK1]
  have eC1 : (readVals Cr ℓC).getD 1 0 = R.posOf σ 1 := by rw [← px1, ← hd₂, ← k0, eK0]
  have eC0 : (readVals Cr ℓC).getD 0 0 = R.posOf σ 1 := by rw [c01, eC1]
  -- the slot values
  have r₂ : readVals (Bend.castExpr a₂ b₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.id W₂) (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
        (SymPlGH.Evaluation.Odd.Record.Expr.id W₃))))) ℓ.2.2.2.1 = [] := by
    apply readVals_of_readSlots_nil
    apply List.eq_nil_of_length_eq_zero
    rw [length_readSlots_castTensor, length_readSlots_castTensor, readSlots_forced Rt hRtF]
    rfl
  have hrv : readVals (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (Bend.castExpr a₁ b₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Cr (SymPlGH.Evaluation.Odd.Record.Expr.id W₁)))
      (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (Bend.castExpr a₂ b₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₂)
          (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
            (SymPlGH.Evaluation.Odd.Record.Expr.id W₃)))))
        (Bend.castExpr a₄ b₄ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₄)
          Kr)))) ℓ = readVals Cr ℓC ++ readVals Kr ℓK := by
    change readVals _ ℓ.2.1 ++ (readVals _ ℓ.2.2.2.1 ++ readVals _ ℓ.2.2.2.2) = _
    rw [hrv₁, r₂, hrv₄, readVals_id, readVals_id, List.append_nil, List.nil_append, List.nil_append]
  have hCl' : (readVals Cr ℓC).length = 2 := by rw [length_readVals, hCR]
  -- the output
  have tK : R.topLabel Kr ℓK = 1 := forcedR_topLabel Kr hKF ℓK hcK
  have hout : outSel couponOut (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (Bend.castExpr a₁ b₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Cr (SymPlGH.Evaluation.Odd.Record.Expr.id W₁)))
      (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (Bend.castExpr a₂ b₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₂)
          (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
            (SymPlGH.Evaluation.Odd.Record.Expr.id W₃)))))
        (Bend.castExpr a₄ b₄ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₄)
          Kr)))) ℓ σ =
      (x.take 1 ++ (rout ++ (x.drop 1).drop 2)).take 2 ++
        outSel couponOut Kr ℓK ((x.take 1 ++ (rout ++ (x.drop 1).drop 2)).drop 2) := by
    change outSel couponOut _ ℓ.2.2.2.2 (outSel couponOut _ ℓ.2.2.2.1 (outSel couponOut _ ℓ.2.1 σ)) = _
    rw [hx, hx₂, hout₄, tK, SelWord.move_one, hW₄]
    rfl
  have l2 : 0 < ((x.take 1 ++ (rout ++ (x.drop 1).drop 2)).take 2).length := by
    simp only [List.length_take, List.length_append, l1, hrl]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrv, List.getD_append _ _ _ _ (by omega), eC0]
  · rw [hrv, List.getD_append _ _ _ _ (by omega), eC1]
  · rw [hrv, List.getD_append_right _ _ _ _ (by omega), hCl', eK0]
  · rw [hrv, List.getD_append_right _ _ _ _ (by omega), hCl', eK1]
  · rw [hout, SymPlGH.Evaluation.Odd.Record.posOf_append_left _ _ l2,
      SymPlGH.Evaluation.Odd.Record.posOf_take' _ (show 0 < 2 by omega),
      SymPlGH.Evaluation.Odd.Record.posOf_append_left _ _ (by rw [l1]; omega),
      SymPlGH.Evaluation.Odd.Record.posOf_take' _ (show 0 < 1 by omega), px0, eC0]

/-- **The strands of the letters through a leaf, passage by passage** (Lemmas 14.34 and 14.37): the passage of the rail
through the first letter beside the rest of the input, then the first letter beside the leaf of the remaining letters,
the words of the tensor products rewritten along equalities. When the passage carries the strand of its letter and the
remaining leaf those of its letters, the four slots of the letter `j` and its position at the output are the position of
the letter `j + 1` of the input. -/
theorem leafFacts_step
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {uP vP W B uL vL U M V : List (Fin R.letters)} {P : OExpr R.signature uP vP} {Lf : OExpr R.signature uL vL}
    (hu₁ : uP ++ W = U) (hv₁ : vP ++ W = M) (hu₂ : B ++ uL = M) (hv₂ : B ++ vL = V)
    (huP : uP.length = 2) (hvP : vP.length = 2) (hB : B.length = 1) (hPR : (readSlots P).length = 4)
    (hLF : ForcedR R laws Lf) (hP : PassFacts laws couponOut carries P) (hL : LeafFacts laws couponOut carries Lf) :
    LeafFacts laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (Bend.castExpr hu₁ hv₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor P (SymPlGH.Evaluation.Odd.Record.Expr.id W)))
      (Bend.castExpr hu₂ hv₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id B)
        Lf))) := by
  intro ℓ σ hσ hc hE j hj
  have hPR' : readSlots (Bend.castExpr hu₁ hv₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor P
      (SymPlGH.Evaluation.Odd.Record.Expr.id W))) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [length_readSlots_castTensor, hPR] at this
    exact absurd this (by simp)
  obtain ⟨hE₁, hE₂⟩ := exprCompat_comp_split (by rw [occHead_castTensor]; simp)
    (by exact fun h => not_isCoupon_castTensor hu₂ hv₂ _ _ h.2) (by exact fun h => hPR' h.1)
    (fun h => not_isBoundedLayer_castTensor_id hu₂ hv₂ _ h.1) hE
  obtain ⟨ℓP, ℓW, hcon₁, hrv₁, hout₁, hcomp₁⟩ := castTensor_facts laws couponOut carries hu₁ hv₁ P
    (SymPlGH.Evaluation.Odd.Record.Expr.id W) ℓ.2.1
  obtain ⟨hcP, hcW, -⟩ := hcon₁ hc.1
  have tW : R.topLabel (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) W) ℓW = 1 := hcW
  have hEP : ExprCompat laws couponOut carries P ℓP (σ.take 2) := by
    have h := (hcomp₁ σ hE₁).1
    rwa [tW, SelWord.move_one, huP] at h
  have hσP : SelWord.letters (σ.take 2) = uP := by
    rw [SelWord.letters_take, hσ, ← hu₁, List.take_left' huP]
  obtain ⟨p0, p1, p2, p3, pout⟩ := hP ℓP (σ.take 2) hσP hcP hEP
  have hp1 : R.posOf (σ.take 2) 1 = R.posOf σ 1 := SymPlGH.Evaluation.Odd.Record.posOf_take' _ (by omega)
  have hx : outSel couponOut (Bend.castExpr hu₁ hv₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor P
      (SymPlGH.Evaluation.Odd.Record.Expr.id W))) ℓ.2.1 σ = outSel couponOut P ℓP (σ.take 2) ++ σ.drop 2 := by
    rw [hout₁ σ, tW, SelWord.move_one, huP]
    rfl
  rw [hx] at hE₂
  have hPl : (outSel couponOut P ℓP (σ.take 2)).length = 2 := by
    rw [selLength_of_letters (letters_outSel couponLetters P ℓP _ hσP), hvP]
  set x := outSel couponOut P ℓP (σ.take 2) ++ σ.drop 2 with hxd
  obtain ⟨ℓB, ℓL, hcon₂, hrv₂, hout₂, hcomp₂⟩ := castTensor_facts laws couponOut carries hu₂ hv₂
    (SymPlGH.Evaluation.Odd.Record.Expr.id B) Lf ℓ.2.2
  obtain ⟨-, hc_l, -⟩ := hcon₂ hc.2.1
  have tL : R.topLabel Lf ℓL = 1 := forcedR_topLabel Lf hLF ℓL hc_l
  have hEL : ExprCompat laws couponOut carries Lf ℓL (x.drop 1) := by
    have h := (hcomp₂ x hE₂).2
    rwa [hB] at h
  have hxL : SelWord.letters (x.drop 1) = uL := by
    rw [SelWord.letters_drop, hxd, SelWord.letters_append, letters_outSel couponLetters P ℓP _ hσP,
      SelWord.letters_drop, hσ, ← hu₁, List.drop_left' huP, hv₁, ← hu₂, List.drop_left' hB]
  have hout : outSel couponOut (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (Bend.castExpr hu₁ hv₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor P (SymPlGH.Evaluation.Odd.Record.Expr.id W)))
      (Bend.castExpr hu₂ hv₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id B)
        Lf))) ℓ σ = x.take 1 ++ outSel couponOut Lf ℓL (x.drop 1) := by
    change outSel couponOut _ ℓ.2.2 (outSel couponOut _ ℓ.2.1 σ) = _
    rw [hx, hout₂, tL, SelWord.move_one, hB]
    rfl
  have hrv : readVals (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (Bend.castExpr hu₁ hv₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor P (SymPlGH.Evaluation.Odd.Record.Expr.id W)))
      (Bend.castExpr hu₂ hv₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id B)
        Lf))) ℓ = readVals P ℓP ++ readVals Lf ℓL := by
    change readVals _ ℓ.2.1 ++ readVals _ ℓ.2.2 = _
    rw [hrv₁, hrv₂, readVals_id, readVals_id, List.append_nil, List.nil_append]
  have hPv : (readVals P ℓP).length = 4 := by rw [length_readVals, hPR]
  have l1 : (x.take 1).length = 1 := by
    rw [List.length_take, hxd, List.length_append, hPl]
    omega
  rw [hrv, hout]
  rcases j with _ | j
  · -- the first letter
    have e0 : R.posOf (x.take 1 ++ outSel couponOut Lf ℓL (x.drop 1)) 0 = R.posOf σ (0 + 1) := by
      rw [SymPlGH.Evaluation.Odd.Record.posOf_append_left _ _ (by rw [l1]; omega),
        SymPlGH.Evaluation.Odd.Record.posOf_take' _ (show 0 < 1 by omega), hxd,
        SymPlGH.Evaluation.Odd.Record.posOf_append_left _ _ (by rw [hPl]; omega), pout, hp1]
    refine ⟨?_, ?_, ?_, ?_, e0⟩
    · rw [List.getD_append _ _ _ _ (by omega), p0, hp1]
    · rw [List.getD_append _ _ _ _ (by omega), p1, hp1]
    · rw [List.getD_append _ _ _ _ (by omega), p2, hp1]
    · rw [List.getD_append _ _ _ _ (by omega), p3, hp1]
  · -- the later letters
    have hj' : j < vL.length := by
      have := congrArg List.length hv₂
      rw [List.length_append, hB] at this
      omega
    obtain ⟨i₀, i₁, i₂, i₃, i₄⟩ := hL ℓL (x.drop 1) hxL hc_l hEL j hj'
    have hpx : R.posOf (x.drop 1) (j + 1) = R.posOf σ (j + 1 + 1) := by
      have e : 1 + (j + 1) = (outSel couponOut P ℓP (σ.take 2)).length + j := by rw [hPl]; omega
      rw [SymPlGH.Evaluation.Odd.Record.posOf_drop', hxd, e, SymPlGH.Evaluation.Odd.Record.posOf_append_right,
        SymPlGH.Evaluation.Odd.Record.posOf_drop']
      congr 1
      omega
    have hgr : ∀ i, (readVals P ℓP ++ readVals Lf ℓL).getD (4 + i) 0 = (readVals Lf ℓL).getD i 0 := fun i => by
      rw [List.getD_append_right _ _ _ _ (by omega), hPv, Nat.add_sub_cancel_left]
    have ho : R.posOf (x.take 1 ++ outSel couponOut Lf ℓL (x.drop 1)) (1 + j) =
        R.posOf (outSel couponOut Lf ℓL (x.drop 1)) j := posOf_append_right_of l1 j
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show 4 * (j + 1) = 4 + 4 * j by ring, hgr, i₀, hpx]
    · rw [show 4 * (j + 1) + 1 = 4 + (4 * j + 1) by ring, hgr, i₁, hpx]
    · rw [show 4 * (j + 1) + 2 = 4 + (4 * j + 2) by ring, hgr, i₂, hpx]
    · rw [show 4 * (j + 1) + 3 = 4 + (4 * j + 3) by ring, hgr, i₃, hpx]
    · rw [show 1 + j = j + 1 from Nat.add_comm 1 j] at ho
      rw [ho, i₄, hpx]

/-- **The links of a leaf** (Lemmas 14.34 and 14.37): when its letters carry their strands, a leaf of `m` letters has
every output letter at the slot of its read cup as origin and the strand of every letter through its slots to its
letter at the input as links. -/
theorem entryLinks_leaf {u v : List (Fin R.letters)} {e : OExpr R.signature u v}
    (hL : LeafFacts laws couponOut carries e) (hR : (readSlots e).length = 4 * v.length)
    (hu : u.length = v.length + 2) :
    EntryLinks laws couponOut carries e (dlOrig v.length) (dlSteps v.length) := by
  refine ⟨by rw [dlOrig, List.length_map, List.length_range], ?_, ?_, ?_⟩
  · intro o ho
    simp only [dlOrig, List.mem_map, List.mem_range] at ho
    obtain ⟨j, hj, rfl⟩ := ho
    show 4 * j < (readSlots e).length
    rw [hR]
    omega
  · intro p hp
    simp only [dlSteps, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨j, hj, hp⟩ := hp
    have t : ∀ i < 4, EntrySrcOK e (PosSrc.turn (4 * j + i)) := fun i hi => by
      show 4 * j + i < (readSlots e).length
      rw [hR]
      omega
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨t 0 (by omega), t 1 (by omega), by simp, by simp⟩
    · exact ⟨t 1 (by omega), t 2 (by omega), by simp, by simp⟩
    · exact ⟨t 2 (by omega), t 3 (by omega), by simp, by simp⟩
    · exact ⟨t 3 (by omega), show j + 1 < u.length by rw [hu]; omega, by simp, by simp⟩
  · intro ℓ σ hσ hc hE
    have H := hL ℓ σ hσ hc hE
    refine ⟨fun k hk _ => ?_, fun p hp => ?_⟩
    · have horg : (dlOrig v.length).getD k .occOut = .turn (4 * k) := by
        rw [dlOrig, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
        rfl
      rw [horg]
      obtain ⟨a, -, -, -, o⟩ := H k hk
      rw [o, ← a]
      rfl
    · simp only [dlSteps, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨j, hj, hp⟩ := hp
      obtain ⟨a₀, a₁, a₂, a₃, -⟩ := H j hj
      rcases hp with rfl | rfl | rfl | rfl
      · show (readVals e ℓ).getD (4 * j) 0 = (readVals e ℓ).getD (4 * j + 1) 0
        rw [a₀, a₁]
      · show (readVals e ℓ).getD (4 * j + 1) 0 = (readVals e ℓ).getD (4 * j + 2) 0
        rw [a₁, a₂]
      · show (readVals e ℓ).getD (4 * j + 2) 0 = (readVals e ℓ).getD (4 * j + 3) 0
        rw [a₂, a₃]
      · show (readVals e ℓ).getD (4 * j + 3) 0 = R.posOf σ (j + 1)
        rw [a₃]

end Shapes

/-! ## The leaf of the left rail -/

section Leaf

variable (lo : Letter → Fin R.letters) (A : ℕ)
  (rot : ∀ z : Letter, OExpr R.signature [lo z, lo (A, true)] [lo (A, true), lo z])
  (cupC : ∀ b : Letter, OExpr R.signature [] [lo b, lo (dualLetter b)])
  (capC : ∀ b : Letter, OExpr R.signature [lo (dualLetter b), lo b] [])

/-- **The read cup of a letter**: its cup, then the readers of its two legs. -/
def letterReadCup (b : Letter) : OExpr R.signature [] [lo b, lo (dualLetter b)] :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (cupC b) (readsOn [lo b, lo (dualLetter b)])

/-- **The read cap of a letter**: the readers of its two legs, then its cap. -/
def letterReadCap (b : Letter) : OExpr R.signature [lo (dualLetter b), lo b] [] :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (readsOn [lo (dualLetter b), lo b]) (capC b)

variable {lo A rot cupC capC} {laws : R.Laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R} {carries : Fin R.signature.coupons → Bool}

/-- The reader slots of a read cup: one at each of its two legs, when its cup has no reader slot. -/
theorem length_readSlots_letterReadCup (hcup_r : ∀ b, readSlots (cupC b) = []) (b : Letter) :
    (readSlots (letterReadCup lo cupC b)).length = 2 := by
  simp only [letterReadCup, readSlots, List.length_append, List.length_map, hcup_r, readSlots_readsOn,
    length_readsSlots, List.length_nil, List.length_cons]

/-- The reader slots of the passage of the left rail through a letter: two at its read cup and two at its read cap,
when its cup, its cap and its rail passage have no reader slot. -/
theorem length_readSlots_leftPass (hcup_r : ∀ b, readSlots (cupC b) = []) (hcapR : ∀ b, readSlots (capC b) = [])
    (hrotR : ∀ z, readSlots (rot z) = []) (y : Letter) :
    (readSlots (leftPass lo A rot (letterReadCup lo cupC) (letterReadCap lo capC) y)).length = 4 := by
  simp only [leftPass, letterReadCup, letterReadCap, readSlots, List.length_append, List.length_map, hcup_r, hcapR,
    hrotR, readSlots_readsOn, length_readsSlots, List.length_nil, List.length_cons]

/-- The reader slots of the leaf: four for every letter, when its cups, caps and rail passages and the cap of the rail
have no reader slot. -/
theorem length_readSlots_leafFold (hcup_r : ∀ b, readSlots (cupC b) = []) (hcapR : ∀ b, readSlots (capC b) = [])
    (hrotR : ∀ z, readSlots (rot z) = []) (railCap : OExpr R.signature [lo (A, true), lo (A, false)] [])
    (hrailR : readSlots railCap = []) :
    ∀ Z : Word, (readSlots (leafFold lo A rot (letterReadCup lo cupC) (letterReadCap lo capC) railCap Z)).length =
      4 * Z.length
  | [] => by
      show (readSlots railCap).length = 4 * 0
      rw [hrailR]
      rfl
  | y :: Z => by
      have ih := length_readSlots_leafFold hcup_r hcapR hrotR railCap hrailR Z
      simp only [leafFold, readSlots, List.length_append, List.length_map, length_readSlots_leftPass hcup_r hcapR hrotR,
        ih, List.length_nil, List.length_cons]
      ring

end Leaf

end SymPlGH.Record.Direct
