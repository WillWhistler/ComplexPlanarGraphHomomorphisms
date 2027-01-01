module

public import SymPlGH.Evaluation.Odd.Record.LiftedTopWords
public import SymPlGH.Evaluation.Odd.Record.Row.RowNodes
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Even.Direct.Typed.TypedImageSel
public import SymPlGH.Evaluation.Odd.Record.LegCopies
public import SymPlGH.Even.Direct.TurnValues

/-!
# The positions of the selected words of the walk

Lemma 15.23 (a position is carried along its strand and moved by the lists it passes), Lemmas 12.9 and 15.23, read in
the labelled frame of Lemmas 13.25 and 13.27: a list acts on the global slots as `α_g A_t`, the lists compose in the
semidirect product, and the twist between two lifts carries the global slot of a letter typed at the one to the global
slot of the letter typed at the other.

A selected word has its letters at positions (`SelPositions`) when every letter is at the image of its start, the slot
of a reader variable or a fixed global slot, under the value of a fixed word of the free group on the variables at the
stored lists of the occurrences (`listValue`). Positions are kept by the operations of the walk:

* `SelPositions.append`, `SelPositions.take`, `SelPositions.drop`, with `LiftedLetters.take_selWord`,
  `LiftedLetters.drop_selWord`: the cuts and the concatenations at the lifts of their parts;
* `LiftedLetters.selPositions_moveSel`: a move by a label at a lift, of a word typed at another lift, multiplies the
  words by a word whose value is the stored list of the label with the twist between the two lifts
  (`LiftedLetters.twSlotList_letter`);
* `outOL_positions`: **the output walk keeps positions** when the leaves do (`hleafP`): the left arm of a tensor product
  moves its part of the input by the top label of the right arm, whose stored list with the twist of the right arm is
  the root word of the stored lists of its occurrences (`twSlotList_topCL_eq_rootListAt`, `CExpr.rootListAt_eq_lift`);
* `rowVisits_positions`: **every node reached by the walk reads its input at positions** when the root does;
* `outSelL_positions`: **the output selected word of a labelled expression is at positions** when its nodes keep
  positions (`PosNodes`): its coupons carry positions, the slots of its readers are at positions, and the top labels of
  the second arms of its tensor products act by values of free words; `leafPositions_of_outSelL`: so the leaves of the
  walk keep positions when they output the output selected words of their expansions.

The reader slots of a family of labellings are at positions (`PosLegs`) when the code at every reader coordinate is a
slot of its letter at a fixed position; this holds at a family reading the variables at their starts and the turns at
the values of the group words (`posLegs_of_turnValues`), and passes to the arms of composites and tensor products
(`PosLegs.comp_left`, `PosLegs.comp_right`, `PosLegs.tensor_left`, `PosLegs.tensor_right`) and to the slot of a reader
(`PosLegs.read`). The nodes of the expansion of a compressed expression keep positions when its leaves do
(`posNodes_cexpr`: the top labels of the second arms of its tensor products are their root words), and so do the nodes
of an untwisted expression whose coupons are natural at every lift (`posNodes_of_naturalAll`: its top labels are `1`,
`top_eq_one_of_naturalAll`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CExpr

variable {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n} {G G' : Type} [Group G] [Group G']

/-- **The root word of a node read through a homomorphism** is the root word of the images of the leaves. -/
theorem map_rootListAt (φ : G →* G') (leaf : ℕ → G) : ∀ (c : CExpr S) (base : ℕ),
    φ (c.rootListAt leaf base) = c.rootListAt (φ ∘ leaf) base
  | .occ _, _ => rfl
  | .read _, _ => map_one φ
  | .select _, _ => map_one φ
  | .table _ _ _, _ => map_one φ
  | .identity _, _ => map_one φ
  | .cup _, _ => map_one φ
  | .cap _, _ => map_one φ
  | .comp f g, base => by
      simp only [rootListAt, map_mul, map_rootListAt φ leaf g, map_rootListAt φ leaf f]
  | .tensor f g, base => by
      simp only [rootListAt, map_mul, map_rootListAt φ leaf f, map_rootListAt φ leaf g]

/-- **The root word of a node at leaves is the value at the leaves of its root word in the free group.** -/
theorem rootListAt_eq_lift (leaf : ℕ → G) (c : CExpr S) (base : ℕ) :
    c.rootListAt leaf base = FreeGroup.lift leaf (c.rootListAt FreeGroup.of base) := by
  rw [map_rootListAt (FreeGroup.lift leaf) FreeGroup.of c base]
  exact congrArg (fun l => c.rootListAt l base) (funext fun _ => FreeGroup.lift_apply_of.symm)

end SymPlGH.Record.Direct.CExpr

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)

/-! ## Positions of selected words -/

section Positions

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : ℕ}

/-- **The positions of a selected word** (Section 12): every letter of the selected word is at the image
of its start, the slot of a reader variable or a fixed global slot, under the value of a free word. -/
def SelPositions (V : FreeGroup ℕ →* Equiv.Perm (Σ s, Fin (R.slots s))) (st : Fin K → Σ s, Fin (R.slots s))
    (sw : SelWord R) (pd : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)))) : Prop :=
  List.Forall₂ (fun (x : Σ a : Fin R.letters, Fin (R.readerCount a))
    (p : FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s))) =>
      (⟨R.letterSort x.1, R.readerSlot x.1 x.2⟩ : Σ s, Fin (R.slots s)) = V p.1 (p.2.elim st id)) sw pd

namespace SelPositions

variable {V : FreeGroup ℕ →* Equiv.Perm (Σ s, Fin (R.slots s))} {st : Fin K → Σ s, Fin (R.slots s)}
  {sw sw' : SelWord R} {pd pd' : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)))}

/-- Selected positions are closed under concatenation. -/
theorem append (h : SelPositions V st sw pd) (h' : SelPositions V st sw' pd') :
    SelPositions V st (sw ++ sw') (pd ++ pd') :=
  List.rel_append h h'

/-- Selected positions are closed under taking prefixes. -/
theorem take (h : SelPositions V st sw pd) (k : ℕ) : SelPositions V st (sw.take k) (pd.take k) :=
  List.forall₂_take k h

/-- Selected positions are closed under dropping prefixes. -/
theorem drop (h : SelPositions V st sw pd) (k : ℕ) : SelPositions V st (sw.drop k) (pd.drop k) :=
  List.forall₂_drop k h

end SelPositions

end Positions

/-! ## Selected words typed at the lifts -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

variable {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))}

/-- **The global slot of a letter typed at a lift, carried by the stored list of a label with the twist to another
lift, is the slot moved by the label of the letter typed at the other lift** (Lemma 13.27). -/
theorem twSlotList_letter (hτ : SlotTwist T A act readers hreaders τ) (h : R.Perms) (μ l : H) (a : Fin n)
    (i : Fin (readers a)) :
    twSlotList τ h (l⁻¹ * μ) ⟨R.letterSort (T.lo μ a), R.readerSlot (T.lo μ a) (finCongr (hreaders μ a).symm i)⟩ =
      ⟨R.letterSort (T.lo l a),
        R.readerSlot (T.lo l a) (R.readerAct h (T.lo l a) (finCongr (hreaders l a).symm i))⟩ := by
  rw [twSlotList_eq, Equiv.Perm.mul_apply, hτ.letter]
  have key : ∀ l' : H, l' = l → ∀ j : Fin (R.readerCount (T.lo l' a)), j.val = i.val →
      R.slotSigma h ⟨R.letterSort (T.lo l' a), R.readerSlot (T.lo l' a) j⟩ =
        ⟨R.letterSort (T.lo l a),
          R.readerSlot (T.lo l a) (R.readerAct h (T.lo l a) (finCongr (hreaders l a).symm i))⟩ := by
    rintro l' rfl j hj
    have e : j = finCongr (hreaders l' a).symm i := Fin.ext hj
    rw [e]
    exact Sigma.ext rfl (heq_of_eq (R.readerSlot_act h (T.lo l' a) _).symm)
  exact key _ (by group) _ rfl

/-- **A move by a label at a lift keeps positions** (Lemma 13.27): the letters of a word typed at a lift `μ`,
moved by a label `h` at a lift `l`, are at the images of their positions under the stored list of `h` with the twist
`l⁻¹ μ`, the same for every letter. -/
theorem selPositions_moveSel (hτ : SlotTwist T A act readers hreaders τ) (h : R.Perms) {K : ℕ}
    {V : FreeGroup ℕ →* Equiv.Perm (Σ s, Fin (R.slots s))} {st : Fin K → Σ s, Fin (R.slots s)} (W : FreeGroup ℕ) :
    ∀ (tw : TSel readers) (μ l : H) (pd : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)))),
      V W = twSlotList τ h (l⁻¹ * μ) → SelPositions V st (T.selWord readers hreaders tw μ) pd →
        SelPositions V st (T.selWord readers hreaders (T.moveSel readers hreaders h l tw) l)
          (pd.map fun p => (W * p.1, p.2))
  | [], _, _, pd, _, hp => by
      rw [List.forall₂_nil_left_iff.mp hp]
      exact List.Forall₂.nil
  | ⟨a, i⟩ :: rest, μ, l, pd, hW, hp => by
      obtain ⟨p, pd', hx, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp hp
      refine List.Forall₂.cons ?_ (selPositions_moveSel hτ h W rest (T.σ a * μ) (T.σ a * l) pd' ?_ hrest)
      · change (⟨R.letterSort (T.lo l a), R.readerSlot (T.lo l a) (finCongr (hreaders l a).symm (finCongr (hreaders l a)
          (R.readerAct h (T.lo l a) (finCongr (hreaders l a).symm i))))⟩ : Σ s, Fin (R.slots s)) =
            V (W * p.1) (p.2.elim st id)
        change (⟨R.letterSort (T.lo μ a), R.readerSlot (T.lo μ a) (finCongr (hreaders μ a).symm i)⟩ :
            Σ s, Fin (R.slots s)) = V p.1 (p.2.elim st id) at hx
        rw [map_mul, Equiv.Perm.mul_apply, ← hx, hW, T.twSlotList_letter readers hreaders hτ h μ l a i]
        rfl
      · rw [hW]
        congr 1
        group

end LiftedLetters

/-! ## The walk -/

section Walk

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (T : LiftedLetters R n H) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (X : CompressedExpansion S) (ws : WordProgram) {Z : Type}
  (AL : Z → LiftSelAlg n readers R.Perms H (T.moveSel readers hreaders))
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (leafV : Z → ℕ → R.Perms × H) {K : ℕ}
  (st : Z → Fin K → Σ s, Fin (R.slots s)) (D : Z → Prop)

/-- **The value of a free word at the stored lists of the variables** at a tuple (Lemma 13.27): every variable acts by
its stored list `α_g A_t`. -/
abbrev listValue (z : Z) : FreeGroup ℕ →* Equiv.Perm (Σ s, Fin (R.slots s)) :=
  FreeGroup.lift fun j => twSlotList τ (leafV z j).1 (leafV z j).2

/-- **The variables from a base carry the stored lists of the occurrences of a node** (for
Theorem 11.1): at every tuple of
the domain the variable `vb + i` has the list decoded from the variable `i` of the node and the twist of its coupon at
its right lift. -/
def LeavesAt (c : CExpr S) (ρ : H) (y : Z → List (Fin d)) (vb : ℕ) : Prop :=
  ∀ z, D z → ∀ i k ρ', (CExpr.occLifts outP ρ c)[i]? = some (some (k, ρ')) →
    leafV z (vb + i) = ((((y z)[i]?).bind (Expr.decodePerm code)).getD 1, nodeTwist T.σ (S.input k) (S.output k) ρ')

variable {T code outP leafV D} in
/-- The arms of a composite carry the stored lists of their occurrences, the second from the base after the variables
of the first. -/
theorem LeavesAt.comp {f g : CExpr S} {ρ : H} {y : Z → List (Fin d)} {vb : ℕ}
    (h : LeavesAt T code outP leafV D (.comp f g) ρ y vb) :
    LeavesAt T code outP leafV D f ρ (fun z => (y z).take (nVars f)) vb ∧
      LeavesAt T code outP leafV D g ρ (fun z => (y z).drop (nVars f)) (vb + nVars f) := by
  have hlen : (CExpr.occLifts outP ρ f).length = nVars f := CExpr.length_occLifts outP ρ f
  refine ⟨fun z hz i k ρ' hi => ?_, fun z hz i k ρ' hi => ?_⟩
  · have hi' : i < nVars f := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    have h' : (CExpr.occLifts outP ρ (.comp f g))[i]? = some (some (k, ρ')) := by
      change (CExpr.occLifts outP ρ f ++ CExpr.occLifts outP ρ g)[i]? = _
      rw [List.getElem?_append_left (by rw [hlen]; exact hi')]
      exact hi
    rw [h z hz i k ρ' h', List.getElem?_take_of_lt hi']
  · have h' : (CExpr.occLifts outP ρ (.comp f g))[nVars f + i]? = some (some (k, ρ')) := by
      change (CExpr.occLifts outP ρ f ++ CExpr.occLifts outP ρ g)[nVars f + i]? = _
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
      exact hi
    rw [Nat.add_assoc, h z hz _ k ρ' h', List.getElem?_drop]

variable {T code outP leafV D} in
/-- The arms of a tensor product carry the stored lists of their occurrences, the first at the right lift after the
output of the second, the second from the base after the variables of the first. -/
theorem LeavesAt.tensor {f g : CExpr S} {ρ : H} {y : Z → List (Fin d)} {vb : ℕ}
    (h : LeavesAt T code outP leafV D (.tensor f g) ρ y vb) :
    LeavesAt T code outP leafV D f (permLift (outP g) ρ) (fun z => (y z).take (nVars f)) vb ∧
      LeavesAt T code outP leafV D g ρ (fun z => (y z).drop (nVars f)) (vb + nVars f) := by
  have hlen : (CExpr.occLifts outP (permLift (outP g) ρ) f).length = nVars f :=
    CExpr.length_occLifts outP _ f
  refine ⟨fun z hz i k ρ' hi => ?_, fun z hz i k ρ' hi => ?_⟩
  · have hi' : i < nVars f := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    have h' : (CExpr.occLifts outP ρ (.tensor f g))[i]? = some (some (k, ρ')) := by
      change (CExpr.occLifts outP (permLift (outP g) ρ) f ++ CExpr.occLifts outP ρ g)[i]? = _
      rw [List.getElem?_append_left (by rw [hlen]; exact hi')]
      exact hi
    rw [h z hz i k ρ' h', List.getElem?_take_of_lt hi']
  · have h' : (CExpr.occLifts outP ρ (.tensor f g))[nVars f + i]? = some (some (k, ρ')) := by
      change (CExpr.occLifts outP (permLift (outP g) ρ) f ++ CExpr.occLifts outP ρ g)[nVars f + i]? = _
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
      exact hi
    rw [Nat.add_assoc, h z hz _ k ρ' h', List.getElem?_drop]

variable {A : H → Matrix R.Reg R.Reg L.K} (hτ : SlotTwist T A act readers hreaders τ)

include hτ in
/-- **The part of the input of the left arm of a tensor product, moved by a label at the left lift of that part, is at
positions** when the input is and the stored list of the label with the twist of the right arm is the value of a
word: the positions of the part multiplied by the word. -/
theorem positions_moveTake {u u' : List (Fin n)} {f g : CExpr S} (ρ : H) (σ : ∀ z, (AL z).Sel) (k : ℕ)
    (hk : k = u.length) (e₂ : inProgram (.tensor f g) = inProgram g * inProgram f) (h : Z → R.Perms) (W : FreeGroup ℕ)
    (hW : ∀ z, D z → listValue τ leafV z W = twSlotList τ (h z) (permTwist (inProgram g) (outP g) ρ))
    (pd : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s))))
    (hin : ∀ z, D z → ((AL z).den (σ z)).map Sigma.fst = u ++ u' ∧
      SelPositions (listValue τ leafV z) (st z)
        (T.selWord readers hreaders ((AL z).den (σ z)) (permLift (inProgram (.tensor f g)) ρ)) pd) :
    ∀ z, D z → ((AL z).den ((AL z).move (h z) (permLift (inProgram f) (permLift (outP g) ρ)) ((AL z).take k (σ z)))).map
        Sigma.fst = u ∧
      SelPositions (listValue τ leafV z) (st z) (T.selWord readers hreaders ((AL z).den ((AL z).move (h z)
        (permLift (inProgram f) (permLift (outP g) ρ)) ((AL z).take k (σ z)))) (permLift (inProgram f) (permLift (outP g) ρ)))
        ((pd.take k).map fun p => (W * p.1, p.2)) := by
  intro z hz
  obtain ⟨hl, hp⟩ := hin z hz
  rw [(AL z).den_move, (AL z).den_take]
  refine ⟨?_, ?_⟩
  · change TSel.letters (T.moveSel readers hreaders (h z) _ (((AL z).den (σ z)).take k)) = u
    rw [T.letters_moveSel readers hreaders, TSel.letters, List.map_take, hl, hk, List.take_left' rfl]
  · refine T.selPositions_moveSel readers hreaders hτ (h z) W _ (permLift (inProgram (.tensor f g)) ρ) _ _ ?_ ?_
    · rw [hW z hz, e₂]
      congr 1
      simp only [permTwist, permLift]
      group
    · rw [← T.take_selWord readers hreaders]
      exact hp.take k

/-- **The rest of the input of a tensor product is at positions** at the left lift of the input of the right arm when
the input is: the positions after the part of the left arm. -/
theorem positions_dropTensor {u u' : List (Fin n)} {f g : CExpr S} (ρ : H) (σ : ∀ z, (AL z).Sel) (k : ℕ)
    (hk : k = u.length) (e₂ : inProgram (.tensor f g) = inProgram g * inProgram f) (hf : inProgram f = wordPerm T.σ u)
    (pd : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s))))
    (hin : ∀ z, D z → ((AL z).den (σ z)).map Sigma.fst = u ++ u' ∧
      SelPositions (listValue τ leafV z) (st z)
        (T.selWord readers hreaders ((AL z).den (σ z)) (permLift (inProgram (.tensor f g)) ρ)) pd) :
    ∀ z, D z → ((AL z).den ((AL z).drop k (σ z))).map Sigma.fst = u' ∧
      SelPositions (listValue τ leafV z) (st z)
        (T.selWord readers hreaders ((AL z).den ((AL z).drop k (σ z))) (permLift (inProgram g) ρ)) (pd.drop k) := by
  intro z hz
  obtain ⟨hl, hp⟩ := hin z hz
  rw [(AL z).den_drop]
  refine ⟨by rw [List.map_drop, hl, hk, List.drop_left' rfl], ?_⟩
  have hlift : permLift (inProgram g) ρ =
      wordPerm T.σ (TSel.letters (((AL z).den (σ z)).take k)) * permLift (inProgram (.tensor f g)) ρ := by
    rw [TSel.letters, List.map_take, hl, hk, List.take_left' rfl, ← hf, e₂]
    simp only [permLift]
    group
  rw [hlift, ← T.drop_selWord readers hreaders]
  exact hp.drop k

variable (Q : (z : Z) → H → CExpr S → List (Fin d) → ℕ → (AL z).Sel → Prop)
  (hQc : ∀ z, D z → ∀ (ρ : H) (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel),
    Q z ρ (.comp f g) y off σ → Q z ρ f (y.take (nVars f)) off σ ∧
      Q z ρ g (y.drop (nVars f)) (off + nWord f)
        (outOL code act inProgram outP ws (AL z) (HoutL z) f (y.take (nVars f)) off ρ σ))
  (hQt : ∀ z, D z → ∀ (ρ : H) (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel),
    Q z ρ (.tensor f g) y off σ →
      Q z (permLift (outP g) ρ) f (y.take (nVars f)) off ((AL z).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
        (permLift (inProgram f) (permLift (outP g) ρ)) ((AL z).take (inLen ws f) σ)) ∧
      Q z ρ g (y.drop (nVars f)) (off + nWord f) ((AL z).drop (inLen ws f) σ))
  (J : H → CExpr S → (Z → List (Fin d)) → ℕ → ℕ → Prop)
  (hJc : ∀ (ρ : H) (f g : CExpr S) (y : Z → List (Fin d)) (off vb : ℕ), J ρ (.comp f g) y off vb →
    J ρ f (fun z => (y z).take (nVars f)) off vb ∧
      J ρ g (fun z => (y z).drop (nVars f)) (off + nWord f) (vb + nVars f))
  (hJt : ∀ (ρ : H) (f g : CExpr S) (y : Z → List (Fin d)) (off vb : ℕ), J ρ (.tensor f g) y off vb →
    J (permLift (outP g) ρ) f (fun z => (y z).take (nVars f)) off vb ∧
      J ρ g (fun z => (y z).drop (nVars f)) (off + nWord f) (vb + nVars f))
  (hJL : ∀ (ρ : H) (c : CExpr S) (y : Z → List (Fin d)) (off vb : ℕ), J ρ c y off vb →
    LeavesAt T code outP leafV D c ρ y vb)
  (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    outP c = wordPerm T.σ E.2.1)
  (hleafU : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → wordPerm T.σ E.1 = wordPerm T.σ E.2.1)
  (hleafP : ∀ c : CExpr S, IsLeafC c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ (y : Z → List (Fin d)) (off : ℕ) (ρ : H) (σ : ∀ z, (AL z).Sel)
      (vb : ℕ) (pd : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)))),
      (∀ z, D z → Q z ρ c (y z) off (σ z)) → J ρ c y off vb →
      (∀ z, D z → ((AL z).den (σ z)).map Sigma.fst = E.1 ∧
        SelPositions (listValue τ leafV z) (st z)
          (T.selWord readers hreaders ((AL z).den (σ z)) (permLift (inProgram c) ρ)) pd) →
      ∃ pd' : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s))), ∀ z, D z →
        ((AL z).den (HoutL z c (y z) off ρ (σ z))).map Sigma.fst = E.2.1 ∧
        SelPositions (listValue τ leafV z) (st z)
          (T.selWord readers hreaders ((AL z).den (HoutL z c (y z) off ρ (σ z))) (permLift (outP c) ρ)) pd')

include hτ hQc hQt hJc hJt hJL hinP houtP hleafU hleafP in
/-- **The output walk keeps positions** (Lemmas 13.25, 13.27 and 15.23): at a node with an expansion
whose inputs satisfy the invariant of the walk and whose variables from a base carry the stored lists of its
occurrences, an input at positions at the left lift of the input gives an output at positions at the left lift of the
output, when every leaf does. The left arm of a tensor product moves its part of the input by the top label of the right
arm, whose stored list with the twist of the right arm is the value of the root word of the right arm. -/
theorem outOL_positions : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ (y : Z → List (Fin d)) (off : ℕ) (ρ : H) (σ : ∀ z, (AL z).Sel)
      (vb : ℕ) (pd : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)))),
      (∀ z, D z → Q z ρ c (y z) off (σ z)) → J ρ c y off vb →
      (∀ z, D z → ((AL z).den (σ z)).map Sigma.fst = E.1 ∧
        SelPositions (listValue τ leafV z) (st z)
          (T.selWord readers hreaders ((AL z).den (σ z)) (permLift (inProgram c) ρ)) pd) →
      ∃ pd' : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s))), ∀ z, D z →
        ((AL z).den (outOL code act inProgram outP ws (AL z) (HoutL z) c (y z) off ρ (σ z))).map Sigma.fst = E.2.1 ∧
        SelPositions (listValue τ leafV z) (st z)
          (T.selWord readers hreaders ((AL z).den (outOL code act inProgram outP ws (AL z) (HoutL z) c (y z) off ρ (σ z)))
            (permLift (outP c) ρ)) pd'
  | .comp f g, E, ps, hE, y, off, ρ, σ, vb, pd, hQ, hLv, hin => by
      have hE₀ := hE
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
      obtain ⟨hLf, hLg⟩ := hJc ρ f g y off vb hLv
      have e₁ : outP f = inProgram g := (houtP f hf).trans (hinP g hg).symm
      have e₂ : inProgram (.comp f g) = inProgram f := (hinP _ hE₀).trans (hinP f hf).symm
      have e₃ : outP (.comp f g) = outP g := (houtP _ hE₀).trans (houtP g hg).symm
      rw [e₂] at hin
      obtain ⟨pdf, hpf⟩ := outOL_positions f hf _ off ρ σ vb pd (fun z hz => (hQc z hz _ f g _ off _ (hQ z hz)).1)
        hLf hin
      rw [e₁] at hpf
      obtain ⟨pdg, hpg⟩ := outOL_positions g hg _ (off + nWord f) ρ _ (vb + nVars f) pdf
        (fun z hz => (hQc z hz _ f g _ off _ (hQ z hz)).2) hLg hpf
      rw [e₃]
      exact ⟨pdg, hpg⟩
  | .tensor f g, E, ps, hE, y, off, ρ, σ, vb, pd, hQ, hLv, hin => by
      have hE₀ := hE
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
      obtain ⟨hLf, hLg⟩ := hJt ρ f g y off vb hLv
      have hlen : inLen ws f = u.length := (inLen_spec X ws f hf).symm
      have e₂ : inProgram (.tensor f g) = inProgram g * inProgram f := by
        rw [hinP _ hE₀, hinP f hf, hinP g hg]
        exact wordPerm_append T.σ u u'
      have e₃ : outP (.tensor f g) = outP g * outP f := by
        rw [houtP _ hE₀, houtP f hf, houtP g hg]
        exact wordPerm_append T.σ v v'
      have hW : ∀ z, D z → listValue τ leafV z (CExpr.rootListAt g FreeGroup.of (vb + nVars f)) =
          twSlotList τ (topCL code act inProgram outP g ((y z).drop (nVars f)) ρ) (permTwist (inProgram g) (outP g) ρ) := by
        intro z hz
        rw [twSlotList_topCL_eq_rootListAt code act inProgram outP τ hτ.act hτ.mul hinP houtP hleafU (leafV z) g hg ρ
          ((y z).drop (nVars f)) (vb + nVars f) (hJL _ _ _ _ _ hLg z hz)]
        exact (CExpr.rootListAt_eq_lift (fun j => twSlotList τ (leafV z j).1 (leafV z j).2) g (vb + nVars f)).symm
      obtain ⟨pdf, hpf⟩ := outOL_positions f hf _ off (permLift (outP g) ρ) _ vb _
        (fun z hz => (hQt z hz _ f g _ off _ (hQ z hz)).1) hLf
        (positions_moveTake T hreaders act inProgram outP AL τ leafV st D hτ ρ σ (inLen ws f) hlen e₂ _ _ hW pd hin)
      obtain ⟨pdg, hpg⟩ := outOL_positions g hg _ (off + nWord f) ρ _ (vb + nVars f) _
        (fun z hz => (hQt z hz _ f g _ off _ (hQ z hz)).2) hLg
        (positions_dropTensor T hreaders inProgram AL τ leafV st D ρ σ (inLen ws f) hlen e₂ (hinP f hf) pd hin)
      refine ⟨pdf ++ pdg, fun z hz => ?_⟩
      obtain ⟨hlf, hqf⟩ := hpf z hz
      obtain ⟨hlg, hqg⟩ := hpg z hz
      change ((AL z).den ((AL z).cat _ _)).map Sigma.fst = v ++ v' ∧
        SelPositions (listValue τ leafV z) (st z) (T.selWord readers hreaders ((AL z).den ((AL z).cat _ _))
          (permLift (outP (.tensor f g)) ρ)) (pdf ++ pdg)
      rw [(AL z).den_cat, List.map_append, hlf, hlg, e₃]
      refine ⟨rfl, ?_⟩
      have hμ : permLift (outP g * outP f) ρ = permLift (outP f) (permLift (outP g) ρ) := by
        simp only [permLift]
        group
      rw [T.selWord_append readers hreaders _ _ _ (permLift (outP g) ρ) (by
        rw [TSel.letters, hlf, ← houtP f hf]
        simp only [permLift]
        group), hμ]
      exact hqf.append hqg
  | .occ k, _, _, hE, y, off, ρ, σ, vb, pd, hQ, hLv, hin => hleafP (.occ k) trivial hE y off ρ σ vb pd hQ hLv hin
  | .read a, _, _, hE, y, off, ρ, σ, vb, pd, hQ, hLv, hin => hleafP (.read a) trivial hE y off ρ σ vb pd hQ hLv hin
  | .select ls, _, _, hE, y, off, ρ, σ, vb, pd, hQ, hLv, hin =>
      hleafP (.select ls) trivial hE y off ρ σ vb pd hQ hLv hin
  | .table l a b, _, _, hE, y, off, ρ, σ, vb, pd, hQ, hLv, hin =>
      hleafP (.table l a b) trivial hE y off ρ σ vb pd hQ hLv hin
  | .identity w, _, _, hE, y, off, ρ, σ, vb, pd, hQ, hLv, hin =>
      hleafP (.identity w) trivial hE y off ρ σ vb pd hQ hLv hin
  | .cup w, _, _, hE, y, off, ρ, σ, vb, pd, hQ, hLv, hin => hleafP (.cup w) trivial hE y off ρ σ vb pd hQ hLv hin
  | .cap w, _, _, hE, y, off, ρ, σ, vb, pd, hQ, hLv, hin => hleafP (.cap w) trivial hE y off ρ σ vb pd hQ hLv hin

/-- **A node of the walk read at positions** (Section 12): its node expands, its input satisfies the
invariant of the walk at every tuple of the domain, the variables from a base carry the stored lists of its
occurrences, and at every tuple of the domain its input has the input letters of the expansion at fixed positions at
the left lift of the input. -/
def VisitPositions (v : RowVisit S H Z (fun z => (AL z).Sel) d) : Prop :=
  ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ) (vb : ℕ) (pd : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)))),
    CExpr.expandVars X ws v.node = some (E, ps) ∧ (∀ z, D z → Q z v.ρ v.node (v.y z) v.off (v.σ z)) ∧
      J v.ρ v.node v.y v.off vb ∧
      ∀ z, D z → ((AL z).den (v.σ z)).map Sigma.fst = E.1 ∧
        SelPositions (listValue τ leafV z) (st z)
          (T.selWord readers hreaders ((AL z).den (v.σ z)) (permLift (inProgram v.node) v.ρ)) pd

/-- **A closed root with the empty input reads its input at positions** when its input satisfies the invariant of the
walk and its variables from a base carry the stored lists of its occurrences. -/
theorem visitPositions_root {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d} {e : OExpr S [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws v₀.node = some (⟨[], [], e⟩, ps))
    (hQ : ∀ z, D z → Q z v₀.ρ v₀.node (v₀.y z) v₀.off (v₀.σ z)) {vb : ℕ} (hJ : J v₀.ρ v₀.node v₀.y v₀.off vb)
    (hden : ∀ z, D z → ((AL z).den (v₀.σ z)).map Sigma.fst = []) :
    VisitPositions T hreaders inProgram X ws AL τ leafV st D Q J v₀ := by
  refine ⟨⟨[], [], e⟩, ps, vb, [], hE, hQ, hJ, fun z hz => ⟨hden z hz, ?_⟩⟩
  rw [List.map_eq_nil_iff.mp (hden z hz)]
  exact List.Forall₂.nil

variable (hQ1 : ∀ z, D z → ∀ (ρ : H) (c : CExpr S) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel),
    Q z ρ c y off σ → Q z ρ c y off ((AL z).move 1 (permLift (inProgram c) ρ) σ))
  (hact1 : ∀ t, act t 1 = 1)

include hτ hQc hQt hJc hJt hJL hinP houtP hleafU hleafP hQ1 hact1 in
/-- **Every node reached by the walk reads its input at positions** (Lemmas 12.9, 13.25, 13.27 and 15.23) when the root
does: the first arm of a composite reads the input of the composite, the second the output of the first on the input
moved by `1` (`outOL_positions`), the left arm of a tensor product its part of the input moved by the top label of the
right arm, whose stored list with the twist of the right arm is the value of the root word of the right arm, and the
right arm the rest. -/
theorem rowVisits_positions (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)
    {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v)
    (h₀ : VisitPositions T hreaders inProgram X ws AL τ leafV st D Q J v₀) :
    VisitPositions T hreaders inProgram X ws AL τ leafV st D Q J v := by
  induction hv with
  | root => exact h₀
  | @compL v f g _ hnode _ ih =>
      obtain ⟨E, ps, vb, pd, hE, hQ, hLv, hin⟩ := ih
      rw [hnode] at hE hQ hLv hin
      have hE₀ := hE
      obtain ⟨u, v', w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
      have e₂ : inProgram (.comp f g) = inProgram f := (hinP _ hE₀).trans (hinP f hf).symm
      rw [e₂] at hin
      exact ⟨_, _, vb, pd, hf, fun z hz => (hQc z hz _ f g _ _ _ (hQ z hz)).1, (hJc _ f g _ _ _ hLv).1, hin⟩
  | @compR v f g _ hnode _ ih =>
      obtain ⟨E, ps, vb, pd, hE, hQ, hLv, hin⟩ := ih
      rw [hnode] at hE hQ hLv hin
      have hE₀ := hE
      obtain ⟨u, v', w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
      have e₁ : outP f = inProgram g := (houtP f hf).trans (hinP g hg).symm
      have e₂ : inProgram (.comp f g) = inProgram f := (hinP _ hE₀).trans (hinP f hf).symm
      have hQm : ∀ z, D z → Q z v.ρ (.comp f g) (v.y z) v.off ((AL z).move 1 (permLift (inProgram f) v.ρ) (v.σ z)) :=
        fun z hz => by
          rw [← e₂]
          exact hQ1 z hz _ _ _ _ _ (hQ z hz)
      rw [e₂] at hin
      have hmv : ∀ z, D z → ((AL z).den ((AL z).move 1 (permLift (inProgram f) v.ρ) (v.σ z))).map Sigma.fst = u ∧
          SelPositions (listValue τ leafV z) (st z) (T.selWord readers hreaders
            ((AL z).den ((AL z).move 1 (permLift (inProgram f) v.ρ) (v.σ z))) (permLift (inProgram f) v.ρ))
            (pd.map fun p => (1 * p.1, p.2)) := by
        intro z hz
        obtain ⟨hl, hp⟩ := hin z hz
        rw [(AL z).den_move]
        refine ⟨(T.letters_moveSel readers hreaders 1 _ _).trans hl, ?_⟩
        refine T.selPositions_moveSel readers hreaders hτ 1 1 _ _ _ pd ?_ hp
        rw [map_one, inv_mul_cancel, twSlotList_one, twist_one_of_mul τ hτ.mul]
      obtain ⟨pdf, hpf⟩ := outOL_positions T hreaders code act inProgram outP X ws AL HoutL τ leafV st D hτ Q hQc hQt J hJc
        hJt hJL hinP houtP hleafU hleafP f hf (fun z => (v.y z).take (nVars f)) v.off v.ρ _ vb _
        (fun z hz => (hQc z hz _ f g _ _ _ (hQm z hz)).1) (hJc _ f g _ _ _ hLv).1 hmv
      rw [e₁] at hpf
      exact ⟨_, _, vb + nVars f, pdf, hg, fun z hz => (hQc z hz _ f g _ _ _ (hQm z hz)).2, (hJc _ f g _ _ _ hLv).2,
        hpf⟩
  | @tensorL v f g _ hnode ih =>
      obtain ⟨E, ps, vb, pd, hE, hQ, hLv, hin⟩ := ih
      rw [hnode] at hE hQ hLv hin
      have hE₀ := hE
      obtain ⟨u, v', u', v'', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
      have hlen : inLen ws f = u.length := (inLen_spec X ws f hf).symm
      have e₂ : inProgram (.tensor f g) = inProgram g * inProgram f := by
        rw [hinP _ hE₀, hinP f hf, hinP g hg]
        exact wordPerm_append T.σ u u'
      have hW : ∀ z, D z → listValue τ leafV z (CExpr.rootListAt g FreeGroup.of (vb + nVars f)) =
          twSlotList τ (topCL code act inProgram outP g ((v.y z).drop (nVars f)) v.ρ) (permTwist (inProgram g) (outP g) v.ρ) := by
        intro z hz
        rw [twSlotList_topCL_eq_rootListAt code act inProgram outP τ hτ.act hτ.mul hinP houtP hleafU (leafV z) g hg v.ρ
          ((v.y z).drop (nVars f)) (vb + nVars f) (hJL _ _ _ _ _ (hJt _ f g _ _ _ hLv).2 z hz)]
        exact (CExpr.rootListAt_eq_lift (fun j => twSlotList τ (leafV z j).1 (leafV z j).2) g (vb + nVars f)).symm
      change VisitPositions T hreaders inProgram X ws AL τ leafV st D Q J ⟨f, v.off, permLift (outP g) v.ρ,
        fun z => (v.y z).take (nVars f), fun z => (AL z).move (topCL code act inProgram outP g ((v.y z).drop (nVars f)) v.ρ *
          act (permTwist (inProgram g) (outP g) v.ρ) 1) (permLift (inProgram f) (permLift (outP g) v.ρ))
            ((AL z).take (inLen ws f) (v.σ z))⟩
      simp only [hact1, mul_one]
      exact ⟨_, _, vb, _, hf, fun z hz => (hQt z hz _ f g _ _ _ (hQ z hz)).1, (hJt _ f g _ _ _ hLv).1,
        positions_moveTake T hreaders act inProgram outP AL τ leafV st D hτ v.ρ v.σ (inLen ws f) hlen e₂ _ _ hW pd hin⟩
  | @tensorR v f g _ hnode ih =>
      obtain ⟨E, ps, vb, pd, hE, hQ, hLv, hin⟩ := ih
      rw [hnode] at hE hQ hLv hin
      have hE₀ := hE
      obtain ⟨u, v', u', v'', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
      have hlen : inLen ws f = u.length := (inLen_spec X ws f hf).symm
      have e₂ : inProgram (.tensor f g) = inProgram g * inProgram f := by
        rw [hinP _ hE₀, hinP f hf, hinP g hg]
        exact wordPerm_append T.σ u u'
      exact ⟨_, _, vb + nVars f, _, hg, fun z hz => (hQt z hz _ f g _ _ _ (hQ z hz)).2, (hJt _ f g _ _ _ hLv).2,
        positions_dropTensor T hreaders inProgram AL τ leafV st D v.ρ v.σ (inLen ws f) hlen e₂ (hinP f hf) pd hin⟩

include hτ hQc hQt hJc hJt hJL hinP houtP hleafU hleafP hQ1 in
/-- **The output of a node of the walk read at positions is at positions** (Section 12): its output on
its input moved by `1` (`RowVisit.outSel`), at the left lift of its output word. -/
theorem visit_outPositions {v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (hv : VisitPositions T hreaders inProgram X ws AL τ leafV st D Q J v) :
    ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ) (pd : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)))),
      CExpr.expandVars X ws v.node = some (E, ps) ∧ ∀ z, D z →
        ((AL z).den (outOL code act inProgram outP ws (AL z) (HoutL z) v.node (v.y z) v.off v.ρ
          ((AL z).move 1 (permLift (inProgram v.node) v.ρ) (v.σ z)))).map Sigma.fst = E.2.1 ∧
        SelPositions (listValue τ leafV z) (st z) (T.selWord readers hreaders
          ((AL z).den (outOL code act inProgram outP ws (AL z) (HoutL z) v.node (v.y z) v.off v.ρ
            ((AL z).move 1 (permLift (inProgram v.node) v.ρ) (v.σ z)))) (permLift (outP v.node) v.ρ)) pd := by
  obtain ⟨E, ps, vb, pd, hE, hQ, hJ, hin⟩ := hv
  have hmv : ∀ z, D z → ((AL z).den ((AL z).move 1 (permLift (inProgram v.node) v.ρ) (v.σ z))).map Sigma.fst = E.1 ∧
      SelPositions (listValue τ leafV z) (st z) (T.selWord readers hreaders
        ((AL z).den ((AL z).move 1 (permLift (inProgram v.node) v.ρ) (v.σ z))) (permLift (inProgram v.node) v.ρ))
        (pd.map fun p => (1 * p.1, p.2)) := by
    intro z hz
    obtain ⟨hl, hp⟩ := hin z hz
    rw [(AL z).den_move]
    refine ⟨(T.letters_moveSel readers hreaders 1 _ _).trans hl, ?_⟩
    refine T.selPositions_moveSel readers hreaders hτ 1 1 _ _ _ pd ?_ hp
    rw [map_one, inv_mul_cancel, twSlotList_one, twist_one_of_mul τ hτ.mul]
  obtain ⟨pd', hpd'⟩ := outOL_positions T hreaders code act inProgram outP X ws AL HoutL τ leafV st D hτ Q hQc hQt J hJc hJt
    hJL hinP houtP hleafU hleafP v.node hE v.y v.off v.ρ _ vb _ (fun z hz => hQ1 z hz _ _ _ _ _ (hQ z hz)) hJ hmv
  exact ⟨E, ps, pd', hE, hpd'⟩

end Walk

/-! ## The output selected words of labelled expressions -/

section Labelled

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (T : LiftedLetters R n H) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)
  (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) {Z : Type} (leafV : Z → ℕ → R.Perms × H) {K : ℕ}
  (st : Z → Fin K → Σ s, Fin (R.slots s)) (D : Z → Prop)

/-- **A family of labellings of an expression whose nodes keep positions** (Lemmas 13.25, 13.27 and 15.23): on the
domain its coupons carry inputs at positions to outputs at positions, the slots of its readers are at fixed positions,
and the top label of the second arm of every tensor product, with the twist of that arm, acts by the value of a free
word. -/
def PosNodes : (ρ : H) → {u v : List (Fin n)} → (e : Expr S u v) → (Z → Expr.Labels R.Perms readers e) → Prop
  | ρ, _, _, .coupon k, ℓ => ∀ (tu : Z → TSel readers) (pd : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)))),
      (∀ z, D z → TSel.letters (tu z) = S.input k ∧ SelPositions (listValue τ leafV z) (st z)
        (T.selWord readers hreaders (tu z) (leftLift T.σ (S.input k) ρ)) pd) →
      ∃ pd' : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s))), ∀ z, D z →
        SelPositions (listValue τ leafV z) (st z)
          (T.selWord readers hreaders (couponOutL ρ k (ℓ z) (tu z)) (leftLift T.σ (S.output k) ρ)) pd'
  | _, _, _, .id _, _ => True
  | ρ, _, _, .read a, ℓ => ∃ p : FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)), ∀ z, D z →
      (⟨R.letterSort (T.lo (leftLift T.σ [a] ρ) a), R.readerSlot (T.lo (leftLift T.σ [a] ρ) a) (finCongr (hreaders
          (leftLift T.σ [a] ρ) a).symm (ℓ z).2)⟩ :
        Σ s, Fin (R.slots s)) = listValue τ leafV z p.1 (p.2.elim (st z) id)
  | ρ, _, _, .comp f g, ℓ => PosNodes ρ f (fun z => (ℓ z).2.1) ∧ PosNodes ρ g (fun z => (ℓ z).2.2)
  | ρ, _, _, .tensor (u' := u') (v' := v') f g, ℓ => PosNodes (leftLift T.σ v' ρ) f (fun z => (ℓ z).2.1) ∧
      PosNodes ρ g (fun z => (ℓ z).2.2) ∧ ∃ W : FreeGroup ℕ, ∀ z, D z →
        listValue τ leafV z W = twSlotList τ (Expr.top g (ℓ z).2.2) (nodeTwist T.σ u' v' ρ)

variable {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

include hreaders in
/-- **The output selected words of labelled expressions whose nodes keep positions are at
positions** (Lemmas 13.25, 13.27 and 15.23): an input at positions at the left lift of the input
gives an output at positions at the left lift of
the output; a tensor product moves the part of its first arm by the top label of its second arm. -/
theorem outSelL_positions (hτ : SlotTwist T A act readers hreaders τ)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k → (couponOutL ρ k g tu).letters = S.output k) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Z → Expr.Labels R.Perms readers e) (tu : Z → TSel readers)
      (pd : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)))),
      PosNodes T hreaders couponOutL τ leafV st D ρ e ℓ →
      (∀ z, D z → TSel.letters (tu z) = u ∧ SelPositions (listValue τ leafV z) (st z)
        (T.selWord readers hreaders (tu z) (leftLift T.σ u ρ)) pd) →
      ∃ pd' : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s))), ∀ z, D z →
        TSel.letters (T.outSelL readers hreaders couponOutL ρ e (ℓ z) (tu z)) = v ∧
        SelPositions (listValue τ leafV z) (st z)
          (T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e (ℓ z) (tu z)) (leftLift T.σ v ρ)) pd'
  | ρ, _, _, .coupon k, ℓ, tu, pd, hN, hin => by
      obtain ⟨pd', hp⟩ := hN tu pd hin
      exact ⟨pd', fun z hz => ⟨couponLetters ρ k (ℓ z) (tu z) (hin z hz).1, hp z hz⟩⟩
  | _, _, _, .id _, _, _, pd, _, hin => ⟨pd, hin⟩
  | ρ, _, _, .read a, ℓ, tu, _, hN, _ => by
      obtain ⟨p, hp⟩ := hN
      exact ⟨[p], fun z hz => ⟨rfl, List.Forall₂.cons (hp z hz) List.Forall₂.nil⟩⟩
  | ρ, _, _, .comp f g, ℓ, tu, pd, hN, hin => by
      obtain ⟨pdf, hpf⟩ := outSelL_positions hτ couponLetters ρ f (fun z => (ℓ z).2.1) tu pd hN.1 hin
      obtain ⟨pdg, hpg⟩ := outSelL_positions hτ couponLetters ρ g (fun z => (ℓ z).2.2) _ pdf hN.2 hpf
      exact ⟨pdg, hpg⟩
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, ℓ, tu, pd, hN, hin => by
      obtain ⟨hNf, hNg, W, hW⟩ := hN
      have hmv : ∀ z, D z → TSel.letters (T.moveSel readers hreaders (Expr.top g (ℓ z).2.2)
            (leftLift T.σ u (leftLift T.σ v' ρ)) ((tu z).take u.length)) = u ∧
          SelPositions (listValue τ leafV z) (st z) (T.selWord readers hreaders (T.moveSel readers hreaders
            (Expr.top g (ℓ z).2.2) (leftLift T.σ u (leftLift T.σ v' ρ)) ((tu z).take u.length))
            (leftLift T.σ u (leftLift T.σ v' ρ))) ((pd.take u.length).map fun p => (W * p.1, p.2)) := by
        intro z hz
        obtain ⟨hl, hp⟩ := hin z hz
        refine ⟨by rw [T.letters_moveSel readers hreaders, TSel.letters_take, hl, List.take_left' rfl], ?_⟩
        refine T.selPositions_moveSel readers hreaders hτ _ W _ (leftLift T.σ (u ++ u') ρ) _ _ ?_ ?_
        · rw [hW z hz]
          congr 1
          simp only [nodeTwist, leftLift, wordPerm_append]
          group
        · rw [← T.take_selWord readers hreaders]
          exact hp.take u.length
      have hdr : ∀ z, D z → TSel.letters ((tu z).drop u.length) = u' ∧
          SelPositions (listValue τ leafV z) (st z)
            (T.selWord readers hreaders ((tu z).drop u.length) (leftLift T.σ u' ρ)) (pd.drop u.length) := by
        intro z hz
        obtain ⟨hl, hp⟩ := hin z hz
        refine ⟨by rw [TSel.letters_drop, hl, List.drop_left' rfl], ?_⟩
        have hlift : leftLift T.σ u' ρ =
            wordPerm T.σ (TSel.letters ((tu z).take u.length)) * leftLift T.σ (u ++ u') ρ := by
          rw [TSel.letters_take, hl, List.take_left' rfl]
          simp only [leftLift, wordPerm_append]
          group
        rw [hlift, ← T.drop_selWord readers hreaders]
        exact hp.drop u.length
      obtain ⟨pdf, hpf⟩ := outSelL_positions hτ couponLetters _ f (fun z => (ℓ z).2.1) _ _ hNf hmv
      obtain ⟨pdg, hpg⟩ := outSelL_positions hτ couponLetters ρ g (fun z => (ℓ z).2.2) _ _ hNg hdr
      refine ⟨pdf ++ pdg, fun z hz => ?_⟩
      obtain ⟨hlf, hqf⟩ := hpf z hz
      obtain ⟨hlg, hqg⟩ := hpg z hz
      change TSel.letters (T.outSelL readers hreaders couponOutL _ f _ _ ++
          T.outSelL readers hreaders couponOutL ρ g _ _) = v ++ v' ∧
        SelPositions (listValue τ leafV z) (st z) (T.selWord readers hreaders
          (T.outSelL readers hreaders couponOutL _ f _ _ ++ T.outSelL readers hreaders couponOutL ρ g _ _)
          (leftLift T.σ (v ++ v') ρ)) (pdf ++ pdg)
      refine ⟨by rw [TSel.letters_append, hlf, hlg], ?_⟩
      have hμ : leftLift T.σ (v ++ v') ρ = leftLift T.σ v (leftLift T.σ v' ρ) := by
        simp only [leftLift, wordPerm_append]
        group
      rw [T.selWord_append readers hreaders _ _ _ (leftLift T.σ v' ρ) (by
        rw [hlf, hμ]
        simp only [leftLift]
        group), hμ]
      exact hqf.append hqg

end Labelled

/-! ## The reader legs at positions -/

section Legs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (T : LiftedLetters R n H) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) {Z : Type} (leafV : Z → ℕ → R.Perms × H) {K : ℕ}
  (st : Z → Fin K → Σ s, Fin (R.slots s)) (D : Z → Prop)

/-- **The reader legs of a family of labellings are at positions** (Section 12): at every coordinate of the
kind of a reader of a typed letter, the code of the labelling is, on the domain, a slot of the letter whose global slot
is the image of a fixed start under the value of a fixed free word. -/
def PosLegs (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Z → Expr.Labels R.Perms readers e) : Prop :=
  ∀ j, j < Expr.arity e → ∀ x, T.kindAt ρ e j = .reader x →
    ∃ p : FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)), ∀ z, D z → ∃ (t : Fin d) (i : Fin (R.readerCount x)),
      (Expr.encode code hr e (ℓ z))[j]? = some t ∧ t.val = i.val ∧
        (⟨R.letterSort x, R.readerSlot x i⟩ : Σ s, Fin (R.slots s)) = listValue τ leafV z p.1 (p.2.elim (st z) id)

variable {T code hr τ leafV st D}

/-- The reader legs of the first arm of a composite are at positions when those of the composite are. -/
theorem PosLegs.comp_left {ρ : H} {u v w : List (Fin n)} {f : Expr S u v} {g : Expr S v w}
    {ℓ : Z → Expr.Labels R.Perms readers (Expr.comp f g)} (h : PosLegs T code hr τ leafV st D ρ (Expr.comp f g) ℓ) :
    PosLegs T code hr τ leafV st D ρ f (fun z => (ℓ z).2.1) := by
  intro j hj x hx
  rw [← T.kindAt_comp_left ρ f g j hj] at hx
  obtain ⟨p, hp⟩ := h (j + 1) (by simp only [Expr.arity]; omega) x hx
  refine ⟨p, fun z hz => ?_⟩
  obtain ⟨t, i, ht, hti, hti'⟩ := hp z hz
  rw [Expr.encode_comp_getElem?_left code hr f g (ℓ z) j hj] at ht
  exact ⟨t, i, ht, hti, hti'⟩

/-- The reader legs of the second arm of a composite are at positions when those of the composite are. -/
theorem PosLegs.comp_right {ρ : H} {u v w : List (Fin n)} {f : Expr S u v} {g : Expr S v w}
    {ℓ : Z → Expr.Labels R.Perms readers (Expr.comp f g)} (h : PosLegs T code hr τ leafV st D ρ (Expr.comp f g) ℓ) :
    PosLegs T code hr τ leafV st D ρ g (fun z => (ℓ z).2.2) := by
  intro j hj x hx
  have hj' : Expr.arity f ≤ j + Expr.arity f := Nat.le_add_left _ _
  have hk : T.kindAt ρ (Expr.comp f g) (j + Expr.arity f + 1) = T.kindAt ρ g j := by
    rw [T.kindAt_comp_right ρ f g _ hj', Nat.add_sub_cancel]
  rw [← hk] at hx
  obtain ⟨p, hp⟩ := h (j + Expr.arity f + 1) (by simp only [Expr.arity]; omega) x hx
  refine ⟨p, fun z hz => ?_⟩
  obtain ⟨t, i, ht, hti, hti'⟩ := hp z hz
  rw [Expr.encode_comp_getElem?_right code hr f g (ℓ z) _ hj', Nat.add_sub_cancel] at ht
  exact ⟨t, i, ht, hti, hti'⟩

/-- The reader legs of the first arm of a tensor product are at positions, at its lift, when those of the tensor
product are. -/
theorem PosLegs.tensor_left {ρ : H} {u v u' v' : List (Fin n)} {f : Expr S u v} {g : Expr S u' v'}
    {ℓ : Z → Expr.Labels R.Perms readers (Expr.tensor f g)}
    (h : PosLegs T code hr τ leafV st D ρ (Expr.tensor f g) ℓ) :
    PosLegs T code hr τ leafV st D (leftLift T.σ v' ρ) f (fun z => (ℓ z).2.1) := by
  intro j hj x hx
  rw [← T.kindAt_tensor_left ρ f g j hj] at hx
  obtain ⟨p, hp⟩ := h (j + 1) (by simp only [Expr.arity]; omega) x hx
  refine ⟨p, fun z hz => ?_⟩
  obtain ⟨t, i, ht, hti, hti'⟩ := hp z hz
  rw [Expr.encode_tensor_getElem?_left code hr f g (ℓ z) j hj] at ht
  exact ⟨t, i, ht, hti, hti'⟩

/-- The reader legs of the second arm of a tensor product are at positions when those of the tensor product are. -/
theorem PosLegs.tensor_right {ρ : H} {u v u' v' : List (Fin n)} {f : Expr S u v} {g : Expr S u' v'}
    {ℓ : Z → Expr.Labels R.Perms readers (Expr.tensor f g)}
    (h : PosLegs T code hr τ leafV st D ρ (Expr.tensor f g) ℓ) :
    PosLegs T code hr τ leafV st D ρ g (fun z => (ℓ z).2.2) := by
  intro j hj x hx
  have hj' : Expr.arity f ≤ j + Expr.arity f := Nat.le_add_left _ _
  have hk : T.kindAt ρ (Expr.tensor f g) (j + Expr.arity f + 1) = T.kindAt ρ g j := by
    rw [T.kindAt_tensor_right ρ f g _ hj', Nat.add_sub_cancel]
  rw [← hk] at hx
  obtain ⟨p, hp⟩ := h (j + Expr.arity f + 1) (by simp only [Expr.arity]; omega) x hx
  refine ⟨p, fun z hz => ?_⟩
  obtain ⟨t, i, ht, hti, hti'⟩ := hp z hz
  rw [Expr.encode_tensor_getElem?_right code hr f g (ℓ z) _ hj', Nat.add_sub_cancel] at ht
  exact ⟨t, i, ht, hti, hti'⟩

include hreaders in
/-- **The slot of a reader whose legs are at positions is at a position** (the reader condition of `PosNodes`). -/
theorem PosLegs.read {ρ : H} {a : Fin n} {ℓ : Z → Expr.Labels R.Perms readers (Expr.read (S := S) a)}
    (h : PosLegs T code hr τ leafV st D ρ (Expr.read a) ℓ) :
    ∃ p : FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)), ∀ z, D z →
      (⟨R.letterSort (T.lo (leftLift T.σ [a] ρ) a), R.readerSlot (T.lo (leftLift T.σ [a] ρ) a) (finCongr (hreaders
          (leftLift T.σ [a] ρ) a).symm (ℓ z).2)⟩ :
        Σ s, Fin (R.slots s)) = listValue τ leafV z p.1 (p.2.elim (st z) id) := by
  obtain ⟨p, hp⟩ := h 1 (by simp only [Expr.arity]; omega) _ rfl
  refine ⟨p, fun z hz => ?_⟩
  obtain ⟨t, i, ht, hti, hti'⟩ := hp z hz
  have ht' : t = Expr.readerLetter hr (ℓ z).2 := Option.some.inj ht.symm
  have hi : i = finCongr (hreaders (leftLift T.σ [a] ρ) a).symm (ℓ z).2 := by
    apply Fin.ext
    rw [← hti, ht']
    rfl
  rw [← hi]
  exact hti'

/-- **The reader legs of a family of labellings reading the variables and the turns at the values of the group words
are at positions** (Lemmas 12.7, 13.27 and 15.23): every reader coordinate is a variable or
a turn coordinate; a reader variable reads the slot of its start, and a turn is a fixed slot, the image of the slot of
the start of its start variable under the value of a fixed free word at a reference slot accepted by `refOK`, or at a
fixed position at the other reference slots, the rails (`hrail`). -/
theorem posLegs_of_turnValues (hcount : ∀ x, 0 < R.readerCount x) {ρ : H} {u v : List (Fin n)} {e : Expr S u v}
    (ℓ : Z → Expr.Labels R.Perms readers e) (ps wc : List ℕ) (y τs : Z → List (Fin d)) (sv : ℕ → ℕ)
    (Wm : ℕ → FreeGroup ℕ) (lit : ℕ → Option (Σ a : Fin R.letters, Fin (R.readerCount a))) (refOK : ℕ → Prop)
    (hy : ∀ z, D z → Agrees code hr e (ℓ z) ps (y z)) (hτs : ∀ z, D z → Agrees code hr e (ℓ z) wc (τs z))
    (htv : ∀ z, D z → SymPlGH.Record.Direct.TurnValuesAtK refOK (fun j => T.kindAt ρ e j) wc ps sv
      (fun m => listValue τ leafV z (Wm m)) lit (y z) (τs z))
    (hrail : ∀ m (hm : m < wc.length), lit m = none → ¬ refOK m →
      ∃ p : FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)), ∀ z, D z → ∀ (t : Fin d) (x : Fin R.letters)
        (i : Fin (R.readerCount x)), (τs z)[m]? = some t → T.kindAt ρ e wc[m] = .reader x → t.val = i.val →
          (⟨R.letterSort x, R.readerSlot x i⟩ : Σ s, Fin (R.slots s)) = listValue τ leafV z p.1 (p.2.elim (st z) id))
    (hcov : ∀ j, j < Expr.arity e → ∀ x, T.kindAt ρ e j = .reader x → j ∈ ps ∨ j ∈ wc)
    (hstart : ∀ i, i < ps.length → ∀ x, T.kindAt ρ e (ps.getD i 0) = .reader x → ∃ r : Fin K, ∀ z, D z →
      ∃ is : Fin (R.readerCount x), ((y z)[i]?).map Fin.val = some is.val ∧ st z r = ⟨R.letterSort x, R.readerSlot x
          is⟩) :
    PosLegs T code hr τ leafV st D ρ e ℓ := by
  classical
  intro j hj x hx
  by_cases hjp : j ∈ ps
  · obtain ⟨i, hi, hij⟩ := List.mem_iff_getElem.mp hjp
    have hk : T.kindAt ρ e (ps.getD i 0) = .reader x := by
      rw [List.getD_eq_getElem _ _ hi, hij]
      exact hx
    obtain ⟨r, hr'⟩ := hstart i hi x hk
    refine ⟨(1, .inl r), fun z hz => ?_⟩
    have hiy : i < (y z).length := (hy z hz).length_eq ▸ hi
    have hag := (hy z hz).get hi hiy
    obtain ⟨is, hval, hst⟩ := hr' z hz
    refine ⟨(y z)[i], is, ?_, ?_, ?_⟩
    · rw [← hij]
      exact hag
    · rw [List.getElem?_eq_getElem hiy] at hval
      exact Option.some.inj hval
    · rw [map_one]
      exact hst.symm
  · have hjw : j ∈ wc := (hcov j hj x hx).resolve_left hjp
    obtain ⟨m, hm, hmj⟩ := List.mem_iff_getElem.mp hjw
    -- the turn of the coordinate at every point of the domain
    have hturn : ∀ z, D z → ∃ (t : Fin d) (i : Fin (R.readerCount x)),
        (Expr.encode code hr e (ℓ z))[j]? = some t ∧ t.val = i.val ∧ (τs z)[m]? = some t ∧
        (∀ e₀, lit m = some e₀ → (⟨x, i⟩ : Σ a : Fin R.letters, Fin (R.readerCount a)) = e₀) ∧
        (lit m = none → refOK m → ∃ (xs : Fin R.letters) (is : Fin (R.readerCount xs)),
          T.kindAt ρ e (ps.getD (sv m) 0) = .reader xs ∧ ((y z)[sv m]?).map Fin.val = some is.val ∧
          (⟨R.letterSort x, R.readerSlot x i⟩ : Σ s, Fin (R.slots s)) = listValue τ leafV z (Wm m) ⟨R.letterSort xs,
              R.readerSlot xs is⟩) := by
      intro z hz
      obtain ⟨t, x', i, ht, hk, hti, hlit, href⟩ := (htv z hz).2 m hm
      have hx' : x' = x := by
        have hk' : T.kindAt ρ e wc[m] = .reader x' := hk
        rw [hmj, hx] at hk'
        exact (LabShape.reader.inj hk').symm
      subst hx'
      have hmτ : m < (τs z).length := (hτs z hz).length_eq ▸ hm
      have hag := (hτs z hz).get hm hmτ
      have ht' := ht
      rw [List.getElem?_eq_getElem hmτ] at ht
      refine ⟨t, i, ?_, hti, ht', hlit, href⟩
      rw [← hmj]
      exact hag.trans (congrArg some (Option.some.inj ht))
    have hkm : T.kindAt ρ e wc[m] = .reader x := by rw [hmj]; exact hx
    cases hlm : lit m with
    | some e₀ =>
        refine ⟨(1, .inr ⟨R.letterSort e₀.1, R.readerSlot e₀.1 e₀.2⟩), fun z hz => ?_⟩
        obtain ⟨t, i, ht, hti, -, hlit, -⟩ := hturn z hz
        refine ⟨t, i, ht, hti, ?_⟩
        rw [map_one, ← hlit e₀ hlm]
        rfl
    | none =>
        by_cases hok : refOK m
        swap
        · obtain ⟨p, hp⟩ := hrail m hm hlm hok
          refine ⟨p, fun z hz => ?_⟩
          obtain ⟨t, i, ht, hti, htm, -, -⟩ := hturn z hz
          exact ⟨t, i, ht, hti, hp z hz t x i htm hkm hti⟩
        by_cases hsv : ∃ xs, sv m < ps.length ∧ T.kindAt ρ e (ps.getD (sv m) 0) = .reader xs
        · obtain ⟨xs, hsvl, hks⟩ := hsv
          obtain ⟨r', hr'⟩ := hstart (sv m) hsvl xs hks
          refine ⟨(Wm m, .inl r'), fun z hz => ?_⟩
          obtain ⟨t, i, ht, hti, -, -, href⟩ := hturn z hz
          obtain ⟨xs', is, hks', hys, hval⟩ := href hlm hok
          have hxs : xs' = xs := LabShape.reader.inj (hks'.symm.trans hks)
          subst hxs
          obtain ⟨is', hys', hst'⟩ := hr' z hz
          have his : is' = is := Fin.ext (Option.some.inj (hys'.symm.trans hys))
          subst his
          refine ⟨t, i, ht, hti, ?_⟩
          change (⟨R.letterSort x, R.readerSlot x i⟩ : Σ s, Fin (R.slots s)) = listValue τ leafV z (Wm m) (st z r')
          rw [hst']
          exact hval
        · refine ⟨(1, .inr ⟨R.letterSort x, R.readerSlot x ⟨0, hcount x⟩⟩), fun z hz => ?_⟩
          exfalso
          obtain ⟨t, i, -, -, -, -, href⟩ := hturn z hz
          obtain ⟨xs, is, hks, hys, -⟩ := href hlm hok
          refine hsv ⟨xs, ?_, hks⟩
          rw [(hy z hz).length_eq]
          by_contra hge
          rw [List.getElem?_eq_none (by omega), Option.map_none] at hys
          exact absurd hys (by simp)

variable (T) {laws : R.Laws} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K}

/-- **The coordinates fixed by consistency carry slot permutations**: they are the top labels of the nodes and the
labels of the coupons natural at their lifts, never a reader coordinate. -/
theorem LiftedLetters.kindAt_eq_perm_of_freeCoord : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (j : ℕ),
    T.FreeCoord laws mat A ρ e j → T.kindAt ρ e j = .perm
  | _, _, _, .coupon _, j, h => by
      have hj : j = 0 := h.1
      subst hj
      rfl
  | _, _, _, .id _, j, h => by
      have hj : j = 0 := h
      subst hj
      rfl
  | _, _, _, .read _, j, h => by
      have hj : j = 0 := h
      subst hj
      rfl
  | ρ, _, _, .comp f g, j, h => by
      rcases j with _ | j
      · rfl
      · rcases (T.freeCoord_comp_succ ρ f g j).mp h with ⟨hj, hf⟩ | ⟨hj, hg⟩
        · rw [T.kindAt_comp_left ρ f g j hj]
          exact LiftedLetters.kindAt_eq_perm_of_freeCoord ρ f j hf
        · rw [T.kindAt_comp_right ρ f g j hj]
          exact LiftedLetters.kindAt_eq_perm_of_freeCoord ρ g _ hg
  | ρ, _, _, .tensor f g, j, h => by
      rcases j with _ | j
      · rfl
      · rcases (T.freeCoord_tensor_succ ρ f g j).mp h with ⟨hj, hf⟩ | ⟨hj, hg⟩
        · rw [T.kindAt_tensor_left ρ f g j hj]
          exact LiftedLetters.kindAt_eq_perm_of_freeCoord _ f j hf
        · rw [T.kindAt_tensor_right ρ f g j hj]
          exact LiftedLetters.kindAt_eq_perm_of_freeCoord ρ g _ hg

end Legs


/-! ## Nodes keeping positions -/

section Nodes

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (T : LiftedLetters R n H) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d) (act : H → R.Perms → R.Perms)
  (inProgram outP : CExpr S → H) (X : CompressedExpansion S) (ws : WordProgram)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)
  (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) {Z : Type} (leafV : Z → ℕ → R.Perms × H) {K : ℕ}
  (st : Z → Fin K → Σ s, Fin (R.slots s)) (D : Z → Prop)
  (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop)
  {outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {A : H → Matrix R.Reg R.Reg L.K}

/-- **A coupon occurs in an expression.** -/
def Expr.HasCoupon (k : Fin S.coupons) : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon k' => k' = k
  | _, _, .id _ => False
  | _, _, .read _ => False
  | _, _, .comp f g => Expr.HasCoupon k f ∨ Expr.HasCoupon k g
  | _, _, .tensor f g => Expr.HasCoupon k f ∨ Expr.HasCoupon k g

/-- **A coupon occurs in a compressed expression**: as an occurrence of the expression, or in the expansion of one of
its other leaves. -/
def _root_.SymPlGH.Record.Direct.CExpr.CouponOccurs (X : CompressedExpansion S) (ws : WordProgram) :
    CExpr S → Fin S.coupons → Prop
  | .comp f g, k => SymPlGH.Record.Direct.CExpr.CouponOccurs X ws f k ∨
      SymPlGH.Record.Direct.CExpr.CouponOccurs X ws g k
  | .tensor f g, k => SymPlGH.Record.Direct.CExpr.CouponOccurs X ws f k ∨
      SymPlGH.Record.Direct.CExpr.CouponOccurs X ws g k
  | .occ k', k => k' = k
  | c, k => ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps) ∧ Expr.HasCoupon k E.2.2

/-- At a leaf other than an occurrence a coupon occurs where it occurs in the expansion. -/
theorem _root_.SymPlGH.Record.Direct.CExpr.couponOccurs_leaf (X : CompressedExpansion S) (ws : WordProgram) {c :
  CExpr S} (hc : IsLeafC c)
    (hk : ∀ k, c ≠ .occ k) {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps))
    {k : Fin S.coupons} (h : Expr.HasCoupon k E.2.2) : CExpr.CouponOccurs X ws c k := by
  cases c with
  | comp _ _ => exact hc.elim
  | tensor _ _ => exact hc.elim
  | occ k' => exact absurd rfl (hk k')
  | _ => exact ⟨E, ps, hE, h⟩

/-- **The nodes of the expansion of a compressed expression keep positions** (Section 12) at a family
of consistent labellings reading its variables, whose reader legs are at positions and whose variables from a base
carry the stored lists of its occurrences, when its leaves do: the top label of the second arm of a tensor product is
the top label of that arm (`topCL_spec`), whose stored list with the twist of the arm is the value of its root word
(`twSlotList_topCL_eq_rootListAt`). -/
theorem posNodes_cexpr {Good : Fin S.coupons → Prop}
    (SL : LiftedSelLaws T.σ act (T.moveSel readers hreaders) Cons outSelL)
    (hτ : SlotTwist T A act readers hreaders τ)
    (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      outP c = wordPerm T.σ E.2.1)
    (htop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        Cons ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hleafU : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → wordPerm T.σ E.1 = wordPerm T.σ E.2.1)
    (hleafN : ∀ c : CExpr S, IsLeafC c → (∀ k, CExpr.CouponOccurs X ws c k → Good k) →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (y : Z → List (Fin d)) (vb : ℕ)
        (ℓ : Z → Expr.Labels R.Perms readers E.2.2), LeavesAt T code outP leafV D c ρ y vb →
        (∀ z, D z → Cons ρ E.2.2 (ℓ z) ∧ Agrees code hr E.2.2 (ℓ z) ps (y z)) →
        PosLegs T code hr τ leafV st D ρ E.2.2 ℓ → PosNodes T hreaders couponOutL τ leafV st D ρ E.2.2 ℓ) :
    ∀ (c : CExpr S), (∀ k, CExpr.CouponOccurs X ws c k → Good k) →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (y : Z → List (Fin d)) (vb : ℕ) (ℓ : Z → Expr.Labels R.Perms readers E.2.2),
        LeavesAt T code outP leafV D c ρ y vb →
        (∀ z, D z → Cons ρ E.2.2 (ℓ z) ∧ Agrees code hr E.2.2 (ℓ z) ps (y z)) →
        PosLegs T code hr τ leafV st D ρ E.2.2 ℓ → PosNodes T hreaders couponOutL τ leafV st D ρ E.2.2 ℓ
  | .comp f g, hG, E, ps, hE, ρ, y, vb, ℓ, hLv, hc, hP => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, rfl⟩ := expandVars_comp_inv hE
      have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
      have hcf : ∀ z, D z → Cons ρ e (ℓ z).2.1 ∧ Agrees code hr e (ℓ z).2.1 pf ((y z).take (nVars f)) := by
        intro z hz
        obtain ⟨hcz, hyz⟩ := hc z hz
        rw [nf]
        exact ⟨(SL.cons_comp ρ e e' (ℓ z) hcz).1, (agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hyz).1⟩
      have hcg : ∀ z, D z → Cons ρ e' (ℓ z).2.2 ∧ Agrees code hr e' (ℓ z).2.2 pg ((y z).drop (nVars f)) := by
        intro z hz
        obtain ⟨hcz, hyz⟩ := hc z hz
        rw [nf]
        exact ⟨(SL.cons_comp ρ e e' (ℓ z) hcz).2.1, (agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hyz).2⟩
      exact ⟨posNodes_cexpr SL hτ hinP houtP htop hleafU hleafN f (fun k h => hG k (Or.inl h)) hf ρ _ vb _ hLv.comp.1
          hcf hP.comp_left,
        posNodes_cexpr SL hτ hinP houtP htop hleafU hleafN g (fun k h => hG k (Or.inr h)) hg ρ _ (vb + nVars f) _
          hLv.comp.2 hcg hP.comp_right⟩
  | .tensor f g, hG, E, ps, hE, ρ, y, vb, ℓ, hLv, hc, hP => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, rfl⟩ := expandVars_tensor_inv hE
      have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
      have hl : permLift (outP g) ρ = leftLift T.σ v' ρ := by rw [houtP g hg, permLift_wordPerm]
      have hcf : ∀ z, D z →
          Cons (leftLift T.σ v' ρ) e (ℓ z).2.1 ∧ Agrees code hr e (ℓ z).2.1 pf ((y z).take (nVars f)) := by
        intro z hz
        obtain ⟨hcz, hyz⟩ := hc z hz
        rw [nf]
        exact ⟨(SL.cons_tensor ρ e e' (ℓ z) hcz).1,
          (agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hyz).1⟩
      have hcg : ∀ z, D z → Cons ρ e' (ℓ z).2.2 ∧ Agrees code hr e' (ℓ z).2.2 pg ((y z).drop (nVars f)) := by
        intro z hz
        obtain ⟨hcz, hyz⟩ := hc z hz
        rw [nf]
        exact ⟨(SL.cons_tensor ρ e e' (ℓ z) hcz).2.1,
          (agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hyz).2⟩
      have hLf := hLv.tensor.1
      rw [hl] at hLf
      refine ⟨posNodes_cexpr SL hτ hinP houtP htop hleafU hleafN f (fun k h => hG k (Or.inl h)) hf _ _ vb _ hLf hcf
          hP.tensor_left,
        posNodes_cexpr SL hτ hinP houtP htop hleafU hleafN g (fun k h => hG k (Or.inr h)) hg ρ _ (vb + nVars f) _
          hLv.tensor.2 hcg hP.tensor_right, CExpr.rootListAt g FreeGroup.of (vb + nVars f), fun z hz => ?_⟩
      obtain ⟨hcz, hyz⟩ := hcg z hz
      rw [← topCL_spec code act inProgram outP ws hr SL hinP houtP htop g hg ρ (ℓ z).2.2 _ hcz hyz,
        ← permTwist_wordPerm, ← hinP g hg, ← houtP g hg,
        twSlotList_topCL_eq_rootListAt code act inProgram outP τ hτ.act hτ.mul hinP houtP hleafU (leafV z) g hg ρ
          ((y z).drop (nVars f)) (vb + nVars f) (hLv.tensor.2 z hz)]
      exact (CExpr.rootListAt_eq_lift (fun j => twSlotList τ (leafV z j).1 (leafV z j).2) g (vb + nVars f)).symm
  | .occ k, hG, _, _, hE, ρ, y, vb, ℓ, hLv, hc, hP => hleafN (.occ k) trivial hG hE ρ y vb ℓ hLv hc hP
  | .read a, hG, _, _, hE, ρ, y, vb, ℓ, hLv, hc, hP => hleafN (.read a) trivial hG hE ρ y vb ℓ hLv hc hP
  | .select ls, hG, _, _, hE, ρ, y, vb, ℓ, hLv, hc, hP => hleafN (.select ls) trivial hG hE ρ y vb ℓ hLv hc hP
  | .table l a b, hG, _, _, hE, ρ, y, vb, ℓ, hLv, hc, hP => hleafN (.table l a b) trivial hG hE ρ y vb ℓ hLv hc hP
  | .identity w, hG, _, _, hE, ρ, y, vb, ℓ, hLv, hc, hP => hleafN (.identity w) trivial hG hE ρ y vb ℓ hLv hc hP
  | .cup w, hG, _, _, hE, ρ, y, vb, ℓ, hLv, hc, hP => hleafN (.cup w) trivial hG hE ρ y vb ℓ hLv hc hP
  | .cap w, hG, _, _, hE, ρ, y, vb, ℓ, hLv, hc, hP => hleafN (.cap w) trivial hG hE ρ y vb ℓ hLv hc hP

/-- **Every coupon of an expression satisfies a condition.** -/
def CouponsAll (good : Fin S.coupons → Prop) : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon k => good k
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp f g => CouponsAll good f ∧ CouponsAll good g
  | _, _, .tensor f g => CouponsAll good f ∧ CouponsAll good g

variable {laws : R.Laws} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}

variable (laws mat A) in
/-- **The coupons natural at every lift.** -/
abbrev NaturalAll (k : Fin S.coupons) : Prop := ∀ ρ : H, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k

/-- **An expression whose coupons are natural at every lift has the top label `1` at every consistent labelling at the
lifts** (Lemma 13.27): its coupons, identities and readers carry `1`, and the labels of its composites and
tensor products compose. -/
theorem top_eq_one_of_naturalAll (hact1 : ∀ t, act t 1 = 1) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v), CouponsAll (NaturalAll T A laws mat) e →
      ∀ ℓ : Expr.Labels R.Perms readers e,
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ → Expr.top e ℓ = 1
  | ρ, _, _, .coupon _, hN, _, hc => hc (hN ρ)
  | _, _, _, .id _, _, _, hc => hc
  | _, _, _, .read _, _, _, hc => hc
  | ρ, _, _, .comp f g, hN, ℓ, hc => by
      change ℓ.1 = 1
      rw [hc.2.2, top_eq_one_of_naturalAll hact1 ρ f hN.1 _ hc.1, top_eq_one_of_naturalAll hact1 ρ g hN.2 _ hc.2.1,
        hact1, mul_one]
  | ρ, _, _, .tensor f g, hN, ℓ, hc => by
      change ℓ.1 = 1
      rw [hc.2.2, top_eq_one_of_naturalAll hact1 _ f hN.1 _ hc.1, top_eq_one_of_naturalAll hact1 ρ g hN.2 _ hc.2.1,
        hact1, mul_one]

include hreaders in
/-- **The nodes of an untwisted expression whose coupons are natural at every lift keep positions**
(Section 12) at a family of consistent labellings whose reader legs are at positions, when every coupon carries
positions: its tensor products move nothing, the top label of their second arm being `1` with the twist `1`. -/
theorem posNodes_of_naturalAll (hτ : SlotTwist T A act readers hreaders τ) (hact1 : ∀ t, act t 1 = 1) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Z → Expr.Labels R.Perms readers e),
      (∀ (ρ' : H) (k : Fin S.coupons) (ℓ' : Z → Expr.Labels R.Perms readers (Expr.coupon (S := S) k)),
        Expr.HasCoupon k e → PosNodes T hreaders couponOutL τ leafV st D ρ' (Expr.coupon k) ℓ') →
      CouponsAll (NaturalAll T A laws mat) e → Expr.Untwisted T.σ e →
      (∀ z, D z → R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e (ℓ z)) →
      PosLegs T code hr τ leafV st D ρ e ℓ → PosNodes T hreaders couponOutL τ leafV st D ρ e ℓ
  | ρ, _, _, .coupon k, ℓ, hcoup, _, _, _, _ => hcoup ρ k ℓ rfl
  | _, _, _, .id _, _, _, _, _, _, _ => trivial
  | _, _, _, .read _, _, _, _, _, _, hP => hP.read hreaders
  | ρ, _, _, .comp f g, ℓ, hcoup, hN, hU, hc, hP =>
      ⟨posNodes_of_naturalAll hτ hact1 ρ f _ (fun ρ' k ℓ' h => hcoup ρ' k ℓ' (Or.inl h)) hN.1 hU.1
          (fun z hz => (hc z hz).1) hP.comp_left,
        posNodes_of_naturalAll hτ hact1 ρ g _ (fun ρ' k ℓ' h => hcoup ρ' k ℓ' (Or.inr h)) hN.2 hU.2
          (fun z hz => (hc z hz).2.1) hP.comp_right⟩
  | ρ, _, _, .tensor f g, ℓ, hcoup, hN, hU, hc, hP =>
      ⟨posNodes_of_naturalAll hτ hact1 _ f _ (fun ρ' k ℓ' h => hcoup ρ' k ℓ' (Or.inl h)) hN.1 hU.1
          (fun z hz => (hc z hz).1) hP.tensor_left,
        posNodes_of_naturalAll hτ hact1 ρ g _ (fun ρ' k ℓ' h => hcoup ρ' k ℓ' (Or.inr h)) hN.2 hU.2
          (fun z hz => (hc z hz).2.1) hP.tensor_right, 1,
        fun z hz => by
          rw [map_one, top_eq_one_of_naturalAll T act hact1 ρ g hN.2 _ (hc z hz).2.1,
            nodeTwist_eq_one_of_untwisted hU.2, twSlotList_one, twist_one_of_mul τ hτ.mul]⟩

omit hreaders in
/-- **The leaves other than the occurrences have the top label `1`** at every consistent labelling at the lifts when the
coupons of their expansions are natural at every lift (the hypothesis `htop` of `topCL_spec`). -/
theorem leafTop_eq_one (hact1 : ∀ t, act t 1 = 1)
    (hnat : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → CouponsAll (NaturalAll T A laws mat) E.2.2) :
    ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1 :=
  fun c hc hk _ _ hE ρ ℓ hcons => top_eq_one_of_naturalAll T act hact1 ρ _ (hnat c hc hk hE) ℓ hcons

include hreaders in
/-- **The leaves keep positions** (Section 12) at a family of consistent labellings whose reader legs are
at positions, when every coupon occurring at the leaf carries positions and the expansions of the leaves other than the
occurrences are
untwisted with coupons natural at every lift: an occurrence is one coupon, every other leaf moves nothing at its tensor
products (`posNodes_of_naturalAll`). -/
theorem leafPosNodes (hτ : SlotTwist T A act readers hreaders τ) (hact1 : ∀ t, act t 1 = 1)
    (hnat : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → CouponsAll (NaturalAll T A laws mat) E.2.2)
    (hunt : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → Expr.Untwisted T.σ E.2.2) :
    ∀ c : CExpr S, IsLeafC c → (∀ k, CExpr.CouponOccurs X ws c k → ∀ (ρ : H)
      (ℓ : Z → Expr.Labels R.Perms readers (Expr.coupon (S := S) k)),
        PosNodes T hreaders couponOutL τ leafV st D ρ (Expr.coupon k) ℓ) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (y : Z → List (Fin d)) (vb : ℕ)
        (ℓ : Z → Expr.Labels R.Perms readers E.2.2), LeavesAt T code outP leafV D c ρ y vb →
        (∀ z, D z → R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 (ℓ z) ∧
          Agrees code hr E.2.2 (ℓ z) ps (y z)) →
        PosLegs T code hr τ leafV st D ρ E.2.2 ℓ → PosNodes T hreaders couponOutL τ leafV st D ρ E.2.2 ℓ := by
  intro c hc hcoup E ps hE ρ y vb ℓ _ hcons hP
  by_cases hk : ∃ k, c = .occ k
  · obtain ⟨k, rfl⟩ := hk
    simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    exact hcoup k rfl ρ ℓ
  · have hk' : ∀ k, c ≠ .occ k := fun k h => hk ⟨k, h⟩
    exact posNodes_of_naturalAll T hreaders code hr act couponOutL τ leafV st D hτ hact1 ρ E.2.2 ℓ
      (fun ρ' k ℓ' h => hcoup k (CExpr.couponOccurs_leaf X ws hc hk' hE h) ρ' ℓ')
      (hnat c hc hk' hE) (hunt c hc hk' hE) (fun z hz => (hcons z hz).1) hP

end Nodes

/-! ## The leaves of the walk at the output selections of their expansions -/

section Leaves

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (T : LiftedLetters R n H) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {d : ℕ} (code : R.Perms ↪ Fin d) (inProgram outP : CExpr S → H) (X : CompressedExpansion S) (ws : WordProgram) {Z : Type}
  (AL : Z → LiftSelAlg n readers R.Perms H (T.moveSel readers hreaders))
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)
  (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (leafV : Z → ℕ → R.Perms × H) {K : ℕ}
  (st : Z → Fin K → Σ s, Fin (R.slots s)) (D : Z → Prop)
  (Q : (z : Z) → H → CExpr S → List (Fin d) → ℕ → (AL z).Sel → Prop)
  (J : H → CExpr S → (Z → List (Fin d)) → ℕ → ℕ → Prop)
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

include hreaders in
/-- **The leaves of the walk keep positions** (Section 12) when every leaf outputs, on the domain, the
output selected word of its expansion at a family of labellings whose nodes keep positions: the hypothesis `hleafP` of
`outOL_positions` from the output selections of the expansions (`outSelL_positions`). -/
theorem leafPositions_of_outSelL (hτ : SlotTwist T A act readers hreaders τ)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k → (couponOutL ρ k g tu).letters = S.output k)
    (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      outP c = wordPerm T.σ E.2.1)
    (hlab : ∀ c : CExpr S, IsLeafC c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (y : Z → List (Fin d)) (off : ℕ) (ρ : H) (σ : ∀ z, (AL z).Sel)
        (vb : ℕ), (∀ z, D z → Q z ρ c (y z) off (σ z)) → J ρ c y off vb →
        (∀ z, D z → ((AL z).den (σ z)).map Sigma.fst = E.1) → ∃ ℓ : Z → Expr.Labels R.Perms readers E.2.2,
          (∀ z, D z → (AL z).den (HoutL z c (y z) off ρ (σ z)) =
            T.outSelL readers hreaders couponOutL ρ E.2.2 (ℓ z) ((AL z).den (σ z))) ∧
          PosNodes T hreaders couponOutL τ leafV st D ρ E.2.2 ℓ) :
    ∀ c : CExpr S, IsLeafC c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (y : Z → List (Fin d)) (off : ℕ) (ρ : H) (σ : ∀ z, (AL z).Sel)
        (vb : ℕ) (pd : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)))),
        (∀ z, D z → Q z ρ c (y z) off (σ z)) → J ρ c y off vb →
        (∀ z, D z → ((AL z).den (σ z)).map Sigma.fst = E.1 ∧
          SelPositions (listValue τ leafV z) (st z)
            (T.selWord readers hreaders ((AL z).den (σ z)) (permLift (inProgram c) ρ)) pd) →
        ∃ pd' : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s))), ∀ z, D z →
          ((AL z).den (HoutL z c (y z) off ρ (σ z))).map Sigma.fst = E.2.1 ∧
          SelPositions (listValue τ leafV z) (st z)
            (T.selWord readers hreaders ((AL z).den (HoutL z c (y z) off ρ (σ z))) (permLift (outP c) ρ)) pd' := by
  intro c hc E ps hE y off ρ σ vb pd hQ hLv hin
  obtain ⟨ℓ, hden, hN⟩ := hlab c hc hE y off ρ σ vb hQ hLv fun z hz => (hin z hz).1
  rw [hinP c hE, permLift_wordPerm] at hin
  obtain ⟨pd', hp⟩ := outSelL_positions T hreaders couponOutL τ leafV st D hτ couponLetters ρ E.2.2 ℓ
    (fun z => (AL z).den (σ z)) pd hN hin
  refine ⟨pd', fun z hz => ?_⟩
  rw [hden z hz, houtP c hE, permLift_wordPerm]
  exact hp z hz

end Leaves

end SymPlGH.Evaluation.Odd.Record
