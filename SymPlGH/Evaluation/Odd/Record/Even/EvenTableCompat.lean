module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadSlots
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag
public import SymPlGH.Evaluation.Odd.Record.RowsSkip

/-!
# The strands through a table entry

Lemmas 14.34 and 14.37. Inside an entry of the table (an
expression forced up to its reader layers) the labels are read from the values of its reader slots (`readVals`,
`slotLabels`). The slots read the strands of the entry (`ExprCompat`): a reader layer after an occurrence that
does not carry positions (a read unit or duplication of COPY, a read letter cup of a strip) reads its output at
slots where the read occurrence does not vanish on the selection of its input; a reader layer before a coupon (a read
cap of an island leaf) reads the positions of its input on the diagonal of its slots (`ReadCapDiag`); a reader layer
on the two outer words of a node without readers (the read gate of an island strip, Lemma 14.37) has its slots on the
diagonal (`ReadGateDiag`); a bounded read after occurrences (the new current of a transport whose letter transports
carry no positions, `Expr.BoundedAfter`; Lemma 14.37) reads no strand, the two current ends being separate bounded ends
with no link through the transport; every other reader reads the position carried to its letter. An entry vanishes
off these conditions at the nodes of `Expr.VanishNodes`: its coupons carry positions, are read at their output or lie
before a bounded read after occurrences, and its read coupons and read gates vanish off their diagonals. The carried
positions through the entry are its output selected word (`outSel`).
These are the table clauses of the carried positions and of the compatibility at a table node (`tableFlow`,
`tableCompat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (Forced ForcedR OExpr CExpr CompressedExpansion WordProgram)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The values of the reader slots of a labelling**, in the order of `readSlots`. -/
def readVals : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    List ℕ
  | _, _, .coupon _, _ => []
  | _, _, .id _, _ => []
  | _, _, .read _, ℓ => [ℓ.2.val]
  | _, _, .comp f g, ℓ => readVals f ℓ.2.1 ++ readVals g ℓ.2.2
  | _, _, .tensor f g, ℓ => readVals f ℓ.2.1 ++ readVals g ℓ.2.2

/-- A forced expression reads no values. -/
theorem readVals_forced : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v), Forced R laws e →
    ∀ ℓ, readVals e ℓ = []
  | _, _, .coupon _, _, _ => rfl
  | _, _, .id _, _, _ => rfl
  | _, _, .read _, h, _ => h.elim
  | _, _, .comp f g, h, ℓ => by simp [readVals, readVals_forced f h.1, readVals_forced g h.2]
  | _, _, .tensor f g, h, ℓ => by simp [readVals, readVals_forced f h.1, readVals_forced g h.2]

/-- The values read by an expression are one per reader slot. -/
theorem length_readVals : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e), (readVals e ℓ).length = (readSlots e).length
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp f g, ℓ => by simp [readVals, readSlots, length_readVals f, length_readVals g]
  | _, _, .tensor f g, ℓ => by simp [readVals, readSlots, length_readVals f, length_readVals g]

/-- The labels of a read layer are fixed by the values of its slots: the identities beside the readers carry the label
`1`. -/
theorem labels_eq_of_readVals_readLayer : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v),
    Expr.IsReadLayer e → ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e), R.ConsistentNode laws e ℓ →
      R.ConsistentNode laws e ℓ' → readVals e ℓ = readVals e ℓ' → ℓ = ℓ'
  | _, _, .coupon _, h, _, _, _, _, _ => h.elim
  | _, _, .id _, _, ℓ, ℓ', hc, hc', _ => (show ℓ = 1 from hc).trans (show ℓ' = 1 from hc').symm
  | _, _, .read _, _, ℓ, ℓ', hc, hc', hv => by
      simp only [readVals, List.cons.injEq, and_true] at hv
      exact Prod.ext ((show ℓ.1 = 1 from hc).trans (show ℓ'.1 = 1 from hc').symm) (Fin.ext hv)
  | _, _, .comp _ _, h, _, _, _, _, _ => h.elim
  | _, _, .tensor f g, h, ℓ, ℓ', hc, hc', hv => by
      simp only [readVals] at hv
      obtain ⟨hf, hg⟩ := List.append_inj hv (by rw [length_readVals, length_readVals])
      have ef := labels_eq_of_readVals_readLayer f h.1 _ _ hc.1 hc'.1 hf
      have eg := labels_eq_of_readVals_readLayer g h.2 _ _ hc.2.1 hc'.2.1 hg
      exact Prod.ext (by rw [hc.2.2, hc'.2.2, ef, eg]) (Prod.ext ef eg)

/-- **The consistent labels of an expression forced up to its reader layers are fixed by the values of its reader
slots.** -/
theorem labels_eq_of_readVals : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v), ForcedR R laws e →
    ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e), R.ConsistentNode laws e ℓ → R.ConsistentNode laws e ℓ' →
      readVals e ℓ = readVals e ℓ' → ℓ = ℓ'
  | _, _, .coupon _, hF, ℓ, ℓ', hc, hc', _ => (hc hF).trans (hc' hF).symm
  | _, _, .id _, _, ℓ, ℓ', hc, hc', _ => (show ℓ = 1 from hc).trans (show ℓ' = 1 from hc').symm
  | _, _, .read _, hF, _, _, _, _, _ => hF.elim
  | _, _, .comp f g, hF, ℓ, ℓ', hc, hc', hv => by
      simp only [readVals] at hv
      obtain ⟨hf, hg⟩ := List.append_inj hv (by rw [length_readVals, length_readVals])
      have key : ℓ.2.1 = ℓ'.2.1 ∧ ℓ.2.2 = ℓ'.2.2 := by
        rcases hF with ⟨hf', hg'⟩ | ⟨hf', hg'⟩ | ⟨hf', hg'⟩
        · exact ⟨labels_eq_of_readVals f hf' _ _ hc.1 hc'.1 hf, labels_eq_of_readVals g hg' _ _ hc.2.1 hc'.2.1 hg⟩
        · exact ⟨SymPlGH.Record.Direct.forced_unique f hf' _ _ hc.1 hc'.1,
            labels_eq_of_readVals_readLayer g hg' _ _ hc.2.1 hc'.2.1 hg⟩
        · exact ⟨labels_eq_of_readVals_readLayer f hf' _ _ hc.1 hc'.1 hf,
            SymPlGH.Record.Direct.forced_unique g hg' _ _ hc.2.1 hc'.2.1⟩
      exact Prod.ext (by rw [hc.2.2, hc'.2.2, key.1, key.2]) (Prod.ext key.1 key.2)
  | _, _, .tensor f g, hF, ℓ, ℓ', hc, hc', hv => by
      simp only [readVals] at hv
      obtain ⟨hf, hg⟩ := List.append_inj hv (by rw [length_readVals, length_readVals])
      have ef := labels_eq_of_readVals f hF.1 _ _ hc.1 hc'.1 hf
      have eg := labels_eq_of_readVals g hF.2 _ _ hc.2.1 hc'.2.1 hg
      exact Prod.ext (by rw [hc.2.2, hc'.2.2, ef, eg]) (Prod.ext ef eg)

open Classical in
/-- **The labels of an entry at a tuple of slot values**: its consistent labelling with these reader slot values, when
there is one. -/
def slotLabels {u v : List (Fin R.letters)} (e : OExpr R.signature u v) {d : ℕ} (τ : List (Fin d)) :
    Option (Expr.Labels R.Perms R.readerCount e) :=
  if h : ∃ ℓ, R.ConsistentNode laws e ℓ ∧ readVals e ℓ = τ.map Fin.val then some h.choose else none

/-- **The labels read from a turn tuple** are consistent and read the tuple. -/
theorem slotLabels_spec {u v : List (Fin R.letters)} {e : OExpr R.signature u v} {d : ℕ} {τ : List (Fin d)}
    {ℓ : Expr.Labels R.Perms R.readerCount e} (h : slotLabels (laws := laws) e τ = some ℓ) :
    R.ConsistentNode laws e ℓ ∧ readVals e ℓ = τ.map Fin.val := by
  unfold slotLabels at h
  split_ifs at h with hex
  obtain rfl := Option.some.inj h
  exact hex.choose_spec

/-- **The labels read from a turn tuple exist** when a consistent labelling reads the tuple. -/
theorem slotLabels_isSome {u v : List (Fin R.letters)} {e : OExpr R.signature u v} {d : ℕ} {τ : List (Fin d)}
    (hex : ∃ ℓ, R.ConsistentNode laws e ℓ ∧ readVals e ℓ = τ.map Fin.val) :
    ∃ ℓ, slotLabels (laws := laws) e τ = some ℓ := by
  unfold slotLabels
  simp only [hex, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- For a forced expression, the labels read from the slot values equal to the read values of a consistent labelling
are that labelling. -/
theorem slotLabels_eq {u v : List (Fin R.letters)} (e : OExpr R.signature u v) (hF : ForcedR R laws e)
    (ℓ : Expr.Labels R.Perms R.readerCount e) {d : ℕ} (τ : List (Fin d)) (hc : R.ConsistentNode laws e ℓ)
    (hv : readVals e ℓ = τ.map Fin.val) : slotLabels (laws := laws) e τ = some ℓ := by
  have h : ∃ ℓ, R.ConsistentNode laws e ℓ ∧ readVals e ℓ = τ.map Fin.val := ⟨ℓ, hc, hv⟩
  unfold slotLabels
  simp only [h, ↓reduceDIte]
  exact congrArg some (labels_eq_of_readVals e hF _ _ h.choose_spec.1 hc (h.choose_spec.2.trans hv.symm))

/-- The values of the reader slots of a labelling agreeing with a tuple at its reader slots are the tuple. -/
theorem readVals_of_agrees {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) :
    ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (t : List (Fin d)), Agrees code hr e ℓ (readSlots e) t → readVals e ℓ = t.map Fin.val
  | _, _, .coupon _, _, t, h => by
      have : t = [] := by cases h; rfl
      subst this; rfl
  | _, _, .id _, _, t, h => by
      have : t = [] := by cases h; rfl
      subst this; rfl
  | _, _, .read _, ℓ, t, h => by
      unfold Agrees at h
      rcases h with _ | ⟨hp, hrest⟩
      rcases hrest
      simp only [Expr.encode, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
      simp only [readVals, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      rw [← hp]; rfl
  | _, _, .comp f g, ℓ, t, h => by
      obtain ⟨hf, hg⟩ := agrees_arms code hr (readSlots_lt f) h
      simp only [readVals, readVals_of_agrees code hr f _ _ hf, readVals_of_agrees code hr g _ _ hg, ← List.map_append,
        List.take_append_drop]
  | _, _, .tensor f g, ℓ, t, h => by
      obtain ⟨hf, hg⟩ := agrees_arms code hr (readSlots_lt f) h
      simp only [readVals, readVals_of_agrees code hr f _ _ hf, readVals_of_agrees code hr g _ _ hg, ← List.map_append,
        List.take_append_drop]

section Blocks

variable {n : ℕ} {S : CouponSignature n}

/-- **A coupon**: the expression is one coupon of the signature. -/
def Expr.IsCoupon : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon _ => True
  | _, _, _ => False

/-- **The reader layer of a read gate** (Lemma 14.37, `readFold`): readers on the two outer words of its word beside the
identity of the middle word. -/
def Expr.IsGateReads : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .tensor g₁ (.tensor (.id _) g₃) => Expr.IsReads g₁ ∧ Expr.IsReads g₃
  | _, _, _ => False

/-- Casting the source word does not change whether an expression is a coupon. -/
theorem isCoupon_castSource {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    Expr.IsCoupon (SymPlGH.Record.Direct.castSource h e) ↔ Expr.IsCoupon e := by
  subst h
  exact Iff.rfl

/-- Casting the target word does not change whether an expression is a coupon. -/
theorem isCoupon_castTarget {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    Expr.IsCoupon (SymPlGH.Record.Direct.castTarget h e) ↔ Expr.IsCoupon e := by
  subst h
  exact Iff.rfl

/-- The reader layer of the read gate of a word is a reader layer of a read gate. -/
theorem isGateReads_readsOn (u₁ u₂ u₃ : List (Fin n)) :
    Expr.IsGateReads (Expr.tensor (SymPlGH.Record.Direct.readsOn (S := S) u₁)
      (Expr.tensor (Expr.id u₂) (SymPlGH.Record.Direct.readsOn (S := S) u₃))) :=
  ⟨isReads_readsOn u₁, isReads_readsOn u₃⟩

/-- **A bounded read** (Lemma 14.37): the read of one letter after its identity. -/
def Expr.IsBoundedRead : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .comp (.id _) (.read _) => True
  | _, _, _ => False

/-- An identity. -/
def Expr.IsIdentity : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .id _ => True
  | _, _, _ => False

/-- **A bounded layer** (Lemma 14.37): the bounded read of one letter beside the identity of a word, as after a
transport. -/
def Expr.IsBoundedLayer : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .tensor f g => Expr.IsBoundedRead f ∧ Expr.IsIdentity g
  | _, _, _ => False

/-- The input letters of the occurrences of an expression: the coupons that carry no positions. -/
def Expr.occInputs (carries : Fin S.coupons → Bool) : ∀ {u v : List (Fin n)}, Expr S u v → List (Fin n)
  | _, _, .coupon k => if carries k then [] else S.input k
  | _, _, .id _ => []
  | _, _, .read _ => []
  | _, _, .comp f g => Expr.occInputs carries f ++ Expr.occInputs carries g
  | _, _, .tensor f g => Expr.occInputs carries f ++ Expr.occInputs carries g

/-- **A bounded read after occurrences** (Lemma 14.37): a bounded layer after an expression whose input letters all
enter occurrences, as after a transport whose letter transports carry no positions. The two current ends of such a
transport are separate bounded ends. -/
def Expr.BoundedAfter (carries : Fin S.coupons → Bool) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) :
    Prop :=
  Expr.IsBoundedLayer g ∧ ∀ a ∈ u, a ∈ Expr.occInputs carries f

/-- **No read blocks**: no node of the expression is a coupon read at its input or a read gate. -/
def Expr.NoReadBlocks : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .comp f g => ¬ (Expr.IsReads f ∧ Expr.IsCoupon g) ∧ ¬ (readSlots f = [] ∧ Expr.IsGateReads g) ∧
      Expr.NoReadBlocks f ∧ Expr.NoReadBlocks g
  | _, _, .tensor f g => Expr.NoReadBlocks f ∧ Expr.NoReadBlocks g
  | _, _, _ => True

end Blocks

section Compat

/-- **The diagonal of a read coupon** (a coupon read at its input, as a read cap, Lemma 14.23): its readers read the
positions of the input, on the diagonal of their slots. -/
def ReadCapDiag {u v : List (Fin R.letters)} (f : OExpr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount f)
    (σ : SelWord R) : Prop :=
  R.Agree u (R.posOf σ) (fun k => (readVals f ℓ).getD k 0) ∧
    TurnDiag (u.length / 2) (fun k => (readVals f ℓ).getD k 0)

/-- **The diagonal of a read gate** (Lemmas 14.23 and 14.37): the values of the slots of its reader layer are on the
diagonal, in the order of the read cup of its outer words. -/
def ReadGateDiag {u v : List (Fin R.letters)} (g : OExpr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount g) :
    Prop :=
  TurnDiag ((readVals g ℓ).length / 2) (fun k => (readVals g ℓ).getD k 0)

variable (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)

variable (laws) in
open Classical in
/-- **The reader slots of an entry read its strands** (Lemmas 14.23 and 14.34): an occurrence that does not carry
positions, read at its output by a reader layer, does not vanish on the selection at its input; a coupon read at its
input by a reader layer reads the input on the diagonal of its slots (`ReadCapDiag`); a read gate has its slots on the
diagonal (`ReadGateDiag`); a bounded read after occurrences (the new current of a transport, Lemma 14.37) reads no
strand: its two current ends are separate bounded ends, with no link through the transport; every other reader reads
the position carried to its letter. -/
def ExprCompat : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    SelWord R → Prop
  | _, _, .coupon _, _, _ => True
  | _, _, .id _, _, _ => True
  | _, _, .read _, ℓ, σ => R.posOf σ 0 = ℓ.2.val
  | _, _, .comp (u := u) f g, ℓ, σ =>
      if Expr.occHead carries f = true ∧ Expr.IsReads g then
        R.unitOf laws (Expr.comp f g) ℓ * R.selAt laws u (R.posOf σ) ≠ 0
      else if Expr.IsReads f ∧ Expr.IsCoupon g then ReadCapDiag f ℓ.2.1 σ
      else if readSlots f = [] ∧ Expr.IsGateReads g then ReadGateDiag g ℓ.2.2
      else if Expr.BoundedAfter carries f g then True
      else ExprCompat f ℓ.2.1 σ ∧ ExprCompat g ℓ.2.2 (outSel couponOut f ℓ.2.1 σ)
  | _, _, .tensor (u := u) f g, ℓ, σ =>
      ExprCompat f ℓ.2.1 (SelWord.move (R.topLabel g ℓ.2.2) (σ.take u.length)) ∧ ExprCompat g ℓ.2.2 (σ.drop u.length)

variable (laws) in
open Classical in
/-- **The nodes of an entry where it vanishes off its strands** (Lemmas 14.23 and 14.34): at a composite, an
occurrence read at its output by a reader layer and a bounded read after occurrences ask nothing, a coupon read at its
input by a reader layer vanishes on the selection at its input off the diagonal of `ReadCapDiag`, a read gate off the
diagonal of `ReadGateDiag`, and otherwise the first arm keeps the selected parts at every node (`Expr.SelNodes`) and
both arms vanish off their strands. A coupon asks nothing on its own: its compatibility holds at
every selection (`ExprCompat`),
as at a closure coupon writing on two rails (Lemma 14.37). -/
def Expr.VanishNodes : ∀ {u v : List (Fin R.letters)}, OExpr R.signature u v → Prop
  | _, _, .coupon _ => True
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp (u := u) f g =>
      if Expr.occHead carries f = true ∧ Expr.IsReads g then True
      else if Expr.IsReads f ∧ Expr.IsCoupon g then
        ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g)) (σ : SelWord R), σ.letters = u →
          R.ConsistentNode laws (Expr.comp f g) ℓ → ¬ ReadCapDiag f ℓ.2.1 σ →
          R.unitOf laws (Expr.comp f g) ℓ * R.selAt laws u (R.posOf σ) = 0
      else if readSlots f = [] ∧ Expr.IsGateReads g then
        ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g)) (σ : SelWord R), σ.letters = u →
          R.ConsistentNode laws (Expr.comp f g) ℓ → ¬ ReadGateDiag g ℓ.2.2 →
          R.unitOf laws (Expr.comp f g) ℓ * R.selAt laws u (R.posOf σ) = 0
      else if Expr.BoundedAfter carries f g then True
      else Expr.SelNodes carries f ∧ Expr.VanishNodes f ∧ Expr.VanishNodes g
  | _, _, .tensor f g => Expr.VanishNodes f ∧ Expr.VanishNodes g

/-- **An entry without read blocks whose coupons carry positions or are read at their output vanishes off its
strands at every node.** -/
theorem vanishNodes_of_selNodes : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v),
    Expr.SelNodes carries e → Expr.NoReadBlocks e → Expr.VanishNodes laws carries e
  | _, _, .coupon _, _, _ => trivial
  | _, _, .id _, _, _ => trivial
  | _, _, .read _, _, _ => trivial
  | _, _, .comp f g, hs, hb => by
      by_cases hocc : Expr.occHead carries f = true ∧ Expr.IsReads g
      · simp only [Expr.VanishNodes, hocc, and_self, ↓reduceIte]
      · by_cases hbd : Expr.BoundedAfter carries f g
        · simp only [Expr.VanishNodes, hocc, hb.1, hb.2.1, hbd, ↓reduceIte]
        simp only [Expr.VanishNodes, hocc, hb.1, hb.2.1, hbd, ↓reduceIte]
        rcases hs with h | h
        · exact absurd h hocc
        · exact ⟨h.1, vanishNodes_of_selNodes f h.1 hb.2.2.1, vanishNodes_of_selNodes g h.2 hb.2.2.2⟩
  | _, _, .tensor f g, hs, hb => ⟨vanishNodes_of_selNodes f hs.1 hb.1, vanishNodes_of_selNodes g hs.2 hb.2⟩

variable {d : ℕ} (X : CompressedExpansion R.signature) (ws : WordProgram)

/-- **The carried positions at the output of a table node** at its turn slots: the output selected word of its entry
at the labelling read from the slots. -/
def tableFlow (l : ℕ) (s t : ℕ × Bool) (τ : List (Fin d)) (σ : SelWord R) : SelWord R :=
  match CExpr.expandVars X ws (.table l s t) with
  | some (⟨_, _, E⟩, _) =>
      match slotLabels (laws := laws) E τ with
      | some ℓ => outSel couponOut E ℓ σ
      | none => σ
  | none => σ

end Compat

end SymPlGH.Evaluation.Odd.Record
