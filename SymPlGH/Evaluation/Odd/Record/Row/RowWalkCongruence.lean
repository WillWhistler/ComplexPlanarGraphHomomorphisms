module

public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafLabels
public import SymPlGH.Evaluation.Odd.Record.LegCopies

/-!
# The readings of the nodes of the walk are label congruences

Lemma 14.36 (in its proof the position of a letter is a slot image of a
group word, commuting with the operation, so equality of its values is a congruence; at a node with bounded local
legs the readings at the legs are positions and lists, whose fibres are computed in the same way), with Lemma 12.4.

A label read off parts that are label congruences is one when the parts determine it: a triple of label congruences, a
label read through an injective map (or one injective on the values on the domain), a list whose entries are label
congruences, a concatenation whose first part has a fixed length, and a list read at fixed places of a list whose
entries are label congruences (`labelCongruence_of_places`, `places_take`, `places_drop`).

At the walk of the text from its root (`RowVisits`, read at any islands, with `RowVisits.mono` for fewer islands):

* the turn tuple of every node reached by the walk is a segment of the turn tuple of the root when the oracle fits the
  root (`RowVisits.turns_eq`), so its entries are label congruences when those of the root are
  (`rowVisits_turns_congruent`);
* a leg commuting with the operation, at a coordinate not fixed by consistency, is a label congruence
  (`commutingLegs_congruent`);
* the codes of the variables of every node are codes of fixed variables of the root (`RowVisits.y_eq`), label
  congruences when those of the root are (`rowVisits_y_congruent`).

The letters of a selected word of the datum at a fixed lift are read letter by letter, every letter at the lift past
the letters before it (`LiftedLetters.getElem?_selWord`), and determine the letters of the selected word when the
untyped letters are fixed (`LiftedLetters.selWord_entry_inj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Core (LabelCongruence)

section Rows

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms}
  {inProgram outP : CExpr S → H} {ws : SymPlGH.Record.Direct.WordProgram} {Z : Type}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel} {carries : Fin S.coupons → Bool}

/-- **A walk with fewer islands reaches more nodes**: every node reached by the walk with the islands `island` is
reached by the walk with the islands `island'` when every island of `island'` is one of `island`. -/
theorem RowVisits.mono {island island' : CExpr S → Bool} (hmono : ∀ c, island' c = true → island c = true)
    {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d} (h : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) :
    RowVisits code act inProgram outP ws AL HoutL carries island' v₀ v := by
  have hf : ∀ f g : CExpr S, (island (.comp f g) || occReadNode carries f g) = false →
      (island' (.comp f g) || occReadNode carries f g) = false := by
    intro f g h
    simp only [Bool.or_eq_false_iff] at h ⊢
    refine ⟨?_, h.2⟩
    cases h' : island' (.comp f g)
    · rfl
    · exact absurd (hmono _ h') (by rw [h.1]; exact Bool.false_ne_true)
  induction h with
  | root => exact RowVisits.root
  | compL _ hc hi ih => exact RowVisits.compL ih hc (hf _ _ hi)
  | compR _ hc hi ih => exact RowVisits.compR ih hc (hf _ _ hi)
  | tensorL _ hc ih => exact RowVisits.tensorL ih hc
  | tensorR _ hc ih => exact RowVisits.tensorR ih hc

end Rows

section Segments

variable {D' : Type} {N : ℕ} {op : D' → D' → D' → D'} {D : (Fin N → D') → Prop}


/-- A constant label is a label congruence. -/
theorem labelCongruence_const {Q : Type} (c : Q) : LabelCongruence op D fun _ => c :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

/-- **A triple of label congruences is a label congruence.** -/
theorem labelCongruence_triple {Q₁ Q₂ Q₃ : Type} {f : (Fin N → D') → Q₁} {g : (Fin N → D') → Q₂}
    {h : (Fin N → D') → Q₃} (hf : LabelCongruence op D f) (hg : LabelCongruence op D g)
    (hh : LabelCongruence op D h) : LabelCongruence op D fun z => (f z, g z, h z) := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  simp only [Prod.mk.injEq] at e₁ e₂ e₃ ⊢
  exact ⟨hf a b c a' b' c' ha hb hc ha' hb' hc' e₁.1 e₂.1 e₃.1,
    hg a b c a' b' c' ha hb hc ha' hb' hc' e₁.2.1 e₂.2.1 e₃.2.1,
    hh a b c a' b' c' ha hb hc ha' hb' hc' e₁.2.2 e₂.2.2 e₃.2.2⟩

/-- **A label congruence read through an injective map is a label congruence.** -/
theorem labelCongruence_comp_inj {Q Q' : Type} {f : (Fin N → D') → Q} {g : Q → Q'} (hg : Function.Injective g)
    (hf : LabelCongruence op D f) : LabelCongruence op D fun z => g (f z) := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  exact congrArg g (hf a b c a' b' c' ha hb hc ha' hb' hc' (hg e₁) (hg e₂) (hg e₃))

/-- **A label congruence read through an injective map is one** (the converse of `labelCongruence_comp_inj`). -/
theorem labelCongruence_of_comp_inj {Q Q' : Type} {f : (Fin N → D') → Q} {g : Q → Q'}
    (hg : Function.Injective g) (h : LabelCongruence op D fun z => g (f z)) : LabelCongruence op D f := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  exact hg (h a b c a' b' c' ha hb hc ha' hb' hc' (congrArg g e₁) (congrArg g e₂) (congrArg g e₃))

/-- **A list whose entries are label congruences is a label congruence**: equal lists have equal entries. -/
theorem labelCongruence_of_getElem? {Q : Type} {f : (Fin N → D') → List Q}
    (hent : ∀ i : ℕ, LabelCongruence op D fun z => (f z)[i]?) : LabelCongruence op D f := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  exact List.ext_getElem? fun i => hent i a b c a' b' c' ha hb hc ha' hb' hc'
    (show (f a)[i]? = (f a')[i]? by rw [e₁]) (show (f b)[i]? = (f b')[i]? by rw [e₂])
    (show (f c)[i]? = (f c')[i]? by rw [e₃])

/-- **The concatenation of two label congruences is a label congruence** when the first has a fixed length on the
domain: equal concatenations of first parts of one length have equal parts. -/
theorem labelCongruence_append {Q : Type} {f g : (Fin N → D') → List Q} {k : ℕ} (hlen : ∀ z, D z → (f z).length = k)
    (hf : LabelCongruence op D f) (hg : LabelCongruence op D g) : LabelCongruence op D fun z => f z ++ g z := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  have split : ∀ x x', D x → D x' → f x ++ g x = f x' ++ g x' → f x = f x' ∧ g x = g x' := fun x x' hx hx' e =>
    List.append_inj e (by rw [hlen x hx, hlen x' hx'])
  obtain ⟨f₁, g₁⟩ := split a a' ha ha' e₁
  obtain ⟨f₂, g₂⟩ := split b b' hb hb' e₂
  obtain ⟨f₃, g₃⟩ := split c c' hc hc' e₃
  show f _ ++ g _ = f _ ++ g _
  rw [hf a b c a' b' c' ha hb hc ha' hb' hc' f₁ f₂ f₃, hg a b c a' b' c' ha hb hc ha' hb' hc' g₁ g₂ g₃]

/-- **A label equal on a preserved domain to a label congruence is one.** -/
theorem labelCongruence_congr {Q : Type} {f g : (Fin N → D') → Q} (hD : PreservesRelation op D)
    (h : ∀ z, D z → f z = g z) (hg : LabelCongruence op D g) : LabelCongruence op D f := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  rw [h (SymPlGH.Core.tupleTernaryOperation op a b c) (hD a b c ha hb hc),
    h (SymPlGH.Core.tupleTernaryOperation op a' b' c') (hD a' b' c' ha' hb' hc')]
  exact hg a b c a' b' c' ha hb hc ha' hb' hc' (by rw [← h a ha, ← h a' ha', e₁]) (by rw [← h b hb, ← h b' hb', e₂])
    (by rw [← h c hc, ← h c' hc', e₃])

/-- **The entries of a segment of a list whose entries are label congruences are label congruences**, the segment
being fixed on a preserved domain. -/
theorem labelCongruence_segment {Q : Type} {r v : (Fin N → D') → List Q} (hD : PreservesRelation op D) (tb k : ℕ)
    (h : ∀ z, D z → v z = ((r z).drop tb).take k) (hr : ∀ i : ℕ, LabelCongruence op D fun z => (r z)[i]?) (i : ℕ) :
    LabelCongruence op D fun z => (v z)[i]? := by
  by_cases hi : i < k
  · refine labelCongruence_congr hD (g := fun z => (r z)[tb + i]?) (fun z hz => ?_) (hr _)
    rw [h z hz, List.getElem?_take_of_lt hi, List.getElem?_drop]
  · refine labelCongruence_congr hD (g := fun _ => (none : Option Q)) (fun z hz => ?_) (labelCongruence_const none)
    rw [h z hz, List.getElem?_eq_none (by simp; omega)]

/-- **The entries of a list read at fixed places of a list whose entries are label congruences are label
congruences**: every entry is a fixed entry of the second list, or absent. -/
theorem labelCongruence_of_places {Q : Type} {f f₀ : (Fin N → D') → List Q} (j : ℕ → Option ℕ)
    (hj : ∀ z (i : ℕ), (f z)[i]? = (j i).bind fun k => (f₀ z)[k]?)
    (h₀ : ∀ k : ℕ, LabelCongruence op D fun z => (f₀ z)[k]?) (i : ℕ) :
    LabelCongruence op D fun z => (f z)[i]? := by
  have e : (fun z => (f z)[i]?) = fun z => (j i).bind fun k => (f₀ z)[k]? := funext fun z => hj z i
  rw [e]
  cases hji : j i with
  | none => exact labelCongruence_const none
  | some k => exact h₀ k

/-- The first part of a list read at fixed places is read at fixed places. -/
theorem places_take {Q : Type} {l l₀ : List Q} {j : ℕ → Option ℕ} (hj : ∀ i : ℕ, l[i]? = (j i).bind fun k => l₀[k]?)
    (m i : ℕ) : (l.take m)[i]? = (if i < m then j i else none).bind fun k => l₀[k]? := by
  by_cases hi : i < m
  · rw [List.getElem?_take_of_lt hi, hj]
    simp [hi]
  · rw [List.getElem?_take_eq_none (by omega)]
    simp [hi]

/-- The rest of a list read at fixed places is read at fixed places. -/
theorem places_drop {Q : Type} {l l₀ : List Q} {j : ℕ → Option ℕ} (hj : ∀ i : ℕ, l[i]? = (j i).bind fun k => l₀[k]?)
    (m i : ℕ) : (l.drop m)[i]? = (j (m + i)).bind fun k => l₀[k]? := by
  rw [List.getElem?_drop, hj]

/-- **A label congruence read through a map injective on its values on the domain is a label congruence.** -/
theorem labelCongruence_comp_injOn {Q Q' : Type} {f : (Fin N → D') → Q} {g : Q → Q'}
    (hg : ∀ z z', D z → D z' → g (f z) = g (f z') → f z = f z') (hf : LabelCongruence op D f) :
    LabelCongruence op D fun z => g (f z) := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  exact congrArg g (hf a b c a' b' c' ha hb hc ha' hb' hc' (hg a a' ha ha' e₁) (hg b b' hb hb' e₂)
    (hg c c' hc hc' e₃))

end Segments

section Turns

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms}
  {inProgram outP : CExpr S → H} {ws : SymPlGH.Record.Direct.WordProgram} {N q : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : (Fin N → Fin q) → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Fin N → Fin q) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool} (hr : ∀ a, R.readerCount a ≤ d)
  {wp : CExpr S → List ℕ} {Asel : SelAlg R} {O : (Fin N → Fin q) → ℕ → Asel.Sel} {Qo : CExpr S → Asel.Sel → Prop}
  {D : (Fin N → Fin q) → Prop}

/-- **The turn tuple of every node reached by the walk is a segment of the turn tuple of the root**, when the oracle
fits the root on the domain: the turn tuple of a composite or a tensor product is that of its first arm followed by
that of its second, read after the word nodes of the first, and the oracle fits both arms. -/
theorem RowVisits.turns_eq {v₀ v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v)
    (hfit₀ : ∀ z, D z → OracleFits wp Asel (O z) Qo v₀.node v₀.off) :
    ∃ tb, ∀ z, D z → OracleFits wp Asel (O z) Qo v.node v.off ∧
      oracleTurns hr Asel (O z) v.node v.off =
        ((oracleTurns hr Asel (O z) v₀.node v₀.off).drop tb).take (turnLen wp v.node) := by
  induction hv with
  | root =>
      refine ⟨0, fun z hz => ⟨hfit₀ z hz, ?_⟩⟩
      rw [List.drop_zero, List.take_of_length_le (by rw [length_oracleTurns hr _ _ (hfit₀ z hz)])]
  | @compL u f g _ hn _ ih =>
      obtain ⟨tb, h⟩ := ih
      refine ⟨tb, fun z hz => ?_⟩
      obtain ⟨hf, he⟩ := h z hz
      rw [hn] at hf he
      show OracleFits wp Asel (O z) Qo f u.off ∧ oracleTurns hr Asel (O z) f u.off =
        ((oracleTurns hr Asel (O z) v₀.node v₀.off).drop tb).take (turnLen wp f)
      refine ⟨hf.1, ?_⟩
      have hl := length_oracleTurns hr f u.off hf.1
      have e : oracleTurns hr Asel (O z) f u.off =
          (oracleTurns hr Asel (O z) (.comp f g) u.off).take (turnLen wp f) := by
        rw [show oracleTurns hr Asel (O z) (.comp f g) u.off =
          oracleTurns hr Asel (O z) f u.off ++ oracleTurns hr Asel (O z) g (u.off + nWord f) from rfl,
          List.take_left' hl]
      rw [e, he, List.take_take]
      congr 1
      simp only [turnLen]
      omega
  | @compR u f g _ hn _ ih =>
      obtain ⟨tb, h⟩ := ih
      refine ⟨tb + turnLen wp f, fun z hz => ?_⟩
      obtain ⟨hf, he⟩ := h z hz
      rw [hn] at hf he
      show OracleFits wp Asel (O z) Qo g (u.off + nWord f) ∧ oracleTurns hr Asel (O z) g (u.off + nWord f) =
        ((oracleTurns hr Asel (O z) v₀.node v₀.off).drop (tb + turnLen wp f)).take (turnLen wp g)
      refine ⟨hf.2, ?_⟩
      have hl := length_oracleTurns hr f u.off hf.1
      have e : oracleTurns hr Asel (O z) g (u.off + nWord f) =
          (oracleTurns hr Asel (O z) (.comp f g) u.off).drop (turnLen wp f) := by
        rw [show oracleTurns hr Asel (O z) (.comp f g) u.off =
          oracleTurns hr Asel (O z) f u.off ++ oracleTurns hr Asel (O z) g (u.off + nWord f) from rfl,
          List.drop_left' hl]
      rw [e, he, List.drop_take, List.drop_drop]
      simp only [turnLen, Nat.add_sub_cancel_left]
  | @tensorL u f g _ hn ih =>
      obtain ⟨tb, h⟩ := ih
      refine ⟨tb, fun z hz => ?_⟩
      obtain ⟨hf, he⟩ := h z hz
      rw [hn] at hf he
      show OracleFits wp Asel (O z) Qo f u.off ∧ oracleTurns hr Asel (O z) f u.off =
        ((oracleTurns hr Asel (O z) v₀.node v₀.off).drop tb).take (turnLen wp f)
      refine ⟨hf.1, ?_⟩
      have hl := length_oracleTurns hr f u.off hf.1
      have e : oracleTurns hr Asel (O z) f u.off =
          (oracleTurns hr Asel (O z) (.tensor f g) u.off).take (turnLen wp f) := by
        rw [show oracleTurns hr Asel (O z) (.tensor f g) u.off =
          oracleTurns hr Asel (O z) f u.off ++ oracleTurns hr Asel (O z) g (u.off + nWord f) from rfl,
          List.take_left' hl]
      rw [e, he, List.take_take]
      congr 1
      simp only [turnLen]
      omega
  | @tensorR u f g _ hn ih =>
      obtain ⟨tb, h⟩ := ih
      refine ⟨tb + turnLen wp f, fun z hz => ?_⟩
      obtain ⟨hf, he⟩ := h z hz
      rw [hn] at hf he
      show OracleFits wp Asel (O z) Qo g (u.off + nWord f) ∧ oracleTurns hr Asel (O z) g (u.off + nWord f) =
        ((oracleTurns hr Asel (O z) v₀.node v₀.off).drop (tb + turnLen wp f)).take (turnLen wp g)
      refine ⟨hf.2, ?_⟩
      have hl := length_oracleTurns hr f u.off hf.1
      have e : oracleTurns hr Asel (O z) g (u.off + nWord f) =
          (oracleTurns hr Asel (O z) (.tensor f g) u.off).drop (turnLen wp f) := by
        rw [show oracleTurns hr Asel (O z) (.tensor f g) u.off =
          oracleTurns hr Asel (O z) f u.off ++ oracleTurns hr Asel (O z) g (u.off + nWord f) from rfl,
          List.drop_left' hl]
      rw [e, he, List.drop_take, List.drop_drop]
      simp only [turnLen, Nat.add_sub_cancel_left]

variable {op : Fin q → Fin q → Fin q → Fin q}

/-- **The entries of the turn tuple of every node reached by the walk are label congruences** when those of the root
are, on a preserved domain where the oracle fits the root. -/
theorem rowVisits_turns_congruent (hD : PreservesRelation op D)
    {v₀ v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v)
    (hfit₀ : ∀ z, D z → OracleFits wp Asel (O z) Qo v₀.node v₀.off)
    (h₀ : ∀ i : ℕ, LabelCongruence op D fun z => (oracleTurns hr Asel (O z) v₀.node v₀.off)[i]?) (i : ℕ) :
    LabelCongruence op D fun z => (oracleTurns hr Asel (O z) v.node v.off)[i]? := by
  obtain ⟨tb, h⟩ := RowVisits.turns_eq hr hv hfit₀
  exact labelCongruence_segment hD tb (turnLen wp v.node) (fun z hz => (h z hz).2) h₀ i

end Turns

section Legs

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n} {laws : R.Laws} {readers : Fin n → ℕ} {q d : ℕ}
  {CL : RecordCodeLegs R laws q} {code : R.Perms ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {op : Fin q → Fin q → Fin q → Fin q} {N : ℕ} {D : (Fin N → Fin q) → Prop}

/-- **A leg commuting with the operation is a label congruence** (Section 12): at a coordinate not fixed by
consistency the code of the labelling reads a block of legs carried to the combination of the blocks; equal codes have
equal blocks, and a block has at most one code. -/
theorem commutingLegs_congruent {ρ : H} {u v : List (Fin n)} {e : Expr S u v}
    {ℓ : (Fin N → Fin q) → Expr.Labels R.Perms readers e} (h : T.CommutingLegs CL code hr mat A op ρ e D ℓ)
    (hD : PreservesRelation op D) {j : ℕ} (hj : j < Expr.arity e) (hnf : ¬ T.FreeCoord laws mat A ρ e j) :
    LabelCongruence op D fun z => (Expr.encode code hr e (ℓ z))[j]? := by
  obtain ⟨B, hB, hz⟩ := h j hj hnf
  have blk : ∀ x x', D x → D x' → (Expr.encode code hr e (ℓ x))[j]? = (Expr.encode code hr e (ℓ x'))[j]? →
      B x = B x' := by
    intro x x' hx hx' e'
    obtain ⟨cx, hcx, hbx⟩ := hz x hx
    obtain ⟨cx', hcx', hbx'⟩ := hz x' hx'
    rw [hcx, hcx', Option.some.injEq] at e'
    subst e'
    exact Option.some.inj (hbx.symm.trans hbx')
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  have hBB : B (combineTuple op a b c) = B (combineTuple op a' b' c') := by
    rw [hB a b c ha hb hc, hB a' b' c' ha' hb' hc', blk a a' ha ha' e₁, blk b b' hb hb' e₂, blk c c' hc hc' e₃]
  obtain ⟨c₁, hc₁, hb₁⟩ := hz (combineTuple op a b c) (hD a b c ha hb hc)
  obtain ⟨c₂, hc₂, hb₂⟩ := hz (combineTuple op a' b' c') (hD a' b' c' ha' hb' hc')
  show (Expr.encode code hr e (ℓ (combineTuple op a b c)))[j]? =
    (Expr.encode code hr e (ℓ (combineTuple op a' b' c')))[j]?
  rw [hc₁, hc₂]
  rw [hBB] at hb₁
  exact congrArg some (CL.atomBlock_injective code _ _ _ _ hb₁ hb₂)

end Legs

section Codes

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms}
  {inProgram outP : CExpr S → H} {ws : SymPlGH.Record.Direct.WordProgram} {N q : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : (Fin N → Fin q) → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Fin N → Fin q) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool} {op : Fin q → Fin q → Fin q → Fin q}
  {D : (Fin N → Fin q) → Prop}

/-- **The codes of the variables of every node reached by the walk are label congruences** when those of the root are:
the part of the tuple at a node is a segment of the codes of the root (`RowVisits.y_eq`), so each of its entries is the
code of a fixed variable of the root or absent. -/
theorem rowVisits_y_congruent {m : ℕ} (cz : (Fin N → Fin q) → Fin m → Fin d)
    (hcz : ∀ j, LabelCongruence op D fun z => cz z j) {c₀ : CExpr S} (hm : m ≤ nVars c₀) {off₀ : ℕ} {ρ₀ : H}
    {σ₀ : ∀ z, (AL z).Sel} {v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island ⟨c₀, off₀, ρ₀, fun z => List.ofFn (cz z), σ₀⟩ v)
    (i : ℕ) : LabelCongruence op D fun z => (v.y z)[i]? := by
  obtain ⟨vb, -, hvb⟩ := RowVisits.y_eq hv (fun z => by rw [List.length_ofFn]; exact hm)
  by_cases hin : i < nVars v.node ∧ vb + i < m
  · have e : (fun z => (v.y z)[i]?) = fun z => some (cz z ⟨vb + i, hin.2⟩) := by
      funext z
      rw [hvb z, List.getElem?_take_of_lt hin.1, List.getElem?_drop, List.getElem?_ofFn]
      simp [hin.2]
    rw [e]
    exact labelCongruence_comp_inj (fun _ _ h => Option.some.inj h) (hcz _)
  · have e : (fun z => (v.y z)[i]?) = fun _ => none := by
      funext z
      rw [hvb z]
      rcases Nat.lt_or_ge i (nVars v.node) with h1 | h1
      · rw [List.getElem?_take_of_lt h1, List.getElem?_drop, List.getElem?_eq_none (by simp; omega)]
      · rw [List.getElem?_eq_none (by simp; omega)]
    rw [e]
    exact labelCongruence_const none

end Codes

/-! ## The letters of the selected words of the datum -/

section SelWords

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

namespace LiftedLetters

end LiftedLetters

end SelWords

end SymPlGH.Evaluation.Odd.Record
