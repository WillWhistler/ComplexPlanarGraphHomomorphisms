module

public import SymPlGH.Evaluation.Odd.Record.ReaderPrincipal
public import SymPlGH.Even.Direct.Route.RouteTextLayout
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomain
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadSlots

/-!
# The codes of the points of the domain of a text

See Lemma 14.36 (the support witness on the tuples of blocks of
code legs), read in the labelled frame of Lemma 14.36 and on the slot legs of Lemma 13.27.

A point of the domain of a text (`LiftedLetters.TextDomain`) has as the block of every occurrence the slot block of a
permitted list and as the leg of every reader the global number of a slot of the sort of its letter. So it is the tuple
of blocks of codes of the variables (`LiftedLetters.textDomain_decodes`): the code of the permitted list at an
occurrence, the number of the slot at a reader.

* `kindBlocks_code_perm`, `kindBlocks_code_reader`: the block of the code of a list at the kind of a slot
  permutation is its slot block, the block of the code of a slot at the kind of a reader is the global number of the
  slot;
* `LiftedLetters.textDomain_decodes`: the codes of a point of the domain, the code of every occurrence the code of a
  permitted list;
* `LiftedLetters.eq_one_of_mem_permitted_natural`: a coupon natural at the lift of a class permits only the list `1`;
* `readSlots_nodup`, `turnCoords_nodup`: the reader slots of an expression and the turn coordinates of a node are
  distinct;
* `decodes_unique`, `routeDom_of_textDomain`: the tuple of codes of a point of the domain of a text is unique and lies
  in the domain of the entry.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Summation (blocksOf Decodes)
open SymPlGH.Record.Direct

/-! ## The blocks of codes on the slot legs -/

section Blocks

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} (hq : R.slotWidth ≤ q) (laws : R.Laws) {d : ℕ}
  (code : R.Perms ↪ Fin d)

/-- **The block of the code of a list at the kind of a slot permutation is its slot block.** -/
theorem kindBlocks_code_perm {κ : Fin (R.letters + 1)} (hκ : Expr.kindShape κ = .perm) (g : R.Perms)
    (b : Fin ((RecordCodeLegs.ofSlots R hq laws).kindWidth κ) → Fin q)
    (hw : (RecordCodeLegs.ofSlots R hq laws).kindWidth κ = R.slotWidth)
    (hb : ∀ i : Fin R.slotWidth, b (Fin.cast hw.symm i) = R.slotBlock hq g i) :
    (RecordCodeLegs.ofSlots R hq laws).kindBlocks code κ (code g) = some b := by
  have key : ∀ (σ : LabShape R.letters), σ = .perm →
      ∀ (b : Fin ((RecordCodeLegs.ofSlots R hq laws).legWidth σ) → Fin q)
        (hw : (RecordCodeLegs.ofSlots R hq laws).legWidth σ = R.slotWidth),
        (∀ i : Fin R.slotWidth, b (Fin.cast hw.symm i) = R.slotBlock hq g i) →
        (RecordCodeLegs.ofSlots R hq laws).atomBlock code σ (code g) = some b := by
    intro σ hσ b hw hb
    subst hσ
    change (Expr.decodePerm code (code g)).map (RecordCodeLegs.ofSlots R hq laws).resBlock = some b
    rw [Expr.decodePerm_code, Option.map_some]
    congr 1
    funext p
    show R.slotBlock hq g (Fin.cast R.length_slotWord p) = b p
    have e : b p = R.slotBlock hq g (Fin.cast hw p) := (congrArg b (Fin.ext rfl)).trans (hb (Fin.cast hw p))
    exact (congrArg (R.slotBlock hq g) (Fin.ext rfl)).trans e.symm
  exact key (Expr.kindShape κ) hκ b hw hb

/-- **The block of the code of a slot at the kind of a reader is the global number of the slot.** -/
theorem kindBlocks_code_reader [R.PrincipalReaders]
    {κ : Fin (R.letters + 1)} {x : Fin R.letters} (hκ : Expr.kindShape κ = .reader x)
    (i : Fin (R.readerCount x)) (hid : i.val < d)
    (b : Fin ((RecordCodeLegs.ofSlots R hq laws).kindWidth κ) → Fin q)
    (hb : ∀ k, b k = Fin.castLE hq (R.globalSlot ⟨R.letterSort x, R.readerSlot x i⟩)) :
    (RecordCodeLegs.ofSlots R hq laws).kindBlocks code κ ⟨i.val, hid⟩ = some b := by
  have key : ∀ (σ : LabShape R.letters), σ = .reader x →
      ∀ (b : Fin ((RecordCodeLegs.ofSlots R hq laws).legWidth σ) → Fin q),
        (∀ k, b k = Fin.castLE hq (R.globalSlot ⟨R.letterSort x, R.readerSlot x i⟩)) →
        (RecordCodeLegs.ofSlots R hq laws).atomBlock code σ ⟨i.val, hid⟩ = some b := by
    intro σ hσ b hb
    subst hσ
    change (if h : i.val < R.readerCount x then
      some ((RecordCodeLegs.ofSlots R hq laws).rdBlock x ⟨i.val, h⟩) else none) = some b
    rw [dite_eq_left i.isLt]
    congr 1
    funext k
    rw [hb k]
    exact congrArg (fun z => Fin.castLE hq (R.globalSlot z))
      ((RecordDatum.PrincipalReaders.onPrincipal x).sigma_legs_of k _)
  exact key (Expr.kindShape κ) hκ b hb

end Blocks

/-! ## The codes of the points of the domain -/

section Domain

attribute [local instance] Classical.propDecidable

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (laws : R.Laws) {q : ℕ} (hq : R.slotWidth ≤ q) (E : Expr S [] []) {m : ℕ}
  (sel : Fin m ↪ Fin (Expr.arity E)) (Φ : Finset R.sorts) (τ : H → Equiv.Perm (Σ s, Fin (R.slots s)))
  (tw : Fin (Fintype.card (T.OccVar E sel)) → H) (π : Fin (Fintype.card (T.OccVar E sel)) → Equiv.Perm R.sorts)
  (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
  (G : Fin (Fintype.card (T.OccVar E sel)) → Set R.Perms)
  (hΦ : ∀ r, R.letterSort (T.rdLetter E sel r) ∈ Φ) (words : List GroupWordNode) {d : ℕ} (code : R.Perms ↪ Fin d)

/-- The occurrence of a variable of the kind of a slot permutation. -/
theorem occIdx_equivFin (j : Fin m) (h : T.liftKindAt 1 E (sel j) = .perm) :
    T.occIdx E sel (Fintype.equivFin (T.OccVar E sel) ⟨j, h⟩) = j := by
  unfold occIdx
  rw [Equiv.symm_apply_apply]

/-- The reader of a variable of the kind of a reader. -/
theorem rdIdx_equivFin (j : Fin m) (h : ∃ x, T.liftKindAt 1 E (sel j) = .reader x) :
    T.rdIdx E sel (Fintype.equivFin (T.RdVar E sel) ⟨j, h⟩) = j := by
  unfold rdIdx
  rw [Equiv.symm_apply_apply]

/-- **A point of the domain of a text is the tuple of blocks of codes of its variables** (Lemma 14.36): the code of a
permitted list at every occurrence, whose slot block is the block of the occurrence, and the number of the slot at every
reader, whose global number is the leg of the reader. -/
theorem textDomain_decodes [R.PrincipalReaders] (hrd : ∀ a, R.readerCount a ≤ d)
    (z : Fin (∑ j, T.textWidth laws hq E sel j) → Fin q)
    (hz : T.TextDomain laws hq E sel Φ τ tw π hτπ hπ G hΦ words z) :
    ∃ cz : Fin m → Fin d, Decodes (T.textWidth laws hq E sel)
        (fun j => (RecordCodeLegs.ofSlots R hq laws).kindBlocks code (T.liftKindAt 1 E (sel j)).kindIndex) cz z ∧
      ∀ f, ∃ g ∈ G f, cz (T.occIdx E sel f) = code g := by
  obtain ⟨-, hocc, hrdr⟩ := hz
  have hsort : ∀ r, R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ r)) = R.letterSort (T.rdLetter E sel r) :=
    fun r => R.sortFrameSort_code Φ _ (hΦ r)
  have hshape : ∀ j, Expr.kindShape (T.liftKindAt 1 E (sel j)).kindIndex = T.liftKindAt 1 E (sel j) :=
    fun j => T.kindShape_kindIndex_liftKindAt 1 E (sel j)
  have hblk : ∀ {j₁ j₂ : Fin m}, j₁ = j₂ → ∀ (k₁ : Fin (T.textWidth laws hq E sel j₁))
      (k₂ : Fin (T.textWidth laws hq E sel j₂)), k₁.val = k₂.val →
      blocksOf (T.textWidth laws hq E sel) z j₁ k₁ = blocksOf (T.textWidth laws hq E sel) z j₂ k₂ := by
    intro j₁ j₂ hj k₁ k₂ hk
    subst hj
    rw [Fin.ext hk]
  have hcode : ∀ j, ∃ c : Fin d, (RecordCodeLegs.ofSlots R hq laws).kindBlocks code
      (T.liftKindAt 1 E (sel j)).kindIndex c = some (blocksOf (T.textWidth laws hq E sel) z j) ∧
      ∀ (h : T.liftKindAt 1 E (sel j) = .perm),
        ∃ g ∈ G (Fintype.equivFin (T.OccVar E sel) ⟨j, h⟩), c = code g := by
    intro j
    have hcases : T.liftKindAt 1 E (sel j) = .perm ∨ ∃ a, T.liftKindAt 1 E (sel j) = .reader a := by
      rw [← hshape j]
      generalize (T.liftKindAt 1 E (sel j)).kindIndex = κ
      refine Fin.cases ?_ (fun a => ?_) κ
      · exact Or.inl rfl
      · exact Or.inr ⟨a, rfl⟩
    rcases hcases with hp | ⟨a, hr⟩
    · obtain ⟨g, hg, hgb⟩ := hocc (Fintype.equivFin (T.OccVar E sel) ⟨j, hp⟩)
      have hj : T.occIdx E sel (Fintype.equivFin (T.OccVar E sel) ⟨j, hp⟩) = j := T.occIdx_equivFin E sel j hp
      have hw : (RecordCodeLegs.ofSlots R hq laws).kindWidth (T.liftKindAt 1 E (sel j)).kindIndex =
          R.slotWidth := by
        change T.textWidth laws hq E sel j = R.slotWidth
        rw [← hj]
        exact T.textWidth_occ laws hq E sel _
      refine ⟨code g, kindBlocks_code_perm hq laws code (by rw [hshape j]; exact hp) g _ hw fun i => ?_,
        fun _ => ⟨g, hg, rfl⟩⟩
      rw [← congrFun hgb i]
      exact hblk hj.symm _ _ (by rfl)
    · have hj : T.rdIdx E sel (Fintype.equivFin (T.RdVar E sel) ⟨j, ⟨a, hr⟩⟩) = j :=
        T.rdIdx_equivFin E sel j ⟨a, hr⟩
      set r := Fintype.equivFin (T.RdVar E sel) ⟨j, ⟨a, hr⟩⟩ with hrdef
      have hra : T.rdLetter E sel r = a := by
        have h1 := T.liftKindAt_rdIdx E sel r
        rw [hj, hr] at h1
        exact (LabShape.reader.inj h1).symm
      obtain ⟨i, hi⟩ := hrdr r
      have hsr : R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ r)) = R.letterSort a :=
        (hsort r).trans (congrArg R.letterSort hra)
      have hslots : R.slots (R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ r))) = R.readerCount a :=
        (congrArg R.slots hsr).trans (R.readerCount_eq_slots a).symm
      have hia : i.val < R.readerCount a := hslots ▸ i.isLt
      refine ⟨⟨i.val, lt_of_lt_of_le hia (hrd a)⟩,
        kindBlocks_code_reader hq laws code (by rw [hshape j]; exact hr) ⟨i.val, hia⟩ (lt_of_lt_of_le hia (hrd a)) _
          fun k => ?_, fun h => absurd (h.symm.trans hr) (by simp)⟩
      have hw1 : T.textWidth laws hq E sel j = 1 := hj ▸ T.textWidth_rd laws hq E sel r
      have hk0 : k.val = 0 := by
        have hlt : k.val < T.textWidth laws hq E sel j := k.isLt
        rw [hw1] at hlt
        omega
      have e := congrFun hi 0
      simp only [Matrix.cons_val_zero] at e
      have hx : (⟨R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ r)), i⟩ : Σ s, Fin (R.slots s)) =
          ⟨R.letterSort a, R.readerSlot a ⟨i.val, hia⟩⟩ :=
        Sigma.ext hsr ((Fin.heq_ext_iff (congrArg R.slots hsr)).mpr (R.readerSlot_val a ⟨i.val, hia⟩).symm)
      rw [hblk hj.symm k (Fin.cast (T.textWidth_rd laws hq E sel r).symm 0) (by simp [hk0]), e, hx]
  choose cz hcz using hcode
  refine ⟨cz, fun j => (hcz j).1, fun f => ?_⟩
  obtain ⟨g, hg, hc⟩ := (hcz (T.occIdx E sel f)).2 (T.liftKindAt_occIdx E sel f)
  refine ⟨g, ?_, hc⟩
  have hfe : Fintype.equivFin (T.OccVar E sel) ⟨T.occIdx E sel f, T.liftKindAt_occIdx E sel f⟩ = f := by
    rw [← Equiv.eq_symm_apply]
    exact Subtype.ext rfl
  rw [hfe] at hg
  exact hg

end LiftedLetters

end Domain

/-! ## The permitted lists of natural coupons -/

section Natural

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n} (M : MoritaLines R laws)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **A coupon natural at the lift of a class permits only the list `1`** (Lemmas 13.25 and 13.27): at a list
other than `1` the labelling of the coupon is not consistent, so its term with lifts vanishes, and so does every column
of its value at the unit. -/
theorem eq_one_of_mem_permitted_natural (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    {k : Fin S.coupons} {β : T.ExtClass M} {g : R.Perms}
    (hg : g ∈ T.permitted M mat A readers (T.liftedReader readers hreaders) k β)
    (hn : R.LiftNatural laws T.dim T.σ (T.passage laws) mat A β.lift k) : g = 1 := by
  obtain ⟨c, -, hc⟩ := hg
  by_contra hne
  apply hc
  have hcons : ¬ R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers β.lift
      (Expr.coupon (S := S) k) g := fun h => hne (h hn)
  have h0 := R.liftTerm_eq_zero_of_not_consistentNode laws T.dim T.σ (T.passage laws) mat A act readers
    (T.liftedReader readers hreaders) hA.one hA.mul hA.mul_adj hA.mul_hom hA.slotAction (T.passLeft_passage laws)
    (fun w b d g => wordPassageAt_twist hT hA w b d g)
    (fun l a i => T.twistedBy_liftedReader laws readers hreaders l a i) β.lift (Expr.coupon k) g hcons
  have hX : twX R laws T mat A readers (T.liftedReader readers hreaders) β.lift (Expr.coupon (S := S) k) g = 0 := by
    unfold twX
    have ht : twTerm R laws T mat A readers (T.liftedReader readers hreaders) β.lift (Expr.coupon (S := S) k) g = 0 :=
      h0
    rw [ht]
    ext p q
    simp [atUnit]
  rw [hX, Matrix.zero_mul]

end LiftedLetters

end Natural

/-! ## The turn coordinates of a word node are distinct -/

section Distinct

variable {n : ℕ} {S : CouponSignature n}

/-- **The reader slots of an expression are distinct**: the slots of the first arm of a composite or a tensor product
lie below its labels, those of the second arm above. -/
theorem readSlots_nodup : ∀ {u v : List (Fin n)} (e : Expr S u v), (readSlots e).Nodup
  | _, _, .coupon _ => List.nodup_nil
  | _, _, .id _ => List.nodup_nil
  | _, _, .read _ => List.nodup_singleton 1
  | _, _, .comp f g => by
      refine List.Nodup.append ((readSlots_nodup f).map (fun _ _ h => by omega))
        ((readSlots_nodup g).map (fun _ _ h => by omega)) ?_
      intro x hx hx'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨p', -, hp'⟩ := List.mem_map.mp hx'
      have := readSlots_lt f p hp
      omega
  | _, _, .tensor f g => by
      refine List.Nodup.append ((readSlots_nodup f).map (fun _ _ h => by omega))
        ((readSlots_nodup g).map (fun _ _ h => by omega)) ?_
      intro x hx hx'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨p', -, hp'⟩ := List.mem_map.mp hx'
      have := readSlots_lt f p hp
      omega

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]) (ws : WordProgram)

/-- **The turn coordinates of a node are distinct** (the hypothesis `hwn` of `exists_consistent_agrees`). -/
theorem turnCoords_nodup (c : CExpr R.signature) : (turnCoords X letterCup ws c).Nodup := by
  cases c with
  | cup q =>
      exact ((SymPlGH.Record.Direct.readsSlots_spec (S := R.signature) _).1.nodup).map (fun _ _ h => by omega)
  | cap q =>
      simp only [turnCoords]
      cases X.cap (portWordAt ws q) with
      | none => exact List.nodup_nil
      | some e => exact readSlots_nodup e
  | table l s t =>
      simp only [turnCoords]
      cases X.table l (portWordAt ws s) (portWordAt ws t) with
      | none => exact List.nodup_nil
      | some e => exact readSlots_nodup e
  | occ _ => exact List.nodup_nil
  | read _ => exact List.nodup_nil
  | select _ => exact List.nodup_nil
  | identity _ => exact List.nodup_nil
  | comp _ _ => exact List.nodup_nil
  | tensor _ _ => exact List.nodup_nil

end Distinct

end SymPlGH.Evaluation.Odd.Record

/-! ## The points of the domain of a text in the domain of the entry -/

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Summation (blocksOf Decodes)

section Dom

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {laws : R'.Laws} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (outP : CExpr R.signature → H)
  (houtP : ∀ (g : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {qs : List ℕ},
    CExpr.expandVars X ws g = some (E, qs) → outP g = wordPerm T.σ E.2.1)
  {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (M : MoritaLines R' laws)
  (mat : ∀ k, Matrix (WordIdx T.dim (R.signature.output k)) (WordIdx T.dim (R.signature.input k)) L.K)
  {A : H → Matrix R'.Reg R'.Reg L.K} {act : H → R'.Perms → R'.Perms} (readers : Fin R.letters → ℕ)
  (hreaders : ∀ l a, R'.readerCount (T.lo l a) = readers a) {q : ℕ} (hq : R'.slotWidth ≤ q)
  (Φ : Finset R'.sorts) (τ : H → Equiv.Perm (Σ s, Fin (R'.slots s)))
  (π : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Equiv.Perm R'.sorts)
  (hτπ : ∀ f x, (τ (occTwist T X ws outP hE M f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
  (hΦ : ∀ r, R'.letterSort (T.rdLetter e (CExpr.selectOf X ws hE) r) ∈ Φ) (words : List GroupWordNode) {d : ℕ}
  (code : R'.Perms ↪ Fin d)

/-- **The codes of which a tuple is the blocks are unique**, the blocks of different codes of one kind being
different. -/
theorem decodes_unique {cz cz' : Fin ps.length → Fin d}
    {z : Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q}
    (h : Decodes (T.textWidth laws hq e (CExpr.selectOf X ws hE))
      (fun j => (RecordCodeLegs.ofSlots R' hq laws).kindBlocks code
        (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex) cz z)
    (h' : Decodes (T.textWidth laws hq e (CExpr.selectOf X ws hE))
      (fun j => (RecordCodeLegs.ofSlots R' hq laws).kindBlocks code
        (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex) cz' z) : cz = cz' :=
  funext fun j => (RecordCodeLegs.ofSlots R' hq laws).atomBlock_injective code _ _ _ _ (h j) (h' j)

include houtP in
/-- **The tuple of codes of a point of the domain of a text is in the domain of the entry**
(Lemmas 14.36 and 14.37): it has
one code per variable, each decoding at the kind of its variable (the block of a code of a list at an occurrence, the
number of a slot of the letter at a reader), and at every occurrence whose coupon is natural at its right lift the code
of `1`, the only list a natural coupon permits (`eq_one_of_mem_permitted_natural`). -/
theorem routeDom_of_textDomain [R'.PrincipalReaders] (hA : TwistLaws R' A act) (hT : TwistsLetters A T laws)
    (hrd : ∀ a, R'.readerCount a ≤ d) {z : Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q}
    (hz : T.TextDomain laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws outP hE M) π hτπ hπ
      (occPermitted T X ws outP hE M mat A readers hreaders) hΦ words z)
    {cz : Fin ps.length → Fin d}
    (hcz : Decodes (T.textWidth laws hq e (CExpr.selectOf X ws hE))
      (fun j => (RecordCodeLegs.ofSlots R' hq laws).kindBlocks code
        (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex) cz z) :
    RouteDom readers code (fun k ρ => R'.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) outP c
      (List.ofFn cz) := by
  obtain ⟨cz', hdec', hocc'⟩ := T.textDomain_decodes laws hq e (CExpr.selectOf X ws hE) Φ τ _ π hτπ hπ _ hΦ words code
    hrd z hz
  obtain rfl := decodes_unique T X ws hE hq code hdec' hcz
  have hlk : (CExpr.varKinds c).length = ps.length := CExpr.length_varKinds X ws c hE
  have hshape : ∀ j, Expr.kindShape (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex =
      T.liftKindAt 1 e (CExpr.selectOf X ws hE j) := fun j => T.kindShape_kindIndex_liftKindAt 1 e _
  refine ⟨by rw [List.length_ofFn, hlk], fun j k t hk ht => ?_, fun j k ρ hocc hnat => ?_⟩
  · have hj : j < ps.length := by
      have := (List.getElem?_eq_some_iff.mp ht).1
      rwa [List.length_ofFn] at this
    have htj : t = cz' ⟨j, hj⟩ := by
      rw [List.getElem?_ofFn] at ht
      simp only [dite_eq_left hj, Option.some.injEq] at ht
      exact ht.symm
    subst htj
    have hkv := getElem?_liftVarKinds_selectOf T X ws hE 1 ⟨j, hj⟩
    cases k with
    | none =>
        have hp : (CExpr.liftVarKinds T X ws c 1)[j]? = some .perm :=
          (liftVarKinds_getElem?_eq_perm_iff T X ws c 1 j).mpr hk
        rw [hp] at hkv
        have hκ : Expr.kindShape (T.liftKindAt 1 e (CExpr.selectOf X ws hE ⟨j, hj⟩)).kindIndex = .perm := by
          rw [hshape, ← Option.some.inj hkv]
        have hd := hdec' ⟨j, hj⟩
        have key : ∀ (σ : LabShape R'.letters), σ = .perm →
            ∀ b, (RecordCodeLegs.ofSlots R' hq laws).atomBlock code σ (cz' ⟨j, hj⟩) = some b →
              ∃ g, code g = cz' ⟨j, hj⟩ := by
          intro σ hσ b hb
          subst hσ
          change (Expr.decodePerm code (cz' ⟨j, hj⟩)).map (RecordCodeLegs.ofSlots R' hq laws).resBlock = some b at hb
          cases hg : Expr.decodePerm code (cz' ⟨j, hj⟩) with
          | none => rw [hg] at hb; exact absurd hb (by simp)
          | some g => exact ⟨g, Expr.eq_of_decodePerm code hg⟩
        exact key _ hκ _ hd
    | some a =>
        have hfst := map_fst_liftOffsets T X ws c
        have hoff : ∃ π', (CExpr.liftOffsets T X ws c)[j]? = some (some a, π') := by
          have h1 : ((CExpr.liftOffsets T X ws c).map Prod.fst)[j]? = some (some a) := by rw [hfst]; exact hk
          rw [List.getElem?_map] at h1
          obtain ⟨⟨o, π'⟩, h2, h3⟩ := Option.map_eq_some_iff.mp h1
          simp only at h3
          subst h3
          exact ⟨π', h2⟩
        obtain ⟨π', hπ'⟩ := hoff
        have hr : (CExpr.liftVarKinds T X ws c 1)[j]? = some (.reader (T.lo (π' * 1) a)) := by
          rw [liftVarKinds_eq_offsets T X ws c 1, List.getElem?_map, hπ']
          rfl
        rw [hr] at hkv
        have hκ : Expr.kindShape (T.liftKindAt 1 e (CExpr.selectOf X ws hE ⟨j, hj⟩)).kindIndex =
            .reader (T.lo (π' * 1) a) := by
          rw [hshape, ← Option.some.inj hkv]
        have hd := hdec' ⟨j, hj⟩
        have key : ∀ (σ : LabShape R'.letters), σ = .reader (T.lo (π' * 1) a) →
            ∀ b, (RecordCodeLegs.ofSlots R' hq laws).atomBlock code σ (cz' ⟨j, hj⟩) = some b →
              (cz' ⟨j, hj⟩).val < readers a := by
          intro σ hσ b hb
          subst hσ
          change (if h : (cz' ⟨j, hj⟩).val < R'.readerCount (T.lo (π' * 1) a) then
            some ((RecordCodeLegs.ofSlots R' hq laws).rdBlock (T.lo (π' * 1) a) ⟨_, h⟩) else none) = some b at hb
          split_ifs at hb with hlt
          rw [← hreaders (π' * 1) a]
          exact hlt
        exact key _ hκ _ hd
  · have hlt : j < (CExpr.occLifts outP 1 c).length := (List.getElem?_eq_some_iff.mp hocc).1
    have hvk : (CExpr.varKinds c)[j]? = some none :=
      (CExpr.occLifts_isSome outP 1 c j _ hocc).mpr rfl
    have hj : j < ps.length := by
      rw [← hlk]
      exact (List.getElem?_eq_some_iff.mp hvk).1
    have hp : (CExpr.liftVarKinds T X ws c 1)[j]? = some .perm :=
      (liftVarKinds_getElem?_eq_perm_iff T X ws c 1 j).mpr hvk
    have hkv := getElem?_liftVarKinds_selectOf T X ws hE 1 ⟨j, hj⟩
    rw [hp] at hkv
    have hperm : T.liftKindAt 1 e (CExpr.selectOf X ws hE ⟨j, hj⟩) = .perm := (Option.some.inj hkv).symm
    set f := Fintype.equivFin (T.OccVar e (CExpr.selectOf X ws hE)) ⟨⟨j, hj⟩, hperm⟩ with hf
    have hjf : T.occIdx e (CExpr.selectOf X ws hE) f = ⟨j, hj⟩ :=
      T.occIdx_equivFin e (CExpr.selectOf X ws hE) ⟨j, hj⟩ hperm
    have hoc := occLifts_occIdx T X ws outP hE f
    rw [hjf] at hoc
    rw [hocc] at hoc
    obtain ⟨hk, hρ⟩ := Prod.mk.inj (Option.some.inj (Option.some.inj hoc))
    obtain ⟨g, hg, hcg⟩ := hocc' f
    have hlift := nodeClassAt_occIdx_lift T X ws outP houtP hE M f
    have hg1 : g = 1 := by
      refine T.eq_one_of_mem_permitted_natural M mat readers hreaders hA hT hg ?_
      rw [hlift, ← hk, ← hρ]
      exact hnat
    rw [List.getElem?_ofFn]
    simp only [dite_eq_left hj]
    rw [← hjf, hcg, hg1]

end Dom

end SymPlGH.Record.Direct
