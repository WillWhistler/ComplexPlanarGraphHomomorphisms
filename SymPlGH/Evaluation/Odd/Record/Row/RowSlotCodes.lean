module

public import SymPlGH.Even.Direct.Route.RouteColumnRows
public import SymPlGH.Evaluation.Odd.Record.Row.RowFields
public import SymPlGH.Evaluation.Odd.Record.Row.RowPositions
public import SymPlGH.Evaluation.Odd.Record.TurnLegs
public import SymPlGH.Even.Direct.TwistZstarWords

/-!
# The codes of the positions of the selected words of the walk

Lemma 12.9 (in its proof the supports are pulled back to `Z_*` through the positions and lists of `v`, slot images
of group words, which commute with `phi_kappa`; a relabelled table is the pullback of a native
support (Lemma 12.7) and is preserved), with the slot legs of Lemma 13.27.

On the slot legs a reader slot is read on one leg valued in the global number of its slot (`RecordDatum.readerBlock`),
the code of the position of its letter in a selected word (`posCode`). So when the codes of the positions of the
selected words of a family combine under the operation:

* `LiftedLetters.commutingLegs_readsOn_of_posCode`: **the legs of the layer of readers of the family commute**;
* `LiftedLetters.slotCode_combine`, `LiftedLetters.posCode_combine_of_positions`: **the code of the slot at a fixed
  position of the text combines**, and so do **the codes of the slots of a family of selected words at fixed
  positions**, on a domain read by the layout of the text at the stored lists of the occurrences: a position is the
  image of a start under a free word of the lists (`TwistLayout.freeLabel_combine`,
  `LiftedLetters.sortFrameSlot_textLayout_free`);
* `RowVisit.outCls_preserved`: **the output classes of a node of the walk at a reached column are preserved** when its
  output selected word is, on the domain, a fixed word at positions whose codes combine and the class condition read on
  the codes of the positions is preserved (the pullback of the native supports of `routeWordClassTest_preserved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr readsOn)

/-! ## Selected words with the letters of a word -/

section OrFirst

variable {n : ℕ} {readers : Fin n → ℕ} (hpos : ∀ a, 0 < readers a)

/-- **A selected word with the letters of a word**: the selected word itself when it has them, the first slots of the
word otherwise. -/
def TSel.orFirst (u : List (Fin n)) (tw : TSel readers) : TSel readers :=
  if TSel.letters tw = u then tw else u.map fun a => ⟨a, ⟨0, hpos a⟩⟩

/-- The letters of the first-slot completion of a selection on `u` are `u`. -/
theorem TSel.letters_orFirst (u : List (Fin n)) (tw : TSel readers) : TSel.letters (TSel.orFirst hpos u tw) = u := by
  unfold TSel.orFirst
  split_ifs with h
  · exact h
  · change List.map Sigma.fst (u.map fun a => (⟨a, ⟨0, hpos a⟩⟩ : Σ a : Fin n, Fin (readers a))) = u
    rw [List.map_map]
    exact List.map_id u

/-- A selection on `u` is its own first-slot completion. -/
theorem TSel.orFirst_of_letters {u : List (Fin n)} {tw : TSel readers} (h : TSel.letters tw = u) :
    TSel.orFirst hpos u tw = tw := by
  unfold TSel.orFirst
  exact ite_eq_left h

end OrFirst

/-! ## The layer of readers at positions whose codes combine -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws} {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {q d : ℕ} (code : R.Perms ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (op : Fin q → Fin q → Fin q → Fin q) {N : ℕ} (D : (Fin N → Fin q) → Prop)

include hreaders in
/-- **The legs of a layer of readers commute on the slot legs** when the codes of the positions of its reader slots
combine under the operation (Lemmas 12.9 and 13.27): a reader slot is read on one leg valued in the code of its
position. -/
theorem commutingLegs_readsOn_of_posCode (hq : R.slotWidth ≤ q) [R.PrincipalReaders] :
    ∀ (u : List (Fin n)) (ρ l : H), leftLift T.σ u ρ = l →
      ∀ (r : (Fin N → Fin q) → Expr.Labels R.Perms readers (readsOn (S := S) u)),
        (∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
          posCode hq (T.word u l) (T.posOfReads hreaders u l (r fun x => op (z₁ x) (z₂ x) (z₃ x))) j =
            op (posCode hq (T.word u l) (T.posOfReads hreaders u l (r z₁)) j)
              (posCode hq (T.word u l) (T.posOfReads hreaders u l (r z₂)) j)
              (posCode hq (T.word u l) (T.posOfReads hreaders u l (r z₃)) j)) →
        T.CommutingLegs (RecordCodeLegs.ofSlots R hq laws) code hr mat A op ρ (readsOn (S := S) u) D r
  | [], ρ, _, _, r, _ => T.commutingLegs_id (RecordCodeLegs.ofSlots R hq laws) code hr mat A op D ρ [] r
  | a :: w, ρ, l, hl, r, hpos => by
      have hl' : leftLift T.σ w ρ = T.σ a * l := by
        rw [← hl, ← T.σ_mul_leftLift_cons a w ρ]
      have hx : leftLift T.σ [a] (leftLift T.σ w ρ) = l := by
        rw [← hl, ← leftLift_append]
        rfl
      have hread : T.CommutingLegs (RecordCodeLegs.ofSlots R hq laws) code hr mat A op (leftLift T.σ w ρ)
          (Expr.read (S := S) a) D (fun z => (r z).2.1) := by
        intro j hj hfree
        have hj1 : j = 1 := by
          have h0 : j ≠ 0 := hfree
          change j < 2 at hj
          omega
        subst hj1
        refine ⟨fun z _ => posCode hq (T.word (a :: w) l) (T.posOfReads hreaders (a :: w) l (r z))
          ⟨0, Nat.succ_pos _⟩, fun z₁ z₂ z₃ d₁ d₂ d₃ => funext fun _ => hpos z₁ z₂ z₃ d₁ d₂ d₃ _,
          fun z _ => ⟨_, rfl, ?_⟩⟩
        change (RecordCodeLegs.ofSlots R hq laws).atomBlock code
          (.reader (T.lo (leftLift T.σ [a] (leftLift T.σ w ρ)) a)) (Expr.readerLetter hr (r z).2.1.2) = _
        have key : ∀ l', l' = l → ∀ hlt : (Expr.readerLetter hr (r z).2.1.2).val < R.readerCount (T.lo l' a),
            (RecordCodeLegs.ofSlots R hq laws).atomBlock code (.reader (T.lo l' a)) (Expr.readerLetter hr (r z).2.1.2) =
              some (fun _ => posCode hq (T.word (a :: w) l) (T.posOfReads hreaders (a :: w) l (r z))
                ⟨0, Nat.succ_pos _⟩) := by
          rintro l' rfl hlt
          rw [ofSlots_atomBlock_principal hq laws code _ _ hlt]
          rfl
        exact key _ hx (by rw [hx, hreaders l a]; exact (r z).2.1.2.isLt)
      exact (T.commutingLegs_tensor_iff (RecordCodeLegs.ofSlots R hq laws) code hr mat A op D ρ (Expr.read a)
        (readsOn w) r).mpr ⟨hread, commutingLegs_readsOn_of_posCode hq w ρ (T.σ a * l) hl' (fun z => (r z).2.2)
          (fun z₁ z₂ z₃ d₁ d₂ d₃ j => hpos z₁ z₂ z₃ d₁ d₂ d₃ j.succ)⟩

end LiftedLetters

/-! ## The codes of the slots of selected words at positions of the text -/

section Text

attribute [local instance] Classical.propDecidable

namespace LiftedLetters

open SymPlGH.Record.Direct (TwistLayout TwistOperation GroupWordNode reindexFree)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (laws : R.Laws) {q : ℕ} (hq : R.slotWidth ≤ q) (E : Expr S [] []) {m : ℕ}
  (sel : Fin m ↪ Fin (Expr.arity E)) (Φ : Finset R.sorts) (τ : H → Equiv.Perm (Σ s, Fin (R.slots s)))
  (tw : Fin (Fintype.card (T.OccVar E sel)) → H) (π : Fin (Fintype.card (T.OccVar E sel)) → Equiv.Perm R.sorts)
  (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
  (G : Fin (Fintype.card (T.OccVar E sel)) → Set R.Perms)
  (hΦ : ∀ r, R.letterSort (T.rdLetter E sel r) ∈ Φ) (words : List GroupWordNode)

/-- **The start of a reader variable of the text at a point**: the global slot of its decoded position. -/
abbrev textStart [R.PrincipalReaders] (dflt : (s : Fin (Fintype.card (T.RdVar E sel))) →
      Fin (R.slots (R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ s)))))
    (z : Fin (∑ j, T.textWidth laws hq E sel j) → Fin q) (r : Fin (Fintype.card (T.RdVar E sel))) :
    Σ s, Fin (R.slots s) :=
  R.sortFrameSlot hq Φ ⟨(T.textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ words).code r,
    (T.textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ words).decodedPos z dflt r⟩

/-- **The start of a reader variable at a point read by the layout of the text and decoding into codes is the global
slot of the code of the variable** (the reading of a reader on one leg, Lemma 13.27 rule 3). -/
theorem textStart_of_decodes [R.PrincipalReaders] (dflt : (s : Fin (Fintype.card (T.RdVar E sel))) →
      Fin (R.slots (R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ s)))))
    {z : Fin (∑ j, T.textWidth laws hq E sel j) → Fin q}
    {lists : Fin (Fintype.card (T.OccVar E sel)) → Equiv.Perm (R.sortFrame hq Φ).Slot}
    {pos : (r : Fin (Fintype.card (T.RdVar E sel))) → Fin (R.slots (R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ r))))}
    (hR : (T.textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ words).Reads z lists pos) {d : ℕ}
    (code : R.Perms ↪ Fin d) {cz : Fin m → Fin d}
    (hdec : SymPlGH.Evaluation.Summation.Decodes (T.textWidth laws hq E sel)
      (fun j => (RecordCodeLegs.ofSlots R hq laws).kindBlocks code (T.liftKindAt 1 E (sel j)).kindIndex) cz z)
    (r : Fin (Fintype.card (T.RdVar E sel))) :
    ∃ is : Fin (R.readerCount (T.rdLetter E sel r)), (cz (T.rdIdx E sel r)).val = is.val ∧
      T.textStart laws hq E sel Φ τ tw π hτπ hπ G hΦ words dflt z r =
        ⟨R.letterSort (T.rdLetter E sel r), R.readerSlot _ is⟩ := by
  obtain ⟨is, hc, hleg⟩ := T.blocksOf_rdIdx_of_decodes laws hq E sel code hdec r
  refine ⟨is, hc, ?_⟩
  obtain ⟨-, ep⟩ := TwistLayout.decoded_eq_of_reads (R.sortFrame_label_injective hq Φ) dflt hR
  have h : SymPlGH.Evaluation.Summation.blocksOf (T.textWidth laws hq E sel) z (T.rdIdx E sel r)
      (Fin.cast (T.textWidth_rd laws hq E sel r).symm ⟨0, Nat.one_pos⟩) =
        (R.sortFrame hq Φ).embed (R.sortFrameCode Φ _ (hΦ r)) (pos r) := hR.starts r
  rw [hleg, RecordDatum.sortFrame_embed] at h
  unfold textStart
  rw [ep]
  exact (R.globalSlot_injective (Fin.castLE_injective hq h)).symm

include hτπ hπ in
/-- **The values of free words at the stored lists of the variables keep the sorts of `Φ`** at a point read by the
layout of the text: the stored list of an occurrence keeps them, every other variable acts by `1`. -/
theorem listValue_keepSorts (h1 : τ 1 = 1) {Z : Type} (leafV : Z → ℕ → R.Perms × H) (z : Z)
    (g : Fin (Fintype.card (T.OccVar E sel)) → R.Perms) (hocc : ∀ f, leafV z (T.occIdx E sel f) = (g f, tw f))
    (hoff : ∀ j, T.occOf E sel j = none → leafV z j = (1, 1)) (W : FreeGroup ℕ) (x : Σ s, Fin (R.slots s)) :
    (listValue τ leafV z W x).1 ∈ Φ ↔ x.1 ∈ Φ := by
  have hl : (fun j => twSlotList τ (leafV z j).1 (leafV z j).2) =
      GroupWordNode.reindexLeaf (T.occOf E sel) (T.textLeafG E sel τ tw g) :=
    (T.reindexLeaf_textLeafG E sel τ tw h1 (leafV z) g hocc hoff).symm
  have hmem : listValue τ leafV z W ∈ R.keepSorts Φ := by
    refine FreeGroup.range_lift_le ?_ (MonoidHom.mem_range.mpr ⟨W, rfl⟩)
    rintro _ ⟨j, rfl⟩
    change (fun j => twSlotList τ (leafV z j).1 (leafV z j).2) j ∈ R.keepSorts Φ
    rw [hl]
    unfold GroupWordNode.reindexLeaf
    cases T.occOf E sel j with
    | none => exact (R.keepSorts Φ).one_mem
    | some f => exact fun x => T.textLeafG_keep E sel Φ τ tw π hτπ hπ g f x
  exact hmem x

/-- **The code of the slot at a fixed position of the text combines** (Lemmas 12.7, 12.9 and 15.23: a position
computed from a start by successive lists or inverse lists is a homomorphism on `Z`): on a preserved domain read by the
layout of the text at the stored lists of the occurrences, the image of a reader variable or of a fixed slot under the
value of a fixed free word, of a sort of `Φ`, has a code carrying the combination of three points to the combination of
their codes (`TwistLayout.freeLabel_combine`). -/
theorem slotCode_combine [R.PrincipalReaders] (h1 : τ 1 = 1) {op : Fin q → Fin q → Fin q → Fin q}
    (hop : TwistOperation (R.sortFrame hq Φ) op)
    (closed : hop.Closed (T.textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ words))
    (dflt : (s : Fin (Fintype.card (T.RdVar E sel))) →
      Fin (R.slots (R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ s)))))
    (D : (Fin (∑ j, T.textWidth laws hq E sel j) → Fin q) → Prop) (hD : PreservesRelation op D)
    (leafV : (Fin (∑ j, T.textWidth laws hq E sel j) → Fin q) → ℕ → R.Perms × H)
    (hleaf : ∀ z, D z → ∃ (lists : Fin (Fintype.card (T.OccVar E sel)) → Equiv.Perm (R.sortFrame hq Φ).Slot)
      (pos : (r : Fin (Fintype.card (T.RdVar E sel))) →
        Fin (R.slots (R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ r)))))
      (g : Fin (Fintype.card (T.OccVar E sel)) → R.Perms),
      (T.textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ words).Reads z lists pos ∧
      (∀ f, lists f = R.sortFrameList hq Φ (twSlotList τ (g f) (tw f))
        (twSlotList_mem_iff τ (g f) (tw f) (twist_mem_iff R Φ τ tw π hτπ hπ f))) ∧
      (∀ f, leafV z (T.occIdx E sel f) = (g f, tw f)) ∧ ∀ j, T.occOf E sel j = none → leafV z j = (1, 1))
    (p : FreeGroup ℕ × (Fin (Fintype.card (T.RdVar E sel)) ⊕ Σ s, Fin (R.slots s)))
    (hΦp : ∀ z, D z → (listValue τ leafV z p.1
      (p.2.elim (T.textStart laws hq E sel Φ τ tw π hτπ hπ G hΦ words dflt z) id)).1 ∈ Φ) :
    ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ →
      Fin.castLE hq (R.globalSlot (listValue τ leafV (fun x => op (z₁ x) (z₂ x) (z₃ x)) p.1
          (p.2.elim (T.textStart laws hq E sel Φ τ tw π hτπ hπ G hΦ words dflt fun x => op (z₁ x) (z₂ x) (z₃ x)) id))) =
        op (Fin.castLE hq (R.globalSlot (listValue τ leafV z₁ p.1
            (p.2.elim (T.textStart laws hq E sel Φ τ tw π hτπ hπ G hΦ words dflt z₁) id))))
          (Fin.castLE hq (R.globalSlot (listValue τ leafV z₂ p.1
            (p.2.elim (T.textStart laws hq E sel Φ τ tw π hτπ hπ G hΦ words dflt z₂) id))))
          (Fin.castLE hq (R.globalSlot (listValue τ leafV z₃ p.1
            (p.2.elim (T.textStart laws hq E sel Φ τ tw π hτπ hπ G hΦ words dflt z₃) id)))) := by
  intro z₁ z₂ z₃ d₁ d₂ d₃
  set Lay := T.textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ words with hLay
  have hinj := R.sortFrame_label_injective hq Φ
  -- the start of the position in the frame
  obtain ⟨s', hs'⟩ : ∃ s' : Fin (Fintype.card (T.RdVar E sel)) ⊕ (R.sortFrame hq Φ).Slot, ∀ z,
      p.2.elim (T.textStart laws hq E sel Φ τ tw π hτπ hπ G hΦ words dflt z) id =
        R.sortFrameSlot hq Φ (s'.elim (fun r => ⟨Lay.code r, Lay.decodedPos z dflt r⟩) id) := by
    rcases hp2 : p.2 with r | y
    · exact ⟨.inl r, fun z => rfl⟩
    · have hy : y.1 ∈ Φ := by
        obtain ⟨-, -, g, -, -, hocc, hoff⟩ := hleaf z₁ d₁
        have hx := hΦp z₁ d₁
        rw [hp2] at hx
        exact (T.listValue_keepSorts E sel Φ τ tw π hτπ hπ h1 leafV z₁ g hocc hoff p.1 y).mp hx
      exact ⟨.inr ((R.sortFrameSlotEquiv hq Φ).symm ⟨y, hy⟩), fun z =>
        (congrArg Subtype.val ((R.sortFrameSlotEquiv hq Φ).apply_symm_apply ⟨y, hy⟩)).symm⟩
  -- the code of the slot at every point of the domain is the label of the position
  have key : ∀ z, D z → Fin.castLE hq (R.globalSlot (listValue τ leafV z p.1
      (p.2.elim (T.textStart laws hq E sel Φ τ tw π hτπ hπ G hΦ words dflt z) id))) =
        Lay.freeLabel (reindexFree (T.occOf E sel) p.1) s' dflt z := by
    intro z hz
    obtain ⟨lists, pos, g, hR, hlists, hocc, hoff⟩ := hleaf z hz
    obtain ⟨el, -⟩ := TwistLayout.decoded_eq_of_reads hinj dflt hR
    rw [hs' z]
    unfold TwistLayout.freeLabel
    rw [el, RecordDatum.sortFrame_label, T.sortFrameSlot_textLayout_free laws hq E sel Φ τ tw π hτπ hπ G hΦ words h1
      (leafV z) g hlists hocc hoff]
    rfl
  rw [key _ (hD _ _ _ d₁ d₂ d₃), key z₁ d₁, key z₂ d₂, key z₃ d₃]
  have hZ : ∀ z, D z → ∃ lists pos, Lay.Reads z lists pos := fun z hz => by
    obtain ⟨lists, pos, g, hR, -⟩ := hleaf z hz
    exact ⟨lists, pos, hR⟩
  exact TwistLayout.freeLabel_combine hop hinj closed _ s' dflt (hZ z₁ d₁) (hZ z₂ d₂) (hZ z₃ d₃)

/-- **The codes of the slots of a family of selected words at fixed positions of the text combine**
(Lemmas 12.7, 12.9 and 15.23): when the selected words of a fixed word of letters of the sorts of
`Φ` have their letters at fixed
positions, starting at the reader variables or at fixed slots, the codes of their slots carry the combination of three
points to the combination of their codes (`slotCode_combine` at the position of every letter). -/
theorem posCode_combine_of_positions [R.PrincipalReaders] (h1 : τ 1 = 1) {op : Fin q → Fin q → Fin q → Fin q}
    (hop : TwistOperation (R.sortFrame hq Φ) op)
    (closed : hop.Closed (T.textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ words))
    (dflt : (s : Fin (Fintype.card (T.RdVar E sel))) →
      Fin (R.slots (R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ s)))))
    (D : (Fin (∑ j, T.textWidth laws hq E sel j) → Fin q) → Prop) (hD : PreservesRelation op D)
    (leafV : (Fin (∑ j, T.textWidth laws hq E sel j) → Fin q) → ℕ → R.Perms × H)
    (hleaf : ∀ z, D z → ∃ (lists : Fin (Fintype.card (T.OccVar E sel)) → Equiv.Perm (R.sortFrame hq Φ).Slot)
      (pos : (r : Fin (Fintype.card (T.RdVar E sel))) →
        Fin (R.slots (R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ r)))))
      (g : Fin (Fintype.card (T.OccVar E sel)) → R.Perms),
      (T.textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ words).Reads z lists pos ∧
      (∀ f, lists f = R.sortFrameList hq Φ (twSlotList τ (g f) (tw f))
        (twSlotList_mem_iff τ (g f) (tw f) (twist_mem_iff R Φ τ tw π hτπ hπ f))) ∧
      (∀ f, leafV z (T.occIdx E sel f) = (g f, tw f)) ∧ ∀ j, T.occOf E sel j = none → leafV z j = (1, 1))
    (w : List (Fin R.letters)) (hΦw : ∀ x ∈ w, R.letterSort x ∈ Φ)
    (posOf : (Fin (∑ j, T.textWidth laws hq E sel j) → Fin q) → (j : Fin w.length) → Fin (R.readerCount (w.get j)))
    (pd : List (FreeGroup ℕ × (Fin (Fintype.card (T.RdVar E sel)) ⊕ Σ s, Fin (R.slots s))))
    (hpd : ∀ z, D z → SelPositions (listValue τ leafV z)
      (T.textStart laws hq E sel Φ τ tw π hτπ hπ G hΦ words dflt z) (selectedAt w (posOf z)) pd) :
    ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
      posCode hq w (posOf fun x => op (z₁ x) (z₂ x) (z₃ x)) j =
        op (posCode hq w (posOf z₁) j) (posCode hq w (posOf z₂) j) (posCode hq w (posOf z₃) j) := by
  intro z₁ z₂ z₃ d₁ d₂ d₃ j
  have hsw : ∀ z, (selectedAt w (posOf z)).length = w.length := fun z => List.length_ofFn
  have hj : j.val < pd.length := by
    rw [← (hpd z₁ d₁).length_eq, hsw z₁]
    exact j.isLt
  set p := pd.get ⟨j.val, hj⟩ with hp
  -- the slot of the letter at every point of the domain is the image of the start of its position
  have hxz : ∀ z, D z → (⟨R.letterSort (w.get j), R.readerSlot (w.get j) (posOf z j)⟩ : Σ s, Fin (R.slots s)) =
      listValue τ leafV z p.1 (p.2.elim (T.textStart laws hq E sel Φ τ tw π hτπ hπ G hΦ words dflt z) id) := by
    intro z hz
    have h₁ : j.val < (selectedAt w (posOf z)).length := by
      rw [hsw z]
      exact j.isLt
    have hel : (selectedAt w (posOf z)).get ⟨j.val, h₁⟩ = ⟨w.get j, posOf z j⟩ := by
      unfold selectedAt
      rw [List.get_ofFn]
      rfl
    have hx := (hpd z hz).get h₁ hj
    rw [← hp, hel] at hx
    exact hx
  have hcode : ∀ z, D z → posCode hq w (posOf z) j = Fin.castLE hq (R.globalSlot (listValue τ leafV z p.1
      (p.2.elim (T.textStart laws hq E sel Φ τ tw π hτπ hπ G hΦ words dflt z) id))) := fun z hz => by
    unfold posCode
    rw [← hxz z hz]
  rw [hcode _ (hD _ _ _ d₁ d₂ d₃), hcode z₁ d₁, hcode z₂ d₂, hcode z₃ d₃]
  exact T.slotCode_combine laws hq E sel Φ τ tw π hτπ hπ G hΦ words h1 hop closed dflt D hD leafV hleaf p
    (fun z hz => by rw [← hxz z hz]; exact hΦw _ (List.get_mem _ _)) z₁ z₂ z₃ d₁ d₂ d₃

/-- **The codes of the slots of a family of selected words at fixed positions of the text combine**, read at the
reader layer of the word of their letters (the hypotheses `hposIn` and `hposOut` of the supports of the nodes of the
walk): off the domain the family is replaced by the first slots of the word (`TSel.orFirst`). -/
theorem posCode_combine_of_selPositions [R.PrincipalReaders] (h1 : τ 1 = 1) {op : Fin q → Fin q → Fin q → Fin q}
    (hop : TwistOperation (R.sortFrame hq Φ) op)
    (closed : hop.Closed (T.textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ words))
    (dflt : (s : Fin (Fintype.card (T.RdVar E sel))) →
      Fin (R.slots (R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ s)))))
    (D : (Fin (∑ j, T.textWidth laws hq E sel j) → Fin q) → Prop) (hD : PreservesRelation op D)
    (leafV : (Fin (∑ j, T.textWidth laws hq E sel j) → Fin q) → ℕ → R.Perms × H)
    (hleaf : ∀ z, D z → ∃ (lists : Fin (Fintype.card (T.OccVar E sel)) → Equiv.Perm (R.sortFrame hq Φ).Slot)
      (pos : (r : Fin (Fintype.card (T.RdVar E sel))) →
        Fin (R.slots (R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ r)))))
      (g : Fin (Fintype.card (T.OccVar E sel)) → R.Perms),
      (T.textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ words).Reads z lists pos ∧
      (∀ f, lists f = R.sortFrameList hq Φ (twSlotList τ (g f) (tw f))
        (twSlotList_mem_iff τ (g f) (tw f) (twist_mem_iff R Φ τ tw π hτπ hπ f))) ∧
      (∀ f, leafV z (T.occIdx E sel f) = (g f, tw f)) ∧ ∀ j, T.occOf E sel j = none → leafV z j = (1, 1))
    {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (hpos : ∀ a, 0 < readers a)
    {S' : CouponSignature n} (u : List (Fin n)) (l : H) (hΦw : ∀ x ∈ T.word u l, R.letterSort x ∈ Φ)
    (tws : (Fin (∑ j, T.textWidth laws hq E sel j) → Fin q) → TSel readers)
    (pd : List (FreeGroup ℕ × (Fin (Fintype.card (T.RdVar E sel)) ⊕ Σ s, Fin (R.slots s))))
    (hpd : ∀ z, D z → TSel.letters (tws z) = u ∧ SelPositions (listValue τ leafV z)
      (T.textStart laws hq E sel Φ τ tw π hτπ hπ G hΦ words dflt z) (T.selWord readers hreaders (tws z) l) pd) :
    ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
      posCode hq (T.word u l) (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S') u
          (TSel.orFirst hpos u (tws fun x => op (z₁ x) (z₂ x) (z₃ x))) (TSel.letters_orFirst hpos u _))) j =
        op (posCode hq (T.word u l) (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S') u
            (TSel.orFirst hpos u (tws z₁)) (TSel.letters_orFirst hpos u _))) j)
          (posCode hq (T.word u l) (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S') u
            (TSel.orFirst hpos u (tws z₂)) (TSel.letters_orFirst hpos u _))) j)
          (posCode hq (T.word u l) (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S') u
            (TSel.orFirst hpos u (tws z₃)) (TSel.letters_orFirst hpos u _))) j) :=
  T.posCode_combine_of_positions laws hq E sel Φ τ tw π hτπ hπ G hΦ words h1 hop closed dflt D hD leafV hleaf
    (T.word u l) hΦw (fun z => T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S') u
      (TSel.orFirst hpos u (tws z)) (TSel.letters_orFirst hpos u _))) pd fun z hz => by
    rw [T.selectedAt_posOfReads hreaders u l _ (TSel.letters_orFirst hpos u _),
      TSel.orFirst_of_letters hpos (hpd z hz).1]
    exact (hpd z hz).2

end LiftedLetters

end Text

/-! ## The output classes of the nodes of the walk -/

section Outputs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} {n : ℕ} {H : Type}
  [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {S : CouponSignature n} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  (AL : (Fin N → Fin q) → LiftSelAlg n readers R.Perms H mv)
  (HoutL : (z : Fin N → Fin q) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (VC : WordClasses T M) (D : (Fin N → Fin q) → Prop)

namespace RowVisit

/-- **The output classes of a node of the walk at a reached column are preserved** (the proof of Lemma 12.9: a
relabelled table is the pullback of a native support, Lemma 12.7, and is preserved): when the operation preserves the
domain, the output selected word of the node is, on the domain, a fixed word of letters at positions whose codes
combine under the operation, and the class condition read on the codes of the positions is preserved. -/
theorem outCls_preserved {op : Fin q → Fin q → Fin q → Fin q} (hD : PreservesRelation op D)
    (hq : R.slotWidth ≤ q) [R.PrincipalReaders] (v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d)
    (col : Fin M.blocks) (K : Fin VC.classes) (w : List (Fin R.letters))
    (posOf : (Fin N → Fin q) → (j : Fin w.length) → Fin (R.readerCount (w.get j)))
    (hsel : ∀ z, D z → T.selWord readers hreaders (v.outSel readers code act inProgram outP ws AL HoutL z)
      (permLift (outP v.node) v.ρ) = selectedAt w (posOf z))
    (hpos : ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
      posCode hq w (posOf fun x => op (z₁ x) (z₂ x) (z₃ x)) j =
        op (posCode hq w (posOf z₁) j) (posCode hq w (posOf z₂) j) (posCode hq w (posOf z₃) j))
    (htest : PreservesRelation op fun t : Fin w.length → Fin q =>
      ∃ pos, t = posCode hq w pos ∧
        (M.leftOf (selectedAt w pos) col).bind (VC.classOf (permLift (outP v.node) v.ρ)) = some K) :
    PreservesRelation op (v.outCls T readers hreaders code act inProgram outP ws AL HoutL VC D col K) := by
  rintro z₁ z₂ z₃ ⟨d₁, hR, h₁⟩ ⟨d₂, -, h₂⟩ ⟨d₃, -, h₃⟩
  have dz := hD _ _ _ d₁ d₂ d₃
  refine ⟨dz, hR, ?_⟩
  obtain ⟨pos, hpos', hc⟩ := htest _ _ _ ⟨posOf z₁, rfl, by rw [← hsel z₁ d₁]; exact h₁⟩
    ⟨posOf z₂, rfl, by rw [← hsel z₂ d₂]; exact h₂⟩ ⟨posOf z₃, rfl, by rw [← hsel z₃ d₃]; exact h₃⟩
  have e : posOf (fun x => op (z₁ x) (z₂ x) (z₃ x)) = pos := by
    apply posCode_injective hq w
    funext j
    rw [hpos z₁ z₂ z₃ d₁ d₂ d₃ j]
    exact congrFun hpos' j
  rw [hsel _ dz, e]
  exact hc

end RowVisit

end Outputs

end SymPlGH.Evaluation.Odd.Record
