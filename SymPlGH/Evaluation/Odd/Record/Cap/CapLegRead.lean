module

public import SymPlGH.Evaluation.Odd.Record.MaskedRoot

/-!
# Records of a closed expression read on the legs of another

Lemma 15.23 (identified variables of the copies are joined at the exterior; the mirror
half reads the inverse twists), Lemma 15.19. Let every label position of a closed expression `D`
copy a position of a closed expression `e` read on a tuple of legs (of the same kind, the slot permutation possibly
inverted), copy a free position of `D` (of the same kind, inverted where marked), or be free. The sum over the legs of
the free positions of the masked record of `D` (`maskedLegRecordF`), each copied leg read on the tuple and each
identified position at the legs of its free position, is the sum of the values over the labels whose copied codes are
read on the tuple and whose identified codes agree (`sum_maskedLegRecordF_alias`). For the records of `D` this is a
doubled record on the legs of `e` (`doubledRecordB_of_srcA`); without identified positions it is the masked record of
`D`, each copied leg read at the leg of `e`, the free legs summed (`doubledRecordB_of_src`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) {laws : R.Laws}
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

/-- A code, inverted when the flag is set. -/
def maskCode (b : Bool) (c : Fin d) : Fin d := if b = true then Expr.invCodeG code c else c

variable {R} in
/-- Masking a code twice gives it back. -/
theorem maskCode_maskCode (b : Bool) (c : Fin d) : R.maskCode code b (R.maskCode code b c) = c := by
  cases b <;> simp [maskCode, Expr.invCodeG_invCodeG]

open Classical in
/-- **A block record of a record on tuples as a sum over labels.** -/
theorem blockRecord_tupleRecord_eq_sum {K : Type} [AddCommMonoid K] (D : Expr R.signature [] [])
    (r : Expr.Labels R.Perms R.readerCount D → K) (u : Fin (R.legArity laws CL D) → Fin q) :
    blockRecord (CL.termWidth D) (CL.termBlocks code D) (Expr.tupleRecord code r) u =
      ∑ ℓ, if Decodes (CL.termWidth D) (CL.termBlocks code D) (Expr.codeTuple code hr D ℓ) u then r ℓ else 0 := by
  classical
  by_cases h : ∃ z, Decodes (CL.termWidth D) (CL.termBlocks code D) z u
  · unfold blockRecord
    rw [dite_eq_left_of_eq_true (eq_true h), Expr.tupleRecord_eq_sum code hr, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hiff : Expr.codeTuple code hr D ℓ = Classical.choose h ↔
        Decodes (CL.termWidth D) (CL.termBlocks code D) (Expr.codeTuple code hr D ℓ) u := by
      constructor
      · intro e; rw [e]; exact Classical.choose_spec h
      · intro hd; exact Decodes.unique (CL.termBlocks_injective code D) hd (Classical.choose_spec h)
    simp only [hiff]
  · unfold blockRecord
    rw [dite_eq_right_of_eq_false (eq_false h)]
    symm
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    have hn : ¬ Decodes (CL.termWidth D) (CL.termBlocks code D) (Expr.codeTuple code hr D ℓ) u :=
      fun hd => h ⟨_, hd⟩
    simp [hn]

omit hr in
/-- The atom block is invariant under casting the kind. -/
theorem atomBlock_kind_cast {κ κ' : Fin (R.letters + 1)} (h : κ = κ') (c : Fin d) :
    CL.atomBlock code (Expr.kindShape κ) c =
      (CL.atomBlock code (Expr.kindShape κ') c).map fun x => x ∘ Fin.cast (by rw [h]) := by
  subst h
  cases CL.atomBlock code (Expr.kindShape κ) c <;> rfl

omit hr in
/-- A block of a position is the block of a position of the same kind, read through the equality of the widths. -/
theorem termBlocks_cast_iff {E E' : Expr R.signature [] []} {i : Fin (Expr.arity E)} {p : Fin (Expr.arity E')}
    (hk : Expr.kindAt E i = Expr.kindAt E' p) (hw : CL.termWidth E i = CL.termWidth E' p) (c : Fin d)
    (y : Fin (CL.termWidth E' p) → Fin q) :
    CL.termBlocks code E i c = some (y ∘ Fin.cast hw) ↔ CL.termBlocks code E' p c = some y := by
  have hc := R.atomBlock_kind_cast code CL hk c
  have e1 : CL.termBlocks code E i c = CL.atomBlock code (Expr.kindShape (Expr.kindAt E i)) c := rfl
  have e2 : CL.termBlocks code E' p c = CL.atomBlock code (Expr.kindShape (Expr.kindAt E' p)) c := rfl
  rw [e1, e2, hc]
  constructor
  · intro h1
    cases h2 : CL.atomBlock code (Expr.kindShape (Expr.kindAt E' p)) c with
    | none => rw [h2] at h1; cases h1
    | some z =>
      rw [h2] at h1
      simp only [Option.map_some] at h1
      have h3 := Option.some.inj h1
      congr 1
      funext k
      have := congrFun h3 (Fin.cast hw.symm k)
      simp only [Function.comp_apply] at this
      convert this using 2 <;> exact Fin.ext rfl
  · intro h1
    rw [h1]
    rfl

open Classical in
/-- **The masked record on legs of a function of the labels** of a closed expression. -/
def maskedLegRecordF (D : Expr R.signature [] []) (F : Expr.Labels R.Perms R.readerCount D → L.K)
    (mask : Fin (Expr.arity D) → Bool) : (Fin (R.legArity laws CL D) → Fin q) → L.K :=
  blockRecord (CL.termWidth D) (CL.termBlocks code D)
    (fun z => Expr.tupleRecord code F (fun i => if mask i then R.invCode code (z i) else z i))

include hr in
/-- The masked leg record of a closed expression is the block record of the tuple record of `F`
    taken at the inverse masked labels. -/
theorem maskedLegRecordF_eq (D : Expr R.signature [] []) (F : Expr.Labels R.Perms R.readerCount D → L.K)
    (mask : Fin (Expr.arity D) → Bool)
    (hmask : ∀ i, mask i = true → Expr.kindShape (Expr.kindAt D i) = LabShape.perm) :
    R.maskedLegRecordF code CL D F mask = blockRecord (CL.termWidth D) (CL.termBlocks code D)
      (Expr.tupleRecord code fun ℓ => F (Expr.invAt D (Expr.maskNat mask) ℓ)) := by
  have hk : ∀ i, mask i = true → Expr.kindAt D i = 0 := by
    intro i hi
    have h := hmask i hi
    revert h
    refine Fin.cases (motive := fun κ => Expr.kindShape κ = LabShape.perm → κ = 0) (fun _ => rfl)
      (fun a h => ?_) (Expr.kindAt D i)
    simp at h
  unfold maskedLegRecordF
  congr 1
  funext z
  simp only [invCode_eq_invCodeG]
  exact Expr.tupleRecord_masked code hr D mask hk _ z

section ReadAlias

variable (e D : Expr R.signature [] []) {N : ℕ}
  (legOf : Bool → (Σ p : Fin (Expr.arity e), Fin (CL.termWidth e p)) → Fin N)
  (src : Fin (Expr.arity D) → Option ((Bool × Fin (Expr.arity e)) × Bool))
  (ali : Fin (Expr.arity D) → Option (Fin (Expr.arity D) × Bool))
  (hkind : ∀ i hb p b, src i = some ((hb, p), b) → Expr.kindAt D i = Expr.kindAt e p)
  (hakind : ∀ i r b, ali i = some (r, b) → Expr.kindAt D i = Expr.kindAt D r)
  (hown : ∀ i r b, ali i = some (r, b) → src i = none ∧ src r = none ∧ ali r = none)

omit hr in
include hkind in
/-- A coupon with a source has the width of its source. -/
theorem termWidth_src2 {i : Fin (Expr.arity D)} {hb : Bool} {p : Fin (Expr.arity e)} {b : Bool}
    (h : src i = some ((hb, p), b)) : CL.termWidth D i = CL.termWidth e p := by
  simp only [RecordCodeLegs.termWidth, RecordCodeLegs.termKind, RecordCodeLegs.termIdx, hkind i hb p b h]

omit hr in
include hakind in
/-- A coupon with an alias has the width of its alias. -/
theorem termWidth_ali {i r : Fin (Expr.arity D)} {b : Bool} (h : ali i = some (r, b)) :
    CL.termWidth D i = CL.termWidth D r := by
  simp only [RecordCodeLegs.termWidth, RecordCodeLegs.termKind, RecordCodeLegs.termIdx, hakind i r b h]

/-- The legs of the free positions of `D` that copy nothing. -/
abbrev OwnLeg : Type :=
  {x : Σ i : Fin (Expr.arity D), Fin (CL.termWidth D i) // src x.1 = none ∧ ali x.1 = none}

/-- **The legs of `D` read on the tuple and the free legs** (blocks): a copied leg at its leg of the tuple, an
identified leg at the leg of its free position, a free leg at its place among the free legs. -/
def srcLegsAS (x : Σ i : Fin (Expr.arity D), Fin (CL.termWidth D i)) :
    Fin N ⊕ Fin (Fintype.card (OwnLeg R CL e D src ali)) :=
  match h : src x.1 with
  | some ((hb, p), _) => Sum.inl (legOf hb ⟨p, Fin.cast (termWidth_src2 R CL e D src hkind h) x.2⟩)
  | none =>
    match h' : ali x.1 with
    | some (r, _) => Sum.inr (Fintype.equivFin _ ⟨⟨r, Fin.cast (termWidth_ali R CL D ali hakind h') x.2⟩,
        (hown _ _ _ h').2⟩)
    | none => Sum.inr (Fintype.equivFin _ ⟨x, h, h'⟩)

/-- **The legs of `D` read on the tuple and the free legs.** -/
def srcLegsA (ι : Fin (R.legArity laws CL D)) : Fin N ⊕ Fin (Fintype.card (OwnLeg R CL e D src ali)) :=
  srcLegsAS R CL e D legOf src ali hkind hakind hown (finSigmaFinEquiv.symm ι)

omit hr in
/-- The legs of a coupon with a source are those of its source. -/
theorem srcLegsA_copy {i : Fin (Expr.arity D)} {hb : Bool} {p : Fin (Expr.arity e)} {b : Bool}
    (h : src i = some ((hb, p), b)) (k : Fin (CL.termWidth D i)) :
    srcLegsA R CL e D legOf src ali hkind hakind hown (finSigmaFinEquiv ⟨i, k⟩) =
      Sum.inl (legOf hb ⟨p, Fin.cast (termWidth_src2 R CL e D src hkind h) k⟩) := by
  unfold srcLegsA
  rw [Equiv.symm_apply_apply]
  unfold srcLegsAS
  split
  · rename_i hb' p' b' hpb
    rw [h] at hpb
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Option.some.inj hpb) |>.imp (fun h => Prod.mk.inj h) id
    rfl
  · rename_i hn
    rw [h] at hn
    cases hn

omit hr in
/-- The legs of a coupon with an alias are those of its alias. -/
theorem srcLegsA_alias {i r : Fin (Expr.arity D)} {b : Bool} (h : ali i = some (r, b))
    (k : Fin (CL.termWidth D i)) :
    srcLegsA R CL e D legOf src ali hkind hakind hown (finSigmaFinEquiv ⟨i, k⟩) =
      Sum.inr (Fintype.equivFin _ ⟨⟨r, Fin.cast (termWidth_ali R CL D ali hakind h) k⟩, (hown i r b h).2⟩) := by
  have hs := (hown i r b h).1
  unfold srcLegsA
  rw [Equiv.symm_apply_apply]
  unfold srcLegsAS
  split
  · rename_i hb' p' b' hpb
    rw [hs] at hpb
    cases hpb
  · split
    · rename_i r' b' hrb
      rw [h] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rfl
    · rename_i hn
      rw [h] at hn
      cases hn

omit hr in
/-- The legs of a coupon without source or alias are its own legs. -/
theorem srcLegsA_own {i : Fin (Expr.arity D)} (h : src i = none) (h' : ali i = none) (k : Fin (CL.termWidth D i)) :
    srcLegsA R CL e D legOf src ali hkind hakind hown (finSigmaFinEquiv ⟨i, k⟩) =
      Sum.inr (Fintype.equivFin _ ⟨⟨i, k⟩, h, h'⟩) := by
  unfold srcLegsA
  rw [Equiv.symm_apply_apply]
  unfold srcLegsAS
  split
  · rename_i hb' p' b' hpb
    rw [h] at hpb
    cases hpb
  · split
    · rename_i r' b' hrb
      rw [h'] at hrb
      cases hrb
    · rfl

/-- The masks of the copied and identified positions. -/
def maskA (i : Fin (Expr.arity D)) : Bool :=
  match src i with
  | some (_, b) => b
  | none =>
    match ali i with
    | some (_, b) => b
    | none => false

/-- The masked positions are slot permutations. -/
theorem maskA_kind (hperm : ∀ i hb p, src i = some ((hb, p), true) → Expr.kindAt D i = 0)
    (hpermA : ∀ i r, ali i = some (r, true) → Expr.kindAt D i = 0) (i : Fin (Expr.arity D))
    (hi : R.maskA e D src ali i = true) : Expr.kindAt D i = 0 := by
  cases hs : src i with
  | some x =>
    obtain ⟨⟨hb, p⟩, b⟩ := x
    have hb' : b = true := by simpa [maskA, hs] using hi
    subst hb'
    exact hperm i hb p hs
  | none =>
    cases ha : ali i with
    | some y =>
      obtain ⟨r, b⟩ := y
      have hb' : b = true := by simpa [maskA, hs, ha] using hi
      subst hb'
      exact hpermA i r ha
    | none => simp [maskA, hs, ha] at hi

open Classical in
include hkind hakind hown in
/-- **The masked record of `D` summed over the free legs**, the copied legs read on a tuple and the identified legs at
the legs of their free positions, is the sum of the values over the labels whose copied codes are read on the tuple
and whose identified codes agree. -/
theorem sum_maskedLegRecordF_alias (hperm : ∀ i hb p, src i = some ((hb, p), true) → Expr.kindAt D i = 0)
    (hpermA : ∀ i r, ali i = some (r, true) → Expr.kindAt D i = 0)
    (F : Expr.Labels R.Perms R.readerCount D → L.K) (t : Fin N → Fin q) :
    ∑ w : Fin (Fintype.card (OwnLeg R CL e D src ali)) → Fin q,
      R.maskedLegRecordF code CL D F (R.maskA e D src ali)
        (fun ι => Sum.elim t w (srcLegsA R CL e D legOf src ali hkind hakind hown ι)) =
      ∑ ℓD : Expr.Labels R.Perms R.readerCount D,
        if (∀ i hb p b, src i = some ((hb, p), b) → CL.termBlocks code e p
              (R.maskCode code b (Expr.codeTuple code hr D ℓD i)) = some (fun k => t (legOf hb ⟨p, k⟩))) ∧
            (∀ i r b, ali i = some (r, b) →
              Expr.codeTuple code hr D ℓD i = R.maskCode code b (Expr.codeTuple code hr D ℓD r))
        then F ℓD else 0 := by
  have hmask0 : ∀ i, R.maskA e D src ali i = true → Expr.kindAt D i = 0 := R.maskA_kind e D src ali hperm hpermA
  have hmask : ∀ i, R.maskA e D src ali i = true → Expr.kindShape (Expr.kindAt D i) = LabShape.perm :=
    fun i hi => by rw [hmask0 i hi]; rfl
  have hmaskS : ∀ i hb p b, src i = some ((hb, p), b) → R.maskA e D src ali i = b := fun i hb p b h => by
    simp only [maskA, h]
  have hmaskA : ∀ i r b, ali i = some (r, b) → R.maskA e D src ali i = b := fun i r b h => by
    simp only [maskA, (hown i r b h).1, h]
  have hmaskO : ∀ i, src i = none → ali i = none → R.maskA e D src ali i = false := fun i h h' => by
    simp only [maskA, h, h']
  have mf : ∀ c : Fin d, R.maskCode code false c = c := fun c => rfl
  simp only [R.maskedLegRecordF_eq code hr CL D F _ hmask, blockRecord_tupleRecord_eq_sum R code hr CL D]
  rw [Finset.sum_comm]
  let inv : Expr.Labels R.Perms R.readerCount D ≃ Expr.Labels R.Perms R.readerCount D :=
    ⟨Expr.invAt D (Expr.maskNat (R.maskA e D src ali)), Expr.invAt D (Expr.maskNat (R.maskA e D src ali)),
      Expr.invAt_invAt D _, Expr.invAt_invAt D _⟩
  rw [← Equiv.sum_comp inv]
  refine Finset.sum_congr rfl fun ℓ' _ => ?_
  change ∑ w, (if Decodes _ _ (Expr.codeTuple code hr D (Expr.invAt D _ ℓ')) _ then
    F (Expr.invAt D _ (Expr.invAt D _ ℓ')) else 0) = _
  rw [Expr.invAt_invAt]
  set ℓ := Expr.invAt D (Expr.maskNat (R.maskA e D src ali)) ℓ' with hℓ
  have hcodeM : ∀ i, Expr.codeTuple code hr D ℓ i =
      R.maskCode code (R.maskA e D src ali i) (Expr.codeTuple code hr D ℓ' i) := by
    intro i
    rw [hℓ, Expr.codeTuple_invAt code hr D _ hmask0]
    simp only [maskCode]
  let β : OwnLeg R CL e D src ali → Fin q := fun x =>
    (CL.termBlocks code D x.1.1 (Expr.codeTuple code hr D ℓ x.1.1)).get
      (CL.termBlocks_isSome code hr D ℓ x.1.1) x.1.2
  let w₀ : Fin (Fintype.card (OwnLeg R CL e D src ali)) → Fin q := fun j => β ((Fintype.equivFin _).symm j)
  have key : ∀ w, Decodes (CL.termWidth D) (CL.termBlocks code D) (Expr.codeTuple code hr D ℓ)
      (fun ι => Sum.elim t w (srcLegsA R CL e D legOf src ali hkind hakind hown ι)) ↔
      ((∀ i hb p b, src i = some ((hb, p), b) → CL.termBlocks code e p
          (R.maskCode code b (Expr.codeTuple code hr D ℓ' i)) = some (fun k => t (legOf hb ⟨p, k⟩))) ∧
        (∀ i r b, ali i = some (r, b) →
          Expr.codeTuple code hr D ℓ' i = R.maskCode code b (Expr.codeTuple code hr D ℓ' r))) ∧ w = w₀ := by
    intro w
    have hblk : ∀ i, blocksOf (CL.termWidth D)
        (fun ι => Sum.elim t w (srcLegsA R CL e D legOf src ali hkind hakind hown ι)) i =
        fun k => Sum.elim t w (srcLegsA R CL e D legOf src ali hkind hakind hown (finSigmaFinEquiv ⟨i, k⟩)) :=
      fun i => rfl
    have eown : ∀ (w' : Fin (Fintype.card (OwnLeg R CL e D src ali)) → Fin q) {i : Fin (Expr.arity D)}
        (h : src i = none) (h' : ali i = none),
        (fun k => Sum.elim t w' (srcLegsA R CL e D legOf src ali hkind hakind hown (finSigmaFinEquiv ⟨i, k⟩))) =
          fun k => w' (Fintype.equivFin _ ⟨⟨i, k⟩, h, h'⟩) := by
      intro w' i h h'
      funext k
      rw [srcLegsA_own R CL e D legOf src ali hkind hakind hown h h' k]
      rfl
    constructor
    · intro hd
      refine ⟨⟨fun i hb p b h => ?_, fun i r b h => ?_⟩, ?_⟩
      · have h1 := hd i
        rw [hblk i] at h1
        have e1 : (fun k => Sum.elim t w (srcLegsA R CL e D legOf src ali hkind hakind hown
            (finSigmaFinEquiv ⟨i, k⟩))) =
            (fun k => t (legOf hb ⟨p, k⟩)) ∘ Fin.cast (termWidth_src2 R CL e D src hkind h) := by
          funext k
          rw [srcLegsA_copy R CL e D legOf src ali hkind hakind hown h k]
          rfl
        rw [e1, termBlocks_cast_iff R code CL (hkind i hb p b h), hcodeM i, hmaskS i hb p b h] at h1
        exact h1
      · obtain ⟨hsi, hsr, har⟩ := hown i r b h
        have h1 := hd i
        have h2 := hd r
        rw [hblk i] at h1
        rw [hblk r, eown w hsr har] at h2
        have e1 : (fun k => Sum.elim t w (srcLegsA R CL e D legOf src ali hkind hakind hown
            (finSigmaFinEquiv ⟨i, k⟩))) =
            (fun k => w (Fintype.equivFin _ ⟨⟨r, k⟩, hsr, har⟩)) ∘ Fin.cast (termWidth_ali R CL D ali hakind h) := by
          funext k
          rw [srcLegsA_alias R CL e D legOf src ali hkind hakind hown h k]
          rfl
        rw [e1, termBlocks_cast_iff R code CL (hakind i r b h)] at h1
        have h3 := CL.termBlocks_injective code D r _ _ _ h1 h2
        rw [hcodeM i, hcodeM r, hmaskA i r b h, hmaskO r hsr har, mf] at h3
        rw [← h3, maskCode_maskCode]
      · funext j
        obtain ⟨⟨⟨i, k⟩, hn, hn'⟩, rfl⟩ := (Fintype.equivFin (OwnLeg R CL e D src ali)).surjective j
        show _ = β ((Fintype.equivFin _).symm ((Fintype.equivFin _) ⟨⟨i, k⟩, hn, hn'⟩))
        rw [Equiv.symm_apply_apply]
        have h1 := hd i
        rw [hblk i, eown w hn hn'] at h1
        have e2 := congrFun (Option.get_of_eq_some (CL.termBlocks_isSome code hr D ℓ i) h1) k
        show _ = (CL.termBlocks code D i (Expr.codeTuple code hr D ℓ i)).get _ k
        rw [e2]
    · rintro ⟨⟨hcp, hal⟩, rfl⟩ i
      rw [hblk i]
      cases hs : src i with
      | some x =>
        obtain ⟨⟨hb, p⟩, b⟩ := x
        have e1 : (fun k => Sum.elim t w₀ (srcLegsA R CL e D legOf src ali hkind hakind hown
            (finSigmaFinEquiv ⟨i, k⟩))) =
            (fun k => t (legOf hb ⟨p, k⟩)) ∘ Fin.cast (termWidth_src2 R CL e D src hkind hs) := by
          funext k
          rw [srcLegsA_copy R CL e D legOf src ali hkind hakind hown hs k]
          rfl
        rw [e1, termBlocks_cast_iff R code CL (hkind i hb p b hs), hcodeM i, hmaskS i hb p b hs]
        exact hcp i hb p b hs
      | none =>
        cases ha : ali i with
        | some y =>
          obtain ⟨r, b⟩ := y
          obtain ⟨-, hsr, har⟩ := hown i r b ha
          have e1 : (fun k => Sum.elim t w₀ (srcLegsA R CL e D legOf src ali hkind hakind hown
              (finSigmaFinEquiv ⟨i, k⟩))) =
              ((CL.termBlocks code D r (Expr.codeTuple code hr D ℓ r)).get (CL.termBlocks_isSome code hr D ℓ r)) ∘
                Fin.cast (termWidth_ali R CL D ali hakind ha) := by
            funext k
            rw [srcLegsA_alias R CL e D legOf src ali hkind hakind hown ha k]
            show β ((Fintype.equivFin _).symm ((Fintype.equivFin _) ⟨⟨r, _⟩, _⟩)) = _
            rw [Equiv.symm_apply_apply]
            rfl
          rw [e1, termBlocks_cast_iff R code CL (hakind i r b ha)]
          have hci : Expr.codeTuple code hr D ℓ i = Expr.codeTuple code hr D ℓ r := by
            rw [hcodeM i, hcodeM r, hmaskA i r b ha, hmaskO r hsr har, mf, hal i r b ha, maskCode_maskCode]
          rw [hci]
          exact (Option.some_get _).symm
        | none =>
          rw [eown w₀ hs ha]
          have e1 : (fun k => w₀ (Fintype.equivFin _ ⟨⟨i, k⟩, hs, ha⟩)) =
              (CL.termBlocks code D i (Expr.codeTuple code hr D ℓ i)).get (CL.termBlocks_isSome code hr D ℓ i) := by
            funext k
            show β ((Fintype.equivFin _).symm ((Fintype.equivFin _) ⟨⟨i, k⟩, hs, ha⟩)) = _
            rw [Equiv.symm_apply_apply]
          rw [e1]
          exact (Option.some_get _).symm
  simp only [key]
  by_cases hcond : (∀ i hb p b, src i = some ((hb, p), b) → CL.termBlocks code e p
      (R.maskCode code b (Expr.codeTuple code hr D ℓ' i)) = some (fun k => t (legOf hb ⟨p, k⟩))) ∧
      (∀ i r b, ali i = some (r, b) →
        Expr.codeTuple code hr D ℓ' i = R.maskCode code b (Expr.codeTuple code hr D ℓ' r))
  · have h1 : ∀ w, (((∀ i hb p b, src i = some ((hb, p), b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr D ℓ' i)) = some (fun k => t (legOf hb ⟨p, k⟩))) ∧
        (∀ i r b, ali i = some (r, b) →
          Expr.codeTuple code hr D ℓ' i = R.maskCode code b (Expr.codeTuple code hr D ℓ' r))) ∧ w = w₀) ↔
        w = w₀ := fun w => and_iff_right hcond
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (ite_eq_left_iff.mpr fun h => absurd hcond h).symm
  · have h1 : ∀ w, ¬ (((∀ i hb p b, src i = some ((hb, p), b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr D ℓ' i)) = some (fun k => t (legOf hb ⟨p, k⟩))) ∧
        (∀ i r b, ali i = some (r, b) →
          Expr.codeTuple code hr D ℓ' i = R.maskCode code b (Expr.codeTuple code hr D ℓ' r))) ∧ w = w₀) :=
      fun w h => hcond h.1
    simp only [h1, ↓reduceIte, Finset.sum_const_zero]
    exact (ite_eq_right_iff.mpr fun h => absurd h hcond).symm

end ReadAlias

section Read

variable (e D : Expr R.signature [] [])
  (src : Fin (Expr.arity D) → Option (Fin (Expr.arity e) × Bool))
  (ali : Fin (Expr.arity D) → Option (Fin (Expr.arity D) × Bool))
  (hkind : ∀ i p b, src i = some (p, b) → Expr.kindAt D i = Expr.kindAt e p)
  (hakind : ∀ i r b, ali i = some (r, b) → Expr.kindAt D i = Expr.kindAt D r)
  (hown : ∀ i r b, ali i = some (r, b) → src i = none ∧ src r = none ∧ ali r = none)

/-- The sources on the legs of `e`, as sources on the first half. -/
def srcH : Fin (Expr.arity D) → Option ((Bool × Fin (Expr.arity e)) × Bool) :=
  fun i => (src i).map fun x => ((false, x.1), x.2)

/-- The combined source of a coupon is `some ((hb, p), b)` iff its source is `some (p, b)` and `hb
    = false`. -/
theorem srcH_eq_some {i : Fin (Expr.arity D)} {hb : Bool} {p : Fin (Expr.arity e)} {b : Bool} :
    R.srcH e D src i = some ((hb, p), b) ↔ src i = some (p, b) ∧ hb = false := by
  unfold srcH
  cases src i with
  | none => simp
  | some x =>
    obtain ⟨p', b'⟩ := x
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    tauto

/-- The combined source of a coupon is `none` iff its source is. -/
theorem srcH_eq_none {i : Fin (Expr.arity D)} : R.srcH e D src i = none ↔ src i = none := by
  simp [srcH]

open Classical in
include hkind hakind hown in
/-- **Records of `D` with copied codes read on the legs of `e` and identified codes agreeing form a doubled record
on the legs.** -/
theorem doubledRecordB_of_srcA (hperm : ∀ i p, src i = some (p, true) → Expr.kindAt D i = 0)
    (hpermA : ∀ i r, ali i = some (r, true) → Expr.kindAt D i = 0) (c : L.K) (hc : c ≠ 0) :
    R.DoubledRecordB laws code CL (fun t : Fin (R.legArity laws CL e) → Fin q => L.complexEmbedding (c *
      ∑ ℓD : Expr.Labels R.Perms R.readerCount D,
        if (∀ i p b, src i = some (p, b) → CL.termBlocks code e p
              (R.maskCode code b (Expr.codeTuple code hr D ℓD i)) = some (blocksOf (CL.termWidth e) t p)) ∧
            (∀ i r b, ali i = some (r, b) →
              Expr.codeTuple code hr D ℓD i = R.maskCode code b (Expr.codeTuple code hr D ℓD r))
        then R.recordOf laws D ℓD else 0)) := by
  have hkindH : ∀ i hb p b, R.srcH e D src i = some ((hb, p), b) → Expr.kindAt D i = Expr.kindAt e p :=
    fun i hb p b h => hkind i p b ((R.srcH_eq_some e D src).mp h).1
  have hownH : ∀ i r b, ali i = some (r, b) → R.srcH e D src i = none ∧ R.srcH e D src r = none ∧ ali r = none :=
    fun i r b h => ⟨(R.srcH_eq_none e D src).mpr (hown i r b h).1, (R.srcH_eq_none e D src).mpr (hown i r b h).2.1,
      (hown i r b h).2.2⟩
  have hpermH : ∀ i hb p, R.srcH e D src i = some ((hb, p), true) → Expr.kindAt D i = 0 :=
    fun i hb p h => hperm i p ((R.srcH_eq_some e D src).mp h).1
  have hmask : ∀ i, R.maskA e D (R.srcH e D src) ali i = true →
      Expr.kindShape (Expr.kindAt D i) = LabShape.perm := fun i hi => by
    rw [R.maskA_kind e D (R.srcH e D src) ali hpermH hpermA i hi]
    rfl
  refine ⟨D, R.maskA e D (R.srcH e D src) ali, hmask, _,
    srcLegsA R CL e D (fun _ x => finSigmaFinEquiv x) (R.srcH e D src) ali hkindH hakind hownH, c, hc, fun t => ?_⟩
  congr 2
  change ∑ w, R.maskedLegRecordF code CL D (R.recordOf laws D) (R.maskA e D (R.srcH e D src) ali) _ = _
  rw [R.sum_maskedLegRecordF_alias code hr CL e D (fun _ x => finSigmaFinEquiv x) (R.srcH e D src) ali hkindH hakind
    hownH hpermH hpermA]
  refine Finset.sum_congr rfl fun ℓD _ => ?_
  have hiff : (∀ i hb p b, R.srcH e D src i = some ((hb, p), b) → CL.termBlocks code e p
      (R.maskCode code b (Expr.codeTuple code hr D ℓD i)) = some (fun k => t (finSigmaFinEquiv ⟨p, k⟩))) ↔
      (∀ i p b, src i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr D ℓD i)) = some (blocksOf (CL.termWidth e) t p)) := by
    constructor
    · intro h i p b hs
      exact h i false p b ((R.srcH_eq_some e D src).mpr ⟨hs, rfl⟩)
    · intro h i hb p b hs
      exact h i p b ((R.srcH_eq_some e D src).mp hs).1
  simp only [hiff]

open Classical in
include hkind in
/-- **Records of `D` with copied codes read on the legs of `e` form a doubled record on legs**: the case of
`doubledRecordB_of_srcA` without identified positions. -/
theorem doubledRecordB_of_src (hperm : ∀ i p, src i = some (p, true) → Expr.kindAt D i = 0) (c : L.K)
    (hc : c ≠ 0) :
    R.DoubledRecordB laws code CL (fun t : Fin (R.legArity laws CL e) → Fin q => L.complexEmbedding (c *
      ∑ ℓD : Expr.Labels R.Perms R.readerCount D,
        if (∀ i p b, src i = some (p, b) → CL.termBlocks code e p (R.maskCode code b (Expr.codeTuple code hr D ℓD i)) =
            some (blocksOf (CL.termWidth e) t p)) then R.recordOf laws D ℓD else 0)) := by
  have h := R.doubledRecordB_of_srcA code hr CL e D src (fun _ => none) hkind (fun _ _ _ h => by cases h)
    (fun _ _ _ h => by cases h) hperm (fun _ _ h => by cases h) c hc
  simpa using h

end Read

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
