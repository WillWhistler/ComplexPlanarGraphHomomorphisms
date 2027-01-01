module

public import SymPlGH.Evaluation.Odd.Record.ReaderPrincipal
public import SymPlGH.Even.Direct.Typed.TypedWordTabs
public import SymPlGH.Even.Direct.TwistZstar
public import SymPlGH.Evaluation.Odd.Record.TwistSortFrame

/-!
# The preservation of the word tables of the typed program

Lemma 14.36 (in its proof, a relabelled table is the pullback of a native support and is
preserved; the position maps at a well-typed cache key intertwine the operations (Lemma 13.28), so
the pullback is preserved), every element of the subgroup generated on the disjoint union by
the permitted lists intertwining the operations (Lemma 13.28).

On the frame of all sorts the lists of the pairs are multiplicative (`univList_mul`), and four lists commuting with the
operation carry three global slots of one sort combining into a fourth to the combination of their images
(`globalSlot_commutes`). The commuting quadruples form a subgroup, so the lists of a key times the values of the
decorations of a letter commute when those of the key and of the values of the group words do
(`commutes_mul_decorations`).

At a key satisfying the condition the selected letter of the port is the image of its start slot under the list of
the key times its decorations (`selOf_typesPort_pair`), so the codes of the positions combine when the start slots do
(`typedTab_hpos`). Hence:

* `typedTab_preserved`: **the word tables of the typed program are preserved** at the keys satisfying the condition,
  the hypothesis of `tabDefs_closed`;
* `labelCongruence_tabLab_letter`, `labelCongruence_tabLab_deco`: the readings of the start slots (combining, or
  constant on the domain) and of the values of the decorations are label congruences (`pairList_injective`: the list
  of a pair determines the pair among those of one twist).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The lists on the frame of all sorts -/

section Frame

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} (hq : R.slotWidth ≤ q)

/-- The list of a permutation of the global slots on the frame of all sorts. -/
abbrev univList (P : Equiv.Perm (Σ s, Fin (R.slots s))) : Equiv.Perm (R.sortFrame hq Finset.univ).Slot :=
  R.sortFrameList hq Finset.univ P fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)

/-- The list of all values of a product is the product of the lists. -/
theorem univList_mul (P Q : Equiv.Perm (Σ s, Fin (R.slots s))) :
    univList hq (P * Q) = univList hq P * univList hq Q := by
  apply Equiv.ext
  intro x
  apply R.sortFrameSlot_injective hq Finset.univ
  rw [Equiv.Perm.mul_apply, R.sortFrameSlot_sortFrameList, R.sortFrameSlot_sortFrameList,
    R.sortFrameSlot_sortFrameList, Equiv.Perm.mul_apply]

variable {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (R.sortFrame hq Finset.univ) op)

/-- **Four commuting lists carry three global slots of one sort combining into a fourth** to the combination of their
images (Lemma 13.28 and Section 12). -/
theorem globalSlot_commutes {P₁ P₂ P₃ P₄ : Equiv.Perm (Σ s, Fin (R.slots s))}
    (hc : hop.Commutes (univList hq P₁, univList hq P₂, univList hq P₃, univList hq P₄))
    {y₁ y₂ y₃ y : Σ s, Fin (R.slots s)} (e₁ : y₁.1 = y.1) (e₂ : y₂.1 = y.1) (e₃ : y₃.1 = y.1)
    (hy : Fin.castLE hq (R.globalSlot y) =
      op (Fin.castLE hq (R.globalSlot y₁)) (Fin.castLE hq (R.globalSlot y₂)) (Fin.castLE hq (R.globalSlot y₃))) :
    Fin.castLE hq (R.globalSlot (P₄ y)) =
      op (Fin.castLE hq (R.globalSlot (P₁ y₁))) (Fin.castLE hq (R.globalSlot (P₂ y₂)))
        (Fin.castLE hq (R.globalSlot (P₃ y₃))) := by
  obtain ⟨-, -, -, -, -, hl⟩ := hc
  let fs : (Σ s, Fin (R.slots s)) → (R.sortFrame hq Finset.univ).Slot :=
    fun y => (R.sortFrameSlotEquiv hq Finset.univ).symm ⟨y, Finset.mem_univ _⟩
  have hfs : ∀ y, R.sortFrameSlot hq Finset.univ (fs y) = y := fun y => R.sortFrameSlot_symm hq Finset.univ y _
  have hcode : ∀ y y' : Σ s, Fin (R.slots s), y.1 = y'.1 → (fs y).1 = (fs y').1 := by
    rintro ⟨s, i⟩ ⟨s', i'⟩ h
    simp only at h
    subst h
    rfl
  have key := hl (fs y₁) (fs y₂) (fs y₃) (fs y) (hcode _ _ e₁) (hcode _ _ e₂) (hcode _ _ e₃)
    (by rw [R.sortFrame_label, R.sortFrame_label, R.sortFrame_label, R.sortFrame_label, hfs, hfs, hfs, hfs]; exact hy)
  rw [R.sortFrame_label, R.sortFrame_label, R.sortFrame_label, R.sortFrame_label, R.sortFrameSlot_sortFrameList,
    R.sortFrameSlot_sortFrameList, R.sortFrameSlot_sortFrameList, R.sortFrameSlot_sortFrameList, hfs, hfs, hfs,
    hfs] at key
  exact key

/-- The commuting quadruples are closed under products. -/
theorem commutes_mul (hinj : Function.Injective (R.sortFrame hq Finset.univ).label)
    {a b : Equiv.Perm (R.sortFrame hq Finset.univ).Slot × Equiv.Perm (R.sortFrame hq Finset.univ).Slot ×
      Equiv.Perm (R.sortFrame hq Finset.univ).Slot × Equiv.Perm (R.sortFrame hq Finset.univ).Slot}
    (ha : hop.Commutes a) (hb : hop.Commutes b) : hop.Commutes (a * b) :=
  (hop.commuting hinj).mul_mem ha hb

end Frame

/-! ## The lists of a key times the decorations of a letter -/

section Decorations

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ) {q : ℕ}
  (hq : RT.slotWidth ≤ q) {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)

/-- The list of a pair on the frame of all sorts. -/
abbrev pairList (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) : Equiv.Perm (RT.sortFrame hq Finset.univ).Slot :=
  univList hq (listHom hτ.act hτ.mul x)

include hinj in
/-- **The lists of four members times the values of a list of decorations commute** when those of the members and of
the values do (Lemma 13.28: the commuting lists form a subgroup). -/
theorem commutes_mul_decorations (v₁ v₂ v₃ v₄ : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hv : ∀ k, hop.Commutes (pairList hτ hq (v₁ k), pairList hτ hq (v₂ k), pairList hτ hq (v₃ k),
      pairList hτ hq (v₄ k))) :
    ∀ (ks : List ℕ) (x₁ x₂ x₃ x₄ : RT.Perms ⋊[actHom hτ.act hτ.mul] H),
      hop.Commutes (pairList hτ hq x₁, pairList hτ hq x₂, pairList hτ hq x₃, pairList hτ hq x₄) →
        hop.Commutes (pairList hτ hq (x₁ * (ks.map v₁).prod), pairList hτ hq (x₂ * (ks.map v₂).prod),
          pairList hτ hq (x₃ * (ks.map v₃).prod), pairList hτ hq (x₄ * (ks.map v₄).prod))
  | [], x₁, x₂, x₃, x₄, h => by simpa using h
  | k :: ks, x₁, x₂, x₃, x₄, h => by
      have h' := commutes_mul hq hop hinj h (hv k)
      have e : ∀ (x y : RT.Perms ⋊[actHom hτ.act hτ.mul] H),
          pairList hτ hq x * pairList hτ hq y = pairList hτ hq (x * y) := fun x y => by
        rw [pairList, pairList, pairList, map_mul, univList_mul]
      simp only [Prod.mk_mul_mk, e] at h'
      have h'' := commutes_mul_decorations v₁ v₂ v₃ v₄ hv ks _ _ _ _ h'
      simpa only [List.map_cons, List.prod_cons, mul_assoc] using h''

end Decorations

/-! ## The start slots combining under the operation -/

section Starts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {N q : ℕ} (hq : RT.slotWidth ≤ q)
  (op : Fin q → Fin q → Fin q → Fin q) (D : (Fin N → Fin q) → Prop) (D₀ : (Fin N → Fin q) → DecoReading R₀)
  (srt : ℕ × ℕ → RT.sorts)

/-- **The start slots combine under the operation** (Lemmas 13.28 and 14.34): at every label, read as a slot of the
sort `srt` of the label (the sort of the typed letter of its start) at a letter with as many readers as that sort has
slots, the start slot at the combination of three points
of the domain is the combination of their start slots. -/
def StartsCombine : Prop :=
  ∀ (lab : ℕ × ℕ) (a : Fin R₀.letters) (_ha : R₀.readerCount a = RT.slots (srt lab))
    (hs : ∀ z, ((D₀ z).start lab a).val < RT.slots (srt lab))
    (z₁ z₂ z₃ : Fin N → Fin q), D z₁ → D z₂ → D z₃ →
      Fin.castLE hq (RT.globalSlot ⟨srt lab, ⟨((D₀ fun x => op (z₁ x) (z₂ x) (z₃ x)).start lab a).val, hs _⟩⟩) =
        op (Fin.castLE hq (RT.globalSlot ⟨srt lab, ⟨((D₀ z₁).start lab a).val, hs _⟩⟩))
          (Fin.castLE hq (RT.globalSlot ⟨srt lab, ⟨((D₀ z₂).start lab a).val, hs _⟩⟩))
          (Fin.castLE hq (RT.globalSlot ⟨srt lab, ⟨((D₀ z₃).start lab a).val, hs _⟩⟩))

end Starts

/-! ## The positions of the letters at a typed key combine -/

section Positions

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (κ : ℕ → H)
  {N q : ℕ} (D₀ : (Fin N → Fin q) → DecoReading R₀)
  (pv : (Fin N → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D : (Fin N → Fin q) → Prop)
  (hq : RT.slotWidth ≤ q) {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)

/-- The global slot of a selected letter. -/
abbrev selGlobal (p : Σ a : Fin RT.letters, Fin (RT.readerCount a)) : Σ s, Fin (RT.slots s) := ⟨RT.letterSort p.1,
    RT.readerSlot p.1 p.2⟩

include hinj in
/-- **The positions of the letters of a typed port combine** (Lemmas 13.28 and 14.36: the position maps at a well-typed
cache key intertwine the operations): at a key typing the port, read in a fixed word of letters at positions,
when the lists of the key and of the values of the group words commute and the start slots combine, the codes of the
positions at the combination of three points of the domain are the combinations of their codes. -/
theorem typedTab_hpos [RT.PrincipalReaders] (hpos : ∀ a, 0 < readers a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (hpvr : ∀ z h, (pv z h).right = tw h)
    (hκ : ∀ i u, TypesNode T lo st tw P i u → TypesNode T lo st tw P i (κ i))
    {m : RT.Perms ⋊[actHom hτ.act hτ.mul] H}
    (hm : hop.Commutes (pairList hτ hq m, pairList hτ hq m, pairList hτ hq m, pairList hτ hq m))
    (hword : ∀ h z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → hop.Commutes (pairList hτ hq (pv z₁ h), pairList hτ hq (pv z₂ h),
      pairList hτ hq (pv z₃ h), pairList hτ hq (pv (fun x => op (z₁ x) (z₂ x) (z₃ x)) h)))
    (hstart : StartsCombine hq op D D₀ fun lab => RT.letterSort (T.lo (st lab).1 (st lab).2))
    {a i : ℕ} {b : Bool} {lp : H}
    (hport : decoWordAt (typedDecoProgram T lo tl P) a b = typedDecoPortWord T lo tl P i b lp)
    (hT : TypesPort T lo st tw P (i, b) (lp * m.right))
    (hrc : ∀ t ∈ typedDecoPortWord T lo tl P i b lp,
      R₀.readerCount (untyped (loT t.1)) = RT.slots (RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2)))
    (w : List (Fin RT.letters))
    (posOf : (Fin N → Fin q) → (j : Fin w.length) → Fin (RT.readerCount (w.get j)))
    (hsel : ∀ z, D z → selectedAt w (posOf z) =
      DecoSel.den (typedDecoProgram T lo tl P) (typedRd loT hτ P untyped hcount κ D₀ pv z) (.ref a m.left b))
    (z₁ z₂ z₃ : Fin N → Fin q) (h₁ : D z₁) (h₂ : D z₂) (h₃ : D z₃) (hD : D fun x => op (z₁ x) (z₂ x) (z₃ x))
    (j : Fin w.length) :
    posCode hq w (posOf fun x => op (z₁ x) (z₂ x) (z₃ x)) j =
      op (posCode hq w (posOf z₁) j) (posCode hq w (posOf z₂) j) (posCode hq w (posOf z₃) j) := by
  -- the letter of the port at the position `j`
  have hlen : ∀ z, D z → w.length = (decoWordAt (typedDecoProgram T lo tl P) a b).length := fun z hz => by
    have h := congrArg List.length (hsel z hz)
    simpa [selectedAt, DecoSel.den] using h
  have hj : (j : ℕ) < (decoWordAt (typedDecoProgram T lo tl P) a b).length := by
    rw [← hlen z₁ h₁]
    exact j.isLt
  set t := (decoWordAt (typedDecoProgram T lo tl P) a b)[(j : ℕ)]'hj with ht
  have htmem : t ∈ typedDecoPortWord T lo tl P i b lp := by
    rw [← hport]
    exact List.getElem_mem _
  -- the position of the letter at a point of the domain is the selected letter of the reading
  have hcode : ∀ z, D z → posCode hq w (posOf z) j =
      Fin.castLE hq (RT.globalSlot (selGlobal ((typedRd loT hτ P untyped hcount κ D₀ pv z).selOf m.left t))) := by
    intro z hz
    have e := List.getElem_of_eq (hsel z hz) (show (j : ℕ) < (selectedAt w (posOf z)).length by simp [selectedAt])
    simp only [selectedAt, List.getElem_ofFn, DecoSel.den, List.getElem_map] at e
    unfold posCode
    rw [← ht] at e
    rw [← e]
  -- the selected letter is the image of the start slot under the list of the key and the decorations
  have htw : ∀ z, (fun h => (pv z h).right) = tw := fun z => funext (hpvr z)
  have hsl : ∀ z, ∃ is : Fin (RT.slots (RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2))),
      is.val = ((D₀ z).start t.2.1 (untyped (loT t.1))).val ∧
        selGlobal ((typedRd loT hτ P untyped hcount κ D₀ pv z).selOf m.left t) =
          listHom hτ.act hτ.mul (m * decoPair hτ (pv z) P t) ⟨RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2), is⟩ :=
    fun z => selOf_typesPort_pair hτ st hpos hlo hdual hsd (D₀ z) untyped hcount P (pv z) κ
      (by rw [htw]; exact hκ) i b lp m (by rw [htw]; exact hT) t htmem
  have hs : ∀ z, ((D₀ z).start t.2.1 (untyped (loT t.1))).val <
      RT.slots (RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2)) :=
    fun z => by
      obtain ⟨is, hv, -⟩ := hsl z
      rw [← hv]
      exact is.isLt
  have hslot : ∀ z, selGlobal ((typedRd loT hτ P untyped hcount κ D₀ pv z).selOf m.left t) =
      listHom hτ.act hτ.mul (m * decoPair hτ (pv z) P t)
        ⟨RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2), ⟨((D₀ z).start t.2.1 (untyped (loT t.1))).val, hs z⟩⟩ := by
    intro z
    obtain ⟨is, hv, he⟩ := hsl z
    rw [he]
    congr 2
    exact Fin.ext hv
  rw [hcode _ hD, hcode _ h₁, hcode _ h₂, hcode _ h₃, hslot, hslot, hslot, hslot]
  have hc := commutes_mul_decorations hτ hq hop hinj (fun k => pv z₁ (decoOfAddr H P k))
    (fun k => pv z₂ (decoOfAddr H P k)) (fun k => pv z₃ (decoOfAddr H P k))
    (fun k => pv (fun x => op (z₁ x) (z₂ x) (z₃ x)) (decoOfAddr H P k))
    (fun k => hword _ z₁ z₂ z₃ h₁ h₂ h₃) t.2.2 m m m m hm
  exact globalSlot_commutes hq hop hc rfl rfl rfl
    (hstart t.2.1 (untyped (loT t.1)) (hrc t htmem) hs z₁ z₂ z₃ h₁ h₂ h₃)

end Positions

/-! ## The word tables of the typed program are preserved -/

section Preserved

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {M : MoritaLines RT laws} (VC : WordClasses T M)
  (reached : H → Fin M.blocks → Prop) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (κ : ℕ → H)
  {N q : ℕ} (D₀ : (Fin N → Fin q) → DecoReading R₀)
  (pv : (Fin N → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D : (Fin N → Fin q) → Prop)
  (hq : RT.slotWidth ≤ q) {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)

include hinj in
/-- **The word tables of the typed program are preserved at the keys satisfying the condition** (for Lemma 14.36,
with Lemma 13.28: the position maps at a well-typed cache key intertwine the operations. So the
pullback is preserved): when the domain is preserved, the lists of the members of `Γ` and of the values of the group
words commute with the operation, the start slots combine at letters with as many readers as the start sorts have
slots, and the class condition read on the codes of the positions of a
lifted word of line letters from a reached block is preserved (the support of the separating test enclosed in the
selected loop, Lemma 14.36); the letters of the nodes of the keys are lines and read as many slots as the sorts of the
start readers of their labels (`typedTabOk`). -/
theorem typedTab_preserved [RT.PrincipalReaders] (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hun : ∀ x l, untyped (loT (tl x l)) = lo x)
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (hpos : ∀ a, 0 < readers a)
    (hpvr : ∀ z h, (pv z h).right = tw h) (hκ : ∀ i u, TypesNode T lo st tw P i u → TypesNode T lo st tw P i (κ i))
    (hDp : PreservesRelation op D)
    (hΓ : ∀ m ∈ Γ, hop.Commutes (pairList hτ hq m, pairList hτ hq m, pairList hτ hq m, pairList hτ hq m))
    (hword : ∀ h z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → hop.Commutes (pairList hτ hq (pv z₁ h), pairList hτ hq (pv z₂ h),
      pairList hτ hq (pv z₃ h), pairList hτ hq (pv (fun x => op (z₁ x) (z₂ x) (z₃ x)) h)))
    (hstart : StartsCombine hq op D D₀ fun lab => RT.letterSort (T.lo (st lab).1 (st lab).2))
    (htest : ∀ (W : List (Fin R₀.letters)) (ρ : H) (c : Fin M.blocks) (K : Fin VC.classes), reached ρ c →
      (∀ x ∈ T.word W (leftLift T.σ W ρ), M.isLine x) →
      PreservesRelation op fun t : Fin (T.word W (leftLift T.σ W ρ)).length → Fin q =>
        ∃ pos, t = posCode hq (T.word W (leftLift T.σ W ρ)) pos ∧
          (M.leftOf (selectedAt (T.word W (leftLift T.σ W ρ)) pos) c).bind (VC.classOf (leftLift T.σ W ρ)) =
            some K) :
    ∀ a < (typedDecoProgram T lo tl P).length, ∀ b ρ m c K, typedTabOk T lo st tw P Γ reached a b ρ m c = true →
      PreservesRelation op (wordTab VC (typedDecoProgram T lo tl P) (typedRd loT hτ P untyped hcount κ D₀ pv) D
        (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl P)) a b ρ m.left c K) := by
  intro a ha b ρ m c K hok
  obtain ⟨hm, hr⟩ := typedTabOk_mem T lo st tw P Γ reached hok
  rcases typedDecoProgram_addr_cases T lo tl P ha with rfl | ⟨i, hi, l₀, rfl⟩
  · refine wordTab_preserved VC _ _ D _ hDp hq 0 b ρ m.left c K [] (fun _ j => j.elim0) (fun z _ => ?_)
      (fun _ _ _ _ _ _ j => j.elim0) (fun t₁ t₂ t₃ h₁ _ _ => ?_)
    · rw [den_zero T lo tl P]
      rfl
    · rw [show (fun x => op (t₁ x) (t₂ x) (t₃ x)) = t₁ from funext fun j => j.elim0]
      exact h₁
  · obtain ⟨-, -, hT, hρ, hL, hS⟩ := (typedTabOk_addr T lo st tw P Γ reached i l₀ b ρ m c).mp hok
    have hrc := typedDecoPortWord_sorts T lo tl st P loT untyped hmate hdual hun hS
    have hl₁ : ∀ a ∈ tabNodeLetters lo P i, ∀ l, M.isLine (T.lo l a) := fun a ha l => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      exact (hL y hy l).1
    have hl₂ : ∀ a ∈ tabNodeDualLetters lo P i, ∀ l, M.isLine (T.lo l a) := fun a ha l => by
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp ha
      simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at hy'
      obtain ⟨y, hy, rfl⟩ := hy'
      exact (hL y (List.mem_map.mpr hy) l).2
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hρ
      have hex := fun z => den_typed_false T lo tl P loT hmate hdual hlo
        (typedRd loT hτ P untyped hcount κ D₀ pv z) rfl i l₀ m.left
      have hport : decoWordAt (typedDecoProgram T lo tl P) (typedAddr i l₀) false =
          typedDecoPortWord T lo tl P i false (wordPerm T.σ (tabNodeLetters lo P i) * l₀) := by
        have h := decoWordAt_typedDecoProgram (T := T) (lo := lo) (tl := tl) P i false
          (wordPerm T.σ (tabNodeLetters lo P i) * l₀)
        simp only [typedDecoPort, Bool.false_eq_true, ↓reduceIte, inv_mul_cancel_left] at h
        exact h
      have hT' : TypesPort T lo st tw P (i, false) (wordPerm T.σ (tabNodeLetters lo P i) * l₀ * m.right) := by
        simp only [TypesPort, Bool.false_eq_true, ↓reduceIte]
        rw [mul_assoc, inv_mul_cancel_left]
        exact hT
      have hlift : leftLift T.σ (tabNodeDualLetters lo P i) ρ = wordPerm T.σ (tabNodeLetters lo P i) * l₀ := by
        rw [hρ, leftLift, wordPerm_dualWord hmate, inv_inv]
      have ht := htest (tabNodeDualLetters lo P i) ρ c K hr (word_lines T _ _ hl₂)
      rw [hlift] at ht
      refine wordTab_preserved VC _ _ D _ hDp hq _ false ρ m.left c K _ (fun z => Classical.choose (hex z))
        (fun z _ => (Classical.choose_spec (hex z)).symm) ?_ ?_
      · intro z₁ z₂ z₃ h₁ h₂ h₃ j
        exact typedTab_hpos loT hτ st tw P untyped hcount κ D₀ pv D hq hop hinj hpos hlo hdual hsd hpvr hκ (hΓ m hm)
          hword hstart hport hT' (hrc _ _) _ (fun z => Classical.choose (hex z))
          (fun z _ => Classical.choose_spec (hex z))
          z₁ z₂ z₃ h₁ h₂ h₃ (hDp _ _ _ h₁ h₂ h₃) j
      · rw [tabNodeLift_typed_false T lo tl P _ hmate hdual hun, hρ]
        exact ht
    · simp only [↓reduceIte] at hρ
      have hex := fun z => den_typed_true T lo tl P loT hmate hdual hlo
        (typedRd loT hτ P untyped hcount κ D₀ pv z) rfl i l₀ m.left
      have hport : decoWordAt (typedDecoProgram T lo tl P) (typedAddr i l₀) true =
          typedDecoPortWord T lo tl P i true l₀ :=
        decoWordAt_typedDecoProgram (T := T) (lo := lo) (tl := tl) P i true l₀
      have hT' : TypesPort T lo st tw P (i, true) (l₀ * m.right) := by
        simp only [TypesPort, ↓reduceIte]
        exact hT
      have hlift : leftLift T.σ (tabNodeLetters lo P i) ρ = l₀ := by
        rw [hρ, leftLift, inv_mul_cancel_left]
      have ht := htest (tabNodeLetters lo P i) ρ c K hr (word_lines T _ _ hl₁)
      rw [hlift] at ht
      refine wordTab_preserved VC _ _ D _ hDp hq _ true ρ m.left c K _ (fun z => Classical.choose (hex z))
        (fun z _ => (Classical.choose_spec (hex z)).symm) ?_ ?_
      · intro z₁ z₂ z₃ h₁ h₂ h₃ j
        exact typedTab_hpos loT hτ st tw P untyped hcount κ D₀ pv D hq hop hinj hpos hlo hdual hsd hpvr hκ (hΓ m hm)
          hword hstart hport hT' (hrc _ _) _ (fun z => Classical.choose (hex z))
          (fun z _ => Classical.choose_spec (hex z))
          z₁ z₂ z₃ h₁ h₂ h₃ (hDp _ _ _ h₁ h₂ h₃) j
      · rw [tabNodeLift_typed_true T lo tl P _ hmate hdual hun, hρ, inv_mul_cancel_left]
        exact ht

end Preserved

/-! ## The congruences of the readings of the typed tables -/

section Congruences

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (P : DecoProgram) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (κ : ℕ → H)
  {N q : ℕ} (D₀ : (Fin N → Fin q) → DecoReading R₀)
  (pv : (Fin N → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D : (Fin N → Fin q) → Prop)
  (hq : RT.slotWidth ≤ q) {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  {r : ℕ} (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (pairVal : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r) (dflt : Fin r)

omit [Fintype H] in
/-- **The list of a pair determines the pair among the pairs of one twist.** -/
theorem pairList_injective {x y : RT.Perms ⋊[actHom hτ.act hτ.mul] H} (hr : x.right = y.right)
    (h : pairList hτ hq x = pairList hτ hq y) : x = y := by
  have hl : listHom hτ.act hτ.mul x = listHom hτ.act hτ.mul y := by
    apply Equiv.ext
    intro g
    have e := congrArg (fun F => RT.sortFrameSlot hq Finset.univ
      (F ((RT.sortFrameSlotEquiv hq Finset.univ).symm ⟨g, Finset.mem_univ _⟩))) h
    simp only [pairList, univList, RT.sortFrameSlot_sortFrameList, RT.sortFrameSlot_symm] at e
    exact e
  rw [listHom_apply, listHom_apply, hr] at hl
  have hs : RT.slotSigma x.left = RT.slotSigma y.left := mul_right_cancel hl
  refine SemidirectProduct.ext ?_ hr
  funext s
  apply Equiv.ext
  intro i
  have e := congrArg (fun F => (F ⟨s, i⟩ : Σ s, Fin (RT.slots s))) hs
  simp only [RecordDatum.slotSigma, Equiv.sigmaCongrRight_apply] at e
  exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

/-- **The reading of the value of a decoration is a label congruence** (Lemmas 12.4 and 13.28: the fibres of the values
are bounded quotients): on a preserved domain, when the lists of the values of its group word commute with the
operation and the twists of the values are fixed. -/
theorem labelCongruence_tabLab_deco (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)
    (hDp : PreservesRelation op D) (hpairVal : Function.Injective pairVal) (tw : ℕ → H)
    (hpvr : ∀ z h, (pv z h).right = tw h)
    (hword : ∀ h z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → hop.Commutes (pairList hτ hq (pv z₁ h), pairList hτ hq (pv z₂ h),
      pairList hτ hq (pv z₃ h), pairList hτ hq (pv (fun x => op (z₁ x) (z₂ x) (z₃ x)) h)))
    {i h' j : ℕ} (hn : (typedDecoProgram T lo tl P).node i = .deco h' j) :
    SymPlGH.Core.LabelCongruence op D (tabLab (typedDecoProgram T lo tl P) slotVal pairVal
      (typedRd loT hτ P untyped hcount κ D₀ pv) (fun h z => pv z (decoOfAddr H P h)) dflt (3 * i + 2)) := by
  refine labelCongruence_of_commutes hop hinj hDp (fun z => pv z (decoOfAddr H P h')) (pairList hτ hq)
    (fun z z' _ _ e => pairList_injective hτ hq (by rw [hpvr, hpvr]) e) pairVal hpairVal _
    (fun z _ => tabLab_deco _ slotVal pairVal _ _ dflt hn z) (fun z₁ z₂ z₃ h₁ h₂ h₃ => hword _ z₁ z₂ z₃ h₁ h₂ h₃)

/-- **The reading of the start slot of a letter is a label congruence** (Section 12): on a preserved domain, when
the letter reads as many slots as the sort of the start reader of its label and the codes of the start slots combine
under the operation, or when its start is constant on the domain. -/
theorem labelCongruence_tabLab_letter (st : ℕ × ℕ → H × Fin R₀.letters) (hDp : PreservesRelation op D)
    (hslotVal : Function.Injective slotVal)
    (hstart : StartsCombine hq op D D₀ fun lab => RT.letterSort (T.lo (st lab).1 (st lab).2))
    (pair : ℕ → (Fin N → Fin q) → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    {i : ℕ} {p : Letter × (ℕ × ℕ)} (hn : (typedDecoProgram T lo tl P).node i = .letter p) (b : Bool)
    (hsl : R₀.readerCount (untyped (loT (letterAt p b).1)) =
        RT.slots (RT.letterSort (T.lo (st (letterAt p b).2.1).1 (st (letterAt p b).2.1).2)) ∨
      ∀ z z', D z → D z' → (D₀ z).start (letterAt p b).2.1 (untyped (loT (letterAt p b).1)) =
        (D₀ z').start (letterAt p b).2.1 (untyped (loT (letterAt p b).1))) :
    SymPlGH.Core.LabelCongruence op D (tabLab (typedDecoProgram T lo tl P) slotVal pairVal
      (typedRd loT hτ P untyped hcount κ D₀ pv) pair dflt (3 * i + b.toNat)) := by
  have hlab : ∀ z, tabLab (typedDecoProgram T lo tl P) slotVal pairVal (typedRd loT hτ P untyped hcount κ D₀ pv) pair
      dflt (3 * i + b.toNat) z = slotVal ⟨loT (letterAt p b).1, Fin.cast (hcount _)
        ((D₀ z).start (letterAt p b).2.1 (untyped (loT (letterAt p b).1)))⟩ := fun z => by
    rw [tabLab_letter _ slotVal pairVal _ pair dflt hn]
    rfl
  rcases hsl with hsl | hcst
  swap
  · intro a₁ a₂ a₃ a₁' a₂' a₃' h₁ h₂ h₃ h₁' h₂' h₃' _ _ _
    show tabLab (typedDecoProgram T lo tl P) slotVal pairVal (typedRd loT hτ P untyped hcount κ D₀ pv) pair dflt
        (3 * i + b.toNat) (fun x => op (a₁ x) (a₂ x) (a₃ x)) =
      tabLab (typedDecoProgram T lo tl P) slotVal pairVal (typedRd loT hτ P untyped hcount κ D₀ pv) pair dflt
        (3 * i + b.toNat) (fun x => op (a₁' x) (a₂' x) (a₃' x))
    rw [hlab, hlab, hcst _ _ (hDp _ _ _ h₁ h₂ h₃) (hDp _ _ _ h₁' h₂' h₃')]
  let s₀ : RT.sorts := RT.letterSort (T.lo (st (letterAt p b).2.1).1 (st (letterAt p b).2.1).2)
  have hs : ∀ z, ((D₀ z).start (letterAt p b).2.1 (untyped (loT (letterAt p b).1))).val <
      RT.slots s₀ := fun z =>
    lt_of_lt_of_eq ((D₀ z).start (letterAt p b).2.1 (untyped (loT (letterAt p b).1))).isLt hsl
  let v : (Fin N → Fin q) → ℕ := fun z => ((D₀ z).start (letterAt p b).2.1 (untyped (loT (letterAt p b).1))).val
  let code : (Fin N → Fin q) → Fin q := fun z =>
    Fin.castLE hq (RT.globalSlot ⟨s₀, ⟨v z, hs z⟩⟩)
  have hcodeInj : ∀ z z', code z = code z' → v z = v z' := by
    intro z z' e
    have e' := RT.globalSlot_injective (Fin.castLE_injective hq e)
    have e2 : (⟨v z, hs z⟩ : Fin (RT.slots s₀)) = ⟨v z', hs z'⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp e').2
    exact Fin.mk.inj_iff.mp e2
  have hcodeEq : ∀ z z', v z = v z' → code z = code z' := by
    intro z z' e
    have e2 : (⟨v z, hs z⟩ : Fin (RT.slots s₀)) = ⟨v z', hs z'⟩ := Fin.ext e
    simp only [code]
    rw [e2]
  have hv : ∀ z z', tabLab (typedDecoProgram T lo tl P) slotVal pairVal (typedRd loT hτ P untyped hcount κ D₀ pv)
      pair dflt (3 * i + b.toNat) z = tabLab (typedDecoProgram T lo tl P) slotVal pairVal
        (typedRd loT hτ P untyped hcount κ D₀ pv) pair dflt (3 * i + b.toNat) z' → v z = v z' := by
    intro z z' e
    rw [hlab, hlab] at e
    have e2 := congrArg (fun s : Σ a : Fin RT.letters, Fin (RT.readerCount a) => (s.2 : ℕ)) (hslotVal e)
    simpa using e2
  intro a₁ a₂ a₃ a₁' a₂' a₃' h₁ h₂ h₃ h₁' h₂' h₃' e₁ e₂ e₃
  show tabLab (typedDecoProgram T lo tl P) slotVal pairVal (typedRd loT hτ P untyped hcount κ D₀ pv) pair dflt
      (3 * i + b.toNat) (fun x => op (a₁ x) (a₂ x) (a₃ x)) =
    tabLab (typedDecoProgram T lo tl P) slotVal pairVal (typedRd loT hτ P untyped hcount κ D₀ pv) pair dflt
      (3 * i + b.toNat) (fun x => op (a₁' x) (a₂' x) (a₃' x))
  have hop' : v (fun x => op (a₁ x) (a₂ x) (a₃ x)) = v (fun x => op (a₁' x) (a₂' x) (a₃' x)) := by
    apply hcodeInj
    have c₁ := hstart (letterAt p b).2.1 (untyped (loT (letterAt p b).1)) hsl hs a₁ a₂ a₃ h₁ h₂ h₃
    have c₂ := hstart (letterAt p b).2.1 (untyped (loT (letterAt p b).1)) hsl hs a₁' a₂' a₃' h₁' h₂' h₃'
    change code _ = op (code a₁) (code a₂) (code a₃) at c₁
    change code _ = op (code a₁') (code a₂') (code a₃') at c₂
    rw [c₁, c₂, hcodeEq _ _ (hv _ _ e₁), hcodeEq _ _ (hv _ _ e₂), hcodeEq _ _ (hv _ _ e₃)]
  rw [hlab, hlab]
  congr 2
  exact Fin.ext (by simpa using hop')

end Congruences

end SymPlGH.Record.Direct
