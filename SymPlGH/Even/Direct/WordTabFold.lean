module

public import SymPlGH.Even.Direct.Typed.TypedWordTabsPres

/-!
# The word tables in the support fold

Lemma 14.36 (the word tables as definitions of the support fold), with
Section 12 (: the definitions name earlier definitions, their unions are preserved and the
labels of the readings are label congruences on the domain).

* `tabPieces_earlier`, `tabDefs_refs`, `tabDefs_fibre`: **every piece of the definitions of the word tables names
  earlier definitions** (the fibres of the readings below `L0`, the tables of earlier nodes), and no definition is a
  fibre: the guards of the pieces make the children earlier, with no law of the program;
* `labelCongruence_tabLab_typed`: **every label of the readings of the word tables of the typed program is a label
  congruence** on the domain (the start slots of the letters, the values of the decorations, a constant elsewhere);
* `typedTabDefs_closed`: **the definitions of the word tables of the typed program are preserved** on the domain.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation (FramePiece FoldDefs FoldDef)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The definitions name earlier definitions -/

section Refs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} [Mul G] {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) (P : DecoProgram) (llift : ℕ → Bool → H → H)
  (ok : ℕ → Bool → H → G → Fin M.blocks → Bool) (left : G → R.Perms) {r : ℕ}
  (slots : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (gs : List G)
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r) (L0 : ℕ)

/-- **The pieces of a key name earlier definitions** (with no law of the program): the domain, fibres of the readings
below `L0`, and tables of earlier nodes, the children of the nodes being guarded earlier. -/
theorem tabPieces_earlier (hL0 : (fibreDefs id (tabReadings P slots gs slotVal pairVal)).length ≤ L0) {i : ℕ}
    (hi : i < P.length) (b : Bool) (l : H) (m : G) (c : Fin M.blocks) (K : Fin VC.classes) (y : ℕ) :
    ∀ pc ∈ tabPieces VC eH eG P llift left slots gs slotVal pairVal L0 i b l m c K,
      pc.1 = [] ∧ ∀ j ∈ pc.2, j < L0 + (i * tabWidth VC nH nG + y) := by
  have h2 : 2 ≤ (fibreDefs id (tabReadings P slots gs slotVal pairVal)).length := by
    rw [length_fibreDefs]
    omega
  have hrd : ∀ k (hk : k < (tabReadings P slots gs slotVal pairVal).length) a,
      (readingPiece (tabReadings P slots gs slotVal pairVal) k a).1 = [] ∧
        ∀ j ∈ (readingPiece (tabReadings P slots gs slotVal pairVal) k a).2, j < L0 + (i * tabWidth VC nH nG + y) :=
    fun k hk a => ⟨(readingPiece_lt id _ hk a).1, fun j hj => by
      have := (readingPiece_lt id _ hk a).2 j hj
      omega⟩
  intro pc hpc
  unfold tabPieces at hpc
  rcases hn : P.node i with _ | p | ⟨il, ir⟩ | j | ⟨h, j⟩ <;> simp only [hn] at hpc
  · split_ifs at hpc
    · rw [List.mem_singleton] at hpc
      subst hpc
      exact ⟨rfl, fun j hj => by rw [List.mem_singleton] at hj; omega⟩
    · exact absurd hpc List.not_mem_nil
  · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hpc
    exact hrd _ (by rw [length_tabReadings]; have := Bool.toNat_le b; omega) _
  · by_cases hlt : il < i ∧ ir < i
    · obtain ⟨hil, hir⟩ := hlt
      rw [ite_eq_left ⟨hil, hir⟩] at hpc
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hpc
        obtain ⟨K', -, rfl⟩ := List.mem_map.mp hpc
        refine ⟨rfl, fun j hj => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact tabIdx_lt_of_lt VC eH eG L0 hil _ _ _ _ _ y
        · exact tabIdx_lt_of_lt VC eH eG L0 hir _ _ _ _ _ y
      · simp only [↓reduceIte] at hpc
        obtain ⟨K', -, rfl⟩ := List.mem_map.mp hpc
        refine ⟨rfl, fun j hj => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact tabIdx_lt_of_lt VC eH eG L0 hir _ _ _ _ _ y
        · exact tabIdx_lt_of_lt VC eH eG L0 hil _ _ _ _ _ y
    · rw [ite_eq_right hlt] at hpc
      exact absurd hpc List.not_mem_nil
  · split_ifs at hpc with hj
    · rw [List.mem_singleton] at hpc
      subst hpc
      exact ⟨rfl, fun x hx => by
        rw [List.mem_singleton] at hx
        subst hx
        exact tabIdx_lt_of_lt VC eH eG L0 hj _ _ _ _ _ y⟩
    · exact absurd hpc List.not_mem_nil
  · split_ifs at hpc with hj
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hpc
      refine ⟨rfl, fun x hx => ?_⟩
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact (hrd _ (by rw [length_tabReadings]; omega) _).2 x hx
      · exact tabIdx_lt_of_lt VC eH eG L0 hj _ _ _ _ _ y
    · exact absurd hpc List.not_mem_nil

/-- **The definitions of the word tables name earlier definitions** (`DenotesAt.refs` at the base `L0`), when the
fibres of their readings lie below `L0`. -/
theorem tabDefs_refs (hL0 : (fibreDefs id (tabReadings P slots gs slotVal pairVal)).length ≤ L0) :
    ∀ x (h : x < (tabDefs VC eH eG P llift ok left slots gs slotVal pairVal L0).length),
      ∀ pc ∈ (tabDefs VC eH eG P llift ok left slots gs slotVal pairVal L0)[x].1,
        pc.1 = [] ∧ ∀ j ∈ pc.2, j < L0 + x := by
  intro x hx pc hpc
  rw [length_tabDefs] at hx
  obtain ⟨i, b, l, m, c, K, hi, rfl⟩ := exists_key_of_lt VC eH eG P hx
  rw [getElem_tabDefs VC eH eG P llift ok left slots gs slotVal pairVal L0 hi] at hpc
  unfold tabDef at hpc
  split_ifs at hpc
  · exact tabPieces_earlier VC eH eG P llift left slots gs slotVal pairVal L0 hL0 hi b l m c K _ pc hpc
  · exact absurd hpc List.not_mem_nil

/-- **No definition of the word tables is a fibre** (`DenotesAt.fibreEarlier` holds vacuously). -/
theorem tabDefs_fibre : ∀ x (h : x < (tabDefs VC eH eG P llift ok left slots gs slotVal pairVal L0).length),
    (tabDefs VC eH eG P llift ok left slots gs slotVal pairVal L0)[x].2 = none := by
  intro x hx
  rw [length_tabDefs] at hx
  obtain ⟨i, b, l, m, c, K, hi, rfl⟩ := exists_key_of_lt VC eH eG P hx
  rw [getElem_tabDefs VC eH eG P llift ok left slots gs slotVal pairVal L0 hi]
  rfl

end Refs

/-! ## The labels of the readings are label congruences -/

section Congruence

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
/-- A constant label is a label congruence. -/
theorem labelCongruence_of_const {X : Type} (lab : (Fin N → Fin q) → X) (c : X) (hc : ∀ z, lab z = c) :
    SymPlGH.Core.LabelCongruence op D lab := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [hc, hc]

/-- **Every label of the readings of the word tables of the typed program is a label congruence**
(Sections 12 and 14): at
the readings of a letter the code of its start slot, when the letter reads as many slots as the sort of
the start reader of its label and the start slots combine under the operation, or when its start is constant;
at the reading of a decoration the code of its value, when the lists of the values commute with the operation and their
twists are fixed; elsewhere a constant. -/
theorem labelCongruence_tabLab_typed (st : ℕ × ℕ → H × Fin R₀.letters)
    (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)
    (hDp : PreservesRelation op D) (hslotVal : Function.Injective slotVal)
    (hpairVal : Function.Injective pairVal) (tw : ℕ → H) (hpvr : ∀ z h, (pv z h).right = tw h)
    (hword : ∀ h z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → hop.Commutes (pairList hτ hq (pv z₁ h), pairList hτ hq (pv z₂ h),
      pairList hτ hq (pv z₃ h), pairList hτ hq (pv (fun x => op (z₁ x) (z₂ x) (z₃ x)) h)))
    (hstart : StartsCombine hq op D D₀ fun lab => RT.letterSort (T.lo (st lab).1 (st lab).2))
    (hsl : ∀ {i : ℕ} {p : Letter × (ℕ × ℕ)}, (typedDecoProgram T lo tl P).node i = .letter p → ∀ b : Bool,
      R₀.readerCount (untyped (loT (letterAt p b).1)) =
          RT.slots (RT.letterSort (T.lo (st (letterAt p b).2.1).1 (st (letterAt p b).2.1).2)) ∨
        ∀ z z', D z → D z' → (D₀ z).start (letterAt p b).2.1 (untyped (loT (letterAt p b).1)) =
          (D₀ z').start (letterAt p b).2.1 (untyped (loT (letterAt p b).1)))
    (ℓ : ℕ) :
    SymPlGH.Core.LabelCongruence op D (tabLab (typedDecoProgram T lo tl P) slotVal pairVal
      (typedRd loT hτ P untyped hcount κ D₀ pv) (fun h z => pv z (decoOfAddr H P h)) dflt ℓ) := by
  cases hn : (typedDecoProgram T lo tl P).node (ℓ / 3) with
  | letter p =>
      by_cases hk : ℓ % 3 < 2
      · have e : ℓ = 3 * (ℓ / 3) + (decide (ℓ % 3 = 1)).toNat := by
          by_cases h1 : ℓ % 3 = 1
          · simp only [h1, decide_true, Bool.toNat_true]
            omega
          · simp only [h1, decide_false, Bool.toNat_false]
            omega
        rw [e]
        exact labelCongruence_tabLab_letter loT hτ P untyped hcount κ D₀ pv D hq slotVal pairVal dflt st hDp hslotVal
          hstart _ hn _ (hsl hn _)
      · refine labelCongruence_of_const D _ dflt fun z => ?_
        unfold tabLab
        rw [hn]
        simp only [hk, ↓reduceIte]
  | deco h j =>
      by_cases hk : ℓ % 3 = 2
      · have e : ℓ = 3 * (ℓ / 3) + 2 := by omega
        rw [e]
        exact labelCongruence_tabLab_deco loT hτ P untyped hcount κ D₀ pv D hq hop slotVal pairVal dflt hinj hDp
          hpairVal tw hpvr hword hn
      · refine labelCongruence_of_const D _ dflt fun z => ?_
        unfold tabLab
        rw [hn]
        simp only [hk, ↓reduceIte]
  | empty =>
      refine labelCongruence_of_const D _ dflt fun z => ?_
      unfold tabLab
      rw [hn]
  | cat il ir =>
      refine labelCongruence_of_const D _ dflt fun z => ?_
      unfold tabLab
      rw [hn]
  | dual j =>
      refine labelCongruence_of_const D _ dflt fun z => ?_
      unfold tabLab
      rw [hn]

end Congruence

/-! ## The definitions of the word tables of the typed program are preserved -/

section Closed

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
  {nH nG : ℕ} (eH : H ≃ Fin nH) (eG : RT.Perms ⋊[actHom hτ.act hτ.mul] H ≃ Fin nG) {r : ℕ}
  (slots : List (Σ a : Fin RT.letters, Fin (RT.readerCount a))) (gs : List (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (pairVal : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r) (L0 : ℕ) {rel : ℕ → (Fin N → Fin q) → Prop}

/-- **The definitions of the word tables of the typed program are preserved** (Lemma 14.36, the proof of (a);
Section 14): when the relation at the index of every key is its table at the keys satisfying the condition, under the
hypotheses of `typedTab_preserved`. -/
theorem typedTabDefs_closed [RT.PrincipalReaders] (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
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
            some K)
    (hrel : ∀ i < (typedDecoProgram T lo tl P).length, ∀ b l m c K, rel (tabIdx VC eH eG L0 i b l m c K) = fun z =>
      typedTabOk T lo st tw P Γ reached i b l m c = true ∧
        wordTab VC (typedDecoProgram T lo tl P) (typedRd loT hτ P untyped hcount κ D₀ pv) D
          (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl P)) i b l m.left c K z) :
    ∀ x < (tabDefs VC eH eG (typedDecoProgram T lo tl P)
        (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl P)) (typedTabOk T lo st tw P Γ reached)
        (fun m => m.left) slots gs slotVal pairVal L0).length, PreservesRelation op (rel (L0 + x)) :=
  tabDefs_closed VC eH eG (typedDecoProgram T lo tl P)
    (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl P)) (typedTabOk T lo st tw P Γ reached)
    (fun m => m.left) slots gs slotVal pairVal (typedRd loT hτ P untyped hcount κ D₀ pv) D L0 hrel
    (typedTab_preserved loT hτ st tw P Γ VC reached untyped hcount κ D₀ pv D hq hop hinj hmate hdual hlo hun hsd hpos
      hpvr hκ hDp hΓ hword hstart htest)

end Closed

end SymPlGH.Record.Direct
