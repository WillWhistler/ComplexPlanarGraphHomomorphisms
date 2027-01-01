module

public import SymPlGH.Even.Direct.TermCombRoot
public import SymPlGH.Even.Direct.TermRouteLaws
public import SymPlGH.Even.Direct.TerminalThread
public import SymPlGH.Evaluation.Odd.Record.LabelFibreDefs

/-!
# The labels of the segment of the terms are label congruences

Lemma 14.36 with the quotient lemma of Lemma 12.4, at the typed datum, read at the lifts, every element of the
subgroup generated on the disjoint union by the permitted lists preserving the operations (Lemma 13.28), with the key
check and the order of the blocks (Lemma 14.37).

The segment of the terms (`termSegment`) reads every atom of the terms of the word nodes by one label: a letter by the
code of its slot, a reference by the code of the member read for it. Both readings are label congruences on a
preserved domain:

* a letter: the slot of the letter is the position of the selected word of the term at a fixed place, and the codes of
  the positions combine under the operation (the hypothesis of `combAtRoot_of_termAt`), so the slot at the
  combination of three points is fixed by the slots at the three points;
* a reference: at four points the fourth of which combines the first three, the four terms are keyed jointly
  (`Par4`), so the reference has four members agreeing at the sorts of its typed port with the left parts of four
  pairs whose lists commute (`Par4.jointRef_getD`). The left part of the fourth pair at a sort is fixed by the left
  parts of the first three there (`comm4_left_eq`), and the member read for a reference sees its member only at the
  sorts of its port (`canonMem_congr`, `memberOK_iff_of_sorts`).

So the labels of the readings of the segment are label congruences (`termSegment_congruent`), when at every word node
the codes of the reader layers of the input and output selected words combine (the hypothesis `hposN` of
`termTabs_preserved_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef Tok)

/-! ## Labels read off codes that combine -/

section Codes

variable {N q r : ℕ} {op : Fin q → Fin q → Fin q → Fin q} {D : (Fin N → Fin q) → Prop}

/-- **A label read injectively off a value whose code combines is a label congruence** (for Lemma 12.4): on a preserved
domain, when the label and the code are injective functions of one value and the codes at the combination of three
points are the combinations of their codes. -/
theorem labelCongruence_of_codes (hD : PreservesRelation op D) {β : Type} (g : (Fin N → Fin q) → β)
    (F : β → Fin r) (hF : Function.Injective F) (c : β → Fin q) (hc : Function.Injective c)
    (lab : (Fin N → Fin q) → Fin r) (hlab : ∀ z, D z → lab z = F (g z))
    (hcomb : ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ →
      c (g fun x => op (z₁ x) (z₂ x) (z₃ x)) = op (c (g z₁)) (c (g z₂)) (c (g z₃))) :
    SymPlGH.Core.LabelCongruence op D lab := by
  intro a b c' a' b' c'' ha hb hc' ha' hb' hc'' e₁ e₂ e₃
  have f₁ : g a = g a' := hF (by rw [← hlab a ha, ← hlab a' ha', e₁])
  have f₂ : g b = g b' := hF (by rw [← hlab b hb, ← hlab b' hb', e₂])
  have f₃ : g c' = g c'' := hF (by rw [← hlab c' hc', ← hlab c'' hc'', e₃])
  show lab (fun i => op (a i) (b i) (c' i)) = lab (fun i => op (a' i) (b' i) (c'' i))
  rw [hlab _ (hD a b c' ha hb hc'), hlab _ (hD a' b' c'' ha' hb' hc'')]
  refine congrArg F (hc ?_)
  rw [hcomb a b c' ha hb hc', hcomb a' b' c'' ha' hb' hc'', f₁, f₂, f₃]

end Codes

/-! ## The left parts of commuting pairs -/

section Commuting

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ) {q : ℕ}
  (hq : RT.slotWidth ≤ q) {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)

/-- **The codes of the left parts of four commuting pairs of one twist combine at every slot** (Lemma 13.28 and Section
12):
the slot of a sort moved back by the twist is moved by the four lists to the images of the slot under the four left
parts. -/
theorem comm4_left_code {x : Fin 4 → RT.Perms ⋊[actHom hτ.act hτ.mul] H} (hr : ∀ w, (x w).right = (x 0).right)
    (hc : Comm4 hτ hq hop x) (s : RT.sorts) (i : Fin (RT.slots s)) :
    Fin.castLE hq (RT.globalSlot ⟨s, (x 3).left s i⟩) =
      op (Fin.castLE hq (RT.globalSlot ⟨s, (x 0).left s i⟩)) (Fin.castLE hq (RT.globalSlot ⟨s, (x 1).left s i⟩))
        (Fin.castLE hq (RT.globalSlot ⟨s, (x 2).left s i⟩)) := by
  let v : Σ s, Fin (RT.slots s) := (τ (x 0).right)⁻¹ ⟨s, i⟩
  have hv : ∀ w, listHom hτ.act hτ.mul (x w) v = ⟨s, (x w).left s i⟩ := fun w => by
    have hv0 : τ (x 0).right v = ⟨s, i⟩ := by simp [v]
    rw [listHom_apply, Equiv.Perm.mul_apply, hr w, hv0]
    rfl
  have h := globalSlot_commutes hq hop (P₁ := listHom hτ.act hτ.mul (x 0)) (P₂ := listHom hτ.act hτ.mul (x 1))
    (P₃ := listHom hτ.act hτ.mul (x 2)) (P₄ := listHom hτ.act hτ.mul (x 3)) hc (y₁ := v) (y₂ := v) (y₃ := v) (y := v)
    rfl rfl rfl (hop.malTsev.1 _ _).symm
  rw [hv, hv, hv, hv] at h
  exact h

/-- **The left part of the fourth of four commuting pairs of one twist is fixed at a sort by the left parts of the
first three there** (for Lemma 12.4), whatever the twist. -/
theorem comm4_left_eq {x x' : Fin 4 → RT.Perms ⋊[actHom hτ.act hτ.mul] H} (hr : ∀ w, (x w).right = (x 0).right)
    (hr' : ∀ w, (x' w).right = (x' 0).right) (hc : Comm4 hτ hq hop x) (hc' : Comm4 hτ hq hop x') {s : RT.sorts}
    (h₀ : (x 0).left s = (x' 0).left s) (h₁ : (x 1).left s = (x' 1).left s) (h₂ : (x 2).left s = (x' 2).left s) :
    (x 3).left s = (x' 3).left s := by
  apply Equiv.ext
  intro i
  have e := comm4_left_code hτ hq hop hr hc s i
  rw [h₀, h₁, h₂, ← comm4_left_code hτ hq hop hr' hc' s i] at e
  have e' := RT.globalSlot_injective (Fin.castLE_injective hq e)
  exact eq_of_heq (Sigma.mk.inj_iff.mp e').2

end Commuting

/-! ## The member read at a reference sees the member at the sorts of the port -/

section Member

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters)
  (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (gs : List (RT.Perms ⋊[actHom hτ.act hτ.mul] H))

/-- **The condition on a pair at a reference sees the member only at the sorts of the letters of the port**, moved
from the copy to the port. -/
theorem memberOK_iff_of_sorts {pa : ℕ} {b b' : Bool} {ρ ρ' : H} {k k' : RT.Perms} {ν ν' : H}
    (h : ∀ t ∈ typedDecoWord T lo tl P (addrNode H pa) (addrLift H pa),
      act (ν⁻¹ * addrLift H pa)⁻¹ k (RT.letterSort (loT t.1)) =
        act (ν'⁻¹ * addrLift H pa)⁻¹ k' (RT.letterSort (loT t.1)))
    (g : RT.Perms ⋊[actHom hτ.act hτ.mul] H) :
    MemberOK lo tl loT hτ st tw P Γ (((pa, b), ρ), (k, ν)) g ↔
      MemberOK lo tl loT hτ st tw P Γ (((pa, b'), ρ'), (k', ν')) g := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, fun t ht => (h t ht).symm.trans (h₃ t ht)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, fun t ht => (h t ht).trans (h₃ t ht)⟩

/-- **The member read at a reference depends only on the condition on the pairs.** -/
theorem canonMem_congr {d d' : ((ℕ × Bool) × H) × (RT.Perms × H)}
    (h : ∀ g, MemberOK lo tl loT hτ st tw P Γ d g ↔ MemberOK lo tl loT hτ st tw P Γ d' g) :
    canonMem lo tl loT hτ st tw P Γ gs d = canonMem lo tl loT hτ st tw P Γ gs d' := by
  classical
  unfold canonMem
  have e : (fun g => decide (MemberOK lo tl loT hτ st tw P Γ d g)) =
      fun g => decide (MemberOK lo tl loT hτ st tw P Γ d' g) :=
    funext fun g => decide_eq_decide.mpr (h g)
  rw [e]

end Member

/-! ## The references of four terms keyed jointly -/

section Joint

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : Fin 4 → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : Fin 4 → DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (tab : List (H × H)) (lens : List ℕ) (hun : ∀ x, RT.readerCount x = readers (untyped x)) {r : ℕ}
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (memLab : ((ℕ × Bool) × H) × (RT.Perms × H) → Fin r) (dflt : Fin r)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" j => tdReading (D₀ j) loT untyped hcount (fun h => (pv j h).left) P act κ

/-- **A reference atom read jointly at four readings** (for Lemma 12.4): it sits at the typed port of a copy
of a node `i` at a lift `ν`, its labels at the four readings are the labels of four members `k w` at that port, and four
pairs of `Γ` with one twist typing the port, agreeing at the sorts of the letters of the port with the members moved
from the copy to the port, have commuting lists. -/
def JointRef (e : PreAtom RT H) (ls : Fin 4 → Fin r) : Prop :=
  ∃ (i : ℕ) (ν : H) (k : Fin 4 → RT.Perms) (x : Fin 4 → RT.Perms ⋊[actHom hτ.act hτ.mul] H),
    e.1.2.1 = portAddrOf tab (typedAddr i ν) e.1.2.2 e.2.2 ∧
      (∀ w, ls w = memLab (((e.1.2.1, e.1.2.2), e.2.1), (k w, ν))) ∧ (∀ w, x w ∈ Γ) ∧
      (∀ w, (x w).right = (x 0).right) ∧ TypesPort T lo st tw P (i, e.1.2.2) (e.2.2 * (x 0).right) ∧
      (∀ w, SortsAgree loT (act (ν⁻¹ * portLiftAt T lo P i e.1.2.2 e.2.2)⁻¹ (k w)) (x w).left
        (typedDecoWord T lo tl P i (portLiftAt T lo P i e.1.2.2 e.2.2))) ∧ Comm4 hτ hq hop x

/-- **Every reference atom of four terms keyed jointly is read jointly** (`JointRef`) at the labels of the four terms,
when `lens` reads the lengths of the nodes and the table the permutations of the references. -/
theorem Par4.jointRef_getD {l : H} {σ : Fin 4 → DecoSel RT RT.Perms}
    (h : Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ l σ)
    (htab : ∀ w, TabReads T untyped PT (DT w) tab) (hlens : ∀ a, lens.getD a 0 = (PT).len a) :
    ∀ j < (atomsFrom T untyped tab lens l (σ 0)).length,
      ((atomsFrom T untyped tab lens l (σ 0)).getD j ((none, 0, false), 1, 1)).1.1 = none →
      JointRef lo tl loT hτ st tw P Γ hq hop tab memLab
        ((atomsFrom T untyped tab lens l (σ 0)).getD j ((none, 0, false), 1, 1))
        (fun w => (labelsFrom T readers hreaders untyped hun slotVal memLab tab lens l (σ w)).getD j dflt) := by
  induction h with
  | @lit l s hs =>
      intro j hj hn
      exfalso
      simp only [atomsFrom, litPre, List.length_map] at hj hn
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map] at hn
      simp [letterPre] at hn
  | @ref l a b k hk =>
      intro j hj hn
      by_cases ha : lens.getD a 0 = 0
      · simp only [atomsFrom, ha, ne_eq, not_true_eq_false, ↓reduceIte, List.length_nil] at hj
        omega
      have hj0 : j = 0 := by
        simp only [atomsFrom, ne_eq, ha, not_false_eq_true, ↓reduceIte, List.length_singleton] at hj
        omega
      subst hj0
      rcases hk with hz | ⟨i, ν, x, rfl, hx, hr, hT, hA, hC⟩
      · exact absurd ((hlens a).trans hz) ha
      simp only [atomsFrom, labelsFrom, ne_eq, ha, not_false_eq_true, ↓reduceIte, List.getD_cons_zero]
      exact ⟨i, ν, k, x, rfl, fun w => by rw [addrLift_typedAddr]; rfl, hx, hr, hT, hA, hC⟩
  | @cat l x y hx _ ihx ihy =>
      intro j hj hn
      have e : ∀ v, termTokPerm T untyped tab (x v) = selPerm T untyped (DecoSel.den PT (DT 0) (x 0)) := fun v => by
        rw [termTokPerm, listPerm_encTyped T untyped PT (DT v) (htab v) _ (Par4.noDupRef lo tl loT hτ st tw P Γ hq hop
          pv D₀ untyped hcount κ hx v), Par4.selPerm_eq lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hx v]
      have hlx : ∀ v, (labelsFrom T readers hreaders untyped hun slotVal memLab tab lens l (x v)).length =
          (atomsFrom T untyped tab lens l (x 0)).length := fun v => by
        rw [length_labelsFrom,
          Par4.atomsFrom_eq lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ tab lens hx htab v]
      simp only [atomsFrom, labelsFrom, e] at hj hn ⊢
      rw [List.length_append] at hj
      by_cases hjx : j < (atomsFrom T untyped tab lens l (x 0)).length
      · rw [List.getD_append _ _ _ _ hjx] at hn ⊢
        have ef : (fun w => (labelsFrom T readers hreaders untyped hun slotVal memLab tab lens l (x w) ++
            labelsFrom T readers hreaders untyped hun slotVal memLab tab lens
              (selPerm T untyped (DecoSel.den PT (DT 0) (x 0)) * l) (y w)).getD j dflt) =
            fun w => (labelsFrom T readers hreaders untyped hun slotVal memLab tab lens l (x w)).getD j dflt :=
          funext fun w => List.getD_append _ _ _ _ (by rw [hlx w]; exact hjx)
        rw [ef]
        exact ihx j hjx hn
      · rw [List.getD_append_right _ _ _ _ (by omega)] at hn ⊢
        have ef : (fun w => (labelsFrom T readers hreaders untyped hun slotVal memLab tab lens l (x w) ++
            labelsFrom T readers hreaders untyped hun slotVal memLab tab lens
              (selPerm T untyped (DecoSel.den PT (DT 0) (x 0)) * l) (y w)).getD j dflt) =
            fun w => (labelsFrom T readers hreaders untyped hun slotVal memLab tab lens
              (selPerm T untyped (DecoSel.den PT (DT 0) (x 0)) * l) (y w)).getD
                (j - (atomsFrom T untyped tab lens l (x 0)).length) dflt :=
          funext fun w => by rw [List.getD_append_right _ _ _ _ (by rw [hlx w]; omega), hlx w]
        rw [ef]
        exact ihy _ (by omega) hn

end Joint

/-! ## The labels of the atoms of a term -/

section Term

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op) {N : ℕ}
  (pv : (Fin N → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : (Fin N → Fin q) → DecoReading R₀)
  (κ : ℕ → H) (𝔻 : (Fin N → Fin q) → Prop) (tab : List (H × H)) (lens : List ℕ) {r : ℕ}
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (pairVal : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r) (gs : List (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  (dflt : Fin r)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DZ" z:max => tdReading (D₀ z) loT untyped hcount (fun h => (pv z h).left) P act κ

variable (htab : ∀ z : Fin N → Fin q, TabReads T untyped (typedDecoProgram T lo tl P)
    (tdReading (D₀ z) loT untyped hcount (fun h => (pv z h).left) P act κ) tab)
  (hlens : ∀ a, lens.getD a 0 = (typedDecoProgram T lo tl P).len a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))

include htab hlens in
/-- **The atoms of a term keyed jointly at four tuples are the same at all tuples of the domain** (from the four terms
at `(z₀, z, z, z₀)`). -/
theorem atomsFrom_eq_of_par4 {σ' : (Fin N → Fin q) → DecoSel RT RT.Perms} {z₀ : Fin N → Fin q} {lam : H}
    (h0 : 𝔻 z₀) (hnd : ∀ z, 𝔻 z → NoDupRef (σ' z))
    (hpar : ∀ zs : Fin 4 → Fin N → Fin q, (∀ w, 𝔻 (zs w)) → (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ lam
        (fun w => pruneSel PT (σ' (zs w))))
    {z : Fin N → Fin q} (hz : 𝔻 z) :
    atomsFrom T untyped tab lens lam (σ' z) = atomsFrom T untyped tab lens lam (σ' z₀) := by
  let zs : Fin 4 → Fin N → Fin q := ![z₀, z, z, z₀]
  have hD : ∀ w, 𝔻 (zs w) := fun w => by fin_cases w <;> assumption
  have hop3 : ∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i) := fun i => (hop.malTsev.2 (z₀ i) (z i)).symm
  have e := Par4.atomsFrom_eq lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ
    tab lens (hpar zs hD hop3) (fun w => htab (zs w)) 1
  simp only [zs, Matrix.cons_val_one, Matrix.cons_val_zero] at e
  rw [atomsFrom_pruneSel lo tl untyped (P := P) tab lens hlens (htab z) _ (hnd z hz),
    atomsFrom_pruneSel lo tl untyped (P := P) tab lens hlens (htab z₀) _ (hnd z₀ h0)] at e
  exact e

include htab hlens hlo hdual hmate hunlo hsd in
/-- **The label of every atom of a term is a label congruence** (Lemmas 12.4, 13.28, 14.36 and 14.37): on a preserved
domain, when the pruned terms at four tuples the fourth of which combines the first three are
keyed jointly, and the untyped selected word of the term, typed from its left lift, is on the domain the selection of a
fixed word at positions whose codes combine. A letter is read by the code of its slot, the position of the selected
word at its place; a reference by the code of the member read for it, which sees the member only at the sorts of the
port, where the members at the combination are fixed by those at the three tuples. -/
theorem labelsFrom_congruent [RT.PrincipalReaders] (hDom : PreservesRelation op 𝔻) {σ' :
    (Fin N → Fin q) → DecoSel RT RT.Perms}
    {z₀ : Fin N → Fin q} {lam : H} (h0 : 𝔻 z₀) (hnd : ∀ z, 𝔻 z → NoDupRef (σ' z))
    (hpar : ∀ zs : Fin 4 → Fin N → Fin q, (∀ w, 𝔻 (zs w)) → (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ lam
        (fun w => pruneSel PT (σ' (zs w))))
    (hgs : ∀ g, g ∈ gs) (hslot : Function.Injective slotVal) (hpair : Function.Injective pairVal)
    (hposR : ∃ (wF : List (Fin RT.letters))
        (posF : (Fin N → Fin q) → (j : Fin wF.length) → Fin (RT.readerCount (wF.get j))),
      (∀ z, 𝔻 z → T.selWord readers hreaders (untypeSel readers untyped hun (DecoSel.den PT (DZ z) (σ' z))) lam =
        selectedAt wF (posF z)) ∧
      ∀ z₁ z₂ z₃, 𝔻 z₁ → 𝔻 z₂ → 𝔻 z₃ → ∀ j,
        posCode hq wF (posF fun x => op (z₁ x) (z₂ x) (z₃ x)) j =
          op (posCode hq wF (posF z₁) j) (posCode hq wF (posF z₂) j) (posCode hq wF (posF z₃) j))
    {j : ℕ} (hj : j < (atomsFrom T untyped tab lens lam (σ' z₀)).length) :
    SymPlGH.Core.LabelCongruence op 𝔻 fun z =>
      (labelsFrom T readers hreaders untyped hun slotVal (memLabR lo tl loT hτ st tw P Γ pairVal gs) tab lens lam
        (σ' z)).getD j dflt := by
  classical
  set A₀ := atomsFrom T untyped tab lens lam (σ' z₀) with hA₀
  have hA : ∀ z, 𝔻 z → atomsFrom T untyped tab lens lam (σ' z) = A₀ := fun z hz =>
    atomsFrom_eq_of_par4 lo tl loT hτ untyped hcount st tw P Γ hq hop pv D₀ κ 𝔻 tab lens htab hlens h0 hnd hpar hz
  let lab' : ℕ → (Fin N → Fin q) → Fin r := fun k z =>
    (labelsFrom T readers hreaders untyped hun slotVal (memLabR lo tl loT hτ st tw P Γ pairVal gs) tab lens lam
      (σ' z)).getD k dflt
  let rds' : List (ℕ × List (Fin r)) := (List.range A₀.length).map fun k =>
    (k, atomValues slotVal (gs.map pairVal) (A₀.getD k ((none, 0, false), 1, 1)).1.1)
  have hrds : ∀ k < A₀.length, rds'.getD k (0, []) =
      (k, atomValues slotVal (gs.map pairVal) (A₀.getD k ((none, 0, false), 1, 1)).1.1) := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simpa [rds'] using hk)]
    simp only [rds', List.getElem_map, List.getElem_range]
  have hT : TermAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab' rds'
      dflt σ' z₀ lam (termTokPerm T untyped tab (σ' z₀) * lam) 0 :=
    ⟨h0, hnd, hpar, rfl, fun z _ k hk => by rw [Nat.zero_add, hrds k hk], fun k hk => by rw [Nat.zero_add, hrds k hk]⟩
  cases hx : (A₀.getD j ((none, 0, false), 1, 1)).1.1 with
  | some a =>
      -- a letter: its slot is the position of the selected word of the term at a fixed place
      obtain ⟨wF, posF, hsel, hcomb⟩ := hposR
      let W : (Fin N → Fin q) → List (SelWord RT) := fun z =>
        wordsAt T readers hreaders untyped hun tab lens PT (DZ z) lam (pruneSel PT (σ' z))
      have hWlen : ∀ z, 𝔻 z → (W z).length = A₀.length := fun z hz => by
        simp only [W]
        rw [length_wordsAt, atomsFrom_pruneSel lo tl untyped (P := P) tab lens hlens (htab z) _ (hnd z hz), hA z hz]
      have hflat : ∀ z, 𝔻 z → (W z).flatten = selectedAt wF (posF z) := fun z hz => by
        simp only [W]
        rw [flatten_wordsAt T readers hreaders untyped hun tab lens PT (DZ z) hlens (htab z) _
          (noDupRef_pruneSel PT _ (hnd z hz)) lam, den_pruneSel, hsel z hz]
      let m := (((W z₀).take j).map List.length).sum
      have hm : ∀ z, 𝔻 z → (((W z).take j).flatten).length = m := fun z hz => by
        rw [List.length_flatten]
        congr 1
        refine List.ext_getElem (by simp only [List.length_map, List.length_take, hWlen z hz, hWlen z₀ h0])
          fun n h₁ h₂ => ?_
        have hn : n < A₀.length := by
          simp only [List.length_map, List.length_take, hWlen z hz] at h₁
          omega
        simp only [List.getElem_map, List.getElem_take]
        rw [← List.getD_eq_getElem (W z) [] (by rw [hWlen z hz]; exact hn),
          ← List.getD_eq_getElem (W z₀) [] (by rw [hWlen z₀ h0]; exact hn)]
        exact length_wordsAt_atom lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal
          gs lab' rds' dflt htab hlens hlo hdual hmate hunlo hsd hT hgs hz hn
      have hpt : ∀ z, 𝔻 z → ∀ y, (W z).getD j [] = [y] →
          ∃ h : m < wF.length, (⟨wF.get ⟨m, h⟩, posF z ⟨m, h⟩⟩ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) = y :=
        fun z hz y hy => by
          have hjW : j < (W z).length := by rw [hWlen z hz]; exact hj
          have hsplit : (W z).flatten = ((W z).take j).flatten ++ ([y] ++ ((W z).drop (j + 1)).flatten) := by
            conv_lhs => rw [← List.take_append_drop j (W z), List.drop_eq_getElem_cons hjW]
            rw [List.flatten_append, List.flatten_cons, ← List.getD_eq_getElem _ [] hjW, hy]
          have e1 : (W z).flatten[m]? = some y := by
            rw [hsplit, List.getElem?_append_right (by rw [hm z hz]), hm z hz, Nat.sub_self]
            rfl
          rw [hflat z hz] at e1
          obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp e1
          have hl' : m < wF.length := by simpa [selectedAt] using hl
          refine ⟨hl', ?_⟩
          rw [← he]
          simp [selectedAt]
      have hlet : ∀ z, 𝔻 z → ∃ s : Fin (RT.readerCount a), lab' j z = slotVal ⟨a, s⟩ ∧ (W z).getD j [] = [⟨a, s⟩] :=
        fun z hz => by
          obtain ⟨s, hl, hw, -⟩ := hT.letter_data lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens
            slotVal pairVal gs lab' rds' dflt htab hlens hz hj hx
          exact ⟨s, hl, hw⟩
      obtain ⟨s₀, -, hw₀⟩ := hlet z₀ h0
      obtain ⟨hmw, -⟩ := hpt z₀ h0 _ hw₀
      refine labelCongruence_of_codes hDom (fun z => posF z ⟨m, hmw⟩)
        (fun p => slotVal ⟨wF.get ⟨m, hmw⟩, p⟩) (fun p p' e => ?_)
        (fun p => Fin.castLE hq (RT.globalSlot (⟨RT.letterSort (wF.get ⟨m, hmw⟩),
          RT.readerSlot (wF.get ⟨m, hmw⟩) p⟩ : Σ s, Fin (RT.slots s))))
        (fun p p' e => ?_) _ (fun z hz => ?_) (fun z₁ z₂ z₃ h₁ h₂ h₃ => hcomb z₁ z₂ z₃ h₁ h₂ h₃ ⟨m, hmw⟩)
      · exact eq_of_heq (Sigma.mk.inj_iff.mp (hslot e)).2
      · exact (RecordDatum.PrincipalReaders.onPrincipal _).bij.1
          (eq_of_heq (Sigma.mk.inj_iff.mp (RT.globalSlot_injective (Fin.castLE_injective hq e))).2)
      · obtain ⟨s, hl, hw⟩ := hlet z hz
        obtain ⟨_, he⟩ := hpt z hz _ hw
        show lab' j z = _
        rw [hl, ← he]
  | none =>
      -- a reference: the member read for it sees the member only at the sorts of the port
      have hjoint : ∀ zs : Fin 4 → Fin N → Fin q, (∀ w, 𝔻 (zs w)) →
          (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
          JointRef lo tl loT hτ st tw P Γ hq hop tab (memLabR lo tl loT hτ st tw P Γ pairVal gs)
            (A₀.getD j ((none, 0, false), 1, 1)) (fun w => lab' j (zs w)) := by
        intro zs hD hop3
        have hj4 := Par4.jointRef_getD lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w))
          untyped hcount κ tab lens hun slotVal (memLabR lo tl loT hτ st tw P Γ pairVal gs) dflt (hpar zs hD hop3)
          (fun w => htab (zs w)) hlens
        have e0 : atomsFrom T untyped tab lens lam (pruneSel PT (σ' (zs 0))) = A₀ := by
          rw [atomsFrom_pruneSel lo tl untyped (P := P) tab lens hlens (htab (zs 0)) _ (hnd _ (hD 0)), hA _ (hD 0)]
        have el : ∀ w, labelsFrom T readers hreaders untyped hun slotVal (memLabR lo tl loT hτ st tw P Γ pairVal gs)
            tab lens lam (pruneSel PT (σ' (zs w))) =
              labelsFrom T readers hreaders untyped hun slotVal (memLabR lo tl loT hτ st tw P Γ pairVal gs) tab lens
                lam (σ' (zs w)) := fun w =>
          labelsFrom_pruneSel lo tl untyped (P := P) tab lens hun slotVal _ hlens (htab (zs w)) _ (hnd _ (hD w)) lam
        simp only [e0, el] at hj4
        exact hj4 j hj hx
      intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
      have ho := hDom a b c ha hb hc
      have ho' := hDom a' b' c' ha' hb' hc'
      set e := A₀.getD j ((none, 0, false), 1, 1) with he
      obtain ⟨i, ν, k, x, hpa, hL, hΓ, hr, hT', hS, hC⟩ := hjoint ![a, b, c, fun i => op (a i) (b i) (c i)]
        (fun w => by fin_cases w <;> assumption) (fun _ => rfl)
      obtain ⟨i', ν', k', x', hpa', hL', hΓ', hr', hT'', hS', hC'⟩ :=
        hjoint ![a', b', c', fun i => op (a' i) (b' i) (c' i)] (fun w => by fin_cases w <;> assumption) (fun _ => rfl)
      have hpa₂ : e.1.2.1 = typedAddr i (portLiftAt T lo P i e.1.2.2 e.2.2) := by
        rw [hpa, portAddrOf_typedAddr lo tl loT hτ P (pv z₀) (D₀ z₀) untyped hcount κ hlo hdual hmate hunlo (htab z₀)]
      have hpa₂' : e.1.2.1 = typedAddr i' (portLiftAt T lo P i' e.1.2.2 e.2.2) := by
        rw [hpa', portAddrOf_typedAddr lo tl loT hτ P (pv z₀) (D₀ z₀) untyped hcount κ hlo hdual hmate hunlo (htab z₀)]
      have hN : addrNode H e.1.2.1 = i := by rw [hpa₂, addrNode_typedAddr]
      have hN' : addrNode H e.1.2.1 = i' := by rw [hpa₂', addrNode_typedAddr]
      have hLf : addrLift H e.1.2.1 = portLiftAt T lo P i e.1.2.2 e.2.2 := by rw [hpa₂, addrLift_typedAddr]
      have hLf' : addrLift H e.1.2.1 = portLiftAt T lo P i' e.1.2.2 e.2.2 := by rw [hpa₂', addrLift_typedAddr]
      -- the pairs of the joint keys qualify at the readings
      have hok : ∀ w, MemberOK lo tl loT hτ st tw P Γ (((e.1.2.1, e.1.2.2), e.2.1), (k w, ν)) (x w) := fun w => by
        refine ⟨hΓ w, ?_, ?_⟩
        · dsimp only
          rw [hN, hLf, hr w]
          exact (typesPort_iff_tw lo st tw P i e.1.2.2 e.2.2 (x 0).right).mp hT'
        · dsimp only
          rw [hN, hLf]
          exact hS w
      have hok' : ∀ w, MemberOK lo tl loT hτ st tw P Γ (((e.1.2.1, e.1.2.2), e.2.1), (k' w, ν')) (x' w) := fun w => by
        refine ⟨hΓ' w, ?_, ?_⟩
        · dsimp only
          rw [hN', hLf', hr' w]
          exact (typesPort_iff_tw lo st tw P i' e.1.2.2 e.2.2 (x' 0).right).mp hT''
        · dsimp only
          rw [hN', hLf']
          exact hS' w
      have hcan := fun w => canonMem_ok lo tl loT hτ st tw P Γ gs (hgs _) (hok w)
      have hcan' := fun w => canonMem_ok lo tl loT hτ st tw P Γ gs (hgs _) (hok' w)
      -- equal labels give the same left parts at the sorts of the port
      have key : ∀ w, lab' j (![a, b, c, fun i => op (a i) (b i) (c i)] w) =
          lab' j (![a', b', c', fun i => op (a' i) (b' i) (c' i)] w) →
          ∀ t ∈ typedDecoWord T lo tl P (addrNode H e.1.2.1) (addrLift H e.1.2.1),
            (x w).left (RT.letterSort (loT t.1)) = (x' w).left (RT.letterSort (loT t.1)) := by
        intro w hw t ht
        have hg := hpair ((hL w).symm.trans (hw.trans (hL' w)))
        rw [((hok w).2.2 t ht).symm, (hcan w).2.2 t ht]
        rw [hg, ← (hcan' w).2.2 t ht, (hok' w).2.2 t ht]
      have h3 : ∀ t ∈ typedDecoWord T lo tl P (addrNode H e.1.2.1) (addrLift H e.1.2.1),
          (x 3).left (RT.letterSort (loT t.1)) = (x' 3).left (RT.letterSort (loT t.1)) := fun t ht =>
        comm4_left_eq hτ hq hop hr hr' hC hC' (key 0 e₁ t ht) (key 1 e₂ t ht) (key 2 e₃ t ht)
      have hc3 : canonMem lo tl loT hτ st tw P Γ gs (((e.1.2.1, e.1.2.2), e.2.1), (k 3, ν)) =
          canonMem lo tl loT hτ st tw P Γ gs (((e.1.2.1, e.1.2.2), e.2.1), (k' 3, ν')) :=
        canonMem_congr lo tl loT hτ st tw P Γ gs (memberOK_iff_of_sorts lo tl loT hτ st tw P Γ fun t ht => by
          rw [(hok 3).2.2 t ht, h3 t ht, ← (hok' 3).2.2 t ht])
      show lab' j (fun i => op (a i) (b i) (c i)) = lab' j (fun i => op (a' i) (b' i) (c' i))
      have l3 := hL 3
      have l3' := hL' 3
      dsimp only [memLabR, memLabOf] at l3 l3'
      exact l3.trans ((congrArg pairVal hc3).trans l3'.symm)

end Term

/-! ## The segment of the terms -/

section Segment

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) {Context : Type} {bits : BitEncoding Context} {q r : ℕ}
  (arity : Context → ℕ) (st : Context → ℕ × ℕ → H × Fin R₀.letters) (tw : Context → ℕ → H)
  (P : Context → DecoProgram) (Γ : Context → Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : (x : Context) → (Fin (arity x) → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (D₀ : (x : Context) → (Fin (arity x) → Fin q) → DecoReading R₀) (κ : Context → ℕ → H)
  (𝔻 : (x : Context) → (Fin (arity x) → Fin q) → Prop)
  (visP : Program ((Context × List (Fin q)) × ℕ) (H × List (Tok RT × (H × H)) × List (Tok RT × (H × H)))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding (liftBits H) (prodBitEncoding (aToksBits RT H) (aToksBits RT H))))
  (tabP : Program Context (List (H × H)) bits (liftTableBits H))
  (lensP : Program Context (List ℕ) bits (listBitEncoding NB))
  (rangeTP : Program Context (List ℕ) bits (listBitEncoding NB))
  (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
  (z0P : Program Context (List (Fin q)) bits (listBitEncoding (finBitEncoding q)))
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (memLabProgram : Program (Context × (((ℕ × Bool) × H) × (RT.Perms × H))) (Fin r)
    (prodBitEncoding bits (memDataBits RT H)) (finBitEncoding r))
  (dflt : Fin r)

variable (htab : ∀ x z, TabReads T untyped (typedDecoProgram T lo tl (P x))
    (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (tabP.run x))
  (hlens : ∀ x a, (lensP.run x).getD a 0 = (typedDecoProgram T lo tl (P x)).len a)
  (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length)
  (z₀ : (x : Context) → Fin (arity x) → Fin q) (hz0 : ∀ x, z0P.run x = List.ofFn (z₀ x))
  (hD0 : ∀ x, 𝔻 x (z₀ x))

set_option quotPrecheck false in
/-- The atoms of the tokens at the reference tuple. -/
local notation "PB" => fun x p => termPbAt T untyped visP tabP lensP x (z0P.run x) p

variable (pairVal : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r) (gs : List (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  (hmemP : ∀ x d, memLabProgram.run (x, d) = memLabOf lo tl loT hτ (st x) (tw x) (P x) (Γ x) gs pairVal d)
  (hlo : ∀ y l, loT (tl y l) = T.lo l (lo y))
  (hdual : ∀ y l, tl (dualLetter y) (T.σ (lo y) * l) = dualLetter (tl y l))
  (hmate : ∀ y, T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hgs : ∀ g, g ∈ gs) (hslot : Function.Injective slotVal) (hpair : Function.Injective pairVal)

set_option quotPrecheck false in
/-- The segment of the terms. -/
local notation "TS" => termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP lensP
    memLabProgram (gs.map pairVal) dflt

include htab hlens hr hz0 hD0 hmemP hlo hdual hmate hunlo hsd hgs hslot hpair in
/-- **The labels of the readings of the segment of the terms are label congruences** (Lemmas 12.4 and 14.36; the
congruence of the term segment in the third segment of the fold): on a preserved domain, when every word node has
facts at which the codes of the reader layers of its input and output selected words combine (`hposN`, the form of
`termTabs_preserved_route`, from `routeVisit_posCodeIn` and `routeVisit_posCodeOut`). -/
theorem termSegment_congruent [RT.PrincipalReaders] (hDom : ∀ x, PreservesRelation op (𝔻 x))
    (S : CouponSignature R₀.letters)
    (hpos : ∀ a, 0 < readers a)
    (hposN : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∃ nd : TermNodeData arity x,
      TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd ∧
      ReadsCombine T S hreaders hpos hq op (𝔻 x) (fun z => untypeSel readers untyped hun
          (DecoSel.den (typedDecoProgram T lo tl (P x)) (tdReading (D₀ x z) loT untyped hcount
            (fun h => (pv x z h).left) (P x) act (κ x)) (nd.σin z))) nd.E.1 (leftLift T.σ nd.E.1 nd.ρ) ∧
        ReadsCombine T S hreaders hpos hq op (𝔻 x) (fun z => untypeSel readers untyped hun
          (DecoSel.den (typedDecoProgram T lo tl (P x)) (tdReading (D₀ x z) loT untyped hcount
            (fun h => (pv x z h).left) (P x) act (κ x)) (nd.σout z))) nd.E.2.1 (leftLift T.σ nd.E.2.1 nd.ρ)) :
    (TS).Congruent op 𝔻 := by
  have hall : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∃ nd : TermNodeData arity x,
      TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd :=
    fun x p hp hw => (hposN x p hp hw).imp fun _ h => h.1
  intro x lv hlv
  rw [termSegment_rdsP_run T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP lensP memLabProgram
    (gs.map pairVal) dflt hr x] at hlv
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hlv
  -- the word node of the atom
  let F : ℕ → List (PreAtom RT H) := fun p => if wordP.run (x, p) then ((PB) x p).2.1 ++ ((PB) x p).2.2 else []
  have hjF : j < ((List.range (rangeTP.run x).length).flatMap F).length := hj
  obtain ⟨k', i, p, hp, hi, hji⟩ := exists_runIndex F (List.range (rangeTP.run x).length) j hjF
  have hpN : k' < (rangeTP.run x).length := by
    by_contra h
    rw [List.getElem?_eq_none (by simpa using h)] at hp
    cases hp
  rw [List.getElem?_eq_getElem (by simpa using hpN), List.getElem_range, Option.some.injEq] at hp
  subst hp
  have hw : wordP.run (x, k') = true := by
    by_contra hw
    simp only [F, hw, ↓reduceIte, List.length_nil] at hi
    omega
  have hi' : i < ((PB) x k').2.1.length + ((PB) x k').2.2.length := by
    simpa only [F, hw, ↓reduceIte, List.length_append] using hi
  have hjb : j = atomBase (fun x p => wordP.run (x, p)) (PB) x k' + i := by
    rw [hji, List.take_range, Nat.min_eq_left hpN.le]
    congr 2
    refine List.map_congr_left fun n _ => ?_
    simp only [F, atomCount]
    split_ifs <;> simp
  obtain ⟨nd, hf, hrIn, hrOut⟩ := hposN x k' hpN hw
  have hPB := termPb_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP z0P htab z₀
    hz0 hD0 hf
  have hm : (fun d => memLabProgram.run (x, d)) = memLabR lo tl loT hτ (st x) (tw x) (P x) (Γ x) pairVal gs :=
    funext (hmemP x)
  -- the label of the atom on the domain is the label of the atom of a term of the node
  have hlab : ∀ z, 𝔻 x z → (TS).lab x j z =
      (labelsFrom T readers hreaders untyped hun slotVal (memLabR lo tl loT hτ (st x) (tw x) (P x) (Γ x) pairVal gs)
          (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ) (nd.σin z) ++
        labelsFrom T readers hreaders untyped hun slotVal (memLabR lo tl loT hτ (st x) (tw x) (P x) (Γ x) pairVal gs)
          (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.2.1 nd.ρ) (nd.σout z)).getD i dflt := fun z hz => by
    rw [termSegment_lab, hjb, termLabels_align lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP
      tabP lensP rangeTP wordP z0P slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall hz hpN hw hi',
      termLabAt_node lo tl loT hτ untyped hcount hun htab slotVal memLabProgram hf hz, hm]
  have hlenIn : ∀ z, 𝔻 x z →
      (labelsFrom T readers hreaders untyped hun slotVal (memLabR lo tl loT hτ (st x) (tw x) (P x) (Γ x) pairVal gs)
        (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ) (nd.σin z)).length =
      (atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ) (nd.σin (z₀ x))).length :=
    fun z hz => by
      rw [length_labelsFrom, (atoms_node_eq lo tl loT hτ untyped hcount hun htab hlens hf (hD0 x) hz).1]
  have hlenOut : ((PB) x k').2.2.length =
      (atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.2.1 nd.ρ) (nd.σout (z₀ x))).length := by
    rw [hPB]
  have hlenIn₀ : ((PB) x k').2.1.length =
      (atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ) (nd.σin (z₀ x))).length := by
    rw [hPB]
  by_cases hin : i < (atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ)
      (nd.σin (z₀ x))).length
  · refine labelCongruence_of_eqOn (labelsFrom_congruent lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq
      hop (pv x) (D₀ x) (κ x) (𝔻 x) (tabP.run x) (lensP.run x) slotVal pairVal gs dflt (htab x) (hlens x) hlo hdual
      hmate hunlo hsd (hDom x) (hD0 x) hf.noDupIn hf.parIn hgs hslot hpair
      ⟨_, combPositions_of_posOfReads T S hreaders hpos hq op (𝔻 x) _ nd.E.1 _ (fun z hz => hf.letIn z hz) hrIn⟩
      hin) (hDom x) (g := id) Function.injective_id fun z hz => ?_
    rw [hlab z hz, List.getD_append _ _ _ _ (by rw [hlenIn z hz]; exact hin)]
    rfl
  · have hout : i - (atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ)
        (nd.σin (z₀ x))).length <
        (atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.2.1 nd.ρ) (nd.σout (z₀ x))).length := by
      omega
    refine labelCongruence_of_eqOn (labelsFrom_congruent lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq
      hop (pv x) (D₀ x) (κ x) (𝔻 x) (tabP.run x) (lensP.run x) slotVal pairVal gs dflt (htab x) (hlens x) hlo hdual
      hmate hunlo hsd (hDom x) (hD0 x) hf.noDupOut hf.parOut hgs hslot hpair
      ⟨_, combPositions_of_posOfReads T S hreaders hpos hq op (𝔻 x) _ nd.E.2.1 _ (fun z hz => hf.letOut z hz) hrOut⟩
      hout) (hDom x) (g := id) Function.injective_id fun z hz => ?_
    rw [hlab z hz, List.getD_append_right _ _ _ _ (by rw [hlenIn z hz]; omega), hlenIn z hz]
    rfl

end Segment

end SymPlGH.Record.Direct
