module

public import SymPlGH.Even.Direct.TD.TDCarriedSlots

/-!
# The cap cancellation at the typed datum

Lemma 14.23 (the cap of the two ends of a ribbon), Lemma 14.34 (the position of a letter is the slot image of
its start variable under the product of the decorations on its path; entering frames are substituted at the cap
that joins the ends), read at the typed datum (Lemmas 14.24, 14.34 and 14.37).

At the cap of the two ends of a ribbon a read pair is a letter `u`, the run `i` of the flipped port, and its dual, the
mirrored run of the port. The two runs are read at the running lifts `l₁` and `l₂ = σ_u l₁`
(`runLift_flip_single`). At a key typed by its lift and the twist of its member, a read reads as a global slot the
image of the start slot `z` of `u` under the list of the member times the decorations of `u`
(Lemmas 14.34 and 14.37, `globalSlot_tdKey`), for `u` and its dual alike (`globalSlots_dualPairTD`).
The lists compose in the twisted
product of Lemma 14.34 and move the sorts by their twists (the list carries the sort `c` to the fixed sort
`λ⁻¹ μ c`, `listHom_fst_sortMap`), and the dual letter read at the lift after the letter has the sort of the letter
(`letterSort_dualRead_td`). So when the carried letter has one slot under the members `m` and `m a⁻¹ b`, the entering
run `a` and the leaving run `b` give it one global slot: `π_(m a⁻¹ b) = π_m π_a⁻¹ π_b` (`listHom_cancel_reads`,
`capPairTD`). This is the cancellation of the four reads of every read pair of a cap (`capCancelR_td`,
`StmtCapCancelR`), at a cap whose read pairs are one letter and whose two ports carry one member per run, as at one
datum (`capCancelR_deco`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Flip

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders]

end Flip

section Lists

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters RT n H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)

/-- Two global slots of one sort with equal slot numbers are equal. -/
theorem globalSlot_ext {p q : Σ s, Fin (RT.slots s)} (h1 : p.1 = q.1) (h2 : (p.2 : ℕ) = q.2) : p = q := by
  obtain ⟨s, j⟩ := p
  obtain ⟨s', j'⟩ := q
  exact sigma_slot_ext h1 h2

/-- **A list moves the sort of a global slot by the sort map of its twist** (Lemma 14.34: the list `α_g A_t`
carries a sort to a sort fixed by the twist, `SlotTwist.sort`). -/
theorem listHom_fst_sortMap (g : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (z : Σ s, Fin (RT.slots s)) :
    (listHom hτ.act hτ.mul g z).1 = hτ.sortMap g.right z.1 := by
  rw [listHom_apply, Equiv.Perm.mul_apply]
  exact hτ.sortMap_spec g.right z

/-- **The four reads of a read pair cancel in global slots** (Lemmas 14.24 and 14.34):
when the images of a global slot `z` under the lists of `m D` and of `m x⁻¹ y D` have one slot number, and those under
the lists of `x D` and of `y D` have one sort, the images under `x D` and `y D` are equal, since
`π_(m x⁻¹ y D) = π_(m x⁻¹) π_(y D)`, `π_(m D) = π_(m x⁻¹) π_(x D)` and `π_(m x⁻¹)` moves the sorts by one
permutation. -/
theorem listHom_cancel_reads (m x y D : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (z : Σ s, Fin (RT.slots s))
    (hval : ((listHom hτ.act hτ.mul (m * D) z).2 : ℕ) = (listHom hτ.act hτ.mul (m * x⁻¹ * y * D) z).2)
    (hsort : (listHom hτ.act hτ.mul (x * D) z).1 = (listHom hτ.act hτ.mul (y * D) z).1) :
    listHom hτ.act hτ.mul (x * D) z = listHom hτ.act hτ.mul (y * D) z := by
  have e1 : listHom hτ.act hτ.mul (m * D) z =
      listHom hτ.act hτ.mul (m * x⁻¹) (listHom hτ.act hτ.mul (x * D) z) := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, show m * x⁻¹ * (x * D) = m * D by group]
  have e2 : listHom hτ.act hτ.mul (m * x⁻¹ * y * D) z =
      listHom hτ.act hτ.mul (m * x⁻¹) (listHom hτ.act hτ.mul (y * D) z) := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, show m * x⁻¹ * (y * D) = m * x⁻¹ * y * D by group]
  have hs : (listHom hτ.act hτ.mul (m * D) z).1 = (listHom hτ.act hτ.mul (m * x⁻¹ * y * D) z).1 := by
    rw [e1, e2, listHom_fst_sortMap hτ, listHom_fst_sortMap hτ (m * x⁻¹), hsort]
  exact (listHom hτ.act hτ.mul (m * x⁻¹)).injective (e1.symm.trans ((globalSlot_ext hs hval).trans e2))

end Lists

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- **The dual letter read at the lift after the letter has the sort of the letter** (the typed dual letter
`tl x̄ (σ_x l) = (tl x l)‾` and the sorts of dual letters), under any members. -/
theorem letterSort_dualRead_td (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (u : DecoLetter) (l : H)
    (g g' : 𝕄) :
    RT.letterSort ((𝓡).sel (T.σ (lo u.1) * l) g' (DecoLetter.dual u)).1 = RT.letterSort ((𝓡).sel l g u).1 := by
  show RT.letterSort (loT (tl (dualLetter u.1) (T.σ (lo u.1) * l))) = RT.letterSort (loT (tl u.1 l))
  rw [I.dual]
  exact I.sortDual _

/-- **The global slot of the letter of a run of one letter** at a typed key (Lemmas 14.34 and 14.37): read
from the lift `l0` under `g`, at a port typed by `l0` times the twist of `g`, it is the image of the global slot of the
start of its label under the list of `g` times its decorations. -/
theorem globalSlot_singleTD (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) {s : ℕ × Bool} {w : DecoLetter}
    (hw : decoWordAt P s.1 s.2 = [w]) (l0 : H) (g : 𝕄)
    (h : TypesPort T lo st (fun h => (pv h).right) P s (l0 * g.right)) :
    ∃ is : Fin (RT.slots (RT.letterSort (T.lo (st w.2.1).1 (st w.2.1).2))),
      is.val = (D₀.start w.2.1 (lo w.1)).val ∧
      (⟨RT.letterSort ((𝓡).sel l0 g w).1, RT.readerSlot _ ((𝓡).sel l0 g w).2⟩ : Σ s, Fin (RT.slots s)) =
        listHom hτ.act hτ.mul (g * decoPairU hτ.act hτ.mul pv w) ⟨_, is⟩ :=
  globalSlot_tdKey T lo tl loT hτ pv D₀ untyped hcount P κ st I s.1 s.2 l0 g 0 w (by rw [hw]; rfl) h

/-- **A letter and its dual read one start slot** (Lemma 14.34; the dual letter keeps the label and the decorations,
and the start of a dual letter is that of the letter): there is a global slot `z` such that every typed read of the
letter `u` of one run, and every typed read of its dual in the other run, is the image of `z` under the list of its
member times the decorations of `u`. -/
theorem globalSlots_dualPairTD (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) {u : DecoLetter}
    {sF sP : ℕ × Bool} (hF : decoWordAt P sF.1 sF.2 = [u]) (hP : decoWordAt P sP.1 sP.2 = [DecoLetter.dual u])
    {l1 : H} {a : 𝕄} (ha : TypesPort T lo st (fun h => (pv h).right) P sF (l1 * a.right)) :
    ∃ z : Σ s, Fin (RT.slots s), ∀ (l0 : H) (g : 𝕄),
      (TypesPort T lo st (fun h => (pv h).right) P sF (l0 * g.right) →
        (⟨RT.letterSort ((𝓡).sel l0 g u).1, RT.readerSlot _ ((𝓡).sel l0 g u).2⟩ : Σ s, Fin (RT.slots s)) =
          listHom hτ.act hτ.mul (g * decoPairU hτ.act hτ.mul pv u) z) ∧
      (TypesPort T lo st (fun h => (pv h).right) P sP (l0 * g.right) →
        (⟨RT.letterSort ((𝓡).sel l0 g (DecoLetter.dual u)).1, RT.readerSlot _ ((𝓡).sel l0 g (DecoLetter.dual u)).2⟩ :
            Σ s, Fin (RT.slots s)) =
          listHom hτ.act hτ.mul (g * decoPairU hτ.act hτ.mul pv u) z) := by
  obtain ⟨is, his, -⟩ := globalSlot_singleTD T lo tl loT hτ pv D₀ untyped hcount P κ st I hF l1 a ha
  refine ⟨⟨_, is⟩, fun l0 g => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨is', his', e⟩ := globalSlot_singleTD T lo tl loT hτ pv D₀ untyped hcount P κ st I hF l0 g h
    exact e.trans (congrArg (⇑(listHom hτ.act hτ.mul (g * decoPairU hτ.act hτ.mul pv u)))
      (sigma_slot_ext rfl (his'.trans his.symm)))
  · obtain ⟨is', his', e⟩ := globalSlot_singleTD T lo tl loT hτ pv D₀ untyped hcount P κ st I hP l0 g h
    have e' : (⟨RT.letterSort ((𝓡).sel l0 g (DecoLetter.dual u)).1, RT.readerSlot _ ((𝓡).sel l0 g
        (DecoLetter.dual u)).2⟩ :
        Σ s, Fin (RT.slots s)) = listHom hτ.act hτ.mul (g * decoPairU hτ.act hτ.mul pv u)
          ⟨RT.letterSort (T.lo (st u.2.1).1 (st u.2.1).2), is'⟩ := e
    have hv : is'.val = is.val := his'.trans ((I.startDual u.2.1 u.1).trans his.symm)
    exact e'.trans (congrArg (⇑(listHom hτ.act hτ.mul (g * decoPairU hτ.act hτ.mul pv u))) (sigma_slot_ext rfl hv))

/-- **The four reads of a read pair of one letter cancel at the typed datum**
(Lemmas 14.24 and 14.34). Let `u` be the letter of the run of the first port, typed at `l₁` with the member `a`, and its
dual the letter of the mirrored run of the second port, typed at `l₂ = σ_u l₁` with the member `b`. If the carried
letter read at its carried lift `tdCl` has one slot under `m` and under `m a⁻¹ b` (the entering run on the first
port), or its dual has one slot under `m` and under `m b⁻¹ a` (the entering run on the second port), then the reads
under `a` at `l₁` and under `b` at `l₂` have one slot. -/
theorem capPairTD (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) {u : DecoLetter} {sF sP : ℕ × Bool}
    (hF : decoWordAt P sF.1 sF.2 = [u]) (hP : decoWordAt P sP.1 sP.2 = [DecoLetter.dual u]) {l1 l2 : H}
    (h21 : l2 = T.σ (lo u.1) * l1) {a b : 𝕄}
    (ha : TypesPort T lo st (fun h => (pv h).right) P sF (l1 * a.right))
    (hb : TypesPort T lo st (fun h => (pv h).right) P sP (l2 * b.right)) (m : 𝕄) :
    ((((𝓡).sel (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ (sF.1, 0, sF.2) m : H) m u).2 : ℕ) =
        ((𝓡).sel (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ (sP.1, 0, sP.2) (m * a⁻¹ * b) : H) (m * a⁻¹ * b)
          (DecoLetter.dual u)).2 →
      (((𝓡).sel l1 a u).2 : ℕ) = ((𝓡).sel l2 b (DecoLetter.dual u)).2) ∧
    ((((𝓡).sel (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ (sP.1, 0, sP.2) m : H) m
          (DecoLetter.dual u)).2 : ℕ) =
        ((𝓡).sel (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ (sF.1, 0, sF.2) (m * b⁻¹ * a) : H) (m * b⁻¹ * a)
          u).2 →
      (((𝓡).sel l2 b (DecoLetter.dual u)).2 : ℕ) = ((𝓡).sel l1 a u).2) := by
  obtain ⟨z, hz⟩ := globalSlots_dualPairTD T lo tl loT hτ pv D₀ untyped hcount P κ st I hF hP ha
  have tF : ∀ g : 𝕄, TypesPort T lo st (fun h => (pv h).right) P sF
      (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ (sF.1, 0, sF.2) g * g.right) := fun g => by
    show TypesPort T lo st (fun h => (pv h).right) P sF (portTwist T lo P κ sF * g.right⁻¹ * g.right)
    rw [inv_mul_cancel_right]
    exact typesPort_portTwist T lo tl loT hτ pv D₀ untyped P κ st I ha
  have tP : ∀ g : 𝕄, TypesPort T lo st (fun h => (pv h).right) P sP
      (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ (sP.1, 0, sP.2) g * g.right) := fun g => by
    show TypesPort T lo st (fun h => (pv h).right) P sP (portTwist T lo P κ sP * g.right⁻¹ * g.right)
    rw [inv_mul_cancel_right]
    exact typesPort_portTwist T lo tl loT hτ pv D₀ untyped P κ st I hb
  have rA := (hz l1 a).1 ha
  have rB := (hz l2 b).2 hb
  have hsort : (listHom hτ.act hτ.mul (a * decoPairU hτ.act hτ.mul pv u) z).1 =
      (listHom hτ.act hτ.mul (b * decoPairU hτ.act hτ.mul pv u) z).1 := by
    rw [← rA, ← rB]
    subst h21
    exact (letterSort_dualRead_td T lo tl loT hτ pv D₀ untyped hcount P κ st I u l1 a b).symm
  refine ⟨fun hyp => ?_, fun hyp => ?_⟩
  · have hval : ((listHom hτ.act hτ.mul (m * decoPairU hτ.act hτ.mul pv u) z).2 : ℕ) =
        (listHom hτ.act hτ.mul (m * a⁻¹ * b * decoPairU hτ.act hτ.mul pv u) z).2 := by
      rw [← (hz _ m).1 (tF m), ← (hz _ (m * a⁻¹ * b)).2 (tP (m * a⁻¹ * b))]
      simpa only [RT.readerSlot_val] using hyp
    have k := congrArg (fun r : Σ s, Fin (RT.slots s) => (r.2 : ℕ))
      (rA.trans ((listHom_cancel_reads hτ m a b _ z hval hsort).trans rB.symm))
    simpa only [RT.readerSlot_val] using k
  · have hval : ((listHom hτ.act hτ.mul (m * decoPairU hτ.act hτ.mul pv u) z).2 : ℕ) =
        (listHom hτ.act hτ.mul (m * b⁻¹ * a * decoPairU hτ.act hτ.mul pv u) z).2 := by
      rw [← (hz _ m).2 (tP m), ← (hz _ (m * b⁻¹ * a)).1 (tF (m * b⁻¹ * a))]
      simpa only [RT.readerSlot_val] using hyp
    have k := congrArg (fun r : Σ s, Fin (RT.slots s) => (r.2 : ℕ))
      (rB.trans ((listHom_cancel_reads hτ m b a _ z hval hsort.symm).trans rA.symm))
    simpa only [RT.readerSlot_val] using k

end TD

end SymPlGH.Record.Direct
