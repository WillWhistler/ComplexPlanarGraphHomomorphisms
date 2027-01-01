module

public import SymPlGH.Evaluation.Odd.Opened.Joint
public import SymPlGH.Evaluation.Odd.Opened.Restrict
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# The cabled passage of a power of codes

Section 15 (the joint old opening), Lemma 13.19 (the passage of the reference past a carrier).

Codes on finite sets `C i`, `i : Fin k` (the slots of the power), pass a carrier `X` by magic
arrays `P i`. The cabled passage of the power, with labels the tuples `a : ∀ i, C i`, has the
ordered products `cableBlocks P a c = P₀(a₀,c₀) P₁(a₁,c₁) ⋯` as blocks (`cablePass`). When the
blocks of different slots commute (the literal exchange of the slots, natural for the cable), the
cabled passage is again a magic array (`cablePass_magic`), by induction on the slots with
`jointPass_magic` and `reindexPass_magic`. This applies to slots whose blocks commute, as for
slots of different sorts with the literal mixed exchange (Section 15).

`cableBlocks_relabel`: for slots of sorts `sort i` with passages `P (sort i)`, a permutation of the
slots keeping the sorts leaves the blocks unchanged when blocks of different slots commute.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Opened

open Matrix SymPlGH.CopyPartition

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The ordered product of the blocks of the slots. -/
def cableBlocks {k : ℕ} {C : Fin k → Type} (P : ∀ i, Matrix (X × C i) (C i × X) ℂ)
    (a c : ∀ i, C i) : Matrix X X ℂ :=
  (List.ofFn fun i => passageBlock (P i) (a i) (c i)).prod

/-- The cabled passage of the power, with labels the tuples. -/
def cablePass {k : ℕ} {C : Fin k → Type} (P : ∀ i, Matrix (X × C i) (C i × X) ℂ) :
    Matrix (X × (∀ i, C i)) ((∀ i, C i) × X) ℂ :=
  fun ya cz => cableBlocks P ya.2 cz.1 ya.1 cz.2

/-- The blocks of the cabled passage are the products of the blocks. -/
theorem passageBlock_cablePass {k : ℕ} {C : Fin k → Type} (P : ∀ i, Matrix (X × C i) (C i × X) ℂ)
    (a c : ∀ i, C i) : passageBlock (cablePass P) a c = cableBlocks P a c := rfl

/-- The cable blocks of `k + 1` passages are the first block times the cable blocks of the rest. -/
theorem cableBlocks_succ {k : ℕ} {C : Fin (k + 1) → Type} (P : ∀ i, Matrix (X × C i) (C i × X) ℂ)
    (a c : ∀ i, C i) :
    cableBlocks P a c = passageBlock (P 0) (a 0) (c 0) *
      cableBlocks (fun i => P i.succ) (fun i => a i.succ) (fun i => c i.succ) := by
  simp only [cableBlocks, List.ofFn_succ, List.prod_cons]

/-- The cabled passage at `k + 1` slots is the joint passage of the first slot with the cable of
the others, relabelled by `Fin.consEquiv`. -/
theorem cablePass_succ {k : ℕ} {C : Fin (k + 1) → Type} [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (P : ∀ i, Matrix (X × C i) (C i × X) ℂ) :
    cablePass P = reindexPass (Fin.consEquiv C).symm
      (jointPass (P 0) (cablePass (fun i => P i.succ))) := by
  ext ⟨y, a⟩ ⟨c, z⟩
  change cableBlocks P a c y z = _
  rw [cableBlocks_succ]
  rfl

/-- **(for Lemma 15.17), the cabled passage is magic.** -/
theorem cablePass_magic : ∀ {k : ℕ} {C : Fin k → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (P : ∀ i, Matrix (X × C i) (C i × X) ℂ), (∀ i, CheckerboardBlockProjections (P i)) →
    (∀ i j, i ≠ j → ∀ a c a' c', passageBlock (P i) a c * passageBlock (P j) a' c' =
      passageBlock (P j) a' c' * passageBlock (P i) a c) →
    CheckerboardBlockProjections (cablePass P)
  | 0, C, _, _, P, _, _ => by
    have one : ∀ a c : ∀ i : Fin 0, C i, passageBlock (cablePass P) a c = 1 := by
      intro a c; rw [passageBlock_cablePass]; simp [cableBlocks]
    have uniq : ∀ a c : ∀ i : Fin 0, C i, a = c := fun a c => funext fun i => i.elim0
    refine ⟨fun a c => ?_, fun a x z => ?_, fun x a c => ?_, fun a => ?_, fun x => ?_⟩
    · rw [one]; exact isHermitian_one
    · simp [one, uniq x z]
    · simp [one, uniq a c]
    · simp only [one]
      have : Fintype.card (∀ i : Fin 0, C i) = 1 := Fintype.card_eq_one_iff.mpr ⟨a, fun b => uniq b a⟩
      rw [Finset.sum_const, Finset.card_univ, this, one_smul]
    · simp only [one]
      have : Fintype.card (∀ i : Fin 0, C i) = 1 := Fintype.card_eq_one_iff.mpr ⟨x, fun b => uniq b x⟩
      rw [Finset.sum_const, Finset.card_univ, this, one_smul]
  | k + 1, C, _, _, P, magic, comm => by
    rw [cablePass_succ]
    apply reindexPass_magic
    apply jointPass_magic (magic 0)
    · exact cablePass_magic (fun i => P i.succ) (fun i => magic i.succ)
        (fun i j hij a c a' c' => comm i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) a c a' c')
    · intro a c b d
      rw [passageBlock_cablePass]
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact comm 0 i.succ (Fin.succ_ne_zero i).symm a c (b i) (d i)

section Sorted

variable {k : ℕ} {sort : Fin k → Bool} {Y : Bool → Type} [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
  {P : ∀ s, Matrix (X × Y s) (Y s × X) ℂ}

/-- The blocks of a passage are unchanged by transport along an equality of sorts. -/
theorem passageBlock_cast {s s' : Bool} (h : s = s') (x y : Y s) :
    passageBlock (P s') (h ▸ x) (h ▸ y) = passageBlock (P s) x y := by
  subst h; rfl

end Sorted

end SymPlGH.Evaluation.Odd.Opened
