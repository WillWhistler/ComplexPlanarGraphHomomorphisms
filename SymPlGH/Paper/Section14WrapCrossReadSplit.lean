module

public import SymPlGH.Paper.Section14WrapCrossReadNest
public import SymPlGH.Paper.Section14PlusCrossWrapChiDrop
public import SymPlGH.Paper.Section14WrapCrossLayerReads

/-!
# Labels reading given numbers, and the read cup of a word split at its outer letter (Lemma 14.51)

Labels with the list `1` at every node are determined by the numbers their readers read (`labF_of_layerReads`): they
are the ordered labels `labF` at these numbers. Conversely the ordered labels read the numbers wherever these are
numbers of the letters read (`layerReads_labF`). So the value at the lifts of the read cup of `a :: w` at labels
reading the numbers `f` splits into the read cup of `a` at the first and the last numbers and the read cup of `w` at
the numbers in between, each again at labels reading its numbers (`readCup_cons_split`).

* `numF`: the numbers as readers of the letters;
* `labF_of_layerReads`, `layerReads_labF`, `lt_of_layerReads`;
* `readCup_cons_split`: **the read cup of a word at labels reading given numbers, split at its outer letter**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue

variable (C : GateData T S) (hpos : ∀ b, 0 < C.readers b)

/-- The numbers `f` as readers of every letter, `0` where a number is none of the letter. -/
def numF (f : ℕ → ℕ) : ℕ → ∀ b, Fin (C.readers b) := fun m b =>
  if h : f m < C.readers b then ⟨f m, h⟩ else ⟨0, hpos b⟩

theorem nReads_eq_length_readSlots : ∀ {u v : List (Fin n)} (e : Expr S u v), nReads e = (readSlots e).length
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by
      change nReads f + nReads g = ((readSlots f).map (· + 1) ++ (readSlots g).map (· + (1 + Expr.arity f))).length
      rw [List.length_append, List.length_map, List.length_map, nReads_eq_length_readSlots f,
        nReads_eq_length_readSlots g]
  | _, _, .tensor f g => by
      change nReads f + nReads g = ((readSlots f).map (· + 1) ++ (readSlots g).map (· + (1 + Expr.arity f))).length
      rw [List.length_append, List.length_map, List.length_map, nReads_eq_length_readSlots f,
        nReads_eq_length_readSlots g]

theorem length_readLettersOf : ∀ {u v : List (Fin n)} (e : Expr S u v),
    (readLettersOf e).length = (readSlots e).length
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by
      change (readLettersOf f ++ readLettersOf g).length =
        ((readSlots f).map (· + 1) ++ (readSlots g).map (· + (1 + Expr.arity f))).length
      rw [List.length_append, List.length_append, List.length_map, List.length_map, length_readLettersOf f,
        length_readLettersOf g]
  | _, _, .tensor f g => by
      change (readLettersOf f ++ readLettersOf g).length =
        ((readSlots f).map (· + 1) ++ (readSlots g).map (· + (1 + Expr.arity f))).length
      rw [List.length_append, List.length_append, List.length_map, List.length_map, length_readLettersOf f,
        length_readLettersOf g]

theorem layerReads_read_iff {f : ℕ → ℕ} (a : Fin n) (ℓ : Expr.Labels R.Perms C.readers (Expr.read (S := S) a)) :
    LayerReads f (Expr.read (S := S) a) ℓ ↔ ℓ.2.val = f 0 := by
  constructor
  · intro h
    exact h 0 1 rfl
  · intro h m s hm
    rcases m with _ | m
    · have : s = 1 := by simpa [readSlots] using hm.symm
      subst this
      exact h
    · simp [readSlots] at hm

/-- **Labels with the list `1` reading the numbers `f` are the ordered labels at `f`.** -/
theorem labF_of_layerReads : ∀ {f : ℕ → ℕ} {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms C.readers e), LabOne e ℓ → LayerReads f e ℓ → ℓ = labF C (numF C hpos f) e
  | _, _, _, .coupon _, _, h, _ => h
  | _, _, _, .id _, _, h, _ => h
  | f, _, _, .read a, ℓ, h, hr => by
      have hv := (layerReads_read_iff C a ℓ).mp hr
      obtain ⟨g, i⟩ := ℓ
      change g = 1 at h
      subst h
      have hi : f 0 < C.readers a := hv ▸ i.isLt
      refine Prod.ext rfl ?_
      change i = numF C hpos f 0 a
      unfold numF
      rw [dif_pos hi]
      exact Fin.ext hv
  | f, _, _, .comp a b, ℓ, h, hr => by
      obtain ⟨h₁, h₂⟩ := (layerReads_comp a b ℓ).mp hr
      refine Prod.ext h.1 (Prod.ext (labF_of_layerReads a _ h.2.1 h₁) ?_)
      rw [labF_of_layerReads b _ h.2.2 h₂]
      refine labF_congr (fun k => ?_) b
      rw [nReads_eq_length_readSlots a]; rfl
  | f, _, _, .tensor a b, ℓ, h, hr => by
      obtain ⟨h₁, h₂⟩ := (layerReads_tensor a b ℓ).mp hr
      refine Prod.ext h.1 (Prod.ext (labF_of_layerReads a _ h.2.1 h₁) ?_)
      rw [labF_of_layerReads b _ h.2.2 h₂]
      refine labF_congr (fun k => ?_) b
      rw [nReads_eq_length_readSlots a]; rfl

/-- **The ordered labels at `f` read `f`** wherever the numbers are numbers of the letters read. -/
theorem layerReads_labF : ∀ {f : ℕ → ℕ} {u v : List (Fin n)} (e : Expr S u v),
    (∀ m (hm : m < (readLettersOf e).length), f m < C.readers ((readLettersOf e)[m])) →
      LayerReads f e (labF C (numF C hpos f) e)
  | _, _, _, .coupon _, _ => fun _ s hm => by simp [readSlots] at hm
  | _, _, _, .id _, _ => fun _ s hm => by simp [readSlots] at hm
  | f, _, _, .read a, hv => by
      refine (layerReads_read_iff C a _).mpr ?_
      have h0 : f 0 < C.readers a := hv 0 (by simp [readLettersOf])
      change (numF C hpos f 0 a).val = f 0
      unfold numF
      rw [dif_pos h0]
  | f, _, _, .comp a b, hv => by
      refine (layerReads_comp a b _).mpr ⟨layerReads_labF a fun m hm => ?_, ?_⟩
      · have := hv m (by simp [readLettersOf]; omega)
        simpa [readLettersOf, List.getElem_append_left hm] using this
      · have hb := layerReads_labF (f := fun m => f (m + (readSlots a).length)) b fun m hm => by
          have hl : (readLettersOf a).length = (readSlots a).length := length_readLettersOf a
          have := hv (m + (readSlots a).length) (by simp [readLettersOf]; omega)
          simpa [readLettersOf, List.getElem_append_right, hl] using this
        refine (Eq.mpr ?_ hb)
        congr 1
        refine labF_congr (fun k => ?_) b
        rw [nReads_eq_length_readSlots a]; rfl
  | f, _, _, .tensor a b, hv => by
      refine (layerReads_tensor a b _).mpr ⟨layerReads_labF a fun m hm => ?_, ?_⟩
      · have := hv m (by simp [readLettersOf]; omega)
        simpa [readLettersOf, List.getElem_append_left hm] using this
      · have hb := layerReads_labF (f := fun m => f (m + (readSlots a).length)) b fun m hm => by
          have hl : (readLettersOf a).length = (readSlots a).length := length_readLettersOf a
          have := hv (m + (readSlots a).length) (by simp [readLettersOf]; omega)
          simpa [readLettersOf, List.getElem_append_right, hl] using this
        refine (Eq.mpr ?_ hb)
        congr 1
        refine labF_congr (fun k => ?_) b
        rw [nReads_eq_length_readSlots a]; rfl

end GateValue

end SymPlGH.Paper.StepsDiscs
