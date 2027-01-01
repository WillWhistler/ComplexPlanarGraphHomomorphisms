module

public import SymPlGH.Even.Direct.Lifted.LiftedCouponState

/-!
# The reader layer of a row at the lifts

Lemma 14.34, read at the lifts.

The carried positions of the reader layer of a row read at a right lift carry the lifts of their letters, every port
read from its left lift, the last port ending at the right lift (`rowCarriedLL`, as `carriedAt` on the segments of the
row, `map_fst_rowCarriedLL`). When every entry holds the slot of its decorated letter at the lift of its letter, the
block of the tuple after `base` is the slot tuple of the row read at the lifts (`take_drop_selTurns_rowDenL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] (mr : MemberReading R₀ RT)
  (P : DecoProgram) (outP : CExpr R₀.signature → H) (addr : ℕ → ℕ) (pl : H → ℕ × Bool → mr.Lift)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **The carried positions of the reader layer of a row read at a right lift with the lifts of their letters**: the
port whose right end is at `λ` read from its left lift `pl λ q`, the last port ending at the right lift, the reader
variables counted from `base` over the row. -/
def rowCarriedLL (ρ : H) : ℕ → List (ℕ × Bool) → List (List AccTerm) →
    List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × mr.Lift)
  | _, [], _ => []
  | _, _ :: _, [] => []
  | base, q :: row, ms :: mss =>
      mr.carriedAtL P (pl (permLift (rowPermL outP addr row) ρ) q) base (portSegsAt segsAt addr q) ms ++
        rowCarriedLL ρ (base + (letterRefs P (portSegsAt segsAt addr q) ms).length) row mss

/-- The positions of the carried layer of a row, in closed form. -/
theorem map_fst_rowCarriedLL (ρ : H) : ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    List.Forall₂ (fun q ms => (portSegsAt segsAt addr q).length = ms.length) row mss →
    (rowCarriedLL mr P outP addr pl segsAt ρ base row mss).map Prod.fst =
      carriedAt P base (row.flatMap (portSegsAt segsAt addr)) mss.flatten
  | _, [], [], .nil => by simp [rowCarriedLL, carriedAt, letterRefs]
  | base, q :: row, ms :: mss, .cons h t => by
      rw [rowCarriedLL, List.map_append, mr.map_fst_carriedAtL P _ base (portSegsAt segsAt addr q) ms,
        map_fst_rowCarriedLL ρ _ row mss t, List.flatMap_cons, List.flatten_cons]
      unfold carriedAt
      rw [show letterRefs P (portSegsAt segsAt addr q ++ row.flatMap (portSegsAt segsAt addr)) (ms ++ mss.flatten) =
          letterRefs P (portSegsAt segsAt addr q) ms ++
            letterRefs P (row.flatMap (portSegsAt segsAt addr)) mss.flatten by
        simp [letterRefs, List.zipWith_append h], List.mapIdx_append]
      congr 1
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_mapIdx]
      congr 2
      omega

/-- **The reader layer of a row reads the row at the lifts** (as `take_drop_selTurns_row_reading`, read at the lifts):
when every entry holds the slot of its decorated letter at the lift of its letter, the block of the tuple after `base`
is the slot tuple of the row read at the lifts. -/
theorem take_drop_selTurns_rowDenL {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (ev : AccTerm → mr.M) (ρ : H)
    (y : List (Fin d)) : ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    List.Forall₂ (fun q ms => (portSegsAt segsAt addr q).length = ms.length) row mss →
    base + (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ row mss ev).length ≤ y.length →
    (∀ p ∈ rowCarriedLL mr P outP addr pl segsAt ρ base row mss, ∃ t',
      (decoWordAt P p.1.2.1.1 p.1.2.1.2.2)[p.1.2.1.2.1]? = some t' ∧
        slotVal y p.1.2.2 = ((mr.sel p.2 (ev p.1.1) t').2 : ℕ)) →
    (y.drop base).take (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ row mss ev).length =
      selTurns hr (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ row mss ev)
  | _, [], [], .nil, _, _ => rfl
  | base, q :: row, ms :: mss, .cons h t, hlen, hy => by
      simp only [rowDenL, runSel_eq_segSel, List.length_append] at hlen ⊢
      have hq : (mr.den P (pl (permLift (rowPermL outP addr row) ρ) q)
          ((segSel (R := R₀) (portSegsAt segsAt addr q) ms).map ev)).length =
          (letterRefs P (portSegsAt segsAt addr q) ms).length :=
        (mr.length_letterRefs_reading P ev _ (portSegsAt segsAt addr q) ms).symm
      rw [List.take_add, List.drop_drop, selTurns_append]
      congr 1
      · exact mr.take_drop_selTurns_reading P hr ev y _ base (portSegsAt segsAt addr q) ms h (by omega)
          fun p hp => hy p (by rw [rowCarriedLL]; exact List.mem_append_left _ hp)
      · rw [hq]
        exact take_drop_selTurns_rowDenL hr ev ρ y _ row mss t (by omega)
          fun p hp => hy p (by rw [rowCarriedLL]; exact List.mem_append_right _ hp)

/-- **The row read at the lifts has the typed letters of its word**, from the left lift of the row, when every port
read from the left lift of its right end `λ` has the typed word of its letters at its left lift. -/
theorem letters_rowDenL (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
    (houtP : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (ev : AccTerm → mr.M) (ρ : H) :
    ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    List.Forall₂ (fun q ms => (portSegsAt segsAt addr q).length = ms.length) row mss →
    (∀ q ∈ row, ∀ (lam : H) (ms : List AccTerm), (portSegsAt segsAt addr q).length = ms.length →
      SelWord.letters (mr.den P (pl lam q) ((segSel (R := R₀) (portSegsAt segsAt addr q) ms).map ev)) =
        T.word ((portWordAt ws (portAt addr q)).map X.letterOf) (permLift (portPermL outP addr q) lam)) →
    SelWord.letters (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ row mss ev) =
      T.word ((rowWord ws addr row).map X.letterOf) (permLift (rowPermL outP addr row) ρ)
  | [], [], .nil, _ => by simp [rowDenL, SelWord.letters, rowWord, LiftedLetters.word]
  | q :: row, ms :: mss, .cons h t, hSL => by
      have hq : portPermL outP addr q = wordPerm T.σ ((portWordAt ws (portAt addr q)).map X.letterOf) := by
        rw [portPermL, houtP]; rfl
      have e : ∀ a b : SelWord RT, SelWord.letters (a ++ b) = a.letters ++ b.letters := fun a b => by
        simp [SelWord.letters]
      simp only [rowDenL, runSel_eq_segSel]
      rw [e, hSL q List.mem_cons_self _ ms h, letters_rowDenL T X ws houtP ev ρ row mss t
        fun q' hq' => hSL q' (List.mem_cons_of_mem _ hq'), rowWord_cons, List.map_append,
        LiftedLetters.word_append, rowPermL]
      congr 2
      · simp only [permLift, mul_inv_rev, mul_assoc]
      · rw [← hq]
        simp only [permLift, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Every carried position of a reader layer is at a letter of its decorated word. -/
theorem exists_letter_of_mem_carriedAtL : ∀ (l0 : mr.Lift) (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ))
    (ms : List AccTerm), ∀ p ∈ mr.carriedAtL P l0 base l ms,
      ∃ t', (decoWordAt P p.1.2.1.1 p.1.2.1.2.2)[p.1.2.1.2.1]? = some t'
  | _, _, [], _, p, hp => by simp [MemberReading.carriedAtL] at hp
  | _, _, _ :: _, [], p, hp => by simp [MemberReading.carriedAtL] at hp
  | l0, base, s :: l, m :: ms, p, hp => by
      rw [MemberReading.carriedAtL] at hp
      rcases List.mem_append.mp hp with h | h
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
        have hj' : j < (decoWordAt P s.1 s.2.1).length := by
          rw [length_decoWordAt]; exact List.mem_range.mp hj
        exact ⟨_, List.getElem?_eq_getElem hj'⟩
      · exact exists_letter_of_mem_carriedAtL _ _ l ms p h

/-- Every carried position of the reader layer of a row is at a letter of its decorated word. -/
theorem exists_letter_of_mem_rowCarriedLL (ρ : H) : ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    ∀ p ∈ rowCarriedLL mr P outP addr pl segsAt ρ base row mss,
      ∃ t', (decoWordAt P p.1.2.1.1 p.1.2.1.2.2)[p.1.2.1.2.1]? = some t'
  | _, [], _, p, hp => by simp [rowCarriedLL] at hp
  | _, _ :: _, [], p, hp => by simp [rowCarriedLL] at hp
  | base, q :: row, ms :: mss, p, hp => by
      rw [rowCarriedLL] at hp
      rcases List.mem_append.mp hp with h | h
      · exact exists_letter_of_mem_carriedAtL mr P _ base _ ms p h
      · exact exists_letter_of_mem_rowCarriedLL ρ _ row mss p h

/-- **The reader layer of a row holds the slots of its letters at their lifts** when every carried position of the row
holds (`Crv`), every carried position reads the slot of its variable at its carried lift `cl` (as `CarriedSlotsL`),
and the carried lift of every position of the row is the lift of its letter (as `SlotLinks`). -/
theorem rowSlots_of_carried {d : ℕ} (ev : AccTerm → mr.M) (ρ : H) (y : List (Fin d)) (base : ℕ)
    (row : List (ℕ × Bool)) (mss : List (List AccTerm))
    (hl : List.Forall₂ (fun q ms => (portSegsAt segsAt addr q).length = ms.length) row mss)
    (cl : ℕ × ℕ × Bool → mr.M → mr.Lift) (Crv : (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
    (hC : ∀ (t : ℕ × ℕ × Bool) (i : ℕ) (g : mr.M) (u : DecoLetter), Crv t i g →
      (decoWordAt P t.1 t.2.2)[t.2.1]? = some u → ((mr.sel (cl t g) g u).2 : ℕ) = slotVal y i)
    (hCr : ∀ e ∈ carriedAt P base (row.flatMap (portSegsAt segsAt addr)) mss.flatten, Crv e.2.1 e.2.2 (ev e.1))
    (hlink : ∀ p ∈ rowCarriedLL mr P outP addr pl segsAt ρ base row mss, ∀ t',
      (decoWordAt P p.1.2.1.1 p.1.2.1.2.2)[p.1.2.1.2.1]? = some t' →
        ((mr.sel (cl p.1.2.1 (ev p.1.1)) (ev p.1.1) t').2 : ℕ) = (mr.sel p.2 (ev p.1.1) t').2) :
    ∀ p ∈ rowCarriedLL mr P outP addr pl segsAt ρ base row mss, ∃ t',
      (decoWordAt P p.1.2.1.1 p.1.2.1.2.2)[p.1.2.1.2.1]? = some t' ∧
        slotVal y p.1.2.2 = ((mr.sel p.2 (ev p.1.1) t').2 : ℕ) := by
  intro p hp
  obtain ⟨t', ht'⟩ := exists_letter_of_mem_rowCarriedLL mr P outP addr pl segsAt ρ base row mss p hp
  have hp1 : p.1 ∈ carriedAt P base (row.flatMap (portSegsAt segsAt addr)) mss.flatten := by
    rw [← map_fst_rowCarriedLL mr P outP addr pl segsAt ρ base row mss hl]
    exact List.mem_map_of_mem hp
  exact ⟨t', ht', ((hC _ _ _ t' (hCr p.1 hp1) ht').symm.trans (hlink p hp t' ht'))⟩

/-- **The output layer of a coupon holds the slots of the row read at the lifts** (Lemma 14.34 at the lifts):
when its output is the word of its row, every port has the typed word of its letters at its left lift and every
carried position of the row holds the slot of its letter at its lift. -/
theorem slotsOf_rowDenL (T : LiftedLetters RT R₀.letters H)
    (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
    (X : CompressedExpansion R₀.signature) (ws : WordProgram)
    (houtP : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (ev : AccTerm → mr.M) (ρ : H) (y : List (Fin d))
    (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)) (u : List (Fin R₀.letters))
    (hu : u = (rowWord ws addr row).map X.letterOf)
    (hl : List.Forall₂ (fun q ms => (portSegsAt segsAt addr q).length = ms.length) row mss)
    (hSL : ∀ q ∈ row, ∀ (lam : H) (ms : List AccTerm), (portSegsAt segsAt addr q).length = ms.length →
      SelWord.letters (mr.den P (pl lam q) ((segSel (R := R₀) (portSegsAt segsAt addr q) ms).map ev)) =
        T.word ((portWordAt ws (portAt addr q)).map X.letterOf) (permLift (portPermL outP addr q) lam))
    (hylen : base + (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ row mss ev).length ≤ y.length)
    (hy : ∀ p ∈ rowCarriedLL mr P outP addr pl segsAt ρ base row mss, ∃ t',
      (decoWordAt P p.1.2.1.1 p.1.2.1.2.2)[p.1.2.1.2.1]? = some t' ∧
        slotVal y p.1.2.2 = ((mr.sel p.2 (ev p.1.1) t').2 : ℕ)) :
    SlotsOf (ls := u)
      ((y.drop base).take (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ row mss ev).length)
      (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ row mss ev) := by
  rw [take_drop_selTurns_rowDenL mr P outP addr pl segsAt hr ev ρ y base row mss hl hylen hy]
  have hlet := letters_rowDenL mr P outP addr pl segsAt T X ws houtP ev ρ row mss hl hSL
  rw [← hu] at hlet
  exact slotsOf_selTurns T hreaders hr u _ _ hlet

end SymPlGH.Record.Direct
