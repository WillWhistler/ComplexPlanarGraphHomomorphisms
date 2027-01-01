module

public import SymPlGH.Even.Direct.Route.RouteVisitRowsL
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStripGate
public import SymPlGH.Evaluation.Odd.Record.WordClassesRestrict

/-!
# The native facts of the island cores of the route

Lemmas 14.32, 14.36 and 14.37, read in the
labelled frame of Section 14.

At an island core of the route the facts of the pair test at the enlarged ports (`CoreNative`) hold with the columns
reached at the lifts, the visible classes of the lifts, and the image of the columns and the diagonal of the word
subdivisions (`stripColMap`, `stripDiag`) (`RouteIslandC.routeCoreNative_island`): the rows of every reached visit
are those of the probe evaluator at the lifts (`routeVisitRows_of_eval`, the right lift of a visit as its typed
lift), reached is constant on the visible classes (`LoopCaps.visibleClasses_reached_const`), and the word
subdivisions satisfy the identity of Lemma 14.32 at the gates of the island cores
(`RouteIslandC.routeCore_strip_island`); these are the inputs of `routeCoreNative`.

At a word subdivision the slots of the ends of the typed output selected word are the codes of its readers
(`RouteStripRows.readLabels`): the read gate of the word ends in reader layers on its far and dual words, a reader
outputs the slot of its label, and the far word passes the identity around the child after a move by the top label of
the child (`LiftedLetters.readComp_slots`, from `LiftedLetters.pos_outSelL_readComp`); the reader slots of the labels
of the node are the far readers, then the dual readers (`encode_readComp`, `stripFarPos`, `stripDualPos`). Where those
slots are places of a code list of the labels, the ends are coordinates of the tuple
(`RouteStripRows.readLabels_tuple`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

/-! ## The slots of the readers of a selected word -/

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (readsOn readsSlots length_readsSlots readsSlots_spec)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

namespace LiftedLetters

end LiftedLetters

variable {S : CouponSignature n} {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **The code of the labels of a layer of readers at its reader slots is the slot of each reader.** -/
theorem encode_readsSlotsL : ∀ (ls : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) ls))
    (k p : ℕ), (readsSlots ls)[k]? = some p →
      ∃ t : Fin d, (Expr.encode code hr (readsOn ls) ℓ)[p]? = some t ∧ t.val = LiftedLetters.readsPosL readers ls ℓ k
  | [], _, k, p, h => by simp [readsSlots] at h
  | a :: w, ℓ, 0, p, h => by
      simp only [readsSlots, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨Expr.readerLetter hr ℓ.2.1.2, rfl, rfl⟩
  | a :: w, ℓ, k + 1, p, h => by
      simp only [readsSlots, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      obtain ⟨t, ht, hv⟩ := encode_readsSlotsL w ℓ.2.2 k p' hp'
      exact ⟨t, ht, hv⟩

namespace LiftedLetters

/-- **A selected word at a lift has the slots of the selected word.** -/
theorem selWord_val : ∀ (tw : TSel readers) (l : H) (k : ℕ) (x : Σ b : Fin R.letters, Fin (R.readerCount b)),
    (T.selWord readers hreaders tw l)[k]? = some x → x.2.val = tw.pos k
  | [], _, _, _, h => by simp [selWord] at h
  | ⟨a, i⟩ :: tw, l, 0, x, h => by
      simp only [selWord, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [TSel.pos]
  | ⟨a, i⟩ :: tw, l, k + 1, x, h => by
      simp only [selWord, List.getElem?_cons_succ] at h
      rw [selWord_val tw _ k x h]
      simp [TSel.pos]

end LiftedLetters

/-- **The slots of a layer of readers are slots of its letters.** -/
theorem readsPosL_lt : ∀ (ls : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) ls)) (k : ℕ),
    k < ls.length → ∃ a, ls[k]? = some a ∧ LiftedLetters.readsPosL readers ls ℓ k < readers a
  | [], _, k, hk => absurd hk (by simp)
  | a :: _, ℓ, 0, _ => ⟨a, rfl, ℓ.2.1.2.isLt⟩
  | _ :: w, ℓ, k + 1, hk => readsPosL_lt w ℓ.2.2 k (by simpa using hk)

/-- **Moving back a moved position**: at a letter of the word where the position is a slot, the slot of the moved
position moved back by `h⁻¹` on the sort of the letter is the position. -/
theorem movePos_inv (h : R.Perms) : ∀ (u : List (Fin R.letters)) (p : ℕ → ℕ) (k : ℕ)
    (x : Σ b : Fin R.letters, Fin (R.readerCount b)), u[k]? = some x.1 → p k < R.readerCount x.1 →
      x.2.val = R.movePos h u p k → ((R.readerAct h⁻¹ x.1) x.2).val = p k
  | [], _, _, _, hu, _, _ => by simp at hu
  | a :: _, p, 0, ⟨b, j⟩, hu, hp, hx => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      subst hu
      simp only [RecordDatum.movePos, RecordDatum.moveAt, hp, dite_true] at hx
      have hj : j = R.readerAct h a ⟨p 0, hp⟩ := Fin.ext hx
      rw [hj]
      simp [Pi.inv_apply]
  | _ :: u, p, k + 1, x, hu, hp, hx => movePos_inv h u (fun j => p (j + 1)) k x hu hp hx

/-- **The code positions of the readers of a read composite**: in the labels of a node followed by reader layers on the
outer words of its output and then by the identities of those words around a child, when the node has no readers,
the first reader slots are those of the far readers and the next those of the dual readers, and the code of the labels
there is the slot of each reader. -/
theorem encode_readComp {Q u₁ u₂ u₃ Y : List (Fin n)} (G : Expr S Q (u₁ ++ (u₂ ++ u₃))) (C : Expr S u₂ Y)
    (hG : readSlots G = [])
    (ℓ : Expr.Labels R.Perms readers (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
      (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃))))) :
    (∀ k < u₁.length, ∃ t : Fin d, (Expr.encode code hr _ ℓ)[((readSlots (Expr.comp (Expr.comp G
        (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))))
        (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))))[k]?).getD 0]? = some t ∧
      t.val = LiftedLetters.readsPosL readers u₁ ℓ.2.1.2.2.2.1 k) ∧
    (∀ j < u₃.length, ∃ t : Fin d, (Expr.encode code hr _ ℓ)[((readSlots (Expr.comp (Expr.comp G
        (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))))
        (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))))[u₁.length + j]?).getD 0]? = some t ∧
      t.val = LiftedLetters.readsPosL readers u₃ ℓ.2.1.2.2.2.2.2.2 j) := by
  have he : Expr.encode code hr _ ℓ = code ℓ.1 :: ((code ℓ.2.1.1 :: (Expr.encode code hr G ℓ.2.1.2.1 ++
      (code ℓ.2.1.2.2.1 :: (Expr.encode code hr (readsOn u₁) ℓ.2.1.2.2.2.1 ++ (code ℓ.2.1.2.2.2.2.1 ::
        ([code ℓ.2.1.2.2.2.2.2.1] ++ Expr.encode code hr (readsOn u₃) ℓ.2.1.2.2.2.2.2.2)))))) ++
      Expr.encode code hr _ ℓ.2.2) := rfl
  have hs : readSlots (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))))
      (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))) =
      ((readsSlots u₁).map (fun p => p + 1 + (1 + Expr.arity G) + 1) ++
        (readsSlots u₃).map (fun p => p + (1 + 1) + (1 + Expr.arity (readsOn (S := S) u₁)) +
          (1 + Expr.arity G) + 1)) ++ (readSlots (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))).map
            (· + (1 + Expr.arity (Expr.comp G (Expr.tensor (readsOn u₁)
              (Expr.tensor (Expr.id u₂) (readsOn u₃)))))) := by
    simp only [readSlots, hG, readSlots_readsOn, List.map_nil, List.nil_append, List.map_append, List.map_map]
    rfl
  have hl₁ := length_readsSlots u₁
  have hl₃ := length_readsSlots u₃
  refine ⟨fun k hk => ?_, fun j hj => ?_⟩
  · obtain ⟨p, hp⟩ : ∃ p, (readsSlots u₁)[k]? = some p :=
      ⟨_, List.getElem?_eq_getElem (by rw [hl₁]; exact hk)⟩
    have hpb : p < Expr.arity (readsOn (S := S) u₁) := (readsSlots_spec u₁).2 p (List.mem_of_getElem? hp)
    have hk' : (readSlots (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
        (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))))[k]? =
        some (p + 1 + (1 + Expr.arity G) + 1) := by
      rw [hs, List.getElem?_append_left (by simp [hl₁, hl₃]; omega),
        List.getElem?_append_left (by simp [hl₁]; omega), List.getElem?_map, hp]
      rfl
    rw [hk', Option.getD_some, he, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp [Expr.length_encode]; omega),
      show p + 1 + (1 + Expr.arity G) = p + 1 + Expr.arity G + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp [Expr.length_encode]), Expr.length_encode, Nat.add_sub_cancel,
      List.getElem?_cons_succ, List.getElem?_append_left (by rw [Expr.length_encode]; exact hpb)]
    exact encode_readsSlotsL code hr u₁ _ k p hp
  · obtain ⟨p, hp⟩ : ∃ p, (readsSlots u₃)[j]? = some p :=
      ⟨_, List.getElem?_eq_getElem (by rw [hl₃]; exact hj)⟩
    have hpb : p < Expr.arity (readsOn (S := S) u₃) := (readsSlots_spec u₃).2 p (List.mem_of_getElem? hp)
    have hj' : (readSlots (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
        (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))))[
          u₁.length + j]? =
        some (p + (1 + 1) + (1 + Expr.arity (readsOn (S := S) u₁)) + (1 + Expr.arity G) + 1) := by
      rw [hs, List.getElem?_append_left (by simp [hl₁, hl₃]; omega),
        List.getElem?_append_right (by simp [hl₁]), List.length_map, hl₁, Nat.add_sub_cancel_left,
        List.getElem?_map, hp]
      rfl
    rw [hj', Option.getD_some, he, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp [Expr.length_encode]; omega),
      show p + (1 + 1) + (1 + Expr.arity (readsOn (S := S) u₁)) + (1 + Expr.arity G) =
        p + (1 + 1) + (1 + Expr.arity (readsOn (S := S) u₁)) + Expr.arity G + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (by simp [Expr.length_encode]),
      Expr.length_encode, Nat.add_sub_cancel,
      show p + (1 + 1) + (1 + Expr.arity (readsOn (S := S) u₁)) =
        p + (1 + 1) + Expr.arity (readsOn (S := S) u₁) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (by simp [Expr.length_encode]),
      Expr.length_encode, Nat.add_sub_cancel, show p + (1 + 1) = p + 1 + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel]
    exact encode_readsSlotsL code hr u₃ _ j p hp

namespace LiftedLetters

/-- **The letters of a word at a lift are typed letters of the word.** -/
theorem word_getElem : ∀ (u : List (Fin n)) (l : H) (k : ℕ) (a : Fin n), u[k]? = some a →
    ∃ l', (T.word u l)[k]? = some (T.lo l' a)
  | [], _, _, _, h => by simp at h
  | b :: _, l, 0, a, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨l, rfl⟩
  | b :: u, l, k + 1, a, h => word_getElem u (T.σ b * l) k a h

variable {R₀ : RecordDatum L} (T₀ : LiftedLetters R R₀.letters H) {readers₀ : Fin R₀.letters → ℕ}
  {hreaders₀ : ∀ l a, R.readerCount (T₀.lo l a) = readers₀ a}
  (couponOutL : H → Fin R₀.signature.coupons → R.Perms → TSel readers₀ → TSel readers₀)

/-- **The slots of the ends of the output of a read composite are the codes of its readers**
(Lemmas 14.34 and 14.37): in the selected word at the lifts of the output selected word of a node without readers
followed by reader layers on the outer words of its output and by the identities of those words around a child, read
from an input selected word, the `k`-th far slot moved back by the top label of the child with the dual identity is
the code of the `k`-th far reader, and the `k`-th dual slot from the outside is the code of the reader of that dual
letter, at the reader slots of the labels (the far readers first, then the dual readers). -/
theorem readComp_slots
    (couponLetters : ∀ ρ k g (tu : TSel readers₀), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    {Q u₁ u₂ u₃ Y : List (Fin R₀.letters)} (G : Expr R₀.signature Q (u₁ ++ (u₂ ++ u₃))) (hG : readSlots G = [])
    (C : Expr R₀.signature u₂ Y) (ρ : H)
    (ℓ : Expr.Labels R.Perms readers₀ (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
      (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))))
    (tu : TSel readers₀) (htu : tu.letters = Q) (hl₃ : u₃.length = u₁.length)
    {d₁ : ℕ} (code₁ : R.Perms ↪ Fin d₁) (hr₁ : ∀ a, readers₀ a ≤ d₁) (k : ℕ) (hk : k < u₁.length) :
    ∃ x y c c', ((T₀.selWord readers₀ hreaders₀ (T₀.outSelL readers₀ hreaders₀ couponOutL ρ _ ℓ tu)
        (leftLift T₀.σ (T₀.outSelL readers₀ hreaders₀ couponOutL ρ _ ℓ tu).letters ρ)).take u₁.length)[k]? =
          some x ∧
      ((T₀.selWord readers₀ hreaders₀ (T₀.outSelL readers₀ hreaders₀ couponOutL ρ _ ℓ tu)
        (leftLift T₀.σ (T₀.outSelL readers₀ hreaders₀ couponOutL ρ _ ℓ tu).letters ρ)).reverse.take
          u₁.length)[k]? = some y ∧
      (Expr.encode code₁ hr₁ _ ℓ)[((readSlots (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
        (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))))[k]?).getD
          0]? = some c ∧
      (Expr.encode code₁ hr₁ _ ℓ)[((readSlots (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
        (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))))[
          2 * u₁.length - 1 - k]?).getD 0]? = some c' ∧
      (R.readerAct (Expr.top (Expr.tensor C (Expr.id u₃)) ℓ.2.2.2.2)⁻¹ x.1 x.2).val = c.val ∧
      y.2.val = c'.val := by
  set tv := T₀.outSelL readers₀ hreaders₀ couponOutL ρ _ ℓ tu with htv
  have htl : tv.letters = u₁ ++ (Y ++ u₃) := T₀.letters_outSelL couponLetters ρ _ ℓ tu htu
  have hlen : tv.length = u₁.length + (Y.length + u₃.length) := by
    have := congrArg List.length htl
    simpa [TSel.letters] using this
  set tw := T₀.selWord readers₀ hreaders₀ tv (leftLift T₀.σ tv.letters ρ) with htw
  have hwl : tw.length = tv.length := T₀.length_selWord readers₀ hreaders₀ tv _
  have hwlet : tw.letters = T₀.word u₁ (leftLift T₀.σ (u₁ ++ (Y ++ u₃)) ρ) ++
      T₀.word (Y ++ u₃) (wordPerm T₀.σ u₁ * leftLift T₀.σ (u₁ ++ (Y ++ u₃)) ρ) := by
    rw [htw, T₀.letters_selWord readers₀ hreaders₀ tv _ htl, htl, T₀.word_append]
  obtain ⟨hp₁, hp₂⟩ := T₀.pos_outSelL_readComp (couponOutL := couponOutL) couponLetters G C ρ ℓ tu htu
  obtain ⟨hc₁, hc₂⟩ := encode_readComp code₁ hr₁ G C hG ℓ
  -- the far end
  obtain ⟨x, hx⟩ : ∃ x, tw[k]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨a, ha, hab⟩ := readsPosL_lt u₁ ℓ.2.1.2.2.2.1 k hk
  obtain ⟨l', hl'⟩ := T₀.word_getElem u₁ (leftLift T₀.σ (u₁ ++ (Y ++ u₃)) ρ) k a ha
  have hx₁ : (T₀.word u₁ (leftLift T₀.σ (u₁ ++ (Y ++ u₃)) ρ))[k]? = some x.1 := by
    have e := congrArg (fun w => w[k]?) hwlet
    simp only [SelWord.letters, List.getElem?_map, hx, Option.map_some] at e
    rw [List.getElem?_append_left (by rw [T₀.length_word]; exact hk)] at e
    exact e.symm
  have hxa : x.1 = T₀.lo l' a := Option.some.inj (hx₁.symm.trans hl')
  have hxv : x.2.val = tv.pos k := T₀.selWord_val hreaders₀ tv _ k x hx
  obtain ⟨c, hc, hcv⟩ := hc₁ k hk
  -- the dual end
  have hj : u₁.length - 1 - k < u₃.length := by omega
  obtain ⟨y, hy⟩ : ∃ y, tw[tw.length - 1 - k]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hyv : y.2.val = tv.pos (tw.length - 1 - k) := T₀.selWord_val hreaders₀ tv _ _ y hy
  obtain ⟨c', hc', hcv'⟩ := hc₂ (u₁.length - 1 - k) hj
  refine ⟨x, y, c, c', ?_, ?_, hc, ?_, ?_, ?_⟩
  · rw [List.getElem?_take_of_lt hk, hx]
  · rw [List.getElem?_take_of_lt hk, List.getElem?_reverse (by omega), hy]
  · rw [show 2 * u₁.length - 1 - k = u₁.length + (u₁.length - 1 - k) by omega]
    exact hc'
  · rw [hcv]
    exact movePos_inv _ _ _ k x hx₁ (by rw [hxa, hreaders₀]; exact hab) (by rw [hxv, hp₁ k hk])
  · rw [hyv, hcv', ← hp₂ _ hj]
    congr 1
    omega

end LiftedLetters

/-- **The coded values at the places of a code list are the values there.** -/
theorem agrees_getElem {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
    (hr : ∀ a, readers a ≤ d) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) :
    ∀ (ps : List ℕ) (y : List (Fin d)), Agrees code hr e ℓ ps y → ∀ (i p : ℕ), ps[i]? = some p →
      (Expr.encode code hr e ℓ)[p]? = y[i]?
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], hy, _, _, _ => by cases hy
  | _ :: ps, _ :: y, .cons h₀ hy, 0, p, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact h₀
  | _ :: ps, _ :: y, .cons _ hy, i + 1, p, h => agrees_getElem code hr e ℓ ps y hy i p h

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (selReadsLabelsOn IsOnes)
open SymPlGH.Core (LabelCongruence)

section IslandRoute

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V] {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf}
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  {nodup : κ.names.Nodup} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀' : Fin (C.datum f conj).letters}
  (hgate : ∀ a Q, (⟨_, _, D.gate a Q⟩ : Σ u v, OExpr (C.datum f conj).signature u v) =
    ⟨_, _, stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀' a Q⟩)
  (hne : legW C f conj T false ≠ legW C f conj T true)
  (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hrail : ∀ sh, s (T.L.strand sh, true) = 1)
  (data : ∀ sh z ρ t, TD.SwapGateData t (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))
    (typedLetter s (T.L.strand sh, true) ρ) (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ))
    (C.couponTable (rotIdx sh z)))
  (hcode : ∀ sh z ρ, TD.LetterCode (TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)))
    (TD.lo (typedLetter s (T.L.strand sh, true) ρ))
    (TD.lo (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ)))
    ((railSwapMatrix TD C s (rotIdx sh) (T.L.strand sh, true) z ρ).map L.complexEmbedding))
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (rotTable : ∀ sh, ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx sh z) o i = rotRailEntry T sh z o i)
  (hdim : ∀ a : Letter, a.1 ∈ κ.names → (C.datum f conj).letterDim (loD C f conj a) = T.alphabet.dim a.1)

include hI mate hfT hc hgate hne hA hrail data hcode hf rotTable hdim in
/-- **The native facts of the visits of an island core of the route** (Lemmas 14.32 and 14.36; the field
`Hn` of `CoreLeafData`): with the columns reached at the lifts (`hokR`), the rows of every reached visit read off the
probe evaluator at the lifts at its right lift (`routeVisitRows_of_eval`, from the expansion `E` of its node, its
labellings `ℓ₀` and the facts of the visit), and the rows of the word subdivisions and their children related by
`RouteStripRows` (`hshape`), the supports of the reached visits are preserved, the labels of their directions are
congruences, their supports are constant on the visible classes of the lifts, and the word subdivisions satisfy the
identity of Lemma 14.32 with the image `stripColMap` and the diagonal `stripDiag` (`routeCoreNative`,
`routeCore_strip_island`). -/
theorem routeCoreNative_island {q : ℕ} (CL : RecordCodeLegs (TD.datum f conj) laws q)
    (laws₀ : (C.datum f conj).Laws)
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    {readers : Fin (2 * κ.names.length) → ℕ}
    {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
    {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
    (K : LoopCaps (TD.datum f conj) laws (routeLifted TD f conj s) (routeSignatureM C f conj) (routeMatM C f conj) B)
    {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' N : ℕ}
    {Wk : CoreWalk (TD.datum f conj) (routeSignatureM C f conj) (Equiv.Perm V) d'
      ((routeLifted TD f conj s).moveSel readers hreaders) (Fin N → Fin q)}
    (Ev : CoreEval Wk M hsize Λ val)
    (ok : Equiv.Perm V → Fin M.blocks → Prop) (Dz : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
    (hTw : TwistLaws (TD.datum f conj) B act)
    (hT : TwistsLetters B (routeLifted TD f conj s) laws)
    (hR : TwistsReaders B (routeLifted TD f conj s) readers hreaders)
    (hrd : ∀ b, (TD.datum f conj).readerCount b ≤ d) (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ (twPlanarFamily CL B act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
    (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' (twPlanarFamily CL B act).functions (q * q)).Finite)
    (hD : PreservesRelation op Dz) (hred : ReducedFamily L.K Ev.P.rep)
    {dual : Fin (2 * κ.names.length) → Fin (2 * κ.names.length)} (hL : (routeLifted TD f conj s).TotalLines M dual)
    (hokR : ∀ ρ' c, ok ρ' c ↔ (routeLifted TD f conj s).Reached M ρ' c)
    (couponOutL : Equiv.Perm V → Fin (routeSignatureM C f conj).coupons → (TD.datum f conj).Perms → TSel readers →
      TSel readers)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignatureM C f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignatureM C f conj).output k)
    (hS : (routeLifted TD f conj s).ActsOnSorts readers hreaders act)
    (hact : Wk.act = act) {hrT : ∀ a, (TD.datum f conj).readerCount a ≤ d'} {hrL : ∀ a, readers a ≤ d'}
    {wp : CExpr (routeSignatureM C f conj) → List ℕ} {Asel : SelAlg (TD.datum f conj)}
    (isLeafP : CExpr (routeSignatureM C f conj) → Bool) (X : CompressedExpansion (routeSignatureM C f conj))
    (O : (Fin N → Fin q) → ℕ → Asel.Sel) (Q : (Fin N → Fin q) → CExpr (routeSignatureM C f conj) → Asel.Sel → Prop)
    (KB : ℕ)
    (HP : ∀ z, Dz z → ProbeHypsL Wk.code hrT hrL Wk.outP Wk.ws wp Asel (routeLifted TD f conj s).σ (Wk.AL z) Ev.P
      Ev.isLocal Ev.isStripP isLeafP (Ev.LH z) (Ev.SH z) (Ev.PH z) X (O z) (Q z) KB
      (fun ρ {_u _v} e ℓ => (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim
        (routeLifted TD f conj s).σ ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ e ℓ)
      ((routeLifted TD f conj s).outSelL readers hreaders couponOutL) (fun w l => (routeLifted TD f conj s).word w l)
      (fun tw l => (routeLifted TD f conj s).selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h t tv ev c => ML.mrow ((routeLifted TD f conj s).typedVal laws (routeMatM C f conj) B readers
          hreaders (leftLift (routeLifted TD f conj s).σ u ρ * t) ρ e ℓ h t)
        ((routeLifted TD f conj s).selWord readers hreaders tv (leftLift (routeLifted TD f conj s).σ v ρ))
        ((routeLifted TD f conj s).letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h t => ML.lmatM ((routeLifted TD f conj s).typedVal laws (routeMatM C f conj) B readers
        hreaders (leftLift (routeLifted TD f conj s).σ u ρ * t) ρ e ℓ h t)))
    (hinP : ∀ (c : CExpr (routeSignatureM C f conj)) {E : Σ u v, OExpr (routeSignatureM C f conj) u v}
      {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) → Wk.inProgram c = wordPerm (routeLifted TD f conj s).σ E.1)
    (houtP : ∀ (c : CExpr (routeSignatureM C f conj)) {E : Σ u v, OExpr (routeSignatureM C f conj) u v}
      {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
        Wk.outP c = wordPerm (routeLifted TD f conj s).σ E.2.1)
    (hleafTop : ∀ c : CExpr (routeSignatureM C f conj), IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (routeSignatureM C f conj) u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
      ∀ (ρ : Equiv.Perm V) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E.2.2),
        (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
          ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ E.2.2 ℓ →
        SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1)
    {localL stripL leafL : ℕ → Bool} {carries : Fin (routeSignatureM C f conj).coupons → Bool}
    {u₀ : CoreVisit.Of Wk}
    (hfor : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w → ProbeForm Ev.isLocal Ev.isStripP isLeafP w.row.node)
    (hpw : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w → ProbeWords Wk.ws Ev.isLocal Ev.isStripP w.row.node)
    (E : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w → Σ u v, OExpr (routeSignatureM C f conj) u v)
    (ps : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w → List ℕ)
    (hE : ∀ w hw, CExpr.expandVars X Wk.ws w.row.node = some (E w hw, ps w hw))
    (hK : ∀ w hw, (E w hw).1.length ≤ KB)
    (ℓ₀ : ∀ w hw, (Fin N → Fin q) →
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (E w hw).2.2)
    (hcons : ∀ w hw z, Dz z → (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim
      (routeLifted TD f conj s).σ ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers
        w.row.ρ (E w hw).2.2 (ℓ₀ w hw z))
    (hy : ∀ w hw z, Dz z → Agrees Wk.code hrL (E w hw).2.2 (ℓ₀ w hw z) (ps w hw) (w.row.y z))
    (hfit : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w → ∀ z, Dz z →
      OracleFits wp Asel (O z) (Q z) w.row.node w.row.off)
    (hturn : ∀ w hw z, Dz z → Agrees Wk.code hrL (E w hw).2.2 (ℓ₀ w hw z) (wordCoords Wk.ws X wp w.row.node)
      (oracleTurns hrT Asel (O z) w.row.node w.row.off))
    (hposR : ∀ a, 0 < readers a)
    (ev : ∀ w hw z, Dz z → ((Wk.AL z).den (w.sv z)).map Sigma.fst = (E w hw).2.1)
    (hl : ∀ w hw z, Dz z → ∀ x ∈ (routeLifted TD f conj s).selWord readers hreaders ((Wk.AL z).den (w.sv z))
      (leftLift (routeLifted TD f conj s).σ (E w hw).2.1 w.row.ρ), M.isLine x.1)
    (su : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w → (Fin N → Fin q) → TSel readers)
    (hsu : ∀ w hw z, Dz z → (su w hw z).map Sigma.fst = (E w hw).1)
    (hgh : ∀ w hw z, Dz z → (Wk.AL z).den (w.sv z) = (routeLifted TD f conj s).outSelL readers hreaders couponOutL
      w.row.ρ (E w hw).2.2 (ℓ₀ w hw z) ((routeLifted TD f conj s).moveSel readers hreaders (w.tw z)
        (leftLift (routeLifted TD f conj s).σ (E w hw).1 w.row.ρ) (su w hw z)))
    (ν : ∀ w hw, SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers
      (Bend.cupW K.dual K.cupE (E w hw).1))
    (hν : ∀ w hw, IsOnes _ (ν w hw))
    (hcomm : ∀ w hw, (routeLifted TD f conj s).CommutingLegs CL code hr (routeMatM C f conj) B op w.row.ρ
      (E w hw).2.2 Dz (ℓ₀ w hw))
    (hreads : ∀ w hw, (routeLifted TD f conj s).CommutingLegs CL code hr (routeMatM C f conj) B op w.row.ρ
      (readsOn (S := routeSignatureM C f conj) (E w hw).2.1) Dz
      (fun z => selReadsLabelsOn (E w hw).2.1 (TSel.orFirst hposR (E w hw).2.1 ((Wk.AL z).den (w.sv z)))
        (TSel.letters_orFirst hposR _ _)))
    (htopN : ∀ w hw z, Dz z →
      CoreVisit.topOf Wk w z = SymPlGH.Evaluation.Odd.Record.Expr.top (E w hw).2.2 (ℓ₀ w hw z))
    (htopc : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w → ∀ col,
      LabelCongruence op (CoreVisit.entryNZ Wk Ev ok Dz w col) (CoreVisit.topOf Wk w))
    (htwc : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w → ∀ col,
      LabelCongruence op (CoreVisit.entryNZ Wk Ev ok Dz w col) w.tw)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin ((TD.datum f conj).readerCount b)) c, ∃ c', 0 < M.mult b i c c')
    (hold : ∀ a, D.good a → (gateLetter C f conj line ℓ₀' a).1 ∈ T.oldLetters)
    (hlineG : ∀ a, D.good a → ∀ ρ, M.isLine (TD.lo (routeTypedLetter κ.names s (gateLetter C f conj line ℓ₀' a) ρ)))
    (hlineG' : ∀ a, D.good a → ∀ ρ, M.isLine ((TD.datum f conj).dual
      (TD.lo (routeTypedLetter κ.names s (gateLetter C f conj line ℓ₀' a) ρ))))
    (gl : ∀ a Q, SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers
      ((C.datum f conj).toMirrors (D.gate a Q)))
    (hgl : ∀ ρ a Q, (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ
      ((C.datum f conj).toMirrors (D.gate a Q)) (gl a Q))
    (hgateU : ∀ ρ a Q ℓg, (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim
      (routeLifted TD f conj s).σ ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ
        ((C.datum f conj).toMirrors (D.gate a Q)) ℓg →
      (routeLifted TD f conj s).unitL laws (routeMatM C f conj) B readers hreaders ρ
          ((C.datum f conj).toMirrors (D.gate a Q)) ℓg =
        (routeLifted TD f conj s).unitL laws (routeMatM C f conj) B readers hreaders ρ
          ((C.datum f conj).toMirrors (D.gate a Q)) (gl a Q))
    (htop : ∀ ρ a Q ℓg, (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim
      (routeLifted TD f conj s).σ ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ
        ((C.datum f conj).toMirrors (D.gate a Q)) ℓg →
      SymPlGH.Evaluation.Odd.Record.Expr.top ((C.datum f conj).toMirrors (D.gate a Q)) ℓg = 1)
    (hchild : ∀ w, CoreReached Wk leafL carries u₀ w →
      (coreKind localL stripL leafL w.row.node = .outer ∨ coreKind localL stripL leafL w.row.node = .inner) →
        CoreEntryKind localL stripL leafL (CoreVisit.stripChild Wk w).row.node)
    (hchildS : ∀ w f₁ g₁, CoreReached Wk leafL carries u₀ w → w.row.node = .comp f₁ g₁ →
      coreKind localL stripL leafL (.comp f₁ g₁) = .strip →
        CoreEntryKind localL stripL leafL (stripChildOf Wk w).row.node)
    (stripLen : CoreVisit.Of Wk → ℕ)
    (hshape : ∀ w f₁ g₁ (hw : CoreReachedE Wk localL stripL leafL carries u₀ w)
      (hc : CoreReachedE Wk localL stripL leafL carries u₀ (stripChildOf Wk w)), w.row.node = .comp f₁ g₁ →
      coreKind localL stripL leafL (.comp f₁ g₁) = .strip →
      RouteStripRows TD f conj s laws CL C B act readers hreaders code hr K ML Wk Ev ok Dz op id D.far
        D.dualL D.nextPort (fun a Q => (C.datum f conj).toMirrors (D.gate a Q)) couponOutL D.StripGood stripLen w
        (routeVisitRows_of_eval TD f conj s laws CL C B act readers hreaders code hr K couponOutL ML Ev ok Dz op hTw hT
          hS couponLetters hact isLeafP X O Q KB HP hinP houtP hleafTop hposR w (hfor w hw) (hpw w hw) (hE w hw)
          (hK w hw) (ℓ₀ w hw) (hcons w hw) (hy w hw) (hfit w hw) (hturn w hw) (ev w hw) (hl w hw) (su w hw) (hsu w hw)
          (hgh w hw) (ν w hw) (hν w hw) (hcomm w hw) (hreads w hw) (htopN w hw) (htopc w hw) (htwc w hw))
        (routeVisitRows_of_eval TD f conj s laws CL C B act readers hreaders code hr K couponOutL ML Ev ok Dz op hTw hT
          hS couponLetters hact isLeafP X O Q KB HP hinP houtP hleafTop hposR _ (hfor _ hc) (hpw _ hc) (hE _ hc)
          (hK _ hc) (ℓ₀ _ hc) (hcons _ hc) (hy _ hc) (hfit _ hc) (hturn _ hc) (ev _ hc) (hl _ hc) (su _ hc) (hsu _ hc)
          (hgh _ hc) (ν _ hc) (hν _ hc) (hcomm _ hc) (hreads _ hc) (htopN _ hc) (htopc _ hc) (htwc _ hc))) :
    CoreNative Wk Ev ok Dz localL stripL leafL carries op
      (fun ρ' b => (K.visibleClasses readers hreaders M hTw hT hL).classOf ρ' b)
      (stripColMap s hreaders Wk id stripLen) (stripDiag s hreaders Wk id stripLen) u₀ := by
  let rows : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w →
      RouteVisitRows TD f conj s laws CL C B act readers hreaders code hr K ML Wk Ev ok Dz op id w :=
    fun w hw => routeVisitRows_of_eval TD f conj s laws CL C B act readers hreaders code hr K couponOutL ML Ev ok Dz
      op hTw hT hS couponLetters hact isLeafP X O Q KB HP hinP houtP hleafTop hposR w (hfor w hw) (hpw w hw) (hE w hw)
      (hK w hw) (ℓ₀ w hw) (hcons w hw) (hy w hw) (hfit w hw) (hturn w hw) (ev w hw) (hl w hw) (su w hw) (hsu w hw)
      (hgh w hw) (ν w hw) (hν w hw) (hcomm w hw) (hreads w hw) (htopN w hw) (htopc w hw) (htwc w hw)
  exact routeCoreNative TD f conj s laws CL C laws₀ B act readers hreaders code hr K ML Wk Ev ok Dz op id hTw hT mate
    hf hfT (RingHom.id L.K) (fun _ => rfl) hTC hrd hmal hfam finite hD hred hL (fun ρ' c h => (hokR ρ' c).mp h) rows
    (fun w _ b b' hbb hsome => by
      rw [hokR, hokR]
      exact ⟨LoopCaps.visibleClasses_reached_const K readers hreaders M hTw hT hL _ _ _ _ hbb hsome,
        LoopCaps.visibleClasses_reached_const K readers hreaders M hTw hT hL _ _ _ _ hbb.symm (hbb ▸ hsome)⟩)
    (D.routeCore_strip_island hI mate hfT hc hgate hne hA hrail data hcode hf rotTable hdim CL code hr K ML Wk Ev ok Dz
      op id hrow hold hlineG hlineG' hTw hT hR hL gl couponOutL couponLetters hgl hgateU htop stripLen hokR rows
      hchildS hshape) hchild

end RouteIslandC

end IslandRoute

/-! ## The readers of the word subdivisions -/

section StripReaders

/-- **The code position of the reader of the `k`-th far letter of a word subdivision** in the labels of its node: its
`k`-th reader slot. -/
def stripFarPos {n : ℕ} {S : CouponSignature n} {u v : List (Fin n)} (e : SymPlGH.Evaluation.Odd.Record.Expr S u v)
    (k : ℕ) : ℕ :=
  ((readSlots e)[k]?).getD 0

/-- **The code position of the reader of the `k`-th dual letter from the outside of a word subdivision of length `m`**
in the labels of its node: its `(2m - 1 - k)`-th reader slot. -/
def stripDualPos {n : ℕ} {S : CouponSignature n} {u v : List (Fin n)} (e : SymPlGH.Evaluation.Odd.Record.Expr S u v)
    (m k : ℕ) : ℕ :=
  ((readSlots e)[2 * m - 1 - k]?).getD 0

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ} {S' : CouponSignature (2 * names.length)} {H' : Type}
  [Group H'] {mv : (C.datum f conj).Perms → H' → TSel readers → TSel readers}
  {N : ℕ} (Wk : CoreWalk (C.datum f conj) S' H' d' mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (ok : H' → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
  (liftOf : H' → Equiv.Perm R)

variable {C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf} in
/-- **The slots of the ends of the output of a word subdivision are the codes of its readers**
(Lemmas 14.34 and 14.37): on the domain, the `k`-th far slot of the typed output selected word, moved back by the
top label of the child, is the code of the reader of the `k`-th far letter (`stripFarPos`), and the `k`-th dual slot
from the outside is the code of the reader of that dual letter (`stripDualPos`), in the labels of the node of the
rows, when the gates have no readers. -/
theorem RouteStripRows.readLabels (hA : TwistLaws (C.datum f conj) A act)
    {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers}
    {good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop}
    {stripLen : CoreVisit.Of Wk → ℕ} {w : CoreVisit.Of Wk}
    {Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf w}
    {Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf
      (stripChildOf Wk w)}
    (h : RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf far dualL
      nextPort gate couponOutL good stripLen w Rw Rc)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignatureM C₀ f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignatureM C₀ f conj).output k)
    (hgR : ∀ a Q, readSlots (gate a Q) = [])
    {d₁ : ℕ} (code₁ : (C.datum f conj).Perms ↪ Fin d₁) (hr₁ : ∀ a, readers a ≤ d₁)
    (z : Fin N → Fin q) (hz : D z) (k : ℕ) (hk : k < stripLen w) :
    ∃ x y c c', ((tyW s hreaders Wk liftOf w z).take (stripLen w))[k]? = some x ∧
      ((tyW s hreaders Wk liftOf w z).reverse.take (stripLen w))[k]? = some y ∧
      (SymPlGH.Evaluation.Odd.Record.Expr.encode code₁ hr₁ Rw.eN (Rw.ℓ₀ z))[stripFarPos Rw.eN k]? = some c ∧
      (SymPlGH.Evaluation.Odd.Record.Expr.encode code₁ hr₁ Rw.eN (Rw.ℓ₀ z))[stripDualPos Rw.eN (stripLen w) k]? =
        some c' ∧
      (((CoreVisit.topOf Wk (stripChildOf Wk w) z)⁻¹ ((C.datum f conj).letterSort x.1)) x.2).val = c.val ∧
      y.2.val = c'.val := by
  obtain ⟨W, Q, Y, eC, hu, hv, hcu, hcv, heC, heN, -, hlen, -, hsvw, hlab⟩ := h
  obtain ⟨ℓ, tu, hℓw, hℓc, htu, htvwz, -⟩ := hlab z hz
  have hsv := hsvw z hz
  rw [hlen] at hk ⊢
  unfold tyW
  rw [hsv]
  rcases Rw with ⟨uw, vw, eNw, sTw, νw, hνw, tvw, htvw, ℓw, hconsw, hcommw, hreadsw, hlw, hrepw, htopw, htopcw,
    htwcw⟩
  rcases Rc with ⟨uc, vc, eNc, sTc, νc, hνc, tvc, htvc, ℓc, hconsc, hcommc, hreadsc, hlc, hrepc, htopc, htopcc,
    htwcc⟩
  dsimp only at hu hv hcu hcv heC heN hℓw hℓc htvwz hsv ⊢
  subst uw vw uc vc
  have heN' := eq_of_heq heN
  have heC' := eq_of_heq heC
  subst eNw eNc
  have hℓw' : ℓw z = ℓ := eq_of_heq hℓw
  have hℓc' : ℓc z = ℓ.2.2.2.2.2.1 := eq_of_heq hℓc
  have hcz := hconsw z hz
  rw [hℓw'] at hcz
  rw [hℓw', htopc z hz, hℓc', htvwz]
  have hg : SymPlGH.Evaluation.Odd.Record.Expr.top
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor eC (SymPlGH.Evaluation.Odd.Record.Expr.id (W.map dualL).reverse))
        ℓ.2.2.2.2 = SymPlGH.Evaluation.Odd.Record.Expr.top eC ℓ.2.2.2.2.2.1 := by
    have e₁ := hcz.2.1.2.1.2.2
    have e₂ : ℓ.2.2.2.2.2.2 = 1 := hcz.2.1.2.1.2.1
    change ℓ.2.2.2.2.1 = _
    rw [e₁]
    change _ * act _ ℓ.2.2.2.2.2.2 = _
    rw [e₂, RecordDatum.act_one_right laws hA, mul_one]
    rfl
  have hk' : k < (W.map far).length := by simpa using hk
  have hl₃ : ((W.map dualL).reverse).length = (W.map far).length := by simp
  have key := LiftedLetters.readComp_slots (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s)
    (hreaders₀ := hreaders) couponOutL couponLetters (G := _)
    (hG := by
      exact (readSlots_castTarget _ _).trans
        (readSlots_gateFold (R := (C₀.datum f conj).withMirrors) far dualL nextPort gate hgR W Q)) (C := eC)
    (ρ := liftOf w.row.ρ) (ℓ := ℓ) (tu := tu) (htu := htu) (hl₃ := hl₃) (code₁ := code₁) (hr₁ := hr₁) (k := k)
    (hk := hk')
  obtain ⟨x, y, c, c', h₁, h₂, h₃, h₄, h₅, h₆⟩ := key
  rw [show W.length = (W.map far).length by simp]
  refine ⟨x, y, c, c', h₁, h₂, h₃, h₄, ?_, h₆⟩
  rw [← hg]
  exact h₅

variable {C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf} in
/-- **The slots of the ends of the output of a word subdivision are coordinates of the tuple**
(Lemmas 14.34, 14.36 and 14.37: the reader slots are variables): when the labels of the node agree with a code list
`yv` at the places `ps` and the reader slots of the `k`-th far and dual letter are the places `ps[i]` and `ps[j]`,
the far slot moved back by the top label of the child is the `i`-th code and the dual slot the `j`-th code. -/
theorem RouteStripRows.readLabels_tuple (hA : TwistLaws (C.datum f conj) A act)
    {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers}
    {good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop}
    {stripLen : CoreVisit.Of Wk → ℕ} {w : CoreVisit.Of Wk}
    {Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf w}
    {Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf
      (stripChildOf Wk w)}
    (h : RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf far dualL
      nextPort gate couponOutL good stripLen w Rw Rc)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignatureM C₀ f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignatureM C₀ f conj).output k)
    (hgR : ∀ a Q, readSlots (gate a Q) = [])
    {d₁ : ℕ} (code₁ : (C.datum f conj).Perms ↪ Fin d₁) (hr₁ : ∀ a, readers a ≤ d₁)
    (z : Fin N → Fin q) (hz : D z) (k : ℕ) (hk : k < stripLen w) (ps : List ℕ) (yv : List (Fin d₁))
    (hy : Agrees code₁ hr₁ Rw.eN (Rw.ℓ₀ z) ps yv) {i j : ℕ} (hi : ps[i]? = some (stripFarPos Rw.eN k))
    (hj : ps[j]? = some (stripDualPos Rw.eN (stripLen w) k)) :
    ∃ x y t t', ((tyW s hreaders Wk liftOf w z).take (stripLen w))[k]? = some x ∧
      ((tyW s hreaders Wk liftOf w z).reverse.take (stripLen w))[k]? = some y ∧ yv[i]? = some t ∧
      yv[j]? = some t' ∧
      (((CoreVisit.topOf Wk (stripChildOf Wk w) z)⁻¹ ((C.datum f conj).letterSort x.1)) x.2).val = t.val ∧
      y.2.val = t'.val := by
  obtain ⟨x, y, c, c', h₁, h₂, h₃, h₄, h₅, h₆⟩ := RouteStripRows.readLabels hA h couponLetters hgR code₁ hr₁ z hz k hk
  exact ⟨x, y, c, c', h₁, h₂, (agrees_getElem code₁ hr₁ _ _ ps yv hy i _ hi).symm.trans h₃,
    (agrees_getElem code₁ hr₁ _ _ ps yv hy j _ hj).symm.trans h₄, h₅, h₆⟩

end StripReaders

end SymPlGH.Record.Direct
