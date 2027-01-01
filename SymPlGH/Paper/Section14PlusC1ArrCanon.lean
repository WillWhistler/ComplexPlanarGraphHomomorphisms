module

public import SymPlGH.Paper.Section14PlusC1ItemsConcrete

/-!
# The arrangement code of a key of Rule 1 with its fronts shortened (proof of Lemma 14.36)

A front is a string of factors of any length (Section 14.10, 'A port is bounded'); the key of an entry of Rule 1 reads
the front of a disc of its body only through the permutation of the front and through its length, by which the
numbers of the later fronts are shifted (Lemma 14.50: `Λ_𝐥` depends on `Λ`, the patterns of the ports, the stations and
the local labels). Each front is therefore replaced by a shortest word with the same permutation (`frontCanon`, of
fewer letters than the group has elements), giving the code `arrCanon`; the kinds of the legs are listed in the order
of the legs. The items and the last leg of the key read at the shortened code with the kinds of the legs in order
(`c1ItemsFC`, `c1TailFC`) are those read at the code itself (`c1ItemsFC_eq`, `c1TailFC_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Shortest words of a permutation -/

section Canon

variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H)

open Classical in
/-- **A shortest word with the permutation `g`** (the empty word where there is none). -/
def canonWord (g : H) : List (Fin n) :=
  if h : ∃ k, ∃ w : List (Fin n), w.length = k ∧ wordPerm σ w = g then Classical.choose (Nat.find_spec h) else []

open Classical in
theorem canonWord_spec {g : H} {w : List (Fin n)} (hw : wordPerm σ w = g) :
    wordPerm σ (canonWord σ g) = g ∧ (canonWord σ g).length ≤ w.length := by
  have h : ∃ k, ∃ w : List (Fin n), w.length = k ∧ wordPerm σ w = g := ⟨_, w, rfl, hw⟩
  unfold canonWord
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨hl, hp⟩ := Classical.choose_spec (Nat.find_spec h)
  refine ⟨hp, ?_⟩
  rw [hl]
  exact Nat.find_min' h ⟨w, rfl, hw⟩

/-- **The shortened front**: a shortest word with the permutation of the front. -/
def frontCanon (v : List (Fin n)) : List (Fin n) := canonWord σ (wordPerm σ v)

theorem wordPerm_frontCanon (v : List (Fin n)) : wordPerm σ (frontCanon σ v) = wordPerm σ v :=
  (canonWord_spec σ rfl).1

theorem frontCanon_idem (v : List (Fin n)) : frontCanon σ (frontCanon σ v) = frontCanon σ v := by
  unfold frontCanon
  rw [show wordPerm σ (canonWord σ (wordPerm σ v)) = wordPerm σ v from wordPerm_frontCanon σ v]

theorem frontCanon_min (v w : List (Fin n)) (hw : wordPerm σ w = wordPerm σ v) :
    (frontCanon σ v).length ≤ w.length :=
  (canonWord_spec σ hw).2

/-- **A shortened front has fewer letters than the group has elements**: two equal permutations of suffixes would give
a shorter word with the same permutation. -/
theorem frontCanon_length_lt [Fintype H] (v : List (Fin n)) : (frontCanon σ v).length < Fintype.card H := by
  by_contra hc
  push Not at hc
  set w := frontCanon σ v with hw
  have hlt : Fintype.card H < Fintype.card (Fin (w.length + 1)) := by simp; omega
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (w.length + 1) => wordPerm σ (w.drop i))
    hlt
  have key : ∀ i j : Fin (w.length + 1), (i : ℕ) < j → wordPerm σ (w.drop i) = wordPerm σ (w.drop j) → False := by
    intro i j hij he
    have hi : (i : ℕ) ≤ w.length := Nat.lt_succ_iff.mp i.isLt
    have hj : (j : ℕ) ≤ w.length := Nat.lt_succ_iff.mp j.isLt
    have hperm : wordPerm σ (w.take i ++ w.drop j) = wordPerm σ v := by
      rw [wordPerm_append, ← he, ← wordPerm_append, List.take_append_drop, hw, wordPerm_frontCanon]
    have hm := frontCanon_min σ v _ hperm
    rw [← hw] at hm
    simp only [List.length_append, List.length_take, List.length_drop] at hm
    omega
  rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
  · exact key i j h he
  · exact key j i h he.symm

/-- The item with its front shortened. -/
def arrItemCanon : ArrItem n → ArrItem n
  | .hole u v pw fw => .hole u (frontCanon σ v) pw fw
  | .leg ws w => .leg ws w

/-- **The arrangement code with its fronts shortened.** -/
def arrCanon (a : ArrCode n) : ArrCode n := (a.1.map (arrItemCanon σ), a.2)

theorem arrItemCanon_idem (x : ArrItem n) : arrItemCanon σ (arrItemCanon σ x) = arrItemCanon σ x := by
  cases x <;> simp [arrItemCanon, frontCanon_idem]

theorem arrCanon_idem (a : ArrCode n) : arrCanon σ (arrCanon σ a) = arrCanon σ a := by
  simp only [arrCanon, List.map_map, Prod.mk.injEq, and_true]
  exact List.map_congr_left fun x _ => arrItemCanon_idem σ x

/-- The number of holes is kept. -/
theorem arrItemCanon_isHole (x : ArrItem n) :
    (match arrItemCanon σ x with | .hole .. => true | .leg .. => false) =
      (match x with | .hole .. => true | .leg .. => false) := by
  cases x <;> rfl

end Canon

/-! ## The positions of the legs -/

section Pos

variable {n : ℕ}

theorem c1LegPosE_pairwise : ∀ (l : List (ArrItem n)) (t : List (List (Fin n))), (c1LegPosE l t).Pairwise (· < ·)
  | [], t => by simp only [c1LegPosE]; exact List.pairwise_lt_range
  | .hole _ v _ _ :: l, t => by
      simp only [c1LegPosE, List.pairwise_map]
      exact (c1LegPosE_pairwise l t).imp fun h => by omega
  | .leg ws _ :: l, t => by
      simp only [c1LegPosE, List.pairwise_append, List.pairwise_map, List.mem_range, List.mem_map]
      refine ⟨List.pairwise_lt_range, (c1LegPosE_pairwise l t).imp fun h => by omega, ?_⟩
      rintro a ha b ⟨c, -, rfl⟩
      omega

theorem c1LegPosE_nodup (l : List (ArrItem n)) (t : List (List (Fin n))) : (c1LegPosE l t).Nodup :=
  (c1LegPosE_pairwise l t).imp ne_of_lt

theorem c1LegPosE_canon_length {H : Type} [Group H] (σ : Fin n → H) :
    ∀ (l : List (ArrItem n)) (t : List (List (Fin n))),
      (c1LegPosE (l.map (arrItemCanon σ)) t).length = (c1LegPosE l t).length
  | [], _ => rfl
  | .hole _ _ _ _ :: l, t => by
      simp only [List.map_cons, arrItemCanon, c1LegPosE, List.length_map, c1LegPosE_canon_length σ l t]
  | .leg _ _ :: l, t => by
      simp only [List.map_cons, arrItemCanon, c1LegPosE, List.length_append, List.length_map,
        c1LegPosE_canon_length σ l t]

theorem forall₂_and_of {α β : Type} {R₁ R₂ : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R₁ l l' → List.Forall₂ R₂ l l' →
      List.Forall₂ (fun a b => R₁ a b ∧ R₂ a b) l l'
  | [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ => .cons ⟨h₁, h₂⟩ (forall₂_and_of t₁ t₂)

theorem forall₂_mem_of {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → List.Forall₂ (fun a b => R a b ∧ a ∈ l ∧ b ∈ l') l l'
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h t =>
      .cons ⟨h, List.mem_cons_self, List.mem_cons_self⟩
        ((forall₂_mem_of t).imp fun _ _ h' => ⟨h'.1, List.mem_cons_of_mem _ h'.2.1, List.mem_cons_of_mem _ h'.2.2⟩)

theorem c1LegRank_cons (P : ℕ → Bool) (a : ℕ) (L : List ℕ) (p : ℕ) :
    c1LegRank P (a :: L) p = if a = p then 0 else (if (P a == P p) = true then 1 else 0) + c1LegRank P L p := by
  unfold c1LegRank
  by_cases h : a = p
  · subst h; simp
  · simp only [h, if_false, List.takeWhile_cons, ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, not_false_eq_true, if_true, List.filter_cons]
    split <;> simp [Nat.add_comm]

/-- **The places of the legs in their blocks are kept by a relabelling of the positions that keeps the kinds**. -/
theorem c1LegRank_rel (P P' : ℕ → Bool) :
    ∀ {L L' : List ℕ}, List.Forall₂ (fun p p' => P p = P' p') L L' → L.Nodup → L'.Nodup →
      List.Forall₂ (fun p p' => c1LegRank P L p = c1LegRank P' L' p') L L'
  | [], [], .nil, _, _ => .nil
  | a :: L, a' :: L', .cons ha h, hn, hn' => by
      have hnL := (List.nodup_cons.mp hn)
      have hnL' := (List.nodup_cons.mp hn')
      have ih := c1LegRank_rel P P' h hnL.2 hnL'.2
      refine .cons (by rw [c1LegRank_cons, c1LegRank_cons]; simp) ?_
      refine (forall₂_mem_of (forall₂_and_of h ih)).imp fun p p' hp => ?_
      obtain ⟨⟨hk, hr⟩, hpL, hpL'⟩ := hp
      have hap : a ≠ p := fun e => hnL.1 (e ▸ hpL)
      have hap' : a' ≠ p' := fun e => hnL'.1 (e ▸ hpL')
      rw [c1LegRank_cons, c1LegRank_cons, if_neg hap, if_neg hap', hr, ha, hk]

end Pos

/-! ## The items read at the shortened code -/

section Items

variable {n : ℕ} {G : Type} [One G] {readers : Fin n → ℕ}

omit [One G] in
theorem frontOfNums_congr_canon : ∀ (ls : List (Fin n)) (f f' : ℕ → ∀ a, Fin (readers a)),
    (∀ m < ls.length, f m = f' m) → frontOfNums ls f = frontOfNums ls f'
  | [], _, _, _ => rfl
  | a :: w, f, f', h => by
      change (⟨a, f 0 a⟩ :: frontOfNums w (fun k => f (k + 1)) : TSel readers) =
        ⟨a, f' 0 a⟩ :: frontOfNums w (fun k => f' (k + 1))
      rw [h 0 (by simp), frontOfNums_congr_canon w _ _ fun m hm => h (m + 1) (by simp; omega)]

theorem forall₂_range_iff {f f' : ℕ → ∀ a, Fin (readers a)} (k : ℕ) :
    List.Forall₂ (fun p p' => f p = f' p') (List.range k) (List.range k) ↔ ∀ m < k, f m = f' m := by
  rw [List.forall₂_iff_get]
  simp only [List.length_range, List.get_eq_getElem, List.getElem_range, true_and]
  exact ⟨fun h m hm => h m hm hm, fun h m hm _ => h m hm⟩

theorem forall₂_append_same {α β : Type} {R : α → β → Prop} {A B : List α} {A' B' : List β}
    (hl : A.length = A'.length) (h : List.Forall₂ R (A ++ B) (A' ++ B')) : List.Forall₂ R A A' ∧ List.Forall₂ R B B' := by
  have h1 := List.forall₂_take A.length h
  have h2 := List.forall₂_drop A.length h
  rw [List.take_left, hl, List.take_left] at h1
  rw [List.drop_left, hl, List.drop_left] at h2
  exact ⟨h1, h2⟩

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The items read at the shortened code are the items read at the code**, at numbers of the front that agree at the
corresponding positions of the legs. -/
theorem c1ItemsE_canon : ∀ (l : List (ArrItem n)) (t : List (List (Fin n))) (f f' : ℕ → ∀ a, Fin (readers a)),
    List.Forall₂ (fun p p' => f p = f' p') (c1LegPosE l t) (c1LegPosE (l.map (arrItemCanon T.σ)) t) →
    c1ItemsE (M := M) (S := S) (R := R) T (l.map (arrItemCanon T.σ)) t f' = c1ItemsE (M := M) T l t f
  | [], _, _, _, _ => rfl
  | .hole u v pw fw :: l, t, f, f', h => by
      simp only [List.map_cons, arrItemCanon, c1LegPosE, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff] at h
      simp only [List.map_cons, arrItemCanon, c1ItemsE, wordPerm_frontCanon]
      rw [c1ItemsE_canon l t _ _ h]
  | .leg ws w :: l, t, f, f', h => by
      simp only [List.map_cons, arrItemCanon, c1LegPosE] at h
      obtain ⟨h1, h2⟩ := forall₂_append_same rfl h
      simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at h2
      rw [forall₂_range_iff] at h1
      simp only [List.map_cons, arrItemCanon, c1ItemsE]
      rw [c1ItemsE_canon l t _ _ h2]
      congr 2
      exact Subtype.ext (frontOfNums_congr_canon _ _ _ fun m hm => (h1 m hm).symm)

/-- **The last leg read at the shortened code is the last leg read at the code**, at numbers of the front that agree
at the corresponding positions of the legs. -/
theorem c1TailE_canon : ∀ (l : List (ArrItem n)) (t : List (List (Fin n))) (f f' : ℕ → ∀ a, Fin (readers a)),
    List.Forall₂ (fun p p' => f p = f' p') (c1LegPosE l t) (c1LegPosE (l.map (arrItemCanon T.σ)) t) →
    c1TailE (S := S) (R := R) (l.map (arrItemCanon T.σ)) t f' = c1TailE (S := S) (R := R) l t f
  | [], t, f, f', h => by
      simp only [List.map_nil, c1LegPosE] at h
      rw [forall₂_range_iff] at h
      simp only [List.map_nil, c1TailE]
      congr 2
      exact Subtype.ext (frontOfNums_congr_canon _ _ _ fun m hm => (h m hm).symm)
  | .hole u v pw fw :: l, t, f, f', h => by
      simp only [List.map_cons, arrItemCanon, c1LegPosE, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff] at h
      simp only [List.map_cons, arrItemCanon, c1TailE]
      exact c1TailE_canon l t _ _ h
  | .leg ws w :: l, t, f, f', h => by
      simp only [List.map_cons, arrItemCanon, c1LegPosE] at h
      obtain ⟨-, h2⟩ := forall₂_append_same rfl h
      simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at h2
      simp only [List.map_cons, arrItemCanon, c1TailE]
      exact c1TailE_canon l t _ _ h2

end Items

/-! ## The items of a key of Rule 1 at the shortened code -/

section Concrete

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The multiplication lines of the expansion. -/
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
/-- The class variants. -/
local notation "𝐕" => ClassVariant D DL DR C
/-- The untyped datum of the expansion. -/
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
/-- The signature with mirrors. -/
local notation "𝐄" => (𝐔).withMirrors.signature
/-- The readers. -/
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a

/-- **The numbers of the front at a local label, read at the shortened code**, with the kinds of the legs listed in
the order of the legs. -/
def c1NumOfExC {Dn M r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (ex : C1LegEx Dn M) (l : Fin r') :
    ℕ → ∀ x, Fin ((𝐫𝐝) x) :=
  c1NumOfE X r₁ r₂ ex.2.2
    (fun m => ex.1.1.getD ((c1LegPosE (arrCanon (𝐓𝐋𝐔).σ a).1 a.2).idxOf m) false)
    (c1LegPosE (arrCanon (𝐓𝐋𝐔).σ a).1 a.2) ex.2.1 l

/-- **The items of a key of Rule 1 at a local label, read at the shortened code** with the kinds of the legs in the
order of the legs. -/
def c1ItemsFC {Dn M r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (ex : C1LegEx Dn M)
    (_ : Equiv.Perm 𝐕) (l : Fin r') : List (C1RItem 𝐄 (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)
      (Equiv.Perm 𝐕) (𝐌).blocks) :=
  c1ItemsE (M := 𝐌) (S := 𝐄) (𝐓𝐋𝐔) (arrCanon (𝐓𝐋𝐔).σ a).1 a.2 (c1NumOfExC X r₁ r₂ a ex l)

/-- **The last leg of a key of Rule 1 at a local label, read at the shortened code** with the kinds of the legs in the
order of the legs. -/
def c1TailFC {Dn M r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (ex : C1LegEx Dn M)
    (_ : Equiv.Perm 𝐕) (l : Fin r') : C1RTail 𝐄 (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) :=
  c1TailE (R := plusTDatum X (routeTyping X) (concExtra X)) (S := 𝐄) (arrCanon (𝐓𝐋𝐔).σ a).1 a.2
    (c1NumOfExC X r₁ r₂ a ex l)

/-- The numbers of the front at two positions with the same kind and the same place in the block agree. -/
theorem c1NumOfE_congr {r' : ℕ} (r₁ r₂ len : ℕ) (kinds kinds' : ℕ → Bool) (Lp Lp' : List ℕ) (nT : ℕ) (l : Fin r')
    {p p' : ℕ} (hk : kinds p = kinds' p') (hr : c1LegRank kinds Lp p = c1LegRank kinds' Lp' p') :
    c1NumOfE X r₁ r₂ len kinds Lp nT l p = c1NumOfE X r₁ r₂ len kinds' Lp' nT l p' := by
  have he : c1EntryOf kinds Lp nT p = c1EntryOf kinds' Lp' nT p' := by
    unfold c1EntryOf; rw [hk, hr]
  funext x
  unfold c1NumOfE
  rw [he]

/-- The numbers of the front read at the code and at the shortened code agree at the corresponding positions of the
legs, when the kinds of the legs in order are those of the code at its positions. -/
theorem c1NumOfExC_rel {Dn M r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (ex exC : C1LegEx Dn M)
    (hk : exC.1.1 = (c1LegPosE a.1 a.2).map fun m => ex.1.1.getD m false) (hr : exC.2 = ex.2) (l : Fin r') :
    List.Forall₂ (fun p p' => c1NumOfEx X r₁ r₂ a ex l p = c1NumOfExC X r₁ r₂ a exC l p')
      (c1LegPosE a.1 a.2) (c1LegPosE (a.1.map (arrItemCanon (𝐓𝐋𝐔).σ)) a.2) := by
  have hlen : (c1LegPosE a.1 a.2).length = (c1LegPosE (a.1.map (arrItemCanon (𝐓𝐋𝐔).σ)) a.2).length :=
    (c1LegPosE_canon_length (𝐓𝐋𝐔).σ a.1 a.2).symm
  have hnd' : (c1LegPosE (a.1.map (arrItemCanon (𝐓𝐋𝐔).σ)) a.2).Nodup := c1LegPosE_nodup _ _
  have hK : List.Forall₂ (fun p p' => ex.1.1.getD p false =
      exC.1.1.getD ((c1LegPosE (a.1.map (arrItemCanon (𝐓𝐋𝐔).σ)) a.2).idxOf p') false)
      (c1LegPosE a.1 a.2) (c1LegPosE (a.1.map (arrItemCanon (𝐓𝐋𝐔).σ)) a.2) := by
    rw [List.forall₂_iff_get]
    refine ⟨hlen, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem]
    rw [hnd'.idxOf_getElem, hk]
    simp [List.getD_eq_getElem?_getD, h1]
  have hR := c1LegRank_rel _ _ hK (c1LegPosE_nodup _ _) hnd'
  refine (forall₂_and_of hK hR).imp fun p p' h => ?_
  unfold c1NumOfEx c1NumOfExC
  rw [hr]
  exact c1NumOfE_congr X r₁ r₂ _ _ _ _ _ _ l h.1 h.2

/-- **The items read at the shortened code are the items of the key** (`c1ItemsFE`), when the kinds of the legs in
order are those of the code at its positions. -/
theorem c1ItemsFC_eq {Dn M r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (ex exC : C1LegEx Dn M)
    (hk : exC.1.1 = (c1LegPosE a.1 a.2).map fun m => ex.1.1.getD m false) (hr : exC.2 = ex.2)
    (ρ : Equiv.Perm 𝐕) (l : Fin r') :
    c1ItemsFC X r₁ r₂ a exC ρ l = c1ItemsFE X r₁ r₂ a ex ρ l :=
  c1ItemsE_canon (𝐓𝐋𝐔) a.1 a.2 _ _ (c1NumOfExC_rel X r₁ r₂ a ex exC hk hr l)

/-- **The last leg read at the shortened code is the last leg of the key** (`c1TailFE`), when the kinds of the legs in
order are those of the code at its positions. -/
theorem c1TailFC_eq {Dn M r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (ex exC : C1LegEx Dn M)
    (hk : exC.1.1 = (c1LegPosE a.1 a.2).map fun m => ex.1.1.getD m false) (hr : exC.2 = ex.2)
    (ρ : Equiv.Perm 𝐕) (l : Fin r') :
    c1TailFC X r₁ r₂ a exC ρ l = c1TailFE X r₁ r₂ a ex ρ l :=
  c1TailE_canon (𝐓𝐋𝐔) a.1 a.2 _ _ (c1NumOfExC_rel X r₁ r₂ a ex exC hk hr l)

/-- The items read at the shortened code do not change when the code is shortened. -/
theorem c1ItemsFC_canon {Dn M r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (ex : C1LegEx Dn M)
    (ρ : Equiv.Perm 𝐕) (l : Fin r') :
    c1ItemsFC X r₁ r₂ (arrCanon (𝐓𝐋𝐔).σ a) ex ρ l = c1ItemsFC X r₁ r₂ a ex ρ l := by
  unfold c1ItemsFC c1NumOfExC
  rw [arrCanon_idem]
  rfl

/-- The last leg read at the shortened code does not change when the code is shortened. -/
theorem c1TailFC_canon {Dn M r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (ex : C1LegEx Dn M)
    (ρ : Equiv.Perm 𝐕) (l : Fin r') :
    c1TailFC X r₁ r₂ (arrCanon (𝐓𝐋𝐔).σ a) ex ρ l = c1TailFC X r₁ r₂ a ex ρ l := by
  unfold c1TailFC c1NumOfExC
  rw [arrCanon_idem]
  rfl

end Concrete

end SymPlGH.Paper.Section14Record
