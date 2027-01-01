module

public import SymPlGH.Hardness.Ordinary.Coupon.Star
public import SymPlGH.Source.NoncrossingChordWord

/-!
# Closing the loops of a blob, innermost first

See Section 38. When every remaining edge of a blob is a loop,
the layout is `[term 0, term 1] ++ body`, and the free ends of the body form a duplicate-free
closed noncrossing word, an innermost pair of mates is separated in the body by readers
only, and closing its edge (`Realized.capLoop`, `Realized.cap_loop_rev`) leaves a body of the
same kind. Repeating, every loop is closed and only readers remain (`close_loops`).

The readers keep enough information to recover the outer labels of the vertices
(`TagSep`): closing an edge `e` translates the readers between its ends by
`ω(src e) *_{ω(dst e)}` and adds readers of `ω(src e)` and `ω(dst e)`, so the old readers are
recovered from the new ones by cancellation in `(O, *_i)`.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH PlanarHom
open SymPlGH.Source
open scoped BigOperators List

/-! ### An innermost pair of a noncrossing word -/

section Word

variable {α : Type} [DecidableEq α] (mate : α → α)

/-- **A nonempty closed noncrossing word has two adjacent mates.** -/
theorem exists_adjacent_mates (hfree : ∀ x, mate x ≠ x) (hinv : Function.Involutive mate) :
    ∀ (n : ℕ) (w : List α), w.length = n → w ≠ [] → w.Nodup → ChordWordClosed mate w →
      ChordWordNoncrossing mate w → ∃ l a r, w = l ++ [a, mate a] ++ r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hlen hne hnd hcl hnc
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hma : mate a ∈ rest := by
    rcases List.mem_cons.1 (hcl a (by simp)) with h | h
    · exact absurd h (hfree a)
    · exact h
  obtain ⟨inside, after, rfl⟩ := List.append_of_mem hma
  by_cases hin : inside = []
  · subst hin
    exact ⟨[], a, after, by simp⟩
  have hnd' : (a :: (inside ++ mate a :: after)).Nodup := hnd
  have ha_in : a ∉ inside := fun h => by
    simp only [List.nodup_cons, List.mem_append, List.mem_cons] at hnd'
    exact hnd'.1 (Or.inl h)
  have hma_in : mate a ∉ inside := fun h => by
    have := (List.nodup_cons.1 hnd').2
    rw [List.nodup_append] at this
    exact this.2.2 _ h _ (by simp) rfl
  have hsub_in : inside <+ a :: (inside ++ mate a :: after) :=
    ((List.sublist_append_left _ _).cons a)
  have hcl_in : ChordWordClosed mate inside := by
    intro b hb
    have hmb := hcl b (hsub_in.subset hb)
    rcases List.mem_cons.1 hmb with h | h
    · exact absurd (by rw [← h, hinv b]) (fun e : b = mate a => hma_in (e ▸ hb))
    rcases List.mem_append.1 h with h | h
    · exact h
    rcases List.mem_cons.1 h with h | h
    · exact absurd (hinv.injective h) (fun e => ha_in (e ▸ hb))
    · exfalso
      apply hnc a b
      have hb' : [b] <+ inside := List.singleton_sublist.2 hb
      have hmb' : [mate b] <+ after := List.singleton_sublist.2 h
      have := ((hb'.append ((List.Sublist.refl [mate a]).append hmb')).cons_cons a)
      simpa using this
  have hlt : inside.length < n := by rw [← hlen]; simp
  obtain ⟨l, b, r, hlr⟩ := ih _ hlt inside rfl hin (hnd.sublist hsub_in) hcl_in (hnc.sublist hsub_in)
  exact ⟨a :: l, b, r ++ mate a :: after, by rw [hlr]; simp⟩

end Word

/-! ### Free ends of a layout -/

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)

/-- The free end carried by a slot. -/
def Slot.legOf {h : ℕ} : Slot V E h → Option (E × Bool)
  | Slot.leg d => some d
  | _ => none

/-- The free ends of a layout, in order. -/
def legs {h : ℕ} (lay : List (Slot V E h)) : List (E × Bool) := lay.filterMap Slot.legOf

/-- The other end of an edge. -/
def mateEnd (d : E × Bool) : E × Bool := (d.1, !d.2)

/-- The other end of an edge is different from the given end. -/
theorem mateEnd_ne (d : E × Bool) : mateEnd d ≠ d := by
  rcases d with ⟨e, b⟩
  cases b <;> simp [mateEnd]

/-- Passing to the other end of an edge is an involution. -/
theorem mateEnd_involutive : Function.Involutive (mateEnd (E := E)) := by
  rintro ⟨e, b⟩
  simp [mateEnd]

/-- The legs of a concatenated layout are the concatenated legs. -/
theorem legs_append {h : ℕ} (A B : List (Slot V E h)) : legs (A ++ B) = legs A ++ legs B :=
  List.filterMap_append

/-- The legs of a single leg slot are that leg. -/
@[simp] theorem legs_leg {h : ℕ} (d : E × Bool) : legs [(Slot.leg d : Slot V E h)] = [d] := rfl

/-- The empty layout has no legs. -/
@[simp] theorem legs_nil {h : ℕ} : legs ([] : List (Slot V E h)) = [] := rfl

/-- A layout of tag slots has no legs. -/
theorem legs_tags {h : ℕ} (φs : List ((Fin 2 ⊕ V → Fin h) → Fin h)) :
    legs (φs.map Slot.tag) = ([] : List (E × Bool)) := by
  induction φs with
  | nil => rfl
  | cons φ φs ih => exact ih

/-- A layout splits at a pair of consecutive free ends. -/
theorem split_at_legs {h : ℕ} : ∀ (body : List (Slot V E h)) (l r : List (E × Bool)) (x y : E × Bool),
    legs body = l ++ [x, y] ++ r →
      ∃ B1 T B2, body = B1 ++ [Slot.leg x] ++ T ++ [Slot.leg y] ++ B2 ∧ legs B1 = l ∧
        legs T = [] ∧ legs B2 = r
  | [], l, r, x, y, hb => by
    exfalso
    have := congrArg List.length hb
    simp [legs] at this
  | s :: body, l, r, x, y, hb => by
    rcases s with d | φ | i
    · change d :: legs body = l ++ [x, y] ++ r at hb
      rcases l with _ | ⟨d', l⟩
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hb
        obtain ⟨rfl, hb⟩ := hb
        -- the second end is the next free end of `body`
        have : ∀ (body : List (Slot V E h)), legs body = y :: r →
            ∃ T B2, body = T ++ [Slot.leg y] ++ B2 ∧ legs T = [] ∧ legs B2 = r := by
          intro body
          induction body with
          | nil => intro h'; exact absurd h' (by simp)
          | cons s body ih =>
            intro h'
            rcases s with d | φ | i
            · change d :: legs body = y :: r at h'
              simp only [List.cons.injEq] at h'
              obtain ⟨rfl, h'⟩ := h'
              exact ⟨[], body, by simp, rfl, h'⟩
            · obtain ⟨T, B2, hT, h1, h2⟩ := ih h'
              exact ⟨Slot.tag φ :: T, B2, by rw [hT]; simp, h1, h2⟩
            · obtain ⟨T, B2, hT, h1, h2⟩ := ih h'
              exact ⟨Slot.term i :: T, B2, by rw [hT]; simp, h1, h2⟩
        obtain ⟨T, B2, hT, h1, h2⟩ := this body hb
        exact ⟨[], T, B2, by rw [hT]; simp, rfl, h1, h2⟩
      · simp only [List.cons_append, List.cons.injEq] at hb
        obtain ⟨rfl, hb⟩ := hb
        obtain ⟨B1, T, B2, hB, h1, h2, h3⟩ := split_at_legs body l r x y hb
        exact ⟨Slot.leg d :: B1, T, B2, by rw [hB]; simp, by simp [legs, Slot.legOf]; exact h1, h2, h3⟩
    · obtain ⟨B1, T, B2, hB, h1, h2, h3⟩ := split_at_legs body l r x y hb
      exact ⟨Slot.tag φ :: B1, T, B2, by rw [hB]; simp, h1, h2, h3⟩
    · obtain ⟨B1, T, B2, hB, h1, h2, h3⟩ := split_at_legs body l r x y hb
      exact ⟨Slot.term i :: B1, T, B2, by rw [hB]; simp, h1, h2, h3⟩

/-- A layout without free ends and terminals is a list of readers. -/
theorem eq_tags {h : ℕ} : ∀ (T : List (Slot V E h)), legs T = [] → (∀ i, Slot.term i ∉ T) →
    ∃ φs : List ((Fin 2 ⊕ V → Fin h) → Fin h), T = φs.map Slot.tag
  | [], _, _ => ⟨[], rfl⟩
  | s :: T, hl, ht => by
    rcases s with d | φ | i
    · exact absurd hl (by simp [legs, Slot.legOf])
    · obtain ⟨φs, hφ⟩ := eq_tags T hl fun i hi => ht i (List.mem_cons_of_mem _ hi)
      exact ⟨φ :: φs, by rw [hφ]; rfl⟩
    · exact absurd List.mem_cons_self (ht i)

/-! ### Readers that recover the outer labels -/

/-- The readers of a layout determine the outer labels of the vertices of `A`. -/
def TagSep {h : ℕ} (lay : List (Slot V E h)) (A : Finset (Fin 2 ⊕ V)) : Prop :=
  ∀ ω ω' : Fin 2 ⊕ V → Fin h, (∀ φ, Slot.tag φ ∈ lay → φ ω = φ ω') → ∀ v ∈ A, ω v = ω' v

/-- Tag separation is preserved when the layout gains tag slots. -/
theorem TagSep.mono {h : ℕ} {lay lay' : List (Slot V E h)} {A : Finset (Fin 2 ⊕ V)}
    (hs : TagSep lay A) (hsub : ∀ φ, Slot.tag φ ∈ lay → Slot.tag φ ∈ lay') : TagSep lay' A :=
  fun ω ω' hω => hs ω ω' fun φ hφ => hω φ (hsub φ hφ)

/-- Tag separation for two vertex sets gives tag separation for their union. -/
theorem TagSep.union {h : ℕ} {lay : List (Slot V E h)} {A B : Finset (Fin 2 ⊕ V)}
    (hA : TagSep lay A) (hB : TagSep lay B) : TagSep lay (A ∪ B) := fun ω ω' hω v hv => by
  rcases Finset.mem_union.mp hv with h | h
  · exact hA ω ω' hω v h
  · exact hB ω ω' hω v h

/-- Cancellation in `(O, *_i)`. -/
theorem chart_mul_cancel (i a b b' : Fin C.h) (hb : C.mul i a b = C.mul i a b') : b = b' := by
  obtain ⟨k, hk⟩ := C.mul_inv i a
  have e : ∀ c, C.mul i k (C.mul i a c) = c := fun c => by
    rw [← C.mul_assoc, C.mul_comm i k a, hk, C.mul_comm, C.mul_one]
  rw [← e b, hb, e]

/-- Capping a loop keeps tag separation. -/
theorem tagSep_capLoop {A : Finset (Fin 2 ⊕ V)} {pre post : List (Slot V E C.h)}
    {φs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h)} {e : E}
    (hs : TagSep (pre ++ [Slot.leg (e, true)] ++ φs.map Slot.tag ++ [Slot.leg (e, false)] ++ post) A) :
    TagSep (pre ++ (φs.map (translate C G e)).map Slot.tag ++
      [Slot.tag (fun ω => ω (G.src e)), Slot.tag (fun ω => ω (G.dst e))] ++ post) A := by
  intro ω ω' hω
  have hsrc := hω (fun ω => ω (G.src e)) (by simp)
  have hdst := hω (fun ω => ω (G.dst e)) (by simp)
  have hpre : ∀ φ, Slot.tag φ ∈ pre → φ ω = φ ω' := fun φ h => hω φ (by simp [h])
  have hpost : ∀ φ, Slot.tag φ ∈ post → φ ω = φ ω' := fun φ h => hω φ (by simp [h])
  have hmid : ∀ ψ ∈ φs, ψ ω = ψ ω' := fun ψ hψ => by
    have := hω (translate C G e ψ) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_map_of_mem hψ)))))
    simp only [translate] at this
    rw [hsrc, hdst] at this
    exact chart_mul_cancel C _ _ _ _ this
  apply hs ω ω'
  intro φ hφ
  rcases List.mem_append.mp hφ with hφ | hφ
  · rcases List.mem_append.mp hφ with hφ | hφ
    · rcases List.mem_append.mp hφ with hφ | hφ
      · rcases List.mem_append.mp hφ with hφ | hφ
        · exact hpre φ hφ
        · simp at hφ
      · obtain ⟨ψ, hψ, he⟩ := List.mem_map.mp hφ
        rw [Slot.tag.injEq] at he
        exact he ▸ hmid ψ hψ
    · simp at hφ
  · exact hpost φ hφ

/-- Capping a reversed loop keeps tag separation. -/
theorem tagSep_capLoopRev {A : Finset (Fin 2 ⊕ V)} {pre post : List (Slot V E C.h)}
    {φs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h)} {e : E}
    (hs : TagSep (pre ++ [Slot.leg (e, false)] ++ φs.map Slot.tag ++ [Slot.leg (e, true)] ++ post) A) :
    TagSep (pre ++ [Slot.tag (fun ω => ω (G.dst e)), Slot.tag (fun ω => ω (G.src e))] ++
      (φs.map (translate C G e)).map Slot.tag ++ post) A := by
  intro ω ω' hω
  have hsrc := hω (fun ω => ω (G.src e)) (by simp)
  have hdst := hω (fun ω => ω (G.dst e)) (by simp)
  have hpre : ∀ φ, Slot.tag φ ∈ pre → φ ω = φ ω' := fun φ h => hω φ (by simp [h])
  have hpost : ∀ φ, Slot.tag φ ∈ post → φ ω = φ ω' := fun φ h => hω φ (by simp [h])
  have hmid : ∀ ψ ∈ φs, ψ ω = ψ ω' := fun ψ hψ => by
    have := hω (translate C G e ψ) (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_map_of_mem hψ))))
    simp only [translate] at this
    rw [hsrc, hdst] at this
    exact chart_mul_cancel C _ _ _ _ this
  apply hs ω ω'
  intro φ hφ
  rcases List.mem_append.mp hφ with hφ | hφ
  · rcases List.mem_append.mp hφ with hφ | hφ
    · rcases List.mem_append.mp hφ with hφ | hφ
      · rcases List.mem_append.mp hφ with hφ | hφ
        · exact hpre φ hφ
        · simp at hφ
      · obtain ⟨ψ, hψ, he⟩ := List.mem_map.mp hφ
        rw [Slot.tag.injEq] at he
        exact he ▸ hmid ψ hψ
    · simp at hφ
  · exact hpost φ hφ

/-- The edges of a list of free ends. -/
def endEdges (w : List (E × Bool)) : Finset E := (w.map Prod.fst).toFinset

/-- Removing an innermost pair from a closed duplicate-free word. -/
theorem closed_remove {l r : List (E × Bool)} {x : E × Bool}
    (hnd : (l ++ [x, mateEnd x] ++ r).Nodup) (hcl : ChordWordClosed mateEnd (l ++ [x, mateEnd x] ++ r)) :
    ChordWordClosed mateEnd (l ++ r) ∧ ∀ d ∈ l ++ r, d.1 ≠ x.1 := by
  have hx : x ∉ l ++ r := fun h => by
    rw [List.nodup_append, List.nodup_append] at hnd
    rcases List.mem_append.mp h with h | h
    · exact hnd.1.2.2 x h x (by simp) rfl
    · exact hnd.2.2 x (by simp) x h rfl
  have hmx : mateEnd x ∉ l ++ r := fun h => by
    rw [List.nodup_append, List.nodup_append] at hnd
    rcases List.mem_append.mp h with h | h
    · exact hnd.1.2.2 _ h (mateEnd x) (by simp) rfl
    · exact hnd.2.2 (mateEnd x) (by simp) _ h rfl
  have hedge : ∀ d ∈ l ++ r, d.1 ≠ x.1 := by
    intro d hd he
    rcases d with ⟨e, b⟩
    rcases x with ⟨e', b'⟩
    simp only at he
    subst he
    cases b <;> cases b' <;> simp_all [mateEnd]
  refine ⟨fun d hd => ?_, hedge⟩
  have hm := hcl d (by
    rcases List.mem_append.mp hd with h | h
    · simp [h]
    · simp [h])
  have hne : (mateEnd d).1 ≠ x.1 := hedge d hd
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (h | h | h) | h
  · exact List.mem_append_left _ h
  · exact absurd (by rw [h]) hne
  · exact absurd (by rw [h]; rfl) hne
  · exact List.mem_append_right _ h


/-- **Closing all loops** of a blob whose layout is `[term 0, term 1] ++ body`, with a
duplicate-free closed noncrossing word of free ends in the body, innermost pairs first. -/
theorem close_loops (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    {S : Finset (Fin 2 ⊕ V)} {A : Finset (Fin 2 ⊕ V)} :
    ∀ (n : ℕ) (body : List (Slot V E C.h)) (I : Finset E), (legs body).length = n →
      (∀ i, Slot.term i ∉ body) → Realized C G S I (Slot.term 0 :: Slot.term 1 :: body) →
      TagSep (Slot.term 0 :: Slot.term 1 :: body) A → (legs body).Nodup →
      ChordWordClosed mateEnd (legs body) → ChordWordNoncrossing mateEnd (legs body) →
      (∀ d ∈ legs body, d.1 ∉ I) →
      ∃ φs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h),
        Realized C G S (I ∪ endEdges (legs body)) (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) ∧
        TagSep (E := E) (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro body I hlen hterm hR hT hnd hcl hnc hI
  by_cases hnil : legs body = []
  · obtain ⟨φs, rfl⟩ := eq_tags body hnil hterm
    refine ⟨φs, ?_, hT⟩
    rw [hnil]
    simpa [endEdges] using hR
  obtain ⟨l, x, r, hw⟩ := exists_adjacent_mates mateEnd mateEnd_ne mateEnd_involutive _ _ rfl hnil hnd
    hcl hnc
  obtain ⟨B1, T, B2, hB, h1, h2, h3⟩ := split_at_legs body l r x (mateEnd x) hw
  obtain ⟨φs, rfl⟩ := eq_tags T h2 fun i hi => hterm i (by rw [hB]; simp [hi])
  rw [hw] at hnd hcl hnc hI
  obtain ⟨hcl', hedge⟩ := closed_remove hnd hcl
  have hnd' : (l ++ r).Nodup := hnd.sublist (by simp)
  have hnc' : ChordWordNoncrossing mateEnd (l ++ r) := hnc.sublist (by simp)
  have hxI : x.1 ∉ I := hI x (by simp)
  have hlt : (l ++ r).length < n := by rw [← hlen, hw]; simp
  have hterm' : ∀ (ψs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h)) i,
      Slot.term i ∉ B1 ++ ψs.map Slot.tag ++ B2 := fun ψs i hi => by
    simp only [List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at hi
    rcases hi with hi | hi <;> exact hterm i (by rw [hB]; simp [hi])
  have hI' : ∀ d ∈ l ++ r, d.1 ∉ insert x.1 I := by
    intro d hd
    simp only [Finset.mem_insert, not_or]
    exact ⟨hedge d hd, hI d (by
      rcases List.mem_append.mp hd with h | h
      · simp [h]
      · simp [h])⟩
  have hfin : insert x.1 I ∪ endEdges (l ++ r) = I ∪ endEdges (legs body) := by
    rw [hw]
    ext e''
    simp only [endEdges, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_map,
      List.mem_append, List.mem_cons, List.not_mem_nil]
    constructor
    · rintro ((h | h) | ⟨d, hd, rfl⟩)
      · exact Or.inr ⟨x, by simp, h.symm⟩
      · exact Or.inl h
      · rcases hd with hd | hd
        · exact Or.inr ⟨d, Or.inl (Or.inl hd), rfl⟩
        · exact Or.inr ⟨d, Or.inr hd, rfl⟩
    · rintro (h | ⟨d, hd, rfl⟩)
      · exact Or.inl (Or.inr h)
      · rcases hd with (hd | hd | hd | hd) | hd
        · exact Or.inr ⟨d, Or.inl hd, rfl⟩
        · exact Or.inl (Or.inl (by rw [hd]))
        · exact Or.inl (Or.inl (by rw [hd]; rfl))
        · exact hd.elim
        · exact Or.inr ⟨d, Or.inr hd, rfl⟩
  have hlegs : ∀ ψs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h),
      legs (B1 ++ ψs.map Slot.tag ++ B2) = l ++ r := fun ψs => by
    rw [legs_append, legs_append, legs_tags, h1, h3, List.append_nil]
  have finish : ∀ ψs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h),
      Realized C G S (insert x.1 I) (Slot.term 0 :: Slot.term 1 :: (B1 ++ ψs.map Slot.tag ++ B2)) →
      TagSep (Slot.term 0 :: Slot.term 1 :: (B1 ++ ψs.map Slot.tag ++ B2)) A →
      ∃ φs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h),
        Realized C G S (I ∪ endEdges (legs body)) (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) ∧
        TagSep (E := E) (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) A := fun ψs hR2 hT2 => by
    obtain ⟨χs, hR3, hT3⟩ := ih _ hlt _ _ (by rw [hlegs]) (hterm' ψs) hR2 hT2
      (by rw [hlegs]; exact hnd') (by rw [hlegs]; exact hcl') (by rw [hlegs]; exact hnc')
      (by rw [hlegs]; exact hI')
    rw [hlegs, hfin] at hR3
    exact ⟨χs, hR3, hT3⟩
  rcases x with ⟨e, b⟩
  cases b
  · -- the target end comes first
    have hR' : Realized C G S I ((Slot.term 0 :: Slot.term 1 :: B1) ++ [Slot.leg (e, false)] ++
        φs.map Slot.tag ++ [Slot.leg (e, true)] ++ B2) := by
      rw [hB] at hR; simpa [mateEnd] using hR
    have hT' : TagSep ((Slot.term 0 :: Slot.term 1 :: B1) ++ [Slot.leg (e, false)] ++
        φs.map Slot.tag ++ [Slot.leg (e, true)] ++ B2) A := by
      rw [hB] at hT; simpa [mateEnd] using hT
    have hR2 := Realized.cap_loop_rev C G hdiag hO hR' hxI
    have hT2 := tagSep_capLoopRev C G hT'
    refine finish ([fun ω => ω (G.dst e), fun ω => ω (G.src e)] ++ φs.map (translate C G e)) ?_ ?_
    · simpa using hR2
    · simpa using hT2
  · -- the source end comes first
    have hR' : Realized C G S I ((Slot.term 0 :: Slot.term 1 :: B1) ++ [Slot.leg (e, true)] ++
        φs.map Slot.tag ++ [Slot.leg (e, false)] ++ B2) := by
      rw [hB] at hR; simpa [mateEnd] using hR
    have hT' : TagSep ((Slot.term 0 :: Slot.term 1 :: B1) ++ [Slot.leg (e, true)] ++
        φs.map Slot.tag ++ [Slot.leg (e, false)] ++ B2) A := by
      rw [hB] at hT; simpa [mateEnd] using hT
    have hR2 := Realized.capLoop C G hdiag hO hR' hxI
    have hT2 := tagSep_capLoop C G hT'
    refine finish (φs.map (translate C G e) ++ [fun ω => ω (G.src e), fun ω => ω (G.dst e)]) ?_ ?_
    · simpa using hR2
    · simpa using hT2


end SymPlGH.Hardness.Ordinary.Coupon
