module

public import SymPlGH.Evaluation.Odd.Record.CupStates
public import SymPlGH.Evaluation.Odd.Record.Bending

/-!
# The distributed tree of a tree state without grows

Lemma 15.18 and Theorem 15.20 (inside the perimeter every coupon is a state, inserted
with its reference loop past the letters before it), Theorem 15.20.

A coupon without input inserted in the gap after `l` letters is the cap step of a cup state on a
tree state: the coupon node replaces a multiplier position of that gap, and the positions before
it are twisted by `α_h` (`rep_insertAt`). The slot words of tree states have a multiplier position
at the start and after every letter (`MultAfter`), so every gap has one.

* `MultAfter`, `multAfter_append`, `multAfter_replace`, `multAfter_canon`.
* `SlotWord.exists_split_gap`: a slot word with `MultAfter` splits at a multiplier position of
  the gap after `l` letters.
* `FlatRep`, `rep_insertAt`, `treeOf_rep_flat`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-- **A multiplier position at the start and after every letter position** of a list of position
types, and the last position a multiplier. -/
def MultAfter {α : Type} (ts : List (Option α)) : Prop :=
  ts.head? = some none ∧ ts.IsChain (fun x y => x ≠ none → y = none) ∧ ∀ x ∈ ts.getLast?, x = none

/-- A list with multiplications after is nonempty. -/
theorem multAfter_ne_nil {α : Type} {ts : List (Option α)} (h : MultAfter ts) : ts ≠ [] := by
  intro e
  rw [e] at h
  simp [MultAfter] at h

/-- Multiplications after are closed under concatenation. -/
theorem multAfter_append {α : Type} {A B : List (Option α)} (hA : MultAfter A) (hB : MultAfter B) :
    MultAfter (A ++ B) := by
  have hA0 := multAfter_ne_nil hA
  have hB0 := multAfter_ne_nil hB
  refine ⟨?_, List.isChain_append.mpr ⟨hA.2.1, hB.2.1, fun x hx y _ hne => absurd (hA.2.2 x hx) hne⟩,
    ?_⟩
  · rw [List.head?_append_of_ne_nil _ hA0]
    exact hA.1
  · rw [List.getLast?_append_of_ne_nil _ hB0]
    exact hB.2.2

/-- **Replacing one position by a list with `MultAfter`** keeps `MultAfter`. -/
theorem multAfter_replace {α : Type} (T₁ T₂ C : List (Option α)) (x : Option α)
    (h : MultAfter (T₁ ++ x :: T₂)) (hC : MultAfter C) : MultAfter (T₁ ++ C ++ T₂) := by
  have hC0 := multAfter_ne_nil hC
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨c1, c2, _⟩ := List.isChain_append.mp h2
  refine ⟨?_, ?_, ?_⟩
  · cases T₁ with
    | nil =>
      rw [List.nil_append, List.head?_append_of_ne_nil _ hC0]
      exact hC.1
    | cons y T => simpa using h1
  · rw [List.append_assoc]
    refine List.isChain_append.mpr ⟨c1, List.isChain_append.mpr ⟨hC.2.1, c2.tail, ?_⟩, ?_⟩
    · intro y hy z _ hne
      exact absurd (hC.2.2 y hy) hne
    · intro y _ z hz _
      rw [List.head?_append_of_ne_nil _ hC0] at hz
      rw [hC.1] at hz
      simpa using hz.symm
  · intro y hy
    cases T₂ with
    | nil =>
      rw [List.append_nil] at hy
      rw [List.getLast?_append_of_ne_nil _ hC0] at hy
      exact hC.2.2 y hy
    | cons z T =>
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z T)] at hy
      apply h3 y
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x _)]
      rwa [List.getLast?_cons_cons]

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- The plain slot types after an empty slot have multiplications after. -/
theorem multAfter_plain : ∀ V : List (Fin R.letters), MultAfter (none :: R.slotTypes (plain V))
  | [] => ⟨rfl, List.isChain_singleton _, fun x hx => by cases hx; rfl⟩
  | a :: V => by
    have ih := multAfter_plain V
    change MultAfter (none :: some a :: (none :: R.slotTypes (plain V)))
    refine ⟨rfl, ?_, ?_⟩
    · rw [List.isChain_cons_cons, List.isChain_cons_cons]
      exact ⟨fun h => absurd rfl h, fun _ => rfl, ih.2.1⟩
    · intro y hy
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hy
      exact ih.2.2 y hy

/-- The canonical slot types have multiplications after. -/
theorem multAfter_canon (V : List (Fin R.letters)) : MultAfter (R.slotTypes (canon V)) :=
  R.multAfter_plain V

/-- The slot types after `j` multiplications are `j` empty slots followed by the slot types. -/
theorem slotTypes_multsN {w : List (Fin R.letters)} (s : SlotWord w) :
    ∀ j, R.slotTypes (SlotWord.multsN j s) = List.replicate j none ++ R.slotTypes s
  | 0 => rfl
  | j + 1 => by
    change none :: R.slotTypes (SlotWord.multsN j s) = _
    rw [slotTypes_multsN s j]
    rfl

/-- Prepending `j` empty slots shifts the letter position by `j`. -/
theorem letterPos_replicate_none (n : ℕ) (X : List (Option (Fin R.letters))) :
    ∀ j, letterPos n (List.replicate j none ++ X) = j + letterPos n X
  | 0 => by simp
  | j + 1 => by
    rw [List.replicate_succ, List.cons_append, letterPos, letterPos_replicate_none n X j]
    omega

/-- A slot word with a multiplier position first. -/
theorem exists_mult_head : ∀ {v : List (Fin R.letters)} (s : SlotWord v), MultAfter (R.slotTypes s) →
    ∃ t : SlotWord v, HEq s (SlotWord.mult t)
  | _, .nil, h => by simp [slotTypes, MultAfter] at h
  | _, .mult t, _ => ⟨t, HEq.rfl⟩
  | _, .letter _ _, h => by simp [slotTypes, MultAfter] at h

/-- **A slot word with `MultAfter` splits at a multiplier position of the gap after `l`
letters.** -/
theorem exists_split_gap (r : List (Fin R.letters)) :
    ∀ (l : List (Fin R.letters)) (s : SlotWord ((l ++ []) ++ r)), MultAfter (R.slotTypes s) →
      ∃ (s₁ : SlotWord l) (s₂ : SlotWord r),
        s = (s₁.append (SlotWord.nil.append (SlotWord.mult SlotWord.nil))).append s₂ ∧
        ∀ rest, afterLetter l.length (R.slotTypes s₁ ++ rest) = (R.slotTypes s₁).length
  | [], s, h => by
    obtain ⟨t, ht⟩ := R.exists_mult_head s h
    exact ⟨.nil, t, eq_of_heq ht, fun _ => rfl⟩
  | a :: l, s, h => by
    obtain ⟨j, t, hst⟩ := SlotWord.exists_mults_letter s a ((l ++ []) ++ r) rfl
    have hs : s = SlotWord.multsN j (SlotWord.letter a t) := eq_of_heq hst
    subst hs
    have ht : R.slotTypes (SlotWord.multsN j (SlotWord.letter a t)) =
        List.replicate j none ++ some a :: R.slotTypes t := by
      rw [R.slotTypes_multsN]
      rfl
    rw [ht] at h
    have hmt : MultAfter (R.slotTypes t) := by
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨-, c2, -⟩ := List.isChain_append.mp h2
      have hne : R.slotTypes t ≠ [] := by
        intro e
        rw [e] at h3
        have := h3 (some a) (by simp [List.getLast?_append])
        simp at this
      refine ⟨?_, c2.tail, ?_⟩
      · obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
        rw [hy] at c2 ⊢
        simp only [List.head?_cons]
        rw [List.isChain_cons_cons] at c2
        exact congrArg some (c2.1 (by simp))
      · intro y hy
        apply h3 y
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_cons_of_ne_nil hne]
        exact hy
    obtain ⟨s₁, s₂, rfl, hpos⟩ := exists_split_gap r l t hmt
    refine ⟨SlotWord.multsN j (.letter a s₁), s₂, ?_, fun rest => ?_⟩
    · rw [SlotWord.multsN_append, SlotWord.multsN_append]
      rfl
    · rw [R.slotTypes_multsN, List.append_assoc, List.length_cons]
      change letterPos l.length (List.replicate j none ++ some a :: (R.slotTypes s₁ ++ rest)) + 1 = _
      rw [R.letterPos_replicate_none]
      change _ = (List.replicate j none ++ some a :: R.slotTypes s₁).length
      simp only [List.length_append, List.length_replicate, List.length_cons]
      cases l with
      | nil =>
        have h0 : 0 = (R.slotTypes s₁).length := hpos rest
        simp only [List.length_nil, letterPos]
        omega
      | cons b l' =>
        have h0 := hpos rest
        simp only [afterLetter, List.length_cons] at h0
        simp only [List.length_cons, letterPos]
        omega

/-- Inserting a canonical word splits the slot word at the insertion point. -/
theorem insertAt_split {l r V : List (Fin R.letters)} (s₁ : SlotWord l) (s₂ : SlotWord r)
    (hpos : ∀ rest, afterLetter l.length (R.slotTypes s₁ ++ rest) = (R.slotTypes s₁).length)
    (h : R.Perms) (ν : DNode R) (T : DTree (DNode R)) :
    R.insertAt laws (T, R.slotTypes ((s₁.append (SlotWord.nil.append (SlotWord.mult SlotWord.nil))).append s₂))
        l.length h ν V =
      (R.growTree laws s₁ .nil h ν T,
        R.slotTypes ((s₁.append (SlotWord.nil.append (canon V))).append s₂)) := by
  have hts : R.slotTypes ((s₁.append (SlotWord.nil.append (SlotWord.mult SlotWord.nil))).append s₂) =
      R.slotTypes s₁ ++ none :: R.slotTypes s₂ := by
    simp [R.slotTypes_append, slotTypes]
  have hp := hpos (none :: R.slotTypes s₂)
  have hnil : R.slotTypes (s₁.append (SlotWord.nil (n := R.letters))) = R.slotTypes s₁ := by
    simp [R.slotTypes_append, slotTypes]
  simp only [insertAt, growTree, hnil]
  rw [hts, hp]
  simp [R.slotTypes_append, slotTypes]

/-- **A tree state without grows is represented, with `MultAfter`.** -/
def FlatRep {w : List (Fin R.letters)} (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (o : Option (DTree (DNode R) × List (Option (Fin R.letters)))) : Prop :=
  R.TreeRep laws M o ∧ ∀ A, o = some A → MultAfter A.2

/-- **A coupon without input inserted in a gap, on representing trees.** -/
theorem rep_insertAt {l r V : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim []) L.K) (h : R.Perms)
    (hX : R.Twisted laws h X)
    (hXr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [])
      (wordPassage (R.refPassage laws) V) X)
    (ν : DNode R) (hν : R.dOutputs ν = (R.slotTypes (canon V)).map some)
    (hin : R.dInput ν = some none)
    (hcoef : ∀ e js, R.dCoeff laws ν e js = R.canonCoeff V (R.multColumn [] X e) js)
    (M : Matrix (R.Reg × WordIdx R.letterDim ((l ++ []) ++ r)) (R.Reg × Unit) L.K)
    (acc : DTree (DNode R) × List (Option (Fin R.letters))) (hrep : R.FlatRep laws M (some acc)) :
    R.FlatRep laws (R.growOp laws l r X * M) (some (R.insertAt laws acc l.length h ν V)) := by
  obtain ⟨T, ts⟩ := acc
  obtain ⟨⟨s, rfl, hT, hlv, hdims, hty, htys, hcol⟩, hma⟩ := hrep
  have hm := hma _ rfl
  obtain ⟨s₁, s₂, rfl, hpos⟩ := R.exists_split_gap r l s hm
  rw [R.insertAt_split laws s₁ s₂ hpos h ν T]
  obtain ⟨g1, g2, g3⟩ := R.growTree_shape laws s₁ .nil (.mult .nil) s₂ h ν rfl hν T hT hlv hdims
  obtain ⟨y1, y2⟩ := R.growTree_typed laws s₁ .nil (.mult .nil) s₂ h ν rfl hν hin T hT hlv hty htys
  refine ⟨⟨(s₁.append (SlotWord.nil.append (canon V))).append s₂, rfl, g1, g2, g3, y1, y2,
    fun τ => ?_⟩, fun A hA => ?_⟩
  · have hcoef' : ∀ (dc : R.SIdx (SlotWord.mult (SlotWord.nil (n := R.letters))))
        (dV : R.SIdx (canon V)),
        R.dCoeff laws ν ((R.encS (.mult .nil) dc).headD 0) (R.encS (canon V) dV) =
          R.canonVec (X *ᵥ R.chainUnit laws (.mult .nil) dc) dV := by
      intro dc dV
      rw [hcoef]
      simp only [canonCoeff, R.decodeS_encS]
      rw [R.multColumn_mult laws]
    have hsum : ∀ f : ℕ → L.K, ∑ q ∈ Finset.range (R.posDim none), f q =
        ∑ dc : R.SIdx (SlotWord.mult (SlotWord.nil (n := R.letters))),
          f ((R.encS (.mult .nil) dc).headD 0) := by
      intro f
      rw [R.sum_range_mult]
      erw [R.sum_SIdx_mult]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      erw [R.sum_SIdx_nil]
      rfl
    rw [R.col_mul, hcol τ]
    exact (R.chainCol_growTree laws s₁ .nil (.mult .nil) s₂ h X ν rfl hν hX hXr hcoef' hsum
      (fun _ => rfl) T hT hlv hdims τ).symm
  · cases hA
    have ho : R.slotTypes ((s₁.append (SlotWord.nil.append (SlotWord.mult SlotWord.nil))).append s₂) =
        R.slotTypes s₁ ++ none :: R.slotTypes s₂ := by
      simp [R.slotTypes_append, slotTypes]
    have hn : R.slotTypes ((s₁.append (SlotWord.nil.append (canon V))).append s₂) =
        R.slotTypes s₁ ++ R.slotTypes (canon V) ++ R.slotTypes s₂ := by
      simp [R.slotTypes_append, slotTypes]
    rw [ho] at hm
    show MultAfter (R.slotTypes ((s₁.append (SlotWord.nil.append (canon V))).append s₂))
    rw [hn]
    exact multAfter_replace _ _ _ none hm (R.multAfter_canon V)


/-- A flat representation by no tree means the matrix is zero. -/
theorem flatRep_none {w : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    R.FlatRep laws M none ↔ M = 0 :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ hA => by cases hA⟩⟩

/-- Growing keeps multiplications after. -/
theorem multAfter_growAt {l r V : List (Fin R.letters)} {a : Fin R.letters}
    (s : SlotWord ((l ++ [a]) ++ r)) (hs : MultAfter (R.slotTypes s)) (h : R.Perms) (ν : DNode R)
    (T : DTree (DNode R)) : MultAfter (R.growAt laws (T, R.slotTypes s) l.length h ν V).2 := by
  obtain ⟨s₁, s₂, rfl⟩ := SlotWord.exists_split a r l s
  rw [R.growAt_split laws s₁ (.letter a .nil) s₂ rfl h ν T]
  have ho : R.slotTypes ((s₁.append (SlotWord.nil.append (SlotWord.letter a SlotWord.nil))).append s₂) =
      R.slotTypes s₁ ++ some a :: R.slotTypes s₂ := by
    simp [R.slotTypes_append, slotTypes]
  have hn : R.slotTypes ((s₁.append (SlotWord.nil.append (canon V))).append s₂) =
      R.slotTypes s₁ ++ R.slotTypes (canon V) ++ R.slotTypes s₂ := by
    simp [R.slotTypes_append, slotTypes]
  rw [ho] at hs
  show MultAfter (R.slotTypes ((s₁.append (SlotWord.nil.append (canon V))).append s₂))
  rw [hn]
  exact multAfter_replace _ _ _ (some a) hs (R.multAfter_canon V)

/-- Casting the middle of a step keeps the step tree, the step condition, the top label and the
    multiplication column of the term. -/
theorem stepTree_cast_mult (acc : DTree (DNode R) × List (Option (Fin R.letters)))
    {l r u u' V : List (Fin R.letters)} (h : u = u') (X : Expr R.signature u V)
    (ℓ' : Expr.Labels R.Perms R.readerCount
      (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u' V)) (Expr.id r))) :
    ∃ ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)),
      R.stepTree laws acc
          (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u' V)) (Expr.id r)) ℓ' =
        R.stepTree laws acc (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ℓ ∧
      (R.StepOk (h ▸ X : Expr R.signature u' V) ℓ' ↔ R.StepOk X ℓ) ∧
      R.topLabel (h ▸ X : Expr R.signature u' V) ℓ'.2.1.2.2 = R.topLabel X ℓ.2.1.2.2 ∧
      ∀ e, R.multColumn u' (R.termX laws (h ▸ X : Expr R.signature u' V) ℓ'.2.1.2.2) e =
        R.multColumn u (R.termX laws X ℓ.2.1.2.2) e := by
  subst h
  exact ⟨ℓ', rfl, Iff.rfl, rfl, fun _ => rfl⟩

/-- **The tree of a tree state without grows represents its unit value** (Section 15), with a
multiplier position at the start and after every letter. -/
theorem treeOf_rep_flat {w : List (Fin R.letters)} {t : Expr R.signature [] w}
    (ht : Bend.IsFlatTreeState t) : ∀ ℓ, R.FlatRep laws (R.termX laws t ℓ) (R.treeOf laws t ℓ) := by
  induction ht with
  | state k h =>
    intro ℓ
    obtain ⟨g, h1, h2⟩ := R.treeOf_state_cast laws h (Expr.coupon k) ℓ
    rw [h1]
    exact ⟨R.rep_state laws _ (R.term_rightLin laws _ ℓ) (.state k g) rfl rfl
      (fun e js => by rw [h2]; rfl), fun A hA => by cases hA; exact R.multAfter_canon _⟩
  | @insert l r s k h hs ih =>
    intro ℓ
    rw [R.atUnit_term_comp laws]
    simp only [treeOf]
    by_cases hc : R.topLabel (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ Expr.coupon k :
        Expr R.signature [] (R.signature.output k))) (Expr.id r)) ℓ.2.2 * R.topLabel s ℓ.2.1 = ℓ.1
    · rw [ite_eq_left hc, ite_eq_left hc]
      cases hA : R.treeOf laws s ℓ.2.1 with
      | none =>
        have h0 := ih ℓ.2.1
        rw [hA, R.flatRep_none] at h0
        rw [Option.bind_none, R.flatRep_none, h0, Matrix.mul_zero]
      | some A =>
        have hrep := ih ℓ.2.1
        rw [hA] at hrep
        rw [Option.bind_some]
        obtain ⟨ℓB, hst, hok, htop, hcolm⟩ := R.stepTree_cast_mult laws A h (Expr.coupon k) ℓ.2.2
        rw [hst, R.termX_step laws]
        by_cases hk : R.StepOk (h ▸ Expr.coupon k : Expr R.signature [] (R.signature.output k)) ℓ.2.2
        · rw [ite_eq_left hk]
          simp only [stepTree]
          rw [ite_eq_left h, ite_eq_left (hok.mp hk)]
          have hX : R.Twisted laws ℓB.2.1.2.2 (R.termX laws (h ▸ Expr.coupon k :
              Expr R.signature [] (R.signature.output k)) ℓ.2.2.2.1.2.2) := by
            have := R.twisted_termX laws (h ▸ Expr.coupon k :
              Expr R.signature [] (R.signature.output k)) ℓ.2.2.2.1.2.2
            rw [htop] at this
            exact this
          exact R.rep_insertAt laws _ _ hX (R.term_rightLin laws _ _) (.insert k ℓB.2.1.2.2) rfl rfl
            (fun e js => by rw [hcolm e]; rfl) _ A hrep
        · rw [ite_eq_right hk]
          simp only [stepTree]
          rw [ite_eq_left h, ite_eq_right (fun h' => hk (hok.mpr h')), R.flatRep_none,
            Matrix.zero_mul]
    · rw [ite_eq_right hc, ite_eq_right hc, R.flatRep_none]
  | @read l r a s hs ih =>
    intro ℓ
    rw [R.atUnit_term_comp laws]
    simp only [treeOf]
    by_cases hc : R.topLabel (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)) ℓ.2.2 * R.topLabel s ℓ.2.1 = ℓ.1
    · rw [ite_eq_left hc, ite_eq_left hc]
      cases hA : R.treeOf laws s ℓ.2.1 with
      | none =>
        have h0 := ih ℓ.2.1
        rw [hA, R.flatRep_none] at h0
        rw [Option.bind_none, R.flatRep_none, h0, Matrix.mul_zero]
      | some A =>
        have hrep := ih ℓ.2.1
        rw [hA] at hrep
        rw [Option.bind_some, R.termX_step laws, R.atUnit_term_read laws]
        simp only [stepTree]
        by_cases hk : R.StepOk (Expr.read a) ℓ.2.2
        · by_cases h1 : (1 : R.Perms) = ℓ.2.2.2.1.2.2.1
          · rw [ite_eq_left hk, ite_eq_left h1, ite_eq_left ⟨hk, h1⟩]
            have hXr := R.term_rightLin laws (Expr.read a) ℓ.2.2.2.1.2.2
            change RightLin _ _ _ (R.termX laws (Expr.read a) ℓ.2.2.2.1.2.2) at hXr
            rw [R.atUnit_term_read laws, ite_eq_left h1] at hXr
            refine ⟨R.rep_growAt laws rfl _ _ (R.twisted_wordReader laws a _) hXr
              (.read a ℓ.2.2.2.1.2.2.2) rfl rfl (fun e js => rfl) _ A hrep.1, fun B hB => ?_⟩
            cases hB
            obtain ⟨T, ts⟩ := A
            obtain ⟨s₀, hts, -⟩ := hrep.1
            have hm := hrep.2 _ rfl
            simp only at hts hm
            subst hts
            exact R.multAfter_growAt laws s₀ hm _ _ T
          · rw [ite_eq_left hk, ite_eq_right h1, R.growOp_zero, Matrix.zero_mul,
              ite_eq_right (fun h' => h1 h'.2), R.flatRep_none]
        · rw [ite_eq_right hk, Matrix.zero_mul, ite_eq_right (fun h' => hk h'.1), R.flatRep_none]
    · rw [ite_eq_right hc, ite_eq_right hc, R.flatRep_none]
  | @juxtapose w w' s s' hs hs' ih ih' =>
    intro ℓ
    rw [R.atUnit_term_tensor laws]
    simp only [treeOf]
    by_cases hc : R.topLabel s ℓ.2.1 * R.topLabel s' ℓ.2.2 = ℓ.1
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hr := ih ℓ.2.1
      have hr' := ih' ℓ.2.2
      cases hA : R.treeOf laws s ℓ.2.1 with
      | none =>
        rw [hA, R.flatRep_none] at hr
        rw [R.flatRep_none, hr, R.extendRight_zero, Matrix.zero_mul, Matrix.submatrix_zero]
        rfl
      | some A =>
        cases hA' : R.treeOf laws s' ℓ.2.2 with
        | none =>
          rw [hA', R.flatRep_none] at hr'
          rw [R.flatRep_none, hr', R.loopMap_zero, Matrix.mul_zero, Matrix.submatrix_zero]
          rfl
        | some A' =>
          rw [hA] at hr
          rw [hA'] at hr'
          exact ⟨R.rep_pair laws _ _ A A' hr.1 hr'.1, fun B hB => by
            cases hB
            exact multAfter_append (hr.2 _ rfl) (hr'.2 _ rfl)⟩
    · rw [ite_eq_right hc, ite_eq_right hc, R.flatRep_none]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
