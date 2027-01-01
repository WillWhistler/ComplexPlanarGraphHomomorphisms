module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QWireBits

/-!
# The variables of the wires of an expression

See Lemma 17.27. The bit
system of a closed expression needs one variable for every bit read at an output port of an occurrence: every bit of a
wire is one of these, carried along the identities. From a counter `c` of fresh variables and the variables of the
input bits, every location of an expression receives a variable (`PExpr.locI`): the output bits of an atom take fresh
variables in order, an identity passes its input variables, a composition passes the output variables of its first
factor to its second, and a tensor product splits its input. The identities equate locations with the same variable
(`locI_idLocs`); conversely locations with the same variable carry the same bit at every assignment satisfying the
identities (`locI_consistent`), the output variables are injective (`outI_injective`), and the fresh variables of an
expression are exactly `c, …, c + nOut - 1` (`locI_range`, `locI_fresh_surj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} (nb : Fin n → ℕ) {A : Type} {inp out : A → List (Fin n)}

/-! ## Bits of words -/

/-- The number of bits of a word. -/
def wordBits (w : List (Fin n)) : ℕ := (w.map nb).sum

/-- The position of a bit in the order of the bits of its word. -/
def bitIdx : ∀ w : List (Fin n), WordBit nb w → ℕ
  | [], b => (b : Empty).elim
  | _ :: _, Sum.inl j => j
  | x :: w, Sum.inr b => nb x + bitIdx w b

/-- The index of a bit is less than the number of bits of the word. -/
theorem bitIdx_lt : ∀ (w : List (Fin n)) (b : WordBit nb w), bitIdx nb w b < wordBits nb w
  | [], b => (b : Empty).elim
  | x :: w, Sum.inl j => by
    have := j.isLt
    simp only [bitIdx, wordBits, List.map_cons, List.sum_cons]
    omega
  | x :: w, Sum.inr b => by
    have := bitIdx_lt w b
    simp only [bitIdx, wordBits, List.map_cons, List.sum_cons] at this ⊢
    omega

/-- The index of a bit determines the bit. -/
theorem bitIdx_injective : ∀ w : List (Fin n), Function.Injective (bitIdx nb w)
  | [], b, _, _ => (b : Empty).elim
  | x :: w, Sum.inl j, Sum.inl j', h => by simp only [bitIdx] at h; rw [Fin.ext h]
  | x :: w, Sum.inl j, Sum.inr b, h => by simp only [bitIdx] at h; have := j.isLt; omega
  | x :: w, Sum.inr b, Sum.inl j, h => by simp only [bitIdx] at h; have := j.isLt; omega
  | x :: w, Sum.inr b, Sum.inr b', h => by
    simp only [bitIdx, Nat.add_left_cancel_iff] at h
    rw [bitIdx_injective w h]

/-- Every index below the number of bits is the index of a bit. -/
theorem bitIdx_surj : ∀ (w : List (Fin n)) (i : ℕ), i < wordBits nb w → ∃ b, bitIdx nb w b = i
  | [], i, h => by simp [wordBits] at h
  | x :: w, i, h => by
    by_cases hi : i < nb x
    · exact ⟨Sum.inl ⟨i, hi⟩, rfl⟩
    · obtain ⟨b, hb⟩ := bitIdx_surj w (i - nb x) (by
        simp only [wordBits, List.map_cons, List.sum_cons] at h
        simp only [wordBits]
        omega)
      exact ⟨Sum.inr b, by simp only [bitIdx, hb]; omega⟩

/-- The bits of a concatenation, split into the bits of the two words. -/
def wordBitSplit : ∀ u u' : List (Fin n), WordBit nb (u ++ u') → WordBit nb u ⊕ WordBit nb u'
  | [], _, b => Sum.inr b
  | _ :: _, _, Sum.inl j => Sum.inl (Sum.inl j)
  | _ :: u, u', Sum.inr b => Sum.map Sum.inr id (wordBitSplit u u' b)

/-- Splitting an appended bit recovers it. -/
theorem wordBitSplit_append : ∀ (u u' : List (Fin n)) (s : WordBit nb u ⊕ WordBit nb u'),
    wordBitSplit nb u u' (wordBitAppend nb u u' s) = s
  | [], _, Sum.inl b => Empty.elim b
  | [], _, Sum.inr _ => rfl
  | _ :: _, _, Sum.inl (Sum.inl _) => rfl
  | _ :: u, u', Sum.inl (Sum.inr b) => by
    simp only [wordBitAppend, wordBitSplit, wordBitSplit_append u u' (Sum.inl b)]
    rfl
  | _ :: u, u', Sum.inr b => by
    simp only [wordBitAppend, wordBitSplit, wordBitSplit_append u u' (Sum.inr b)]
    rfl

/-- Appending a split bit recovers it. -/
theorem wordBitAppend_split : ∀ (u u' : List (Fin n)) (b : WordBit nb (u ++ u')),
    wordBitAppend nb u u' (wordBitSplit nb u u' b) = b
  | [], _, _ => rfl
  | _ :: _, _, Sum.inl _ => rfl
  | _ :: u, u', Sum.inr b => by
    have h := wordBitAppend_split u u' b
    simp only [wordBitSplit]
    rcases hs : wordBitSplit nb u u' b with s | s <;> rw [hs] at h <;>
      simp only [Sum.map_inl, Sum.map_inr, id, wordBitAppend, h]

/-- Appending bits is injective. -/
theorem wordBitAppend_injective (u u' : List (Fin n)) : Function.Injective (wordBitAppend nb u u') :=
  fun s t h => by rw [← wordBitSplit_append nb u u' s, h, wordBitSplit_append]

/-! ## The variables of the locations -/

/-- The number of fresh variables of an expression: the bits at the outputs of its occurrences. -/
def PExpr.nOut : ∀ {u v : List (Fin n)}, PExpr A inp out u v → ℕ
  | _, _, .atom a => wordBits nb (out a)
  | _, _, .id _ => 0
  | _, _, .comp f g => PExpr.nOut f + PExpr.nOut g
  | _, _, .tensor f g => PExpr.nOut f + PExpr.nOut g

/-- **The variables of the output bits of an expression**, from the counter `c` and the variables `ι` of its input
bits. -/
def PExpr.outI : ∀ {u v : List (Fin n)}, PExpr A inp out u v → ℕ → (WordBit nb u → ℕ) → WordBit nb v → ℕ
  | _, _, .atom a, c, _ => fun b => c + bitIdx nb (out a) b
  | _, _, .id _, _, ι => ι
  | _, _, .comp f g, c, ι => PExpr.outI g (c + PExpr.nOut nb f) (PExpr.outI f c ι)
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, c, ι => fun b =>
      Sum.elim (PExpr.outI f c (fun b => ι (wordBitAppend nb u u' (Sum.inl b))))
        (PExpr.outI g (c + PExpr.nOut nb f) (fun b => ι (wordBitAppend nb u u' (Sum.inr b))))
        (wordBitSplit nb v v' b)

/-- **The variables of the bits of the wires of an expression.** -/
def PExpr.wireI : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), ℕ → (WordBit nb u → ℕ) → WireBit nb e → ℕ
  | _, _, .atom _, _, _ => fun b => (b : Empty).elim
  | _, _, .id _, _, _ => fun b => (b : Empty).elim
  | _, _, .comp f g, c, ι => Sum.elim (PExpr.wireI f c ι)
      (Sum.elim (PExpr.outI nb f c ι) (PExpr.wireI g (c + PExpr.nOut nb f) (PExpr.outI nb f c ι)))
  | _, _, .tensor (u := u) (u' := u') f g, c, ι => Sum.elim
      (PExpr.wireI f c (fun b => ι (wordBitAppend nb u u' (Sum.inl b))))
      (PExpr.wireI g (c + PExpr.nOut nb f) (fun b => ι (wordBitAppend nb u u' (Sum.inr b))))

/-- **The variables of the locations of an expression.** -/
def PExpr.locI {u v : List (Fin n)} (e : PExpr A inp out u v) (c : ℕ) (ι : WordBit nb u → ℕ) : Loc nb e → ℕ :=
  Sum.elim (PExpr.wireI nb e c ι) (Sum.elim (PExpr.outI nb e c ι) ι)

section Loc

variable {u v w : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out v w) (c : ℕ)
  (ι : WordBit nb u → ℕ)

/-- The variable of a location in the first factor of a composite. -/
theorem locI_compL (l : Loc nb f) :
    PExpr.locI nb (.comp f g) c ι (locCompL nb f g l) = PExpr.locI nb f c ι l := by
  rcases l with b | b | b <;> rfl

/-- The variable of a location in the second factor of a composite, shifted past the first. -/
theorem locI_compR (l : Loc nb g) :
    PExpr.locI nb (.comp f g) c ι (locCompR nb f g l) =
      PExpr.locI nb g (c + PExpr.nOut nb f) (PExpr.outI nb f c ι) l := by
  rcases l with b | b | b <;> rfl

/-- A location in a composite is in one of the two factors. -/
theorem loc_comp_cases (l : Loc nb (.comp f g)) :
    (∃ a, l = locCompL nb f g a) ∨ ∃ b, l = locCompR nb f g b := by
  rcases l with (b | b | b) | b | b
  · exact Or.inl ⟨Sum.inl b, rfl⟩
  · exact Or.inl ⟨Sum.inr (Sum.inl b), rfl⟩
  · exact Or.inr ⟨Sum.inl b, rfl⟩
  · exact Or.inr ⟨Sum.inr (Sum.inl b), rfl⟩
  · exact Or.inl ⟨Sum.inr (Sum.inr b), rfl⟩

end Loc

section Tens

variable {u v u' v' : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out u' v') (c : ℕ)
  (ι : WordBit nb (u ++ u') → ℕ)

/-- The variable of a location in the left factor of a tensor product. -/
theorem locI_tensL (l : Loc nb f) :
    PExpr.locI nb (.tensor f g) c ι (locTensL nb f g l) =
      PExpr.locI nb f c (fun b => ι (wordBitAppend nb u u' (Sum.inl b))) l := by
  rcases l with b | b | b
  · rfl
  · show Sum.elim _ _ (wordBitSplit nb v v' (wordBitAppend nb v v' (Sum.inl b))) = _
    rw [wordBitSplit_append]
    rfl
  · rfl

/-- The variable of a location in the right factor of a tensor product, shifted past the left. -/
theorem locI_tensR (l : Loc nb g) :
    PExpr.locI nb (.tensor f g) c ι (locTensR nb f g l) =
      PExpr.locI nb g (c + PExpr.nOut nb f) (fun b => ι (wordBitAppend nb u u' (Sum.inr b))) l := by
  rcases l with b | b | b
  · rfl
  · show Sum.elim _ _ (wordBitSplit nb v v' (wordBitAppend nb v v' (Sum.inr b))) = _
    rw [wordBitSplit_append]
    rfl
  · rfl

/-- A location in a tensor product is in one of the two factors. -/
theorem loc_tens_cases (l : Loc nb (.tensor f g)) :
    (∃ a, l = locTensL nb f g a) ∨ ∃ b, l = locTensR nb f g b := by
  rcases l with (b | b) | b | b
  · exact Or.inl ⟨Sum.inl b, rfl⟩
  · exact Or.inr ⟨Sum.inl b, rfl⟩
  · rw [← wordBitAppend_split nb v v' b]
    rcases wordBitSplit nb v v' b with s | s
    · exact Or.inl ⟨Sum.inr (Sum.inl s), rfl⟩
    · exact Or.inr ⟨Sum.inr (Sum.inl s), rfl⟩
  · rw [← wordBitAppend_split nb u u' b]
    rcases wordBitSplit nb u u' b with s | s
    · exact Or.inl ⟨Sum.inr (Sum.inr s), rfl⟩
    · exact Or.inr ⟨Sum.inr (Sum.inr s), rfl⟩

end Tens

/-! ## The identities -/

/-- **The identities equate locations with the same variable.** -/
theorem locI_idLocs : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (c : ℕ) (ι : WordBit nb u → ℕ),
    ∀ p ∈ idLocs nb e, PExpr.locI nb e c ι p.1 = PExpr.locI nb e c ι p.2
  | _, _, .atom _, _, _, p, hp => by simp [idLocs] at hp
  | _, _, .id w, _, _, p, hp => by
    simp only [idLocs, List.mem_map] at hp
    obtain ⟨b, -, rfl⟩ := hp
    rfl
  | _, _, .comp f g, c, ι, p, hp => by
    simp only [idLocs, List.mem_append, List.mem_map, Prod.map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp only [locI_compL]
      exact locI_idLocs f c ι q hq
    · simp only [locI_compR]
      exact locI_idLocs g _ _ q hq
  | _, _, .tensor f g, c, ι, p, hp => by
    simp only [idLocs, List.mem_append, List.mem_map, Prod.map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp only [locI_tensL]
      exact locI_idLocs f _ _ q hq
    · simp only [locI_tensR]
      exact locI_idLocs g _ _ q hq

/-! ## The range of the variables -/

/-- **Every variable of a location is an input variable or a fresh one.** -/
theorem locI_range : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (c : ℕ) (ι : WordBit nb u → ℕ)
    (l : Loc nb e), (∃ b, PExpr.locI nb e c ι l = ι b) ∨
      (c ≤ PExpr.locI nb e c ι l ∧ PExpr.locI nb e c ι l < c + PExpr.nOut nb e)
  | _, _, .atom a, c, ι, l => by
    rcases l with b | b | b
    · exact (b : Empty).elim
    · refine Or.inr ⟨Nat.le_add_right _ _, ?_⟩
      show c + bitIdx nb (out a) b < c + wordBits nb (out a)
      have := bitIdx_lt nb (out a) b
      omega
    · exact Or.inl ⟨b, rfl⟩
  | _, _, .id _, c, ι, l => by
    rcases l with b | b | b
    · exact (b : Empty).elim
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inl ⟨b, rfl⟩
  | _, _, .comp f g, c, ι, l => by
    rcases loc_comp_cases nb f g l with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [locI_compL]
      rcases locI_range f c ι a with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, by simp only [PExpr.nOut]; omega⟩
    · rw [locI_compR]
      rcases locI_range g _ _ b with ⟨m, hm⟩ | h
      · rw [hm]
        rcases locI_range f c ι (Sum.inr (Sum.inl m)) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.1, by simp only [PExpr.nOut]; exact lt_of_lt_of_le h.2 (by omega)⟩
      · exact Or.inr ⟨by omega, by simp only [PExpr.nOut]; omega⟩
  | _, _, .tensor f g, c, ι, l => by
    rcases loc_tens_cases nb f g l with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [locI_tensL]
      rcases locI_range f c _ a with ⟨m, hm⟩ | h
      · exact Or.inl ⟨_, hm⟩
      · exact Or.inr ⟨h.1, by simp only [PExpr.nOut]; omega⟩
    · rw [locI_tensR]
      rcases locI_range g _ _ b with ⟨m, hm⟩ | h
      · exact Or.inl ⟨_, hm⟩
      · exact Or.inr ⟨by omega, by simp only [PExpr.nOut]; omega⟩

/-- **The fresh variables are all used.** -/
theorem locI_fresh_surj : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (c : ℕ) (ι : WordBit nb u → ℕ)
    (i : ℕ), c ≤ i → i < c + PExpr.nOut nb e → ∃ l, PExpr.locI nb e c ι l = i
  | _, _, .atom a, c, ι, i, h1, h2 => by
    obtain ⟨b, hb⟩ := bitIdx_surj nb (out a) (i - c) (by simp only [PExpr.nOut] at h2; omega)
    exact ⟨Sum.inr (Sum.inl b), by show c + bitIdx nb (out a) b = i; omega⟩
  | _, _, .id _, c, ι, i, h1, h2 => by simp only [PExpr.nOut] at h2; omega
  | _, _, .comp f g, c, ι, i, h1, h2 => by
    by_cases hi : i < c + PExpr.nOut nb f
    · obtain ⟨l, hl⟩ := locI_fresh_surj f c ι i h1 hi
      exact ⟨locCompL nb f g l, by rw [locI_compL, hl]⟩
    · obtain ⟨l, hl⟩ := locI_fresh_surj g (c + PExpr.nOut nb f) (PExpr.outI nb f c ι) i (by omega)
        (by simp only [PExpr.nOut] at h2; omega)
      exact ⟨locCompR nb f g l, by rw [locI_compR, hl]⟩
  | _, _, .tensor f g, c, ι, i, h1, h2 => by
    by_cases hi : i < c + PExpr.nOut nb f
    · obtain ⟨l, hl⟩ := locI_fresh_surj f c _ i h1 hi
      exact ⟨locTensL nb f g l, by rw [locI_tensL, hl]⟩
    · obtain ⟨l, hl⟩ := locI_fresh_surj g (c + PExpr.nOut nb f) _ i (by omega)
        (by simp only [PExpr.nOut] at h2; omega)
      exact ⟨locTensR nb f g l, by rw [locI_tensR, hl]⟩

/-! ## Injectivity and consistency -/

/-- The output variable of a bit is the variable of its location. -/
theorem outI_eq_locI {u v : List (Fin n)} (e : PExpr A inp out u v) (c : ℕ) (ι : WordBit nb u → ℕ)
    (b : WordBit nb v) : PExpr.outI nb e c ι b = PExpr.locI nb e c ι (Sum.inr (Sum.inl b)) := rfl

/-- The output variables are in range when the input variables are. -/
theorem outI_lt {u v : List (Fin n)} (e : PExpr A inp out u v) (c : ℕ) (ι : WordBit nb u → ℕ)
    (hlt : ∀ b, ι b < c) (b : WordBit nb v) : PExpr.outI nb e c ι b < c + PExpr.nOut nb e := by
  rw [outI_eq_locI]
  rcases locI_range nb e c ι (Sum.inr (Sum.inl b)) with ⟨m', hm⟩ | h
  · rw [hm]; have := hlt m'; omega
  · exact h.2

/-- Two families of variables, of a left and a right part of the input, are disjoint. -/
private theorem split_disjoint {u u' : List (Fin n)} (ι : WordBit nb (u ++ u') → ℕ) (hι : Function.Injective ι)
    (c c' d : ℕ) (hlt : ∀ b, ι b < c) (hc : c ≤ c') (hcc : c' ≤ d) (x y : ℕ)
    (hx : (∃ b, x = ι (wordBitAppend nb u u' (Sum.inl b))) ∨ (c ≤ x ∧ x < c'))
    (hy : (∃ b, y = ι (wordBitAppend nb u u' (Sum.inr b))) ∨ d ≤ y) : x ≠ y := by
  intro hxy
  subst hxy
  rcases hx with ⟨m, hm⟩ | h1 <;> rcases hy with ⟨m', hm'⟩ | h2
  · rw [hm] at hm'
    exact absurd (wordBitAppend_injective nb u u' (hι hm')) (by simp)
  · rw [hm] at h2; have := hlt (wordBitAppend nb u u' (Sum.inl m)); omega
  · rw [hm'] at h1; have := hlt (wordBitAppend nb u u' (Sum.inr m')); omega
  · omega

/-- **The output variables are injective** when the input variables are injective and below the counter. -/
theorem outI_injective : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (c : ℕ) (ι : WordBit nb u → ℕ),
    Function.Injective ι → (∀ b, ι b < c) → Function.Injective (PExpr.outI nb e c ι)
  | _, _, .atom a, c, ι, _, _, b, b', h => bitIdx_injective nb (out a) (Nat.add_left_cancel h)
  | _, _, .id _, _, _, hι, _, b, b', h => hι h
  | _, _, .comp f g, c, ι, hι, hlt, b, b', h =>
    outI_injective g _ _ (outI_injective f c ι hι hlt) (outI_lt nb f c ι hlt) h
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, c, ι, hι, hlt, b, b', h => by
    have hι₁ : Function.Injective fun b => ι (wordBitAppend nb u u' (Sum.inl b)) :=
      fun x y hxy => Sum.inl_injective (wordBitAppend_injective nb u u' (hι hxy))
    have hι₂ : Function.Injective fun b => ι (wordBitAppend nb u u' (Sum.inr b)) :=
      fun x y hxy => Sum.inr_injective (wordBitAppend_injective nb u u' (hι hxy))
    have key : ∀ (x : WordBit nb v) (y : WordBit nb v'),
        PExpr.outI nb f c (fun b => ι (wordBitAppend nb u u' (Sum.inl b))) x ≠
          PExpr.outI nb g (c + PExpr.nOut nb f) (fun b => ι (wordBitAppend nb u u' (Sum.inr b))) y := by
      intro x y
      rw [outI_eq_locI, outI_eq_locI]
      refine split_disjoint nb ι hι c (c + PExpr.nOut nb f) (c + PExpr.nOut nb f) hlt (Nat.le_add_right _ _) le_rfl
        _ _ ?_ ?_
      · rcases locI_range nb f c _ (Sum.inr (Sum.inl x)) with ⟨m, hm⟩ | h1
        · exact Or.inl ⟨m, hm⟩
        · exact Or.inr h1
      · rcases locI_range nb g _ _ (Sum.inr (Sum.inl y)) with ⟨m, hm⟩ | h2
        · exact Or.inl ⟨m, hm⟩
        · exact Or.inr h2.1
    rw [← wordBitAppend_split nb v v' b, ← wordBitAppend_split nb v v' b']
    simp only [PExpr.outI] at h
    rcases hs : wordBitSplit nb v v' b with x | y <;> rcases hs' : wordBitSplit nb v v' b' with x' | y' <;>
      rw [hs, hs'] at h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [outI_injective f c _ hι₁ (fun _ => hlt _) h]
    · exact absurd h (key x y')
    · exact absurd h.symm (key x' y)
    · rw [outI_injective g _ _ hι₂ (fun m => by have := hlt (wordBitAppend nb u u' (Sum.inr m)); omega) h]

/-- **Locations with the same variable carry the same bit** at every assignment satisfying the identities, when the
input variables are injective and below the counter. -/
theorem locI_consistent : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (c : ℕ) (ι : WordBit nb u → ℕ),
    Function.Injective ι → (∀ b, ι b < c) → ∀ (y : Loc nb e → ZMod 2), (∀ p ∈ idLocs nb e, y p.1 = y p.2) →
      ∀ l₁ l₂, PExpr.locI nb e c ι l₁ = PExpr.locI nb e c ι l₂ → y l₁ = y l₂
  | _, _, .atom a, c, ι, hι, hlt, y, _, l₁, l₂, h => by
    congr 1
    rcases l₁ with b₁ | b₁ | b₁
    · exact (b₁ : Empty).elim
    · rcases l₂ with b₂ | b₂ | b₂
      · exact (b₂ : Empty).elim
      · rw [bitIdx_injective nb (out a) (Nat.add_left_cancel h)]
      · have := hlt b₂; change c + _ = ι b₂ at h; omega
    · rcases l₂ with b₂ | b₂ | b₂
      · exact (b₂ : Empty).elim
      · have := hlt b₁; change ι b₁ = c + _ at h; omega
      · rw [hι h]
  | _, _, .id w, c, ι, hι, _, y, hy, l₁, l₂, h => by
    have hp : ∀ b, y (Sum.inr (Sum.inl b)) = y (Sum.inr (Sum.inr b)) := fun b =>
      hy _ (List.mem_map.2 ⟨b, mem_wordBitList nb w b, rfl⟩)
    rcases l₁ with b₁ | b₁ | b₁
    · exact (b₁ : Empty).elim
    · rcases l₂ with b₂ | b₂ | b₂
      · exact (b₂ : Empty).elim
      · rw [hι h]
      · rw [hι h]; exact hp _
    · rcases l₂ with b₂ | b₂ | b₂
      · exact (b₂ : Empty).elim
      · rw [hι h]; exact (hp _).symm
      · rw [hι h]
  | _, _, .comp f g, c, ι, hι, hlt, y, hy, l₁, l₂, h => by
    have hyf : ∀ p ∈ idLocs nb f, (y ∘ locCompL nb f g) p.1 = (y ∘ locCompL nb f g) p.2 := fun p hp =>
      hy _ (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩))
    have hyg : ∀ p ∈ idLocs nb g, (y ∘ locCompR nb f g) p.1 = (y ∘ locCompR nb f g) p.2 := fun p hp =>
      hy _ (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩))
    have IHf := locI_consistent f c ι hι hlt _ hyf
    have IHg := locI_consistent g _ _ (outI_injective nb f c ι hι hlt) (outI_lt nb f c ι hlt) _ hyg
    have mixed : ∀ a b, PExpr.locI nb f c ι a = PExpr.locI nb g (c + PExpr.nOut nb f) (PExpr.outI nb f c ι) b →
        y (locCompL nb f g a) = y (locCompR nb f g b) := by
      intro a b hab
      have hb : ∃ m, PExpr.locI nb g (c + PExpr.nOut nb f) (PExpr.outI nb f c ι) b = PExpr.outI nb f c ι m := by
        rcases locI_range nb g _ _ b with h | h
        · exact h
        · exfalso
          rcases locI_range nb f c ι a with ⟨m', hm⟩ | h'
          · have := hlt m'; omega
          · omega
      obtain ⟨m, hm⟩ := hb
      have e1 : y (locCompR nb f g b) = y (locCompR nb f g (Sum.inr (Sum.inr m))) :=
        IHg b (Sum.inr (Sum.inr m)) hm
      have e2 : locCompR nb f g (Sum.inr (Sum.inr m)) = locCompL nb f g (Sum.inr (Sum.inl m)) := rfl
      rw [e1, e2]
      exact IHf a _ (hab.trans hm)
    rcases loc_comp_cases nb f g l₁ with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases loc_comp_cases nb f g l₂ with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · rw [locI_compL, locI_compL] at h; exact IHf a a' h
    · rw [locI_compL, locI_compR] at h; exact mixed a b' h
    · rw [locI_compR, locI_compL] at h; exact (mixed a' b h.symm).symm
    · rw [locI_compR, locI_compR] at h; exact IHg b b' h
  | _, _, .tensor (u := u) (u' := u') f g, c, ι, hι, hlt, y, hy, l₁, l₂, h => by
    have hyf : ∀ p ∈ idLocs nb f, (y ∘ locTensL nb f g) p.1 = (y ∘ locTensL nb f g) p.2 := fun p hp =>
      hy _ (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩))
    have hyg : ∀ p ∈ idLocs nb g, (y ∘ locTensR nb f g) p.1 = (y ∘ locTensR nb f g) p.2 := fun p hp =>
      hy _ (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩))
    have hι₁ : Function.Injective fun b => ι (wordBitAppend nb u u' (Sum.inl b)) :=
      fun x y hxy => Sum.inl_injective (wordBitAppend_injective nb u u' (hι hxy))
    have hι₂ : Function.Injective fun b => ι (wordBitAppend nb u u' (Sum.inr b)) :=
      fun x y hxy => Sum.inr_injective (wordBitAppend_injective nb u u' (hι hxy))
    have IHf := locI_consistent f c _ hι₁ (fun _ => hlt _) _ hyf
    have IHg := locI_consistent g (c + PExpr.nOut nb f) _ hι₂
      (fun m => by have := hlt (wordBitAppend nb u u' (Sum.inr m)); omega) _ hyg
    have key : ∀ a b, PExpr.locI nb f c (fun b => ι (wordBitAppend nb u u' (Sum.inl b))) a ≠
        PExpr.locI nb g (c + PExpr.nOut nb f) (fun b => ι (wordBitAppend nb u u' (Sum.inr b))) b := by
      intro a b
      refine split_disjoint nb ι hι c (c + PExpr.nOut nb f) (c + PExpr.nOut nb f) hlt (Nat.le_add_right _ _) le_rfl
        _ _ ?_ ?_
      · rcases locI_range nb f c _ a with ⟨m, hm⟩ | h1
        · exact Or.inl ⟨m, hm⟩
        · exact Or.inr h1
      · rcases locI_range nb g _ _ b with ⟨m, hm⟩ | h2
        · exact Or.inl ⟨m, hm⟩
        · exact Or.inr h2.1
    rcases loc_tens_cases nb f g l₁ with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases loc_tens_cases nb f g l₂ with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · rw [locI_tensL, locI_tensL] at h; exact IHf a a' h
    · rw [locI_tensL, locI_tensR] at h; exact absurd h (key a b')
    · rw [locI_tensR, locI_tensL] at h; exact absurd h.symm (key a' b)
    · rw [locI_tensR, locI_tensR] at h; exact IHg b b' h

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
