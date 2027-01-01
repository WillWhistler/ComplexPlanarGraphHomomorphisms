module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QSecWords

/-!
# The letters of the bits of an expression and the consistency of the sector slots

See Section 17.

Every bit of a word, of the wires and of the locations of an expression carries the letter of its strand
(`wordBitLetter`, `wireBitLetter`, `locLetter`); the identities pair bits of one letter (`idLocs_letter`), and the port
locations of an occurrence carry the letters of the words of its atom (`portLocs_letter`). The offsets of the slots of
a word are those of the positions of its bits (`offW_eq_map`). Since equal variables sit at locations of one letter
(`locI_consistent`), a variable is never a slot with an offset at one occurrence and a slot without one at another,
when the offsets are present exactly at the letters of type `X` (`occSlots_consistent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} (nb : Fin n → ℕ)

/-- **The letter of a bit of a word.** -/
def wordBitLetter : ∀ w : List (Fin n), WordBit nb w → Fin n
  | [], b => (b : Empty).elim
  | x :: _, Sum.inl _ => x
  | _ :: w, Sum.inr b => wordBitLetter w b

/-- **The position of a bit of a word.** -/
def wordBitPos : ∀ w : List (Fin n), WordBit nb w → ℕ
  | [], b => (b : Empty).elim
  | _ :: _, Sum.inl _ => 0
  | _ :: w, Sum.inr b => wordBitPos w b + 1

/-- The letter of a bit of a concatenated word. -/
theorem wordBitLetter_append : ∀ (u u' : List (Fin n)) (b : WordBit nb u ⊕ WordBit nb u'),
    wordBitLetter nb (u ++ u') (wordBitAppend nb u u' b) = Sum.elim (wordBitLetter nb u) (wordBitLetter nb u') b
  | [], _, Sum.inl e => (e : Empty).elim
  | [], _, Sum.inr _ => rfl
  | _ :: _, _, Sum.inl (Sum.inl _) => rfl
  | _ :: u, u', Sum.inl (Sum.inr b) => wordBitLetter_append u u' (Sum.inl b)
  | _ :: u, u', Sum.inr b => wordBitLetter_append u u' (Sum.inr b)

/-- **The offsets of the slots of a word at the positions of its bits.** -/
theorem offW_eq_map (f : ℕ → Option (Fin 2)) : ∀ (w : List (Fin n)) (k : ℕ),
    offW nb f w k = (wordBitList nb w).map fun b => f (k + wordBitPos nb w b)
  | [], _ => rfl
  | x :: w, k => by
    simp only [offW, wordBitList, List.map_append, List.map_map, Function.comp_def, wordBitPos, Nat.add_zero]
    rw [offW_eq_map f w (k + 1)]
    congr 1
    · rw [List.map_const', List.length_finRange]
    · refine List.map_congr_left fun b _ => ?_
      congr 1
      omega

/-- The position of a bit is within the word. -/
theorem wordBitPos_lt : ∀ (w : List (Fin n)) (b : WordBit nb w), wordBitPos nb w b < w.length
  | [], b => (b : Empty).elim
  | _ :: _, Sum.inl _ => by simp [wordBitPos]
  | _ :: w, Sum.inr b => by simp only [wordBitPos, List.length_cons]; have := wordBitPos_lt w b; omega

/-- The letter at the position of a bit is its letter. -/
theorem getElem_wordBitPos : ∀ (w : List (Fin n)) (b : WordBit nb w),
    w[wordBitPos nb w b]'(wordBitPos_lt nb w b) = wordBitLetter nb w b
  | [], b => (b : Empty).elim
  | _ :: _, Sum.inl _ => rfl
  | _ :: w, Sum.inr b => getElem_wordBitPos w b

variable (isX : Fin n → Prop) [DecidablePred isX]

/-- **The offsets of the slots of a word are present exactly at the bits of letters of type `X`.** -/
theorem wordOff_eq_map (w : List (Fin n)) (δ : ℕ → Fin 2) :
    wordOff nb isX w δ = (wordBitList nb w).map fun b =>
      if isX (wordBitLetter nb w b) then some (δ (wordBitPos nb w b)) else none := by
  rw [wordOff, offW_eq_map]
  refine List.map_congr_left fun b _ => ?_
  simp only [Nat.zero_add, xOff, wordBitPos_lt nb w b, ↓reduceDIte, getElem_wordBitPos]

variable {A : Type} {inp out : A → List (Fin n)}

/-- **The letter of a bit of the wires of an expression.** -/
def wireBitLetter : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), WireBit nb e → Fin n
  | _, _, .atom _, b => (b : Empty).elim
  | _, _, .id _, b => (b : Empty).elim
  | _, _, .comp (v := v) f g, b => Sum.elim (wireBitLetter f) (Sum.elim (wordBitLetter nb v) (wireBitLetter g)) b
  | _, _, .tensor f g, b => Sum.elim (wireBitLetter f) (wireBitLetter g) b

/-- **The letter of a location.** -/
def locLetter {u v : List (Fin n)} (e : PExpr A inp out u v) : Loc nb e → Fin n :=
  Sum.elim (wireBitLetter nb e) (Sum.elim (wordBitLetter nb v) (wordBitLetter nb u))

/-- The letter of a location in the first factor of a composite. -/
theorem locLetter_compL {u v w : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out v w) (l : Loc nb f) :
    locLetter nb (.comp f g) (locCompL nb f g l) = locLetter nb f l := by
  rcases l with b | b | b <;> rfl

/-- The letter of a location in the second factor of a composite. -/
theorem locLetter_compR {u v w : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out v w) (l : Loc nb g) :
    locLetter nb (.comp f g) (locCompR nb f g l) = locLetter nb g l := by
  rcases l with b | b | b <;> rfl

/-- The letter of a location in the left factor of a tensor product. -/
theorem locLetter_tensL {u v u' v' : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out u' v')
    (l : Loc nb f) : locLetter nb (.tensor f g) (locTensL nb f g l) = locLetter nb f l := by
  rcases l with b | b | b
  · rfl
  · exact wordBitLetter_append nb v v' (Sum.inl b)
  · exact wordBitLetter_append nb u u' (Sum.inl b)

/-- The letter of a location in the right factor of a tensor product. -/
theorem locLetter_tensR {u v u' v' : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out u' v')
    (l : Loc nb g) : locLetter nb (.tensor f g) (locTensR nb f g l) = locLetter nb g l := by
  rcases l with b | b | b
  · rfl
  · exact wordBitLetter_append nb v v' (Sum.inr b)
  · exact wordBitLetter_append nb u u' (Sum.inr b)

/-- **The identities pair bits of one letter.** -/
theorem idLocs_letter : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), ∀ p ∈ idLocs nb e,
    locLetter nb e p.1 = locLetter nb e p.2
  | _, _, .atom _, p, hp => by simp [idLocs] at hp
  | _, _, .id w, p, hp => by
    simp only [idLocs, List.mem_map] at hp
    obtain ⟨b, -, rfl⟩ := hp
    rfl
  | _, _, .comp f g, p, hp => by
    simp only [idLocs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp only [Prod.map, locLetter_compL]; exact idLocs_letter f q hq
    · simp only [Prod.map, locLetter_compR]; exact idLocs_letter g q hq
  | _, _, .tensor f g, p, hp => by
    simp only [idLocs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp only [Prod.map, locLetter_tensL]; exact idLocs_letter f q hq
    · simp only [Prod.map, locLetter_tensR]; exact idLocs_letter g q hq

/-- **The port locations of an occurrence carry the letters of the words of its atom.** -/
theorem portLocs_letter : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (k : POcc e),
    (portLocs nb e k).map (locLetter nb e) =
      (wordBitList nb (out (PExpr.atomOf e k))).map (wordBitLetter nb _) ++
        (wordBitList nb (inp (PExpr.atomOf e k))).map (wordBitLetter nb _)
  | _, _, .atom a, _ => by
    simp only [portLocs, List.map_append, List.map_map]
    rfl
  | _, _, .id _, k => (k : Empty).elim
  | _, _, .comp f g, k => by
    rcases k with k | k
    · simp only [portLocs, Sum.elim_inl, List.map_map, Function.comp_def, locLetter_compL]
      exact portLocs_letter f k
    · simp only [portLocs, Sum.elim_inr, List.map_map, Function.comp_def, locLetter_compR]
      exact portLocs_letter g k
  | _, _, .tensor f g, k => by
    rcases k with k | k
    · simp only [portLocs, Sum.elim_inl, List.map_map, Function.comp_def, locLetter_tensL]
      exact portLocs_letter f k
    · simp only [portLocs, Sum.elim_inr, List.map_map, Function.comp_def, locLetter_tensR]
      exact portLocs_letter g k

/-- Members of a zip of maps. -/
theorem mem_zip_map_eq {α β γ δ : Type} (F : α → γ) (G : β → γ) (H : β → δ) :
    ∀ (L : List α) (M : List β), L.map F = M.map G → ∀ x d, (x, d) ∈ L.zip (M.map H) →
      ∃ b, d = H b ∧ F x = G b
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: L, b :: M, h, x, d, hm => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact ⟨b, rfl, h.1⟩
    · exact mem_zip_map_eq F G H L M h.2 x d hm

open Classical in
/-- **The sector slots are consistent** (the hypothesis `hX` of the data of the closed paths): a variable is not a slot
without an offset at one occurrence and a slot with an offset at another, when the offsets of the atoms are present
exactly at the letters of type `X`. -/
theorem occSlots_consistent (e : PExpr A inp out [] []) (δo δi : A → ℕ → Fin 2) :
    ∀ k k' v f, (v, none) ∈ occSlots nb e (fun a => wordOff nb isX (out a) (δo a) ++ wordOff nb isX (inp a) (δi a)) k →
      (v, some f) ∉ occSlots nb e (fun a => wordOff nb isX (out a) (δo a) ++ wordOff nb isX (inp a) (δi a)) k' := by
  intro k k' v f h h'
  have key : ∀ (k : POcc e) (v : ℕ) (o : Option (Fin 2)),
      (v, o) ∈ occSlots nb e (fun a => wordOff nb isX (out a) (δo a) ++ wordOff nb isX (inp a) (δi a)) k →
        ∃ l, PExpr.locI nb e 1 (noIds nb) l = v ∧ (o.isSome ↔ isX (locLetter nb e l)) := by
    intro k v o hm
    unfold occSlots portIds at hm
    dsimp only at hm
    rw [wordOff_eq_map, wordOff_eq_map, List.zip_map_left] at hm
    obtain ⟨⟨l, o'⟩, hl, he⟩ := List.mem_map.mp hm
    simp only [Prod.map, id, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hL := portLocs_letter nb e k
    have hz : ((wordBitList nb (out (PExpr.atomOf e k))).map (fun b => if isX (wordBitLetter nb _ b) then
          some (δo (PExpr.atomOf e k) (wordBitPos nb _ b)) else none) ++
        (wordBitList nb (inp (PExpr.atomOf e k))).map (fun b => if isX (wordBitLetter nb _ b) then
          some (δi (PExpr.atomOf e k) (wordBitPos nb _ b)) else none)) =
        ((wordBitList nb (out (PExpr.atomOf e k))).map Sum.inl ++
          (wordBitList nb (inp (PExpr.atomOf e k))).map Sum.inr).map
          (Sum.elim (fun b => if isX (wordBitLetter nb _ b) then
              some (δo (PExpr.atomOf e k) (wordBitPos nb _ b)) else none)
            (fun b => if isX (wordBitLetter nb _ b) then
              some (δi (PExpr.atomOf e k) (wordBitPos nb _ b)) else none)) := by
      simp [List.map_append, List.map_map, Function.comp_def]
    have hL' : (portLocs nb e k).map (locLetter nb e) =
        ((wordBitList nb (out (PExpr.atomOf e k))).map Sum.inl ++
          (wordBitList nb (inp (PExpr.atomOf e k))).map Sum.inr).map
          (Sum.elim (wordBitLetter nb _) (wordBitLetter nb _)) := by
      rw [hL]; simp [List.map_append, List.map_map, Function.comp_def]
    rw [hz] at hl
    obtain ⟨b, hb, hbl⟩ := mem_zip_map_eq (locLetter nb e) (Sum.elim (wordBitLetter nb _) (wordBitLetter nb _)) _
      _ _ hL' l o' hl
    refine ⟨l, rfl, ?_⟩
    rw [hb, hbl]
    rcases b with b | b <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      by_cases hx : isX (wordBitLetter nb _ b) <;> simp [hx]
  obtain ⟨l, hl, hx⟩ := key k v none h
  obtain ⟨l', hl', hx'⟩ := key k' v (some f) h'
  have hc := locI_consistent nb e 1 (noIds nb) (fun b => (b : Empty).elim) (fun b => (b : Empty).elim)
    (fun l => if isX (locLetter nb e l) then 1 else 0)
    (fun p hp => by simp only [idLocs_letter nb e p hp]) l l' (hl.trans hl'.symm)
  have h1 : ¬ isX (locLetter nb e l) := fun hh => by simpa using hx.mpr hh
  have h2 : isX (locLetter nb e l') := hx'.mp rfl
  simp only [h1, h2, ↓reduceIte] at hc
  exact zero_ne_one hc

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
