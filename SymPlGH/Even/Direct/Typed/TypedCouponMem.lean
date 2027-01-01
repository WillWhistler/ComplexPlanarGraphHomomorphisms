module

public import SymPlGH.Even.Direct.CouponMemPhysical
public import SymPlGH.Evaluation.Odd.Record.RouteTypedCoupons
public import SymPlGH.Even.Direct.Replay.ReplayRespell
public import SymPlGH.Even.Direct.Route.RouteTDParts

/-!
# The coupons of the datum of the typed names as bank members

Lemma 14.35 (the coupons of the probe bank are actual), Lemma 13.25
(the typed coupons: an untyped coupon at every right lift, and the retypings of a letter between two lifts).

The typed names are placed at the placements of their names (`typedPl`). Then a typed letter is a physical letter with
the physical word, the currents and the coordinates of the canonical letter of its name, and the typed word of a word
of letters has its physical word, currents and coordinates (`typedWord_forall₂`, `wordFine_congr`,
`wordEmbed_congr`). So an untyped coupon at a right lift reads zero or is a bank member when the untyped coupon does
(`couponMem_typed_inl`, by `EvenDatumCore.couponMem_transfer`). A retyping of a letter between two lifts is the
identity on one placed letter: at one lift it is a bank member by the placed identity of the letter, and at two lifts
by the transfer from one lift (`couponMem_typed_inr`). Hence the coupons of the datum of the typed names are zero or
bank members when those of the untyped datum are (`couponsZeroOrMem_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix Kronecker

/-! ## Words with letterwise the same physical data -/

section Words

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

/-- The fine part of an origin depends only on its value under `f` and its second component. -/
theorem orFine_congr {f g : ℕ → List Bool} {x y : Letter} (ho : x.2 = y.2) (h : f x.1 = g y.1) :
    orFine f x = orFine g y := by
  unfold orFine
  rw [ho, h]

/-- The current part of an origin depends only on its value under `f` and its second component. -/
theorem orCurrent_congr {f g : ℕ → List R.PortCurrent} {x y : Letter} (ho : x.2 = y.2) (h : f x.1 = g y.1) :
    orCurrent R f x = orCurrent R g y := by
  unfold orCurrent
  rw [ho, h]

/-- The embedding of an origin depends only on its embedded value and its second component. -/
theorem orEmbed_congr {e e' : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ} {x y : Letter} (ho : x.2 = y.2) (h : e x.1 = e' y.1)
    (a : ℕ) (c : List (Fin q ⊕ Fin q)) : orEmbed e x a c = orEmbed e' y a c := by
  unfold orEmbed
  rw [ho, h]

/-- Two words with letterwise the same orientations and physical words have the same physical word. -/
theorem wordFine_congr {f g : ℕ → List Bool} :
    ∀ {U V : Word}, List.Forall₂ (fun x y => x.2 = y.2 ∧ f x.1 = g y.1) U V → wordFine f U = wordFine g V
  | _, _, .nil => rfl
  | _ :: _, _ :: _, .cons h t => by
    rw [wordFine_cons, wordFine_cons, orFine_congr h.1 h.2, wordFine_congr t]

/-- Two words with letterwise the same orientations and current words have the same current word. -/
theorem wordCurrent_congr {f g : ℕ → List R.PortCurrent} :
    ∀ {U V : Word}, List.Forall₂ (fun x y => x.2 = y.2 ∧ f x.1 = g y.1) U V →
      wordCurrent R f U = wordCurrent R g V
  | _, _, .nil => rfl
  | _ :: _, _ :: _, .cons h t => by
    rw [wordCurrent_cons, wordCurrent_cons, orCurrent_congr R h.1 h.2, wordCurrent_congr t]

/-- Two words with letterwise the same orientations, physical words and coordinates have the same coordinates. -/
theorem wordEmbed_congr {f g : ℕ → List Bool} {e e' : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ} :
    ∀ {U V : Word}, List.Forall₂ (fun x y => x.2 = y.2 ∧ f x.1 = g y.1 ∧ e x.1 = e' y.1) U V →
      ∀ l c, wordEmbed f e U l c = wordEmbed g e' V l c
  | _, _, .nil, l, c => by
    cases l <;> cases c <;> rfl
  | x :: U, y :: V, .cons h t, l, c => by
    cases l with
    | nil => rfl
    | cons a as =>
      simp only [wordEmbed]
      rw [orFine_congr h.1 h.2.1, orEmbed_congr h.1 h.2.2, wordEmbed_congr t]

end Words

/-! ## The names of the letters of a datum -/

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- The name read at the name of a letter is its canonical name. -/
theorem getElem_nameIdx_val (n : ℕ) : names[(C.nameIdx n).val] = canonName names n := by
  have hm := canonName_mem C.names_pos n
  have h : names.idxOf (canonName names n) < names.length := List.idxOf_lt_length_iff.mpr hm
  have hi : C.nameIdx (canonName names n) = ⟨_, h⟩ := by simp [nameIdx, h]
  have e : (C.nameIdx (canonName names n)).val = (C.nameIdx n).val := by rw [C.nameIdx_canonName n]
  have e1 : names[(C.nameIdx n).val] = names[(C.nameIdx (canonName names n)).val] := by
    simp only [e]
  rw [e1]
  simp only [hi]
  exact List.getElem_idxOf h

/-- The name read at the name of a letter is its canonical name. -/
theorem getElem_nameIdx (n : ℕ) : names[C.nameIdx n] = canonName names n :=
  C.getElem_nameIdx_val n

/-- The dimension of the datum letter of a letter is that of its canonical name. -/
theorem dim_lo_canon (a : Letter) : C.dim (C.lo a) = dimOf (canonName names a.1) := by
  simp only [dim, lo, nameOf_nameLetter, C.getElem_nameIdx]

end EvenDatumCore

/-! ## The typed words -/

section TypedWords

variable {V : Type} [Fintype V] [DecidableEq V] (s : Letter → Equiv.Perm V) {names : List ℕ}

/-- **The typed word of the canonical letters of a word** has letterwise the orientations and the canonical names of
the letters of the word. -/
theorem typedWord_forall₂ (hpos : 0 < names.length) : ∀ (W : Word) (μ : Equiv.Perm V),
    List.Forall₂ (fun a y => a.2 = y.2 ∧ (Nat.unpair a.1).1 = canonName names y.1 ∧ a.1 ∈ typedNames V names)
      (typedWord s (W.map (canonLetter names)) μ) W
  | [], _ => .nil
  | y :: W, μ => .cons ⟨rfl, by simp [typedLetter, canonLetter], typedName_mem V (canonName_mem hpos y.1) _⟩
      (typedWord_forall₂ hpos W _)

end TypedWords

/-- A placement placed as a physical word is placed as equal data. -/
theorem PortPlacement.PlacedAs.congr_data {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {d : ℕ}
    {Pl : PortPlacement R (Fin d)} {f f' : List Bool} {cur cur' : List R.PortCurrent}
    {emb emb' : ℕ → List (Fin q ⊕ Fin q) → ℂ} (h : Pl.PlacedAs f cur emb) (hf : f = f') (hc : cur = cur')
    (he : emb = emb') : Pl.PlacedAs f' cur' emb' := by
  subst hf hc he
  exact h

/-! ## The typed coupons -/

section Transfer

variable {q : ℕ} {P : Presentation q q} (R₀ : ResiduePalette P) {L : ExactFieldPresentation}
  (ι : P.field.K →+* L.K) (per : ℕ) {V : Type} [Fintype V] [DecidableEq V] {names : List ℕ} {dimOf : ℕ → ℕ}
  (plN : ∀ n ∈ names, PortPlacement (localExt R₀ per ι) (Fin (dimOf n)))

/-- The placements of the names of a datum, read at their indices. -/
def namePl : ∀ i : Fin names.length, PortPlacement (localExt R₀ per ι) (Fin (dimOf names[i])) :=
  fun i => plN names[i] (List.getElem_mem _)

/-- **The placements of the typed names**: a typed name at the placement of its name. -/
def typedNamePl : ∀ i : Fin (typedNames V names).length,
    PortPlacement (localExt R₀ per ι) (Fin (typedDimOf dimOf (typedNames V names)[i])) :=
  fun i => plN (Nat.unpair (typedNames V names)[i]).1 (name_mem_of_mem_typedNames V (List.getElem_mem _))

variable {R₀ ι per plN} (C₀ : EvenDatumCore L.K L.complexEmbedding names dimOf)
  (C : EvenDatumCore L.K L.complexEmbedding (typedNames V names) (typedDimOf dimOf)) (f : ℂ → L.K)
  (conj : L.K →+* L.K) {fineN : ℕ → List Bool} {embedN : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ}
  {curN : ℕ → List (localExt R₀ per ι).PortCurrent}
  (hplaced : ∀ n hn, (plN n hn).PlacedAs (fineN n) (curN n) (embedN n))

include hplaced in
/-- **A letter of the names is a physical letter** with the data of its canonical name. -/
theorem physicalLetter_named (codePl : ∀ s, PortPlacement (localExt R₀ per ι) (C₀.family.X s)) (a : Letter) :
    PhysicalLetter (C₀.fullBankLetters f conj codePl (namePl R₀ ι per plN)) C₀.lo (fun n => fineN (canonName names n))
      (fun n => embedN (canonName names n)) (fun n => curN (canonName names n)) a :=
  C₀.physicalLetter_full f conj codePl _ _ _ _ a
    ((hplaced names[C₀.nameIdx a.1] (List.getElem_mem _)).congr_data (by rw [C₀.getElem_nameIdx])
      (by rw [C₀.getElem_nameIdx]) (by rw [C₀.getElem_nameIdx]))

include hplaced in
/-- **A letter of a typed name is a physical letter** with the data of its name. -/
theorem physicalLetter_typedName (codePl : ∀ s, PortPlacement (localExt R₀ per ι) (C.family.X s)) (a : Letter)
    (ha : a.1 ∈ typedNames V names) :
    PhysicalLetter (C.fullBankLetters f conj codePl (typedNamePl R₀ ι per plN)) C.lo
      (fun c => fineN (Nat.unpair c).1) (fun c => embedN (Nat.unpair c).1) (fun c => curN (Nat.unpair c).1) a :=
  C.physicalLetter_full f conj codePl _ _ _ _ a
    ((hplaced _ (name_mem_of_mem_typedNames V (List.getElem_mem _))).congr_data
      (by rw [C.getElem_nameIdx_val, canonName_of_mem ha]) (by rw [C.getElem_nameIdx_val, canonName_of_mem ha])
      (by rw [C.getElem_nameIdx_val, canonName_of_mem ha]))

/-- The dimension of the typed letter of a typed name is that of its name. -/
theorem dim_lo_typed {a : Letter} (ha : a.1 ∈ typedNames V names) :
    C.dim (C.lo a) = dimOf (Nat.unpair a.1).1 := by
  rw [C.dim_lo_canon, canonName_of_mem ha]
  rfl

variable (s : Letter → Equiv.Perm V) (H : TypedCouponsOf C s C₀)
  (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (codePl₀ : ∀ s, PortPlacement (localExt R₀ per ι) (C₀.family.X s))
  (codePl : ∀ s, PortPlacement (localExt R₀ per ι) (C.family.X s))

include hplaced hf₀ hf in
/-- **An untyped coupon at a right lift reads zero or is a bank member when the untyped coupon
does** (Lemmas 13.25 and 14.35): the typed words have letterwise the physical words, currents,
coordinates and dimensions of the canonical
letters of the untyped words, and the entries are those of the untyped coupon. -/
theorem couponMem_typed_inl (k₀ : Fin C₀.coupons) (ρ : Equiv.Perm V) :
    ((C₀.datum f conj).alph.read (DatumTensors.Gen.coupon k₀) = 0 →
        (C.datum f conj).alph.read (DatumTensors.Gen.coupon (H.num (.inl (k₀, ρ)))) = 0) ∧
      (C₀.CouponMem R₀ ι per f conj codePl₀ (namePl R₀ ι per plN) k₀ →
        C.CouponMem R₀ ι per f conj codePl (typedNamePl R₀ ι per plN) (H.num (.inl (k₀, ρ)))) := by
  obtain ⟨hw, ht⟩ := H.num_spec (.inl (k₀, ρ))
  have F1 : List.Forall₂ (fun a y => a.2 = y.2 ∧ (Nat.unpair a.1).1 = canonName names y.1 ∧
      a.1 ∈ typedNames V names) (C.couponWords (H.num (.inl (k₀, ρ)))).1 (C₀.couponWords k₀).1 := by
    rw [hw]
    exact typedWord_forall₂ s C₀.names_pos _ _
  have F2 : List.Forall₂ (fun a y => a.2 = y.2 ∧ (Nat.unpair a.1).1 = canonName names y.1 ∧
      a.1 ∈ typedNames V names) (C.couponWords (H.num (.inl (k₀, ρ)))).2 (C₀.couponWords k₀).2 := by
    rw [hw]
    exact typedWord_forall₂ s C₀.names_pos _ _
  have hdim : ∀ {a y : Letter}, (a.2 = y.2 ∧ (Nat.unpair a.1).1 = canonName names y.1 ∧
      a.1 ∈ typedNames V names) → C.fullDim f conj (some (C.lo a)) = C₀.fullDim f conj (some (C₀.lo y)) :=
    fun h => (dim_lo_typed C h.2.2).trans ((congrArg dimOf h.2.1).trans (C₀.dim_lo_canon _).symm)
  exact C₀.couponMem_transfer R₀ ι per f conj C hf₀ hf codePl₀ (namePl R₀ ι per plN) codePl
    (typedNamePl R₀ ι per plN) k₀ (H.num (.inl (k₀, ρ)))
    (fun a _ => physicalLetter_named C₀ f conj hplaced codePl₀ a)
    (fun a _ => physicalLetter_named C₀ f conj hplaced codePl₀ a)
    (fun a ha => by
      obtain ⟨y, -, h⟩ := exists_rel_of_mem_left F1 a ha
      exact physicalLetter_typedName C f conj hplaced codePl a h.2.2)
    (fun a ha => by
      obtain ⟨y, -, h⟩ := exists_rel_of_mem_left F2 a ha
      exact physicalLetter_typedName C f conj hplaced codePl a h.2.2)
    (wordFine_congr (F1.imp fun _ _ h => ⟨h.1, (congrArg fineN h.2.1 :)⟩))
    (wordFine_congr (F2.imp fun _ _ h => ⟨h.1, (congrArg fineN h.2.1 :)⟩))
    (wordCurrent_congr _ (F1.imp fun _ _ h => ⟨h.1, (congrArg curN h.2.1 :)⟩))
    (wordCurrent_congr _ (F2.imp fun _ _ h => ⟨h.1, (congrArg curN h.2.1 :)⟩))
    (wordEmbed_congr (F1.imp fun _ _ h => ⟨h.1, (congrArg fineN h.2.1 :), (congrArg embedN h.2.1 :)⟩))
    (wordEmbed_congr (F2.imp fun _ _ h => ⟨h.1, (congrArg fineN h.2.1 :), (congrArg embedN h.2.1 :)⟩))
    (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (F1.imp fun _ _ h => hdim h)))
    (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (F2.imp fun _ _ h => hdim h)))
    (fun o i => by rw [ht]; rfl)

include hplaced hf in
/-- **A retyping of a letter between two lifts is a bank member** (Lemma 13.25, the tensor rule at two lifts): the
identity on one placed letter at one lift, and between two lifts by the transfer from one lift. -/
theorem couponMem_typed_inr (i : Fin names.length) (o : Bool) (l l' : Equiv.Perm V) :
    C.CouponMem R₀ ι per f conj codePl (typedNamePl R₀ ι per plN) (H.num (.inr (i, o, l, l'))) := by
  obtain ⟨hw, ht⟩ := H.num_spec (.inr (i, o, l, l))
  obtain ⟨hw', ht'⟩ := H.num_spec (.inr (i, o, l, l'))
  have hmem : ∀ μ, (typedLetter s (names[i], o) μ).1 ∈ typedNames V names :=
    fun μ => typedName_mem V (List.getElem_mem _) _
  have hphys : ∀ μ, PhysicalLetter (C.fullBankLetters f conj codePl (typedNamePl R₀ ι per plN)) C.lo
      (fun c => fineN (Nat.unpair c).1) (fun c => embedN (Nat.unpair c).1) (fun c => curN (Nat.unpair c).1)
      (typedLetter s (names[i], o) μ) :=
    fun μ => physicalLetter_typedName C f conj hplaced codePl _ (hmem μ)
  have hdiag : C.CouponMem R₀ ι per f conj codePl (typedNamePl R₀ ι per plN) (H.num (.inr (i, o, l, l))) := by
    refine C.couponMem_of_identity R₀ ι per f conj hf codePl (typedNamePl R₀ ι per plN)
      (fine := fun c => fineN (Nat.unpair c).1) (embed := fun c => embedN (Nat.unpair c).1)
      (cur := fun c => curN (Nat.unpair c).1) _ (fun a ha => ?_)
      (by rw [hw]; rfl) (fun o' i' => by rw [ht]; rfl)
    rw [hw] at ha
    obtain rfl := List.mem_singleton.mp ha
    exact hphys l
  have hrel : ∀ μ μ', List.Forall₂ (fun a b => a.2 = b.2 ∧ (Nat.unpair a.1).1 = (Nat.unpair b.1).1 ∧
      a.1 ∈ typedNames V names) [typedLetter s (names[i], o) μ] [typedLetter s (names[i], o) μ'] :=
    fun μ μ' => .cons ⟨rfl, by simp [typedLetter], hmem μ⟩ .nil
  have hdim : ∀ {a b : Letter}, (a.2 = b.2 ∧ (Nat.unpair a.1).1 = (Nat.unpair b.1).1 ∧ a.1 ∈ typedNames V names) →
      b.1 ∈ typedNames V names → C.fullDim f conj (some (C.lo a)) = C.fullDim f conj (some (C.lo b)) :=
    fun h hb => (dim_lo_typed C h.2.2).trans ((congrArg dimOf h.2.1).trans (dim_lo_typed C hb).symm)
  have hwi : (C.couponWords (H.num (.inr (i, o, l, l')))).1 = (C.couponWords (H.num (.inr (i, o, l, l)))).1 := by
    rw [hw, hw']
    rfl
  have F2 := hrel l' l
  have hw2' : (C.couponWords (H.num (.inr (i, o, l, l')))).2 = [typedLetter s (names[i], o) l'] := by
    rw [hw']
    rfl
  have hw2 : (C.couponWords (H.num (.inr (i, o, l, l)))).2 = [typedLetter s (names[i], o) l] := by
    rw [hw]
    rfl
  have hw1 : (C.couponWords (H.num (.inr (i, o, l, l)))).1 = [typedLetter s (names[i], o) l] := by
    rw [hw]
    rfl
  refine (C.couponMem_transfer R₀ ι per f conj C hf hf codePl (typedNamePl R₀ ι per plN) codePl
    (typedNamePl R₀ ι per plN) (fine := fun c => fineN (Nat.unpair c).1) (fine₂ := fun c => fineN (Nat.unpair c).1)
    (embed := fun c => embedN (Nat.unpair c).1) (embed₂ := fun c => embedN (Nat.unpair c).1)
    (cur := fun c => curN (Nat.unpair c).1) (cur₂ := fun c => curN (Nat.unpair c).1)
    (H.num (.inr (i, o, l, l))) (H.num (.inr (i, o, l, l')))
    (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_) (by rw [hwi]) ?_ (by rw [hwi]) ?_
    (fun _ _ => by rw [hwi]) ?_ (by rw [hwi]; exact List.forall₂_refl _) ?_
    (fun o' i' => by rw [ht, ht']; rfl)).2 hdiag
  · rw [hw1] at ha
    obtain rfl := List.mem_singleton.mp ha
    exact hphys l
  · rw [hw2] at ha
    obtain rfl := List.mem_singleton.mp ha
    exact hphys l
  · rw [hwi, hw1] at ha
    obtain rfl := List.mem_singleton.mp ha
    exact hphys l
  · rw [hw2'] at ha
    obtain rfl := List.mem_singleton.mp ha
    exact hphys l'
  · rw [hw2', hw2]
    exact wordFine_congr (F2.imp fun _ _ h => ⟨h.1, (congrArg fineN h.2.1 :)⟩)
  · rw [hw2', hw2]
    exact wordCurrent_congr _ (F2.imp fun _ _ h => ⟨h.1, (congrArg curN h.2.1 :)⟩)
  · rw [hw2', hw2]
    exact wordEmbed_congr (F2.imp fun _ _ h => ⟨h.1, (congrArg fineN h.2.1 :), (congrArg embedN h.2.1 :)⟩)
  · rw [hw2', hw2]
    exact .cons (hdim ⟨rfl, by simp [typedLetter], hmem l'⟩ (hmem l)) .nil

include hplaced hf₀ hf H in
/-- **The coupons of the datum of the typed names read zero or are bank members when those of the untyped datum do**
(Lemmas 13.25 and 14.35), the typed names placed at the placements of their names. -/
theorem couponsZeroOrMem_typed (h₀ : C₀.CouponsZeroOrMem R₀ ι per f conj codePl₀ (namePl R₀ ι per plN)) :
    C.CouponsZeroOrMem R₀ ι per f conj codePl (typedNamePl R₀ ι per plN) := by
  intro k
  obtain ⟨c, rfl⟩ : ∃ c, H.num c = k :=
    ⟨typedCouponNumbering V C₀.coupons names (Fin.cast H.coupons.symm k), Fin.ext (by simp [TypedCouponsOf.num])⟩
  rcases c with ⟨k₀, ρ⟩ | ⟨i, o, l, l'⟩
  · rcases h₀ k₀ with h | h
    · exact Or.inl ((couponMem_typed_inl C₀ C f conj hplaced s H hf₀ hf codePl₀ codePl k₀ ρ).1 h)
    · exact Or.inr ((couponMem_typed_inl C₀ C f conj hplaced s H hf₀ hf codePl₀ codePl k₀ ρ).2 h)
  · exact Or.inr (couponMem_typed_inr C₀ C f conj hplaced s H hf codePl i o l l')

end Transfer

end SymPlGH.Record.Direct
