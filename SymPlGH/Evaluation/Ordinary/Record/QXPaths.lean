module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QSysPrint

/-!
# The multiplicity paths of a closed expression and the vanishing off consistent twists

See Lemma 17.27.

Every letter carries some sector slots (`nbS`); a strand coordinate of the letter reads a sector at each of them
(`rd`). The sectors of a word, of the wires of an expression and of its locations are read slot by slot (`wordRead`,
`wireRead`, `locRead`), and an occurrence reads the sectors at the locations of its ports (`occVal_localReads`). Two
occurrences are on a common path when they have ports on a common slot of the wires (`OccAdj`); the paths are the
classes of the equivalence this generates (`XPath`, `xPathOf`).

Every atom has a fixed offset at each port slot (`offL`, Section 17: the fixed changes of the sector). When the matrix
part of every atom at the twist `τ` vanishes unless the sector read at every port slot is `τ` plus its offset, and
unless `τ = 0` for an atom reading no sector (`SecLaw`), a wire assignment of nonzero weight makes the twists a
potential of the offsets (`XPot`: at a common slot the two sides read the same sector). A potential `xOffset` is fixed
once; the twists of nonzero weight differ from it by a twist constant on every path (`twist_const_of_wireWtT`), so the
value at a twist that is not `xOffset` plus a twist constant on the paths vanishes (`valueT_eq_zero_of_secLaw`). When no
potential exists, the value vanishes at every twist (`valueT_eq_zero_of_noPot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {dS : Fin n → ℕ} (nbS : Fin n → ℕ) (rd : ∀ x, Fin (dS x) → Fin (nbS x) → Fin 2)

/-- **The sectors read on the slots of a word.** -/
def wordRead : ∀ w : List (Fin n), WordIdx dS w → WordBit nbS w → Fin 2
  | [], _, b => (b : Empty).elim
  | x :: w, o, b => Sum.elim (rd x o.1) (wordRead w o.2) b

/-- The reading of a concatenated word. -/
theorem wordRead_append : ∀ (u u' : List (Fin n)) (o : WordIdx dS (u ++ u')) (b : WordBit nbS u ⊕ WordBit nbS u'),
    wordRead nbS rd (u ++ u') o (wordBitAppend nbS u u' b) =
      Sum.elim (wordRead nbS rd u (appendEquiv dS u u' o).1) (wordRead nbS rd u' (appendEquiv dS u u' o).2) b
  | [], _, _, Sum.inl e => (e : Empty).elim
  | [], _, _, Sum.inr _ => rfl
  | _ :: _, _, _, Sum.inl (Sum.inl _) => rfl
  | _ :: u, u', o, Sum.inl (Sum.inr b) => wordRead_append u u' o.2 (Sum.inl b)
  | _ :: u, u', o, Sum.inr b => wordRead_append u u' o.2 (Sum.inr b)

variable {A : Type} {inp out : A → List (Fin n)}

/-- **The sectors read on the slots of the wires of an expression.** -/
def wireRead : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), PWires dS e → WireBit nbS e → Fin 2
  | _, _, .atom _, _, b => (b : Empty).elim
  | _, _, .id _, _, b => (b : Empty).elim
  | _, _, .comp (v := v) f g, x, b =>
      Sum.elim (wireRead f x.1) (Sum.elim (wordRead nbS rd v x.2.1) (wireRead g x.2.2)) b
  | _, _, .tensor f g, x, b => Sum.elim (wireRead f x.1) (wireRead g x.2) b

/-- **The sector read at a location.** -/
def locRead {u v : List (Fin n)} (e : PExpr A inp out u v) (x : PWires dS e) (o : WordIdx dS v) (i : WordIdx dS u) :
    Loc nbS e → Fin 2 :=
  Sum.elim (wireRead nbS rd e x) (Sum.elim (wordRead nbS rd v o) (wordRead nbS rd u i))

/-- The reading at a location in the first factor of a composite. -/
theorem locRead_compL {u v w : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out v w)
    (x : PWires dS (.comp f g)) (o : WordIdx dS w) (i : WordIdx dS u) (l : Loc nbS f) :
    locRead nbS rd (.comp f g) x o i (locCompL nbS f g l) = locRead nbS rd f x.1 x.2.1 i l := by
  rcases l with b | b | b <;> rfl

/-- The reading at a location in the second factor of a composite. -/
theorem locRead_compR {u v w : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out v w)
    (x : PWires dS (.comp f g)) (o : WordIdx dS w) (i : WordIdx dS u) (l : Loc nbS g) :
    locRead nbS rd (.comp f g) x o i (locCompR nbS f g l) = locRead nbS rd g x.2.2 o x.2.1 l := by
  rcases l with b | b | b <;> rfl

/-- The reading at a location in the left factor of a tensor product. -/
theorem locRead_tensL {u v u' v' : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out u' v')
    (x : PWires dS (.tensor f g)) (o : WordIdx dS (v ++ v')) (i : WordIdx dS (u ++ u')) (l : Loc nbS f) :
    locRead nbS rd (.tensor f g) x o i (locTensL nbS f g l) =
      locRead nbS rd f x.1 (appendEquiv dS v v' o).1 (appendEquiv dS u u' i).1 l := by
  rcases l with b | b | b
  · rfl
  · exact wordRead_append nbS rd v v' o (Sum.inl b)
  · exact wordRead_append nbS rd u u' i (Sum.inl b)

/-- The reading at a location in the right factor of a tensor product. -/
theorem locRead_tensR {u v u' v' : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out u' v')
    (x : PWires dS (.tensor f g)) (o : WordIdx dS (v ++ v')) (i : WordIdx dS (u ++ u')) (l : Loc nbS g) :
    locRead nbS rd (.tensor f g) x o i (locTensR nbS f g l) =
      locRead nbS rd g x.2 (appendEquiv dS v v' o).2 (appendEquiv dS u u' i).2 l := by
  rcases l with b | b | b
  · rfl
  · exact wordRead_append nbS rd v v' o (Sum.inr b)
  · exact wordRead_append nbS rd u u' i (Sum.inr b)

/-- The sectors read at the port slots of an atom, in the order of its output and input words. -/
def localReads (a : A) (o : WordIdx dS (out a)) (i : WordIdx dS (inp a)) : List (Fin 2) :=
  (wordBitList nbS (out a)).map (wordRead nbS rd (out a) o) ++ (wordBitList nbS (inp a)).map (wordRead nbS rd (inp a) i)

/-- **The sectors read by an occurrence are those at its locations.** -/
theorem occVal_localReads : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (k : POcc e) (x : PWires dS e)
    (o : WordIdx dS v) (i : WordIdx dS u),
      PExpr.occVal dS (localReads nbS rd) e k x o i = (portLocs nbS e k).map (locRead nbS rd e x o i)
  | _, _, .atom a, _, x, o, i => by
    simp [PExpr.occVal, localReads, portLocs, locRead, Function.comp_def]
  | _, _, .id _, k, _, _, _ => (k : Empty).elim
  | _, _, .comp f g, k, x, o, i => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · change PExpr.occVal dS (localReads nbS rd) f k x.1 x.2.1 i = List.map _ (List.map _ (portLocs nbS f k))
      rw [occVal_localReads f k x.1 x.2.1 i, List.map_map]
      exact List.map_congr_left fun l _ => (locRead_compL nbS rd f g x o i l).symm
    · change PExpr.occVal dS (localReads nbS rd) g k x.2.2 o x.2.1 = List.map _ (List.map _ (portLocs nbS g k))
      rw [occVal_localReads g k x.2.2 o x.2.1, List.map_map]
      exact List.map_congr_left fun l _ => (locRead_compR nbS rd f g x o i l).symm
  | _, _, .tensor f g, k, x, o, i => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · change PExpr.occVal dS (localReads nbS rd) f k x.1 _ _ = List.map _ (List.map _ (portLocs nbS f k))
      rw [occVal_localReads f k, List.map_map]
      exact List.map_congr_left fun l _ => (locRead_tensL nbS rd f g x o i l).symm
    · change PExpr.occVal dS (localReads nbS rd) g k x.2 _ _ = List.map _ (List.map _ (portLocs nbS g k))
      rw [occVal_localReads g k, List.map_map]
      exact List.map_congr_left fun l _ => (locRead_tensR nbS rd f g x o i l).symm

/-- **The identities equate the sectors at the equated locations.** -/
theorem locRead_idLocs {K : Type} [CommRing K] [Nontrivial K] :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (x : PWires dS e) (o : WordIdx dS v) (i : WordIdx dS u),
      PExpr.idInd (K := K) dS e x o i = 1 → ∀ p ∈ idLocs nbS e, locRead nbS rd e x o i p.1 = locRead nbS rd e x o i p.2
  | _, _, .atom _, _, _, _, _, p, hp => by simp [idLocs] at hp
  | _, _, .id w, x, o, i, h, p, hp => by
    have : o = i := by
      by_contra hne
      change (if o = i then (1 : K) else 0) = 1 at h
      simp [hne] at h
    subst this
    simp only [idLocs, List.mem_map] at hp
    obtain ⟨b, -, rfl⟩ := hp
    rfl
  | _, _, .comp f g, x, o, i, h, p, hp => by
    change PExpr.idInd dS g x.2.2 o x.2.1 * PExpr.idInd dS f x.1 x.2.1 i = (1 : K) at h
    have h01 : ∀ {a b : K}, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → a * b = 1 → a = 1 ∧ b = 1 := by
      intro a b ha hb hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
    obtain ⟨hg, hf⟩ := h01 (idInd_eq_zero_or_one _ _ _ _) (idInd_eq_zero_or_one _ _ _ _) h
    simp only [idLocs, List.mem_append, List.mem_map, Prod.map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp only [locRead_compL]
      exact locRead_idLocs f _ _ _ hf q hq
    · simp only [locRead_compR]
      exact locRead_idLocs g _ _ _ hg q hq
  | _, _, .tensor f g, x, o, i, h, p, hp => by
    change PExpr.idInd dS f x.1 _ _ * PExpr.idInd dS g x.2 _ _ = (1 : K) at h
    have h01 : ∀ {a b : K}, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → a * b = 1 → a = 1 ∧ b = 1 := by
      intro a b ha hb hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
    obtain ⟨hf, hg⟩ := h01 (idInd_eq_zero_or_one _ _ _ _) (idInd_eq_zero_or_one _ _ _ _) h
    simp only [idLocs, List.mem_append, List.mem_map, Prod.map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp only [locRead_tensL]
      exact locRead_idLocs f _ _ _ hf q hq
    · simp only [locRead_tensR]
      exact locRead_idLocs g _ _ _ hg q hq

/-! ## Paths and potentials -/

variable (e : PExpr A inp out [] []) (offL : A → List (Option (Fin 2)))

/-- The variables of the port slots of an occurrence with their offsets, none at a slot carrying no sector. -/
def occSlots (k : POcc e) : List (ℕ × Option (Fin 2)) := (portIds nbS e k).zip (offL (PExpr.atomOf e k))

/-- **Two occurrences on a common path**: they have sector slots at one variable of the wires. -/
def OccAdj (k k' : POcc e) : Prop :=
  ∃ v f f', (v, some f) ∈ occSlots nbS e offL k ∧ (v, some f') ∈ occSlots nbS e offL k'

/-- **The paths of the occurrences**: the classes of the equivalence generated by a common sector slot. -/
def XPath : Type := Quotient (Relation.EqvGen.setoid (OccAdj nbS e offL))

/-- The path of an occurrence. -/
def xPathOf (k : POcc e) : XPath nbS e offL := Quotient.mk _ k

open Classical in
/-- `XPath nbS e offL` is finite. -/
noncomputable instance xPathFintype : Fintype (XPath nbS e offL) :=
  haveI := pOccFintype e
  Quotient.fintype _

open Classical in
/-- Equality on `XPath nbS e offL` is decidable. -/
noncomputable instance xPathDecEq : DecidableEq (XPath nbS e offL) := Classical.decEq _

/-- Every multiplicity path is the path of some occurrence. -/
theorem xPathOf_surjective : Function.Surjective (xPathOf nbS e offL) := Quotient.mk_surjective

/-- **A potential of the offsets**: at a sector slot shared by two occurrences, their twists plus the offsets of their
slots agree. -/
def XPot (c : POcc e → Fin 2) : Prop :=
  ∀ k k' v (f f' : Fin 2), (v, some f) ∈ occSlots nbS e offL k → (v, some f') ∈ occSlots nbS e offL k' →
    c k + f = c k' + f'

/-! ## The vanishing off consistent twists -/

variable {K : Type} [CommRing K]

/-- **The sector law of the matrix parts** (Lemma 17.27, Clifford summands): the matrix part of an atom at the twist
`τ` vanishes unless the sector read at every sector slot is `τ` plus the offset of the slot, and unless `τ = 0` for an
atom with no sector slot. -/
def SecLaw (M₀ : ∀ a, Fin 2 → Matrix (WordIdx dS (out a)) (WordIdx dS (inp a)) K) : Prop :=
  ∀ a τ o i, M₀ a τ o i ≠ 0 →
    List.Forall₂ (fun s f => ∀ g, f = some g → s = τ + g) (localReads nbS rd a o i) (offL a) ∧
      ((∀ f ∈ offL a, f = none) → τ = 0)

variable {nbS rd e offL}

/-- A pointwise relation through a zip. -/
theorem forall₂_mem_zip {α β γ : Type} (g : α → γ) (R : γ → β → Prop) :
    ∀ (L : List α) (M : List β), List.Forall₂ R (L.map g) M → ∀ x f, (x, f) ∈ L.zip M → R (g x) f
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], h, _, _, _ => by cases h
  | y :: L, f₀ :: M, h, x, f, hm => by
    cases h with
    | cons h₁ h₂ =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact h₁
      · exact forall₂_mem_zip g R L M h₂ x f hm

/-- Members of a zip with a map. -/
theorem mem_zip_map {α β γ : Type} (g : α → γ) : ∀ (L : List α) (M : List β) (y : γ) (f : β),
    (y, f) ∈ (L.map g).zip M → ∃ x, g x = y ∧ (x, f) ∈ L.zip M
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: L, f₀ :: M, y, f, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨x, rfl, List.mem_cons_self⟩
    · obtain ⟨x', hx', hm⟩ := mem_zip_map g L M y f h
      exact ⟨x', hx', List.mem_cons_of_mem _ hm⟩

/-- A nonzero occurrence value reads consistent twists. -/
theorem occVal_ne_zero_reads (M₀ : ∀ a, Fin 2 → Matrix (WordIdx dS (out a)) (WordIdx dS (inp a)) K)
    (hlaw : SecLaw nbS rd offL M₀) (τ : Fin 2) (k : POcc e) (x : PWires dS e)
    (h : PExpr.occVal dS (fun a o i => M₀ a τ o i) e k x () () ≠ 0) :
    ∀ l f, (l, f) ∈ (portLocs nbS e k).zip (offL (PExpr.atomOf e k)) → ∀ g, f = some g →
      locRead nbS rd e x () () l = τ + g := by
  have hc := occVal_comb (μ := dS) (fun a (m : K) (r : List (Fin 2)) (_ : Unit) =>
    m ≠ 0 → List.Forall₂ (fun s f => ∀ g, f = some g → s = τ + g) r (offL a)) (fun a o i => M₀ a τ o i)
    (localReads nbS rd) (fun _ _ _ => ()) e k x () ()
  have key : ∀ {u v : List (Fin n)} (g : PExpr A inp out u v) (k : POcc g) (y : PWires dS g) (o : WordIdx dS v)
      (i : WordIdx dS u), PExpr.occVal dS (fun a o i => M₀ a τ o i ≠ 0 →
        List.Forall₂ (fun s f => ∀ g, f = some g → s = τ + g) (localReads nbS rd a o i) (offL a)) g k y o i := by
    intro u v g
    induction g with
    | atom a => intro _ _ o i h; exact (hlaw a τ o i h).1
    | id _ => intro k; exact (k : Empty).elim
    | comp f g ihf ihg =>
      intro k y o i
      rcases (k : POcc f ⊕ POcc g) with k | k
      · exact ihf k y.1 y.2.1 i
      · exact ihg k y.2.2 o y.2.1
    | tensor f g ihf ihg =>
      intro k y o i
      rcases (k : POcc f ⊕ POcc g) with k | k
      · exact ihf k y.1 _ _
      · exact ihg k y.2 _ _
  have hP := key e k x () ()
  rw [hc, occVal_localReads] at hP
  exact forall₂_mem_zip _ _ _ _ (hP h)

variable [Nontrivial K]

/-- **The twists of a wire assignment of nonzero weight are a potential of the offsets.** -/
theorem xPot_of_wireWtT (M₀ : ∀ a, Fin 2 → Matrix (WordIdx dS (out a)) (WordIdx dS (inp a)) K)
    (hlaw : SecLaw nbS rd offL M₀) (τ : POcc e → Fin 2) (x : PWires dS e)
    (hx : PExpr.wireWtT dS M₀ e τ x () () ≠ 0) : XPot nbS e offL τ := by
  rw [wireWtT_eq_prod] at hx
  have hid : PExpr.idInd (K := K) dS e x () () = 1 := by
    rcases idInd_eq_zero_or_one (K := K) e x () () with h0 | h1
    · exact absurd (by rw [h0, zero_mul]) hx
    · exact h1
  have hk : ∀ k, PExpr.occVal dS (fun a o i => M₀ a (τ k) o i) e k x () () ≠ 0 := fun k h0 =>
    hx (by rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, mul_zero])
  have hcons := locI_consistent nbS e 1 (noIds nbS) (fun a => (a : Empty).elim) (fun b => (b : Empty).elim)
    (locRead nbS rd e x () ()) (locRead_idLocs _ _ e x () () hid)
  intro k k' v f f' hv hv'
  obtain ⟨l, hl, hlm⟩ := mem_zip_map _ _ _ _ _ hv
  obtain ⟨l', hl', hlm'⟩ := mem_zip_map _ _ _ _ _ hv'
  rw [← occVal_ne_zero_reads M₀ hlaw (τ k) k x (hk k) l _ hlm f rfl,
    ← occVal_ne_zero_reads M₀ hlaw (τ k') k' x (hk k') l' _ hlm' f' rfl]
  exact hcons l l' (hl.trans hl'.symm)

/-- `a + b = (a + f) + (b + f)` in `Fin 2`. -/
theorem fin2_add_add (a b f : Fin 2) : a + b = (a + f) + (b + f) := by revert a b f; decide

/-- **Two potentials differ by a twist constant on every path.** -/
theorem xPot_add_const {c c' : POcc e → Fin 2} (hc : XPot nbS e offL c) (hc' : XPot nbS e offL c') :
    ∀ k k', Relation.EqvGen (OccAdj nbS e offL) k k' → c k + c' k = c k' + c' k' := by
  intro k k' h
  induction h with
  | rel k k' hadj =>
    obtain ⟨v, f, f', hf, hf'⟩ := hadj
    rw [fin2_add_add (c k) (c' k) f, fin2_add_add (c k') (c' k') f', hc k k' v f f' hf hf',
      hc' k k' v f f' hf hf']
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
