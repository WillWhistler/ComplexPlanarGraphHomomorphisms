module

public import SymPlGH.Paper.Section14WrapCrossLayerReads
public import SymPlGH.Paper.Section14PlusCrossWrapChiDrop
public import SymPlGH.Paper.Section14PlusColourCoords

/-!
# The kept readers of an expansion read the numbers of their strands (Lemma 14.51, Lemma 14.47)

In the proof of Lemma 14.51 the readers of the colour letters of the crossings of a crossing wrap are replaced by
identities (`readDropK`); the readers kept are those of the read cups and read caps of the crossed string. The readers
kept in an expression, in order, stand at the slots `keptSlots P e` of the expression itself, with the values of its
labels (`readDropK_layer`). For a compressed expression whose leaves are identities, tables reading colour letters only,
and cups and caps of words of letters all kept or all replaced, the strands of the kept readers in order are
`keptStrands` (the letter `k` of the target of a cup, of the source of a cap); when every turn carried by such a strand
has the value given by its strand, at coordinates and turns shifted into a larger expression, the kept readers read the
numbers of their strands in order (`keptReads_of_turns`).

* `keptSlots`, `readDropK_layer`: the kept readers;
* `cupStrand`, `capStrand`, `keptStrands`, `KeptLeaves`: the strands of the kept readers of a compressed expression;
* `keptReads_of_turns`: **the kept readers read the numbers of their strands**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Kept

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **The slots of the readers kept** when the readers of the letters of `P` are replaced, in the expression itself. -/
def keptSlots (P : Fin n → Bool) : ∀ {u v : List (Fin n)}, Expr S u v → List ℕ
  | _, _, .coupon _ => []
  | _, _, .id _ => []
  | _, _, .read a => if P a then [] else [1]
  | _, _, .comp f g => (keptSlots P f).map (· + 1) ++ (keptSlots P g).map (· + (1 + Expr.arity f))
  | _, _, .tensor f g => (keptSlots P f).map (· + 1) ++ (keptSlots P g).map (· + (1 + Expr.arity f))

/-- **Numbers read at a list of slots**: the reader at the place `m` of the list reads `f m`. -/
def LayerReadsAt (sl : List ℕ) (f : ℕ → ℕ) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) :
    Prop :=
  ∀ m s, sl[m]? = some s → valsAt e ℓ s = f m

private theorem getElem?_app_map {la lb : List ℕ} {k₁ k₂ : ℕ} {m s : ℕ}
    (h : (la.map (· + k₁) ++ lb.map (· + k₂))[m]? = some s) :
    (∃ s', la[m]? = some s' ∧ s = s' + k₁) ∨
      (la.length ≤ m ∧ ∃ s', lb[m - la.length]? = some s' ∧ s = s' + k₂) := by
  by_cases hm : m < la.length
  · left
    rw [List.getElem?_append_left (by simpa using hm), List.getElem?_map] at h
    cases hl : la[m]? with
    | none => rw [hl] at h; cases h
    | some s' => rw [hl] at h; exact ⟨s', rfl, (Option.some.inj h).symm⟩
  · right
    rw [List.getElem?_append_right (by simpa using (Nat.le_of_not_lt hm)), List.length_map,
      List.getElem?_map] at h
    refine ⟨Nat.le_of_not_lt hm, ?_⟩
    cases hl : lb[m - la.length]? with
    | none => rw [hl] at h; cases h
    | some s' => rw [hl] at h; exact ⟨s', rfl, (Option.some.inj h).symm⟩

/-- The kept slots are reader slots. -/
theorem keptSlots_sub (P : Fin n → Bool) : ∀ {u v : List (Fin n)} (e : Expr S u v), ∀ s ∈ keptSlots P e,
    s ∈ readSlots e
  | _, _, .coupon _ => fun _ h => absurd h List.not_mem_nil
  | _, _, .id _ => fun _ h => absurd h List.not_mem_nil
  | _, _, .read a => fun s h => by
      simp only [keptSlots] at h
      split_ifs at h
      · exact absurd h List.not_mem_nil
      · simpa [readSlots] using h
  | _, _, .comp f g => fun s h => by
      simp only [keptSlots, List.mem_append, List.mem_map] at h
      simp only [readSlots, List.mem_append, List.mem_map]
      rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, keptSlots_sub P f x hx, rfl⟩
      · exact Or.inr ⟨x, keptSlots_sub P g x hx, rfl⟩
  | _, _, .tensor f g => fun s h => by
      simp only [keptSlots, List.mem_append, List.mem_map] at h
      simp only [readSlots, List.mem_append, List.mem_map]
      rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, keptSlots_sub P f x hx, rfl⟩
      · exact Or.inr ⟨x, keptSlots_sub P g x hx, rfl⟩

/-- A kept slot is below the arity. -/
theorem keptSlots_lt (P : Fin n → Bool) {u v : List (Fin n)} (e : Expr S u v) {m s : ℕ}
    (h : (keptSlots P e)[m]? = some s) : s < Expr.arity e :=
  readSlots_lt e s (keptSlots_sub P e s (List.mem_of_getElem? h))

/-- The readers kept in a composite: those of the first arm, then those of the second. -/
theorem layerReadsAt_comp {P : Fin n → Bool} {f : ℕ → ℕ} {u v w : List (Fin n)} (a : Expr S u v) (b : Expr S v w)
    (ℓ : Expr.Labels G readers (Expr.comp a b)) (ha : LayerReadsAt (keptSlots P a) f a ℓ.2.1)
    (hb : LayerReadsAt (keptSlots P b) (fun m => f (m + (keptSlots P a).length)) b ℓ.2.2) :
    LayerReadsAt (keptSlots P (Expr.comp a b)) f (Expr.comp a b) ℓ := by
  intro m s hm
  rcases getElem?_app_map hm with ⟨s', h', rfl⟩ | ⟨hle, s', h', rfl⟩
  · rw [valsAt_comp_left a b ℓ (keptSlots_lt P a h')]
    exact ha m s' h'
  · rw [valsAt_comp_right a b ℓ, hb _ _ h']
    exact congrArg f (Nat.sub_add_cancel hle)

/-- The readers kept in a tensor product: those of the left factor, then those of the right. -/
theorem layerReadsAt_tensor {P : Fin n → Bool} {f : ℕ → ℕ} {u v u' v' : List (Fin n)} (a : Expr S u v)
    (b : Expr S u' v') (ℓ : Expr.Labels G readers (Expr.tensor a b)) (ha : LayerReadsAt (keptSlots P a) f a ℓ.2.1)
    (hb : LayerReadsAt (keptSlots P b) (fun m => f (m + (keptSlots P a).length)) b ℓ.2.2) :
    LayerReadsAt (keptSlots P (Expr.tensor a b)) f (Expr.tensor a b) ℓ := by
  intro m s hm
  rcases getElem?_app_map hm with ⟨s', h', rfl⟩ | ⟨hle, s', h', rfl⟩
  · rw [valsAt_tensor_left a b ℓ (keptSlots_lt P a h')]
    exact ha m s' h'
  · rw [valsAt_tensor_right a b ℓ, hb _ _ h']
    exact congrArg f (Nat.sub_add_cancel hle)

/-- **The readers kept, read in the expression with the others replaced**: at the place `m` they stand at the kept
slot `m` of the expression itself, with the same value. -/
theorem readDropK_slots (P : Fin n → Bool) : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
    (readSlots (readDropK P e)).length = (keptSlots P e).length ∧
      ∀ (m s' : ℕ), (readSlots (readDropK P e))[m]? = some s' →
        ∃ s : ℕ, (keptSlots P e)[m]? = some s ∧ valsAt (readDropK P e) (readDropKLab P e ℓ) s' = valsAt e ℓ s
  | _, _, .coupon _, _ => ⟨rfl, fun _ _ h => by simp [readDropK, readSlots] at h⟩
  | _, _, .id _, _ => ⟨rfl, fun _ _ h => by simp [readDropK, readSlots] at h⟩
  | _, _, .read a, ℓ => by
      cases hP : P a
      · refine ⟨by simp [readDropK, readOrId, keptSlots, hP, readSlots], fun m s' h => ?_⟩
        simp only [readDropK, hP, readOrId, readSlots] at h
        refine ⟨s', by simpa [keptSlots, hP] using h, ?_⟩
        show valsAt (readOrId (P a) a) (readOrIdLab (P a) a ℓ) s' = valsAt (Expr.read a) ℓ s'
        rw [hP]
        rfl
      · refine ⟨by simp [readDropK, readOrId, keptSlots, hP, readSlots], fun m s' h => ?_⟩
        simp [readDropK, hP, readOrId, readSlots] at h
  | _, _, .comp f g, ℓ => by
      obtain ⟨lf, hf⟩ := readDropK_slots P f ℓ.2.1
      obtain ⟨lg, hg⟩ := readDropK_slots P g ℓ.2.2
      refine ⟨by simp [readDropK, readSlots, keptSlots, lf, lg], fun m s' h => ?_⟩
      change ((readSlots (readDropK P f)).map (· + 1) ++
        (readSlots (readDropK P g)).map (· + (1 + Expr.arity (readDropK P f))))[m]? = some s' at h
      rcases getElem?_app_map h with ⟨t, ht, rfl⟩ | ⟨hle, t, ht, rfl⟩
      · obtain ⟨s, hs, hv⟩ := hf m t ht
        refine ⟨s + 1, ?_, ?_⟩
        · change ((keptSlots P f).map (· + 1) ++ (keptSlots P g).map (· + (1 + Expr.arity f)))[m]? = _
          rw [List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hs).1),
            List.getElem?_map, hs]
          rfl
        · change valsAt (Expr.comp (readDropK P f) (readDropK P g)) (ℓ.1, readDropKLab P f ℓ.2.1,
            readDropKLab P g ℓ.2.2) (t + 1) = _
          rw [valsAt_comp_left _ _ _ (readSlots_lt _ t (List.mem_of_getElem? ht)),
            valsAt_comp_left f g ℓ (keptSlots_lt P f hs)]
          exact hv
      · obtain ⟨s, hs, hv⟩ := hg _ t ht
        refine ⟨s + (1 + Expr.arity f), ?_, ?_⟩
        · change ((keptSlots P f).map (· + 1) ++ (keptSlots P g).map (· + (1 + Expr.arity f)))[m]? = _
          rw [List.getElem?_append_right (by rw [List.length_map, ← lf]; exact hle), List.length_map, ← lf,
            List.getElem?_map, hs]
          rfl
        · change valsAt (Expr.comp (readDropK P f) (readDropK P g)) (ℓ.1, readDropKLab P f ℓ.2.1,
            readDropKLab P g ℓ.2.2) (t + (1 + Expr.arity (readDropK P f))) = _
          rw [valsAt_comp_right, valsAt_comp_right f g ℓ]
          exact hv
  | _, _, .tensor f g, ℓ => by
      obtain ⟨lf, hf⟩ := readDropK_slots P f ℓ.2.1
      obtain ⟨lg, hg⟩ := readDropK_slots P g ℓ.2.2
      refine ⟨by simp [readDropK, readSlots, keptSlots, lf, lg], fun m s' h => ?_⟩
      change ((readSlots (readDropK P f)).map (· + 1) ++
        (readSlots (readDropK P g)).map (· + (1 + Expr.arity (readDropK P f))))[m]? = some s' at h
      rcases getElem?_app_map h with ⟨t, ht, rfl⟩ | ⟨hle, t, ht, rfl⟩
      · obtain ⟨s, hs, hv⟩ := hf m t ht
        refine ⟨s + 1, ?_, ?_⟩
        · change ((keptSlots P f).map (· + 1) ++ (keptSlots P g).map (· + (1 + Expr.arity f)))[m]? = _
          rw [List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hs).1),
            List.getElem?_map, hs]
          rfl
        · change valsAt (Expr.tensor (readDropK P f) (readDropK P g)) (ℓ.1, readDropKLab P f ℓ.2.1,
            readDropKLab P g ℓ.2.2) (t + 1) = _
          rw [valsAt_tensor_left _ _ _ (readSlots_lt _ t (List.mem_of_getElem? ht)),
            valsAt_tensor_left f g ℓ (keptSlots_lt P f hs)]
          exact hv
      · obtain ⟨s, hs, hv⟩ := hg _ t ht
        refine ⟨s + (1 + Expr.arity f), ?_, ?_⟩
        · change ((keptSlots P f).map (· + 1) ++ (keptSlots P g).map (· + (1 + Expr.arity f)))[m]? = _
          rw [List.getElem?_append_right (by rw [List.length_map, ← lf]; exact hle), List.length_map, ← lf,
            List.getElem?_map, hs]
          rfl
        · change valsAt (Expr.tensor (readDropK P f) (readDropK P g)) (ℓ.1, readDropKLab P f ℓ.2.1,
            readDropKLab P g ℓ.2.2) (t + (1 + Expr.arity (readDropK P f))) = _
          rw [valsAt_tensor_right, valsAt_tensor_right f g ℓ]
          exact hv

/-- **The kept readers read given numbers** when they do at the kept slots of the expression itself. -/
theorem readDropK_layer (P : Fin n → Bool) {f : ℕ → ℕ} {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels G readers e) (h : LayerReadsAt (keptSlots P e) f e ℓ) :
    LayerReads f (readDropK P e) (readDropKLab P e ℓ) := by
  intro m s' hm
  obtain ⟨s, hs, hv⟩ := (readDropK_slots P e ℓ).2 m s' hm
  rw [hv]
  exact h m s hs

/-- An expression reading no letter of `P` keeps all its readers. -/
theorem keptSlots_eq_readSlots (P : Fin n → Bool) : ∀ {u v : List (Fin n)} (e : Expr S u v),
    (∀ a ∈ readLettersOf e, P a = false) → keptSlots P e = readSlots e
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read a, h => by simp [keptSlots, readSlots, h a (List.mem_singleton_self a)]
  | _, _, .comp f g, h => by
      simp only [keptSlots, readSlots]
      rw [keptSlots_eq_readSlots P f fun a ha => h a (List.mem_append_left _ ha),
        keptSlots_eq_readSlots P g fun a ha => h a (List.mem_append_right _ ha)]
  | _, _, .tensor f g, h => by
      simp only [keptSlots, readSlots]
      rw [keptSlots_eq_readSlots P f fun a ha => h a (List.mem_append_left _ ha),
        keptSlots_eq_readSlots P g fun a ha => h a (List.mem_append_right _ ha)]

/-- An expression reading only letters of `P` keeps no reader. -/
theorem keptSlots_eq_nil (P : Fin n → Bool) : ∀ {u v : List (Fin n)} (e : Expr S u v),
    (∀ a ∈ readLettersOf e, P a = true) → keptSlots P e = []
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read a, h => by simp [keptSlots, h a (List.mem_singleton_self a)]
  | _, _, .comp f g, h => by
      simp only [keptSlots]
      rw [keptSlots_eq_nil P f fun a ha => h a (List.mem_append_left _ ha),
        keptSlots_eq_nil P g fun a ha => h a (List.mem_append_right _ ha)]
      rfl
  | _, _, .tensor f g, h => by
      simp only [keptSlots]
      rw [keptSlots_eq_nil P f fun a ha => h a (List.mem_append_left _ ha),
        keptSlots_eq_nil P g fun a ha => h a (List.mem_append_right _ ha)]
      rfl

/-- There is one reader slot per letter read. -/
theorem length_readSlots_eq : ∀ {u v : List (Fin n)} (e : Expr S u v),
    (readSlots e).length = (readLettersOf e).length
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by simp [readSlots, readLettersOf, length_readSlots_eq f, length_readSlots_eq g]
  | _, _, .tensor f g => by simp [readSlots, readLettersOf, length_readSlots_eq f, length_readSlots_eq g]

end Kept

/-! ## The strands of the kept readers of a compressed expression -/

section Strands

variable {n : ℕ} {S : CouponSignature n}

/-- The strand of the letter `k` of the target of a cup of a word of `len` letters: the letter, then its dual. -/
def cupStrand (len k : ℕ) : ℕ := if k < len then k else 2 * len - 1 - k

/-- The strand of the letter `k` of the source of a cap of a word of `len` letters: the dual word, then the word. -/
def capStrand (len k : ℕ) : ℕ := if k < len then len - 1 - k else k - len

variable (ws : WordProgram) (lo : Letter → Fin n) (P : Fin n → Bool)

/-- **The strands of the kept readers of a compressed expression** whose first leaf is `o`, in order: at a cup or a cap
of a word whose letters are all kept, the letters (leaf, place) of its target or source; nothing elsewhere. -/
def keptStrands : CExpr S → ℕ → List (ℕ × ℕ)
  | .cup q, o => if (portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).all (fun a => !P (lo a)) then
      (List.range (2 * (portWordAt ws q).length)).map (fun k => (o, cupStrand (portWordAt ws q).length k)) else []
  | .cap q, o => if (portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).all (fun a => !P (lo a)) then
      (List.range (2 * (portWordAt ws q).length)).map (fun k => (o, capStrand (portWordAt ws q).length k)) else []
  | .comp f g, o => keptStrands f o ++ keptStrands g (o + leafCount f)
  | .tensor f g, o => keptStrands f o ++ keptStrands g (o + leafCount f)
  | _, _ => []

variable (Xe : CompressedExpansion S)

/-- **The leaves of a compressed expression for the kept readers**: identities, tables reading only letters of `P`,
and cups and caps of words whose letters are all kept or all replaced. -/
def KeptLeaves : CExpr S → Prop
  | .identity _ => True
  | .cup q => (portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).all (fun a => !P (lo a)) = true ∨
      ∀ a ∈ portWordAt ws q ++ WordNode.dualWord (portWordAt ws q), P (lo a) = true
  | .cap q => (portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).all (fun a => !P (lo a)) = true ∨
      ∀ a ∈ portWordAt ws q ++ WordNode.dualWord (portWordAt ws q), P (lo a) = true
  | .table l s t => ∀ e, Xe.table l (portWordAt ws s) (portWordAt ws t) = some e → ∀ a ∈ readLettersOf e, P a = true
  | .comp f g => KeptLeaves f ∧ KeptLeaves g
  | .tensor f g => KeptLeaves f ∧ KeptLeaves g
  | _ => False

end Strands

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
/-- The genuine caps of the letters. -/
local notation "𝐜𝐚" => letterCapOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐗" => plusX X R ex
local notation "𝐥𝐨" => plusLo X R ex

private theorem getD_runTgt_cup (ws : WordProgram) (qq : ℕ × Bool) (o k : ℕ)
    (hk : k < 2 * (portWordAt ws qq).length) :
    ((runTgt ws (CExpr.cup (S := (plusRD X R ex).signature) qq) o).getD k letDflt).1 =
      (o, cupStrand (portWordAt ws qq).length k) := by
  simp only [runTgt, lettersAt, cupStrand]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem_reverse, List.getElem_map, List.getElem_range]
    generalize (portWordAt ws qq).length = N at hk h ⊢
    congr 1
    omega

private theorem getD_runSrc_cap (ws : WordProgram) (qq : ℕ × Bool) (o k : ℕ)
    (hk : k < 2 * (portWordAt ws qq).length) :
    ((runSrc ws (CExpr.cap (S := (plusRD X R ex).signature) qq) o).getD k letDflt).1 =
      (o, capStrand (portWordAt ws qq).length k) := by
  simp only [runSrc, lettersAt, capStrand]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp

set_option maxHeartbeats 4000000 in
/-- **The kept readers read the numbers of their strands** (Lemma 14.51): for a compressed expression `w` whose leaves
are fit for the kept readers, with an expansion and labels whose values are those of a larger expression `V` shifted
by `off`, whose turn coordinates are those `WC` of the larger expression shifted by `tb` and `off`, whose turn letters
at the first leaf `o` are turn letters `TS` of the larger expression, when every turn of the larger expression carried
by a strand of a kept cup or cap of `w` has the value `F` of its strand, the kept readers read, in order, the values
`F` of the strands `keptStrands`. -/
theorem keptReads_of_turns (ws : WordProgram) (P : Fin (plusRD X R ex).letters → Bool)
    (tab : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) {G : Type} {readers : Fin (plusRD X R ex).letters → ℕ}
    (F : ℕ × ℕ → ℕ) (V : ℕ → ℕ) (WC : ℕ → Option ℕ) (TS : List ((ℕ × ℕ) × ℕ)) :
    ∀ (w : CExpr (plusRD X R ex).signature) {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
      CExpr.expandVars 𝐗 ws w = some (E, ps) → ∀ (ℓ : Expr.Labels G readers E.2.2) (tb o off : ℕ),
      KeptLeaves ws 𝐥𝐨 P 𝐗 w →
      (∀ j < Expr.arity E.2.2, valsAt E.2.2 ℓ j = V (j + off)) →
      (∀ k j, (wordCoords ws 𝐗 (plusWp X R ex ws) w)[k]? = some j → WC (tb + k) = some (j + off)) →
      (∀ x ∈ turnLetters 𝐗 ws 𝐜𝐮 tab w tb o, x ∈ TS) →
      (∀ o' qq, ((o', CExpr.cup qq) ∈ leavesFrom w o ∨ (o', CExpr.cap qq) ∈ leavesFrom w o) →
        (portWordAt ws qq ++ WordNode.dualWord (portWordAt ws qq)).all (fun a => !P (𝐥𝐨 a)) = true →
        ∀ u m C, u < (portWordAt ws qq).length → ((o', u), m) ∈ TS → WC m = some C → V C = F (o', u)) →
      LayerReadsAt (keptSlots P E.2.2) (fun m => F ((keptStrands ws 𝐥𝐨 P w o).getD m (0, 0))) E.2.2 ℓ ∧
        (keptSlots P E.2.2).length = (keptStrands ws 𝐥𝐨 P w o).length
  | .cup qq, E, ps, hw, ℓ, tb, o, off, hK, hlab, hwc, htl, hG => by
      have hwp0 := plusWp_eq_readSlots X R ex ws (CExpr.cup qq) trivial hw
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hw
      obtain ⟨e, he, rfl, -⟩ := hw
      have hread : readLettersOf e = (portWordAt ws qq ++ WordNode.dualWord (portWordAt ws qq)).map 𝐥𝐨 := by
        cases he; exact readLettersOf_readCup _ _ _
      have hlen : (readSlots e).length = 2 * (portWordAt ws qq).length := by
        rw [length_readSlots_eq, hread]
        simp [WordNode.dualWord]
        omega
      by_cases hnc : (portWordAt ws qq ++ WordNode.dualWord (portWordAt ws qq)).all (fun a => !P (𝐥𝐨 a)) = true
      · have hks : keptSlots P e = readSlots e := by
          refine keptSlots_eq_readSlots P _ fun a ha => ?_
          rw [hread, List.mem_map] at ha
          obtain ⟨b, hb, rfl⟩ := ha
          have := List.all_eq_true.mp hnc b hb
          simpa using this
        have hstr : keptStrands ws 𝐥𝐨 P (CExpr.cup (S := (plusRD X R ex).signature) qq) o =
            (List.range (2 * (portWordAt ws qq).length)).map (fun k => (o, cupStrand (portWordAt ws qq).length k)) := by
          simp only [keptStrands, hnc, ite_true]
        have hwp : wordCoords ws 𝐗 (plusWp X R ex ws) (CExpr.cup qq) = readSlots e := hwp0
        refine ⟨fun m s hm => ?_, by rw [hks, hlen, hstr]; simp⟩
        rw [hks] at hm
        have hmlt : m < 2 * (portWordAt ws qq).length := by
          rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hm).1
        have hW := hwc m s (by rw [hwp]; exact hm)
        have hT : ((o, cupStrand (portWordAt ws qq).length m), tb + m) ∈ TS := by
          refine htl _ ?_
          simp only [turnLetters, List.mem_map, List.mem_range]
          refine ⟨m, ?_, ?_⟩
          · simp [runTgt, lettersAt]; omega
          · rw [getD_runTgt_cup X R ex ws qq o m hmlt]
        rw [hlab s (readSlots_lt _ s (List.mem_of_getElem? hm)),
          hG o qq (Or.inl (List.mem_singleton_self _)) hnc _ _ _ (by unfold cupStrand; split_ifs <;> omega) hT hW,
          hstr]
        simp [List.getD_eq_getElem?_getD, hmlt]
      · have hall : ∀ a ∈ portWordAt ws qq ++ WordNode.dualWord (portWordAt ws qq), P (𝐥𝐨 a) = true :=
          hK.resolve_left hnc
        have hks : keptSlots P e = [] := by
          refine keptSlots_eq_nil P _ fun a ha => ?_
          rw [hread, List.mem_map] at ha
          obtain ⟨b, hb, rfl⟩ := ha
          exact hall b hb
        have hstr : keptStrands ws 𝐥𝐨 P (CExpr.cup (S := (plusRD X R ex).signature) qq) o = [] := by
          simp only [keptStrands, hnc]
          rfl
        refine ⟨fun m s hm => ?_, by rw [hks, hstr]; rfl⟩
        rw [hks] at hm
        simp at hm
  | .cap qq, E, ps, hw, ℓ, tb, o, off, hK, hlab, hwc, htl, hG => by
      have hwp0 := plusWp_eq_readSlots X R ex ws (CExpr.cap qq) trivial hw
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hw
      obtain ⟨e, he, rfl, -⟩ := hw
      have hread : readLettersOf e = (WordNode.dualWord (portWordAt ws qq) ++ portWordAt ws qq).map 𝐥𝐨 := by
        cases he
        exact (congrArg readLettersOf (wordCapAt_noRail _)).trans (readLettersOf_readCap _ _ _)
      have hlen : (readSlots e).length = 2 * (portWordAt ws qq).length := by
        rw [length_readSlots_eq, hread]
        simp [WordNode.dualWord]
        omega
      have hmem : ∀ a, a ∈ WordNode.dualWord (portWordAt ws qq) ++ portWordAt ws qq ↔
          a ∈ portWordAt ws qq ++ WordNode.dualWord (portWordAt ws qq) := fun a => by
        simp only [List.mem_append]; tauto
      by_cases hnc : (portWordAt ws qq ++ WordNode.dualWord (portWordAt ws qq)).all (fun a => !P (𝐥𝐨 a)) = true
      · have hks : keptSlots P e = readSlots e := by
          refine keptSlots_eq_readSlots P _ fun a ha => ?_
          rw [hread, List.mem_map] at ha
          obtain ⟨b, hb, rfl⟩ := ha
          have := List.all_eq_true.mp hnc b ((hmem b).mp hb)
          simpa using this
        have hstr : keptStrands ws 𝐥𝐨 P (CExpr.cap (S := (plusRD X R ex).signature) qq) o =
            (List.range (2 * (portWordAt ws qq).length)).map (fun k => (o, capStrand (portWordAt ws qq).length k)) := by
          simp only [keptStrands, hnc, ite_true]
        have hwp : wordCoords ws 𝐗 (plusWp X R ex ws) (CExpr.cap qq) = readSlots e := hwp0
        refine ⟨fun m s hm => ?_, by rw [hks, hlen, hstr]; simp⟩
        rw [hks] at hm
        have hmlt : m < 2 * (portWordAt ws qq).length := by
          rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hm).1
        have hW := hwc m s (by rw [hwp]; exact hm)
        have hT : ((o, capStrand (portWordAt ws qq).length m), tb + m) ∈ TS := by
          refine htl _ ?_
          simp only [turnLetters, List.mem_map, List.mem_range]
          refine ⟨m, ?_, ?_⟩
          · simp [runSrc, lettersAt]; omega
          · rw [getD_runSrc_cap X R ex ws qq o m hmlt]
        rw [hlab s (readSlots_lt _ s (List.mem_of_getElem? hm)),
          hG o qq (Or.inr (List.mem_singleton_self _)) hnc _ _ _ (by unfold capStrand; split_ifs <;> omega) hT hW,
          hstr]
        simp [List.getD_eq_getElem?_getD, hmlt]
      · have hall : ∀ a ∈ portWordAt ws qq ++ WordNode.dualWord (portWordAt ws qq), P (𝐥𝐨 a) = true :=
          hK.resolve_left hnc
        have hks : keptSlots P e = [] := by
          refine keptSlots_eq_nil P _ fun a ha => ?_
          rw [hread, List.mem_map] at ha
          obtain ⟨b, hb, rfl⟩ := ha
          exact hall b ((hmem b).mp hb)
        have hstr : keptStrands ws 𝐥𝐨 P (CExpr.cap (S := (plusRD X R ex).signature) qq) o = [] := by
          simp only [keptStrands, hnc]
          rfl
        refine ⟨fun m s hm => ?_, by rw [hks, hstr]; rfl⟩
        rw [hks] at hm
        simp at hm
  | .table l s t, E, ps, hw, ℓ, tb, o, off, hK, hlab, hwc, htl, hG => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hw
      obtain ⟨e, he, rfl, -⟩ := hw
      have hks : keptSlots P e = [] := keptSlots_eq_nil P e (hK e he)
      refine ⟨fun m s hm => ?_, by rw [hks]; rfl⟩
      rw [hks] at hm
      simp at hm
  | .identity w, E, ps, hw, ℓ, tb, o, off, hK, hlab, hwc, htl, hG => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, -⟩ := hw
      exact ⟨fun m s hm => by simp [keptSlots] at hm, rfl⟩
  | .occ _, _, _, _, _, _, _, _, hK, _, _, _, _ => hK.elim
  | .read _, _, _, _, _, _, _, _, hK, _, _, _, _ => hK.elim
  | .select _, _, _, _, _, _, _, _, hK, _, _, _, _ => hK.elim
  | .comp f g, E, ps, hw, ℓ, tb, o, off, hK, hlab, hwc, htl, hG => by
      obtain ⟨u, v, w', ef, eg, pf, pg, hf, hg, rfl, -⟩ := SymPlGH.Evaluation.Odd.Record.expandVars_comp_inv hw
      have hnf : nTurns 𝐗 ws 𝐜𝐮 f = (wordCoords ws 𝐗 (plusWp X R ex ws) f).length := rfl
      obtain ⟨hLf, hlf⟩ := keptReads_of_turns ws P tab F V WC TS f hf ℓ.2.1 tb o (off + 1) hK.1
        (fun j hj => by
          dsimp only at hj ⊢
          rw [← valsAt_comp_left ef eg ℓ hj, hlab (j + 1) (by dsimp only; simp only [Expr.arity]; omega)]
          congr 1; omega)
        (fun k j hk => by
          have := hwc k (j + 1) (by
            simp only [wordCoords]
            rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp hk).1),
              List.getElem?_map, hk]
            rfl)
          rw [this]; congr 1; omega)
        (fun x hx => htl x (by simp only [turnLetters, List.mem_append]; exact Or.inl hx))
        (fun o' qq hq hnc => hG o' qq (by
          simp only [leavesFrom, List.mem_append]; rcases hq with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)) hnc)
      obtain ⟨hLg, hlg⟩ := keptReads_of_turns ws P tab F V WC TS g hg ℓ.2.2 (tb + nTurns 𝐗 ws 𝐜𝐮 f)
        (o + leafCount f) (off + (1 + Expr.arity ef)) hK.2
        (fun j hj => by
          dsimp only at hj ⊢
          rw [← valsAt_comp_right ef eg ℓ j, hlab (j + (1 + Expr.arity ef))
            (by dsimp only; simp only [Expr.arity]; omega)]
          congr 1; omega)
        (fun k j hk => by
          have := hwc ((wordCoords ws 𝐗 (plusWp X R ex ws) f).length + k) (j + (1 + Expr.arity ef)) (by
            simp only [wordCoords]
            rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left, List.getElem?_map,
              hk, arityC_eq ws hf]
            rfl)
          rw [hnf, Nat.add_assoc, this]; congr 1; omega)
        (fun x hx => htl x (by simp only [turnLetters, List.mem_append]; exact Or.inr hx))
        (fun o' qq hq hnc => hG o' qq (by
          simp only [leavesFrom, List.mem_append]; rcases hq with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)) hnc)
      dsimp only at hLf hlf hLg hlg
      refine ⟨layerReadsAt_comp ef eg ℓ (fun m s hm => by
        rw [hLf m s hm]; simp only [keptStrands]
        rw [List.getD_append _ _ _ _ (by rw [← hlf]; exact (List.getElem?_eq_some_iff.mp hm).1)])
        (fun m s hm => ?_), ?_⟩
      · rw [hLg m s hm]
        simp only [keptStrands]
        rw [hlf, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel]
      · simp [keptSlots, keptStrands, hlf, hlg]
  | .tensor f g, E, ps, hw, ℓ, tb, o, off, hK, hlab, hwc, htl, hG => by
      obtain ⟨u, v, u', v', ef, eg, pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hw
      have hnf : nTurns 𝐗 ws 𝐜𝐮 f = (wordCoords ws 𝐗 (plusWp X R ex ws) f).length := rfl
      obtain ⟨hLf, hlf⟩ := keptReads_of_turns ws P tab F V WC TS f hf ℓ.2.1 tb o (off + 1) hK.1
        (fun j hj => by
          dsimp only at hj ⊢
          rw [← valsAt_tensor_left ef eg ℓ hj, hlab (j + 1) (by dsimp only; simp only [Expr.arity]; omega)]
          congr 1; omega)
        (fun k j hk => by
          have := hwc k (j + 1) (by
            simp only [wordCoords]
            rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp hk).1),
              List.getElem?_map, hk]
            rfl)
          rw [this]; congr 1; omega)
        (fun x hx => htl x (by simp only [turnLetters, List.mem_append]; exact Or.inl hx))
        (fun o' qq hq hnc => hG o' qq (by
          simp only [leavesFrom, List.mem_append]; rcases hq with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)) hnc)
      obtain ⟨hLg, hlg⟩ := keptReads_of_turns ws P tab F V WC TS g hg ℓ.2.2 (tb + nTurns 𝐗 ws 𝐜𝐮 f)
        (o + leafCount f) (off + (1 + Expr.arity ef)) hK.2
        (fun j hj => by
          dsimp only at hj ⊢
          rw [← valsAt_tensor_right ef eg ℓ j, hlab (j + (1 + Expr.arity ef))
            (by dsimp only; simp only [Expr.arity]; omega)]
          congr 1; omega)
        (fun k j hk => by
          have := hwc ((wordCoords ws 𝐗 (plusWp X R ex ws) f).length + k) (j + (1 + Expr.arity ef)) (by
            simp only [wordCoords]
            rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left, List.getElem?_map,
              hk, arityC_eq ws hf]
            rfl)
          rw [hnf, Nat.add_assoc, this]; congr 1; omega)
        (fun x hx => htl x (by simp only [turnLetters, List.mem_append]; exact Or.inr hx))
        (fun o' qq hq hnc => hG o' qq (by
          simp only [leavesFrom, List.mem_append]; rcases hq with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)) hnc)
      dsimp only at hLf hlf hLg hlg
      refine ⟨layerReadsAt_tensor ef eg ℓ (fun m s hm => by
        rw [hLf m s hm]; simp only [keptStrands]
        rw [List.getD_append _ _ _ _ (by rw [← hlf]; exact (List.getElem?_eq_some_iff.mp hm).1)])
        (fun m s hm => ?_), ?_⟩
      · rw [hLg m s hm]
        simp only [keptStrands]
        rw [hlf, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel]
      · simp [keptSlots, keptStrands, hlf, hlg]

end Plus

end SymPlGH.Paper.Section14Record
