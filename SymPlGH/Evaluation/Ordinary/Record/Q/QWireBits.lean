module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QLocalPhase

/-!
# The bits of the wires of an expression

See Lemma 17.27. Every letter
carries a fixed number of bits on its coordinates (`bx`: the coordinates of a letter are the bit vectors of its length).
The bits of a word (`WordBit`) and of the wires of an expression (`WireBit`) index the Boolean spaces of their
coordinates (`bitWordEquiv`, `bitWireEquiv`). The bits read by an occurrence at its ports, in the order of its output
and input words, are the bits of the wires and of the boundary at the locations `portLocs` (`occVal_localBits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {μ : Fin n → ℕ} (nb : Fin n → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))

/-- **The bits of a word.** -/
@[reducible] def WordBit : List (Fin n) → Type
  | [] => Empty
  | x :: w => Fin (nb x) ⊕ WordBit w

/-- The bits of a word are finite. -/
@[instance_reducible]
def wordBitFintype : ∀ w : List (Fin n), Fintype (WordBit nb w)
  | [] => inferInstanceAs (Fintype Empty)
  | x :: w => @instFintypeSum _ _ (inferInstanceAs (Fintype (Fin (nb x)))) (wordBitFintype w)

/-- The bits of a word have decidable equality. -/
@[instance_reducible]
def wordBitDecEq : ∀ w : List (Fin n), DecidableEq (WordBit nb w)
  | [] => inferInstanceAs (DecidableEq Empty)
  | x :: w => @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq (Fin (nb x)))) (wordBitDecEq w)

instance (w : List (Fin n)) : Fintype (WordBit nb w) := wordBitFintype nb w

instance (w : List (Fin n)) : DecidableEq (WordBit nb w) := wordBitDecEq nb w

/-- The bits of a word, in order. -/
def wordBitList : ∀ w : List (Fin n), List (WordBit nb w)
  | [] => []
  | x :: w => (List.finRange (nb x)).map Sum.inl ++ (wordBitList w).map Sum.inr

/-- **The coordinates of a word are the vectors on its bits.** -/
def bitWordEquiv : ∀ w : List (Fin n), WordIdx μ w ≃ (WordBit nb w → ZMod 2)
  | [] => show Unit ≃ (Empty → ZMod 2) from Equiv.ofUnique _ _
  | x :: w => (Equiv.prodCongr (bx x) (bitWordEquiv w)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm

/-- The bits of the coordinates of a word, in order. -/
def bitWordList (w : List (Fin n)) (o : WordIdx μ w) : List (ZMod 2) := (wordBitList nb w).map (bitWordEquiv nb bx w o)

/-- The bits of a concatenation. -/
def wordBitAppend : ∀ u u' : List (Fin n), WordBit nb u ⊕ WordBit nb u' → WordBit nb (u ++ u')
  | [], _, Sum.inl e => (e : Empty).elim
  | [], _, Sum.inr b => b
  | _ :: _, _, Sum.inl (Sum.inl b) => Sum.inl b
  | _ :: u, u', Sum.inl (Sum.inr b) => Sum.inr (wordBitAppend u u' (Sum.inl b))
  | _ :: u, u', Sum.inr b => Sum.inr (wordBitAppend u u' (Sum.inr b))

/-- The bit word equivalence on a concatenation. -/
theorem bitWordEquiv_append : ∀ (u u' : List (Fin n)) (o : WordIdx μ (u ++ u')) (b : WordBit nb u ⊕ WordBit nb u'),
    bitWordEquiv nb bx (u ++ u') o (wordBitAppend nb u u' b) =
      Sum.elim (bitWordEquiv nb bx u (appendEquiv μ u u' o).1) (bitWordEquiv nb bx u' (appendEquiv μ u u' o).2) b
  | [], _, _, Sum.inl e => (e : Empty).elim
  | [], _, _, Sum.inr _ => rfl
  | _ :: _, _, _, Sum.inl (Sum.inl _) => rfl
  | _ :: u, u', o, Sum.inl (Sum.inr b) => bitWordEquiv_append u u' o.2 (Sum.inl b)
  | _ :: u, u', o, Sum.inr b => bitWordEquiv_append u u' o.2 (Sum.inr b)

variable {A : Type} {inp out : A → List (Fin n)}

/-- **The bits of the wires of an expression.** -/
@[reducible] def WireBit : ∀ {u v : List (Fin n)}, PExpr A inp out u v → Type
  | _, _, .atom _ => Empty
  | _, _, .id _ => Empty
  | _, _, .comp (v := v) f g => WireBit f ⊕ WordBit nb v ⊕ WireBit g
  | _, _, .tensor f g => WireBit f ⊕ WireBit g

/-- The bits of the wires are finite. -/
@[instance_reducible]
def wireBitFintype : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), Fintype (WireBit nb e)
  | _, _, .atom _ => inferInstanceAs (Fintype Empty)
  | _, _, .id _ => inferInstanceAs (Fintype Empty)
  | _, _, .comp f g => @instFintypeSum _ _ (wireBitFintype f) (@instFintypeSum _ _ inferInstance (wireBitFintype g))
  | _, _, .tensor f g => @instFintypeSum _ _ (wireBitFintype f) (wireBitFintype g)

/-- The bits of the wires have decidable equality. -/
@[instance_reducible]
def wireBitDecEq : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), DecidableEq (WireBit nb e)
  | _, _, .atom _ => inferInstanceAs (DecidableEq Empty)
  | _, _, .id _ => inferInstanceAs (DecidableEq Empty)
  | _, _, .comp f g => @instDecidableEqSum _ _ (wireBitDecEq f) (@instDecidableEqSum _ _ inferInstance (wireBitDecEq g))
  | _, _, .tensor f g => @instDecidableEqSum _ _ (wireBitDecEq f) (wireBitDecEq g)

instance {u v : List (Fin n)} (e : PExpr A inp out u v) : Fintype (WireBit nb e) := wireBitFintype nb e

instance {u v : List (Fin n)} (e : PExpr A inp out u v) : DecidableEq (WireBit nb e) := wireBitDecEq nb e

/-- **The wire assignments are the vectors on the bits of the wires.** -/
def bitWireEquiv : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), PWires μ e ≃ (WireBit nb e → ZMod 2)
  | _, _, .atom _ => show Unit ≃ (Empty → ZMod 2) from Equiv.ofUnique _ _
  | _, _, .id _ => show Unit ≃ (Empty → ZMod 2) from Equiv.ofUnique _ _
  | _, _, .comp (v := v) f g => (Equiv.prodCongr (bitWireEquiv f) (Equiv.prodCongr (bitWordEquiv nb bx v)
      (bitWireEquiv g))).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
        (Equiv.sumArrowEquivProdArrow _ _ _).symm)
  | _, _, .tensor f g => (Equiv.prodCongr (bitWireEquiv f) (bitWireEquiv g)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _).symm

/-- A location of a bit of an expression: a bit of its wires, of its output word or of its input word. -/
abbrev Loc {u v : List (Fin n)} (e : PExpr A inp out u v) := WireBit nb e ⊕ (WordBit nb v ⊕ WordBit nb u)

/-- **The value at a location.** -/
def locVal {u v : List (Fin n)} (e : PExpr A inp out u v) (x : PWires μ e) (o : WordIdx μ v) (i : WordIdx μ u) :
    Loc nb e → ZMod 2 :=
  Sum.elim (bitWireEquiv nb bx e x) (Sum.elim (bitWordEquiv nb bx v o) (bitWordEquiv nb bx u i))

/-- The locations of the first factor of a composition in the composition. -/
def locCompL {u v w : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out v w) :
    Loc nb f → Loc nb (.comp f g) :=
  Sum.elim (fun b => Sum.inl (Sum.inl b)) (Sum.elim (fun b => Sum.inl (Sum.inr (Sum.inl b)))
    (fun b => Sum.inr (Sum.inr b)))

/-- The locations of the second factor of a composition in the composition. -/
def locCompR {u v w : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out v w) :
    Loc nb g → Loc nb (.comp f g) :=
  Sum.elim (fun b => Sum.inl (Sum.inr (Sum.inr b))) (Sum.elim (fun b => Sum.inr (Sum.inl b))
    (fun b => Sum.inl (Sum.inr (Sum.inl b))))

/-- The locations of the left factor of a tensor product in the product. -/
def locTensL {u v u' v' : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out u' v') :
    Loc nb f → Loc nb (.tensor f g) :=
  Sum.elim (fun b => Sum.inl (Sum.inl b)) (Sum.elim (fun b => Sum.inr (Sum.inl (wordBitAppend nb v v' (Sum.inl b))))
    (fun b => Sum.inr (Sum.inr (wordBitAppend nb u u' (Sum.inl b)))))

/-- The locations of the right factor of a tensor product in the product. -/
def locTensR {u v u' v' : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out u' v') :
    Loc nb g → Loc nb (.tensor f g) :=
  Sum.elim (fun b => Sum.inl (Sum.inr b)) (Sum.elim (fun b => Sum.inr (Sum.inl (wordBitAppend nb v v' (Sum.inr b))))
    (fun b => Sum.inr (Sum.inr (wordBitAppend nb u u' (Sum.inr b)))))

/-- The local value at a location in the first factor of a composite. -/
theorem locVal_compL {u v w : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out v w)
    (x : PWires μ (.comp f g)) (o : WordIdx μ w) (i : WordIdx μ u) (l : Loc nb f) :
    locVal nb bx (.comp f g) x o i (locCompL nb f g l) = locVal nb bx f x.1 x.2.1 i l := by
  rcases l with b | b | b <;> rfl

/-- The local value at a location in the second factor of a composite. -/
theorem locVal_compR {u v w : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out v w)
    (x : PWires μ (.comp f g)) (o : WordIdx μ w) (i : WordIdx μ u) (l : Loc nb g) :
    locVal nb bx (.comp f g) x o i (locCompR nb f g l) = locVal nb bx g x.2.2 o x.2.1 l := by
  rcases l with b | b | b <;> rfl

/-- The local value at a location in the left factor of a tensor product. -/
theorem locVal_tensL {u v u' v' : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out u' v')
    (x : PWires μ (.tensor f g)) (o : WordIdx μ (v ++ v')) (i : WordIdx μ (u ++ u')) (l : Loc nb f) :
    locVal nb bx (.tensor f g) x o i (locTensL nb f g l) =
      locVal nb bx f x.1 (appendEquiv μ v v' o).1 (appendEquiv μ u u' i).1 l := by
  rcases l with b | b | b
  · rfl
  · exact bitWordEquiv_append nb bx v v' o (Sum.inl b)
  · exact bitWordEquiv_append nb bx u u' i (Sum.inl b)

/-- The local value at a location in the right factor of a tensor product. -/
theorem locVal_tensR {u v u' v' : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out u' v')
    (x : PWires μ (.tensor f g)) (o : WordIdx μ (v ++ v')) (i : WordIdx μ (u ++ u')) (l : Loc nb g) :
    locVal nb bx (.tensor f g) x o i (locTensR nb f g l) =
      locVal nb bx g x.2 (appendEquiv μ v v' o).2 (appendEquiv μ u u' i).2 l := by
  rcases l with b | b | b
  · rfl
  · exact bitWordEquiv_append nb bx v v' o (Sum.inr b)
  · exact bitWordEquiv_append nb bx u u' i (Sum.inr b)

/-- **The locations of the bits read by an occurrence**, in the order of the bits of the output and input words of its
atom. -/
def portLocs : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), POcc e → List (Loc nb e)
  | _, _, .atom a, _ => (wordBitList nb (out a)).map (Sum.inr ∘ Sum.inl) ++
      (wordBitList nb (inp a)).map (Sum.inr ∘ Sum.inr)
  | _, _, .id _, k => (k : Empty).elim
  | _, _, .comp f g, k => Sum.elim (fun k => (portLocs f k).map (locCompL nb f g))
      (fun k => (portLocs g k).map (locCompR nb f g)) k
  | _, _, .tensor f g, k => Sum.elim (fun k => (portLocs f k).map (locTensL nb f g))
      (fun k => (portLocs g k).map (locTensR nb f g)) k

/-- The bits at the ports of an atom, in the order of its output and input words. -/
def localBits (a : A) (o : WordIdx μ (out a)) (i : WordIdx μ (inp a)) : List (ZMod 2) :=
  bitWordList nb bx (out a) o ++ bitWordList nb bx (inp a) i

/-- **The bits read by an occurrence are the bits at its locations.** -/
theorem occVal_localBits : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (k : POcc e) (x : PWires μ e)
    (o : WordIdx μ v) (i : WordIdx μ u),
      PExpr.occVal μ (localBits nb bx) e k x o i = (portLocs nb e k).map (locVal nb bx e x o i)
  | _, _, .atom a, _, x, o, i => by
    simp [PExpr.occVal, localBits, bitWordList, portLocs, locVal, Function.comp_def]
  | _, _, .id _, k, _, _, _ => (k : Empty).elim
  | _, _, .comp f g, k, x, o, i => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · change PExpr.occVal μ (localBits nb bx) f k x.1 x.2.1 i = List.map _ (List.map _ (portLocs nb f k))
      rw [occVal_localBits f k x.1 x.2.1 i, List.map_map]
      exact List.map_congr_left fun l _ => (locVal_compL nb bx f g x o i l).symm
    · change PExpr.occVal μ (localBits nb bx) g k x.2.2 o x.2.1 = List.map _ (List.map _ (portLocs nb g k))
      rw [occVal_localBits g k x.2.2 o x.2.1, List.map_map]
      exact List.map_congr_left fun l _ => (locVal_compR nb bx f g x o i l).symm
  | _, _, .tensor f g, k, x, o, i => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · change PExpr.occVal μ (localBits nb bx) f k x.1 _ _ = List.map _ (List.map _ (portLocs nb f k))
      rw [occVal_localBits f k, List.map_map]
      exact List.map_congr_left fun l _ => (locVal_tensL nb bx f g x o i l).symm
    · change PExpr.occVal μ (localBits nb bx) g k x.2 _ _ = List.map _ (List.map _ (portLocs nb g k))
      rw [occVal_localBits g k, List.map_map]
      exact List.map_congr_left fun l _ => (locVal_tensR nb bx f g x o i l).symm

/-- Every bit of a word occurs in its bit list. -/
theorem mem_wordBitList : ∀ (w : List (Fin n)) (b : WordBit nb w), b ∈ wordBitList nb w
  | [], b => (b : Empty).elim
  | _ :: _, Sum.inl j => List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
  | _ :: w, Sum.inr b => List.mem_append_right _ (List.mem_map.2 ⟨b, mem_wordBitList w b, rfl⟩)

/-- **The pairs of locations equated by the identities of an expression.** -/
def idLocs : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), List (Loc nb e × Loc nb e)
  | _, _, .atom _ => []
  | _, _, .id w => (wordBitList nb w).map fun b => (Sum.inr (Sum.inl b), Sum.inr (Sum.inr b))
  | _, _, .comp f g => (idLocs f).map (Prod.map (locCompL nb f g) (locCompL nb f g)) ++
      (idLocs g).map (Prod.map (locCompR nb f g) (locCompR nb f g))
  | _, _, .tensor f g => (idLocs f).map (Prod.map (locTensL nb f g) (locTensL nb f g)) ++
      (idLocs g).map (Prod.map (locTensR nb f g) (locTensR nb f g))

variable {K : Type} [CommRing K] [Nontrivial K]

private theorem mul_eq_one_iff_of01 {a b : K} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- **The identities hold exactly when the bits at the equated locations agree.** -/
theorem idInd_eq_one_iff : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (x : PWires μ e) (o : WordIdx μ v)
    (i : WordIdx μ u), PExpr.idInd (K := K) μ e x o i = 1 ↔
      ∀ p ∈ idLocs nb e, locVal nb bx e x o i p.1 = locVal nb bx e x o i p.2
  | _, _, .atom _, _, _, _ => by simp [PExpr.idInd, idLocs]
  | _, _, .id w, x, o, i => by
    change (if o = i then (1 : K) else 0) = 1 ↔ _
    simp only [idLocs, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h b _
      have : o = i := by
        by_contra hne
        simp [hne] at h
      subst this
      rfl
    · intro h
      have : o = i := (bitWordEquiv nb bx w).injective (funext fun b => h b (mem_wordBitList nb w b))
      simp [this]
  | _, _, .comp f g, x, o, i => by
    change PExpr.idInd μ g x.2.2 o x.2.1 * PExpr.idInd μ f x.1 x.2.1 i = 1 ↔ _
    rw [mul_eq_one_iff_of01 (idInd_eq_zero_or_one _ _ _ _) (idInd_eq_zero_or_one _ _ _ _),
      idInd_eq_one_iff g, idInd_eq_one_iff f]
    simp only [idLocs, List.mem_append, List.mem_map, Prod.map]
    constructor
    · rintro ⟨hg, hf⟩ p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · simp only [locVal_compL]
        exact hf q hq
      · simp only [locVal_compR]
        exact hg q hq
    · intro h
      exact ⟨fun q hq => by simpa only [locVal_compR] using h _ (Or.inr ⟨q, hq, rfl⟩),
        fun q hq => by simpa only [locVal_compL] using h _ (Or.inl ⟨q, hq, rfl⟩)⟩
  | _, _, .tensor f g, x, o, i => by
    change PExpr.idInd μ f x.1 _ _ * PExpr.idInd μ g x.2 _ _ = 1 ↔ _
    rw [mul_eq_one_iff_of01 (idInd_eq_zero_or_one _ _ _ _) (idInd_eq_zero_or_one _ _ _ _),
      idInd_eq_one_iff f, idInd_eq_one_iff g]
    simp only [idLocs, List.mem_append, List.mem_map, Prod.map]
    constructor
    · rintro ⟨hf, hg⟩ p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · simp only [locVal_tensL]
        exact hf q hq
      · simp only [locVal_tensR]
        exact hg q hq
    · intro h
      exact ⟨fun q hq => by simpa only [locVal_tensL] using h _ (Or.inl ⟨q, hq, rfl⟩),
        fun q hq => by simpa only [locVal_tensR] using h _ (Or.inr ⟨q, hq, rfl⟩)⟩

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
