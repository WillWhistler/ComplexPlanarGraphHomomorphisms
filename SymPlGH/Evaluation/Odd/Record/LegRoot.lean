module

public import SymPlGH.Evaluation.Odd.Record.LegShapes
public import SymPlGH.Evaluation.Odd.Record.KindTokens

/-!
# The root of the record terms in the family of a record datum

See Section 15.

The labels of a closed expression, in the order of their codes, have the kinds `Expr.kinds` (a
slot permutation or a reader slot); the label at a position is read on the block of legs of its
kind (`termWidth`, `termBlocks`, from the blocks of the code legs). A coding of the labels of a
label shape (`RecordCodeLegs.LegCoding`: kinds at positions, injective codes of the kinds, the code
legs of a label listed as the legs of its codes) gives every label a leg tuple (`LegCoding.legTuple`)
listing the code legs of the label (`LegCoding.legTuple_cast`). A closed labelled map that holds in
`legCalculus` and has central root values is therefore read, through its planar map with free legs
closed at the root, as one member of `planarFamily` on the leg tuples (`LegCoding.rootReading`): the
coded record on block tuples of codes and zero elsewhere. The labels of a closed expression have
such a coding (`exprCoding`; `legTuple`, `legCast`), hence `root_reading_of` and, the root values of
the terms being central, `rootReading`. `recordTermGadgets` = `LabelledCalculus.toTermGadgets` of
`legCalculus`, hence `record_mem_planarFamily` from `TermGadgets.blockRecord_mem`: the block
record of every record of the datum is zero or in the scaled family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape LabShape SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

section Sigma

/-- The flat index of a pair whose first component is not the last is the flat index in the shorter sum. -/
theorem finSigmaFinEquiv_castSucc {m : ℕ} {s : Fin (m + 1) → ℕ} (j : Fin m) (i : Fin (s j.castSucc)) :
    (finSigmaFinEquiv (⟨j.castSucc, i⟩ : (j : Fin (m + 1)) × Fin (s j)) : ℕ) =
      (finSigmaFinEquiv (⟨j, i⟩ : (j : Fin m) × Fin (s j.castSucc)) : ℕ) := by
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  rfl

/-- The flat index of a pair with the last first component is the sum of the earlier sizes plus the second component.
-/
theorem finSigmaFinEquiv_last {m : ℕ} {s : Fin (m + 1) → ℕ} (i : Fin (s (Fin.last m))) :
    (finSigmaFinEquiv (⟨Fin.last m, i⟩ : (j : Fin (m + 1)) × Fin (s j)) : ℕ) =
      ∑ j : Fin m, s j.castSucc + i := by
  rw [finSigmaFinEquiv_apply]
  rfl

/-- A list indexed by a flattened dependent sum is the flattening of the nested lists. -/
theorem ofFn_sigma {α : Type} : ∀ {m : ℕ} {s : Fin m → ℕ} (b : ∀ j, Fin (s j) → α),
    List.ofFn (fun k : Fin (∑ j, s j) => b (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) =
      (List.ofFn fun j => List.ofFn (b j)).flatten
  | 0, s, b => by simp
  | m + 1, s, b => by
    have ih := ofFn_sigma (s := fun j : Fin m => s j.castSucc) (fun j => b j.castSucc)
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton, ← ih]
    have hs : ∑ j, s j = ∑ j : Fin m, s j.castSucc + s (Fin.last m) := Fin.sum_univ_castSucc s
    rw [← List.ofFn_fin_append]
    apply List.ext_getElem
    · simp [hs]
    · intro k h1 h2
      simp only [List.getElem_ofFn]
      have hk2 : k < ∑ j : Fin m, s j.castSucc + s (Fin.last m) := by simpa [hs] using h1
      by_cases hk : k < ∑ j : Fin m, s j.castSucc
      · have hR : ∀ (A : Fin (∑ j : Fin m, s j.castSucc) → α) p,
            Fin.append A (b (Fin.last m)) ⟨k, p⟩ = A ⟨k, hk⟩ := fun A p =>
          Fin.append_left A (b (Fin.last m)) ⟨k, hk⟩
        rw [hR]
        obtain ⟨⟨j, i⟩, hji⟩ : ∃ p, finSigmaFinEquiv.symm (⟨k, hk⟩ : Fin (∑ j : Fin m, s j.castSucc)) = p :=
          ⟨_, rfl⟩
        have hval : (finSigmaFinEquiv (⟨j.castSucc, i⟩ : (j : Fin (m + 1)) × Fin (s j)) : ℕ) = k := by
          rw [finSigmaFinEquiv_castSucc]
          rw [Equiv.symm_apply_eq] at hji
          rw [← hji]
        have hL : ∀ p, finSigmaFinEquiv.symm (⟨k, p⟩ : Fin (∑ j, s j)) = ⟨j.castSucc, i⟩ := fun p => by
          rw [Equiv.symm_apply_eq]
          ext
          exact hval.symm
        rw [hL, hji]
      · push Not at hk
        have hi : k - ∑ j : Fin m, s j.castSucc < s (Fin.last m) := by omega
        have hR : ∀ (A : Fin (∑ j : Fin m, s j.castSucc) → α) p,
            Fin.append A (b (Fin.last m)) ⟨k, p⟩ = b (Fin.last m) ⟨k - ∑ j : Fin m, s j.castSucc, hi⟩ :=
            fun A p => by
          rw [← Fin.append_right A (b (Fin.last m)) ⟨k - ∑ j : Fin m, s j.castSucc, hi⟩]
          congr 1
          ext
          simp only [Fin.natAdd_mk]
          omega
        rw [hR]
        have hL : ∀ p, finSigmaFinEquiv.symm (⟨k, p⟩ : Fin (∑ j, s j)) =
            ⟨Fin.last m, ⟨k - ∑ j : Fin m, s j.castSucc, hi⟩⟩ := fun p => by
          rw [Equiv.symm_apply_eq]
          ext
          rw [finSigmaFinEquiv_last]
          simp only
          omega
        rw [hL]

/-- Functions agreeing after a cast of positions agree. -/
theorem comp_finCast_cancel {α : Type} {a b : ℕ} (h : a = b) {t t' : Fin b → α} (H : t ∘ Fin.cast h = t' ∘ Fin.cast h) :
    t = t' := by
  funext k
  have := congrFun H (Fin.cast h.symm k)
  simpa using this

end Sigma

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

/-- The reading of the root vector of a map is `Expr.readRoot` of the map. -/
theorem readVec_root (M : Matrix (R.Reg × Unit) ((R.Reg × R.Reg) × Unit) L.K) :
    R.readVec ((Matrix.of fun i (p : R.Reg × Unit) => if i = p.1 then (1 : L.K) else 0) * M *
      Matrix.of fun p (_ : Unit) => (R.comul *ᵥ R.root) p.1) =
      Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading M := by
  simp only [RecordDatum.readVec]
  change _ = ∑ i, R.reading i * ∑ a, ∑ b, M (i, ()) ((a, b), ()) * ∑ j, R.comul (a, b) j * R.root j
  refine Finset.sum_congr rfl fun i _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  erw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, of_apply, Fintype.sum_prod_type, Fintype.sum_unique, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mulVec, dotProduct,
    Finset.mul_sum]

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}

/-- The tuple of codes determines the labels. -/
theorem codeTuple_injective (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (e : Expr S [] []) :
    Function.Injective (codeTuple code hr e) := by
  intro ℓ ℓ' h
  have h' := congrArg List.ofFn h
  rw [ofFn_codeTuple, ofFn_codeTuple] at h'
  have hl := decode_encode code hr e ℓ []
  rw [List.append_nil, h', ← List.append_nil (encode code hr e ℓ'), decode_encode] at hl
  simp only [Option.some.injEq, Prod.mk.injEq] at hl
  exact hl.1.symm

/-- The record on tuples is the sum of the record over the labels with the given tuple of codes. -/
theorem tupleRecord_eq_sum [Fintype G] {𝕜 : Type} [AddCommMonoid 𝕜] (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)
    (e : Expr S [] []) (F : Labels G readers e → 𝕜) (z : Fin (arity e) → Fin d) :
    tupleRecord code F z = ∑ ℓ ∈ Finset.univ.filter (fun ℓ => codeTuple code hr e ℓ = z), F ℓ := by
  classical
  unfold tupleRecord
  split
  · rename_i ℓ hd
    have hz : codeTuple code hr e ℓ = z := by
      apply List.ofFn_injective
      rw [ofFn_codeTuple]
      have := eq_encode_of_decode code hr e (List.ofFn z) ℓ [] hd
      rw [List.append_nil] at this
      rw [this]
    have hs : Finset.univ.filter (fun ℓ' => codeTuple code hr e ℓ' = z) = {ℓ} := by
      ext ℓ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h' => codeTuple_injective code hr e (h'.trans hz.symm), fun h' => h' ▸ hz⟩
    rw [hs, Finset.sum_singleton]
  · rename_i none
    symm
    refine Finset.sum_eq_zero fun ℓ hℓ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    exfalso
    have hd := decode_encode code hr e ℓ []
    rw [List.append_nil, ← ofFn_codeTuple, hℓ] at hd
    exact none ℓ hd

/-- The shape of a kind index. -/
def kindShape : Fin (n + 1) → LabShape n := Fin.cases .perm .reader

/-- The shape of the kind `0` is the slot permutation. -/
@[simp] theorem kindShape_zero : kindShape (0 : Fin (n + 1)) = .perm := rfl

/-- The shape of the kind `a.succ` is the reader of `a`. -/
@[simp] theorem kindShape_succ (a : Fin n) : kindShape a.succ = .reader a := rfl

/-- The kinds of the labels of an expression, in the order of their codes. -/
def kinds {u v : List (Fin n)} (e : Expr S u v) : List (LabShape n) := (kindIdx e).map kindShape

/-- A coupon has a single label, of permutation kind. -/
@[simp] theorem kinds_coupon (k : Fin S.coupons) : kinds (coupon (S := S) k) = [.perm] := rfl

/-- An identity has a single label, of permutation kind. -/
@[simp] theorem kinds_id (w : List (Fin n)) : kinds (id (S := S) w) = [.perm] := rfl

/-- A reader has two labels: a permutation, then one of the reader kind of its letter. -/
@[simp] theorem kinds_read (a : Fin n) : kinds (read (S := S) a) = [.perm, .reader a] := by
  simp [kinds, kindIdx]

/-- The label kinds of a composition are a permutation followed by the kinds of the two factors. -/
@[simp] theorem kinds_comp {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) :
    kinds (comp f g) = .perm :: (kinds f ++ kinds g) := by
  simp [kinds, kindIdx]

/-- The label kinds of a tensor product are a permutation followed by the kinds of the two factors. -/
@[simp] theorem kinds_tensor {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') :
    kinds (tensor f g) = .perm :: (kinds f ++ kinds g) := by
  simp [kinds, kindIdx]

/-- An expression has one label kind per label. -/
theorem length_kinds {u v : List (Fin n)} (e : Expr S u v) : (kinds e).length = arity e := by
  rw [kinds, List.length_map, length_kindIdx]

end Expr

namespace RecordCodeLegs

variable {R laws} {q d : ℕ} (CL : RecordCodeLegs R laws q) (code : R.Perms ↪ Fin d)

/-- The block of legs of a code of a given kind. -/
def atomBlock : (σ : LabShape R.letters) → Fin d → Option (Fin (CL.legWidth σ) → Fin q)
  | .unit, _ => none
  | .perm, c => (Expr.decodePerm code c).map CL.resBlock
  | .reader a, c => if h : c.val < R.readerCount a then some (CL.rdBlock a ⟨c.val, h⟩) else none
  | .prod _ _, _ => none

/-- The block of legs of an atom determines the atom. -/
theorem atomBlock_injective : ∀ (σ : LabShape R.letters) (c c' : Fin d) (x : Fin (CL.legWidth σ) → Fin q),
    CL.atomBlock code σ c = some x → CL.atomBlock code σ c' = some x → c = c'
  | .unit, _, _, _, h, _ => by simp [atomBlock] at h
  | .perm, c, c', x, h, h' => by
    simp only [atomBlock] at h h'
    cases hc : Expr.decodePerm code c with
    | none =>
      rw [hc] at h
      change (none : Option _) = some x at h
      cases h
    | some g =>
      cases hc' : Expr.decodePerm code c' with
      | none =>
        rw [hc'] at h'
        change (none : Option _) = some x at h'
        cases h'
      | some g' =>
        rw [hc] at h
        rw [hc'] at h'
        change some (CL.resBlock g) = some x at h
        change some (CL.resBlock g') = some x at h'
        have e : CL.resBlock g = CL.resBlock g' := (Option.some.inj h).trans (Option.some.inj h').symm
        have := CL.resBlock_injective e
        subst this
        rw [← Expr.eq_of_decodePerm code hc, ← Expr.eq_of_decodePerm code hc']
  | .reader a, c, c', x, h, h' => by
    simp only [atomBlock] at h h'
    split_ifs at h h' with hc hc'
    have e := CL.rdBlock_injective a ((Option.some.inj h').trans (Option.some.inj h).symm)
    ext
    exact (congrArg Fin.val e).symm
  | .prod _ _, _, _, _, h, _ => by simp [atomBlock] at h

/-- The legs of a code of a given kind (empty off the codes of that kind). -/
def atomLegs (σ : LabShape R.letters) (c : Fin d) : List (Fin q) :=
  ((CL.atomBlock code σ c).map List.ofFn).getD []

/-- When the block of an atom is `x`, its leg list is the list of `x`. -/
theorem atomLegs_of_eq {σ : LabShape R.letters} {c : Fin d} {x : Fin (CL.legWidth σ) → Fin q}
    (h : CL.atomBlock code σ c = some x) : CL.atomLegs code σ c = List.ofFn x := by
  simp [atomLegs, h]

variable (hr : ∀ a, R.readerCount a ≤ d)

/-- Every code of a label is a code of its kind. -/
theorem atomBlock_isSome : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e),
    ∀ p ∈ (Expr.kinds e).zip (Expr.encode code hr e ℓ), (CL.atomBlock code p.1 p.2).isSome
  | _, _, .coupon _, g => by
    simp only [Expr.kinds_coupon, Expr.encode, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton]
    rintro _ rfl
    simp only [atomBlock, Expr.decodePerm_code]
    rfl
  | _, _, .id _, g => by
    simp only [Expr.kinds_id, Expr.encode, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton]
    rintro _ rfl
    simp only [atomBlock, Expr.decodePerm_code]
    rfl
  | _, _, .read a, ℓ => by
    simp only [Expr.kinds_read, Expr.encode, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · simp only [atomBlock, Expr.decodePerm_code]
      rfl
    · simp only [atomBlock]
      split
      · rfl
      · rename_i h
        exact absurd (by simp [Expr.readerLetter]) h
  | _, _, .comp f g, ℓ => by
    intro p hp
    simp only [Expr.kinds_comp, Expr.encode, List.zip_cons_cons, List.mem_cons] at hp
    rw [List.zip_append (by rw [Expr.length_kinds, Expr.length_encode])] at hp
    rcases hp with rfl | hp
    · simp only [atomBlock, Expr.decodePerm_code]
      rfl
    · rcases List.mem_append.mp hp with hp | hp
      · exact atomBlock_isSome f ℓ.2.1 p hp
      · exact atomBlock_isSome g ℓ.2.2 p hp
  | _, _, .tensor f g, ℓ => by
    intro p hp
    simp only [Expr.kinds_tensor, Expr.encode, List.zip_cons_cons, List.mem_cons] at hp
    rw [List.zip_append (by rw [Expr.length_kinds, Expr.length_encode])] at hp
    rcases hp with rfl | hp
    · simp only [atomBlock, Expr.decodePerm_code]
      rfl
    · rcases List.mem_append.mp hp with hp | hp
      · exact atomBlock_isSome f ℓ.2.1 p hp
      · exact atomBlock_isSome g ℓ.2.2 p hp

/-- **The code legs of the labels of the shape of an expression**, listed: the legs of each code,
in the order of the codes. -/
theorem ofFn_legCode : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e),
    List.ofFn (CL.legCode (Expr.labelShape e) ((Expr.labelsEquiv R.Perms R.readerCount e).symm ℓ)) =
      ((Expr.kinds e).zipWith (CL.atomLegs code) (Expr.encode code hr e ℓ)).flatten
  | _, _, .coupon _, g => by
    simp [Expr.kinds_coupon, Expr.encode, Expr.labelShape, Expr.labelsEquiv, legCode, atomLegs, atomBlock,
      Expr.decodePerm_code]
    rfl
  | _, _, .id _, g => by
    simp [Expr.kinds_id, Expr.encode, Expr.labelShape, Expr.labelsEquiv, legCode, atomLegs, atomBlock,
      Expr.decodePerm_code]
    rfl
  | _, _, .read a, ℓ => by
    simp [Expr.kinds_read, Expr.encode, Expr.labelShape, Expr.labelsEquiv, legCode, atomLegs, atomBlock,
      Expr.decodePerm_code, Expr.readerLetter]
    change List.ofFn (Fin.append (CL.resBlock ℓ.1) (CL.rdBlock a ℓ.2)) = _
    rw [List.ofFn_fin_append]
    rfl
  | _, _, .comp f g, ℓ => by
    have hf := ofFn_legCode f ℓ.2.1
    have hg := ofFn_legCode g ℓ.2.2
    simp only [Expr.kinds_comp, Expr.encode, List.zipWith_cons_cons, List.flatten_cons]
    rw [List.zipWith_append (by rw [Expr.length_kinds, Expr.length_encode]), List.flatten_append, ← hf, ← hg]
    change List.ofFn (Fin.append (CL.resBlock ℓ.1) (Fin.append _ _)) = _
    rw [List.ofFn_fin_append, List.ofFn_fin_append]
    simp [atomLegs, atomBlock, Expr.decodePerm_code]
    rfl
  | _, _, .tensor f g, ℓ => by
    have hf := ofFn_legCode f ℓ.2.1
    have hg := ofFn_legCode g ℓ.2.2
    simp only [Expr.kinds_tensor, Expr.encode, List.zipWith_cons_cons, List.flatten_cons]
    rw [List.zipWith_append (by rw [Expr.length_kinds, Expr.length_encode]), List.flatten_append, ← hf, ← hg]
    change List.ofFn (Fin.append (CL.resBlock ℓ.1) (Fin.append _ _)) = _
    rw [List.ofFn_fin_append, List.ofFn_fin_append]
    simp [atomLegs, atomBlock, Expr.decodePerm_code]
    rfl

/-- The leg width of the label shape of an expression is the sum of the leg widths of its label kinds. -/
theorem legWidth_labelShape : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    CL.legWidth (Expr.labelShape e) = ((Expr.kinds e).map CL.legWidth).sum
  | _, _, .coupon _ => by simp [Expr.labelShape]
  | _, _, .id _ => by simp [Expr.labelShape]
  | _, _, .read _ => by simp [Expr.labelShape, legWidth]
  | _, _, .comp f g => by
    simp only [Expr.labelShape, Expr.kinds_comp, legWidth, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, legWidth_labelShape f, legWidth_labelShape g]
  | _, _, .tensor f g => by
    simp only [Expr.labelShape, Expr.kinds_tensor, legWidth, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, legWidth_labelShape f, legWidth_labelShape g]

/-- The kind index of the label at a position of a closed expression. -/
def termIdx (e : Expr R.signature [] []) (j : Fin (Expr.arity e)) : Fin (R.letters + 1) :=
  Expr.kindAt e j

/-- The kind of the label at a position of a closed expression. -/
def termKind (e : Expr R.signature [] []) (j : Fin (Expr.arity e)) : LabShape R.letters :=
  Expr.kindShape (termIdx e j)

/-- The width of a kind index. -/
def kindWidth (κ : Fin (R.letters + 1)) : ℕ := CL.legWidth (Expr.kindShape κ)

/-- The blocks of a kind index. -/
def kindBlocks (κ : Fin (R.letters + 1)) : Fin d → Option (Fin (CL.kindWidth κ) → Fin q) :=
  CL.atomBlock code (Expr.kindShape κ)

/-- **The width of a position**: the legs of the kind of its label. -/
def termWidth (e : Expr R.signature [] []) (j : Fin (Expr.arity e)) : ℕ := CL.legWidth (termKind e j)

/-- **The blocks of a position**: the blocks of legs of the codes of the kind of its label. -/
def termBlocks (e : Expr R.signature [] []) (j : Fin (Expr.arity e)) :
    Fin d → Option (Fin (CL.termWidth e j) → Fin q) :=
  CL.atomBlock code (termKind e j)

/-- The block of legs of a term determines the code. -/
theorem termBlocks_injective (e : Expr R.signature [] []) (j : Fin (Expr.arity e)) (c c' : Fin d)
    (x : Fin (CL.termWidth e j) → Fin q) :
    CL.termBlocks code e j c = some x → CL.termBlocks code e j c' = some x → c = c' :=
  CL.atomBlock_injective code _ c c' x

/-- The leg widths of the terms of a closed expression add up to the leg width of its label shape. -/
theorem sum_termWidth (e : Expr R.signature [] []) :
    ∑ j, CL.termWidth e j = CL.legWidth (Expr.labelShape e) := by
  rw [CL.legWidth_labelShape, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [Expr.length_kinds]
  · intro i h1 h2
    simp [termWidth, termKind, termIdx, Expr.kindAt, Expr.kinds]

/-- The block of legs at the code of a label is defined. -/
theorem termBlocks_isSome (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (j : Fin (Expr.arity e)) : (CL.termBlocks code e j (Expr.codeTuple code hr e ℓ j)).isSome := by
  have hlen : j.val < ((Expr.kinds e).zip (Expr.encode code hr e ℓ)).length := by
    simp [Expr.length_kinds, Expr.length_encode]
  have := CL.atomBlock_isSome code hr e ℓ _ (List.getElem_mem hlen)
  rw [List.getElem_zip] at this
  have hk : (Expr.kinds e)[j.val]'(by simp [Expr.length_kinds]) =
      Expr.kindShape ((Expr.kindIdx e)[j.val]'(by simp [Expr.length_kindIdx])) := List.getElem_map ..
  revert this
  generalize hσ : (Expr.kinds e)[j.val]'(by simp [Expr.length_kinds]) = σ
  rw [hk] at hσ
  subst hσ
  intro this
  exact this

/-- **A coding of the labels of a shape on blocks of code legs**: the labels `Λ` of a label shape `σ`, a kind at
each of `N` positions, the codes of a label at the positions (injective, each a code of the kind of its position),
and the code legs of a label listed as the legs of its codes, position by position. -/
structure LegCoding (σ : LabShape R.letters) (Λ : Type) (N : ℕ) where
  equiv : LabShape.Idx R.Perms R.readerCount σ ≃ Λ
  kind : Fin N → LabShape R.letters
  codes : Λ → Fin N → Fin d
  codes_injective : Function.Injective codes
  isSome : ∀ ℓ j, (CL.atomBlock code (kind j) (codes ℓ j)).isSome
  width_eq : CL.legWidth σ = ∑ j, CL.legWidth (kind j)
  ofFn_legCode : ∀ ℓ, List.ofFn (CL.legCode σ (equiv.symm ℓ)) =
    (List.ofFn fun j => CL.atomLegs code (kind j) (codes ℓ j)).flatten

namespace LegCoding

variable {CL code} {σ : LabShape R.letters} {Λ : Type} {N : ℕ} (C : CL.LegCoding code σ Λ N)

/-- **The leg tuple of a label**: each code on its block of legs. -/
def legTuple (ℓ : Λ) : Fin (∑ j, CL.legWidth (C.kind j)) → Fin q :=
  expand (β := fun j => CL.atomBlock code (C.kind j)) (C.codes ℓ)
    (fun j => (CL.atomBlock code (C.kind j) (C.codes ℓ j)).get (C.isSome ℓ j)) (fun _ => (Option.some_get _).symm)

/-- The leg tuple of a label decodes to the codes of the label. -/
theorem decodes_legTuple (ℓ : Λ) :
    Decodes (fun j => CL.legWidth (C.kind j)) (fun j => CL.atomBlock code (C.kind j)) (C.codes ℓ) (C.legTuple ℓ) :=
  fun j => by
    rw [legTuple, blocksOf_expand]
    exact (Option.some_get _).symm

/-- The leg tuple of a label lists the legs of the leg code of the label. -/
theorem ofFn_legTuple (ℓ : Λ) : List.ofFn (C.legTuple ℓ) = List.ofFn (CL.legCode σ (C.equiv.symm ℓ)) := by
  rw [C.ofFn_legCode, legTuple]
  unfold expand
  refine Eq.trans (ofFn_sigma (s := fun j => CL.legWidth (C.kind j)) (fun j =>
    (CL.atomBlock code (C.kind j) (C.codes ℓ j)).get (C.isSome ℓ j))) ?_
  exact congrArg (fun F => (List.ofFn F).flatten)
    (funext fun j => (CL.atomLegs_of_eq code (Option.some_get _).symm).symm)

/-- **The leg tuple of a label read at the legs of the shape is the tuple of code legs of the label.** -/
theorem legTuple_cast (ℓ : Λ) : C.legTuple ℓ ∘ Fin.cast C.width_eq = CL.legCode σ (C.equiv.symm ℓ) := by
  funext k
  have h := C.ofFn_legTuple ℓ
  have hk : k.val < (List.ofFn (C.legTuple ℓ)).length := by
    simp only [List.length_ofFn]
    exact (Fin.cast C.width_eq k).isLt
  have := List.getElem_of_eq h hk
  simp only [List.getElem_ofFn] at this
  exact this

end LegCoding

/-- **The coding of the labels of a closed expression**: the kinds and the codes in the order of the codes. -/
def exprCoding (e : Expr R.signature [] []) :
    CL.LegCoding code (Expr.labelShape e) (Expr.Labels R.Perms R.readerCount e) (Expr.arity e) where
  equiv := Expr.labelsEquiv R.Perms R.readerCount e
  kind := termKind e
  codes := Expr.codeTuple code hr e
  codes_injective := Expr.codeTuple_injective code hr e
  isSome := CL.termBlocks_isSome code hr e
  width_eq := (CL.sum_termWidth e).symm
  ofFn_legCode ℓ := by
    rw [CL.ofFn_legCode code hr e ℓ]
    congr 1
    apply List.ext_getElem
    · simp [Expr.length_kinds, Expr.length_encode]
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_zipWith, Expr.kinds, List.getElem_map]
      rfl

/-- **The leg tuple of the labels**: each label on its block of code legs. -/
def legTuple (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e) :
    Fin (∑ j, CL.termWidth e j) → Fin q :=
  expand (β := CL.termBlocks code e) (Expr.codeTuple code hr e ℓ)
    (fun j => (CL.termBlocks code e j (Expr.codeTuple code hr e ℓ j)).get (CL.termBlocks_isSome code hr e ℓ j))
    (fun _ => (Option.some_get _).symm)

/-- The leg tuple of a labelling of a closed expression decodes to its code tuple. -/
theorem decodes_legTuple (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e) :
    Decodes (CL.termWidth e) (CL.termBlocks code e) (Expr.codeTuple code hr e ℓ)
      (CL.legTuple code hr e ℓ) :=
  (CL.exprCoding code hr e).decodes_legTuple ℓ

/-- The leg tuple of a labelling lists the legs of the leg code of the labelling. -/
theorem ofFn_legTuple (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e) :
    List.ofFn (CL.legTuple code hr e ℓ) =
      List.ofFn (CL.legCode (Expr.labelShape e) ((Expr.labelsEquiv R.Perms R.readerCount e).symm ℓ)) :=
  (CL.exprCoding code hr e).ofFn_legTuple ℓ

end RecordCodeLegs

namespace RecordDatum

/-- The zero element is central. -/
theorem isCentral_zero : R.IsCentral 0 := by
  have h := R.isCentral_sum (∅ : Finset Unit) (fun _ => 0) (by simp)
  simpa using h

/-- The vector of a closed map at the root `σ(h) = m^* h`. -/
theorem vec_root (M : Matrix (R.Reg × Unit) ((R.Reg × R.Reg) × Unit) L.K) :
    (fun i => ((Matrix.of fun i (p : R.Reg × Unit) => if i = p.1 then (1 : L.K) else 0) * M *
      Matrix.of fun (p : (R.Reg × R.Reg) × Unit) (_ : Unit) => (R.comul *ᵥ R.root) p.1) i ()) = R.rootValue M := by
  funext i
  erw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, of_apply, Fintype.sum_prod_type, Fintype.sum_unique, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, rootValue]

/-- **The root vector of a closed left-linear map, right-linear at the unit, is central** (Lemma 17.24): the map is the
extension of a right-linear map `L_γ`, so its value at `σ(h)` is `(Σ_i a_i γ b_i) h`, `m^*(1) = Σ_i a_i ⊗ b_i`. -/
theorem rootValue_central_of_linear (laws : R.Laws) (M : Matrix (R.Reg × Unit) ((R.Reg × R.Reg) × Unit) L.K)
    (hL : R.LeftLinear M) (hR : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K)
      (RefPassage.trivial R.Reg L.K) (atUnit (R.regAlgebra laws) M)) :
    R.IsCentral (R.rootValue M) := by
  have hM : M = leftExtend (R.regAlgebra laws) (atUnit (R.regAlgebra laws) M) := eq_leftExtend_atUnit laws hL
  set X := atUnit (R.regAlgebra laws) M with hXdef
  have hX : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K) X := hR
  set γ : R.Reg → L.K := fun t => ∑ u, R.unit u * X (t, ()) (u, ()) with hγ
  have hXe : ∀ s b, X (s, ()) (b, ()) = R.prod γ (R.ev b) s := fun s b => by
    rw [R.closed_eq_leftMul laws hX, R.prod_ev_right]
  have hA : R.rootValue M =
      ∑ a, ∑ b, (R.comul *ᵥ R.root) (a, b) • R.prod (R.ev a) (R.prod γ (R.ev b)) := by
    rw [hM]
    funext i
    simp only [rootValue, leftExtend, regAlgebra, of_apply, Fintype.sum_prod_type, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, R.prod_ev_left]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hXe, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hB : ∀ a b, (R.comul *ᵥ R.root) (a, b) = ∑ t, R.copair (a, t) * R.prod (R.ev t) R.root b := by
    intro a b
    simp only [mulVec, dotProduct, R.prod_ev_left, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← R.copair_right laws a b x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hC : R.rootValue M = R.prod (R.centralExpect γ) R.root := by
    rw [hA, R.centralExpect_eq, R.prod_sum_left]
    simp only [R.prod_sum_left, R.prod_smul_left]
    simp only [hB, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [mul_smul]
    rw [← Finset.smul_sum]
    congr 1
    rw [R.prod_assoc laws, R.prod_assoc laws]
    conv_rhs => rw [R.vec_expand (R.prod (R.ev t) R.root)]
    simp only [R.prod_sum_right, R.prod_smul_right]
  rw [hC]
  exact R.isCentral_prod laws (R.centralExpect_central laws γ) laws.root_central

/-- **The root vector of a closed record term is central** (Lemma 17.24): the term is left-linear and right-linear at
the unit (`term_leftLinear`, `term_rightLin`). -/
theorem rootValue_term_central (laws : R.Laws) (e : Expr R.signature [] [])
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    R.IsCentral (R.rootValue (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws)
      R.signatureMat R.resolution R.readerCount R.wordReader e ℓ)) :=
  R.rootValue_central_of_linear laws _ (R.term_leftLinear laws e ℓ) (R.term_rightLin laws e ℓ)

end RecordDatum

section Root

variable {q d : ℕ} (CL : RecordCodeLegs R laws q) (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

section Coding

variable {R laws CL code}

/-- **The root reading of a closed labelled map with free code legs whose root values are central**, for any coding
of its labels on blocks of code legs: the map, closed at the root and read at `ζ`, is one member of the family on the
leg tuples, equal on the leg tuple of a label to the reading of the map at that label and zero off the leg tuples. -/
theorem RecordCodeLegs.LegCoding.rootReading {σ : LabShape R.letters} {Λ : Type} [Fintype Λ] {N : ℕ}
    (C : CL.LegCoding code σ Λ N) {X : LegGens R q}
    (T : LabShape.Idx R.Perms R.readerCount σ → Matrix ⟦.prod .ref (.word [])⟧ ⟦.prod (.prod .ref .ref) (.word [])⟧ L.K)
    (hT : (legCalculus R laws CL X).Holds T) (hc : ∀ x, R.IsCentral (R.rootValue (T x))) :
    ∃ f, RootReading (planarFamily R laws CL X) (fun j => CL.legWidth (C.kind j)) (fun j => CL.atomBlock code (C.kind j))
      (fun z => ∑ ℓ ∈ Finset.univ.filter (fun ℓ => C.codes ℓ = z),
        Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (T (C.equiv.symm ℓ))) f := by
  obtain ⟨T', hT', eT, zT⟩ := hT
  let D : Matrix R.Reg (R.Reg × Unit) L.K := Matrix.of fun i p => if i = p.1 then 1 else 0
  let V : Matrix ((R.Reg × R.Reg) × Unit) Unit L.K := Matrix.of fun p _ => (R.comul *ᵥ R.root) p.1
  have hD : PlanarHolds R laws CL X (m := 0) (s := .prod .ref (.word [])) (t := .ref) fun _ => D :=
    PlanarHolds.base _ RecordBase.drop
  have hV : PlanarHolds R laws CL X (m := 0) (s := .word []) (t := .prod (.prod .ref .ref) (.word []))
      fun _ => V := PlanarHolds.base _ RecordBase.rootVec
  have hX := (hD.const_mul hT').mul_const hV
  have cX : ∀ u, R.IsCentral fun i => (D * T' u * V) i () := by
    intro u
    change R.IsCentral (fun i => ((Matrix.of fun i (p : R.Reg × Unit) => if i = p.1 then (1 : L.K) else 0) *
      T' u * Matrix.of fun (p : (R.Reg × R.Reg) × Unit) (_ : Unit) => (R.comul *ᵥ R.root) p.1) i ())
    rw [R.vec_root]
    by_cases hu : ∃ x, CL.legCode _ x = u
    · obtain ⟨x, rfl⟩ := hu
      rw [← eT]
      exact hc x
    · push Not at hu
      rw [zT u hu]
      have h0 : R.rootValue 0 = 0 := by
        funext i
        simp [RecordDatum.rootValue]
      rw [h0]
      exact R.isCentral_zero
  have mem : (fun u => R.readVec (D * T' u * V)) ∈ (planarFamily R laws CL X).functions _ :=
    ⟨_, hX, cX, rfl⟩
  refine ⟨fun t => R.readVec (D * T' (t ∘ Fin.cast C.width_eq) * V), ?_, ?_, ?_⟩
  · exact Or.inr ⟨1, one_ne_zero, _, (planarFamily R laws CL X).reindex mem (Fin.cast C.width_eq),
      (one_smul _ _).symm⟩
  · intro z t dz
    by_cases ex : ∃ ℓ, C.codes ℓ = z
    · obtain ⟨ℓ, rfl⟩ := ex
      have ht : t = C.legTuple ℓ := by
        apply eq_of_blocksOf
        intro j
        have h1 := C.decodes_legTuple ℓ j
        have h2 := dz j
        rw [h1] at h2
        exact (Option.some.inj h2).symm
      have hs : Finset.univ.filter (fun ℓ' => C.codes ℓ' = C.codes ℓ) = {ℓ} := by
        ext ℓ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => C.codes_injective h, fun h => h ▸ rfl⟩
      rw [hs, Finset.sum_singleton, ht, C.legTuple_cast ℓ, ← eT]
      exact readVec_root R _
    · push Not at ex
      rw [Finset.sum_eq_zero fun ℓ hℓ => absurd (Finset.mem_filter.mp hℓ).2 (ex ℓ)]
      rw [zT _ fun x hx => ?_, Matrix.mul_zero, Matrix.zero_mul]
      · simp [RecordDatum.readVec]
      · obtain ⟨ℓ, rfl⟩ : ∃ ℓ, C.equiv.symm ℓ = x := ⟨C.equiv x, by simp⟩
        rw [← C.legTuple_cast ℓ] at hx
        have ht := comp_finCast_cancel C.width_eq hx
        apply ex ℓ
        exact Decodes.unique (fun j => CL.atomBlock_injective code (C.kind j)) (ht ▸ C.decodes_legTuple ℓ) dz
  · intro t none
    rw [zT _ fun x hx => ?_, Matrix.mul_zero, Matrix.zero_mul]
    · simp [RecordDatum.readVec]
    · obtain ⟨ℓ, rfl⟩ : ∃ ℓ, C.equiv.symm ℓ = x := ⟨C.equiv x, by simp⟩
      rw [← C.legTuple_cast ℓ] at hx
      have ht := comp_finCast_cancel C.width_eq hx
      exact none ⟨_, ht ▸ C.decodes_legTuple ℓ⟩

end Coding

include hr in
/-- **The root reading of a closed labelled map with free code legs whose root values are central.** -/
theorem root_reading_of {X : LegGens R q} (e : Expr R.signature [] [])
    (T : LabShape.Idx R.Perms R.readerCount (Expr.labelShape e) →
      Matrix ⟦.prod .ref (.word [])⟧ ⟦.prod (.prod .ref .ref) (.word [])⟧ L.K)
    (hT : (legCalculus R laws CL X).Holds T) (hc : ∀ x, R.IsCentral (R.rootValue (T x))) :
    ∃ f, RootReading (planarFamily R laws CL X) (CL.termWidth e) (CL.termBlocks code e)
      (Expr.tupleRecord code fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
        (T ((Expr.labelsEquiv R.Perms R.readerCount e).symm ℓ))) f := by
  obtain ⟨f, reading⟩ := (CL.exprCoding code hr e).rootReading T hT hc
  refine ⟨f, ?_⟩
  rw [show (Expr.tupleRecord code fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
      (T ((Expr.labelsEquiv R.Perms R.readerCount e).symm ℓ))) = _ from
    funext fun z => Expr.tupleRecord_eq_sum code hr e _ z]
  exact reading

include hr in
/-- **The root reading of a closed labelled map with free code legs** reading the terms of the record. -/
theorem rootReading {X : LegGens R q} (e : Expr R.signature [] [])
    (T : LabShape.Idx R.Perms R.readerCount (Expr.labelShape e) →
      Matrix ⟦.prod .ref (.word [])⟧ ⟦.prod (.prod .ref .ref) (.word [])⟧ L.K)
    (hT : (legCalculus R laws CL X).Holds T)
    (hTe : ∀ x, T x = Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat
      R.resolution R.readerCount R.wordReader e (Expr.labelsEquiv R.Perms R.readerCount e x)) :
    ∃ f, RootReading (planarFamily R laws CL X) (CL.termWidth e) (CL.termBlocks code e)
      (Expr.tupleRecord code fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
        (T ((Expr.labelsEquiv R.Perms R.readerCount e).symm ℓ))) f :=
  root_reading_of R laws CL code hr e T hT fun x => by
    rw [hTe]
    exact R.rootValue_term_central laws e _

/-- A generator without labels holds in the calculus of code legs. -/
theorem legCalculus_base {X : LegGens R q} {s t : Shape R.letters} {M : Matrix ⟦t⟧ ⟦s⟧ L.K}
    (h : RecordBase R laws M) : (legCalculus R laws CL X).Holds (σ := .unit) fun _ => M :=
  ⟨fun _ => M, PlanarHolds.base M h, fun _ => rfl, fun _ hu => absurd (funext fun i => Fin.elim0 i) (hu ())⟩

include hr in
/-- **The gadgets of the record terms of a record datum with code legs** (with the given generators `X`, by default
none). -/
def recordTermGadgets (X : LegGens R q := fun _ => False) :
    TermGadgets (planarFamily R laws CL X) (R.regAlgebra laws) R.letterDim (R.refPassage laws)
      R.signatureMat R.resolution R.readerCount R.wordReader R.comul R.root R.reading code :=
  (legCalculus R laws CL X).toTermGadgets (planarFamily R laws CL X) (R.regAlgebra laws)
    (R.refPassage laws) R.signatureMat R.resolution R.wordReader R.comul R.root R.reading code
    (legCalculus_base R laws CL RecordBase.unit) (legCalculus_base R laws CL RecordBase.mul)
    (fun w => legCalculus_base R laws CL (RecordBase.passage w))
    (fun w => legCalculus_base R laws CL (RecordBase.passageInv w))
    (fun k => legCalculus_base R laws CL (RecordBase.coupon k))
    ⟨CL.res, PlanarHolds.res, fun g => (CL.res_block g).symm, fun u hu => CL.res_off u hu⟩
    (fun a => ⟨CL.rd a, PlanarHolds.rd a, fun i => (CL.rd_block a i).symm, fun u hu => CL.rd_off a u hu⟩)
    (fun v v' => legCalculus_base R laws CL (RecordBase.appendRows v v'))
    (fun u u' => legCalculus_base R laws CL (RecordBase.appendCols u u'))
    (CL.termWidth) (CL.termBlocks code) (CL.termBlocks_injective code)
    fun e T hT hTe => rootReading R laws CL code hr e T hT hTe

include hr in
/-- **Every record of a record datum lies in the scaled family on block tuples** (Lemma 15.19, Lemma 15.19). -/
theorem record_mem_planarFamily (e : Expr R.signature [] []) (X : LegGens R q := fun _ => False) :
    blockRecord (CL.termWidth e) (CL.termBlocks code e) (Expr.tupleRecord code (R.recordOf laws e)) = 0 ∨
      blockRecord (CL.termWidth e) (CL.termBlocks code e) (Expr.tupleRecord code (R.recordOf laws e)) ∈
        (planarFamily R laws CL X).scaled.functions (∑ j, CL.termWidth e j) :=
  (recordTermGadgets R laws CL code hr X).blockRecord_mem e

end Root

end SymPlGH.Evaluation.Odd.Record
