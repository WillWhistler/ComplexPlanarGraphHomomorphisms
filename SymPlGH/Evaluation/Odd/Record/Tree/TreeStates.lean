module

public import SymPlGH.Evaluation.Odd.Record.DistGrow
public import SymPlGH.Evaluation.Odd.Record.TermRules
public import SymPlGH.Evaluation.Odd.Record.Entry

/-!
# The distributed tree of a tree state

Lemma 15.18 and Theorem 15.20 (a tree state is a tree of bounded vertices),
Theorem 15.20 (the tree state `u = U_0` is the value of a bounded tensor
tree).

Every tree state at fixed labels is, column by column, the chain of a distributed tree: a tree
over `distAlphabet` whose leaves are the positions of a slot word `s` of the word of the state,
`U_0(e_τ) = Σ_d T(d) K_s(e_d)(τ)`, or the term vanishes by rule 1.

* `multsN`, `exists_split`: a slot word of `l a r` splits at the letter `a`.
* `letterPos`: the index of the `n`-th letter position in a list of position types.
* `treeOf`, `stepTree`: the distributed tree of an expression at labels, with its position types,
  or `none` when rule 1 makes the term vanish.
* `TreeRep`, `treeOf_rep`: the tree of a tree state represents its unit value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

namespace SlotWord

variable {n : ℕ}

/-- `j` multiplier positions in front of a slot word. -/
def multsN {w : List (Fin n)} : ℕ → SlotWord w → SlotWord w
  | 0, s => s
  | j + 1, s => .mult (multsN j s)

/-- Multiplying and then appending is appending and then multiplying. -/
theorem multsN_append {u v : List (Fin n)} (s : SlotWord u) (t : SlotWord v) :
    ∀ j, (multsN j s).append t = multsN j (s.append t)
  | 0 => rfl
  | j + 1 => by
    change SlotWord.mult ((multsN j s).append t) = SlotWord.mult (multsN j (s.append t))
    rw [multsN_append s t j]

/-- A slot word of a word beginning with `b` is a run of multiplier positions, then `b`. -/
theorem exists_mults_letter : ∀ {v : List (Fin n)} (s : SlotWord v) (b : Fin n) (X : List (Fin n)),
    v = b :: X → ∃ (j : ℕ) (t : SlotWord X), HEq s (multsN j (SlotWord.letter b t))
  | _, .nil, _, _, hv => by cases hv
  | _, .mult s, b, X, hv => by
    obtain ⟨j, t, h⟩ := exists_mults_letter s b X hv
    subst hv
    exact ⟨j + 1, t, heq_of_eq (congrArg SlotWord.mult (eq_of_heq h))⟩
  | _, .letter _ s, _, _, hv => by
    cases hv
    exact ⟨0, s, HEq.rfl⟩

/-- **A slot word of `l a r` splits at the letter `a`.** -/
theorem exists_split (a : Fin n) (r : List (Fin n)) :
    ∀ (l : List (Fin n)) (s : SlotWord ((l ++ [a]) ++ r)), ∃ (s₁ : SlotWord l) (s₂ : SlotWord r),
      s = (s₁.append (SlotWord.nil.append (SlotWord.letter a SlotWord.nil))).append s₂
  | [], s => by
    obtain ⟨j, t, h⟩ := exists_mults_letter s a r rfl
    refine ⟨multsN j .nil, t, ?_⟩
    rw [eq_of_heq h, multsN_append, multsN_append]
    rfl
  | b :: l, s => by
    obtain ⟨j, t, h⟩ := exists_mults_letter s b ((l ++ [a]) ++ r) rfl
    obtain ⟨s₁, s₂, rfl⟩ := exists_split a r l t
    refine ⟨multsN j (.letter b s₁), s₂, ?_⟩
    rw [eq_of_heq h, multsN_append, multsN_append]
    rfl

end SlotWord

end RecordDatum

/-- **The index of the `n`-th letter position** in a list of position types. -/
def letterPos {α : Type} : ℕ → List (Option α) → ℕ
  | _, [] => 0
  | n, none :: os => letterPos n os + 1
  | 0, some _ :: _ => 0
  | n + 1, some _ :: os => letterPos n os + 1

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The letter position in concatenated slot types is offset by the first part. -/
theorem letterPos_slotTypes : ∀ {l : List (Fin R.letters)} (s₁ : SlotWord l) (k : ℕ)
    (rest : List (Option (Fin R.letters))),
    letterPos (l.length + k) (R.slotTypes s₁ ++ rest) = (R.slotTypes s₁).length + letterPos k rest
  | _, .nil, k, rest => by simp [slotTypes]
  | _, .mult s, k, rest => by
    change letterPos _ (none :: (R.slotTypes s ++ rest)) = (none :: R.slotTypes s).length + _
    rw [letterPos, letterPos_slotTypes s k rest]
    simp only [List.length_cons]
    omega
  | _, .letter a (w := w) s, k, rest => by
    change letterPos ((a :: w).length + k) (some a :: (R.slotTypes s ++ rest)) =
      (some a :: R.slotTypes s).length + _
    rw [show (a :: w).length + k = (w.length + k) + 1 by simp; omega, letterPos,
      letterPos_slotTypes s k rest]
    simp only [List.length_cons]
    omega


variable (laws : R.Laws)

/-- A list of leaves has the leaf dimensions of its slots. -/
theorem leafDimsL_replicate {K : Type} (A : DAlphabet K) :
    ∀ ts : List A.edge, DTree.leafDimsL A ts (List.replicate ts.length DTree.leaf) = ts.map A.dim
  | [] => rfl
  | t :: ts => by
    simp only [List.length_cons, List.replicate_succ, DTree.leafDimsL, DTree.leafDims, List.map_cons,
      leafDimsL_replicate A ts, List.singleton_append]

/-- The leaf dimensions of a star are the edge dimensions of its outputs. -/
theorem leafDims_star (ν : DNode R) (d : ℕ) :
    DTree.leafDims (R.distAlphabet laws) d (DTree.star (R.distAlphabet laws) ν) =
      (R.dOutputs ν).map R.dEdgeDim := by
  simp only [DTree.star, DTree.leafDims]
  exact leafDimsL_replicate (R.distAlphabet laws) _

/-- **Twisting positions keeps the shape** of a tree. -/
theorem twistFrom_shape (h : R.Perms) : ∀ (os : List (Option (Fin R.letters))) (n : ℕ)
    (T : DTree (DNode R)), DTree.WF (R.distAlphabet laws) T → n + os.length ≤ T.leaves →
    (∀ j (hj : j < os.length), (DTree.leafDims (R.distAlphabet laws) 1 T).getD (n + j) 0 =
      R.posDim os[j]) →
    DTree.WF (R.distAlphabet laws) (R.twistFrom laws h n os T) ∧
      (R.twistFrom laws h n os T).leaves = T.leaves ∧
      DTree.leafDims (R.distAlphabet laws) 1 (R.twistFrom laws h n os T) =
        DTree.leafDims (R.distAlphabet laws) 1 T
  | [], _, T, hT, _, _ => ⟨hT, rfl, rfl⟩
  | o :: os, n, T, hT, hn, hd => by
    obtain ⟨h1, h2, h3⟩ := R.subst_unary_shape laws (.twist o h) o rfl T hT n
      (by simp at hn; omega) (by have e := hd 0 (by simp); rw [Nat.add_zero] at e; exact e)
    obtain ⟨g1, g2, g3⟩ := twistFrom_shape h os (n + 1) _ h1 (by rw [h2]; simp at hn; omega)
      (fun j hj => by
        rw [h3, show n + 1 + j = n + (j + 1) by omega]
        exact hd (j + 1) (by simpa using hj))
    exact ⟨g1, g2.trans h2, g3.trans h3⟩


/-- A list of leaves is typed by its slots. -/
theorem typedL_replicate {K : Type} (A : DAlphabet K) :
    ∀ ts : List A.edge, DTree.TypedL A ts (List.replicate ts.length DTree.leaf)
  | [] => trivial
  | _ :: ts => ⟨trivial, typedL_replicate A ts⟩

/-- The leaf types of a list of leaves are its slots. -/
theorem leafTypesL_replicate {K : Type} (A : DAlphabet K) :
    ∀ ts : List A.edge, DTree.leafTypesL A ts (List.replicate ts.length DTree.leaf) = ts
  | [] => rfl
  | t :: ts => by
    simp only [List.length_cons, List.replicate_succ, DTree.leafTypesL, DTree.leafTypes,
      leafTypesL_replicate A ts, List.singleton_append]

/-- A star is typed by the input of its node. -/
theorem typed_star (ν : DNode R) :
    DTree.Typed (R.distAlphabet laws) (R.dInput ν) (DTree.star (R.distAlphabet laws) ν) :=
  ⟨rfl, typedL_replicate (R.distAlphabet laws) _⟩

/-- The leaf types of a star are the outputs of its node. -/
theorem leafTypes_star (ν : DNode R) (t : Option (Option (Fin R.letters))) :
    DTree.leafTypes (R.distAlphabet laws) t (DTree.star (R.distAlphabet laws) ν) = R.dOutputs ν := by
  simp only [DTree.star, DTree.leafTypes]
  exact leafTypesL_replicate (R.distAlphabet laws) _

/-- **Replacing a leaf by a node of its type** keeps the tree typed, and the leaf types become
the output types of the node. -/
theorem subst_typed (ν : DNode R) (T : DTree (DNode R)) (hT : DTree.WF (R.distAlphabet laws) T)
    (hty : DTree.Typed (R.distAlphabet laws) none T) (n : ℕ) (hn : n < T.leaves)
    (hin : (DTree.leafTypes (R.distAlphabet laws) none T).getD n none = R.dInput ν) :
    DTree.Typed (R.distAlphabet laws) none (DTree.subst n (DTree.star (R.distAlphabet laws) ν) T) ∧
      DTree.leafTypes (R.distAlphabet laws) none (DTree.subst n (DTree.star (R.distAlphabet laws) ν) T) =
        (DTree.leafTypes (R.distAlphabet laws) none T).take n ++ R.dOutputs ν ++
          (DTree.leafTypes (R.distAlphabet laws) none T).drop (n + 1) := by
  refine ⟨DTree.typed_subst (R.distAlphabet laws) n none none T hT hn hty
    (by rw [hin]; exact R.typed_star laws ν), ?_⟩
  rw [DTree.leafTypes_subst (R.distAlphabet laws) n _ none none T hT hn, R.leafTypes_star laws]

/-- **Twisting positions keeps the tree typed and its leaf types.** -/
theorem twistFrom_typed (h : R.Perms) : ∀ (os : List (Option (Fin R.letters))) (n : ℕ)
    (T : DTree (DNode R)), DTree.WF (R.distAlphabet laws) T → n + os.length ≤ T.leaves →
    DTree.Typed (R.distAlphabet laws) none T →
    (∀ j (hj : j < os.length), (DTree.leafTypes (R.distAlphabet laws) none T).getD (n + j) none =
      some os[j]) →
    DTree.Typed (R.distAlphabet laws) none (R.twistFrom laws h n os T) ∧
      DTree.leafTypes (R.distAlphabet laws) none (R.twistFrom laws h n os T) =
        DTree.leafTypes (R.distAlphabet laws) none T
  | [], _, T, _, _, hty, _ => ⟨hty, rfl⟩
  | o :: os, n, T, hT, hn, hty, hd => by
    have hd0 : (DTree.leafTypes (R.distAlphabet laws) none T).getD n none = some o := by
      have e := hd 0 (by simp)
      rw [Nat.add_zero] at e
      exact e
    have hn' : n < T.leaves := by simp at hn; omega
    obtain ⟨t1, t2⟩ := R.subst_typed laws (.twist o h) T hT hty n hn' hd0
    have hlen := DTree.length_leafTypes (R.distAlphabet laws) none T hT
    have t2' : DTree.leafTypes (R.distAlphabet laws) none
        (DTree.subst n (DTree.star (R.distAlphabet laws) (.twist o h)) T) =
        DTree.leafTypes (R.distAlphabet laws) none T := by
      rw [t2]
      change _ ++ [some o] ++ _ = _
      conv_rhs => rw [← List.take_append_drop n (DTree.leafTypes (R.distAlphabet laws) none T),
        List.drop_eq_getElem_cons (by omega)]
      rw [List.getD_eq_getElem _ _ (by omega)] at hd0
      rw [hd0]
      simp
    obtain ⟨w1, -, -⟩ := R.subst_unary_shape laws (.twist o h) o rfl T hT n hn'
      (by show (DTree.leafDims (R.distAlphabet laws) ((R.distAlphabet laws).dim none) T).getD n 0 = _
          rw [DTree.leafDims_eq_map (R.distAlphabet laws) none,
            List.getD_eq_getElem _ _ (by simp; omega)]
          rw [List.getD_eq_getElem _ _ (by omega)] at hd0
          simp [hd0, dEdgeDim])
    have hl1 : (DTree.subst n (DTree.star (R.distAlphabet laws) (.twist o h)) T).leaves = T.leaves := by
      rw [DTree.leaves_subst _ _ T hn', DTree.leaves_star]
      change T.leaves - 1 + (R.dOutputs (.twist o h)).length = T.leaves
      simp only [dOutputs, List.length_singleton]
      omega
    obtain ⟨g1, g2⟩ := twistFrom_typed h os (n + 1) _ w1
      (by rw [hl1]; simp only [List.length_cons] at hn; omega) t1
      (fun j hj => by
        rw [t2', show n + 1 + j = n + (j + 1) by omega]
        exact hd (j + 1) (by simpa using hj))
    exact ⟨g1, g2.trans t2'⟩

section Shape

variable {l u V r : List (Fin R.letters)} (s₁ : SlotWord l) (m : SlotWord []) (c : SlotWord u)
  (s₂ : SlotWord r) (h : R.Perms)

/-- **The shape of `growTree`**: well formed, with one leaf per position of the new slot word, of
its dimension. -/
theorem growTree_shape (ν : DNode R) {o : Option (Fin R.letters)} (hc : R.slotTypes c = [o])
    (hν : R.dOutputs ν = (R.slotTypes (canon V)).map some)
    (T : DTree (DNode R)) (hT : DTree.WF (R.distAlphabet laws) T)
    (hlv : T.leaves = (R.slotTypes ((s₁.append (m.append c)).append s₂)).length)
    (hdims : DTree.leafDims (R.distAlphabet laws) 1 T =
      (R.slotTypes ((s₁.append (m.append c)).append s₂)).map R.posDim) :
    DTree.WF (R.distAlphabet laws) (R.growTree laws s₁ m h ν T) ∧
      (R.growTree laws s₁ m h ν T).leaves =
        (R.slotTypes ((s₁.append (m.append (canon V))).append s₂)).length ∧
      DTree.leafDims (R.distAlphabet laws) 1 (R.growTree laws s₁ m h ν T) =
        (R.slotTypes ((s₁.append (m.append (canon V))).append s₂)).map R.posDim := by
  set A := R.distAlphabet laws
  set P := R.slotTypes (s₁.append m) with hP
  have hts : R.slotTypes ((s₁.append (m.append c)).append s₂) = P ++ o :: R.slotTypes s₂ := by
    simp [hP, R.slotTypes_append, hc]
  have hts' : R.slotTypes ((s₁.append (m.append (canon V))).append s₂) =
      P ++ R.slotTypes (canon V) ++ R.slotTypes s₂ := by
    simp [hP, R.slotTypes_append]
  have hp0 : P.length < T.leaves := by rw [hlv, hts]; simp
  set T₁ := DTree.subst P.length (DTree.star A ν) T with hT₁
  have w₁ : DTree.WF A T₁ := DTree.wf_subst A _ (R.wf_star laws ν) T hT
  have l₁ : T₁.leaves = (P ++ R.slotTypes (canon V) ++ R.slotTypes s₂).length := by
    rw [hT₁, DTree.leaves_subst _ _ T hp0, DTree.leaves_star, hlv, hts]
    change _ - 1 + (R.dOutputs ν).length = _
    rw [hν]
    simp
    omega
  have d₁ : DTree.leafDims A 1 T₁ = (P ++ R.slotTypes (canon V) ++ R.slotTypes s₂).map R.posDim := by
    rw [hT₁, DTree.leafDims_subst A _ _ 1 T hT hp0, hdims, hts, R.leafDims_star laws, hν]
    simp [List.drop_append, dEdgeDim, Function.comp_def]
  have hget : ∀ j (hj : j < P.length), (DTree.leafDims A 1 T₁).getD (0 + j) 0 = R.posDim P[j] := by
    intro j hj
    rw [d₁, List.append_assoc, List.map_append, Nat.zero_add,
      List.getD_append _ _ _ _ (by simpa using hj)]
    simp [List.getElem?_eq_getElem hj]
  obtain ⟨g1, g2, g3⟩ := R.twistFrom_shape laws h P 0 T₁ w₁ (by rw [l₁]; simp) hget
  refine ⟨g1, ?_, ?_⟩
  · change (R.twistFrom laws h 0 P T₁).leaves = _
    rw [g2, l₁, hts']
  · change DTree.leafDims A 1 (R.twistFrom laws h 0 P T₁) = _
    rw [g3, d₁, hts']


/-- **`growTree` keeps the tree typed**, with the leaf types of the new slot word. -/
theorem growTree_typed (ν : DNode R) {o : Option (Fin R.letters)} (hc : R.slotTypes c = [o])
    (hν : R.dOutputs ν = (R.slotTypes (canon V)).map some) (hin : R.dInput ν = some o)
    (T : DTree (DNode R)) (hT : DTree.WF (R.distAlphabet laws) T)
    (hlv : T.leaves = (R.slotTypes ((s₁.append (m.append c)).append s₂)).length)
    (hty : DTree.Typed (R.distAlphabet laws) none T)
    (htys : DTree.leafTypes (R.distAlphabet laws) none T =
      (R.slotTypes ((s₁.append (m.append c)).append s₂)).map some) :
    DTree.Typed (R.distAlphabet laws) none (R.growTree laws s₁ m h ν T) ∧
      DTree.leafTypes (R.distAlphabet laws) none (R.growTree laws s₁ m h ν T) =
        (R.slotTypes ((s₁.append (m.append (canon V))).append s₂)).map some := by
  set A := R.distAlphabet laws
  set P := R.slotTypes (s₁.append m) with hP
  have hts : R.slotTypes ((s₁.append (m.append c)).append s₂) = P ++ o :: R.slotTypes s₂ := by
    simp [hP, R.slotTypes_append, hc]
  have hts' : R.slotTypes ((s₁.append (m.append (canon V))).append s₂) =
      P ++ R.slotTypes (canon V) ++ R.slotTypes s₂ := by
    simp [hP, R.slotTypes_append]
  have hp0 : P.length < T.leaves := by rw [hlv, hts]; simp
  have hget : (DTree.leafTypes A none T).getD P.length none = R.dInput ν := by
    rw [htys, hts, hin]
    simp
  obtain ⟨t1, t2⟩ := R.subst_typed laws ν T hT hty P.length hp0 hget
  set T₁ := DTree.subst P.length (DTree.star A ν) T with hT₁
  have w₁ : DTree.WF A T₁ := DTree.wf_subst A _ (R.wf_star laws ν) T hT
  have t2' : DTree.leafTypes A none T₁ = (P ++ R.slotTypes (canon V) ++ R.slotTypes s₂).map some := by
    rw [t2, htys, hts, hν]
    simp [List.drop_append]
  have l₁ : P.length ≤ T₁.leaves := by
    rw [← DTree.length_leafTypes A none T₁ w₁, t2']
    simp
  obtain ⟨g1, g2⟩ := R.twistFrom_typed laws h P 0 T₁ w₁ (by simpa using l₁) t1
    (fun j hj => by
      rw [t2', Nat.zero_add, List.map_append, List.map_append, List.append_assoc,
        List.getD_append _ _ _ _ (by simpa using hj)]
      simp [List.getElem?_eq_getElem hj])
  refine ⟨g1, ?_⟩
  change DTree.leafTypes A none (R.twistFrom laws h 0 P T₁) = _
  rw [g2, t2', hts']

end Shape


/-! ## The letter position of an input -/

/-- The chain unit of a single letter is the basis vector. -/
theorem chainUnit_letter_nil (a : Fin R.letters) (p : R.Reg × Fin (R.letterDim a)) :
    R.chainUnit laws (.letter a .nil) (p, ()) = Pi.single (p.1, (p.2, ())) 1 := by
  rw [R.chainUnit_letter laws, R.chainUnit_nil laws]
  have hu : (fun q : R.Reg × WordIdx R.letterDim [] => R.unit q.1) =
      fun q => R.unit q.1 * if q.2 = () then 1 else 0 := by
    funext q
    simp
  rw [hu, R.catMat_mulVec_unit laws]
  funext ⟨r, y, u⟩
  by_cases hr : r = p.1 <;> by_cases hy : y = p.2 <;> simp [Prod.ext_iff, hr, hy]

/-- The grow column at a letter is `X` applied to the chain unit. -/
theorem growColumn_letter {W : Type} [Fintype W] (a : Fin R.letters)
    (X : Matrix (R.Reg × W) (R.Reg × WordIdx R.letterDim [a]) L.K)
    (dc : R.SIdx (SlotWord.letter a (SlotWord.nil (n := R.letters)))) :
    R.growColumn [a] X ((R.encS (.letter a .nil) dc).headD 0) =
      X *ᵥ R.chainUnit laws (.letter a .nil) dc := by
  obtain ⟨p, u⟩ := dc
  funext q
  rw [R.chainUnit_letter_nil laws]
  have hr : (X *ᵥ Pi.single (p.1, (p.2, ())) 1) q = X q (p.1, (p.2, ())) := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hr]
  simp only [growColumn, encS, List.headD_cons, R.letterCode_div, R.letterCode_mod]
  simp [wordOfCodes, p.2.isLt, R.regAt_val]

/-- **The tree after a coupon or a reader at the `n`-th letter**: the leaf at that letter is
replaced by the node, the leaves before it are twisted by `α_h`, and the position types are
updated. -/
def growAt (acc : DTree (DNode R) × List (Option (Fin R.letters))) (n : ℕ) (h : R.Perms)
    (ν : DNode R) (V : List (Fin R.letters)) : DTree (DNode R) × List (Option (Fin R.letters)) :=
  (R.twistFrom laws h 0 (acc.2.take (letterPos n acc.2))
      (DTree.subst (letterPos n acc.2) (DTree.star (R.distAlphabet laws) ν) acc.1),
    acc.2.take (letterPos n acc.2) ++ R.slotTypes (canon V) ++ acc.2.drop (letterPos n acc.2 + 1))

/-- Growing a canonical word splits the slot word at the growth point. -/
theorem growAt_split {l r u V : List (Fin R.letters)} (s₁ : SlotWord l) (c : SlotWord u)
    (s₂ : SlotWord r) {a : Fin R.letters} (hc : R.slotTypes c = [some a]) (h : R.Perms) (ν : DNode R)
    (T : DTree (DNode R)) :
    R.growAt laws (T, R.slotTypes ((s₁.append (SlotWord.nil.append c)).append s₂)) l.length h ν V =
      (R.growTree laws s₁ .nil h ν T,
        R.slotTypes ((s₁.append (SlotWord.nil.append (canon V))).append s₂)) := by
  have hts : R.slotTypes ((s₁.append (SlotWord.nil.append c)).append s₂) =
      R.slotTypes s₁ ++ some a :: R.slotTypes s₂ := by
    simp [R.slotTypes_append, hc, slotTypes]
  have hp : letterPos l.length (R.slotTypes ((s₁.append (SlotWord.nil.append c)).append s₂)) =
      (R.slotTypes s₁).length := by
    rw [hts, ← Nat.add_zero l.length, R.letterPos_slotTypes]
    simp [letterPos]
  have hnil : R.slotTypes (s₁.append (SlotWord.nil (n := R.letters))) = R.slotTypes s₁ := by
    simp [R.slotTypes_append, slotTypes]
  simp only [growAt, hp, growTree, hnil]
  rw [hts]
  simp [R.slotTypes_append, slotTypes]

/-- **A tree with its position types represents a map from the empty word**: column by column,
`M(e_τ) = Σ_d T(d) K_s(e_d)(τ)` over a slot word `s` with the given position types, or `M = 0`. -/
def TreeRep {w : List (Fin R.letters)} (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    Option (DTree (DNode R) × List (Option (Fin R.letters))) → Prop
  | none => M = 0
  | some (T, ts) => ∃ s : SlotWord w, ts = R.slotTypes s ∧ DTree.WF (R.distAlphabet laws) T ∧
      T.leaves = ts.length ∧ DTree.leafDims (R.distAlphabet laws) 1 T = ts.map R.posDim ∧
      DTree.Typed (R.distAlphabet laws) none T ∧
      DTree.leafTypes (R.distAlphabet laws) none T = ts.map some ∧
      ∀ τ, (fun p => M p (τ, ())) =
        ∑ d, DTree.sem (R.distAlphabet laws) T 0 (R.encS s d) • R.chainCol laws s d τ

/-- The column of `B M` is `B` applied to the column of `M`. -/
theorem col_mul {w w' : List (Fin R.letters)}
    (B : Matrix (R.Reg × WordIdx R.letterDim w') (R.Reg × WordIdx R.letterDim w) L.K)
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (τ : R.Reg) :
    (fun p => (B * M) p (τ, ())) = B *ᵥ fun p => M p (τ, ()) := by
  funext p
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- **The coupon or reader step on representing trees.** -/
theorem rep_growAt {l r u V : List (Fin R.letters)} {a : Fin R.letters} (hu : [a] = u)
    (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K) (h : R.Perms)
    (hX : R.Twisted laws h X)
    (hXr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (wordPassage (R.refPassage laws) V) X)
    (ν : DNode R) (hν : R.dOutputs ν = (R.slotTypes (canon V)).map some)
    (hin : R.dInput ν = some (some a))
    (hcoef : ∀ e js, R.dCoeff laws ν e js = R.canonCoeff V (R.growColumn u X e) js)
    (M : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × Unit) L.K)
    (acc : DTree (DNode R) × List (Option (Fin R.letters))) (hrep : R.TreeRep laws M (some acc)) :
    R.TreeRep laws (R.growOp laws l r X * M) (some (R.growAt laws acc l.length h ν V)) := by
  subst hu
  obtain ⟨T, ts⟩ := acc
  obtain ⟨s, rfl, hT, hlv, hdims, hty, htys, hcol⟩ := hrep
  obtain ⟨s₁, s₂, rfl⟩ := SlotWord.exists_split a r l s
  rw [R.growAt_split laws s₁ (.letter a .nil) s₂ rfl h ν T]
  obtain ⟨g1, g2, g3⟩ := R.growTree_shape laws s₁ .nil (.letter a .nil) s₂ h ν rfl hν T hT hlv hdims
  obtain ⟨y1, y2⟩ := R.growTree_typed laws s₁ .nil (.letter a .nil) s₂ h ν rfl hν hin T hT hlv hty htys
  refine ⟨(s₁.append (SlotWord.nil.append (canon V))).append s₂, rfl, g1, g2, g3, y1, y2,
    fun τ => ?_⟩
  have hcoef' : ∀ (dc : R.SIdx (SlotWord.letter a (SlotWord.nil (n := R.letters))))
      (dV : R.SIdx (canon V)),
      R.dCoeff laws ν ((R.encS (.letter a .nil) dc).headD 0) (R.encS (canon V) dV) =
        R.canonVec (X *ᵥ R.chainUnit laws (.letter a .nil) dc) dV := by
    intro dc dV
    rw [hcoef]
    simp only [canonCoeff, R.decodeS_encS]
    rw [R.growColumn_letter laws]
  have hsum : ∀ f : ℕ → L.K, ∑ q ∈ Finset.range (R.posDim (some a)), f q =
      ∑ dc : R.SIdx (SlotWord.letter a (SlotWord.nil (n := R.letters))),
        f ((R.encS (.letter a .nil) dc).headD 0) := by
    intro f
    rw [R.sum_range_letter]
    erw [R.sum_SIdx_letter]
    refine Finset.sum_congr rfl fun p _ => ?_
    erw [R.sum_SIdx_nil]
    rfl
  rw [R.col_mul, hcol τ]
  exact (R.chainCol_growTree laws s₁ .nil (.letter a .nil) s₂ h X ν rfl hν hX hXr hcoef' hsum
    (fun _ => rfl) T hT hlv hdims τ).symm


/-! ## States and juxtaposition -/

/-- **A state represents itself** on the slot word of its output. -/
theorem rep_state {V : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim []) L.K)
    (hXr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [])
      (wordPassage (R.refPassage laws) V) X)
    (ν : DNode R) (hν : R.dOutputs ν = (R.slotTypes (canon V)).map some) (hin : R.dInput ν = none)
    (hcoef : ∀ e js, R.dCoeff laws ν e js = R.canonCoeff V (R.stateColumn [] X) js) :
    R.TreeRep laws X (some (DTree.star (R.distAlphabet laws) ν, R.slotTypes (canon V))) := by
  refine ⟨canon V, rfl, R.wf_star laws ν, ?_, ?_, hin ▸ R.typed_star laws ν,
    by rw [R.leafTypes_star laws, hν], fun τ => ?_⟩
  · rw [DTree.leaves_star]
    change (R.dOutputs ν).length = _
    rw [hν, List.length_map]
  · rw [R.leafDims_star laws, hν]
    simp [Function.comp_def, dEdgeDim]
  have hsem : ∀ d, DTree.sem (R.distAlphabet laws) (DTree.star (R.distAlphabet laws) ν) 0
      (R.encS (canon V) d) = R.canonVec (R.stateColumn [] X) d := by
    intro d
    rw [R.sem_star_encS laws ν (canon V) hν, hcoef]
    simp only [canonCoeff, R.decodeS_encS]
  simp only [hsem, R.chainCol_rightAct laws (canon V) _ τ, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum,
    R.sum_canonVec laws]
  -- the right action of `e_τ` on the value at the unit is the column `τ`
  have hθ : R.stateColumn [] X = X *ᵥ fun q => R.unit q.1 := by
    funext q
    simp only [stateColumn, wordOfCodes, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_unique]
  rw [hθ, Matrix.mulVec_mulVec, ← hXr, ← Matrix.mulVec_mulVec]
  have hu : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) []) (Pi.single τ 1) *ᵥ
      (fun q : R.Reg × WordIdx R.letterDim [] => R.unit q.1) = Pi.single (τ, ()) 1 := by
    funext ⟨i, u⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique]
    simp only [wordPassage]
    simp only [R.passRightAct_trivial laws]
    simp only [rightMulR, regAlgebra, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    convert laws.unit_mul i τ using 1
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp
  rw [hu]
  funext p
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The semantics of a pair of trees is the product of the semantics. -/
theorem sem_pair (T T' : DTree (DNode R)) (ls ls' : List ℕ) (h : ls.length = T.leaves)
    (h' : ls'.length = T'.leaves) :
    DTree.sem (R.distAlphabet laws) (.node .pair [T, T']) 0 (ls ++ ls') =
      DTree.sem (R.distAlphabet laws) T 0 ls * DTree.sem (R.distAlphabet laws) T' 0 ls' := by
  simp only [DTree.sem]
  change ∑ j ∈ Finset.range 1, _ = _
  simp only [Finset.sum_range_one, List.take_left' h, List.drop_left' h, List.nil_append]
  change _ * ∑ j ∈ Finset.range 1, _ = _
  simp only [Finset.sum_range_one, List.take_of_length_le (le_of_eq h'),
    List.drop_of_length_le (le_of_eq h'), DTree.semL, ite_true]
  change _ * (_ * (if [0, 0] = [0, 0] then 1 else 0)) = _
  simp

/-- The column of a tensor product is the product of the columns. -/
theorem tensor_col {w w' : List (Fin R.letters)}
    (Ms : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K)
    (Ms' : Matrix (R.Reg × WordIdx R.letterDim w') (R.Reg × WordIdx R.letterDim []) L.K)
    (r : R.Reg) (x : WordIdx R.letterDim (w ++ w')) (τ : R.Reg) :
    (R.extendRight Ms (WordIdx R.letterDim w') *
        R.loopMap (wordPassage (R.refPassage laws) []) Ms').submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim w w'))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim [] [])) (r, x) (τ, ()) =
      ∑ b, Ms (r, (appendEquiv R.letterDim w w' x).1) (b, ()) *
        Ms' (b, (appendEquiv R.letterDim w w' x).2) (τ, ()) := by
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    id, Matrix.mul_apply, Fintype.sum_prod_type, R.loopMap_apply,
    extendRight, Matrix.of_apply, wordPassage, RefPassage.trivial, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (appendEquiv R.letterDim w w' x).2]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- **Juxtaposition on representing trees**: the pair node. -/
theorem rep_pair {w w' : List (Fin R.letters)}
    (Ms : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K)
    (Ms' : Matrix (R.Reg × WordIdx R.letterDim w') (R.Reg × WordIdx R.letterDim []) L.K)
    (A A' : DTree (DNode R) × List (Option (Fin R.letters)))
    (hA : R.TreeRep laws Ms (some A)) (hA' : R.TreeRep laws Ms' (some A')) :
    R.TreeRep laws ((R.extendRight Ms (WordIdx R.letterDim w') *
        R.loopMap (wordPassage (R.refPassage laws) []) Ms').submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim w w'))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim [] [])))
      (some (.node .pair [A.1, A'.1], A.2 ++ A'.2)) := by
  obtain ⟨T, ts⟩ := A
  obtain ⟨T', ts'⟩ := A'
  obtain ⟨s, rfl, hT, hlv, hdims, hty, htys, hcol⟩ := hA
  obtain ⟨s', rfl, hT', hlv', hdims', hty', htys', hcol'⟩ := hA'
  refine ⟨s.append s', (R.slotTypes_append s s').symm, ⟨rfl, hT, hT', trivial⟩, ?_, ?_,
    ⟨rfl, hty, hty', trivial⟩, ?_, fun τ => ?_⟩
  · change T.leaves + (T'.leaves + 0) = _
    simp [hlv, hlv']
  · change DTree.leafDims (R.distAlphabet laws) 1 T ++
      (DTree.leafDims (R.distAlphabet laws) 1 T' ++ []) = _
    simp [hdims, hdims']
  · change DTree.leafTypes (R.distAlphabet laws) none T ++
      (DTree.leafTypes (R.distAlphabet laws) none T' ++ []) = _
    simp [htys, htys']
  funext ⟨r, x⟩
  rw [R.tensor_col laws]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [R.sum_sAppend (M := L.K) s s']
  have hc : ∀ σ, Ms (r, (appendEquiv R.letterDim w w' x).1) (σ, ()) =
      ∑ d, DTree.sem (R.distAlphabet laws) T 0 (R.encS s d) *
        R.chainCol laws s d σ (r, (appendEquiv R.letterDim w w' x).1) := by
    intro σ
    have := congrFun (hcol σ) (r, (appendEquiv R.letterDim w w' x).1)
    simpa [Finset.sum_apply] using this
  have hc' : ∀ σ, Ms' (σ, (appendEquiv R.letterDim w w' x).2) (τ, ()) =
      ∑ d, DTree.sem (R.distAlphabet laws) T' 0 (R.encS s' d) *
        R.chainCol laws s' d τ (σ, (appendEquiv R.letterDim w w' x).2) := by
    intro σ
    have := congrFun (hcol' τ) (σ, (appendEquiv R.letterDim w w' x).2)
    simpa [Finset.sum_apply] using this
  simp only [hc, hc', R.encS_append, Equiv.apply_symm_apply]
  have hp : ∀ d₁ d₂, DTree.sem (R.distAlphabet laws) (.node .pair [T, T']) 0
      (R.encS s d₁ ++ R.encS s' d₂) =
      DTree.sem (R.distAlphabet laws) T 0 (R.encS s d₁) *
        DTree.sem (R.distAlphabet laws) T' 0 (R.encS s' d₂) := fun d₁ d₂ =>
    R.sem_pair laws T T' _ _ (by rw [R.length_encS, hlv]) (by rw [R.length_encS, hlv'])
  simp only [hp, R.chainCol_append laws, Equiv.apply_symm_apply, R.catMat_mulVec_apply]
  simp only [← R.chainCol_rightAct laws, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun σ _ => ?_
  ring


/-! ## Rule 1 at a coupon or reader on one letter -/

/-- The right extension of zero is zero. -/
theorem extendRight_zero {Y V W : Type} [DecidableEq W] :
    R.extendRight (0 : Matrix (R.Reg × V) (R.Reg × Y) L.K) W = 0 := by
  ext p q
  simp [extendRight]

/-- The right extension of the identity is the identity. -/
theorem extendRight_one {Y W : Type} [DecidableEq Y] [DecidableEq W] :
    R.extendRight (1 : Matrix (R.Reg × Y) (R.Reg × Y) L.K) W = 1 := by
  ext ⟨r, y, w⟩ ⟨b, y', w'⟩
  simp only [extendRight, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : r = b <;> by_cases h2 : y = y' <;> by_cases h3 : w = w' <;> simp [h1, h2, h3]

/-- The loop map of zero is zero. -/
theorem loopMap_zero {Y W W' : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    [Fintype W'] [DecidableEq W'] (P : RefPassage R.Reg Y L.K) :
    R.loopMap P (0 : Matrix (R.Reg × W') (R.Reg × W) L.K) = 0 := by
  ext ⟨r, y', w'⟩ ⟨b, y, w⟩
  rw [R.loopMap_apply]
  simp

/-- The loop map of the identity is the identity. -/
theorem loopMap_one {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (P : RefPassage R.Reg Y L.K) :
    R.loopMap P (1 : Matrix (R.Reg × W) (R.Reg × W) L.K) = 1 := by
  ext ⟨r, y', w'⟩ ⟨b, y, w⟩
  rw [R.loopMap_apply]
  have h := congrFun (congrFun P.cinv_c (r, y')) (b, y)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] at h ⊢
  by_cases hw : w' = w
  · subst hw
    simp only [and_true, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [← h]
  · simp [hw]

/-- The grow operator of zero is zero. -/
theorem growOp_zero (l r : List (Fin R.letters)) {u V : List (Fin R.letters)} :
    R.growOp laws l r (0 : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K) =
      0 := by
  simp only [growOp, R.loopMap_zero]
  ext p q
  simp [extendRight]

/-- The label conditions of rule 1 at a coupon or reader on one letter: identities carry the
label `1`, and the tensor labels compose. -/
abbrev StepOk {l r u V : List (Fin R.letters)} (X : Expr R.signature u V)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r))) : Prop :=
  (1 : R.Perms) = ℓ.2.1.2.1 ∧ (1 : R.Perms) = ℓ.2.2 ∧
    ℓ.2.1.2.1 * R.topLabel X ℓ.2.1.2.2 = ℓ.2.1.1 ∧ ℓ.2.1.1 * ℓ.2.2 = ℓ.1

/-- **Rule 1 at a map on one position**: the term is `growOp` of the map, or zero. -/
theorem termX_step {l r u V : List (Fin R.letters)} (X : Expr R.signature u V)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r))) :
    R.termX laws (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ℓ =
      if R.StepOk X ℓ then R.growOp laws l r (R.termX laws X ℓ.2.1.2.2) else 0 := by
  rw [R.atUnit_term_tensor laws, R.atUnit_term_tensor laws (Expr.id l) X, R.atUnit_term_id laws,
    R.atUnit_term_id laws]
  change (if ℓ.2.1.1 * ℓ.2.2 = ℓ.1 then _ else 0) = _
  have e1 : R.topLabel (Expr.id l) ℓ.2.1.2.1 = ℓ.2.1.2.1 := rfl
  rw [e1]
  by_cases hok : R.StepOk X ℓ
  · obtain ⟨h1, h2, h3, h4⟩ := hok
    rw [ite_eq_left (show R.StepOk X ℓ from ⟨h1, h2, h3, h4⟩), ite_eq_left h4, ite_eq_left h3, ite_eq_left h1, ite_eq_left h2,
      R.extendRight_one, Matrix.one_mul, R.loopMap_one, Matrix.mul_one]
    rfl
  · rw [ite_eq_right hok]
    by_cases h4 : ℓ.2.1.1 * ℓ.2.2 = ℓ.1
    · rw [ite_eq_left h4]
      by_cases h3 : ℓ.2.1.2.1 * R.topLabel X ℓ.2.1.2.2 = ℓ.2.1.1
      · rw [ite_eq_left h3]
        by_cases h1 : (1 : R.Perms) = ℓ.2.1.2.1
        · by_cases h2 : (1 : R.Perms) = ℓ.2.2
          · exact absurd ⟨h1, h2, h3, h4⟩ hok
          · rw [ite_eq_right h2, R.loopMap_zero]
            simp
        · rw [ite_eq_right h1]
          simp [R.extendRight_zero]
      · rw [ite_eq_right h3]
        simp [R.extendRight_zero]
    · rw [ite_eq_right h4]


/-! ## The tree of a tree state -/

/-- **The index of the gap after the `n`-th letter** in a list of position types. -/
def afterLetter {α : Type} : ℕ → List (Option α) → ℕ
  | 0, _ => 0
  | n + 1, ts => letterPos n ts + 1

/-- **The tree after a coupon without input inserted in the gap after `n` letters**: the leaf at
the position of that gap is replaced by the node, the leaves before it are twisted by `α_h`, and
the position types are updated. -/
def insertAt (acc : DTree (DNode R) × List (Option (Fin R.letters))) (n : ℕ) (h : R.Perms)
    (ν : DNode R) (V : List (Fin R.letters)) : DTree (DNode R) × List (Option (Fin R.letters)) :=
  (R.twistFrom laws h 0 (acc.2.take (afterLetter n acc.2))
      (DTree.subst (afterLetter n acc.2) (DTree.star (R.distAlphabet laws) ν) acc.1),
    acc.2.take (afterLetter n acc.2) ++ R.slotTypes (canon V) ++ acc.2.drop (afterLetter n acc.2 + 1))

/-- **The tree after one step** (a coupon or a reader on one letter, or a coupon without input
inserted in a gap), or `none` when rule 1 makes
the step vanish. -/
def stepTree (acc : DTree (DNode R) × List (Option (Fin R.letters))) :
    ∀ {v w : List (Fin R.letters)} (B : Expr R.signature v w),
      Expr.Labels R.Perms R.readerCount B → Option (DTree (DNode R) × List (Option (Fin R.letters)))
  | _, _, .tensor (.tensor (.id l) (.coupon k)) (.id _), ℓ =>
      if R.signature.input k = [] then
        if R.StepOk (Expr.coupon k) ℓ then
          some (R.insertAt laws acc l.length ℓ.2.1.2.2 (.insert k ℓ.2.1.2.2) (R.signature.output k))
        else none
      else
        if R.StepOk (Expr.coupon k) ℓ then
          some (R.growAt laws acc l.length ℓ.2.1.2.2 (.grow k ℓ.2.1.2.2) (R.signature.output k))
        else none
  | _, _, .tensor (.tensor (.id l) (.read a)) (.id _), ℓ =>
      if R.StepOk (Expr.read a) ℓ ∧ (1 : R.Perms) = ℓ.2.1.2.2.1 then
        some (R.growAt laws acc l.length 1 (.read a ℓ.2.1.2.2.2) [a])
      else none
  | _, _, _, _ => none

/-- **The distributed tree of an expression at labels**, with the types of its leaf positions, or
`none` when rule 1 makes the term vanish: a state is a node with one leaf per position of the
canonical slot word of its output, juxtaposition is a pair node, and a step grows the tree. -/
def treeOf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount e → Option (DTree (DNode R) × List (Option (Fin R.letters)))
  | _, _, .coupon k, g =>
      some (DTree.star (R.distAlphabet laws) (.state k g), R.slotTypes (canon (R.signature.output k)))
  | _, _, .tensor s s', ℓ =>
      if R.topLabel s ℓ.2.1 * R.topLabel s' ℓ.2.2 = ℓ.1 then
        match treeOf s ℓ.2.1, treeOf s' ℓ.2.2 with
        | some A, some A' => some (.node .pair [A.1, A'.1], A.2 ++ A'.2)
        | _, _ => none
      else none
  | _, _, .comp s B, ℓ =>
      if R.topLabel B ℓ.2.2 * R.topLabel s ℓ.2.1 = ℓ.1 then
        (treeOf s ℓ.2.1).bind fun A => R.stepTree laws A B ℓ.2.2
      else none
  | _, _, _, _ => none

/-- Casting a state keeps its tree and the state column of its term. -/
theorem treeOf_state_cast {u v : List (Fin R.letters)} (h : u = []) (e : Expr R.signature u v)
    (ℓ' : Expr.Labels R.Perms R.readerCount (h ▸ e)) :
    ∃ ℓ : Expr.Labels R.Perms R.readerCount e, R.treeOf laws (h ▸ e) ℓ' = R.treeOf laws e ℓ ∧
      R.stateColumn [] (R.termX laws (h ▸ e) ℓ') = R.stateColumn u (R.termX laws e ℓ) := by
  subst h
  exact ⟨ℓ', rfl, rfl⟩

/-- A tree representation by no tree means the matrix is zero. -/
theorem treeRep_none {w : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    R.TreeRep laws M none ↔ M = 0 := Iff.rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
