module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeNormFamily
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelFamily

/-!
# The kernels of the tree steps lie in the family

Lemma 15.23 (the kernel `tr_Y(M_z M_(z'))` drawn as two trees in disjoint discs, one
reflected), Lemma 15.19, Lemmas 12.7 and 12.8.

Before the `j`-th step of the tree of `m ; c` the kernel of the passed states at two labellings is `Tr(L_h) ζ(z)` for
the root term of the identity layer around the window of the step at the values of the two partial trees
(`rootK0at_eq`, from `sum_trace_layer_eq` through the word of the partial tree). Expanding the adjoints over their inner
labels, it is the reading of the root values of the labelled kernel map on the doubled partial tree taken twice
(`sum_readRoot_layerKernZ`), whose masked records lie in the family (`kernF_mem`). The kernel diagram reads the first
doubled partial tree on the first half of the legs and the second on the second half, each as the doubled partial tree
of the norms with the comp label in the place of the identity (`treeKernSrc`, `treeKernAli`, `treeKernCond_iff`); the
sum over its labels read on the two halves splits over the two halves (`sum_halfCond_two`, `sum_treeKernD_eq`), so the
kernel is a doubled record on the two halves, a member of the family with zero adjoined (`kernels_treeK0Loc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped ComplexOrder

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-! ### The kernel of the passed states before a step -/

section Formula

variable (laws : R.Laws)

/-- **The identity layer around the window of a step**, on the word of the partial tree. -/
def treeLayer {w : List (Fin R.letters)} (l x r : List (Fin R.letters)) (hw : w = (l ++ x) ++ r) :
    Expr R.signature w ((l ++ x) ++ r) :=
  cast (congrArg (fun w' => Expr R.signature w' ((l ++ x) ++ r)) hw.symm)
    (Expr.tensor (Expr.tensor (Expr.id l) (Expr.id x)) (Expr.id r))

/-- **The kernel of the passed states of two values on the word of a partial tree** is `Tr(L_h) ζ(z)` for the root
term of the identity layer around the window. -/
theorem sum_trace_passed_cast (hs : R.Snake) (hb : R.StandardBends) (hRS : R.RootScalarAt laws)
    (hself : R.star R.root = R.root) {w : List (Fin R.letters)} (l x r : List (Fin R.letters))
    (hw : w = (l ++ x) ++ r) {X X' : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K}
    (hX : TermR laws X) (hX' : TermR laws X') :
    ∑ s, ∑ s', (reducedOperator (R.passedState laws l x r (R.castState hw (X *ᵥ R.rootStart s))) *
        reducedOperator (R.passedState laws l x r (R.castState hw (X' *ᵥ R.rootStart s')))).trace =
      L.complexEmbedding (R.rootMat.trace * ∑ i, R.reading i *
        R.gramValue (R.layerKernW laws (R.treeLayer l x r hw) X X').2 i) := by
  subst hw
  exact sum_trace_layer_eq laws hs hb hRS hself l x r hX hX'

variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])

/-- **The kernel of the passed states before a step** is `Tr(L_h) ζ(z)` for the root term of the identity layer around
the window at the values of the partial tree at the two labellings. -/
theorem rootK0at_eq (hs : R.Snake) (hb : R.StandardBends) (hRS : R.RootScalarAt laws)
    (hself : R.star R.root = R.root) (hm : Bend.IsFlatTreeState m) {j : ℕ} (hj : j ≤ R.treeStepCount m)
    (lab lab' : Expr.Labels R.Perms R.readerCount (R.rootPart m c j).P) :
    R.rootK0at m c laws j lab lab' = L.complexEmbedding (R.rootMat.trace * ∑ i, R.reading i *
      R.gramValue (R.layerKernW laws (R.treeLayer (R.rootMove m c j).l (R.rootMove m c j).x (R.rootMove m c j).r
        (R.root_window m c laws hm hj)) (R.termX laws (R.rootPart m c j).P lab)
          (R.termX laws (R.rootPart m c j).P lab')).2 i) := by
  have hw := R.root_window m c laws hm hj
  simp only [rootK0at, rootPassed, dite_eq_left hw]
  exact R.sum_trace_passed_cast laws hs hb hRS hself _ _ _ hw (TermR.term _ lab) (TermR.term _ lab')

end Formula

/-! ### One doubled partial tree read on a tuple of legs -/

section Half

variable {laws : R.Laws} {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (CL : RecordCodeLegs R laws q) (A : R.TermAdjoints laws) (S : AdjSources A code hr)
variable {w : List (Fin R.letters)} {m : Expr R.signature [] w} {c : Expr R.signature w []}

/-- **The conditions on one doubled partial tree read on a tuple of legs**: those of the doubled partial tree after
the identity, the identity carrying the comp label. -/
def TreeHalfCond {j : ℕ} (hG : A.Good (R.treePart m j).P) (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q)
    (ℓN : Expr.Labels R.Perms R.readerCount (R.treeNormN A m j hG)) : Prop :=
  (∀ i p b, R.treeNormSrc A S m c j hG i = some (p, b) → CL.termBlocks code (Expr.comp m c) p
      (R.maskCode code b (Expr.codeTuple code hr (R.treeNormD A m j hG) ((1 : R.Perms), ℓN.1, ℓN) i)) =
        some (blocksOf (CL.termWidth (Expr.comp m c)) t p)) ∧
    (∀ i r b, R.treeNormAli A S m j hG i = some (r, b) →
      Expr.codeTuple code hr (R.treeNormD A m j hG) ((1 : R.Perms), ℓN.1, ℓN) i =
        R.maskCode code b (Expr.codeTuple code hr (R.treeNormD A m j hG) ((1 : R.Perms), ℓN.1, ℓN) r))

open Classical in
/-- **A sum over one doubled partial tree read on a tuple of legs**, at comp label `1`, of a function vanishing where
the value of the partial tree vanishes, is the sum at the labels read before the step and the adjoint labels; zero
when the labels are not read. -/
theorem sum_halfCond_eq {M : Type} [AddCommMonoid M] (hm : Bend.IsFlatTreeState m) {j : ℕ}
    (hj : j ≤ R.treeStepCount m) (hG : A.Good (R.treePart m j).P)
    (hn : Nonempty (Expr.Labels R.Perms R.readerCount (Expr.comp m c)))
    (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q)
    (G : Expr.Labels R.Perms R.readerCount (R.treeNormN A m j hG) → M)
    (hG0 : ∀ ℓN, R.termX laws (R.treePart m j).P ℓN.2.1 = 0 → G ℓN = 0) :
    (∑ ℓN, if R.TreeHalfCond code hr CL A S hG t ℓN then (if ℓN.1 = 1 then G ℓN else 0) else 0) =
      match (R.rootData code hr CL m c).labels j t with
      | some ℓ => ∑ x, G ((1 : R.Perms), (R.treePart m j).lab ℓ.2.1,
          adjLabels A _ hG ((R.treePart m j).lab ℓ.2.1) x)
      | none => 0 := by
  have key : ∀ ℓN, R.TreeHalfCond code hr CL A S hG t ℓN → ℓN.1 = 1 → G ℓN ≠ 0 →
      ∃ ℓ, (R.rootData code hr CL m c).labels j t = some ℓ ∧
        ∃ x, ℓN = ((1 : R.Perms), (R.treePart m j).lab ℓ.2.1, adjLabels A _ hG ((R.treePart m j).lab ℓ.2.1) x) := by
    rintro ⟨gc, a, bb⟩ ⟨hC1, hC2⟩ hgc hne
    dsimp only at hgc hC1 hC2
    subst hgc
    have hX : R.termX laws (R.treePart m j).P a ≠ 0 := fun h0 => hne (hG0 _ h0)
    obtain ⟨ℓ, hℓ, rfl, x, rfl⟩ := R.treeNormCond_core code hr CL A S hm hj hG hn t 1 a bb hC1 hC2 hX
    exact ⟨ℓ, hℓ, x, rfl⟩
  have hF : ∀ ℓN, (if R.TreeHalfCond code hr CL A S hG t ℓN then (if ℓN.1 = 1 then G ℓN else 0) else 0) =
      if R.TreeHalfCond code hr CL A S hG t ℓN ∧ ℓN.1 = 1 then G ℓN else 0 := by
    intro ℓN
    by_cases h1 : R.TreeHalfCond code hr CL A S hG t ℓN <;> by_cases h2 : ℓN.1 = 1 <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun ℓN _ => hF ℓN]
  cases hℓ : (R.rootData code hr CL m c).labels j t with
  | none =>
    refine Finset.sum_eq_zero fun ℓN _ => ?_
    split_ifs with hc
    · by_contra hne
      obtain ⟨ℓ, hℓ', -⟩ := key ℓN hc.1 hc.2 hne
      rw [hℓ] at hℓ'
      cases hℓ'
    · rfl
  | some ℓ =>
    dsimp only
    rw [← Finset.sum_filter]
    have hsub : Finset.univ.image (fun x => ((1 : R.Perms), (R.treePart m j).lab ℓ.2.1,
        adjLabels A _ hG ((R.treePart m j).lab ℓ.2.1) x)) ⊆
        Finset.univ.filter fun ℓN => R.TreeHalfCond code hr CL A S hG t ℓN ∧ ℓN.1 = 1 := by
      intro ℓN hN
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hN
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.treeNormCond_image code hr CL A S hm hj hG t hℓ 1 x, rfl⟩
    rw [← Finset.sum_subset hsub fun ℓN hN hnot => by
      by_contra hne
      obtain ⟨ℓ', hℓ', x, hx⟩ := key ℓN (Finset.mem_filter.mp hN).2.1 (Finset.mem_filter.mp hN).2.2 hne
      rw [hℓ] at hℓ'
      obtain rfl := Option.some.inj hℓ'
      exact hnot (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx.symm⟩)]
    rw [Finset.sum_image fun x _ y _ hxy => adjLabels_injective S _ hG _ (congrArg (fun z => z.2.2) hxy)]

end Half

/-! ### The kernel diagram read on two halves of the legs -/

section KernSrc

variable {laws : R.Laws} {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
  (A : R.TermAdjoints laws) (S : AdjSources A code hr)
variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])

/-- **The kernel diagram of a step**: the doubled partial tree taken twice. -/
abbrev treeKernD (j : ℕ) (hG : A.Good (R.treePart m j).P) : Expr R.signature [] [] :=
  Expr.comp (R.treeNormN A m j hG) (R.treeNormN A m j hG)

/-- The coordinate in the doubled partial tree of a position of the doubled partial tree after the identity, the
identity at the comp label. -/
def normCoord (k : ℕ) : ℕ := if k = 1 then 0 else k - 2

/-- The positions of `m ; c` copied by the kernel diagram: the first doubled partial tree on the first half of the
legs, the second on the second half, each copying as the doubled partial tree after the identity. -/
def treeKernSrcN (j : ℕ) (hG : A.Good (R.treePart m j).P) (i : ℕ) : Option ((Bool × ℕ) × Bool) :=
  if i = 0 then none
  else if i - 1 < Expr.arity (R.treeNormN A m j hG) then
    (R.treeNormSrcN A S m j hG (2 + (i - 1))).map fun pb => ((false, pb.1), pb.2)
  else (R.treeNormSrcN A S m j hG (2 + (i - 1 - Expr.arity (R.treeNormN A m j hG)))).map fun pb => ((true, pb.1), pb.2)

/-- The identified positions of the kernel diagram: those of the doubled partial tree after the identity in each half,
the identity read at the comp label of the half. -/
def treeKernAliN (j : ℕ) (hG : A.Good (R.treePart m j).P) (i : ℕ) : Option (ℕ × Bool) :=
  if i = 0 then none
  else if i - 1 < Expr.arity (R.treeNormN A m j hG) then
    if i - 1 = 0 then none
    else (R.treeNormAliN A S m j hG (2 + (i - 1))).map fun rb => (1 + normCoord rb.1, rb.2)
  else
    if i - 1 - Expr.arity (R.treeNormN A m j hG) = 0 then none
    else (R.treeNormAliN A S m j hG (2 + (i - 1 - Expr.arity (R.treeNormN A m j hG)))).map fun rb =>
      (1 + Expr.arity (R.treeNormN A m j hG) + normCoord rb.1, rb.2)

/-- The positions of `m ; c` copied by the kernel diagram, with their halves. -/
def treeKernSrc (j : ℕ) (hG : A.Good (R.treePart m j).P) (i : Fin (Expr.arity (R.treeKernD A m j hG))) :
    Option ((Bool × Fin (Expr.arity (Expr.comp m c))) × Bool) :=
  (R.treeKernSrcN A S m j hG i.val).bind fun hpb =>
    if h : hpb.1.2 < Expr.arity (Expr.comp m c) then some ((hpb.1.1, ⟨hpb.1.2, h⟩), hpb.2) else none

/-- The identified positions of the kernel diagram. -/
def treeKernAli (j : ℕ) (hG : A.Good (R.treePart m j).P) (i : Fin (Expr.arity (R.treeKernD A m j hG))) :
    Option (Fin (Expr.arity (R.treeKernD A m j hG)) × Bool) :=
  (R.treeKernAliN A S m j hG i.val).bind fun rb =>
    if h : rb.1 < Expr.arity (R.treeKernD A m j hG) then some (⟨rb.1, h⟩, rb.2) else none

variable {m c} {j : ℕ} {hG : A.Good (R.treePart m j).P}

/-- A defined kernel source is the numeric kernel source. -/
theorem treeKernSrc_eq_some {i : Fin (Expr.arity (R.treeKernD A m j hG))} {hb : Bool}
    {p : Fin (Expr.arity (Expr.comp m c))} {b : Bool} :
    R.treeKernSrc A S m c j hG i = some ((hb, p), b) ↔ R.treeKernSrcN A S m j hG i.val = some ((hb, p.val), b) := by
  unfold treeKernSrc
  constructor
  · intro h
    cases hs : R.treeKernSrcN A S m j hG i.val with
    | none => rw [hs] at h; cases h
    | some hpb =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      split_ifs at h with hlt
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Option.some.inj h) |>.imp (fun h => Prod.mk.inj h) id
      rfl
  · intro h
    rw [h]
    simp [p.isLt]

/-- A defined kernel alias is the numeric kernel alias. -/
theorem treeKernAli_eq_some {i r : Fin (Expr.arity (R.treeKernD A m j hG))} {b : Bool} :
    R.treeKernAli A S m j hG i = some (r, b) ↔ R.treeKernAliN A S m j hG i.val = some (r.val, b) := by
  unfold treeKernAli
  constructor
  · intro h
    cases hs : R.treeKernAliN A S m j hG i.val with
    | none => rw [hs] at h; cases h
    | some rb =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      split_ifs at h with hlt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rfl
  · intro h
    rw [h]
    simp [r.isLt]

omit S in
/-- The arity of the kernel diagram is one plus twice the arity of the normal diagram. -/
theorem arity_treeKernD :
    Expr.arity (R.treeKernD A m j hG) = 1 + Expr.arity (R.treeNormN A m j hG) + Expr.arity (R.treeNormN A m j hG) :=
  rfl

omit S in
/-- The arity of the norm diagram is two plus the arity of the normal diagram. -/
theorem arity_treeNormD : Expr.arity (R.treeNormD A m j hG) = 2 + Expr.arity (R.treeNormN A m j hG) := by
  simp only [Expr.arity]

/-- The positions of the kernel diagram: the top comp label, the first half, the second half. -/
theorem treeKernD_cases (i : Fin (Expr.arity (R.treeKernD A m j hG))) :
    i.val = 0 ∨ (∃ n, i.val = 1 + n ∧ n < Expr.arity (R.treeNormN A m j hG)) ∨
      ∃ n, i.val = 1 + Expr.arity (R.treeNormN A m j hG) + n ∧ n < Expr.arity (R.treeNormN A m j hG) := by
  have hi : i.val < 1 + Expr.arity (R.treeNormN A m j hG) + Expr.arity (R.treeNormN A m j hG) := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h0 | h0
  · exact Or.inl h0
  by_cases hp : i.val - 1 < Expr.arity (R.treeNormN A m j hG)
  · exact Or.inr (Or.inl ⟨i.val - 1, by omega, hp⟩)
  · exact Or.inr (Or.inr ⟨i.val - 1 - Expr.arity (R.treeNormN A m j hG), by omega, by omega⟩)

/-- The numeric kernel source on the left half is the norm source on the false side. -/
theorem treeKernSrcN_left {n : ℕ} (hn : n < Expr.arity (R.treeNormN A m j hG)) :
    R.treeKernSrcN A S m j hG (1 + n) = (R.treeNormSrcN A S m j hG (2 + n)).map fun pb => ((false, pb.1), pb.2) := by
  simp [treeKernSrcN, hn]

/-- The numeric kernel source on the right half is the norm source on the true side. -/
theorem treeKernSrcN_right {n : ℕ} :
    R.treeKernSrcN A S m j hG (1 + Expr.arity (R.treeNormN A m j hG) + n) =
      (R.treeNormSrcN A S m j hG (2 + n)).map fun pb => ((true, pb.1), pb.2) := by
  simp only [treeKernSrcN, show 1 + Expr.arity (R.treeNormN A m j hG) + n ≠ 0 by omega, ↓reduceIte,
    show ¬ 1 + Expr.arity (R.treeNormN A m j hG) + n - 1 < Expr.arity (R.treeNormN A m j hG) by omega,
    show 1 + Expr.arity (R.treeNormN A m j hG) + n - 1 - Expr.arity (R.treeNormN A m j hG) = n by omega]

/-- The numeric kernel alias on the left half is the shifted norm alias. -/
theorem treeKernAliN_left {n : ℕ} (hn : n < Expr.arity (R.treeNormN A m j hG)) :
    R.treeKernAliN A S m j hG (1 + n) =
      if n = 0 then none else (R.treeNormAliN A S m j hG (2 + n)).map fun rb => (1 + normCoord rb.1, rb.2) := by
  simp [treeKernAliN, hn]

/-- The numeric kernel alias on the right half is the norm alias shifted past the left half. -/
theorem treeKernAliN_right {n : ℕ} :
    R.treeKernAliN A S m j hG (1 + Expr.arity (R.treeNormN A m j hG) + n) =
      if n = 0 then none else (R.treeNormAliN A S m j hG (2 + n)).map fun rb =>
        (1 + Expr.arity (R.treeNormN A m j hG) + normCoord rb.1, rb.2) := by
  simp only [treeKernAliN, show 1 + Expr.arity (R.treeNormN A m j hG) + n ≠ 0 by omega, ↓reduceIte,
    show ¬ 1 + Expr.arity (R.treeNormN A m j hG) + n - 1 < Expr.arity (R.treeNormN A m j hG) by omega,
    show 1 + Expr.arity (R.treeNormN A m j hG) + n - 1 - Expr.arity (R.treeNormN A m j hG) = n by omega]

/-- The targets of the identified positions of the doubled partial tree after the identity are the identity or
positions of the partial tree. -/
theorem treeNormAliN_target {k r : ℕ} {b : Bool} (h : R.treeNormAliN A S m j hG k = some (r, b)) :
    r = 1 ∨ 3 ≤ r := by
  unfold treeNormAliN at h
  split_ifs at h with h2 h3 hP
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact Or.inl rfl
  · split at h
    · split_ifs at h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact Or.inr (by omega)
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact Or.inl rfl
    · cases h

variable (code hr) in
omit S in
/-- The code tuple of the kernel diagram on the left half is that of the left normal labels. -/
theorem codeTuple_treeKernD_left (ℓK : Expr.Labels R.Perms R.readerCount (R.treeKernD A m j hG))
    (i : Fin (Expr.arity (R.treeKernD A m j hG))) {n : ℕ} (h : i.val = 1 + n)
    (hn : n < Expr.arity (R.treeNormN A m j hG)) :
    Expr.codeTuple code hr (R.treeKernD A m j hG) ℓK i =
      (Expr.encode code hr (R.treeNormN A m j hG) ℓK.2.1).getD n (code 1) := by
  rw [← R.getD_encode_eq_codeTuple code hr]
  change (code ℓK.1 :: (Expr.encode code hr (R.treeNormN A m j hG) ℓK.2.1 ++
    Expr.encode code hr (R.treeNormN A m j hG) ℓK.2.2)).getD i.val (code 1) = _
  rw [h, getD_cons_append_left (by rw [Expr.length_encode]; exact hn)]

variable (code hr) in
omit S in
/-- The code tuple of the kernel diagram on the right half is that of the right normal labels. -/
theorem codeTuple_treeKernD_right (ℓK : Expr.Labels R.Perms R.readerCount (R.treeKernD A m j hG))
    (i : Fin (Expr.arity (R.treeKernD A m j hG))) {n : ℕ} (h : i.val = 1 + Expr.arity (R.treeNormN A m j hG) + n) :
    Expr.codeTuple code hr (R.treeKernD A m j hG) ℓK i =
      (Expr.encode code hr (R.treeNormN A m j hG) ℓK.2.2).getD n (code 1) := by
  rw [← R.getD_encode_eq_codeTuple code hr]
  change (code ℓK.1 :: (Expr.encode code hr (R.treeNormN A m j hG) ℓK.2.1 ++
    Expr.encode code hr (R.treeNormN A m j hG) ℓK.2.2)).getD i.val (code 1) = _
  rw [h, ← Expr.length_encode code hr (R.treeNormN A m j hG) ℓK.2.1, getD_cons_append_right]

variable (code hr) in
omit S in
/-- The codes of the doubled partial tree after the identity carrying the comp label are those of the doubled
partial tree. -/
theorem codeTuple_treeNormD_coord (ℓN : Expr.Labels R.Perms R.readerCount (R.treeNormN A m j hG))
    (i : Fin (Expr.arity (R.treeNormD A m j hG))) (h : 1 ≤ i.val) :
    Expr.codeTuple code hr (R.treeNormD A m j hG) ((1 : R.Perms), ℓN.1, ℓN) i =
      (Expr.encode code hr (R.treeNormN A m j hG) ℓN).getD (normCoord i.val) (code 1) := by
  rw [← R.getD_encode_eq_codeTuple code hr]
  change (code 1 :: code ℓN.1 :: (code ℓN.1 :: (Expr.encode code hr (R.treePart m j).P ℓN.2.1 ++
    Expr.encode code hr (adjExpr A (R.treePart m j).P hG) ℓN.2.2))).getD i.val (code 1) =
      (code ℓN.1 :: (Expr.encode code hr (R.treePart m j).P ℓN.2.1 ++
        Expr.encode code hr (adjExpr A (R.treePart m j).P hG) ℓN.2.2)).getD (normCoord i.val) (code 1)
  unfold normCoord
  by_cases h1 : i.val = 1
  · rw [h1]
    rfl
  · obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 + 1 := ⟨i.val - 2, by omega⟩
    rw [ite_eq_right h1, hk, show k + 1 + 1 - 2 = k by omega, List.getD_cons_succ, List.getD_cons_succ]

/-! ### Each half of the kernel diagram as the doubled partial tree after the identity -/

/-- The first position of a half of the kernel diagram on two doubled partial trees of arity `n`. -/
def kernOff (n : ℕ) (hb : Bool) : ℕ := cond hb (1 + n) 1

/-- The normal coordinate of `2 + n` is `n`. -/
theorem normCoord_two_add (n : ℕ) : normCoord (2 + n) = n := by
  unfold normCoord
  split_ifs <;> omega

omit S in
/-- The normal coordinate of a norm index is below the normal arity. -/
theorem normCoord_lt (k : Fin (Expr.arity (R.treeNormD A m j hG))) :
    normCoord k.val < Expr.arity (R.treeNormN A m j hG) := by
  have hlt := k.isLt
  have h2 := R.arity_treeNormD A (m := m) (j := j) (hG := hG)
  have hpos : 1 ≤ Expr.arity (R.treeNormN A m j hG) := by
    simp only [Expr.arity]
    omega
  unfold normCoord
  split_ifs <;> omega

omit S in
/-- Two plus the normal coordinate of a norm index past two is the index. -/
theorem fin_two_add_normCoord (k : Fin (Expr.arity (R.treeNormD A m j hG))) (hk : 3 ≤ k.val)
    (h : 2 + normCoord k.val < Expr.arity (R.treeNormD A m j hG)) :
    (⟨2 + normCoord k.val, h⟩ : Fin (Expr.arity (R.treeNormD A m j hG))) = k := by
  refine Fin.ext ?_
  show 2 + normCoord k.val = k.val
  unfold normCoord
  split_ifs <;> omega

/-- The numeric kernel source on either half is the norm source on that side. -/
theorem treeKernSrcN_half (hb : Bool) {n : ℕ} (hn : n < Expr.arity (R.treeNormN A m j hG)) :
    R.treeKernSrcN A S m j hG (kernOff (Expr.arity (R.treeNormN A m j hG)) hb + n) =
      (R.treeNormSrcN A S m j hG (2 + n)).map fun pb => ((hb, pb.1), pb.2) := by
  cases hb
  · exact R.treeKernSrcN_left A S hn
  · exact R.treeKernSrcN_right A S

/-- The numeric kernel alias on either half is the shifted norm alias. -/
theorem treeKernAliN_half (hb : Bool) {n : ℕ} (hn : n < Expr.arity (R.treeNormN A m j hG)) :
    R.treeKernAliN A S m j hG (kernOff (Expr.arity (R.treeNormN A m j hG)) hb + n) =
      if n = 0 then none else (R.treeNormAliN A S m j hG (2 + n)).map fun rb =>
        (kernOff (Expr.arity (R.treeNormN A m j hG)) hb + normCoord rb.1, rb.2) := by
  cases hb
  · exact R.treeKernAliN_left A S hn
  · exact R.treeKernAliN_right A S

omit S in
/-- The positions of the kernel diagram: the top comp label and the positions of the two halves. -/
theorem treeKernD_cases' (i : Fin (Expr.arity (R.treeKernD A m j hG))) :
    i.val = 0 ∨ ∃ hb n, i.val = kernOff (Expr.arity (R.treeNormN A m j hG)) hb + n ∧
      n < Expr.arity (R.treeNormN A m j hG) := by
  rcases R.treeKernD_cases A i with h | ⟨n, h, hn⟩ | ⟨n, h, hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨false, n, h, hn⟩
  · exact Or.inr ⟨true, n, h, hn⟩

/-- The numeric kernel source at zero is undefined. -/
theorem treeKernSrcN_zero : R.treeKernSrcN A S m j hG 0 = none := by
  simp [treeKernSrcN]

/-- The numeric kernel alias at zero is undefined. -/
theorem treeKernAliN_zero : R.treeKernAliN A S m j hG 0 = none := by
  simp [treeKernAliN]

/-- The bound of the targets of the identified positions of the doubled partial tree after the identity. -/
theorem treeNormAliN_lt {k r : ℕ} {b : Bool} (hk : k < Expr.arity (R.treeNormD A m j hG))
    (h : R.treeNormAliN A S m j hG k = some (r, b)) : r < Expr.arity (R.treeNormD A m j hG) := by
  have harD : Expr.arity (R.treeNormD A m j hG) =
      3 + Expr.arity (R.treePart m j).P + Expr.arity (adjExpr A (R.treePart m j).P hG) := by
    simp only [Expr.arity]
    omega
  rcases R.treeNormD_cases A ⟨k, hk⟩ with h3 | ⟨i'', hi, hi''⟩ | ⟨i', hi, hi'⟩
  · rw [R.treeNormAliN_lt3 A S (show k < 3 from h3)] at h
    split_ifs at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    omega
  · rw [show k = 3 + i'' from hi, R.treeNormAliN_P A S hi''] at h
    cases h
  · rw [show k = 3 + Expr.arity (R.treePart m j).P + i' from hi, R.treeNormAliN_adj A S] at h
    cases hs : adjSrcN S (R.treePart m j).P hG i' with
    | copy p b' =>
      rw [hs] at h
      dsimp only at h
      split_ifs at h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      have hq := adjSrcN_lt S _ hG i' p b' hi' hs
      omega
    | one =>
      rw [hs] at h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      omega
    | free => rw [hs] at h; cases h

/-- A norm alias target is `1` or at least `3`. -/
theorem treeNormAli_target {k r : Fin (Expr.arity (R.treeNormD A m j hG))} {b : Bool}
    (h : R.treeNormAli A S m j hG k = some (r, b)) : r.val = 1 ∨ 3 ≤ r.val :=
  R.treeNormAliN_target A S ((R.treeNormAli_eq_some A S).mp h)

/-- Reading past the head and the first part reads the second part. -/
theorem getD_cons_append_right_len {α : Type} {x : α} {c1 c2 : List α} {n : ℕ} (h : c1.length = n) (i : ℕ)
    (dflt : α) : (x :: (c1 ++ c2)).getD (1 + n + i) dflt = c2.getD i dflt := by
  subst h
  exact getD_cons_append_right i

omit S in
/-- The kind of the kernel diagram on a half is the kind of the normal diagram. -/
theorem kindAt_treeKernD_half (i : Fin (Expr.arity (R.treeKernD A m j hG))) {hb : Bool} {n : ℕ}
    (h : i.val = kernOff (Expr.arity (R.treeNormN A m j hG)) hb + n) (hn : n < Expr.arity (R.treeNormN A m j hG)) :
    Expr.kindAt (R.treeKernD A m j hG) i = (Expr.kindIdx (R.treeNormN A m j hG)).getD n 0 := by
  rw [kindAt_eq_getD]
  change (0 :: (Expr.kindIdx (R.treeNormN A m j hG) ++ Expr.kindIdx (R.treeNormN A m j hG))).getD i.val 0 = _
  rw [h]
  cases hb
  · exact getD_cons_append_left (by rw [Expr.length_kindIdx]; exact hn)
  · exact getD_cons_append_right_len (Expr.length_kindIdx _) n 0

omit S in
/-- The kind of the norm diagram at a coordinate is the kind of the normal diagram. -/
theorem kindAt_treeNormD_coord (k : Fin (Expr.arity (R.treeNormD A m j hG))) (h : 1 ≤ k.val) :
    Expr.kindAt (R.treeNormD A m j hG) k = (Expr.kindIdx (R.treeNormN A m j hG)).getD (normCoord k.val) 0 := by
  rw [R.kindAt_treeNormD A]
  change (0 :: 0 :: (0 :: (Expr.kindIdx (R.treePart m j).P ++ Expr.kindIdx (adjExpr A (R.treePart m j).P hG)))).getD
    k.val 0 = (0 :: (Expr.kindIdx (R.treePart m j).P ++ Expr.kindIdx (adjExpr A (R.treePart m j).P hG))).getD
      (normCoord k.val) 0
  unfold normCoord
  by_cases h1 : k.val = 1
  · rw [h1]
    rfl
  · obtain ⟨k', hk'⟩ : ∃ k', k.val = k' + 1 + 1 := ⟨k.val - 2, by omega⟩
    rw [ite_eq_right h1, hk', show k' + 1 + 1 - 2 = k' by omega, List.getD_cons_succ, List.getD_cons_succ]

omit S in
/-- The kinds of a half of the kernel diagram are those of the doubled partial tree after the identity. -/
theorem kindAt_treeKernD_coord (i : Fin (Expr.arity (R.treeKernD A m j hG))) {hb : Bool}
    (k : Fin (Expr.arity (R.treeNormD A m j hG))) (hk : 1 ≤ k.val)
    (hi : i.val = kernOff (Expr.arity (R.treeNormN A m j hG)) hb + normCoord k.val) :
    Expr.kindAt (R.treeKernD A m j hG) i = Expr.kindAt (R.treeNormD A m j hG) k := by
  rw [R.kindAt_treeKernD_half A i hi (R.normCoord_lt A k), R.kindAt_treeNormD_coord A k hk]

variable (code hr) in
omit S in
/-- The codes of a half of the kernel diagram are those of the doubled partial tree after the identity carrying the
comp label of the half. -/
theorem codeTuple_treeKernD_coord (ℓK : Expr.Labels R.Perms R.readerCount (R.treeKernD A m j hG))
    (i : Fin (Expr.arity (R.treeKernD A m j hG))) {hb : Bool}
    (k : Fin (Expr.arity (R.treeNormD A m j hG))) (hk : 1 ≤ k.val)
    (hi : i.val = kernOff (Expr.arity (R.treeNormN A m j hG)) hb + normCoord k.val) :
    Expr.codeTuple code hr (R.treeKernD A m j hG) ℓK i =
      Expr.codeTuple code hr (R.treeNormD A m j hG)
        ((1 : R.Perms), (cond hb ℓK.2.2 ℓK.2.1).1, cond hb ℓK.2.2 ℓK.2.1) k := by
  rw [R.codeTuple_treeNormD_coord code hr A _ k hk]
  cases hb
  · exact R.codeTuple_treeKernD_left code hr A ℓK i hi (R.normCoord_lt A k)
  · exact R.codeTuple_treeKernD_right code hr A ℓK i hi

/-- The copied positions of a half of the kernel diagram are those of the doubled partial tree after the identity. -/
theorem treeKernSrc_half (i : Fin (Expr.arity (R.treeKernD A m j hG))) {hb : Bool} {n : ℕ}
    (h : i.val = kernOff (Expr.arity (R.treeNormN A m j hG)) hb + n) (hn : n < Expr.arity (R.treeNormN A m j hG))
    (k : Fin (Expr.arity (R.treeNormD A m j hG))) (hk : k.val = 2 + n) :
    R.treeKernSrc A S m c j hG i = (R.treeNormSrc A S m c j hG k).map fun pb => ((hb, pb.1), pb.2) := by
  unfold treeKernSrc treeNormSrc
  rw [h, R.treeKernSrcN_half A S hb hn, hk]
  cases R.treeNormSrcN A S m j hG (2 + n) with
  | none => rfl
  | some pb => by_cases hlt : pb.1 < Expr.arity (Expr.comp m c) <;> simp [hlt]

/-- The identified positions of a half of the kernel diagram are those of the doubled partial tree after the identity,
except the comp label of the half. -/
theorem treeKernAli_half_iff (i : Fin (Expr.arity (R.treeKernD A m j hG))) {hb : Bool} {n : ℕ}
    (h : i.val = kernOff (Expr.arity (R.treeNormN A m j hG)) hb + n) (hn : n < Expr.arity (R.treeNormN A m j hG))
    (k : Fin (Expr.arity (R.treeNormD A m j hG))) (hk : k.val = 2 + n) (r : Fin (Expr.arity (R.treeKernD A m j hG)))
    (b : Bool) :
    R.treeKernAli A S m j hG i = some (r, b) ↔ n ≠ 0 ∧ ∃ r' : Fin (Expr.arity (R.treeNormD A m j hG)),
      R.treeNormAli A S m j hG k = some (r', b) ∧
        r.val = kernOff (Expr.arity (R.treeNormN A m j hG)) hb + normCoord r'.val := by
  rw [treeKernAli_eq_some, h, R.treeKernAliN_half A S hb hn]
  constructor
  · intro hs
    split_ifs at hs with h0
    obtain ⟨rb, hrb, hrbe⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨hr1, rfl⟩ := Prod.mk.inj hrbe
    have hlt := R.treeNormAliN_lt A S (by rw [← hk]; exact k.isLt) hrb
    refine ⟨h0, ⟨rb.1, hlt⟩, ?_, hr1.symm⟩
    rw [treeNormAli_eq_some, hk]
    exact hrb
  · rintro ⟨h0, r', hs, hr⟩
    rw [treeNormAli_eq_some, hk] at hs
    rw [ite_eq_right h0, hs]
    simp [hr]

/-! ### The sources of the kernel diagram -/

include S in
/-- A kernel source has the kind of its source in the composite. -/
theorem treeKernSrc_kind (hm : Bend.IsFlatTreeState m) (i : Fin (Expr.arity (R.treeKernD A m j hG))) (hb : Bool)
    (p : Fin (Expr.arity (Expr.comp m c))) (b : Bool) (h : R.treeKernSrc A S m c j hG i = some ((hb, p), b)) :
    Expr.kindAt (R.treeKernD A m j hG) i = Expr.kindAt (Expr.comp m c) p := by
  rcases R.treeKernD_cases' A i with h0 | ⟨hb', n, hi, hn⟩
  · rw [treeKernSrc_eq_some, h0, R.treeKernSrcN_zero A S] at h
    cases h
  have hk : 2 + n < Expr.arity (R.treeNormD A m j hG) := by rw [arity_treeNormD]; omega
  rw [R.treeKernSrc_half A S i hi hn ⟨2 + n, hk⟩ rfl] at h
  obtain ⟨pb, hpb, hpbe⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hpbe
  obtain ⟨⟨-, h1⟩, h2⟩ := hpbe
  rw [show pb = (p, b) from Prod.ext h1 h2] at hpb
  rw [R.kindAt_treeKernD_coord A i ⟨2 + n, hk⟩ (by show 1 ≤ 2 + n; omega)
      (by show i.val = _ + normCoord (2 + n); rw [normCoord_two_add]; exact hi),
    R.treeNormSrc_kind A S hm ⟨2 + n, hk⟩ p b hpb]

/-- A position whose kernel source carries the flag `true` has kind `0`, a permutation label. -/
theorem treeKernSrc_perm (i : Fin (Expr.arity (R.treeKernD A m j hG))) (hb : Bool)
    (p : Fin (Expr.arity (Expr.comp m c))) (h : R.treeKernSrc A S m c j hG i = some ((hb, p), true)) :
    Expr.kindAt (R.treeKernD A m j hG) i = 0 := by
  rcases R.treeKernD_cases' A i with h0 | ⟨hb', n, hi, hn⟩
  · rw [treeKernSrc_eq_some, h0, R.treeKernSrcN_zero A S] at h
    cases h
  have hk : 2 + n < Expr.arity (R.treeNormD A m j hG) := by rw [arity_treeNormD]; omega
  rw [R.treeKernSrc_half A S i hi hn ⟨2 + n, hk⟩ rfl] at h
  obtain ⟨pb, hpb, hpbe⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hpbe
  obtain ⟨⟨-, h1⟩, h2⟩ := hpbe
  rw [show pb = (p, true) from Prod.ext h1 h2] at hpb
  rw [R.kindAt_treeKernD_coord A i ⟨2 + n, hk⟩ (by show 1 ≤ 2 + n; omega)
      (by show i.val = _ + normCoord (2 + n); rw [normCoord_two_add]; exact hi),
    R.treeNormSrc_perm A S ⟨2 + n, hk⟩ p hpb]

/-- A kernel alias has the kind of its target. -/
theorem treeKernAli_kind (i r : Fin (Expr.arity (R.treeKernD A m j hG))) (b : Bool)
    (h : R.treeKernAli A S m j hG i = some (r, b)) :
    Expr.kindAt (R.treeKernD A m j hG) i = Expr.kindAt (R.treeKernD A m j hG) r := by
  rcases R.treeKernD_cases' A i with h0 | ⟨hb, n, hi, hn⟩
  · rw [treeKernAli_eq_some, h0, R.treeKernAliN_zero A S] at h
    cases h
  have hk : 2 + n < Expr.arity (R.treeNormD A m j hG) := by rw [arity_treeNormD]; omega
  obtain ⟨-, r', hs, hr⟩ := (R.treeKernAli_half_iff A S i hi hn ⟨2 + n, hk⟩ rfl r b).mp h
  have hr1 : 1 ≤ r'.val := by rcases R.treeNormAli_target A S hs with h1 | h3 <;> omega
  rw [R.kindAt_treeKernD_coord A i ⟨2 + n, hk⟩ (by show 1 ≤ 2 + n; omega)
      (by show i.val = _ + normCoord (2 + n); rw [normCoord_two_add]; exact hi),
    R.kindAt_treeKernD_coord A r r' hr1 hr]
  exact R.treeNormAli_kind A S _ r' b hs

/-- A position whose kernel alias carries the flag `true` has kind `0`, a permutation label. -/
theorem treeKernAli_perm (i r : Fin (Expr.arity (R.treeKernD A m j hG)))
    (h : R.treeKernAli A S m j hG i = some (r, true)) : Expr.kindAt (R.treeKernD A m j hG) i = 0 := by
  rcases R.treeKernD_cases' A i with h0 | ⟨hb, n, hi, hn⟩
  · rw [treeKernAli_eq_some, h0, R.treeKernAliN_zero A S] at h
    cases h
  have hk : 2 + n < Expr.arity (R.treeNormD A m j hG) := by rw [arity_treeNormD]; omega
  obtain ⟨-, r', hs, -⟩ := (R.treeKernAli_half_iff A S i hi hn ⟨2 + n, hk⟩ rfl r true).mp h
  rw [R.kindAt_treeKernD_coord A i ⟨2 + n, hk⟩ (by show 1 ≤ 2 + n; omega)
      (by show i.val = _ + normCoord (2 + n); rw [normCoord_two_add]; exact hi)]
  exact R.treeNormAli_perm A S _ r' hs

/-- A position with a kernel alias has no kernel source, and its alias target has neither a kernel
    source nor a kernel alias. -/
theorem treeKernAli_own (i r : Fin (Expr.arity (R.treeKernD A m j hG))) (b : Bool)
    (h : R.treeKernAli A S m j hG i = some (r, b)) :
    R.treeKernSrc A S m c j hG i = none ∧ R.treeKernSrc A S m c j hG r = none ∧
      R.treeKernAli A S m j hG r = none := by
  rcases R.treeKernD_cases' A i with h0 | ⟨hb, n, hi, hn⟩
  · rw [treeKernAli_eq_some, h0, R.treeKernAliN_zero A S] at h
    cases h
  have hk : 2 + n < Expr.arity (R.treeNormD A m j hG) := by rw [arity_treeNormD]; omega
  obtain ⟨-, r', hs, hr⟩ := (R.treeKernAli_half_iff A S i hi hn ⟨2 + n, hk⟩ rfl r b).mp h
  obtain ⟨hs1, hs2, hs3⟩ := R.treeNormAli_own A S (c := c) ⟨2 + n, hk⟩ r' b hs
  have hr1 := R.treeNormAli_target A S hs
  have hrn := R.normCoord_lt A r'
  have hk' : 2 + normCoord r'.val < Expr.arity (R.treeNormD A m j hG) := by
    have := R.arity_treeNormD A (m := m) (j := j) (hG := hG)
    omega
  have hsrc : R.treeNormSrc A S m c j hG ⟨2 + normCoord r'.val, hk'⟩ = none := by
    rcases hr1 with h1 | h3
    · apply R.treeNormSrc_eq_none A S
      exact R.treeNormSrcN_lt3 A S (by show 2 + normCoord r'.val < 3; rw [h1]; decide)
    · rw [R.fin_two_add_normCoord A r' h3 hk']
      exact hs2
  refine ⟨by rw [R.treeKernSrc_half A S i hi hn ⟨2 + n, hk⟩ rfl, hs1]; rfl,
    by rw [R.treeKernSrc_half A S r hr hrn ⟨2 + normCoord r'.val, hk'⟩ rfl, hsrc]; rfl, ?_⟩
  cases ha : R.treeKernAli A S m j hG r with
  | none => rfl
  | some rb =>
    obtain ⟨h0, r2, hs', -⟩ :=
      (R.treeKernAli_half_iff A S r hr hrn ⟨2 + normCoord r'.val, hk'⟩ rfl rb.1 rb.2).mp ha
    rcases hr1 with h1 | h3
    · exact (h0 (by rw [h1]; rfl)).elim
    · rw [R.fin_two_add_normCoord A r' h3 hk', hs3] at hs'
      cases hs'

end KernSrc

/-! ### The conditions of the kernel diagram on the two halves -/

section KernCond

variable {laws : R.Laws} {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (CL : RecordCodeLegs R laws q) (A : R.TermAdjoints laws) (S : AdjSources A code hr)
variable {w : List (Fin R.letters)} {m : Expr R.signature [] w} {c : Expr R.signature w []} {j : ℕ}
  {hG : A.Good (R.treePart m j).P}

/-- **The conditions of the kernel diagram read on two halves of the legs** are those of its two doubled partial trees
read on the two halves. -/
theorem treeKernCond_iff
    (u : Fin (R.legArity laws CL (Expr.comp m c) + R.legArity laws CL (Expr.comp m c)) → Fin q)
    (ℓK : Expr.Labels R.Perms R.readerCount (R.treeKernD A m j hG)) :
    ((∀ i hb p b, R.treeKernSrc A S m c j hG i = some ((hb, p), b) → CL.termBlocks code (Expr.comp m c) p
        (R.maskCode code b (Expr.codeTuple code hr (R.treeKernD A m j hG) ℓK i)) =
          some (blocksOf (CL.termWidth (Expr.comp m c)) (halfT CL (Expr.comp m c) hb u) p)) ∧
      (∀ i r b, R.treeKernAli A S m j hG i = some (r, b) →
        Expr.codeTuple code hr (R.treeKernD A m j hG) ℓK i =
          R.maskCode code b (Expr.codeTuple code hr (R.treeKernD A m j hG) ℓK r))) ↔
      R.TreeHalfCond code hr CL A S hG (halfT CL (Expr.comp m c) false u) ℓK.2.1 ∧
        R.TreeHalfCond code hr CL A S hG (halfT CL (Expr.comp m c) true u) ℓK.2.2 := by
  have harN : Expr.arity (R.treeNormD A m j hG) = 2 + Expr.arity (R.treeNormN A m j hG) := R.arity_treeNormD A
  have harK : Expr.arity (R.treeKernD A m j hG) =
      1 + Expr.arity (R.treeNormN A m j hG) + Expr.arity (R.treeNormN A m j hG) := R.arity_treeKernD A
  have hoff : ∀ (hb : Bool) (n : ℕ), n < Expr.arity (R.treeNormN A m j hG) →
      kernOff (Expr.arity (R.treeNormN A m j hG)) hb + n < Expr.arity (R.treeKernD A m j hG) := by
    intro hb n hn
    cases hb
    · show 1 + n < _
      omega
    · show 1 + Expr.arity (R.treeNormN A m j hG) + n < _
      omega
  constructor
  · rintro ⟨H1, H2⟩
    have half : ∀ hb : Bool, R.TreeHalfCond code hr CL A S hG (halfT CL (Expr.comp m c) hb u)
        (cond hb ℓK.2.2 ℓK.2.1) := by
      intro hb
      refine ⟨fun k p b hs => ?_, fun k r' b hs => ?_⟩
      · have hk3 : 3 ≤ k.val := by
          by_contra hlt
          rw [treeNormSrc_eq_some, R.treeNormSrcN_lt3 A S (by omega)] at hs
          cases hs
        have hn : k.val - 2 < Expr.arity (R.treeNormN A m j hG) := by
          have := k.isLt
          omega
        obtain ⟨i, hi⟩ : ∃ i : Fin (Expr.arity (R.treeKernD A m j hG)),
            i.val = kernOff (Expr.arity (R.treeNormN A m j hG)) hb + (k.val - 2) := ⟨⟨_, hoff hb _ hn⟩, rfl⟩
        have h1 := H1 i hb p b (by rw [R.treeKernSrc_half A S i hi hn k (by omega), hs]; rfl)
        rwa [R.codeTuple_treeKernD_coord code hr A ℓK i k (by omega)
          (by rw [hi]; congr 1; unfold normCoord; split_ifs <;> omega)] at h1
      · by_cases hk3 : k.val < 3
        · rw [treeNormAli_eq_some, R.treeNormAliN_lt3 A S hk3] at hs
          split_ifs at hs with h2
          obtain ⟨hr1, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
          rw [R.codeTuple_treeNormD code hr A, R.codeTuple_treeNormD code hr A, h2, ← hr1]
          rfl
        · have hn : k.val - 2 < Expr.arity (R.treeNormN A m j hG) := by
            have := k.isLt
            omega
          obtain ⟨i, hi⟩ : ∃ i : Fin (Expr.arity (R.treeKernD A m j hG)),
              i.val = kernOff (Expr.arity (R.treeNormN A m j hG)) hb + (k.val - 2) := ⟨⟨_, hoff hb _ hn⟩, rfl⟩
          have hr1 : 1 ≤ r'.val := by rcases R.treeNormAli_target A S hs with h1 | h3 <;> omega
          obtain ⟨r, hrv⟩ : ∃ r : Fin (Expr.arity (R.treeKernD A m j hG)),
              r.val = kernOff (Expr.arity (R.treeNormN A m j hG)) hb + normCoord r'.val :=
            ⟨⟨_, hoff hb _ (R.normCoord_lt A r')⟩, rfl⟩
          have h1 := H2 i r b ((R.treeKernAli_half_iff A S i hi hn k (by omega) r b).mpr ⟨by omega, r', hs, hrv⟩)
          rwa [R.codeTuple_treeKernD_coord code hr A ℓK i k (by omega)
              (by rw [hi]; congr 1; unfold normCoord; split_ifs <;> omega),
            R.codeTuple_treeKernD_coord code hr A ℓK r r' hr1 hrv] at h1
    exact ⟨half false, half true⟩
  · rintro ⟨Hf, Ht⟩
    have half : ∀ hb : Bool, R.TreeHalfCond code hr CL A S hG (halfT CL (Expr.comp m c) hb u)
        (cond hb ℓK.2.2 ℓK.2.1) := fun hb => by
      cases hb
      · exact Hf
      · exact Ht
    refine ⟨fun i hb p b hs => ?_, fun i r b hs => ?_⟩
    · rcases R.treeKernD_cases' A i with h0 | ⟨hb', n, hi, hn⟩
      · rw [treeKernSrc_eq_some, h0, R.treeKernSrcN_zero A S] at hs
        cases hs
      have hk : 2 + n < Expr.arity (R.treeNormD A m j hG) := by omega
      rw [R.treeKernSrc_half A S i hi hn ⟨2 + n, hk⟩ rfl] at hs
      obtain ⟨pb, hpb, hpbe⟩ := Option.map_eq_some_iff.mp hs
      simp only [Prod.mk.injEq] at hpbe
      obtain ⟨⟨hhb, h1⟩, h2⟩ := hpbe
      subst hhb
      rw [show pb = (p, b) from Prod.ext h1 h2] at hpb
      rw [R.codeTuple_treeKernD_coord code hr A ℓK i (hb := hb') ⟨2 + n, hk⟩ (by show 1 ≤ 2 + n; omega)
        (by show i.val = _ + normCoord (2 + n); rw [normCoord_two_add]; exact hi)]
      exact (half hb').1 ⟨2 + n, hk⟩ p b hpb
    · rcases R.treeKernD_cases' A i with h0 | ⟨hb, n, hi, hn⟩
      · rw [treeKernAli_eq_some, h0, R.treeKernAliN_zero A S] at hs
        cases hs
      have hk : 2 + n < Expr.arity (R.treeNormD A m j hG) := by omega
      obtain ⟨-, r', hs', hrv⟩ := (R.treeKernAli_half_iff A S i hi hn ⟨2 + n, hk⟩ rfl r b).mp hs
      have hr1 : 1 ≤ r'.val := by rcases R.treeNormAli_target A S hs' with h1 | h3 <;> omega
      rw [R.codeTuple_treeKernD_coord code hr A ℓK i (hb := hb) ⟨2 + n, hk⟩ (by show 1 ≤ 2 + n; omega)
          (by show i.val = _ + normCoord (2 + n); rw [normCoord_two_add]; exact hi),
        R.codeTuple_treeKernD_coord code hr A ℓK r (hb := hb) r' hr1 hrv]
      exact (half hb).2 ⟨2 + n, hk⟩ r' b hs'

open Classical in
/-- **A sum over two doubled partial trees read on two tuples of legs**, at comp labels `1`, of a function vanishing
where either value of the partial tree vanishes, is the sum at the labels read before the step on both tuples and
their adjoint labels; zero when the labels are not read. -/
theorem sum_halfCond_two {M : Type} [AddCommMonoid M] (hm : Bend.IsFlatTreeState m) (hj : j ≤ R.treeStepCount m)
    (hG : A.Good (R.treePart m j).P) (hn : Nonempty (Expr.Labels R.Perms R.readerCount (Expr.comp m c)))
    (t1 t2 : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q)
    (Z : Expr.Labels R.Perms R.readerCount (R.treeNormN A m j hG) →
      Expr.Labels R.Perms R.readerCount (R.treeNormN A m j hG) → M)
    (hZ1 : ∀ ℓN1 ℓN2, R.termX laws (R.treePart m j).P ℓN1.2.1 = 0 → Z ℓN1 ℓN2 = 0)
    (hZ2 : ∀ ℓN1 ℓN2, R.termX laws (R.treePart m j).P ℓN2.2.1 = 0 → Z ℓN1 ℓN2 = 0) :
    (∑ ℓN1, if R.TreeHalfCond code hr CL A S hG t1 ℓN1 then
        (∑ ℓN2, if R.TreeHalfCond code hr CL A S hG t2 ℓN2 then
          (if ℓN1.1 = 1 ∧ ℓN2.1 = 1 then Z ℓN1 ℓN2 else 0) else 0) else 0) =
      match (R.rootData code hr CL m c).labels j t1, (R.rootData code hr CL m c).labels j t2 with
      | some ℓ, some ℓ' => ∑ x, ∑ x', Z ((1 : R.Perms), (R.treePart m j).lab ℓ.2.1,
          adjLabels A _ hG ((R.treePart m j).lab ℓ.2.1) x) ((1 : R.Perms), (R.treePart m j).lab ℓ'.2.1,
          adjLabels A _ hG ((R.treePart m j).lab ℓ'.2.1) x')
      | _, _ => 0 := by
  have inner : ∀ ℓN1 : Expr.Labels R.Perms R.readerCount (R.treeNormN A m j hG),
      (∑ ℓN2, if R.TreeHalfCond code hr CL A S hG t2 ℓN2 then
        (if ℓN1.1 = 1 ∧ ℓN2.1 = 1 then Z ℓN1 ℓN2 else 0) else 0) =
      if ℓN1.1 = 1 then
        (match (R.rootData code hr CL m c).labels j t2 with
        | some ℓ' => ∑ x', Z ℓN1 ((1 : R.Perms), (R.treePart m j).lab ℓ'.2.1,
            adjLabels A _ hG ((R.treePart m j).lab ℓ'.2.1) x')
        | none => 0) else 0 := by
    intro ℓN1
    by_cases h1 : ℓN1.1 = 1
    · rw [ite_eq_left h1]
      refine (Finset.sum_congr rfl fun ℓN2 _ => ?_).trans
        ((R.sum_halfCond_eq code hr CL A S hm hj hG hn t2 (Z ℓN1) fun ℓN2 h0 => hZ2 ℓN1 ℓN2 h0).trans ?_)
      · simp [h1]
      · cases (R.rootData code hr CL m c).labels j t2 <;> rfl
    · rw [ite_eq_right h1]
      exact Finset.sum_eq_zero fun ℓN2 _ => by simp [h1]
  simp only [inner]
  cases (R.rootData code hr CL m c).labels j t2 with
  | none =>
    dsimp only
    simp only [ite_self, Finset.sum_const_zero]
    cases (R.rootData code hr CL m c).labels j t1 <;> rfl
  | some ℓ' =>
    dsimp only
    rw [R.sum_halfCond_eq code hr CL A S hm hj hG hn t1]
    · cases (R.rootData code hr CL m c).labels j t1 <;> rfl
    · intro ℓN1 h0
      exact Finset.sum_eq_zero fun x' _ => hZ1 _ _ h0

end KernCond

/-! ### The kernels of the tree steps in the family -/

section KernSum

variable (laws : R.Laws)

/-- The sandwich of zero is zero. -/
theorem sandwich_zero (l r : List (Fin R.letters)) {u v : List (Fin R.letters)} :
    R.sandwich laws l r (0 : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) = 0 := by
  unfold sandwich
  simp [R.extendRight_zero, R.loopMap_zero]

/-- The middle insertion of zero is zero. -/
theorem between_zero (l r : List (Fin R.letters)) {u v : List (Fin R.letters)} :
    R.between laws l r (0 : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) = 0 := by
  unfold between
  simp [R.extendRight_zero, R.loopMap_zero]

/-- The kernel term of a layer vanishes at the zero first value. -/
theorem layerKernZ_zero_first {u v : List (Fin R.letters)} (m : Expr R.signature u v)
    (B₁ : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim u) L.K)
    (A₂ : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K)
    (B₂ : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.layerKernZ laws m 0 B₁ A₂ B₂ = 0 := by
  cases m
  case tensor f g =>
    cases f
    case tensor f₁ X =>
      cases f₁
      case id l =>
        cases g
        case id r => simp [layerKernZ, R.sandwich_zero laws, R.between_zero laws]
        all_goals simp [layerKernZ]
      all_goals simp [layerKernZ]
    all_goals simp [layerKernZ]
  all_goals simp [layerKernZ]

/-- The kernel term of a layer vanishes at the zero second value. -/
theorem layerKernZ_zero_third {u v : List (Fin R.letters)} (m : Expr R.signature u v)
    (A₁ : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K)
    (B₁ : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim u) L.K)
    (B₂ : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.layerKernZ laws m A₁ B₁ 0 B₂ = 0 := by
  cases m
  case tensor f g =>
    cases f
    case tensor f₁ X =>
      cases f₁
      case id l =>
        cases g
        case id r => simp [layerKernZ]
        all_goals simp [layerKernZ]
      all_goals simp [layerKernZ]
    all_goals simp [layerKernZ]
  all_goals simp [layerKernZ]

variable {laws} {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (CL : RecordCodeLegs R laws q) (A : R.TermAdjoints laws) (S : AdjSources A code hr)
variable {w : List (Fin R.letters)} {m : Expr R.signature [] w} {c : Expr R.signature w []} {j : ℕ}
  {hG : A.Good (R.treePart m j).P}

open Classical in
/-- **The root readings of the kernel map over the labels of the kernel diagram read on two halves of the legs** are,
at the labels read before the step on both halves, the reading of the value at the unit of the square of the root term
of the layer at the values of the partial tree; zero when the labels are not read. -/
theorem sum_treeKernD_eq (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root) (hm : Bend.IsFlatTreeState m)
    (hj : j ≤ R.treeStepCount m) (hn : Nonempty (Expr.Labels R.Perms R.readerCount (Expr.comp m c)))
    {v : List (Fin R.letters)} (layer : Expr R.signature (R.treePart m j).w v)
    (u : Fin (R.legArity laws CL (Expr.comp m c) + R.legArity laws CL (Expr.comp m c)) → Fin q) :
    (∑ ℓK : Expr.Labels R.Perms R.readerCount (R.treeKernD A m j hG),
      if (∀ i hb p b, R.treeKernSrc A S m c j hG i = some ((hb, p), b) → CL.termBlocks code (Expr.comp m c) p
            (R.maskCode code b (Expr.codeTuple code hr (R.treeKernD A m j hG) ℓK i)) =
              some (blocksOf (CL.termWidth (Expr.comp m c)) (halfT CL (Expr.comp m c) hb u) p)) ∧
          (∀ i r b, R.treeKernAli A S m j hG i = some (r, b) →
            Expr.codeTuple code hr (R.treeKernD A m j hG) ℓK i =
              R.maskCode code b (Expr.codeTuple code hr (R.treeKernD A m j hG) ℓK r))
      then Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (kernT A (R.treePart m j).P hG layer ℓK)
      else 0) =
      match (R.rootData code hr CL m c).labels j (halfT CL (Expr.comp m c) false u),
          (R.rootData code hr CL m c).labels j (halfT CL (Expr.comp m c) true u) with
      | some ℓ, some ℓ' => ∑ i, R.reading i * R.gramValue (R.layerKernW laws layer
          (R.termX laws (R.treePart m j).P ((R.treePart m j).lab ℓ.2.1))
          (R.termX laws (R.treePart m j).P ((R.treePart m j).lab ℓ'.2.1))).2 i
      | _, _ => 0 := by
  rw [sum_kernT_split (R.treePart m j).P hG layer _ _
    (R.TreeHalfCond code hr CL A S hG (halfT CL (Expr.comp m c) false u))
    (R.TreeHalfCond code hr CL A S hG (halfT CL (Expr.comp m c) true u))
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
    (fun ℓK => R.treeKernCond_iff code hr CL A S u ℓK)]
  rw [R.sum_halfCond_two code hr CL A S hm hj hG hn]
  · cases (R.rootData code hr CL m c).labels j (halfT CL (Expr.comp m c) false u) <;>
      cases (R.rootData code hr CL m c).labels j (halfT CL (Expr.comp m c) true u)
    · rfl
    · rfl
    · rfl
    · exact sum_readRoot_layerKernZ hRS hself A _ hG layer _ _
  · intro ℓN1 ℓN2 h0
    rw [h0, R.layerKernZ_zero_first laws]
    exact readRoot_leftExtend_zero (laws := laws)
  · intro ℓN1 ℓN2 h0
    rw [h0, R.layerKernZ_zero_third laws]
    exact readRoot_leftExtend_zero (laws := laws)

end KernSum

section KernFamily

variable {laws : R.Laws} {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (CL : RecordCodeLegs R laws q) {A : R.TermAdjoints laws} (S : AdjSources A code hr)
variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])

open Classical in
include S in
/-- **The kernel before every step of the tree lies in the family of the code legs with zero
adjoined** (Lemmas 15.19, 15.23, 12.7 and 12.8): it is `Tr(L_h)` times the doubled record, on the
two halves of the legs, of the root readings of
the labelled kernel map on the kernel diagram. -/
theorem kernels_treeK0Loc (hs : R.Snake) (hb : R.StandardBends) (hpiv : R.PivotalBends')
    (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root) (hm : Bend.IsFlatTreeState m) (hgood : A.Good m)
    {j : ℕ} (hj : j < R.treeStepCount m + 1) :
    ∃ k ∈ (planarFamily R laws CL).withZero.scaled.functions
        (R.legArity laws CL (Expr.comp m c) + R.legArity laws CL (Expr.comp m c)),
      ∀ u, L.complexEmbedding (k u) = (R.treeRule code hr CL m c hm).K0 j u := by
  have hj' : j ≤ R.treeStepCount m := by omega
  have hG := R.good_treePart A hm hgood j
  have hzero : (∀ u, (R.treeRule code hr CL m c hm).K0 j u = 0) →
      ∃ k ∈ (planarFamily R laws CL).withZero.scaled.functions
          (R.legArity laws CL (Expr.comp m c) + R.legArity laws CL (Expr.comp m c)),
        ∀ u, L.complexEmbedding (k u) = (R.treeRule code hr CL m c hm).K0 j u :=
    fun h => ⟨0, ⟨1, one_ne_zero, 0, Or.inr rfl, (one_smul _ _).symm⟩, fun u => by
      rw [h u]; exact map_zero L.complexEmbedding⟩
  have hK : ∀ u, (R.treeRule code hr CL m c hm).K0 j u = (R.rootData code hr CL m c).k0Loc j u := fun u => rfl
  by_cases hn : Nonempty (Expr.Labels R.Perms R.readerCount (Expr.comp m c))
  · by_cases htr : R.rootMat.trace = 0
    · refine hzero fun u => ?_
      rw [hK]
      unfold StepData.k0Loc
      cases (R.rootData code hr CL m c).labels j (fun i => u (Fin.castAdd _ i)) with
      | none => rfl
      | some ℓ =>
        cases (R.rootData code hr CL m c).labels j (fun i => u (Fin.natAdd _ i)) with
        | none => rfl
        | some ℓ' =>
          dsimp only
          split_ifs
          · show R.rootK0at m c laws j _ _ = 0
            rw [R.rootK0at_eq laws m c hs hb hRS hself hm hj', htr, zero_mul, map_zero]
          · rfl
    · obtain ⟨f, hf, hfe⟩ := exists_mem_withZero_of_doubledF code CL
        (R.doubledRecordF_of_srcA2 code hr CL (Expr.comp m c) (R.treeKernD A m j hG) (R.treeKernSrc A S m c j hG)
          (R.treeKernAli A S m j hG) (R.treeKernSrc_kind A S hm) (R.treeKernAli_kind A S) (R.treeKernAli_own A S)
          (R.treeKernSrc_perm A S) (R.treeKernAli_perm A S)
          (fun ℓK => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
            (kernT A (R.treePart m j).P hG (R.treeLayer (R.rootMove m c j).l (R.rootMove m c j).x
              (R.rootMove m c j).r (R.root_window m c laws hm hj')) ℓK))
          (R.kernF_mem code hr CL A hpiv _ hG _) _ htr)
      refine ⟨f, hf, fun u => ?_⟩
      rw [hfe u, R.sum_treeKernD_eq code hr CL A S hRS hself hm hj' hn _ u, hK, halfT_false, halfT_true]
      unfold StepData.k0Loc
      cases (R.rootData code hr CL m c).labels j (fun i => u (Fin.castAdd _ i)) with
      | none => simp
      | some ℓ =>
        cases (R.rootData code hr CL m c).labels j (fun i => u (Fin.natAdd _ i)) with
        | none => simp
        | some ℓ' =>
          dsimp only
          split_ifs with hc
          · show _ = R.rootK0at m c laws j _ _
            rw [R.rootK0at_eq laws m c hs hb hRS hself hm hj']
            rfl
          · exact (hc ⟨trivial, trivial⟩).elim
  · refine hzero fun u => ?_
    have h0 : ∀ t, (R.rootData code hr CL m c).labels j t = none := fun t => by
      unfold StepData.labels
      simp [hn]
    rw [hK]
    unfold StepData.k0Loc
    rw [h0, h0]

end KernFamily

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
