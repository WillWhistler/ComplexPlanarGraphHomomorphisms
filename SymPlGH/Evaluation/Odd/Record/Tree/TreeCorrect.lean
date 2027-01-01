module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeCodes
public import SymPlGH.Evaluation.Odd.Phase.PhysicalTrees

/-!
# The coefficient of two physical trees

Lemma 15.24 (statement: `ζ(v^* u)`), Lemma 15.24.

For two distributed trees representing maps `U, V` from the empty word to `F(w)`, the coefficient of
Lemma 15.24 of their physical trees is `Σ_{i,j} reading i j · f(Σ_{r,x} conj V(r,x; j) U(r,x; i))`, read
through the ring map `f` of the side of `u`, when the ring map of the side of `v` composed with the
conjugation of the coefficient is `f` after the conjugation of `R` (`coefficient_physRoot`).

* `nLetters_slotTypes`, `sum_wordIdx_codes`, `semA_of_rep`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet RawProductPair)
open SymPlGH.Evaluation.Odd.Phase (TreeAlphabet PTree pvalue sumCodes sumCodes_congr sum_assignment
  evalTree_preorder physTreeCoefficient treeAt)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- The number of letters of the slot types of a slot word is the length of its word. -/
theorem nLetters_slotTypes : ∀ {w : List (Fin R.letters)} (s : SlotWord w),
    R.nLetters (R.slotTypes s) = w.length
  | _, .nil => rfl
  | _, .mult s => by
    have := nLetters_slotTypes s
    simpa [nLetters, slotTypes] using this
  | _, .letter a s => by
    have := nLetters_slotTypes s
    simpa [nLetters, slotTypes] using this

/-- The letters of the slot types of a slot word are its word. -/
theorem filterMap_slotTypes : ∀ {w : List (Fin R.letters)} (s : SlotWord w),
    (R.slotTypes s).filterMap id = w
  | _, .nil => rfl
  | _, .mult s => by simpa [slotTypes] using filterMap_slotTypes s
  | _, .letter a s => by simpa [slotTypes] using filterMap_slotTypes s

/-- The word codes of an index have the length of the word. -/
theorem length_wordCodes : ∀ (w : List (Fin R.letters)) (x : WordIdx R.letterDim w),
    (R.wordCodes w x).length = w.length
  | [], _ => rfl
  | _ :: w, x => by simp [wordCodes, length_wordCodes w x.2]

/-- **Sums over the letter coordinates of a word** are nested sums over codes. -/
theorem sum_wordIdx_codes {M : Type} [AddCommMonoid M] : ∀ (w : List (Fin R.letters))
    (G : List ℕ → M), ∑ x : WordIdx R.letterDim w, G (R.wordCodes w x) =
      sumCodes (w.map R.letterDim) G
  | [], G => by simp [wordCodes, sumCodes]
  | a :: w, G => by
    simp only [List.map_cons, sumCodes]
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun y _ => sum_wordIdx_codes w fun cs => G (y.val :: cs)

/-- **The value of the tree with its lines is the entry of the represented map.** -/
theorem semA_of_rep {w : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (T : DTree (DNode R))
    (ts : List (Option (Fin R.letters))) (hrep : R.TreeRep laws M (some (T, ts)))
    (r i : R.Reg) (x : WordIdx R.letterDim w) :
    R.semA laws T ts 0 r.val i.val (R.wordCodes w x) = M (r, x) (i, ()) := by
  obtain ⟨s, rfl, hT, _, hdims, _, _, hcol⟩ := hrep
  have hc := congrFun (hcol i) (r, x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc
  rw [hc]
  simp only [chainCol, R.chain_eq_chainSeg laws]
  rw [R.sum_SIdx_codes s fun cs => DTree.sem (R.distAlphabet laws) T 0 cs *
    R.chainSeg laws (R.slotTypes s) cs r.val i.val (R.wordCodes w x)]
  rw [R.semA_eq laws T 1 (R.slotTypes s) 0 r.val i.val _ hT hdims
    (by rw [R.nLetters_slotTypes, R.length_wordCodes]) r.isLt]


/-- Sums over `Fin n` and `Fin n'` agree for `n = n'`. -/
theorem sum_fin_congr {M : Type} [AddCommMonoid M] {n n' : ℕ} (h : n = n') (g : ℕ → M) :
    ∑ i : Fin n, g i = ∑ i : Fin n', g i := by
  subst h
  rfl

/-- The physical root has the register dimension. -/
theorem spin_physRoot : R.physSites.spin R.physRoot = R.rdim := by
  simp [physSites, physRoot]

/-- A physical letter has the letter dimension. -/
theorem spin_physLetter (a : Fin R.letters) : R.physSites.spin (R.physLetter a) = R.letterDim a := by
  simp [physSites, physLetter, a.isLt]

/-- **The coefficient of the physical trees of two representing distributed trees** (Section 15): the
pairing of the two represented maps, read through the ring map of the side of `u`. -/
theorem coefficient_physRoot (hr : 0 < R.rdim) (C : R.PhysCodes) (M : ExactFieldPresentation)
    (f : Bool → L.K →+* M.K) {sites : SiteAlphabet} (base : Fin sites.types → Fin R.physSites.types)
    {m : ℕ} (pair : RawProductPair sites m) {w : List (Fin R.letters)}
    (hword : pair.1.map base = w.map R.physLetter) (conj : M.K →+* M.K)
    (hconj : ∀ z, conj (f true z) = f false (R.conj z)) (reading : ℕ → ℕ → M.K)
    (U V : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (T T' : DTree (DNode R)) (ts ts' : List (Option (Fin R.letters)))
    (hU : R.TreeRep laws U (some (T, ts))) (hV : R.TreeRep laws V (some (T', ts'))) :
    physTreeCoefficient (F := ⟨R.physSites, R.physRoot, sites, base⟩) (R.physAlphabet laws C M f)
        conj reading
        (PTree.preorder (PTree.map C.enc (R.physRootOf false T ts)),
          PTree.preorder (PTree.map C.enc (R.physRootOf true T' ts')), pair) =
      ∑ i : R.Reg, ∑ j : R.Reg, reading i.val j.val *
        f false (∑ r : R.Reg, ∑ x : WordIdx R.letterDim w,
          R.conj (V (r, x) (j, ())) * U (r, x) (i, ())) := by
  obtain ⟨s, hts, hT, _, _, hty, htys, _⟩ := id hU
  obtain ⟨s', hts', hT', _, _, hty', htys', _⟩ := id hV
  obtain ⟨pu, -, -, cu⟩ := R.physRootOf_spec laws C M f hr false T ts hT hty htys
  obtain ⟨pv, -, -, cv⟩ := R.physRootOf_spec laws C M f hr true T' ts' hT' hty' htys'
  have hnu : R.nLetters ts = w.length := by rw [hts, R.nLetters_slotTypes]
  have hnv : R.nLetters ts' = w.length := by rw [hts', R.nLetters_slotTypes]
  have hlw : (SymPlGH.Evaluation.Odd.Phase.PhaseFrame.leafWord
      ⟨R.physSites, R.physRoot, sites, base⟩ pair.1).map R.physSites.spin =
      R.rdim :: w.map R.letterDim := by
    simp only [SymPlGH.Evaluation.Odd.Phase.PhaseFrame.leafWord, List.map_cons, List.map_map]
    rw [← List.map_map, hword, List.map_map, R.spin_physRoot]
    congr 1
    exact List.map_congr_left fun a _ => R.spin_physLetter a
  have inner : ∀ (i j : ℕ) (hi : i < R.rdim) (hj : j < R.rdim),
      ∑ x : SymPlGH.Evaluation.Odd.Overlap.Assignment (S := R.physSites)
          (SymPlGH.Evaluation.Odd.Phase.PhaseFrame.leafWord ⟨R.physSites, R.physRoot, sites, base⟩
            pair.1),
        conj (treeAt (pvalue (R.physAlphabet laws C M f)
          (PTree.map C.enc (R.physRootOf true T' ts'))) j x) *
          treeAt (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.physRootOf false T ts))) i x =
        f false (∑ r : R.Reg, ∑ x : WordIdx R.letterDim w,
          R.conj (V (r, x) (⟨j, hj⟩, ())) * U (r, x) (⟨i, hi⟩, ())) := by
    intro i j hi hj
    simp only [treeAt]
    rw [sum_assignment (S := R.physSites) (SymPlGH.Evaluation.Odd.Phase.PhaseFrame.leafWord
        ⟨R.physSites, R.physRoot, sites, base⟩ pair.1)
      (fun ls => conj ((pvalue (R.physAlphabet laws C M f)
          (PTree.map C.enc (R.physRootOf true T' ts'))).2.2 j ls) *
        (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.physRootOf false T ts))).2.2 i ls)]
    rw [hlw]
    simp only [sumCodes]
    rw [← Fin.sum_univ_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← R.sum_wordIdx_codes, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : (R.wordCodes w x).length = w.length := R.length_wordCodes w x
    rw [cu r.val i _ r.isLt hi (by rw [hx, hnu]), cv r.val j _ r.isLt hj (by rw [hx, hnv])]
    have e1 : R.semA laws T ts 0 r.val i (R.wordCodes w x) = U (r, x) (⟨i, hi⟩, ()) :=
      R.semA_of_rep laws U T ts hU r ⟨i, hi⟩ x
    have e2 : R.semA laws T' ts' 0 r.val j (R.wordCodes w x) = V (r, x) (⟨j, hj⟩, ()) :=
      R.semA_of_rep laws V T' ts' hV r ⟨j, hj⟩ x
    rw [e1, e2, hconj, map_mul]
  have hE : (R.physAlphabet laws C M f).edgeDim (R.physAlphabet laws C M f).root = R.rdim := by
    simp [C.decE_encE, pEdgeDim]
  unfold physTreeCoefficient
  rw [evalTree_preorder _ _ pu, evalTree_preorder _ _ pv]
  simp only
  set Ψ : ℕ → ℕ → M.K := fun i j => if h : i < R.rdim ∧ j < R.rdim then
    f false (∑ r : R.Reg, ∑ x : WordIdx R.letterDim w,
      R.conj (V (r, x) (⟨j, h.2⟩, ())) * U (r, x) (⟨i, h.1⟩, ())) else 0 with hΨ
  have step : ∀ (i j : Fin ((R.physAlphabet laws C M f).edgeDim (R.physAlphabet laws C M f).root)),
      reading i j * ∑ x : SymPlGH.Evaluation.Odd.Overlap.Assignment (S := R.physSites)
          (SymPlGH.Evaluation.Odd.Phase.PhaseFrame.leafWord ⟨R.physSites, R.physRoot, sites, base⟩
            pair.1),
        conj (treeAt (pvalue (R.physAlphabet laws C M f)
          (PTree.map C.enc (R.physRootOf true T' ts'))) j x) *
          treeAt (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.physRootOf false T ts))) i x =
        reading i j * Ψ i j := by
    intro i j
    have hi : (i : ℕ) < R.rdim := hE ▸ i.isLt
    have hj : (j : ℕ) < R.rdim := hE ▸ j.isLt
    rw [inner i j hi hj, hΨ]
    simp only [hi, hj, and_self, dite_true]
  simp only [step]
  rw [sum_fin_congr hE fun i => ∑ j : Fin ((R.physAlphabet laws C M f).edgeDim
    (R.physAlphabet laws C M f).root), reading i j * Ψ i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_fin_congr hE fun j => reading i j * Ψ i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hΨ, i.isLt, j.isLt, and_self, dite_true, Fin.eta]


/-! ## The zero tree -/

/-- The zero tree on a word: blank joins, one blank letter per letter, a blank end. -/
def zeroTree : List (Fin R.letters) → PTree (PNode R)
  | [] => .node .blankEnd []
  | a :: w => .node .blankJoin [.node (.blankLetter a) [], zeroTree w]

/-- The zero tree with its root. -/
def zeroRoot (s : Bool) (w : List (Fin R.letters)) : PTree (PNode R) := .node (.root s) [R.zeroTree w]

open SymPlGH.Evaluation.Odd.Phase (PWT PWTL childCount nodeCoordinates nodeWord pvalueL) in
/-- If the coefficient of node `k` at `i` vanishes for every prefix, its node coordinates vanish. -/
theorem nodeCoordinates_eq_zero {M : ExactFieldPresentation} {S : SiteAlphabet} (T : TreeAlphabet M S)
    (k : Fin T.nodes) (i : ℕ) (hk : ∀ pre, T.coeff k i pre = 0) :
    ∀ (pre : List ℕ) (outs : List (Fin S.types ⊕ Fin T.edges))
      (children : List (SymPlGH.Evaluation.Odd.Phase.SubtreeValue M S T.edges)) (leaves : List ℕ),
      nodeCoordinates T k i pre outs children leaves = 0
  | pre, [], _, _ => hk pre
  | pre, .inl _ :: outs, children, leaves => nodeCoordinates_eq_zero T k i hk _ outs children _
  | pre, .inr _ :: outs, [], _ => rfl
  | pre, .inr _ :: outs, _ :: rest, leaves => by
    simp only [nodeCoordinates]
    exact Finset.sum_eq_zero fun j _ => by rw [nodeCoordinates_eq_zero T k i hk, mul_zero]

section Zero

open SymPlGH.Evaluation.Odd.Phase (PWT PWTL childCount nodeCoordinates nodeWord pvalueL)

variable (C : R.PhysCodes) (M : ExactFieldPresentation) (f : Bool → L.K →+* M.K)

/-- The zero tree has zero coordinates. -/
theorem zeroTree_spec : ∀ w : List (Fin R.letters),
    PWT (R.physAlphabet laws C M f) (PTree.map C.enc (R.zeroTree w)) ∧
      (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.zeroTree w))).1 = C.encE (.aug none) ∧
      (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.zeroTree w))).2.1 = w.map R.physLetter ∧
      ∀ i ls, (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.zeroTree w))).2.2 i ls = 0
  | [] => by
    refine ⟨⟨?_, ?_, trivial⟩, ?_, ?_, fun i ls => ?_⟩ <;>
      simp [zeroTree, PTree.map, PTree.mapL, pvalue, pvalueL, childCount, C.dec_enc, pOuts, pIn,
        nodeWord, nodeCoordinates, pCoeff]
  | a :: w => by
    obtain ⟨p1, p2, p3, -⟩ := zeroTree_spec w
    refine ⟨⟨?_, ?_, ⟨?_, ?_, trivial⟩, p1, trivial⟩, ?_, ?_, fun i ls => ?_⟩
    · simp [PTree.map, PTree.mapL, pvalueL, childCount, C.dec_enc, pOuts]
      rfl
    · simp [PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, pOuts, pIn, p2]
    · simp [childCount, C.dec_enc, pOuts]
      rfl
    · simp [PTree.mapL, pvalueL, C.dec_enc, pOuts]
    · simp [zeroTree, PTree.map, pvalue, C.dec_enc, pIn]
    · simp [zeroTree, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, pOuts, nodeWord, p3]
    · exact nodeCoordinates_eq_zero _ _ i (fun pre => by simp [C.dec_enc, pCoeff]) _ _ _ _

/-- The zero root has zero coordinates. -/
theorem zeroRoot_spec (s : Bool) (w : List (Fin R.letters)) :
    PWT (R.physAlphabet laws C M f) (PTree.map C.enc (R.zeroRoot s w)) ∧
      (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.zeroRoot s w))).1 = C.encE .root ∧
      (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.zeroRoot s w))).2.1 =
        R.physRoot :: w.map R.physLetter ∧
      ∀ i ls, (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.zeroRoot s w))).2.2 i ls = 0 := by
  obtain ⟨p1, p2, p3, p4⟩ := R.zeroTree_spec laws C M f w
  refine ⟨⟨?_, ?_, p1, trivial⟩, ?_, ?_, fun i ls => ?_⟩
  · simp [PTree.mapL, pvalueL, childCount, C.dec_enc, pOuts]
    rfl
  · simp [PTree.mapL, pvalueL, C.dec_enc, pOuts, p2]
    rfl
  · simp [zeroRoot, PTree.map, pvalue, C.dec_enc, pIn]
  · simp [zeroRoot, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, pOuts, nodeWord, p3]
  · simp only [zeroRoot, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, pOuts, List.map_cons,
      List.map_nil, Sum.map_inl, Sum.map_inr, id, nodeCoordinates]
    exact Finset.sum_eq_zero fun J _ => by rw [p4, zero_mul]

/-- **The coefficient of a zero tree `u` vanishes.** -/
theorem coefficient_zero {sites : SiteAlphabet} (base : Fin sites.types → Fin R.physSites.types)
    {m : ℕ} (pair : RawProductPair sites m) (conj : M.K →+* M.K) (reading : ℕ → ℕ → M.K)
    (w : List (Fin R.letters)) (v : PTree (PNode R)) :
    physTreeCoefficient (F := ⟨R.physSites, R.physRoot, sites, base⟩) (R.physAlphabet laws C M f)
        conj reading
        (PTree.preorder (PTree.map C.enc (R.zeroRoot false w)), PTree.preorder (PTree.map C.enc v),
          pair) = 0 := by
  obtain ⟨p1, -, -, p4⟩ := R.zeroRoot_spec laws C M f false w
  unfold physTreeCoefficient
  rw [evalTree_preorder _ _ p1]
  cases hv : SymPlGH.Evaluation.Odd.Phase.evalTree (R.physAlphabet laws C M f)
      (PTree.preorder (PTree.map C.enc v)) with
  | none => rfl
  | some v' =>
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [treeAt, p4]

end Zero

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
