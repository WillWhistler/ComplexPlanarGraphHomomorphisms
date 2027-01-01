module

public import SymPlGH.Evaluation.Odd.Record.TraceContour
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeCorrect
public import SymPlGH.Evaluation.Odd.Phase.TreePairProgram

/-!
# The pairing of the contour trees of a physical tree

Theorem 15.20 and Lemma 15.24 (statement: `ζ(v^* u)`).

Every node of a physical tree has its letters in front (`frontLetter_physAlphabet`). For a contour and a represented
map `F`, the coefficient of the pinned tree against the query tree of the physical tree of `F` with the reading `δ` is
`Σ_i Σ_p conj((K F)(p, i)) F(p, i)`, where `K` is the contour map along the leaves (`contourPair_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Phase (TreeAlphabet PTree pvalue sumCodes sumCodes_congr ContourData pairValue)

/-- The nested sum of zero. -/
theorem sumCodes_const_zero {M : Type} [AddCommMonoid M] : ∀ ds : List ℕ, sumCodes ds (fun _ => (0 : M)) = 0
  | [] => rfl
  | d :: ds => by
    simp only [SymPlGH.Evaluation.Odd.Phase.sumCodes]
    rw [sumCodes_const_zero ds, Finset.sum_const_zero]

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **Every physical node has its letters in front**: its outputs are child edges after at most one letter. -/
theorem frontLetter_physAlphabet (C : R.PhysCodes) (M : ExactFieldPresentation) (f : Bool → L.K →+* M.K)
    (k : Fin C.nodes) : ContourData.FrontLetter (R.physAlphabet laws C M f) k := by
  show (∃ es : List (Fin C.edges), (R.pOuts (C.dec k)).map (Sum.map id C.encE) = es.map Sum.inr) ∨
    ∃ (a : Fin R.physSites.types) (es : List (Fin C.edges)),
      (R.pOuts (C.dec k)).map (Sum.map id C.encE) = .inl a :: es.map Sum.inr
  rcases C.dec k with s | ⟨s, ν⟩ | ⟨s, _ | a⟩ | _ | _ | a
  · exact Or.inr ⟨R.physRoot, [C.encE (.aug none)], rfl⟩
  · refine Or.inl ⟨(R.dOutputs ν).map fun t => C.encE (.aug t), ?_⟩
    simp [pOuts]
  · exact Or.inl ⟨[], rfl⟩
  · exact Or.inr ⟨R.physLetter a, [], rfl⟩
  · exact Or.inl ⟨[C.encE (.aug none), C.encE (.aug none)], rfl⟩
  · exact Or.inl ⟨[], rfl⟩
  · exact Or.inr ⟨R.physLetter a, [], rfl⟩

variable {R} in
mutual
/-- Every tree of an alphabet whose nodes have their letters in front has its letters in front. -/
theorem allFront_of {S : Overlap.SiteAlphabet} {T : TreeAlphabet L S} (h : ∀ k, ContourData.FrontLetter T k) :
    ∀ t : PTree (Fin T.nodes), ContourData.AllFront T t
  | .node k cs => ⟨h k, allFrontL_of h cs⟩
/-- Every list of trees of such an alphabet has its letters in front. -/
theorem allFrontL_of {S : Overlap.SiteAlphabet} {T : TreeAlphabet L S} (h : ∀ k, ContourData.FrontLetter T k) :
    ∀ cs : List (PTree (Fin T.nodes)), ContourData.AllFrontL T cs
  | [] => trivial
  | c :: cs => ⟨allFront_of h c, allFrontL_of h cs⟩
end

/-- **Sums over the leaf codes of a physical tree**: the `R` line, then the letters of the word. -/
theorem sumCodes_physRoot {M : Type} [AddCommMonoid M] (w : List (Fin R.letters)) (G : List ℕ → M) :
    sumCodes ((R.physRoot :: w.map R.physLetter).map R.physSites.spin) G =
      ∑ r : R.Reg, ∑ x : WordIdx R.letterDim w, G (r.val :: R.wordCodes w x) := by
  have hw : (w.map R.physLetter).map R.physSites.spin = w.map R.letterDim := by
    rw [List.map_map]
    exact List.map_congr_left fun a _ => R.spin_physLetter a
  simp only [List.map_cons, sumCodes]
  rw [R.spin_physRoot, hw, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun r _ => (R.sum_wordIdx_codes w fun cs => G (r.val :: cs)).symm

/-- The physical alphabet read in the field of the datum, the same on the two sides. -/
abbrev physAlphabetId (C : R.PhysCodes) : TreeAlphabet L R.physSites :=
  R.physAlphabet laws C L (fun _ => RingHom.id L.K)

/-- The physical tree of a distributed tree, in the physical alphabet read in the field of the datum. -/
abbrev physTreeOf (C : R.PhysCodes) (T₀ : DTree (DNode R)) (ts : List (Option (Fin R.letters))) :
    PTree (Fin (R.physAlphabetId laws C).nodes) :=
  PTree.map C.enc (R.physRootOf false T₀ ts)

/-- **The pairing of the pinned tree against the query tree of a physical tree** (Section 15): for a contour
and the physical tree of a represented map `F`, the coefficient with the reading `δ` is
`Σ_i Σ_(r,x) conj((K F)((r,x), i)) F((r,x), i)`, where `K` is the contour map along the leaves from the contour index
`0` to the contour index `0`. -/
theorem contourPair_eq (hr : 0 < R.rdim) (C : R.PhysCodes) (C' : ContourData L R.physSites) (hdim : 0 < C'.dim)
    (τ : ℕ → Fin C'.types) {w : List (Fin R.letters)}
    (F : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (T₀ : DTree (DNode R))
    (ts : List (Option (Fin R.letters))) (hF : R.TreeRep laws F (some (T₀, ts))) :
    ∑ i : Fin ((ContourData.alphabet (R.physAlphabetId laws C) C').edgeDim
        (ContourData.alphabet (R.physAlphabetId laws C) C').root),
      ∑ j : Fin ((ContourData.alphabet (R.physAlphabetId laws C) C').edgeDim
        (ContourData.alphabet (R.physAlphabetId laws C) C').root),
        (if (i : ℕ) = j then 1 else 0) *
          (pairValue (ContourData.alphabet (R.physAlphabetId laws C) C') R.conj
            (ContourData.contourTree (R.physAlphabetId laws C) C' false τ 0 (R.physTreeOf laws C T₀ ts))
            (ContourData.contourTree (R.physAlphabetId laws C) C' true τ 0 (R.physTreeOf laws C T₀ ts))).2.2 i j =
      ∑ i : R.Reg, ∑ r : R.Reg, ∑ x : WordIdx R.letterDim w,
        R.conj (∑ r' : R.Reg, ∑ y : WordIdx R.letterDim w,
          ContourData.chainVal C' τ 0 (R.physRoot :: w.map R.physLetter) (r.val :: R.wordCodes w x)
            (r'.val :: R.wordCodes w y) 0 0 * F (r', y) (i, ())) * F (r, x) (i, ()) := by
  obtain ⟨s, hts, hT, _, _, hty, htys, _⟩ := id hF
  obtain ⟨pu, hroot, hword, cu⟩ :=
    R.physRootOf_spec laws C L (fun _ => RingHom.id L.K) hr false T₀ ts hT hty htys
  have haf := allFront_of (R.frontLetter_physAlphabet laws C L (fun _ => RingHom.id L.K))
    (R.physTreeOf laws C T₀ ts)
  have hw : (ts.filterMap id).map R.physLetter = w.map R.physLetter := by rw [hts, R.filterMap_slotTypes]
  have hword' : (pvalue (R.physAlphabetId laws C) (R.physTreeOf laws C T₀ ts)).2.1 =
      R.physRoot :: w.map R.physLetter := by rw [hword, hw]
  have hE : (R.physAlphabetId laws C).edgeDim
      (pvalue (R.physAlphabetId laws C) (R.physTreeOf laws C T₀ ts)).1 = R.rdim := by
    rw [hroot]
    simp [C.decE_encE, pEdgeDim]
  have hE' : (R.physAlphabetId laws C).edgeDim (R.physAlphabetId laws C).root = R.rdim := by
    simp [C.decE_encE, pEdgeDim]
  have hnl : ∀ x : WordIdx R.letterDim w, (R.wordCodes w x).length = R.nLetters ts := fun x => by
    rw [R.length_wordCodes, hts, R.nLetters_slotTypes]
  have hval : ∀ (i : R.Reg) (r : R.Reg) (x : WordIdx R.letterDim w),
      (pvalue (R.physAlphabetId laws C) (R.physTreeOf laws C T₀ ts)).2.2 i.val
        (r.val :: R.wordCodes w x) = F (r, x) (i, ()) := fun i r x => by
    rw [cu r.val i.val _ r.isLt i.isLt (hnl x)]
    exact R.semA_of_rep laws F T₀ ts hF r i x
  have hpin : ∀ (i m m' : ℕ) (xs : List ℕ), i < R.rdim → m < C'.dim →
      (pvalue (ContourData.alphabet (R.physAlphabetId laws C) C')
        (ContourData.contourTree (R.physAlphabetId laws C) C' false τ 0
          (R.physTreeOf laws C T₀ ts))).2.2 (ContourData.cJ R.rdim C'.dim i m m') xs =
        if m = 0 ∧ m' = 0 then (pvalue (R.physAlphabetId laws C) (R.physTreeOf laws C T₀ ts)).2.2 i xs else 0 := by
    intro i m m' xs hi hm
    have h := ContourData.pvalue_pinTree (R.physAlphabetId laws C) C' τ hdim 0
      (R.physTreeOf laws C T₀ ts) pu haf i m m' xs (by rw [hE]; exact hi) hm
    rw [hE] at h
    exact h
  have hqry : ∀ (i : ℕ) (xs : List ℕ), i < R.rdim →
      (pvalue (ContourData.alphabet (R.physAlphabetId laws C) C')
        (ContourData.contourTree (R.physAlphabetId laws C) C' true τ 0
          (R.physTreeOf laws C T₀ ts))).2.2 i xs =
        sumCodes ((R.physRoot :: w.map R.physLetter).map R.physSites.spin) fun ys =>
          ContourData.chainVal C' τ 0 (R.physRoot :: w.map R.physLetter) xs ys 0 0 *
            (pvalue (R.physAlphabetId laws C) (R.physTreeOf laws C T₀ ts)).2.2 i ys := by
    intro i xs hi
    have h := ContourData.pvalue_queryTree (R.physAlphabetId laws C) C' τ hdim 0
      (R.physTreeOf laws C T₀ ts) pu haf i 0 0 xs (by rw [hE]; exact hi) hdim
    rw [hE, hword'] at h
    simpa [ContourData.cJ] using h
  obtain ⟨-, -, -, -, hm⟩ := SymPlGH.Evaluation.Odd.Phase.pairValue_spec
    (ContourData.alphabet (R.physAlphabetId laws C) C') R.conj
    (ContourData.contourTree (R.physAlphabetId laws C) C' false τ 0 (R.physTreeOf laws C T₀ ts))
    (ContourData.contourTree (R.physAlphabetId laws C) C' true τ 0 (R.physTreeOf laws C T₀ ts))
    (ContourData.sameShape_contourTree _ C' τ 0 _)
    (ContourData.pwt_contourTree _ C' false τ 0 _ pu) (ContourData.pwt_contourTree _ C' true τ 0 _ pu)
  have hwc : (pvalue (ContourData.alphabet (R.physAlphabetId laws C) C')
      (ContourData.contourTree (R.physAlphabetId laws C) C' false τ 0
        (R.physTreeOf laws C T₀ ts))).2.1 = R.physRoot :: w.map R.physLetter := by
    rw [ContourData.word_contourTree _ C' false τ 0 _, hword']
  simp only [Fin.val_inj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_eq_sum_range (fun I => (pairValue (ContourData.alphabet (R.physAlphabetId laws C) C') R.conj
    (ContourData.contourTree (R.physAlphabetId laws C) C' false τ 0 (R.physTreeOf laws C T₀ ts))
    (ContourData.contourTree (R.physAlphabetId laws C) C' true τ 0 (R.physTreeOf laws C T₀ ts))).2.2 I I)]
  show ∑ I ∈ Finset.range ((R.physAlphabetId laws C).edgeDim (R.physAlphabetId laws C).root * (C'.dim * C'.dim)),
    _ = _
  rw [hE', ContourData.sum_range_cJ]
  refine (Fin.sum_univ_eq_sum_range _ _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [ContourData.sum_sum_zero hdim hdim]
  · have h0 : ContourData.cJ R.rdim C'.dim i.val 0 0 = i.val := by simp [ContourData.cJ]
    rw [hm, hwc, R.sumCodes_physRoot]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hpin i.val 0 0 _ i.isLt hdim, ite_eq_left (And.intro rfl rfl), hval, h0, hqry i.val _ i.isLt,
      R.sumCodes_physRoot]
    congr 2
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hval]
  · intro m hm0 m' _ hne
    rw [hm]
    refine (sumCodes_congr _ _ (fun _ => 0) fun l _ _ => ?_).trans (sumCodes_const_zero _)
    rw [hpin i.val m m' l i.isLt (Finset.mem_range.mp hm0), ite_eq_right hne, mul_zero]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
