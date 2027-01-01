module

public import SymPlGH.Evaluation.Odd.Record.VecTrack
public import SymPlGH.Evaluation.Odd.Record.RawNestTree

/-!
# The vector track of a represented tree along its tree of intervals

Lemma 15.24 and its proof (D u and D v are computed along the trees of the hypothesis; at
a leaf the matrix for each pair of boundary indices is stored, and at a join the two child matrices are
tensored and the common indices contracted).

The tree of intervals `DTree.nestT T ts ps` of a distributed tree combs the children of every node from the left.
Along it the vectors of the tree are carried as a vector track (`trackT`): at a leaf the vectors of its position at
the codes of the edge above it, composed with the coefficients of the chain of one-child nodes above it; inside the
comb of a node the chain composites of the vectors of the children at all their codes (numbered by `mixDecodeRev`);
at the top of the comb the coefficients of the node, composed with the chain above it. The vector of the track at the
root is the flat vector of the tree (`trackT_vec`), so the root of the track of a represented map is the map
(`trackT_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

/-! ## Letters of prefixes -/

/-- Filtering a list of options by the identity keeps as many entries as it has `some` entries. -/
theorem length_filterMap_id {α : Type} : ∀ (ts : List (Option α)), (ts.filterMap id).length = countSome ts
  | [] => rfl
  | none :: ts => by
    have ih := length_filterMap_id ts
    simp only [countSome] at ih ⊢
    simpa using ih
  | some a :: ts => by
    have ih := length_filterMap_id ts
    simp only [countSome] at ih ⊢
    simp only [List.filterMap_cons, id, List.length_cons, List.countP_cons, Option.isSome_some, ite_true]
    exact congrArg (· + 1) ih

/-- **The letters of a prefix and of the rest of a list of position types** are the bases of the corresponding
pieces. -/
theorem letters_take_drop {α β : Type} (f : β → α) (ts : List (Option α)) (ps : List β)
    (h : ts.filterMap id = ps.map f) (n : ℕ) :
    (ts.take n).filterMap id = (ps.take (countSome (ts.take n))).map f ∧
      (ts.drop n).filterMap id = (ps.drop (countSome (ts.take n))).map f := by
  have hsplit : ps.map f = (ts.take n).filterMap id ++ (ts.drop n).filterMap id := by
    rw [← h, ← List.filterMap_append, List.take_append_drop]
  have hlen := length_filterMap_id (ts.take n)
  constructor
  · rw [List.map_take, hsplit, ← hlen, List.take_left]
  · rw [List.map_drop, hsplit, ← hlen, List.drop_left]

namespace VerificationData
open VerShared (chainOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- The identity table of coefficients. -/
def idCoeff : ℕ → ℕ → L.K := fun e j => if e = j then 1 else 0

/-! ## The track -/

variable (V) in

/-! ## Lemmas for the track -/

/-- The regular coordinates of the unit, summed against the multiplication vectors, give the
identity. -/
theorem sum_regAt_unit_multVec :
    ∑ q ∈ Finset.range R.rdim, R.regAt R.unit q • R.multVec laws q =
      (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × Unit) L.K) := by
  rw [Finset.sum_range]
  ext ⟨r, u⟩ ⟨τ, v⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, R.regAt_val, RecordDatum.multVec, Fin.is_lt,
    dite_true, Fin.eta, RecordDatum.chainMat, Matrix.of_apply]
  have hcol : ∀ ρ : R.Reg, R.chainCol laws (SlotWord.mult .nil) (ρ, ()) τ (r, u) = R.mul r (ρ, τ) := by
    intro ρ
    rw [R.chainCol_mult laws, kron_one_mulVec_apply]
    simp only [RecordDatum.chainCol, RecordDatum.chain, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [leftMulR_single]
    rfl
  simp only [hcol]
  rw [laws.unit_mul r τ]
  simp [Matrix.one_apply]

/-- The product flattening of a single well-formed tree is its flat vector. -/
theorem prodFlat_single (c : DTree (DNode R)) (o : Option (Option (Fin R.letters)))
    (ts : List (Option (Fin R.letters))) (w : List (Fin R.letters)) (j : ℕ)
    (hwc : DTree.WF (R.distAlphabet laws) c) :
    R.prodFlat laws [c] [o] ts w [j] = R.flatVec laws c (R.dEdgeDim o) ts w j := by
  unfold RecordDatum.prodFlat RecordDatum.flatVec
  simp only [DTree.leafDimsL, List.append_nil]
  refine boxSum_congr _ _ _ fun ls hls => ?_
  have h := DTree.length_leafDims (R.distAlphabet laws) (R.dEdgeDim o) c hwc
  have hl : ls.length = c.leaves := by rw [hls, h]
  simp [DTree.prodSem, List.take_of_length_le (Nat.le_of_eq hl), hl]

/-- The product flattening along equal words agrees up to the reindexing of the word coordinates. -/
theorem prodFlat_cast {w w' : List (Fin R.letters)} (h : w = w') (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (js : List ℕ) :
    R.prodFlat laws cs outs ts w js = (R.prodFlat laws cs outs ts w' js).submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.cast (congrArg (WordIdx R.letterDim) h))) id := by
  subst h
  ext p q
  rfl

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (prodFlat_cast)

/-- **The chain composite of the flat vectors of a list of children and of one more child** on the word of a join. -/
theorem chainOn_prodFlat (A B : List (Fin V.pieces)) (cs : List (DTree (DNode R))) (c : DTree (DNode R))
    (outs : List (Option (Option (Fin R.letters)))) (o : Option (Option (Fin R.letters)))
    (ts₁ ts₂ : List (Option (Fin R.letters))) (js : List ℕ) (j : ℕ)
    (hwf : DTree.WFL (R.distAlphabet laws) cs) (hwc : DTree.WF (R.distAlphabet laws) c)
    (ho : outs.length = cs.length) (hj : js.length = cs.length) (ht : ts₁.length = DTree.leavesL cs)
    (hw : ts₁.filterMap id = A.map V.base) :
    chainOn A B (R.prodFlat laws cs outs ts₁ (A.map V.base) js) (R.flatVec laws c (R.dEdgeDim o) ts₂ (B.map V.base) j) =
      R.prodFlat laws (cs ++ [c]) (outs ++ [o]) (ts₁ ++ ts₂) ((A ++ B).map V.base) (js ++ [j]) := by
  rw [prodFlat_cast (V.mapAppend A B), R.prodFlat_concat laws cs c outs o ts₁ ts₂ _ _ js j hwf hwc ho hj ht hw]

end VerShared

namespace VerificationData

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- The products of two families of vectors at one index of the product numbering. -/
theorem sum_indicator_mul {M : Type} [AddCommMonoid M] [Module L.K M] (m n i : ℕ) (hi : i < m * n)
    (X : ℕ → ℕ → M) :
    ∑ b₁ ∈ Finset.range m, ∑ b₂ ∈ Finset.range n, (if i = b₁ * n + b₂ then (1 : L.K) else 0) • X b₁ b₂ =
      X (i / n) (i % n) := by
  rw [Finset.sum_range]
  simp only [Finset.sum_range]
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  have hm : i / n < m := (Nat.div_lt_iff_lt_mul hn).mpr hi
  rw [Finset.sum_eq_single ⟨i / n, hm⟩ (fun b₁ _ hb => Finset.sum_eq_zero fun b₂ _ => by
      have : i ≠ (b₁ : ℕ) * n + b₂ := fun h => by
        have h' : i / n = b₁ := by
          rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt b₂.isLt, Nat.zero_add]
        exact hb (Fin.ext h'.symm)
      simp [this]) (by simp),
    Finset.sum_eq_single ⟨i % n, Nat.mod_lt _ hn⟩ (fun b₂ _ hb => by
      have : i ≠ i / n * n + b₂ := fun h => by
        have h' : i % n = b₂ := by
          rw [h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b₂.isLt]
        exact hb (Fin.ext h'.symm)
      simp [this]) (by simp)]
  simp [Nat.div_add_mod' i n]

/-- Mixed-radix decoding of `b₁ d + b₂` with leading radix `d` is the decoding of `b₁` followed by
`b₂`. -/
theorem mixDecodeRev_cons_add (d b₁ b₂ : ℕ) (rs : List ℕ) (hb : b₂ < d) :
    mixDecodeRev (d :: rs) (b₁ * d + b₂) = mixDecodeRev rs b₁ ++ [b₂] := by
  have hd : 0 < d := by omega
  simp only [mixDecodeRev]
  rw [show (b₁ * d + b₂) / d = b₁ by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hb,
    Nat.zero_add], show (b₁ * d + b₂) % d = b₂ by rw [Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hb]]

/-- Well-formed lists of trees are closed under concatenation. -/
theorem wfl_append : ∀ (cs₁ cs₂ : List (DTree (DNode R))), DTree.WFL (R.distAlphabet laws) cs₁ →
    DTree.WFL (R.distAlphabet laws) cs₂ → DTree.WFL (R.distAlphabet laws) (cs₁ ++ cs₂)
  | [], _, _, h₂ => h₂
  | _ :: cs₁, cs₂, h₁, h₂ => ⟨h₁.1, wfl_append cs₁ cs₂ h₁.2 h₂⟩

/-- Mixed-radix decoding has as many digits as radices. -/
theorem length_mixDecodeRev : ∀ (rs : List ℕ) (b : ℕ), (mixDecodeRev rs b).length = rs.length
  | [], _ => rfl
  | d :: rs, b => by simp [mixDecodeRev, length_mixDecodeRev rs]

/-- The flat vector of a leaf is the chain matrix of its single slot. -/
theorem flatVec_leaf (d : ℕ) (o : Option (Fin R.letters)) (w : List (Fin R.letters)) (j : ℕ) (hj : j < d) :
    R.flatVec laws .leaf d [o] w j = R.chainMatL laws [o] w [j] := by
  unfold RecordDatum.flatVec
  simp only [DTree.leafDims, boxSum, DTree.sem, List.cons.injEq, and_true]
  rw [Finset.sum_eq_single j (fun q _ hq => by simp [hq]) (fun h => absurd (Finset.mem_range.mpr hj) h)]
  simp

/-- The chain matrix of a single empty slot at the empty word is the multiplication vector. -/
theorem chainMatL_single_none : R.chainMatL laws [none] [] [0] = R.multVec laws 0 ∧
    ∀ q, R.chainMatL laws [none] [] [q] = R.multVec laws q := by
  refine ⟨?_, fun q => ?_⟩ <;>
  · rw [RecordDatum.chainMatL_none, RecordDatum.chainMatL_nil_nil, RecordDatum.chainComp_one_right_nil]

/-- The chain matrix of a single letter slot at a one-letter word is the letter vector. -/
theorem chainMatL_single_some (a b : Fin R.letters) (q : ℕ) :
    R.chainMatL laws [some a] [b] [q] = R.letterVec laws b q := by
  rw [RecordDatum.chainMatL_some, RecordDatum.chainMatL_nil_nil, RecordDatum.chainComp_one_right_single]

/-- Summing against the identity coefficients picks the term at `b`. -/
theorem trackT_idCoeff_vec (k b : ℕ) (hb : b < k)
    {w : List (Fin R.letters)} (F : ℕ → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    ∑ j ∈ Finset.range k, (idCoeff : ℕ → ℕ → L.K) b j • F j = F b := by
  rw [Finset.sum_eq_single b (fun j _ hj => by simp [idCoeff, Ne.symm hj])
    (fun h => absurd (Finset.mem_range.mpr hb) h)]
  simp [idCoeff]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The letters of the positions are as many as the pieces. -/
theorem countSome_eq_length {ts : List (Option (Fin R.letters))} {ps : List (Fin V.pieces)}
    (hw : ts.filterMap id = ps.map V.base) : countSome ts = ps.length := by
  rw [← length_filterMap_id, hw, List.length_map]

end VerShared

namespace VerificationData
open VerShared (VTrack VTrack.vec_node_range chainOn_prodFlat countSome_eq_length)

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}


/-- The letters of the slot types of a slot word are the word. -/
theorem letters_slotTypes : ∀ {w : List (Fin R.letters)} (s : SlotWord w), (R.slotTypes s).filterMap id = w
  | _, .nil => rfl
  | _, .mult s => by simpa [RecordDatum.slotTypes] using letters_slotTypes s
  | _, .letter a s => by simpa [RecordDatum.slotTypes] using letters_slotTypes s

/-- The flat vector along equal words agrees up to the reindexing of the word coordinates. -/
theorem flatVec_cast {w w' : List (Fin R.letters)} (h : w = w') (T : DTree (DNode R)) (d : ℕ)
    (ts : List (Option (Fin R.letters))) (e : ℕ) :
    R.flatVec laws T d ts w e = (R.flatVec laws T d ts w' e).submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.cast (congrArg (WordIdx R.letterDim) h))) id := by
  subst h
  ext p q
  rfl

end VerificationData

end SymPlGH.Evaluation.Odd.Record
