module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePieces
public import SymPlGH.Evaluation.Odd.Record.BondFixedTree

/-!
# The juxtaposition of the complete parts as one tree with bonds

Lemmas 12.7 and 12.8 (tree rule), Theorem 15.20 and Lemma 15.24.

The complete parts of a partial tree (`piecesT`) are joined into one distributed tree by pair nodes, the last child
the unit of `R` at a multiplier position (`joinT`); its value with the lines of `R` is the chain through the parts
(`semA_joinT`). On node numbers (`codedAlphabet`, the numbering `dcode` of the printed trees) the tree is a tree of
bounded tensors whose bond value against the chain of the positions (`chainLeaf`: the product of `R` at a multiplier
position, the right action through the passage at a letter position) is its value with the lines of `R`
(`semB_eq_semA`).

* `DTree.mapNode`, `joinT`, `treeFacts_joinT`, `semA_joinT`.
* `codedAlphabet`, `encN`, `sem_mapNode`, `leafDims_mapNode`, `wf_mapNode`.
* `chainLeaf`, `chainSeg_eq_prodL`, `semB_eq_semA`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Phase (sumCodes)
open scoped BigOperators

namespace DTree

variable {ν ν' : Type}

mutual
/-- **The tree with its node labels mapped.** -/
def mapNode (f : ν → ν') : DTree ν → DTree ν'
  | leaf => leaf
  | node k cs => node (f k) (mapNodeL f cs)
/-- The trees of a list with their node labels mapped. -/
def mapNodeL (f : ν → ν') : List (DTree ν) → List (DTree ν')
  | [] => []
  | c :: cs => mapNode f c :: mapNodeL f cs
end

mutual
/-- Mapping the nodes keeps the leaves. -/
theorem leaves_mapNode (f : ν → ν') : ∀ T : DTree ν, (mapNode f T).leaves = T.leaves
  | leaf => rfl
  | node _ cs => leavesL_mapNodeL f cs
/-- Mapping the nodes of a list keeps the leaves. -/
theorem leavesL_mapNodeL (f : ν → ν') : ∀ cs : List (DTree ν), leavesL (mapNodeL f cs) = leavesL cs
  | [] => rfl
  | c :: cs => by
    change (mapNode f c).leaves + leavesL (mapNodeL f cs) = c.leaves + leavesL cs
    rw [leaves_mapNode f c, leavesL_mapNodeL f cs]
end

/-- Mapping the nodes keeps the length of a list. -/
theorem length_mapNodeL (f : ν → ν') : ∀ cs : List (DTree ν), (mapNodeL f cs).length = cs.length
  | [] => rfl
  | _ :: cs => by simp [mapNodeL, length_mapNodeL f cs]

end DTree

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-! ## The juxtaposition of the complete parts -/

/-- **The juxtaposition of a list of trees** with the types of their leaf positions: pair nodes, the last child the
unit of `R` at a multiplier position. -/
def joinT : List (DTree (DNode R) × List (Option (Fin R.letters))) → DTree (DNode R) × List (Option (Fin R.letters))
  | [] => (DTree.star (R.distAlphabet laws) .cupRoot, [none])
  | A :: As => (.node .pair [A.1, (joinT As).1], A.2 ++ (joinT As).2)

/-- The letters of the joined tree are the word of the parts. -/
theorem joinT_letters : ∀ As : List (DTree (DNode R) × List (Option (Fin R.letters))),
    (R.joinT laws As).2.filterMap id = R.wordL As
  | [] => rfl
  | A :: As => by
    simp only [joinT, List.filterMap_append, joinT_letters As, wordL, List.map_cons, List.flatten_cons]

/-- **The juxtaposition of trees with their facts has the facts.** -/
theorem treeFacts_joinT : ∀ As : List (DTree (DNode R) × List (Option (Fin R.letters))),
    (∀ A ∈ As, R.TreeFacts laws A) → R.TreeFacts laws (R.joinT laws As)
  | [], _ => by
    refine ⟨R.wf_star laws .cupRoot, rfl, rfl, ⟨rfl, trivial, trivial⟩, rfl⟩
  | A :: As, h => by
    obtain ⟨hw, hl, hd, hty, hts⟩ := h A (List.mem_cons_self ..)
    obtain ⟨hw', hl', hd', hty', hts'⟩ := treeFacts_joinT As fun B hB => h B (List.mem_cons_of_mem _ hB)
    refine ⟨⟨rfl, hw, hw', trivial⟩, ?_, ?_, ⟨rfl, hty, hty', trivial⟩, ?_⟩
    · change A.1.leaves + ((R.joinT laws As).1.leaves + 0) = (A.2 ++ (R.joinT laws As).2).length
      rw [hl, hl', List.length_append]
      omega
    · change DTree.leafDims (R.distAlphabet laws) 1 A.1 ++
        (DTree.leafDims (R.distAlphabet laws) 1 (R.joinT laws As).1 ++ []) =
          (A.2 ++ (R.joinT laws As).2).map R.posDim
      rw [hd, hd', List.append_nil, List.map_append]
    · change DTree.leafTypes (R.distAlphabet laws) none A.1 ++
        (DTree.leafTypes (R.distAlphabet laws) none (R.joinT laws As).1 ++ []) =
          (A.2 ++ (R.joinT laws As).2).map some
      rw [hts, hts', List.append_nil, List.map_append]

/-- **The unit of `R` at a multiplier position, with the lines of `R`**, is the identity of the lines. -/
theorem semA_cupRoot (σL σR : ℕ) (hL : σL < R.rdim) :
    R.semA laws (DTree.star (R.distAlphabet laws) .cupRoot) [none] 0 σL σR [] = if σL = σR then 1 else 0 := by
  have hseg : ∀ c μ, R.chainSeg laws [none] [c] σL μ [] = if μ < R.rdim then R.mulCode σL c μ else 0 := by
    intro c μ
    simp only [chainSeg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  change R.semAL laws .cupRoot 0 [] σL σR [some none] [.leaf] [none] [] = _
  rw [semAL]
  change ∑ c ∈ Finset.range R.rdim, ∑ μ ∈ Finset.range R.rdim,
    (if c < R.rdim then R.chainSeg laws [none] [c] σL μ [] else 0) *
      (if μ = σR then R.dCoeff laws .cupRoot 0 [c] else 0) = _
  by_cases hR : σR < R.rdim
  · have hin : ∀ c ∈ Finset.range R.rdim, ∑ μ ∈ Finset.range R.rdim,
        (if c < R.rdim then R.chainSeg laws [none] [c] σL μ [] else 0) *
          (if μ = σR then R.dCoeff laws .cupRoot 0 [c] else 0) =
        R.mulCode σL c σR * R.dCoeff laws .cupRoot 0 [c] := by
      intro c hc
      rw [Finset.sum_eq_single σR (fun μ _ hμ => by simp [hμ]) (fun h => absurd (Finset.mem_range.mpr hR) h)]
      rw [ite_eq_left (Finset.mem_range.mp hc), hseg, ite_eq_left hR, ite_eq_left rfl]
    rw [Finset.sum_congr rfl hin]
    rw [← Fin.sum_univ_eq_sum_range (fun c => R.mulCode σL c σR * R.dCoeff laws .cupRoot 0 [c])]
    have hterm : ∀ c : Fin R.rdim, R.mulCode σL c.val σR * R.dCoeff laws .cupRoot 0 [c.val] =
        R.unit c * R.mul ⟨σL, hL⟩ (c, ⟨σR, hR⟩) := by
      intro c
      simp only [mulCode, dCoeff, regAt, c.isLt, hL, hR, and_self, ↓reduceDIte]
      exact mul_comm _ _
    rw [Finset.sum_congr rfl fun c _ => hterm c, laws.unit_mul]
    by_cases he : σL = σR
    · subst he
      simp
    · rw [ite_eq_right fun h => he (Fin.mk.inj_iff.mp h), ite_eq_right he]
  · rw [Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun μ hμ => by
      have : μ ≠ σR := fun h => hR (h ▸ Finset.mem_range.mp hμ)
      simp [this]]
    rw [ite_eq_right fun (h : σL = σR) => hR (h ▸ hL)]

/-- The chain through trees vanishes at a right line out of range. -/
theorem partsChain_eq_zero_of_ge : ∀ (As : List (DTree (DNode R) × List (Option (Fin R.letters)))) (σL σR : ℕ)
    (xs : List ℕ), σL < R.rdim → R.rdim ≤ σR → R.partsChain laws As σL σR xs = 0
  | [], σL, σR, _, hL, hR => by
    rw [partsChain, ite_eq_right_iff]
    intro h
    omega
  | A :: As, σL, σR, xs, _, hR => by
    rw [partsChain]
    exact Finset.sum_eq_zero fun ν hν => by
      rw [partsChain_eq_zero_of_ge As ν σR _ (Finset.mem_range.mp hν) hR, mul_zero]

/-- **The juxtaposition of trees with the lines of `R`** is the chain through the trees. -/
theorem semA_joinT : ∀ (As : List (DTree (DNode R) × List (Option (Fin R.letters)))) (σL σR : ℕ) (xs : List ℕ),
    (∀ A ∈ As, R.TreeFacts laws A) → σL < R.rdim → xs.length = R.lettersL As →
    R.semA laws (R.joinT laws As).1 (R.joinT laws As).2 0 σL σR xs = R.partsChain laws As σL σR xs
  | [], σL, σR, xs, _, hL, hx => by
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by simpa [lettersL] using hx)
    subst hxs
    rw [partsChain]
    exact R.semA_cupRoot laws σL σR hL
  | A :: As, σL, σR, xs, h, hL, hx => by
    obtain ⟨-, hl, -, -, -⟩ := h A (List.mem_cons_self ..)
    obtain ⟨-, hl', -, -, -⟩ := R.treeFacts_joinT laws As fun B hB => h B (List.mem_cons_of_mem _ hB)
    have hx' : xs.length = R.nLetters A.2 + R.lettersL As := by simpa [lettersL] using hx
    change R.semAL laws .pair 0 [] σL σR [none, none] [A.1, (R.joinT laws As).1]
      (A.2 ++ (R.joinT laws As).2) xs = _
    have htA : (A.2 ++ (R.joinT laws As).2).take A.1.leaves = A.2 := by rw [hl, List.take_left' rfl]
    have hdA : (A.2 ++ (R.joinT laws As).2).drop A.1.leaves = (R.joinT laws As).2 := by
      rw [hl, List.drop_left' rfl]
    simp only [semAL, htA, hdA]
    change ∑ j ∈ Finset.range 1, ∑ μ ∈ Finset.range R.rdim, _ = _
    simp only [Finset.sum_range_one]
    rw [partsChain]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    have htJ : (R.joinT laws As).2.take (R.joinT laws As).1.leaves = (R.joinT laws As).2 := by
      rw [hl', List.take_length]
    have hnJ : R.nLetters (R.joinT laws As).2 = R.lettersL As := by
      rw [nLetters, R.joinT_letters, R.length_wordL]
    have hxd : (xs.drop (R.nLetters A.2)).length = R.lettersL As := by rw [List.length_drop]; omega
    simp only [htJ, hnJ, List.take_of_length_le (le_of_eq hxd)]
    have hz := semA_joinT As μ σR _ (fun B hB => h B (List.mem_cons_of_mem _ hB)) (Finset.mem_range.mp hμ) hxd
    change ∑ j ∈ Finset.range 1, ∑ ν ∈ Finset.range R.rdim,
      R.semA laws (R.joinT laws As).1 (R.joinT laws As).2 j μ ν (xs.drop (R.nLetters A.2)) *
        (if ν = σR then R.dCoeff laws .pair 0 ([] ++ [0] ++ [j]) else 0) = _
    rw [Finset.sum_range_one]
    simp only [List.nil_append, List.singleton_append, dCoeff, ↓reduceIte, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hR
    · exact hz
    · exact (R.partsChain_eq_zero_of_ge laws As μ σR _ (Finset.mem_range.mp hμ) (not_lt.mp hR)).symm

/-! ## Node numbers -/

instance : Nonempty (DNode R) := ⟨.pair⟩

variable {d : ℕ} (pc : R.Perms → Fin d)

/-- **The node type of a node number** (`dcode`). -/
def dNodeOf (n : ℕ) : DNode R := Function.invFun (R.dcode pc) n

/-- Decoding the node code recovers the node. -/
theorem dNodeOf_dcode (hpc : Function.Injective pc) (ν : DNode R) : R.dNodeOf pc (R.dcode pc ν) = ν :=
  Function.leftInverse_invFun (fun _ _ h => R.dcode_inj pc hpc h) ν

/-- **The distributed alphabet on node numbers**: the node types read through `dNodeOf`. -/
abbrev codedAlphabet : DAlphabet L.K where
  edge := Option (Option (Fin R.letters))
  node := Fin (8 * R.dpayBound d)
  dim := R.dEdgeDim
  input n := R.dInput (R.dNodeOf pc n.val)
  outputs n := R.dOutputs (R.dNodeOf pc n.val)
  coeff n := R.dCoeff laws (R.dNodeOf pc n.val)

/-- **The number of a node type.** -/
def encN (ν : DNode R) : Fin (8 * R.dpayBound d) := ⟨R.dcode pc ν, R.dcode_lt pc ν⟩

variable {pc}

/-- The outputs of an encoded node are its outputs. -/
theorem outputs_encN (hpc : Function.Injective pc) (ν : DNode R) :
    (R.codedAlphabet laws pc).outputs (R.encN pc ν) = R.dOutputs ν := by
  simp [encN, R.dNodeOf_dcode pc hpc]

/-- The coefficient of an encoded node is its coefficient. -/
theorem coeff_encN (hpc : Function.Injective pc) (ν : DNode R) :
    (R.codedAlphabet laws pc).coeff (R.encN pc ν) = R.dCoeff laws ν := by
  simp [encN, R.dNodeOf_dcode pc hpc]

mutual
/-- Encoding the nodes of a well-formed tree gives a well-formed tree. -/
theorem wf_mapNode (hpc : Function.Injective pc) : ∀ T : DTree (DNode R), DTree.WF (R.distAlphabet laws) T →
    DTree.WF (R.codedAlphabet laws pc) (T.mapNode (R.encN pc))
  | .leaf, _ => trivial
  | .node ν cs, h => by
    refine ⟨?_, wfL_mapNodeL hpc cs h.2⟩
    rw [R.outputs_encN laws hpc, DTree.length_mapNodeL]
    exact h.1
/-- Encoding the nodes of well-formed trees gives well-formed trees. -/
theorem wfL_mapNodeL (hpc : Function.Injective pc) : ∀ cs : List (DTree (DNode R)),
    DTree.WFL (R.distAlphabet laws) cs → DTree.WFL (R.codedAlphabet laws pc) (DTree.mapNodeL (R.encN pc) cs)
  | [], _ => trivial
  | c :: cs, h => ⟨wf_mapNode hpc c h.1, wfL_mapNodeL hpc cs h.2⟩
end

mutual
/-- Encoding the nodes keeps the leaf dimensions. -/
theorem leafDims_mapNode (hpc : Function.Injective pc) : ∀ (e : ℕ) (T : DTree (DNode R)),
    DTree.leafDims (R.codedAlphabet laws pc) e (T.mapNode (R.encN pc)) = DTree.leafDims (R.distAlphabet laws) e T
  | _, .leaf => rfl
  | _, .node ν cs => by
    change DTree.leafDimsL (R.codedAlphabet laws pc) ((R.codedAlphabet laws pc).outputs (R.encN pc ν))
      (DTree.mapNodeL (R.encN pc) cs) = DTree.leafDimsL (R.distAlphabet laws) (R.dOutputs ν) cs
    rw [R.outputs_encN laws hpc]
    exact leafDimsL_mapNodeL hpc (R.dOutputs ν) cs
/-- Encoding the nodes keeps the leaf dimensions of a list. -/
theorem leafDimsL_mapNodeL (hpc : Function.Injective pc) : ∀ (ts : List (Option (Option (Fin R.letters))))
    (cs : List (DTree (DNode R))),
    DTree.leafDimsL (R.codedAlphabet laws pc) ts (DTree.mapNodeL (R.encN pc) cs) =
      DTree.leafDimsL (R.distAlphabet laws) ts cs
  | [], cs => by cases cs <;> rfl
  | _ :: _, [] => by simp [DTree.leafDimsL, DTree.mapNodeL]
  | t :: ts, c :: cs => by
    change DTree.leafDims (R.codedAlphabet laws pc) (R.dEdgeDim t) (c.mapNode (R.encN pc)) ++
      DTree.leafDimsL (R.codedAlphabet laws pc) ts (DTree.mapNodeL (R.encN pc) cs) = _
    rw [leafDims_mapNode hpc _ c, leafDimsL_mapNodeL hpc ts cs]
    rfl
end

mutual
/-- Encoding the nodes keeps the leaf types. -/
theorem leafTypes_mapNode (hpc : Function.Injective pc) : ∀ (t : Option (Option (Fin R.letters)))
    (T : DTree (DNode R)),
    DTree.leafTypes (R.codedAlphabet laws pc) t (T.mapNode (R.encN pc)) = DTree.leafTypes (R.distAlphabet laws) t T
  | _, .leaf => rfl
  | _, .node ν cs => by
    change DTree.leafTypesL (R.codedAlphabet laws pc) ((R.codedAlphabet laws pc).outputs (R.encN pc ν))
      (DTree.mapNodeL (R.encN pc) cs) = DTree.leafTypesL (R.distAlphabet laws) (R.dOutputs ν) cs
    rw [R.outputs_encN laws hpc]
    exact leafTypesL_mapNodeL hpc (R.dOutputs ν) cs
/-- Encoding the nodes keeps the leaf types of a list. -/
theorem leafTypesL_mapNodeL (hpc : Function.Injective pc) : ∀ (ts : List (Option (Option (Fin R.letters))))
    (cs : List (DTree (DNode R))),
    DTree.leafTypesL (R.codedAlphabet laws pc) ts (DTree.mapNodeL (R.encN pc) cs) =
      DTree.leafTypesL (R.distAlphabet laws) ts cs
  | [], cs => by cases cs <;> rfl
  | _ :: _, [] => by simp [DTree.leafTypesL, DTree.mapNodeL]
  | t :: ts, c :: cs => by
    change DTree.leafTypes (R.codedAlphabet laws pc) t (c.mapNode (R.encN pc)) ++
      DTree.leafTypesL (R.codedAlphabet laws pc) ts (DTree.mapNodeL (R.encN pc) cs) = _
    rw [leafTypes_mapNode hpc t c, leafTypesL_mapNodeL hpc ts cs]
    rfl
end

mutual
/-- Encoding the nodes keeps the semantics. -/
theorem sem_mapNode (hpc : Function.Injective pc) : ∀ (T : DTree (DNode R)) (e : ℕ) (ls : List ℕ),
    DTree.sem (R.codedAlphabet laws pc) (T.mapNode (R.encN pc)) e ls = DTree.sem (R.distAlphabet laws) T e ls
  | .leaf, _, _ => rfl
  | .node ν cs, e, ls => by
    change DTree.semL (R.codedAlphabet laws pc) (R.encN pc ν) e [] ((R.codedAlphabet laws pc).outputs (R.encN pc ν))
      (DTree.mapNodeL (R.encN pc) cs) ls = DTree.semL (R.distAlphabet laws) ν e [] (R.dOutputs ν) cs ls
    rw [R.outputs_encN laws hpc]
    exact semL_mapNodeL hpc ν e [] (R.dOutputs ν) cs ls
/-- Encoding the nodes keeps the semantics of a list. -/
theorem semL_mapNodeL (hpc : Function.Injective pc) (ν : DNode R) (e : ℕ) : ∀ (pre : List ℕ)
    (ts : List (Option (Option (Fin R.letters)))) (cs : List (DTree (DNode R))) (ls : List ℕ),
    DTree.semL (R.codedAlphabet laws pc) (R.encN pc ν) e pre ts (DTree.mapNodeL (R.encN pc) cs) ls =
      DTree.semL (R.distAlphabet laws) ν e pre ts cs ls
  | pre, [], [], ls => by
    change (if ls = [] then (R.codedAlphabet laws pc).coeff (R.encN pc ν) e pre else 0) = _
    rw [R.coeff_encN laws hpc]
    rfl
  | _, [], _ :: _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | pre, t :: ts, c :: cs, ls => by
    change ∑ j ∈ Finset.range (R.dEdgeDim t), DTree.sem (R.codedAlphabet laws pc) (c.mapNode (R.encN pc)) j
        (ls.take (c.mapNode (R.encN pc)).leaves) *
      DTree.semL (R.codedAlphabet laws pc) (R.encN pc ν) e (pre ++ [j]) ts (DTree.mapNodeL (R.encN pc) cs)
        (ls.drop (c.mapNode (R.encN pc)).leaves) = _
    simp only [DTree.leaves_mapNode, sem_mapNode hpc c, semL_mapNodeL hpc ν e _ ts cs]
    rfl
end

/-! ## The chain of the positions as leaf matrices -/

/-- **The matrix of a position of the chain** at its code `c` and its letter code `y`: the product of `R` at a
multiplier position, the right action through the passage of its letter at a letter position. -/
def chainLeaf (o : Option (Fin R.letters)) (y c : ℕ) : Matrix R.Reg R.Reg L.K :=
  Matrix.of fun σL σR => match o with
    | none => R.mulCode σL.val c σR.val
    | some a => R.passCode laws a σL.val y c σR.val

/-- **The letter code at the position `i`**: the code of the letter of the word at the letter position `i`. -/
def letterCodeAt (ts : List (Option (Fin R.letters))) (xs : List ℕ) (i : ℕ) : ℕ :=
  xs.getD (R.nLetters (ts.take i)) 0

/-- Summing over the codes is summing over the code set. -/
theorem sumCodes_eq_codeSet {M : Type} [AddCommMonoid M] :
    ∀ (ds : List ℕ) (f : List ℕ → M), sumCodes ds f = ∑ ls ∈ DTree.codeSet ds, f ls
  | [], f => by rw [DTree.sum_codeSet_nil]; rfl
  | d :: ds, f => by
    rw [DTree.sum_codeSet_cons]
    exact Finset.sum_congr rfl fun c _ => sumCodes_eq_codeSet ds fun cs => f (c :: cs)

/-- **The chain through positions is the product of their leaf matrices.** -/
theorem chainSeg_eq_prodL : ∀ (ts : List (Option (Fin R.letters))) (cs xs : List ℕ) (M : ℕ → ℕ → Matrix R.Reg R.Reg L.K)
    (p : ℕ) (σL σR : R.Reg), cs.length = ts.length → xs.length = R.nLetters ts →
    (∀ i < ts.length, ∀ c, M (p + i) c = R.chainLeaf laws (ts.getD i none) (R.letterCodeAt ts xs i) c) →
    R.chainSeg laws ts cs σL.val σR.val xs = DTree.prodL M p cs σL σR
  | [], [], xs, M, p, σL, σR, _, hx, _ => by
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by simpa [nLetters] using hx)
    subst hxs
    simp [chainSeg, DTree.prodL, Matrix.one_apply, Fin.val_inj]
  | [], _ :: _, _, _, _, _, _, hc, _, _ => by simp at hc
  | _ :: _, [], _, _, _, _, _, hc, _, _ => by simp at hc
  | none :: ts, c :: cs, xs, M, p, σL, σR, hc, hx, hM => by
    have hx' : xs.length = R.nLetters ts := by simpa [nLetters] using hx
    have h0 := hM 0 (by simp) c
    simp only [Nat.add_zero, List.getD_cons_zero] at h0
    rw [chainSeg, DTree.prodL, h0, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [chainSeg_eq_prodL ts cs xs M (p + 1) σ σR (by simpa using hc) hx' fun i hi c' => by
      have := hM (i + 1) (by simp; omega) c'
      rw [show p + (i + 1) = p + 1 + i by omega] at this
      rw [this]
      simp [letterCodeAt, nLetters, List.take_succ_cons]]
    rfl
  | some a :: ts, c :: cs, xs, M, p, σL, σR, hc, hx, hM => by
    obtain ⟨y, xs', rfl⟩ : ∃ y xs', xs = y :: xs' := by
      cases xs with
      | nil => simp [nLetters] at hx
      | cons y xs' => exact ⟨y, xs', rfl⟩
    have hx' : xs'.length = R.nLetters ts := by simpa [nLetters] using hx
    have h0 := hM 0 (by simp) c
    simp only [Nat.add_zero, List.getD_cons_zero, letterCodeAt, List.take_zero] at h0
    rw [chainSeg, DTree.prodL, h0, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [chainSeg_eq_prodL ts cs xs' M (p + 1) σ σR (by simpa using hc) hx' fun i hi c' => by
      have := hM (i + 1) (by simp; omega) c'
      rw [show p + (i + 1) = p + 1 + i by omega] at this
      rw [this]
      simp [letterCodeAt, nLetters, List.take_succ_cons]]
    rfl

/-- **The bond value of the tree on node numbers against the chain of the positions is its value with the lines
of `R`.** -/
theorem semB_eq_semA (hpc : Function.Injective pc) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (d' e : ℕ) (xs : List ℕ) (M : ℕ → ℕ → Matrix R.Reg R.Reg L.K) (p : ℕ) (σL σR : R.Reg)
    (hT : DTree.WF (R.distAlphabet laws) T) (hd : DTree.leafDims (R.distAlphabet laws) d' T = ts.map R.posDim)
    (hx : xs.length = R.nLetters ts)
    (hM : ∀ i < ts.length, ∀ c, M (p + i) c = R.chainLeaf laws (ts.getD i none) (R.letterCodeAt ts xs i) c) :
    DTree.semB (R.codedAlphabet laws pc) M d' (T.mapNode (R.encN pc)) p e σL σR =
      R.semA laws T ts e σL.val σR.val xs := by
  rw [R.semA_eq laws T d' ts e σL.val σR.val xs hT hd hx σL.isLt, sumCodes_eq_codeSet, DTree.semB,
    R.leafDims_mapNode laws hpc, hd, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun ls hls => ?_
  rw [Matrix.smul_apply, smul_eq_mul, R.sem_mapNode laws hpc]
  congr 1
  have hlen : ls.length = ts.length := by rw [DTree.length_of_mem_codeSet _ hls, List.length_map]
  exact (R.chainSeg_eq_prodL laws ts ls xs M p σL σR hlen hx hM).symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
