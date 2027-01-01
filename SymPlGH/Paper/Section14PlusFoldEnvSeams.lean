module

public import SymPlGH.Paper.Section14PlusFoldEnvPlus
public import SymPlGH.Paper.Section14PlusFoldEnvCls
public import SymPlGH.Paper.Section14PlusDiscFold

/-!
# The lengths of the parts of the list of the fold (proof of Lemma 14.36)

The second part printed by `clsDefsP` has one member for every node and every key of a node
(`length_clsDefsC`, `length_clsDefsP`); the third part, the blocks of the entries of the list of the discs
(`plusDiscBlocks`), has `r + 1` members for every entry. So at the programs of the list at the layout, the lengths of
the second and the third part are those the layout counts (`plusLayout_clsLen`, `plusLayout_discLen`: the fields
`hclsLen` and `hdiscLen` of the facts of the fold), when the keys of the second part are as many as the nodes times the
keys of a node and the keys of the discs as many as the entries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Summation
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct SymPlGH SymPlGH.TwoSorted SymPlGH.NativeOwner SymPlGH.Problem.CaiChen

section Lengths

variable {r : ℕ} {Ω K : Type} [Fintype Ω] [Fintype K] {G Nm Off : Type} [Group G] [Fintype G] [MulAction G Nm]
  [Fintype Nm] [Fintype Off] (cls : Ω → K) (station : Off → Ω → Prop) (rep : Off → K → Ω) (lm : ℕ → Nm → Off → Ω → Ω)
  (codeN : Nm → Fin r) (codeG : G → Fin r) (posName : ℕ → ℕ) (posB : ℕ → ℕ → ℕ → ℕ) (offR offD : ℕ → Off → Off)

/-- **The second part has one member for every node and every key of a node.** -/
theorem length_clsDefsC (nodes : List NodeC) (base : ℕ) :
    (clsDefsC cls station rep lm codeN codeG posName posB offR offD nodes base).length =
      nodes.length * Fintype.card (G × Off × Ω × K) := by
  simp [clsDefsC, keysList, List.length_flatMap, List.sum_replicate, Nat.mul_comm]

variable {I : Type} (eI : BitEncoding I)
  (nodesP : Program I (List NodeC) eI (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))))
  (posNameP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB)
  (posBP : Program (I × ((ℕ × ℕ) × ℕ)) ℕ (prodBitEncoding eI (prodBitEncoding (prodBitEncoding NB NB) NB)) NB)
  (offRP offDP : Program ((I × ℕ) × Off) Off (prodBitEncoding (prodBitEncoding eI NB) (finTypeBits Off))
    (finTypeBits Off))
  (leafP : Program ((I × ℕ) × (G × Off × Ω × K)) (List Nm)
    (prodBitEncoding (prodBitEncoding eI NB) (finTypeBits (G × Off × Ω × K))) (listBitEncoding (finTypeBits Nm)))

/-- **The program of the second part prints one member for every node and every key of a node**, at an input whose
program of the names of the leaves reads a matching of the names. -/
theorem length_clsDefsP (x : I) (base : ℕ)
    (hleaf : ∀ Y κ, leafP.run ((x, Y), κ) = leafNames cls lm Y κ) :
    ((clsDefsP cls station rep codeN codeG eI nodesP posNameP posBP offRP offDP leafP).run (x, base)).length =
      (nodesP.run x).length * Fintype.card (G × Off × Ω × K) := by
  rw [clsDefsP_run_eq cls station rep codeN codeG eI nodesP posNameP posBP offRP offDP leafP lm x base hleaf,
    length_clsDefsC]

end Lengths

section Layout

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀} {r : ℕ}
  (idxP : Program (Input D) (List ℕ) (InputBits D) (listBitEncoding natBitEncoding))
  (clsP discP : Program (Input D × ℕ) (FoldDefs r) (prodBitEncoding (InputBits D) NB) (foldDefsBits r))
  (rootIdxP : Program (Input D) ℕ (InputBits D) NB)

omit [Nonempty (Fin q)] in
theorem plusLayoutPrograms_segCls (x : Input D) :
    (plusLayoutPrograms idxP clsP discP rootIdxP).segCls x =
      clsP.run (x, ((plusLayoutPrograms idxP clsP discP rootIdxP).segLab x).length) := by
  simp only [PlusDiscFoldPrograms.segCls, plusLayoutPrograms, Program.identity_run]

omit [Nonempty (Fin q)] in
theorem plusLayoutPrograms_segDisc (x : Input D) :
    (plusLayoutPrograms idxP clsP discP rootIdxP).segDisc x =
      discP.run (x, ((plusLayoutPrograms idxP clsP discP rootIdxP).segLab x).length +
        ((plusLayoutPrograms idxP clsP discP rootIdxP).segCls x).length) := by
  simp only [PlusDiscFoldPrograms.segDisc, plusLayoutPrograms, Program.identity_run]

omit [Nonempty (Fin q)] in
/-- **The length of the second part is the number of its keys** (the field `hclsLen`) when the program of the second
part prints `M` members per node of a list of `N x` nodes and the keys are `N x · M`. -/
theorem plusLayout_clsLen {ClsKey : Type} (clsKeys : Input D → List ClsKey) (N : Input D → ℕ) (M : ℕ)
    (hP : ∀ x B, (clsP.run (x, B)).length = N x * M) (hK : ∀ x, (clsKeys x).length = N x * M) (x : Input D) :
    ((plusLayoutPrograms idxP clsP discP rootIdxP).segCls x).length = (clsKeys x).length := by
  rw [plusLayoutPrograms_segCls, hP, hK]

omit [Nonempty (Fin q)] in
/-- **The length of the third part is `r + 1` per key of the discs** (the field `hdiscLen`) when the program of the
third part prints the blocks of `N x` entries (`plusDiscBlocks`) and the keys of the discs are `N x`. -/
theorem plusLayout_discLen {DiscKey : Type} (discKeys : Input D → List DiscKey) (N : Input D → ℕ)
    (hP : ∀ x B, ∃ (pieces : ℕ → List FramePiece) (dl : ℕ → ℕ),
      discP.run (x, B) = plusDiscBlocks (r := r) B (N x) pieces dl)
    (hK : ∀ x, (discKeys x).length = N x) (x : Input D) :
    ((plusLayoutPrograms idxP clsP discP rootIdxP).segDisc x).length = (discKeys x).length * (r + 1) := by
  rw [plusLayoutPrograms_segDisc]
  obtain ⟨pieces, dl, h⟩ := hP x (((plusLayoutPrograms idxP clsP discP rootIdxP).segLab x).length +
    ((plusLayoutPrograms idxP clsP discP rootIdxP).segCls x).length)
  rw [h, length_plusDiscBlocks, hK]

omit [Nonempty (Fin q)] in
/-- The first part at the layout has the length `clsBase` when its labels are those of the label keys. -/
theorem plusLayout_segLab_length (Ly : PlusFoldLayout (Input D))
    (hidx : ∀ x, idxP.run x = (Ly.labKeys x).map fun k => 2 * Ly.labCode k) (x : Input D) :
    ((plusLayoutPrograms idxP clsP discP rootIdxP).segLab x).length = Ly.clsBase r x := by
  rw [plusLayoutPrograms_segLab, length_labDefs, hidx x, List.length_map]
  rfl

variable {arity : Input D → ℕ} {d : ℕ} (Ly : PlusFoldLayout (Input D))
  (dom : (x : Input D) → (Fin (arity x) → Fin d) → Prop)
  (labMap dirMap : (x : Input D) → ℕ → (Fin (arity x) → Fin d) → Fin r)
  (clsSet : (x : Input D) → Ly.ClsKey → (Fin (arity x) → Fin d) → Prop)
  (discSet : (x : Input D) → Ly.DiscKey → (Fin (arity x) → Fin d) → Prop)

omit [Nonempty (Fin q)] in
/-- **The members of the second part are the relations of the layout there** (the field `hRC`), when the set of every
key is the relation of the segment at its position. -/
theorem plusLayout_RC (relC : (x : Input D) → ℕ → (Fin (arity x) → Fin d) → Prop)
    (hidx : ∀ x, idxP.run x = (Ly.labKeys x).map fun k => 2 * Ly.labCode k)
    (hclsLen : ∀ x, ((plusLayoutPrograms idxP clsP discP rootIdxP).segCls x).length = (Ly.clsKeys x).length)
    (hrel : ∀ x k (hk : k < (Ly.clsKeys x).length), clsSet x (Ly.clsKeys x)[k] = relC x k) (x : Input D) :
    ∀ k < ((plusLayoutPrograms idxP clsP discP rootIdxP).segCls x).length,
      Ly.layoutRel r dom labMap clsSet discSet dirMap x
        (((plusLayoutPrograms idxP clsP discP rootIdxP).segLab x).length + k) = relC x k := by
  intro k hk
  rw [hclsLen x] at hk
  rw [plusLayout_segLab_length idxP clsP discP rootIdxP Ly hidx x,
    show Ly.clsBase r x + k = Ly.clsIdx r x k from rfl, Ly.layoutRel_cls r x hk, hrel x k hk]

omit [Nonempty (Fin q)] in
/-- **The members of the third part are the relations of the layout there** (the field `hRD`), when at every key of
the discs the segment has, at the start of its block of `r + 1`, the set of the key and then its direction classes. -/
theorem plusLayout_RD (relD : (x : Input D) → ℕ → (Fin (arity x) → Fin d) → Prop) (hdir : Ly.nDir = r)
    (hidx : ∀ x, idxP.run x = (Ly.labKeys x).map fun k => 2 * Ly.labCode k)
    (hclsLen : ∀ x, ((plusLayoutPrograms idxP clsP discP rootIdxP).segCls x).length = (Ly.clsKeys x).length)
    (hdiscLen : ∀ x, ((plusLayoutPrograms idxP clsP discP rootIdxP).segDisc x).length =
      (Ly.discKeys x).length * (r + 1))
    (hR : ∀ x t (ht : t < (Ly.discKeys x).length), relD x (t * (r + 1)) = discSet x (Ly.discKeys x)[t])
    (hC : ∀ x t (ht : t < (Ly.discKeys x).length) c, c < r →
      relD x (t * (r + 1) + 1 + c) = fun z => discSet x (Ly.discKeys x)[t] z ∧ (dirMap x t z : ℕ) = c)
    (x : Input D) :
    ∀ k < ((plusLayoutPrograms idxP clsP discP rootIdxP).segDisc x).length,
      Ly.layoutRel r dom labMap clsSet discSet dirMap x
        (((plusLayoutPrograms idxP clsP discP rootIdxP).segLab x).length +
          ((plusLayoutPrograms idxP clsP discP rootIdxP).segCls x).length + k) = relD x k := by
  intro k hk
  rw [hdiscLen x] at hk
  have hpos : 0 < r + 1 := Nat.succ_pos r
  have ht : k / (r + 1) < (Ly.discKeys x).length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
  have hk' : k = k / (r + 1) * (r + 1) + k % (r + 1) := by
    have := Nat.div_add_mod k (r + 1)
    rw [Nat.mul_comm] at this
    omega
  rw [plusLayout_segLab_length idxP clsP discP rootIdxP Ly hidx x, hclsLen x]
  rcases Nat.eq_zero_or_pos (k % (r + 1)) with h0 | h0
  · have e : Ly.clsBase r x + (Ly.clsKeys x).length + k = Ly.discIdx r x (k / (r + 1)) := by
      simp only [PlusFoldLayout.discIdx, PlusFoldLayout.discBase, hdir]
      omega
    rw [e, Ly.layoutRel_disc r x ht, ← hR x _ ht]
    congr 1
    omega
  · have hc : k % (r + 1) - 1 < Ly.nDir := by rw [hdir]; have := Nat.mod_lt k hpos; omega
    have e : Ly.clsBase r x + (Ly.clsKeys x).length + k = Ly.dirIdx r x (k / (r + 1)) (k % (r + 1) - 1) := by
      simp only [PlusFoldLayout.dirIdx, PlusFoldLayout.discIdx, PlusFoldLayout.discBase, hdir]
      omega
    rw [e, Ly.layoutRel_dir r x ht hc, ← hC x _ ht _ (lt_of_lt_of_eq hc hdir)]
    congr 1
    omega

end Layout

end SymPlGH.Paper.Section14Record
