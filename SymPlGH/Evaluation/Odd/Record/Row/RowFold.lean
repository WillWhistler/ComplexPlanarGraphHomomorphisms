module

public import SymPlGH.Evaluation.Odd.Record.TokenWalk
public import SymPlGH.Evaluation.Odd.Record.Row.RowNodes
public import SymPlGH.Evaluation.Summation.FoldDenote

/-!
# The fold of the supports of the rows of the nodes

Lemma 12.9 (at a node of kind O and an arrow column `c` a composition is nonzero exactly
when both children are, and a tensor exactly when the second child is nonzero at `c` and, for the class `H` of `w(c)`,
the first is nonzero at `b_H`), Lemma 12.7, with the classes of the images of the blocks under the selected output
words (Lemma 12.9: at a concatenation `U V`, the union over the classes `H'` of `{V(c) in H'}` and `{U(b_(H')) in H}`).

Every node of the text has a block of definitions: one for its support at every column, then one for the class of the
image of every column under its selected output word, at every class. A composite reads the supports of its arms at the
same column, and its output is that of its second arm; a tensor product reads, over the classes of the image of the
column under the output of its right arm, the support of the right arm at the column and the support of the left arm at
the representative of the class, and its output classes by the same union (`rowBlockC`, `rowBlockT`). A leaf read
through a finite table of its local readings has the block of the unions of the fibres of the readings at which its row
is nonzero, or its output class is the given one (`readBlock`, `denotesAt_readBlock`).

The relations of the blocks of the nodes reached from the root, in postorder (`rowRels`, the arms as in `RowVisit`), are
the relations of the definitions when the supports and the output classes of the composites and the tensor products
satisfy the identities of their blocks and the leaf blocks denote theirs at the root tokens of the leaves
(`denotesAt_siteDefs`; the nodes reached with the first tokens of their subterms, `RowVisitsAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FramePiece FoldDefs DenotesAt)
open EvenProg (SubAt rootAt)

/-! ## The blocks -/

section Blocks

variable {r₀ : ℕ} (nb nC : ℕ) (rep : Fin nC → Fin nb)

/-- The width of the block of a node: a support at every column, an output class at every column and class. -/
abbrev rowWidth : ℕ := nb + nb * nC

/-- The column of an output definition of a block. -/
def outCol (p : Fin (nb * nC)) : Fin nb := ⟨p / nC, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.isLt (Nat.mul_comm nb nC))⟩

/-- The class of an output definition of a block. -/
def outCls (p : Fin (nb * nC)) : Fin nC :=
  ⟨p % nC, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => absurd p.isLt (by simp [h0]))⟩

/-- **The block of a composite** with the blocks of its arms at `bf` and `bg`: at a column the supports of the two arms
at the column; at a column and a class the output class of the second arm. -/
def rowBlockC (bf bg : ℕ) : FoldDefs r₀ :=
  List.ofFn (fun col : Fin nb => ([([], [bf + col, bg + col])], none)) ++
    List.ofFn (fun p : Fin (nb * nC) => ([([], [bg + nb + p])], none))

/-- **The block of a tensor product** with the blocks of its arms at `bf` and `bg`: at a column the union over the
classes `K` of the output class `K` of the right arm at the column, its support there and the support of the left arm
at the representative of `K`; at a column and a class `K` the union over the classes `K'` of the output class `K'` of
the right arm at the column and the output class `K` of the left arm at the representative of `K'`. -/
def rowBlockT (bf bg : ℕ) : FoldDefs r₀ :=
  List.ofFn (fun col : Fin nb =>
      (List.ofFn fun K : Fin nC => (([] : List ℕ), [bg + nb + (col * nC + K), bg + col, bf + rep K]), none)) ++
    List.ofFn (fun p : Fin (nb * nC) =>
      (List.ofFn fun K' : Fin nC => (([] : List ℕ),
        [bg + nb + (outCol nb nC p * nC + K'), bf + nb + (rep K' * nC + outCls nb nC p)]), none))

/-- The comparison block row has the row width. -/
theorem length_rowBlockC (bf bg : ℕ) : (rowBlockC (r₀ := r₀) nb nC bf bg).length = rowWidth nb nC := by
  simp [rowBlockC, rowWidth]

/-- The test block row has the row width. -/
theorem length_rowBlockT (bf bg : ℕ) : (rowBlockT (r₀ := r₀) nb nC rep bf bg).length = rowWidth nb nC := by
  simp [rowBlockT, rowWidth]

/-- The output column of the index `col * nC + K` is `col`. -/
theorem outCol_mk (col : Fin nb) (K : Fin nC) :
    outCol nb nC ⟨col * nC + K, by
      have := col.isLt; have := K.isLt
      calc col * nC + K < col * nC + nC := by omega
        _ = (col + 1) * nC := by ring
        _ ≤ nb * nC := Nat.mul_le_mul_right _ (by omega)⟩ = col := by
  apply Fin.ext
  change (col * nC + K) / nC = col
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := K.isLt; omega), Nat.div_eq_of_lt K.isLt, Nat.zero_add]

/-- The output class of the index `col * nC + K` is `K`. -/
theorem outCls_mk (col : Fin nb) (K : Fin nC) :
    outCls nb nC ⟨col * nC + K, by
      have := col.isLt; have := K.isLt
      calc col * nC + K < col * nC + nC := by omega
        _ = (col + 1) * nC := by ring
        _ ≤ nb * nC := Nat.mul_le_mul_right _ (by omega)⟩ = K := by
  apply Fin.ext
  change (col * nC + K) % nC = K
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt K.isLt]

/-- The index `col * nC + K` is below `nb * nC`. -/
theorem mk_lt (col : Fin nb) (K : Fin nC) : col * nC + K < nb * nC := by
  have := col.isLt; have := K.isLt
  calc col * nC + K < col * nC + nC := by omega
    _ = (col + 1) * nC := by ring
    _ ≤ nb * nC := Nat.mul_le_mul_right _ (by omega)

/-- The comparison block row below `nb` pairs the two block positions. -/
theorem rowBlockC_getElem_lt (bf bg i : ℕ) (h : i < (rowBlockC (r₀ := r₀) nb nC bf bg).length) (hi : i < nb) :
    (rowBlockC (r₀ := r₀) nb nC bf bg)[i] = ([([], [bf + i, bg + i])], none) := by
  simp only [rowBlockC, List.getElem_append, List.length_ofFn, hi, ↓reduceDIte, List.getElem_ofFn]

/-- The comparison block row at or above `nb` refers to the output position. -/
theorem rowBlockC_getElem_ge (bf bg i : ℕ) (h : i < (rowBlockC (r₀ := r₀) nb nC bf bg).length) (hi : nb ≤ i) :
    (rowBlockC (r₀ := r₀) nb nC bf bg)[i] = ([([], [bg + nb + (i - nb)])], none) := by
  have hi' : ¬ i < nb := by omega
  simp only [rowBlockC, List.getElem_append, List.length_ofFn, hi', ↓reduceDIte, List.getElem_ofFn]

/-- The test block row below `nb` lists the output positions of the column. -/
theorem rowBlockT_getElem_lt (bf bg i : ℕ) (h : i < (rowBlockT (r₀ := r₀) nb nC rep bf bg).length) (hi : i < nb) :
    (rowBlockT (r₀ := r₀) nb nC rep bf bg)[i] =
      (List.ofFn fun K : Fin nC => (([] : List ℕ), [bg + nb + (i * nC + K), bg + i, bf + rep K]), none) := by
  simp only [rowBlockT, List.getElem_append, List.length_ofFn, hi, ↓reduceDIte, List.getElem_ofFn]

/-- The test block row at or above `nb` refers to the class of the output. -/
theorem rowBlockT_getElem_ge (bf bg i : ℕ) (h : i < (rowBlockT (r₀ := r₀) nb nC rep bf bg).length) (hi : nb ≤ i)
    (hp : i - nb < nb * nC) :
    (rowBlockT (r₀ := r₀) nb nC rep bf bg)[i] =
      (List.ofFn fun K' : Fin nC => (([] : List ℕ), [bg + nb + (outCol nb nC ⟨i - nb, hp⟩ * nC + K'),
        bf + nb + (rep K' * nC + outCls nb nC ⟨i - nb, hp⟩)]), none) := by
  have hi' : ¬ i < nb := by omega
  simp only [rowBlockT, List.getElem_append, List.length_ofFn, hi', ↓reduceDIte, List.getElem_ofFn]

end Blocks

/-! ## Families of relations agreeing with lists -/

section RelsAt

variable {Z : Type}

/-- **A family of relations agrees with a list from an index on.** -/
def RelsAt (rel : ℕ → Z → Prop) (start : ℕ) (l : List (Z → Prop)) : Prop :=
  ∀ j < l.length, rel (start + j) = l.getD j (fun _ => False)

/-- The relations at a concatenation hold exactly when they hold on both parts. -/
theorem relsAt_append {rel : ℕ → Z → Prop} {start : ℕ} {l₁ l₂ : List (Z → Prop)} :
    RelsAt rel start (l₁ ++ l₂) ↔ RelsAt rel start l₁ ∧ RelsAt rel (start + l₁.length) l₂ := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [h j (by rw [List.length_append]; omega), List.getD_append _ _ _ _ hj]
    · rw [Nat.add_assoc, h (l₁.length + j) (by rw [List.length_append]; omega),
        List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  · rintro ⟨h₁, h₂⟩ j hj
    rw [List.length_append] at hj
    by_cases hj₁ : j < l₁.length
    · rw [h₁ j hj₁, List.getD_append _ _ _ _ hj₁]
    · have e := h₂ (j - l₁.length) (by omega)
      rw [show start + l₁.length + (j - l₁.length) = start + j by omega] at e
      rw [e, List.getD_append_right _ _ _ _ (by omega)]

end RelsAt

/-! ## The relations of the blocks of the nodes -/

section Rels

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} (AL : Z → LiftSelAlg n readers R.Perms H mv)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (nb nC : ℕ)
  (supp : RowVisit S H Z (fun z => (AL z).Sel) d → Fin nb → Z → Prop)
  (outR : RowVisit S H Z (fun z => (AL z).Sel) d → Fin nb → Fin nC → Z → Prop)

/-- **The relations of the block of a node**: its support at every column, then its output class at every column and
class. -/
def blockRels (v : RowVisit S H Z (fun z => (AL z).Sel) d) : List (Z → Prop) :=
  List.ofFn (fun col : Fin nb => supp v col) ++
    List.ofFn (fun p : Fin (nb * nC) => outR v (outCol nb nC p) (outCls nb nC p))

omit [Group H] in
/-- The block relations of a visit have the row width. -/
theorem length_blockRels (v : RowVisit S H Z (fun z => (AL z).Sel) d) :
    (blockRels AL nb nC supp outR v).length = rowWidth nb nC := by
  simp [blockRels, rowWidth]

/-- **The relations of the blocks of the nodes of a subterm read at a site**, in postorder, the arms read as in
`RowVisit`. -/
def rowRelsAux : CExpr S → ℕ → H → (Z → List (Fin d)) → ((z : Z) → (AL z).Sel) → List (Z → Prop)
  | .comp f g, off, ρ, y, σ =>
      if (island (.comp f g) || occReadNode carries f g) = true then
        blockRels AL nb nC supp outR ⟨.comp f g, off, ρ, y, σ⟩
      else rowRelsAux f off ρ (fun z => (y z).take (nVars f)) σ ++
        rowRelsAux g (off + nWord f) ρ (fun z => (y z).drop (nVars f)) (fun z =>
          outOL code act inProgram outP ws (AL z) (HoutL z) f ((y z).take (nVars f)) off ρ
            ((AL z).move 1 (permLift (inProgram f) ρ) (σ z))) ++
        blockRels AL nb nC supp outR ⟨.comp f g, off, ρ, y, σ⟩
  | .tensor f g, off, ρ, y, σ =>
      rowRelsAux f off (permLift (outP g) ρ) (fun z => (y z).take (nVars f)) (fun z =>
          (AL z).move (topCL code act inProgram outP g ((y z).drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) 1)
            (permLift (inProgram f) (permLift (outP g) ρ)) ((AL z).take (inLen ws f) (σ z))) ++
        rowRelsAux g (off + nWord f) ρ (fun z => (y z).drop (nVars f)) (fun z => (AL z).drop (inLen ws f) (σ z)) ++
        blockRels AL nb nC supp outR ⟨.tensor f g, off, ρ, y, σ⟩
  | c, off, ρ, y, σ => blockRels AL nb nC supp outR ⟨c, off, ρ, y, σ⟩

/-- The relations of the blocks of the nodes of the subterm of a node. -/
def rowRels (v : RowVisit S H Z (fun z => (AL z).Sel) d) : List (Z → Prop) :=
  rowRelsAux code act inProgram outP ws AL HoutL carries island nb nC supp outR v.node v.off v.ρ v.y v.σ

/-- The row relations of a composite not read as an island are those of the factors followed by its
block relations. -/
theorem rowRelsAux_comp {f g : CExpr S} (hni : (island (.comp f g) || occReadNode carries f g) = false) (off : ℕ)
    (ρ : H) (y : Z → List (Fin d)) (σ : (z : Z) → (AL z).Sel) :
    rowRelsAux code act inProgram outP ws AL HoutL carries island nb nC supp outR (.comp f g) off ρ y σ =
      rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR ((⟨.comp f g, off, ρ, y, σ⟩ :
          RowVisit S H Z (fun z => (AL z).Sel) d).compL AL f) ++
        rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR ((⟨.comp f g, off, ρ, y, σ⟩ :
          RowVisit S H Z (fun z => (AL z).Sel) d).compR code act inProgram outP ws AL HoutL f g) ++
        blockRels AL nb nC supp outR ⟨.comp f g, off, ρ, y, σ⟩ := by
  rw [rowRelsAux, ite_eq_right (by rw [hni]; exact Bool.false_ne_true)]
  rfl

/-- The row relations of a tensor product are those of the factors followed by its block relations.
-/
theorem rowRelsAux_tensor (f g : CExpr S) (off : ℕ) (ρ : H) (y : Z → List (Fin d)) (σ : (z : Z) → (AL z).Sel) :
    rowRelsAux code act inProgram outP ws AL HoutL carries island nb nC supp outR (.tensor f g) off ρ y σ =
      rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR ((⟨.tensor f g, off, ρ, y, σ⟩ :
          RowVisit S H Z (fun z => (AL z).Sel) d).tensorL code act inProgram outP ws AL f g) ++
        rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR ((⟨.tensor f g, off, ρ, y, σ⟩ :
          RowVisit S H Z (fun z => (AL z).Sel) d).tensorR ws AL f g) ++
        blockRels AL nb nC supp outR ⟨.tensor f g, off, ρ, y, σ⟩ := by
  rw [rowRelsAux]
  rfl

/-- The row relations of an evaluation leaf are its block relations. -/
theorem rowRelsAux_of_isEvalLeaf {c : CExpr S} (hc : IsEvalLeaf carries island c) (off : ℕ) (ρ : H)
    (y : Z → List (Fin d)) (σ : (z : Z) → (AL z).Sel) :
    rowRelsAux code act inProgram outP ws AL HoutL carries island nb nC supp outR c off ρ y σ =
      blockRels AL nb nC supp outR ⟨c, off, ρ, y, σ⟩ := by
  cases c with
  | comp f g => rw [rowRelsAux, ite_eq_left (show (island (.comp f g) || occReadNode carries f g) = true from hc)]
  | tensor f g => exact hc.elim
  | _ => rfl

/-- **The relations of a subterm have a block per node.** -/
theorem length_rowRelsAux : ∀ (c : CExpr S) (off : ℕ) (ρ : H) (y : Z → List (Fin d)) (σ : (z : Z) → (AL z).Sel),
    (rowRelsAux code act inProgram outP ws AL HoutL carries island nb nC supp outR c off ρ y σ).length =
      rowWidth nb nC * evalVisits carries island c
  | .comp f g, off, ρ, y, σ => by
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · rw [rowRelsAux_of_isEvalLeaf code act inProgram outP ws AL HoutL carries island nb nC supp outR
          (show IsEvalLeaf carries island (.comp f g) from hi), length_blockRels,
          evalVisits.eq_1, ite_eq_left hi, Nat.mul_one]
      · have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
        rw [rowRelsAux_comp code act inProgram outP ws AL HoutL carries island nb nC supp outR hni]
        simp only [rowRels, List.length_append, length_blockRels]
        dsimp only [RowVisit.compL, RowVisit.compR]
        rw [length_rowRelsAux f, length_rowRelsAux g, evalVisits.eq_1,
          ite_eq_right (by rw [hni]; exact Bool.false_ne_true)]
        ring
  | .tensor f g, off, ρ, y, σ => by
      rw [rowRelsAux_tensor code act inProgram outP ws AL HoutL carries island nb nC supp outR]
      simp only [rowRels, List.length_append, length_blockRels]
      dsimp only [RowVisit.tensorL, RowVisit.tensorR]
      rw [length_rowRelsAux f, length_rowRelsAux g, evalVisits.eq_2]
      ring
  | .occ _, _, _, _, _ => by rw [rowRelsAux_of_isEvalLeaf code act inProgram outP ws AL HoutL carries island nb nC supp
      outR (by trivial), length_blockRels]; simp [evalVisits]
  | .read _, _, _, _, _ => by rw [rowRelsAux_of_isEvalLeaf code act inProgram outP ws AL HoutL carries island nb nC supp
      outR (by trivial), length_blockRels]; simp [evalVisits]
  | .table _ _ _, _, _, _, _ => by rw [rowRelsAux_of_isEvalLeaf code act inProgram outP ws AL HoutL carries island nb nC
      supp outR (by trivial), length_blockRels]; simp [evalVisits]
  | .identity _, _, _, _, _ => by rw [rowRelsAux_of_isEvalLeaf code act inProgram outP ws AL HoutL carries island nb nC supp
      outR (by trivial), length_blockRels]; simp [evalVisits]
  | .cup _, _, _, _, _ => by rw [rowRelsAux_of_isEvalLeaf code act inProgram outP ws AL HoutL carries island nb nC supp
      outR (by trivial), length_blockRels]; simp [evalVisits]
  | .cap _, _, _, _, _ => by rw [rowRelsAux_of_isEvalLeaf code act inProgram outP ws AL HoutL carries island nb nC supp
      outR (by trivial), length_blockRels]; simp [evalVisits]
  | .select _, _, _, _, _ => by rw [rowRelsAux_of_isEvalLeaf code act inProgram outP ws AL HoutL carries island nb nC supp
      outR (by trivial), length_blockRels]; simp [evalVisits]

omit [Group H] in
/-- The block relations read at a column are the support relation of the column. -/
theorem blockRels_getD_supp (v : RowVisit S H Z (fun z => (AL z).Sel) d) (col : Fin nb) :
    (blockRels AL nb nC supp outR v).getD col (fun _ => False) = supp v col := by
  simp [blockRels, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp : (col : ℕ) < (List.ofFn
    (fun col : Fin nb => supp v col)).length)]

omit [Group H] in
/-- The block relations read at an output position are the output relation of its column and class.
-/
theorem blockRels_getD_out (v : RowVisit S H Z (fun z => (AL z).Sel) d) (p : Fin (nb * nC)) :
    (blockRels AL nb nC supp outR v).getD (nb + p) (fun _ => False) = outR v (outCol nb nC p) (outCls nb nC p) := by
  simp [blockRels, List.getD_eq_getElem?_getD]

/-- The relations of a subterm end with the block of its node. -/
theorem rowRels_eq_append (v : RowVisit S H Z (fun z => (AL z).Sel) d) :
    ∃ X, rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR v =
      X ++ blockRels AL nb nC supp outR v := by
  obtain ⟨c, off, ρ, y, σ⟩ := v
  unfold rowRels
  dsimp only
  cases c with
  | comp f g =>
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · exact ⟨[], by rw [rowRelsAux_of_isEvalLeaf code act inProgram outP ws AL HoutL carries island nb nC supp outR
          (show IsEvalLeaf carries island (.comp f g) from hi), List.nil_append]⟩
      · have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
        exact ⟨_, rowRelsAux_comp code act inProgram outP ws AL HoutL carries island nb nC supp outR hni off ρ y σ⟩
  | tensor f g =>
      exact ⟨_, rowRelsAux_tensor code act inProgram outP ws AL HoutL carries island nb nC supp outR f g off ρ y σ⟩
  | _ => exact ⟨[], List.nil_append _⟩

end Rels

/-! ## The identities of the blocks of the composites and tensor products -/

section BlockDenote

variable {N q r₀ : ℕ} (nb nC : ℕ) (rep : Fin nC → Fin nb) {dom : (Fin N → Fin q) → Prop}
  {lab : ℕ → (Fin N → Fin q) → Fin r₀} {rel : ℕ → (Fin N → Fin q) → Prop}
  {sv sf sg : Fin nb → (Fin N → Fin q) → Prop} {ov of og : Fin nb → Fin nC → (Fin N → Fin q) → Prop}

/-- The relation of the definition `i < nb` of a block is the support at the column `i`, that of `nb + p` the output
class at the column and class of `p`. -/
def BlockRel (B : ℕ) (sv : Fin nb → (Fin N → Fin q) → Prop) (ov : Fin nb → Fin nC → (Fin N → Fin q) → Prop) : Prop :=
  (∀ col : Fin nb, rel (B + col) = sv col) ∧
    ∀ p : Fin (nb * nC), rel (B + nb + p) = ov (outCol nb nC p) (outCls nb nC p)

variable {nb nC} in
/-- A block relation at an output position is the output relation. -/
theorem BlockRel.out {B : ℕ} (h : BlockRel nb nC (rel := rel) B sv ov) (col : Fin nb) (K : Fin nC) :
    rel (B + nb + (col * nC + K)) = ov col K := by
  have e := h.2 ⟨col * nC + K, mk_lt nb nC col K⟩
  rw [outCol_mk, outCls_mk] at e
  exact e

/-- **The identities of the block of a composite** (Lemma 12.9 at a node of kind O): the support of the composite at a
column is the support of both arms there, its output class that of the second arm. -/
theorem denotesAt_rowBlockC {B₀ bf bg : ℕ} (hbf : bf + rowWidth nb nC ≤ B₀) (hbg : bg + rowWidth nb nC ≤ B₀)
    (hB : BlockRel nb nC (rel := rel) B₀ sv ov) (hF : BlockRel nb nC (rel := rel) bf sf of)
    (hG : BlockRel nb nC (rel := rel) bg sg og) (hS : ∀ col z, sv col z ↔ dom z ∧ sf col z ∧ sg col z)
    (hO : ∀ col K z, ov col K z ↔ dom z ∧ og col K z) :
    DenotesAt dom lab B₀ (rowBlockC (r₀ := r₀) nb nC bf bg) rel := by
  have hlen := length_rowBlockC (r₀ := r₀) nb nC bf bg
  unfold rowWidth at hbf hbg hlen
  refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h _ z => ?_, fun i h ref href _ => ?_⟩
  · rcases lt_or_ge i nb with hi | hi
    · rw [rowBlockC_getElem_lt nb nC bf bg i h hi, List.mem_singleton] at hpc
      subst hpc
      refine ⟨rfl, fun j hj => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> omega
    · rw [rowBlockC_getElem_ge nb nC bf bg i h hi, List.mem_singleton] at hpc
      subst hpc
      refine ⟨rfl, fun j hj => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj
      omega
  · rcases lt_or_ge i nb with hi | hi
    · rw [rowBlockC_getElem_lt nb nC bf bg i h hi] at href
      exact absurd href (by simp)
    · rw [rowBlockC_getElem_ge nb nC bf bg i h hi] at href
      exact absurd href (by simp)
  · rcases lt_or_ge i nb with hi | hi
    · have hc : rel (B₀ + i) z ↔ sv ⟨i, hi⟩ z := (congrFun (hB.1 ⟨i, hi⟩) z).to_iff
      have hf : rel (bf + i) z ↔ sf ⟨i, hi⟩ z := (congrFun (hF.1 ⟨i, hi⟩) z).to_iff
      have hg : rel (bg + i) z ↔ sg ⟨i, hi⟩ z := (congrFun (hG.1 ⟨i, hi⟩) z).to_iff
      rw [hc, rowBlockC_getElem_lt nb nC bf bg i h hi]
      simp only [exists_eq_left, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hf, hg]
      exact hS ⟨i, hi⟩ z
    · have hp : i - nb < nb * nC := by omega
      have hc : rel (B₀ + i) z ↔ ov (outCol nb nC ⟨i - nb, hp⟩) (outCls nb nC ⟨i - nb, hp⟩) z := by
        rw [show B₀ + i = B₀ + nb + (i - nb) by omega]
        exact (congrFun (hB.2 ⟨i - nb, hp⟩) z).to_iff
      have hg : rel (bg + nb + (i - nb)) z ↔ og (outCol nb nC ⟨i - nb, hp⟩) (outCls nb nC ⟨i - nb, hp⟩) z :=
        (congrFun (hG.2 ⟨i - nb, hp⟩) z).to_iff
      rw [hc, rowBlockC_getElem_ge nb nC bf bg i h hi]
      simp only [exists_eq_left, List.mem_cons, List.not_mem_nil, or_false, forall_eq, hg]
      exact hO _ _ z
  · rcases lt_or_ge i nb with hi | hi
    · rw [rowBlockC_getElem_lt nb nC bf bg i h hi] at href
      exact absurd href (by simp)
    · rw [rowBlockC_getElem_ge nb nC bf bg i h hi] at href
      exact absurd href (by simp)

/-- **The identities of the block of a tensor product** (Lemma 14.36): the support of the tensor product
at a column is the union over the classes `K` of the image of the column under the output of the right arm, of the
support of the right arm at the column and of the left arm at the representative of `K`; its output class `K` at the
column is the union over the classes `K'` of the image under the right arm of the class `K` of the image of the
representative of `K'` under the left arm (Section 12). -/
theorem denotesAt_rowBlockT {B₀ bf bg : ℕ} (hbf : bf + rowWidth nb nC ≤ B₀) (hbg : bg + rowWidth nb nC ≤ B₀)
    (hB : BlockRel nb nC (rel := rel) B₀ sv ov) (hF : BlockRel nb nC (rel := rel) bf sf of)
    (hG : BlockRel nb nC (rel := rel) bg sg og)
    (hS : ∀ col z, sv col z ↔ dom z ∧ ∃ K, og col K z ∧ sg col z ∧ sf (rep K) z)
    (hO : ∀ col K z, ov col K z ↔ dom z ∧ ∃ K', og col K' z ∧ of (rep K') K z) :
    DenotesAt dom lab B₀ (rowBlockT (r₀ := r₀) nb nC rep bf bg) rel := by
  have hlen := length_rowBlockT (r₀ := r₀) nb nC rep bf bg
  unfold rowWidth at hbf hbg hlen
  refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h _ z => ?_, fun i h ref href _ => ?_⟩
  · rcases lt_or_ge i nb with hi | hi
    · rw [rowBlockT_getElem_lt nb nC rep bf bg i h hi, List.mem_ofFn] at hpc
      obtain ⟨K, rfl⟩ := hpc
      refine ⟨rfl, fun j hj => ?_⟩
      have hK := mk_lt nb nC ⟨i, hi⟩ K
      have hr := (rep K).isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj hK
      rcases hj with rfl | rfl | rfl <;> omega
    · have hp : i - nb < nb * nC := by omega
      rw [rowBlockT_getElem_ge nb nC rep bf bg i h hi hp, List.mem_ofFn] at hpc
      obtain ⟨K', rfl⟩ := hpc
      refine ⟨rfl, fun j hj => ?_⟩
      have h₁ := mk_lt nb nC (outCol nb nC ⟨i - nb, hp⟩) K'
      have h₂ := mk_lt nb nC (rep K') (outCls nb nC ⟨i - nb, hp⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> omega
  · rcases lt_or_ge i nb with hi | hi
    · rw [rowBlockT_getElem_lt nb nC rep bf bg i h hi] at href
      exact absurd href (by simp)
    · rw [rowBlockT_getElem_ge nb nC rep bf bg i h hi (by omega)] at href
      exact absurd href (by simp)
  · rcases lt_or_ge i nb with hi | hi
    · have hc : rel (B₀ + i) z ↔ sv ⟨i, hi⟩ z := (congrFun (hB.1 ⟨i, hi⟩) z).to_iff
      have hog : ∀ K : Fin nC, rel (bg + nb + (i * nC + K)) z ↔ og ⟨i, hi⟩ K z :=
        fun K => (congrFun (hG.out ⟨i, hi⟩ K) z).to_iff
      have hg : rel (bg + i) z ↔ sg ⟨i, hi⟩ z := (congrFun (hG.1 ⟨i, hi⟩) z).to_iff
      have hf : ∀ K : Fin nC, rel (bf + rep K) z ↔ sf (rep K) z := fun K => (congrFun (hF.1 (rep K)) z).to_iff
      rw [hc, rowBlockT_getElem_lt nb nC rep bf bg i h hi]
      simp only [List.mem_ofFn, exists_exists_eq_and, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, hog, hg, hf]
      exact hS ⟨i, hi⟩ z
    · have hp : i - nb < nb * nC := by omega
      have hc : rel (B₀ + i) z ↔ ov (outCol nb nC ⟨i - nb, hp⟩) (outCls nb nC ⟨i - nb, hp⟩) z := by
        rw [show B₀ + i = B₀ + nb + (i - nb) by omega]
        exact (congrFun (hB.2 ⟨i - nb, hp⟩) z).to_iff
      have hog : ∀ K' : Fin nC, rel (bg + nb + (outCol nb nC ⟨i - nb, hp⟩ * nC + K')) z ↔
          og (outCol nb nC ⟨i - nb, hp⟩) K' z := fun K' => (congrFun (hG.out _ K') z).to_iff
      have hof : ∀ K' : Fin nC, rel (bf + nb + (rep K' * nC + outCls nb nC ⟨i - nb, hp⟩)) z ↔
          of (rep K') (outCls nb nC ⟨i - nb, hp⟩) z := fun K' => (congrFun (hF.out _ _) z).to_iff
      rw [hc, rowBlockT_getElem_ge nb nC rep bf bg i h hi hp]
      simp only [List.mem_ofFn, exists_exists_eq_and, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, hog, hof]
      exact hO _ _ z
  · rcases lt_or_ge i nb with hi | hi
    · rw [rowBlockT_getElem_lt nb nC rep bf bg i h hi] at href
      exact absurd href (by simp)
    · rw [rowBlockT_getElem_ge nb nC rep bf bg i h hi (by omega)] at href
      exact absurd href (by simp)

end BlockDenote

/-! ## The relations of the definitions of the nodes -/

/-! ## The nodes reached with their first tokens -/

section VisitTokens

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} (AL : Z → LiftSelAlg n readers R.Perms H mv)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **The nodes reached from a root with the first tokens of their subterms** (`RowVisits`, the tokens of the root
numbered from `0`): the first arm of a node starts at its first token, the second arm after the tokens of the first. -/
inductive RowVisitsAt (v₀ : RowVisit S H Z (fun z => (AL z).Sel) d) :
    RowVisit S H Z (fun z => (AL z).Sel) d → ℕ → Prop
  | root : RowVisitsAt v₀ v₀ 0
  | compL {v : RowVisit S H Z (fun z => (AL z).Sel) d} {f g : CExpr S} {q : ℕ} : RowVisitsAt v₀ v q →
      v.node = .comp f g → (island (.comp f g) || occReadNode carries f g) = false → RowVisitsAt v₀ (v.compL AL f) q
  | compR {v : RowVisit S H Z (fun z => (AL z).Sel) d} {f g : CExpr S} {q : ℕ} : RowVisitsAt v₀ v q →
      v.node = .comp f g → (island (.comp f g) || occReadNode carries f g) = false →
        RowVisitsAt v₀ (v.compR code act inProgram outP ws AL HoutL f g) (q + f.tokens.length)
  | tensorL {v : RowVisit S H Z (fun z => (AL z).Sel) d} {f g : CExpr S} {q : ℕ} : RowVisitsAt v₀ v q →
      v.node = .tensor f g → RowVisitsAt v₀ (v.tensorL code act inProgram outP ws AL f g) q
  | tensorR {v : RowVisit S H Z (fun z => (AL z).Sel) d} {f g : CExpr S} {q : ℕ} : RowVisitsAt v₀ v q →
      v.node = .tensor f g → RowVisitsAt v₀ (v.tensorR ws AL f g) (q + f.tokens.length)

variable {code act inProgram outP ws AL HoutL carries island}

/-- A node reached with its first token is reached. -/
theorem RowVisitsAt.row_visits {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (h : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) :
    RowVisits code act inProgram outP ws AL HoutL carries island v₀ v := by
  induction h with
  | root => exact RowVisits.root
  | compL _ hn hi ih => exact RowVisits.compL ih hn hi
  | compR _ hn hi ih => exact RowVisits.compR ih hn hi
  | tensorL _ hn ih => exact RowVisits.tensorL ih hn
  | tensorR _ hn ih => exact RowVisits.tensorR ih hn

/-- **The subterm of a node reached with its first token sits at that token** of the root. -/
theorem RowVisitsAt.subAt {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (h : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) : ∃ vb, SubAt v₀.node 0 0 v.node q vb := by
  induction h with
  | root => exact ⟨0, SubAt.refl⟩
  | compL _ hn _ ih =>
      obtain ⟨vb, hs⟩ := ih
      rw [hn] at hs
      exact ⟨vb, SubAt.compL hs⟩
  | compR _ hn _ ih =>
      obtain ⟨vb, hs⟩ := ih
      rw [hn] at hs
      exact ⟨_, SubAt.compR hs⟩
  | tensorL _ hn ih =>
      obtain ⟨vb, hs⟩ := ih
      rw [hn] at hs
      exact ⟨vb, SubAt.tens_l hs⟩
  | tensorR _ hn ih =>
      obtain ⟨vb, hs⟩ := ih
      rw [hn] at hs
      exact ⟨_, SubAt.tens_r hs⟩

end VisitTokens

section SiteDenote

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {N q r₀ : ℕ} (AL : (Fin N → Fin q) → LiftSelAlg n readers R.Perms H mv)
  (HoutL : (z : Fin N → Fin q) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (nb nC : ℕ) (rep : Fin nC → Fin nb)
  (supp : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d → Fin nb → (Fin N → Fin q) → Prop)
  (outR : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d → Fin nb → Fin nC → (Fin N → Fin q) → Prop)
  {dom : (Fin N → Fin q) → Prop} {lab : ℕ → (Fin N → Fin q) → Fin r₀} {rel : ℕ → (Fin N → Fin q) → Prop}

omit [Group H] in
/-- The relations of a block placed at an index are its supports and output classes there. -/
theorem blockRel_of_relsAt_blockRels (v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d) {B : ℕ}
    (h : RelsAt rel B (blockRels AL nb nC supp outR v)) : BlockRel nb nC (rel := rel) B (supp v) (outR v) := by
  have hlen := length_blockRels AL nb nC supp outR v
  unfold rowWidth at hlen
  refine ⟨fun col => ?_, fun p => ?_⟩
  · have := col.isLt
    rw [h col (by omega), blockRels_getD_supp]
  · have := p.isLt
    rw [Nat.add_assoc, h (nb + p) (by omega), blockRels_getD_out]

/-- The relations of the subterm of a node placed at an index end with its block. -/
theorem blockRel_of_relsAt_rowRels (v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d) {start : ℕ}
    (h : RelsAt rel start (rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR v)) :
    BlockRel nb nC (rel := rel)
      (start + (rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR v).length - rowWidth nb nC)
      (supp v) (outR v) := by
  obtain ⟨X, hX⟩ := rowRels_eq_append code act inProgram outP ws AL HoutL carries island nb nC supp outR v
  rw [hX] at h ⊢
  rw [List.length_append, length_blockRels, show start + (X.length + rowWidth nb nC) - rowWidth nb nC =
    start + X.length by omega]
  exact blockRel_of_relsAt_blockRels AL nb nC supp outR v (relsAt_append.mp h).2

variable (blkL : CExpr S → ℕ → ℕ → H → H → FoldDefs r₀) (v₀ : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d)

/-- **The relations of the definitions of the nodes reached from a root** (Lemma 14.36): when the
supports and the output
classes of the composites and the tensor products satisfy the identities of their blocks with those of their arms, and
the leaf blocks denote the supports and the output classes of the leaves, the definitions of the subterm of every node
reached from the root, placed where the relations of its blocks are, after the index `L`, denote them. -/
theorem denotesAt_siteDefs (L : ℕ) (hlenL : ∀ c t off ρ s, (blkL c t off ρ s).length = rowWidth nb nC)
    (hleaf : ∀ v t, RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v t → IsEvalLeaf carries island v.node →
      ∀ s B, L ≤ B → BlockRel nb nC (rel := rel) B (supp v) (outR v) →
        DenotesAt dom lab B (blkL v.node (rootAt t v.node) v.off v.ρ s) rel)
    (hcomp : ∀ v f g, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → v.node = .comp f g →
      (island (.comp f g) || occReadNode carries f g) = false → ∀ col z,
        supp v col z ↔ dom z ∧ supp (v.compL AL f) col z ∧ supp (v.compR code act inProgram outP ws AL HoutL f g) col z)
    (hcompO : ∀ v f g, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → v.node = .comp f g →
      (island (.comp f g) || occReadNode carries f g) = false → ∀ col K z,
        outR v col K z ↔ dom z ∧ outR (v.compR code act inProgram outP ws AL HoutL f g) col K z)
    (htens : ∀ v f g, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → v.node = .tensor f g → ∀ col z,
      supp v col z ↔ dom z ∧ ∃ K, outR (v.tensorR ws AL f g) col K z ∧ supp (v.tensorR ws AL f g) col z ∧
        supp (v.tensorL code act inProgram outP ws AL f g) (rep K) z)
    (htensO : ∀ v f g, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → v.node = .tensor f g →
      ∀ col K z, outR v col K z ↔ dom z ∧ ∃ K', outR (v.tensorR ws AL f g) col K' z ∧
        outR (v.tensorL code act inProgram outP ws AL f g) (rep K') K z) :
    ∀ (c : CExpr S) (v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d) (t : ℕ),
      RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v t → v.node = c → ∀ (s : H) (start : ℕ),
        L ≤ start → RelsAt rel start (rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR v) →
        DenotesAt dom lab start (siteDefs (rowWidth nb nC) inProgram outP carries island
          (fun _ _ _ _ bf bg => rowBlockC nb nC bf bg) (fun _ _ _ _ bf bg => rowBlockT nb nC rep bf bg) blkL c t v.off
          v.ρ s start) rel := by
  have hlenC : ∀ (c : CExpr S) (off : ℕ) (ρ s : H) bf bg,
      ((fun _ _ _ _ bf bg => rowBlockC nb nC bf bg : CExpr S → ℕ → H → H → ℕ → ℕ → FoldDefs r₀) c off ρ s bf
        bg).length = rowWidth nb nC := fun _ _ _ _ bf bg => length_rowBlockC nb nC bf bg
  have hlenT : ∀ (c : CExpr S) (off : ℕ) (ρ s : H) bf bg,
      ((fun _ _ _ _ bf bg => rowBlockT nb nC rep bf bg : CExpr S → ℕ → H → H → ℕ → ℕ → FoldDefs r₀) c off ρ s bf
        bg).length = rowWidth nb nC := fun _ _ _ _ bf bg => length_rowBlockT nb nC rep bf bg
  have leaf : ∀ v t, RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v t →
      IsEvalLeaf carries island v.node → ∀ (s : H) (start : ℕ), L ≤ start →
        RelsAt rel start (rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR v) →
        DenotesAt dom lab start (siteDefs (rowWidth nb nC) inProgram outP carries island
          (fun _ _ _ _ bf bg => rowBlockC nb nC bf bg) (fun _ _ _ _ bf bg => rowBlockT nb nC rep bf bg) blkL v.node
          t v.off v.ρ s start) rel := by
    intro v t hv hl s start hL hrels
    rw [siteDefs_of_isEvalLeaf _ _ _ _ _ _ _ _ hl]
    refine hleaf v t hv hl s start hL ?_
    have hb := blockRel_of_relsAt_rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR v hrels
    have hlen : (rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR v).length = rowWidth nb nC := by
      unfold rowRels
      rw [rowRelsAux_of_isEvalLeaf code act inProgram outP ws AL HoutL carries island nb nC supp outR hl, length_blockRels]
    rwa [hlen, Nat.add_sub_cancel] at hb
  have hW : ∀ c : CExpr S, rowWidth nb nC ≤ rowWidth nb nC * evalVisits carries island c :=
    fun c => Nat.le_mul_of_pos_right _ (one_le_evalVisits carries island c)
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro v t hv hc s start hL hrels
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · rw [← hc]
        exact leaf v t hv (by rw [hc]; exact hi) s start hL hrels
      have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
      have e : rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR v =
          rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR (v.compL AL f) ++
            rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR
              (v.compR code act inProgram outP ws AL HoutL f g) ++ blockRels AL nb nC supp outR v := by
        obtain ⟨c', off, ρ, y, σ⟩ := v
        dsimp only at hc
        subst hc
        exact rowRelsAux_comp code act inProgram outP ws AL HoutL carries island nb nC supp outR hni off ρ y σ
      rw [e] at hrels
      obtain ⟨hFG, hB⟩ := relsAt_append.mp hrels
      obtain ⟨hF, hG⟩ := relsAt_append.mp hFG
      have hrF : (rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR (v.compL AL f)).length =
          rowWidth nb nC * evalVisits carries island f :=
        length_rowRelsAux code act inProgram outP ws AL HoutL carries island nb nC supp outR f _ _ _ _
      have hrG : (rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR
          (v.compR code act inProgram outP ws AL HoutL f g)).length = rowWidth nb nC * evalVisits carries island g :=
        length_rowRelsAux code act inProgram outP ws AL HoutL carries island nb nC supp outR g _ _ _ _
      have bF := blockRel_of_relsAt_rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR _ hF
      have bG := blockRel_of_relsAt_rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR _ hG
      have bB := blockRel_of_relsAt_blockRels AL nb nC supp outR v hB
      rw [hrF] at bF
      rw [hrF, hrG] at bG
      rw [List.length_append, hrF, hrG] at bB
      rw [siteDefs_comp _ _ _ _ _ _ _ _ hni]
      unfold armsDefsG
      refine DenotesAt.append (DenotesAt.append ?_ ?_) ?_
      · exact ihf _ _ (RowVisitsAt.compL hv hc hni) rfl s start hL hF
      · rw [length_siteDefs _ _ _ _ _ _ _ _ hlenC hlenT hlenL]
        rw [hrF] at hG
        exact ihg _ _ (RowVisitsAt.compR hv hc hni) rfl 1 _ (by omega) hG
      · rw [List.length_append, length_siteDefs _ _ _ _ _ _ _ _ hlenC hlenT hlenL,
          length_siteDefs _ _ _ _ _ _ _ _ hlenC hlenT hlenL]
        have := hW f
        have := hW g
        exact denotesAt_rowBlockC nb nC (by omega) (by omega) bB bF bG (hcomp v f g hv.row_visits hc hni)
          (hcompO v f g hv.row_visits hc hni)
  | tensor f g ihf ihg =>
      intro v t hv hc s start hL hrels
      have e : rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR v =
          rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR
              (v.tensorL code act inProgram outP ws AL f g) ++
            rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR (v.tensorR ws AL f g) ++
              blockRels AL nb nC supp outR v := by
        obtain ⟨c', off, ρ, y, σ⟩ := v
        dsimp only at hc
        subst hc
        exact rowRelsAux_tensor code act inProgram outP ws AL HoutL carries island nb nC supp outR f g off ρ y σ
      rw [e] at hrels
      obtain ⟨hFG, hB⟩ := relsAt_append.mp hrels
      obtain ⟨hF, hG⟩ := relsAt_append.mp hFG
      have hrF : (rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR
          (v.tensorL code act inProgram outP ws AL f g)).length = rowWidth nb nC * evalVisits carries island f :=
        length_rowRelsAux code act inProgram outP ws AL HoutL carries island nb nC supp outR f _ _ _ _
      have hrG : (rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR
          (v.tensorR ws AL f g)).length = rowWidth nb nC * evalVisits carries island g :=
        length_rowRelsAux code act inProgram outP ws AL HoutL carries island nb nC supp outR g _ _ _ _
      have bF := blockRel_of_relsAt_rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR _ hF
      have bG := blockRel_of_relsAt_rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR _ hG
      have bB := blockRel_of_relsAt_blockRels AL nb nC supp outR v hB
      rw [hrF] at bF
      rw [hrF, hrG] at bG
      rw [List.length_append, hrF, hrG] at bB
      rw [siteDefs_tensor]
      unfold armsDefsG
      refine DenotesAt.append (DenotesAt.append ?_ ?_) ?_
      · exact ihf _ _ (RowVisitsAt.tensorL hv hc) rfl _ start hL hF
      · rw [length_siteDefs _ _ _ _ _ _ _ _ hlenC hlenT hlenL]
        rw [hrF] at hG
        exact ihg _ _ (RowVisitsAt.tensorR hv hc) rfl s _ (by omega) hG
      · rw [List.length_append, length_siteDefs _ _ _ _ _ _ _ _ hlenC hlenT hlenL,
          length_siteDefs _ _ _ _ _ _ _ _ hlenC hlenT hlenL]
        have := hW f
        have := hW g
        exact denotesAt_rowBlockT nb nC rep (by omega) (by omega) bB bF bG (htens v f g hv.row_visits hc)
          (htensO v f g hv.row_visits hc)
  | _ =>
      intro v t hv hc s start hL hrels
      rw [← hc]
      exact leaf v t hv (by rw [hc]; trivial) s start hL hrels

/-- **Every relation of the blocks of the nodes reached from a root** is the support of a reached node at a column or
its output class at a column and a class. -/
theorem mem_rowRels : ∀ (c : CExpr S) (v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d),
    RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → v.node = c →
      ∀ P ∈ rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR v,
        (∃ v' col, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v' ∧ P = supp v' col) ∨
          ∃ v' col K, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v' ∧ P = outR v' col K := by
  have hblock : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v →
      ∀ P ∈ blockRels AL nb nC supp outR v,
        (∃ v' col, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v' ∧ P = supp v' col) ∨
          ∃ v' col K, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v' ∧ P = outR v' col K := by
    intro v hv P hP
    simp only [blockRels, List.mem_append, List.mem_ofFn] at hP
    rcases hP with ⟨col, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨v, col, hv, rfl⟩
    · exact Or.inr ⟨v, _, _, hv, rfl⟩
  have leaf : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → IsEvalLeaf carries island v.node →
      ∀ P ∈ rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR v,
        (∃ v' col, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v' ∧ P = supp v' col) ∨
          ∃ v' col K, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v' ∧ P = outR v' col K := by
    intro v hv hl P hP
    have e : rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR v =
        blockRels AL nb nC supp outR v :=
      rowRelsAux_of_isEvalLeaf code act inProgram outP ws AL HoutL carries island nb nC supp outR hl v.off v.ρ v.y v.σ
    rw [e] at hP
    exact hblock v hv P hP
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro v hv hc P hP
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · exact leaf v hv (by rw [hc]; exact hi) P hP
      have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
      have e : rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR v =
          rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR (v.compL AL f) ++
            rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR
              (v.compR code act inProgram outP ws AL HoutL f g) ++ blockRels AL nb nC supp outR v := by
        obtain ⟨c', off, ρ, y, σ⟩ := v
        dsimp only at hc
        subst hc
        exact rowRelsAux_comp code act inProgram outP ws AL HoutL carries island nb nC supp outR hni off ρ y σ
      rw [e] at hP
      simp only [List.mem_append] at hP
      rcases hP with (hP | hP) | hP
      · exact ihf _ (RowVisits.compL hv hc hni) rfl P hP
      · exact ihg _ (RowVisits.compR hv hc hni) rfl P hP
      · exact hblock v hv P hP
  | tensor f g ihf ihg =>
      intro v hv hc P hP
      have e : rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR v =
          rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR
              (v.tensorL code act inProgram outP ws AL f g) ++
            rowRels code act inProgram outP ws AL HoutL carries island nb nC supp outR (v.tensorR ws AL f g) ++
              blockRels AL nb nC supp outR v := by
        obtain ⟨c', off, ρ, y, σ⟩ := v
        dsimp only at hc
        subst hc
        exact rowRelsAux_tensor code act inProgram outP ws AL HoutL carries island nb nC supp outR f g off ρ y σ
      rw [e] at hP
      simp only [List.mem_append] at hP
      rcases hP with (hP | hP) | hP
      · exact ihf _ (RowVisits.tensorL hv hc) rfl P hP
      · exact ihg _ (RowVisits.tensorR hv hc) rfl P hP
      · exact hblock v hv P hP
  | _ =>
      intro v hv hc P hP
      exact leaf v hv (by rw [hc]; trivial) P hP

/-- **The definitions of the nodes are unions** when the leaf blocks are. -/
theorem siteDefs_unions (hL : ∀ c t off ρ s, ∀ df ∈ blkL c t off ρ s, df.2 = none) :
    ∀ (c : CExpr S) (t off : ℕ) (ρ s : H) (start : ℕ),
      ∀ df ∈ siteDefs (rowWidth nb nC) inProgram outP carries island (fun _ _ _ _ bf bg => rowBlockC nb nC bf bg)
        (fun _ _ _ _ bf bg => rowBlockT nb nC rep bf bg) blkL c t off ρ s start, df.2 = none := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro t off ρ s start df hdf
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · rw [siteDefs_comp_of_island _ _ _ _ _ _ _ _ hi] at hdf
        exact hL _ _ _ _ _ df hdf
      have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
      rw [siteDefs_comp _ _ _ _ _ _ _ _ hni] at hdf
      unfold armsDefsG at hdf
      simp only [List.mem_append] at hdf
      rcases hdf with (hdf | hdf) | hdf
      · exact ihf _ _ _ _ _ df hdf
      · exact ihg _ _ _ _ _ df hdf
      · simp only [rowBlockC, List.mem_append, List.mem_ofFn] at hdf
        rcases hdf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  | tensor f g ihf ihg =>
      intro t off ρ s start df hdf
      rw [siteDefs_tensor] at hdf
      unfold armsDefsG at hdf
      simp only [List.mem_append] at hdf
      rcases hdf with (hdf | hdf) | hdf
      · exact ihf _ _ _ _ _ df hdf
      · exact ihg _ _ _ _ _ df hdf
      · simp only [rowBlockT, List.mem_append, List.mem_ofFn] at hdf
        rcases hdf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  | _ =>
      intro t off ρ s start df hdf
      rw [siteDefs_of_isEvalLeaf _ _ _ _ _ _ _ _ (by trivial)] at hdf
      exact hL _ _ _ _ _ df hdf

end SiteDenote


/-! ## The blocks of the leaves read through finite tables -/

section ReadBlocks

variable {N q r₀ : ℕ} (nb nC : ℕ) {A : Type} {dom : (Fin N → Fin q) → Prop} {lab : ℕ → (Fin N → Fin q) → Fin r₀}
  {rel : ℕ → (Fin N → Fin q) → Prop}

/-- **The block of a leaf read through a finite table** (Lemma 12.9 at a node of kind F): at a column the union of the
pieces of the listed values of the local reading at which the row of the leaf is nonzero there; at a column and a class
the union of those at which the image of the column under the selected output word lies in the class. -/
def readBlock (vals : List A) (piece : A → FramePiece) (sb : A → Fin nb → Bool) (ob : A → Fin nb → Fin nC → Bool) :
    FoldDefs r₀ :=
  List.ofFn (fun col : Fin nb => ((vals.filter fun a => sb a col).map piece, none)) ++
    List.ofFn (fun p : Fin (nb * nC) => ((vals.filter fun a => ob a (outCol nb nC p) (outCls nb nC p)).map piece, none))

/-- The read block has the row width. -/
theorem length_readBlock (vals : List A) (piece : A → FramePiece) (sb : A → Fin nb → Bool)
    (ob : A → Fin nb → Fin nC → Bool) : (readBlock (r₀ := r₀) nb nC vals piece sb ob).length = rowWidth nb nC := by
  simp [readBlock, rowWidth]

/-- The read block below `nb` lists the pieces of the values supported at the column. -/
theorem readBlock_getElem_lt (vals : List A) (piece : A → FramePiece) (sb : A → Fin nb → Bool)
    (ob : A → Fin nb → Fin nC → Bool) (i : ℕ) (h : i < (readBlock (r₀ := r₀) nb nC vals piece sb ob).length)
    (hi : i < nb) :
    (readBlock (r₀ := r₀) nb nC vals piece sb ob)[i] = ((vals.filter fun a => sb a ⟨i, hi⟩).map piece, none) := by
  simp only [readBlock, List.getElem_append, List.length_ofFn, hi, ↓reduceDIte, List.getElem_ofFn]

/-- The read block at or above `nb` lists the pieces of the values with the output there. -/
theorem readBlock_getElem_ge (vals : List A) (piece : A → FramePiece) (sb : A → Fin nb → Bool)
    (ob : A → Fin nb → Fin nC → Bool) (i : ℕ) (h : i < (readBlock (r₀ := r₀) nb nC vals piece sb ob).length)
    (hi : nb ≤ i) (hp : i - nb < nb * nC) :
    (readBlock (r₀ := r₀) nb nC vals piece sb ob)[i] =
      ((vals.filter fun a => ob a (outCol nb nC ⟨i - nb, hp⟩) (outCls nb nC ⟨i - nb, hp⟩)).map piece, none) := by
  have hi' : ¬ i < nb := by omega
  simp only [readBlock, List.getElem_append, List.length_ofFn, hi', ↓reduceDIte, List.getElem_ofFn]

/-- **The identities of the block of a leaf read through a finite table**: when the pieces of the values name earlier
definitions whose intersection on the domain is the fibre of the reading at the value, the reading takes listed values
on the domain, and the support and the output classes of the leaf are those of the table at the reading. -/
theorem denotesAt_readBlock {B : ℕ} {vals : List A} {piece : A → FramePiece} {sb : A → Fin nb → Bool}
    {ob : A → Fin nb → Fin nC → Bool} {sv : Fin nb → (Fin N → Fin q) → Prop}
    {ov : Fin nb → Fin nC → (Fin N → Fin q) → Prop} (rd : (Fin N → Fin q) → A)
    (hpiece : ∀ a ∈ vals, (piece a).1 = [] ∧ ∀ j ∈ (piece a).2, j < B)
    (hfib : ∀ a ∈ vals, ∀ z, dom z → ((∀ j ∈ (piece a).2, rel j z) ↔ rd z = a))
    (hmem : ∀ z, dom z → rd z ∈ vals) (hB : BlockRel nb nC (rel := rel) B sv ov)
    (hS : ∀ col z, sv col z ↔ dom z ∧ sb (rd z) col = true)
    (hO : ∀ col K z, ov col K z ↔ dom z ∧ ob (rd z) col K = true) :
    DenotesAt dom lab B (readBlock (r₀ := r₀) nb nC vals piece sb ob) rel := by
  have hlen := length_readBlock (r₀ := r₀) nb nC vals piece sb ob
  unfold rowWidth at hlen
  have pieces : ∀ (p : A → Bool) (pc : FramePiece), pc ∈ (vals.filter p).map piece →
      pc.1 = [] ∧ ∀ j ∈ pc.2, j < B := by
    intro p pc hpc
    simp only [List.mem_map, List.mem_filter] at hpc
    obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hpc
    exact hpiece a ha
  have union : ∀ (p : A → Bool) z, dom z →
      ((∃ pc ∈ (vals.filter p).map piece, ∀ j ∈ pc.2, rel j z) ↔ p (rd z) = true) := by
    intro p z hd
    simp only [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨_, ⟨a, ⟨ha, hpa⟩, rfl⟩, hj⟩
      rw [(hfib a ha z hd).mp hj]
      exact hpa
    · intro hp
      exact ⟨piece (rd z), ⟨rd z, ⟨hmem z hd, hp⟩, rfl⟩, (hfib _ (hmem z hd) z hd).mpr rfl⟩
  refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h _ z => ?_, fun i h ref href _ => ?_⟩
  · rcases lt_or_ge i nb with hi | hi
    · rw [readBlock_getElem_lt nb nC vals piece sb ob i h hi] at hpc
      obtain ⟨h1, h2⟩ := pieces _ pc hpc
      exact ⟨h1, fun j hj => by have := h2 j hj; omega⟩
    · rw [readBlock_getElem_ge nb nC vals piece sb ob i h hi (by omega)] at hpc
      obtain ⟨h1, h2⟩ := pieces _ pc hpc
      exact ⟨h1, fun j hj => by have := h2 j hj; omega⟩
  · rcases lt_or_ge i nb with hi | hi
    · rw [readBlock_getElem_lt nb nC vals piece sb ob i h hi] at href
      exact absurd href (by simp)
    · rw [readBlock_getElem_ge nb nC vals piece sb ob i h hi (by omega)] at href
      exact absurd href (by simp)
  · rcases lt_or_ge i nb with hi | hi
    · have hc : rel (B + i) z ↔ sv ⟨i, hi⟩ z := (congrFun (hB.1 ⟨i, hi⟩) z).to_iff
      rw [hc, hS, readBlock_getElem_lt nb nC vals piece sb ob i h hi]
      exact ⟨fun ⟨hd, hs⟩ => ⟨hd, (union _ z hd).mpr hs⟩, fun ⟨hd, hu⟩ => ⟨hd, (union _ z hd).mp hu⟩⟩
    · have hp : i - nb < nb * nC := by omega
      have hc : rel (B + i) z ↔ ov (outCol nb nC ⟨i - nb, hp⟩) (outCls nb nC ⟨i - nb, hp⟩) z := by
        rw [show B + i = B + nb + (i - nb) by omega]
        exact (congrFun (hB.2 ⟨i - nb, hp⟩) z).to_iff
      rw [hc, hO, readBlock_getElem_ge nb nC vals piece sb ob i h hi hp]
      exact ⟨fun ⟨hd, hs⟩ => ⟨hd, (union _ z hd).mpr hs⟩, fun ⟨hd, hu⟩ => ⟨hd, (union _ z hd).mp hu⟩⟩
  · rcases lt_or_ge i nb with hi | hi
    · rw [readBlock_getElem_lt nb nC vals piece sb ob i h hi] at href
      exact absurd href (by simp)
    · rw [readBlock_getElem_ge nb nC vals piece sb ob i h hi (by omega)] at href
      exact absurd href (by simp)

end ReadBlocks

end SymPlGH.Evaluation.Odd.Record
