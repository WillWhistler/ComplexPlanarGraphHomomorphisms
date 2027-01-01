module

public import SymPlGH.Evaluation.Odd.Record.Row.RowFold

/-!
# The nested fold of the supports inside an island core

Lemma 14.36 (the support of the enlarged root row `u_c` of Lemma 14.37, and
that of the column of `J`), Lemma 14.37 (the enlarged recursion of the tree of the
child; the column `u_c` at an outer column `c` is computed with one ledger), with the unions of preserved pieces and
the fibres of label congruences of Section 12.

The supports of the nodes of the enlarged tree of an island core are read by a fold with one block of definitions for
every node visited, in postorder (`siteDefs`). A block has three parts: a support at every column, a direction at every
column and label of the directions, and an output class at every column and visible class (`block3`, width
`coreWidth`). Every definition of a block either is a union of pieces naming earlier definitions, or is the fibre of a
label on an earlier definition.

* `DefDenotes`: **a definition placed at an index denotes a relation**; `denotesAt_of_defDenotes`: definitions that
  denote the relations of the fold at their indices give `DenotesAt`;
* `unionDef`, `fibreDef`, `defDenotes_unionDef`, `defDenotes_fibreDef`: the two forms of a definition;
* `Block3Rel`, `denotesAt_block3`: the relations of a block of three parts placed at an index, and the identities of
  a block from those of its definitions;
* `WalkVisits`, `walkRels`, `denotesAt_walk`: **the relations of the blocks of the nodes visited from a root**, in
  the order of `siteDefs`, are denoted by the definitions of `siteDefs` when the block of every leaf, composite and
  tensor product denotes its relations from those of the blocks of its arms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs DenotesAt FibreRef)
open EvenProg (rootAt)

/-! ## Definitions denoting relations -/

section Denote

variable {N q r₀ : ℕ} (dom : (Fin N → Fin q) → Prop) (lab : ℕ → (Fin N → Fin q) → Fin r₀)
  (rel : ℕ → (Fin N → Fin q) → Prop)

/-- **A definition placed at the index `k` denotes the relation `P`**: its pieces name earlier definitions and no base
relation, its fibre an earlier definition; as a union it is the union of its pieces on the domain, as a fibre the fibre
of its label on its definition. -/
structure DefDenotes (k : ℕ) (df : FoldDef r₀) (P : (Fin N → Fin q) → Prop) : Prop where
  refs : ∀ pc ∈ df.1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < k
  fibreEarlier : ∀ ref ∈ df.2, ref.1 < k
  union : df.2 = none → ∀ z, P z ↔ dom z ∧ ∃ pc ∈ df.1, ∀ j ∈ pc.2, rel j z
  fibre : ∀ ref ∈ df.2, ∀ z, P z ↔ rel ref.1 z ∧ lab ref.2.1 z = ref.2.2

variable {dom lab rel} in
/-- A definition denotes any relation equal to the one it denotes. -/
theorem DefDenotes.congr {k : ℕ} {df : FoldDef r₀} {P P' : (Fin N → Fin q) → Prop} (h : DefDenotes dom lab rel k df P)
    (e : P = P') : DefDenotes dom lab rel k df P' :=
  e ▸ h

/-- **Definitions denoting the relations of the fold at their indices** satisfy the identities of `DenotesAt`. -/
theorem denotesAt_of_defDenotes (B : ℕ) (l : FoldDefs r₀)
    (h : ∀ i (hi : i < l.length), DefDenotes dom lab rel (B + i) l[i] (rel (B + i))) : DenotesAt dom lab B l rel where
  refs i hi pc hpc := (h i hi).refs pc hpc
  fibreEarlier i hi ref href := (h i hi).fibreEarlier ref href
  union i hi hn z := (h i hi).union hn z
  fibre i hi ref href z := (h i hi).fibre ref href z

/-- **The union of the pieces** naming the lists of definitions `pcs`. -/
def unionDef (pcs : List (List ℕ)) : FoldDef r₀ := (pcs.map fun js => (([] : List ℕ), js), none)

/-- **The fibre** of the label `lb` at the value `v` on the definition `j`. -/
def fibreDef (j lb : ℕ) (v : Fin r₀) : FoldDef r₀ := ([], some (j, lb, v))

variable {dom lab rel} in
/-- **A union of pieces naming earlier definitions denotes its relation.** -/
theorem defDenotes_unionDef {k : ℕ} {pcs : List (List ℕ)} {P : (Fin N → Fin q) → Prop}
    (hlt : ∀ js ∈ pcs, ∀ j ∈ js, j < k) (hP : ∀ z, P z ↔ dom z ∧ ∃ js ∈ pcs, ∀ j ∈ js, rel j z) :
    DefDenotes dom lab rel k (unionDef (r₀ := r₀) pcs) P where
  refs pc hpc := by
    simp only [unionDef, List.mem_map] at hpc
    obtain ⟨js, hjs, rfl⟩ := hpc
    exact ⟨rfl, hlt js hjs⟩
  fibreEarlier ref href := by simp [unionDef] at href
  union _ z := by
    rw [hP z]
    simp only [unionDef, List.mem_map]
    constructor
    · rintro ⟨hz, js, hjs, h⟩
      exact ⟨hz, _, ⟨js, hjs, rfl⟩, h⟩
    · rintro ⟨hz, _, ⟨js, hjs, rfl⟩, h⟩
      exact ⟨hz, js, hjs, h⟩
  fibre ref href := by simp [unionDef] at href

variable {dom lab rel} in
/-- **The fibre of a label on an earlier definition denotes its relation.** -/
theorem defDenotes_fibreDef {k j lb : ℕ} {v : Fin r₀} {P : (Fin N → Fin q) → Prop} (hlt : j < k)
    (hP : ∀ z, P z ↔ rel j z ∧ lab lb z = v) : DefDenotes dom lab rel k (fibreDef j lb v) P where
  refs pc hpc := by simp [fibreDef] at hpc
  fibreEarlier ref href := by
    simp only [fibreDef, Option.mem_def, Option.some.injEq] at href
    subst href
    exact hlt
  union hn := by simp [fibreDef] at hn
  fibre ref href z := by
    simp only [fibreDef, Option.mem_def, Option.some.injEq] at href
    subst href
    exact hP z

variable {dom lab rel} in
/-- A definition denoting a relation at an index denotes it at every larger index. -/
theorem DefDenotes.mono {k k' : ℕ} {df : FoldDef r₀} {P : (Fin N → Fin q) → Prop} (h : DefDenotes dom lab rel k df P)
    (hk : k ≤ k') : DefDenotes dom lab rel k' df P where
  refs pc hpc := ⟨(h.refs pc hpc).1, fun j hj => lt_of_lt_of_le ((h.refs pc hpc).2 j hj) hk⟩
  fibreEarlier ref href := lt_of_lt_of_le (h.fibreEarlier ref href) hk
  union := h.union
  fibre := h.fibre

end Denote

/-! ## Blocks of three parts -/

section Blocks

variable (nb nP nC : ℕ)

/-- **The width of a block of the nested fold**: a support at every column, a direction at every column and label,
and an output class at every column and visible class. -/
abbrev coreWidth : ℕ := nb + nb * nP + nb * nC

variable {r₀ : ℕ}

/-- **A block of three parts**: the supports at the columns, the directions at the columns and labels, and the output
classes at the columns and classes, each read at the pair of `outCol` and `outCls`. -/
def block3 (sup : Fin nb → FoldDef r₀) (dir : Fin nb → Fin nP → FoldDef r₀) (out : Fin nb → Fin nC → FoldDef r₀) :
    FoldDefs r₀ :=
  List.ofFn sup ++ List.ofFn (fun p : Fin (nb * nP) => dir (outCol nb nP p) (outCls nb nP p)) ++
    List.ofFn (fun p : Fin (nb * nC) => out (outCol nb nC p) (outCls nb nC p))

/-- The three-part block has the core width. -/
theorem length_block3 (sup : Fin nb → FoldDef r₀) (dir : Fin nb → Fin nP → FoldDef r₀)
    (out : Fin nb → Fin nC → FoldDef r₀) : (block3 nb nP nC sup dir out).length = coreWidth nb nP nC := by
  simp [block3, coreWidth, Nat.add_assoc]

/-- A position `p` is its output column times `m` plus its output class. -/
theorem outCol_mul_add_outCls {m : ℕ} (p : Fin (nb * m)) : (outCol nb m p : ℕ) * m + outCls nb m p = p := by
  simp only [outCol, outCls]
  exact Nat.div_add_mod' _ _

variable {N q : ℕ}

/-- **The relations of a block of three parts placed at the index `B`.** -/
def Block3Rel (rel : ℕ → (Fin N → Fin q) → Prop) (B : ℕ) (nz : Fin nb → (Fin N → Fin q) → Prop)
    (dr : Fin nb → Fin nP → (Fin N → Fin q) → Prop) (oc : Fin nb → Fin nC → (Fin N → Fin q) → Prop) : Prop :=
  (∀ col : Fin nb, rel (B + col) = nz col) ∧ (∀ (col : Fin nb) (r : Fin nP), rel (B + nb + (col * nP + r)) = dr col r) ∧
    ∀ (col : Fin nb) (K : Fin nC), rel (B + nb + nb * nP + (col * nC + K)) = oc col K

variable {nb nP nC} {dom : (Fin N → Fin q) → Prop} {lab : ℕ → (Fin N → Fin q) → Fin r₀}
  {rel : ℕ → (Fin N → Fin q) → Prop}

/-- **The identities of a block of three parts** from those of its definitions, at the indices of the block. -/
theorem denotesAt_block3 {B : ℕ} {sup : Fin nb → FoldDef r₀} {dir : Fin nb → Fin nP → FoldDef r₀}
    {out : Fin nb → Fin nC → FoldDef r₀} {nz : Fin nb → (Fin N → Fin q) → Prop}
    {dr : Fin nb → Fin nP → (Fin N → Fin q) → Prop} {oc : Fin nb → Fin nC → (Fin N → Fin q) → Prop}
    (hB : Block3Rel nb nP nC rel B nz dr oc)
    (hsup : ∀ col : Fin nb, DefDenotes dom lab rel (B + col) (sup col) (nz col))
    (hdir : ∀ (col : Fin nb) (r : Fin nP), DefDenotes dom lab rel (B + nb + (col * nP + r)) (dir col r) (dr col r))
    (hout : ∀ (col : Fin nb) (K : Fin nC),
      DefDenotes dom lab rel (B + nb + nb * nP + (col * nC + K)) (out col K) (oc col K)) :
    DenotesAt dom lab B (block3 nb nP nC sup dir out) rel := by
  refine denotesAt_of_defDenotes dom lab rel B _ fun i hi => ?_
  have hlen := length_block3 nb nP nC sup dir out
  by_cases h₁ : i < nb
  · have e : (block3 nb nP nC sup dir out)[i] = sup ⟨i, h₁⟩ := by
      simp only [block3, List.getElem_append, List.length_append, List.length_ofFn, List.getElem_ofFn]
      rw [dite_eq_left (by omega), dite_eq_left h₁]
    rw [e]
    exact (hsup ⟨i, h₁⟩).congr (hB.1 ⟨i, h₁⟩).symm
  by_cases h₂ : i < nb + nb * nP
  · have hp : i - nb < nb * nP := by omega
    have e : (block3 nb nP nC sup dir out)[i] = dir (outCol nb nP ⟨i - nb, hp⟩) (outCls nb nP ⟨i - nb, hp⟩) := by
      simp only [block3, List.getElem_append, List.length_append, List.length_ofFn, List.getElem_ofFn]
      rw [dite_eq_left (by omega), dite_eq_right h₁]
    have hi' : B + i = B + nb + ((outCol nb nP ⟨i - nb, hp⟩ : ℕ) * nP + outCls nb nP ⟨i - nb, hp⟩) := by
      rw [outCol_mul_add_outCls]
      dsimp only
      omega
    rw [e, hi']
    exact (hdir _ _).congr (hB.2.1 _ _).symm
  · have hp : i - (nb + nb * nP) < nb * nC := by
      unfold coreWidth at hlen
      omega
    have e : (block3 nb nP nC sup dir out)[i] =
        out (outCol nb nC ⟨i - (nb + nb * nP), hp⟩) (outCls nb nC ⟨i - (nb + nb * nP), hp⟩) := by
      simp only [block3, List.getElem_append, List.length_append, List.length_ofFn, List.getElem_ofFn]
      rw [dite_eq_right (by omega)]
    have hi' : B + i = B + nb + nb * nP +
        ((outCol nb nC ⟨i - (nb + nb * nP), hp⟩ : ℕ) * nC + outCls nb nC ⟨i - (nb + nb * nP), hp⟩) := by
      rw [outCol_mul_add_outCls]
      dsimp only
      omega
    rw [e, hi']
    exact (hout _ _).congr (hB.2.2 _ _).symm

end Blocks

/-! ## The blocks of the nodes visited from a root -/

section Walk

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) {V : Type} (node : V → CExpr S)
  (armCL armCR armTL armTR : V → CExpr S → CExpr S → V)

/-- **The visits reached from a root**: the arms of its composites off the leaves of the walk (`island`, `occReadNode`),
and of its tensor products. -/
inductive WalkVisits (v₀ : V) : V → Prop
  | root : WalkVisits v₀ v₀
  | compL {v : V} {f g : CExpr S} : WalkVisits v₀ v → node v = .comp f g →
      (island (.comp f g) || occReadNode carries f g) = false → WalkVisits v₀ (armCL v f g)
  | compR {v : V} {f g : CExpr S} : WalkVisits v₀ v → node v = .comp f g →
      (island (.comp f g) || occReadNode carries f g) = false → WalkVisits v₀ (armCR v f g)
  | tensorL {v : V} {f g : CExpr S} : WalkVisits v₀ v → node v = .tensor f g → WalkVisits v₀ (armTL v f g)
  | tensorR {v : V} {f g : CExpr S} : WalkVisits v₀ v → node v = .tensor f g → WalkVisits v₀ (armTR v f g)

variable (nb nP nC : ℕ) {Z : Type} (nz : V → Fin nb → Z → Prop) (dr : V → Fin nb → Fin nP → Z → Prop)
  (oc : V → Fin nb → Fin nC → Z → Prop)

/-- **The relations of the block of a visit**: its supports, its directions and its output classes. -/
def blockRels3 (v : V) : List (Z → Prop) :=
  List.ofFn (nz v) ++ List.ofFn (fun p : Fin (nb * nP) => dr v (outCol nb nP p) (outCls nb nP p)) ++
    List.ofFn (fun p : Fin (nb * nC) => oc v (outCol nb nC p) (outCls nb nC p))

/-- The number of three-part block relations is the core width. -/
theorem length_blockRels3 (v : V) : (blockRels3 nb nP nC nz dr oc v).length = coreWidth nb nP nC := by
  simp [blockRels3, coreWidth, Nat.add_assoc]

/-- **The relations of the blocks of the visits of a subterm**, in the order of `siteDefs`: the arms of a composite
off the leaves of the walk and of a tensor product, then the block of the node. -/
def walkRels : CExpr S → V → List (Z → Prop)
  | .comp f g, v =>
      if (island (.comp f g) || occReadNode carries f g) = true then blockRels3 nb nP nC nz dr oc v
      else walkRels f (armCL v f g) ++ walkRels g (armCR v f g) ++ blockRels3 nb nP nC nz dr oc v
  | .tensor f g, v => walkRels f (armTL v f g) ++ walkRels g (armTR v f g) ++ blockRels3 nb nP nC nz dr oc v
  | _, v => blockRels3 nb nP nC nz dr oc v

/-- The walk relations of a composite. -/
theorem walkRels_comp {f g : CExpr S} (hni : (island (.comp f g) || occReadNode carries f g) = false) (v : V) :
    walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc (.comp f g) v =
      walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc f (armCL v f g) ++
        walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc g (armCR v f g) ++
          blockRels3 nb nP nC nz dr oc v := by
  rw [walkRels, ite_eq_right (by rw [hni]; exact Bool.false_ne_true)]

/-- The walk relations of a tensor product. -/
theorem walkRels_tensor (f g : CExpr S) (v : V) :
    walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc (.tensor f g) v =
      walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc f (armTL v f g) ++
        walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc g (armTR v f g) ++
          blockRels3 nb nP nC nz dr oc v := by
  rw [walkRels]

/-- The walk relations of an evaluation leaf are its three-block relations. -/
theorem walkRels_of_isEvalLeaf {c : CExpr S} (hc : IsEvalLeaf carries island c) (v : V) :
    walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc c v = blockRels3 nb nP nC nz dr oc v := by
  cases c with
  | comp f g => rw [walkRels, ite_eq_left (show (island (.comp f g) || occReadNode carries f g) = true from hc)]
  | tensor f g => exact hc.elim
  | _ => rfl

/-- **The relations of a subterm have one block per visit.** -/
theorem length_walkRels : ∀ (c : CExpr S) (v : V),
    (walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc c v).length =
      coreWidth nb nP nC * evalVisits carries island c
  | .comp f g, v => by
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · rw [walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc
          (show IsEvalLeaf carries island (.comp f g) from hi), length_blockRels3, evalVisits.eq_1, ite_eq_left hi,
          Nat.mul_one]
      · have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
        rw [walkRels_comp carries island armCL armCR armTL armTR nb nP nC nz dr oc hni]
        simp only [List.length_append, length_blockRels3]
        rw [length_walkRels f, length_walkRels g, evalVisits.eq_1, ite_eq_right (by rw [hni]; exact Bool.false_ne_true)]
        ring
  | .tensor f g, v => by
      rw [walkRels_tensor]
      simp only [List.length_append, length_blockRels3]
      rw [length_walkRels f, length_walkRels g, evalVisits.eq_2]
      ring
  | .occ _, _ => by rw [walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc (by trivial),
      length_blockRels3]; simp [evalVisits]
  | .read _, _ => by rw [walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc (by trivial),
      length_blockRels3]; simp [evalVisits]
  | .table _ _ _, _ => by rw [walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc
      (by trivial), length_blockRels3]; simp [evalVisits]
  | .identity _, _ => by rw [walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc
      (by trivial), length_blockRels3]; simp [evalVisits]
  | .cup _, _ => by rw [walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc (by trivial),
      length_blockRels3]; simp [evalVisits]
  | .cap _, _ => by rw [walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc (by trivial),
      length_blockRels3]; simp [evalVisits]
  | .select _, _ => by rw [walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc
      (by trivial), length_blockRels3]; simp [evalVisits]

/-- The relations of a subterm end with the block of its visit. -/
theorem walkRels_eq_append (c : CExpr S) (v : V) :
    ∃ X, walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc c v =
      X ++ blockRels3 nb nP nC nz dr oc v := by
  cases c with
  | comp f g =>
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · exact ⟨[], by rw [walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc
          (show IsEvalLeaf carries island (.comp f g) from hi), List.nil_append]⟩
      · have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
        exact ⟨_, walkRels_comp carries island armCL armCR armTL armTR nb nP nC nz dr oc hni v⟩
  | tensor f g => exact ⟨_, walkRels_tensor carries island armCL armCR armTL armTR nb nP nC nz dr oc f g v⟩
  | _ => exact ⟨[], List.nil_append _⟩

variable {N q : ℕ} {rel : ℕ → (Fin N → Fin q) → Prop}

/-- The relations of a block placed at an index are its supports, directions and output classes there. -/
theorem block3Rel_of_relsAt (nz : V → Fin nb → (Fin N → Fin q) → Prop)
    (dr : V → Fin nb → Fin nP → (Fin N → Fin q) → Prop) (oc : V → Fin nb → Fin nC → (Fin N → Fin q) → Prop) (v : V)
    {B : ℕ}
    (h : RelsAt rel B (blockRels3 nb nP nC nz dr oc v)) : Block3Rel nb nP nC rel B (nz v) (dr v) (oc v) := by
  have hlen := length_blockRels3 nb nP nC nz dr oc v
  unfold coreWidth at hlen
  refine ⟨fun col => ?_, fun col r => ?_, fun col K => ?_⟩
  · have := col.isLt
    rw [h col (by omega)]
    simp only [blockRels3, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
      List.getElem?_append_left (by simp only [List.length_ofFn]; omega), List.getElem?_ofFn]
    simp [this]
  · have hk := mk_lt nb nP col r
    rw [Nat.add_assoc, h (nb + (col * nP + r)) (by omega)]
    have e1 : (blockRels3 nb nP nC nz dr oc v).getD (nb + (col * nP + r)) (fun _ => False) =
        dr v (outCol nb nP ⟨col * nP + r, hk⟩) (outCls nb nP ⟨col * nP + r, hk⟩) := by
      simp only [blockRels3, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
        List.getElem?_append_right (by simp only [List.length_ofFn]; omega),
        List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn]
      simp [hk]
    rw [e1, outCol_mk, outCls_mk]
  · have hk := mk_lt nb nC col K
    rw [Nat.add_assoc, Nat.add_assoc, h (nb + (nb * nP + (col * nC + K))) (by omega)]
    have e1 : (blockRels3 nb nP nC nz dr oc v).getD (nb + (nb * nP + (col * nC + K))) (fun _ => False) =
        oc v (outCol nb nC ⟨col * nC + K, hk⟩) (outCls nb nC ⟨col * nC + K, hk⟩) := by
      simp only [blockRels3, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_ofFn]; omega), List.length_append,
        List.length_ofFn, List.length_ofFn,
        show nb + (nb * nP + (col * nC + K)) - (nb + nb * nP) = col * nC + K by omega, List.getElem?_ofFn]
      simp [hk]
    rw [e1, outCol_mk, outCls_mk]

/-- The relations of the subterm of a visit placed at an index end with its block. -/
theorem block3Rel_of_relsAt_walkRels (nz : V → Fin nb → (Fin N → Fin q) → Prop)
    (dr : V → Fin nb → Fin nP → (Fin N → Fin q) → Prop) (oc : V → Fin nb → Fin nC → (Fin N → Fin q) → Prop)
    (c : CExpr S) (v : V) {start : ℕ}
    (h : RelsAt rel start (walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc c v)) :
    Block3Rel nb nP nC rel
      (start + (walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc c v).length - coreWidth nb nP nC)
      (nz v) (dr v) (oc v) := by
  obtain ⟨X, hX⟩ := walkRels_eq_append carries island armCL armCR armTL armTR nb nP nC nz dr oc c v
  rw [hX] at h ⊢
  rw [List.length_append, length_blockRels3, show start + (X.length + coreWidth nb nP nC) - coreWidth nb nP nC =
    start + X.length by omega]
  exact block3Rel_of_relsAt nb nP nC nz dr oc v (relsAt_append.mp h).2

/-- **Every relation of the blocks of the visits reached from a root** is a support, a direction or an output class
of a reached visit. -/
theorem mem_walkRels (v₀ : V) (hnCL : ∀ v f g, node (armCL v f g) = f) (hnCR : ∀ v f g, node (armCR v f g) = g)
    (hnTL : ∀ v f g, node (armTL v f g) = f) (hnTR : ∀ v f g, node (armTR v f g) = g) :
    ∀ (c : CExpr S) (v : V), WalkVisits carries island node armCL armCR armTL armTR v₀ v →
    node v = c → ∀ P ∈ walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc c v,
      ∃ v', WalkVisits carries island node armCL armCR armTL armTR v₀ v' ∧
        ((∃ col, P = nz v' col) ∨ (∃ col r, P = dr v' col r) ∨ ∃ col K, P = oc v' col K) := by
  have hblock : ∀ v, WalkVisits carries island node armCL armCR armTL armTR v₀ v →
      ∀ P ∈ blockRels3 nb nP nC nz dr oc v, ∃ v', WalkVisits carries island node armCL armCR armTL armTR v₀ v' ∧
        ((∃ col, P = nz v' col) ∨ (∃ col r, P = dr v' col r) ∨ ∃ col K, P = oc v' col K) := by
    intro v hv P hP
    simp only [blockRels3, List.mem_append, List.mem_ofFn] at hP
    rcases hP with (⟨col, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩
    · exact ⟨v, hv, Or.inl ⟨col, rfl⟩⟩
    · exact ⟨v, hv, Or.inr (Or.inl ⟨_, _, rfl⟩)⟩
    · exact ⟨v, hv, Or.inr (Or.inr ⟨_, _, rfl⟩)⟩
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro v hv hc P hP
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · rw [walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc
          (show IsEvalLeaf carries island (.comp f g) from hi)] at hP
        exact hblock v hv P hP
      have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
      rw [walkRels_comp carries island armCL armCR armTL armTR nb nP nC nz dr oc hni] at hP
      simp only [List.mem_append] at hP
      rcases hP with (hP | hP) | hP
      · exact ihf _ (WalkVisits.compL hv hc hni) (hnCL v f g) P hP
      · exact ihg _ (WalkVisits.compR hv hc hni) (hnCR v f g) P hP
      · exact hblock v hv P hP
  | tensor f g ihf ihg =>
      intro v hv hc P hP
      rw [walkRels_tensor] at hP
      simp only [List.mem_append] at hP
      rcases hP with (hP | hP) | hP
      · exact ihf _ (WalkVisits.tensorL hv hc) (hnTL v f g) P hP
      · exact ihg _ (WalkVisits.tensorR hv hc) (hnTR v f g) P hP
      · exact hblock v hv P hP
  | _ =>
      intro v hv hc P hP
      rw [walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc (by trivial)] at hP
      exact hblock v hv P hP

/-! ### Visits carried along a projection -/

variable {V' : Type} (π : V' → V) {node' : V' → CExpr S} {armCL' armCR' armTL' armTR' : V' → CExpr S → CExpr S → V'}

/-- **A walk carried along a projection** commuting with the nodes and the arms reaches the projections. -/
theorem walkVisits_map (hn : ∀ p, node' p = node (π p)) (hCL : ∀ p f g, π (armCL' p f g) = armCL (π p) f g)
    (hCR : ∀ p f g, π (armCR' p f g) = armCR (π p) f g) (hTL : ∀ p f g, π (armTL' p f g) = armTL (π p) f g)
    (hTR : ∀ p f g, π (armTR' p f g) = armTR (π p) f g) {p₀ p : V'}
    (h : WalkVisits carries island node' armCL' armCR' armTL' armTR' p₀ p) :
    WalkVisits carries island node armCL armCR armTL armTR (π p₀) (π p) := by
  induction h with
  | root => exact WalkVisits.root
  | compL _ hc hi ih => rw [hCL]; exact WalkVisits.compL ih (by rw [← hn]; exact hc) hi
  | compR _ hc hi ih => rw [hCR]; exact WalkVisits.compR ih (by rw [← hn]; exact hc) hi
  | tensorL _ hc ih => rw [hTL]; exact WalkVisits.tensorL ih (by rw [← hn]; exact hc)
  | tensorR _ hc ih => rw [hTR]; exact WalkVisits.tensorR ih (by rw [← hn]; exact hc)

/-- **The relations of the blocks of a walk carried along a projection** commuting with the arms are those of the
projections. -/
theorem walkRels_map (hCL : ∀ p f g, π (armCL' p f g) = armCL (π p) f g)
    (hCR : ∀ p f g, π (armCR' p f g) = armCR (π p) f g) (hTL : ∀ p f g, π (armTL' p f g) = armTL (π p) f g)
    (hTR : ∀ p f g, π (armTR' p f g) = armTR (π p) f g) :
    ∀ (c : CExpr S) (p : V'),
      walkRels carries island armCL' armCR' armTL' armTR' nb nP nC (fun p => nz (π p)) (fun p => dr (π p))
          (fun p => oc (π p)) c p =
        walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc c (π p)
  | .comp f g, p => by
      by_cases h : (island (.comp f g) || occReadNode carries f g) = true
      · rw [walkRels_of_isEvalLeaf carries island armCL' armCR' armTL' armTR' nb nP nC _ _ _
          (show IsEvalLeaf carries island (.comp f g) from h),
          walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc
          (show IsEvalLeaf carries island (.comp f g) from h)]
        rfl
      · have hf : (island (.comp f g) || occReadNode carries f g) = false := by simpa using h
        rw [walkRels_comp carries island armCL' armCR' armTL' armTR' nb nP nC _ _ _ hf,
          walkRels_comp carries island armCL armCR armTL armTR nb nP nC nz dr oc hf,
          walkRels_map hCL hCR hTL hTR f, walkRels_map hCL hCR hTL hTR g, hCL, hCR]
        rfl
  | .tensor f g, p => by
      rw [walkRels_tensor, walkRels_tensor, walkRels_map hCL hCR hTL hTR f, walkRels_map hCL hCR hTL hTR g, hTL,
        hTR]
      rfl
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .select _, _ => rfl

end Walk

/-! ## The definitions of the visits denote the relations of their blocks -/

section WalkDenote

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) {V : Type} (node : V → CExpr S) (offV : V → ℕ)
  (liftV twV : V → H) (armCL armCR armTL armTR : V → CExpr S → CExpr S → V) (nb nP nC : ℕ)
  {N q r₀ : ℕ} (nz : V → Fin nb → (Fin N → Fin q) → Prop) (dr : V → Fin nb → Fin nP → (Fin N → Fin q) → Prop)
  (oc : V → Fin nb → Fin nC → (Fin N → Fin q) → Prop) {dom : (Fin N → Fin q) → Prop}
  {lab : ℕ → (Fin N → Fin q) → Fin r₀} {rel : ℕ → (Fin N → Fin q) → Prop}
  (blkC blkT : CExpr S → ℕ → H → H → ℕ → ℕ → FoldDefs r₀) (blkL : CExpr S → ℕ → ℕ → H → H → FoldDefs r₀) (v₀ : V)

/-- **The definitions of the visits reached from a root denote the relations of their blocks**
(Section 12): when the arms of the visits are read at the sites of `siteDefs`, the block of every
leaf denotes its relations at
its root token, and the block of every composite and tensor product denotes its relations from those of the blocks of
its arms (at the block of its first arm), the definitions of the subterm of every visit, at its first token, placed
where the relations of its blocks are, after the index `L`, denote them. -/
theorem denotesAt_walk (L : ℕ) (tokV stV : V → ℕ)
    (hnCL : ∀ v f g, node (armCL v f g) = f) (hnCR : ∀ v f g, node (armCR v f g) = g)
    (hnTL : ∀ v f g, node (armTL v f g) = f) (hnTR : ∀ v f g, node (armTR v f g) = g)
    (hCL : ∀ v f g, offV (armCL v f g) = offV v ∧ liftV (armCL v f g) = liftV v ∧ twV (armCL v f g) = twV v)
    (hCR : ∀ v f g, offV (armCR v f g) = offV v + nWord f ∧ liftV (armCR v f g) = liftV v ∧ twV (armCR v f g) = 1)
    (hTL : ∀ v f g, offV (armTL v f g) = offV v ∧ liftV (armTL v f g) = permLift (outP g) (liftV v) ∧
      twV (armTL v f g) = permTwist (inProgram g) (outP g) (liftV v) * twV v)
    (hTR : ∀ v f g, offV (armTR v f g) = offV v + nWord f ∧ liftV (armTR v f g) = liftV v ∧
      twV (armTR v f g) = twV v)
    (hTok : ∀ v f g, tokV (armCL v f g) = tokV v ∧ tokV (armCR v f g) = tokV v + f.tokens.length ∧
      tokV (armTL v f g) = tokV v ∧ tokV (armTR v f g) = tokV v + f.tokens.length)
    (hSt : ∀ v f g, stV (armCL v f g) = stV v ∧
      stV (armCR v f g) = stV v + coreWidth nb nP nC * evalVisits carries island f ∧ stV (armTL v f g) = stV v ∧
      stV (armTR v f g) = stV v + coreWidth nb nP nC * evalVisits carries island f)
    (hlenC : ∀ c off ρ s bf bg, (blkC c off ρ s bf bg).length = coreWidth nb nP nC)
    (hlenT : ∀ c off ρ s bf bg, (blkT c off ρ s bf bg).length = coreWidth nb nP nC)
    (hlenL : ∀ c t off ρ s, (blkL c t off ρ s).length = coreWidth nb nP nC)
    (hleaf : ∀ v, WalkVisits carries island node armCL armCR armTL armTR v₀ v → IsEvalLeaf carries island (node v) →
      ∀ t B, t = rootAt (tokV v) (node v) → L ≤ B → Block3Rel nb nP nC rel B (nz v) (dr v) (oc v) →
        DenotesAt dom lab B (blkL (node v) t (offV v) (liftV v) (twV v)) rel)
    (hcomp : ∀ v f g, WalkVisits carries island node armCL armCR armTL armTR v₀ v → node v = .comp f g →
      (island (.comp f g) || occReadNode carries f g) = false → ∀ bf bg,
        bf = stV v + coreWidth nb nP nC * evalVisits carries island f - coreWidth nb nP nC → L ≤ bf →
        bf + coreWidth nb nP nC ≤ bg →
        Block3Rel nb nP nC rel bf (nz (armCL v f g)) (dr (armCL v f g)) (oc (armCL v f g)) →
        Block3Rel nb nP nC rel bg (nz (armCR v f g)) (dr (armCR v f g)) (oc (armCR v f g)) →
        Block3Rel nb nP nC rel (bg + coreWidth nb nP nC) (nz v) (dr v) (oc v) →
          DenotesAt dom lab (bg + coreWidth nb nP nC) (blkC (.comp f g) (offV v) (liftV v) (twV v) bf bg) rel)
    (htens : ∀ v f g, WalkVisits carries island node armCL armCR armTL armTR v₀ v → node v = .tensor f g →
      ∀ bf bg, L ≤ bf → bf + coreWidth nb nP nC ≤ bg →
        Block3Rel nb nP nC rel bf (nz (armTL v f g)) (dr (armTL v f g)) (oc (armTL v f g)) →
        Block3Rel nb nP nC rel bg (nz (armTR v f g)) (dr (armTR v f g)) (oc (armTR v f g)) →
        Block3Rel nb nP nC rel (bg + coreWidth nb nP nC) (nz v) (dr v) (oc v) →
          DenotesAt dom lab (bg + coreWidth nb nP nC) (blkT (.tensor f g) (offV v) (liftV v) (twV v) bf bg) rel) :
    ∀ (c : CExpr S) (v : V), WalkVisits carries island node armCL armCR armTL armTR v₀ v → node v = c →
      ∀ tq start, tq = tokV v → start = stV v → L ≤ start →
        RelsAt rel start (walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc c v) →
        DenotesAt dom lab start (siteDefs (coreWidth nb nP nC) inProgram outP carries island blkC blkT blkL c tq (offV v)
          (liftV v) (twV v) start) rel := by
  have hW : ∀ c : CExpr S, coreWidth nb nP nC ≤ coreWidth nb nP nC * evalVisits carries island c :=
    fun c => Nat.le_mul_of_pos_right _ (one_le_evalVisits carries island c)
  have leaf : ∀ v, WalkVisits carries island node armCL armCR armTL armTR v₀ v →
      IsEvalLeaf carries island (node v) → ∀ tq start, tq = tokV v → L ≤ start →
        RelsAt rel start (walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc (node v) v) →
        DenotesAt dom lab start (siteDefs (coreWidth nb nP nC) inProgram outP carries island blkC blkT blkL (node v) tq
          (offV v) (liftV v) (twV v) start) rel := by
    intro v hv hl tq start htq hL hrels
    rw [siteDefs_of_isEvalLeaf _ _ _ _ _ _ _ _ hl]
    refine hleaf v hv hl _ start (by rw [htq]) hL ?_
    have hb := block3Rel_of_relsAt_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc (node v) v hrels
    rw [walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc hl, length_blockRels3,
      Nat.add_sub_cancel] at hb
    exact hb
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro v hv hc tq start htq hst hL hrels
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · rw [← hc] at hrels ⊢
        exact leaf v hv (by rw [hc]; exact hi) tq start htq hL hrels
      have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
      rw [walkRels_comp carries island armCL armCR armTL armTR nb nP nC nz dr oc hni] at hrels
      obtain ⟨hFG, hB⟩ := relsAt_append.mp hrels
      obtain ⟨hF, hG⟩ := relsAt_append.mp hFG
      have hrF := length_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc f (armCL v f g)
      have hrG := length_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc g (armCR v f g)
      have bF := block3Rel_of_relsAt_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc f _ hF
      have bG := block3Rel_of_relsAt_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc g _ hG
      have bB := block3Rel_of_relsAt nb nP nC nz dr oc v hB
      rw [hrF] at bF
      rw [hrF, hrG] at bG
      rw [List.length_append, hrF, hrG] at bB
      obtain ⟨eo, el, et⟩ := hCL v f g
      obtain ⟨eo', el', et'⟩ := hCR v f g
      obtain ⟨tk₁, tk₂, -, -⟩ := hTok v f g
      obtain ⟨st₁, st₂, -, -⟩ := hSt v f g
      rw [siteDefs_comp _ _ _ _ _ _ _ _ hni]
      unfold armsDefsG
      have hlenF := length_siteDefs (coreWidth nb nP nC) inProgram outP carries island blkC blkT blkL hlenC hlenT hlenL f
        tq (offV v) (liftV v) (twV v) start
      refine DenotesAt.append (DenotesAt.append ?_ ?_) ?_
      · have h := ihf (armCL v f g) (WalkVisits.compL hv hc hni) (hnCL v f g) tq start (by rw [tk₁, htq])
          (by rw [st₁, hst]) hL hF
        rw [eo, el, et] at h
        exact h
      · rw [hlenF]
        rw [hrF] at hG
        have h := ihg (armCR v f g) (WalkVisits.compR hv hc hni) (hnCR v f g) (tq + f.tokens.length) _
          (by rw [tk₂, htq]) (by rw [st₂, hst]) (by omega) hG
        rw [eo', el', et'] at h
        exact h
      · rw [List.length_append, hlenF, length_siteDefs (coreWidth nb nP nC) inProgram outP carries island blkC blkT blkL
          hlenC hlenT hlenL g]
        have h1 := hW f
        have h2 := hW g
        set W := coreWidth nb nP nC
        set a := W * evalVisits carries island f
        set b := W * evalVisits carries island g
        have e : start + a + b - W + W = start + (a + b) := by omega
        have key := hcomp v f g hv hc hni (start + a - W) (start + a + b - W) (by rw [hst]) (by omega) (by omega)
          bF bG (by rw [e]; exact bB)
        rw [e] at key
        exact key
  | tensor f g ihf ihg =>
      intro v hv hc tq start htq hst hL hrels
      rw [walkRels_tensor] at hrels
      obtain ⟨hFG, hB⟩ := relsAt_append.mp hrels
      obtain ⟨hF, hG⟩ := relsAt_append.mp hFG
      have hrF := length_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc f (armTL v f g)
      have hrG := length_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc g (armTR v f g)
      have bF := block3Rel_of_relsAt_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc f _ hF
      have bG := block3Rel_of_relsAt_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc g _ hG
      have bB := block3Rel_of_relsAt nb nP nC nz dr oc v hB
      rw [hrF] at bF
      rw [hrF, hrG] at bG
      rw [List.length_append, hrF, hrG] at bB
      obtain ⟨eo, el, et⟩ := hTL v f g
      obtain ⟨eo', el', et'⟩ := hTR v f g
      obtain ⟨-, -, tk₃, tk₄⟩ := hTok v f g
      obtain ⟨-, -, st₃, st₄⟩ := hSt v f g
      rw [siteDefs_tensor]
      unfold armsDefsG
      have hlenF := length_siteDefs (coreWidth nb nP nC) inProgram outP carries island blkC blkT blkL hlenC hlenT hlenL f
        tq (offV v) (permLift (outP g) (liftV v)) (permTwist (inProgram g) (outP g) (liftV v) * twV v) start
      refine DenotesAt.append (DenotesAt.append ?_ ?_) ?_
      · have h := ihf (armTL v f g) (WalkVisits.tensorL hv hc) (hnTL v f g) tq start (by rw [tk₃, htq])
          (by rw [st₃, hst]) hL hF
        rw [eo, el, et] at h
        exact h
      · rw [hlenF]
        rw [hrF] at hG
        have h := ihg (armTR v f g) (WalkVisits.tensorR hv hc) (hnTR v f g) (tq + f.tokens.length) _
          (by rw [tk₄, htq]) (by rw [st₄, hst]) (by omega) hG
        rw [eo', el', et'] at h
        exact h
      · rw [List.length_append, hlenF, length_siteDefs (coreWidth nb nP nC) inProgram outP carries island blkC blkT blkL
          hlenC hlenT hlenL g]
        have h1 := hW f
        have h2 := hW g
        set W := coreWidth nb nP nC
        set a := W * evalVisits carries island f
        set b := W * evalVisits carries island g
        have e : start + a + b - W + W = start + (a + b) := by omega
        have key := htens v f g hv hc (start + a - W) (start + a + b - W) (by omega) (by omega) bF bG
          (by rw [e]; exact bB)
        rw [e] at key
        exact key
  | _ =>
      intro v hv hc tq start htq _ hL hrels
      rw [← hc] at hrels ⊢
      exact leaf v hv (by rw [hc]; trivial) tq start htq hL hrels

/-- **The relations of the definitions of the visits are preserved** when the supports, directions and output classes
of the reached visits are. -/
theorem walk_closed {op : Fin q → Fin q → Fin q → Fin q} (hnCL : ∀ v f g, node (armCL v f g) = f)
    (hnCR : ∀ v f g, node (armCR v f g) = g) (hnTL : ∀ v f g, node (armTL v f g) = f)
    (hnTR : ∀ v f g, node (armTR v f g) = g)
    (hclosed : ∀ v, WalkVisits carries island node armCL armCR armTL armTR v₀ v →
      (∀ col, PreservesRelation op (nz v col)) ∧ (∀ col r, PreservesRelation op (dr v col r)) ∧
        ∀ col K, PreservesRelation op (oc v col K))
    (c : CExpr S) (hc : node v₀ = c) (start : ℕ)
    (hrels : RelsAt rel start (walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc c v₀)) :
    ∀ i < (walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc c v₀).length,
      PreservesRelation op (rel (start + i)) := by
  intro i hi
  rw [hrels i hi, List.getD_eq_getElem _ _ hi]
  obtain ⟨v', hv', h⟩ := mem_walkRels carries island node armCL armCR armTL armTR nb nP nC nz dr oc v₀ hnCL hnCR
    hnTL hnTR c v₀ WalkVisits.root hc _ (List.getElem_mem hi)
  obtain ⟨h1, h2, h3⟩ := hclosed v' hv'
  rcases h with ⟨col, e⟩ | ⟨col, r, e⟩ | ⟨col, K, e⟩
  · rw [e]; exact h1 col
  · rw [e]; exact h2 col r
  · rw [e]; exact h3 col K

/-- **The fibres of a list of definitions are fibres of label congruences** of the relations they name. -/
def FibresCong (op : Fin q → Fin q → Fin q → Fin q) (lab : ℕ → (Fin N → Fin q) → Fin r₀)
    (rel : ℕ → (Fin N → Fin q) → Prop) (l : FoldDefs r₀) : Prop :=
  ∀ df ∈ l, ∀ ref ∈ df.2, SymPlGH.Core.LabelCongruence op (rel ref.1) (lab ref.2.1)

omit [Group H] in
/-- Fibre congruences are compatible with concatenation. -/
theorem FibresCong.append {op : Fin q → Fin q → Fin q → Fin q} {l₁ l₂ : FoldDefs r₀}
    (h₁ : FibresCong op lab rel l₁) (h₂ : FibresCong op lab rel l₂) : FibresCong op lab rel (l₁ ++ l₂) := by
  intro df hdf
  rcases List.mem_append.mp hdf with h | h
  · exact h₁ df h
  · exact h₂ df h

/-- **The fibres of the definitions of the visits are fibres of label congruences** when those of the blocks of the
leaves at their root tokens, of the composites and of the tensor products are, from the relations of their
blocks. -/
theorem fibresCong_walk {op : Fin q → Fin q → Fin q → Fin q} (tokV stV : V → ℕ)
    (hnCL : ∀ v f g, node (armCL v f g) = f) (hnCR : ∀ v f g, node (armCR v f g) = g)
    (hnTL : ∀ v f g, node (armTL v f g) = f) (hnTR : ∀ v f g, node (armTR v f g) = g)
    (hCL : ∀ v f g, offV (armCL v f g) = offV v ∧ liftV (armCL v f g) = liftV v ∧ twV (armCL v f g) = twV v)
    (hCR : ∀ v f g, offV (armCR v f g) = offV v + nWord f ∧ liftV (armCR v f g) = liftV v ∧ twV (armCR v f g) = 1)
    (hTL : ∀ v f g, offV (armTL v f g) = offV v ∧ liftV (armTL v f g) = permLift (outP g) (liftV v) ∧
      twV (armTL v f g) = permTwist (inProgram g) (outP g) (liftV v) * twV v)
    (hTR : ∀ v f g, offV (armTR v f g) = offV v + nWord f ∧ liftV (armTR v f g) = liftV v ∧
      twV (armTR v f g) = twV v)
    (hTok : ∀ v f g, tokV (armCL v f g) = tokV v ∧ tokV (armCR v f g) = tokV v + f.tokens.length ∧
      tokV (armTL v f g) = tokV v ∧ tokV (armTR v f g) = tokV v + f.tokens.length)
    (hSt : ∀ v f g, stV (armCL v f g) = stV v ∧
      stV (armCR v f g) = stV v + coreWidth nb nP nC * evalVisits carries island f ∧ stV (armTL v f g) = stV v ∧
      stV (armTR v f g) = stV v + coreWidth nb nP nC * evalVisits carries island f)
    (hlenC : ∀ c off ρ s bf bg, (blkC c off ρ s bf bg).length = coreWidth nb nP nC)
    (hlenT : ∀ c off ρ s bf bg, (blkT c off ρ s bf bg).length = coreWidth nb nP nC)
    (hlenL : ∀ c t off ρ s, (blkL c t off ρ s).length = coreWidth nb nP nC)
    (hleaf : ∀ v, WalkVisits carries island node armCL armCR armTL armTR v₀ v → IsEvalLeaf carries island (node v) →
      ∀ t B, t = rootAt (tokV v) (node v) → Block3Rel nb nP nC rel B (nz v) (dr v) (oc v) →
        FibresCong op lab rel (blkL (node v) t (offV v) (liftV v) (twV v)))
    (hcomp : ∀ v f g, WalkVisits carries island node armCL armCR armTL armTR v₀ v → node v = .comp f g →
      (island (.comp f g) || occReadNode carries f g) = false → ∀ bf bg,
        bf = stV v + coreWidth nb nP nC * evalVisits carries island f - coreWidth nb nP nC →
        Block3Rel nb nP nC rel (bg + coreWidth nb nP nC) (nz v) (dr v) (oc v) →
          FibresCong op lab rel (blkC (.comp f g) (offV v) (liftV v) (twV v) bf bg))
    (htens : ∀ v f g, WalkVisits carries island node armCL armCR armTL armTR v₀ v → node v = .tensor f g →
      ∀ bf bg, Block3Rel nb nP nC rel (bg + coreWidth nb nP nC) (nz v) (dr v) (oc v) →
          FibresCong op lab rel (blkT (.tensor f g) (offV v) (liftV v) (twV v) bf bg)) :
    ∀ (c : CExpr S) (v : V), WalkVisits carries island node armCL armCR armTL armTR v₀ v → node v = c →
      ∀ tq start, tq = tokV v → start = stV v →
        RelsAt rel start (walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc c v) →
        FibresCong op lab rel (siteDefs (coreWidth nb nP nC) inProgram outP carries island blkC blkT blkL c tq (offV v)
          (liftV v) (twV v) start) := by
  have hW : ∀ c : CExpr S, coreWidth nb nP nC ≤ coreWidth nb nP nC * evalVisits carries island c :=
    fun c => Nat.le_mul_of_pos_right _ (one_le_evalVisits carries island c)
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro v hv hc tq start htq hst hrels
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · rw [← hc] at hrels ⊢
        rw [siteDefs_of_isEvalLeaf _ _ _ _ _ _ _ _ (by rw [hc]; exact hi)]
        have hb := block3Rel_of_relsAt_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc (node v) v
          hrels
        rw [walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc
          (by rw [hc]; exact hi), length_blockRels3, Nat.add_sub_cancel] at hb
        exact hleaf v hv (by rw [hc]; exact hi) _ start (by rw [htq]) hb
      have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
      rw [walkRels_comp carries island armCL armCR armTL armTR nb nP nC nz dr oc hni] at hrels
      obtain ⟨hFG, hB⟩ := relsAt_append.mp hrels
      obtain ⟨hF, hG⟩ := relsAt_append.mp hFG
      have hrF := length_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc f (armCL v f g)
      have hrG := length_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc g (armCR v f g)
      have bB := block3Rel_of_relsAt nb nP nC nz dr oc v hB
      rw [List.length_append, hrF, hrG] at bB
      obtain ⟨eo, el, et⟩ := hCL v f g
      obtain ⟨eo', el', et'⟩ := hCR v f g
      obtain ⟨tk₁, tk₂, -, -⟩ := hTok v f g
      obtain ⟨st₁, st₂, -, -⟩ := hSt v f g
      rw [siteDefs_comp _ _ _ _ _ _ _ _ hni]
      unfold armsDefsG
      have hlenF := length_siteDefs (coreWidth nb nP nC) inProgram outP carries island blkC blkT blkL hlenC hlenT hlenL f
        tq (offV v) (liftV v) (twV v) start
      refine FibresCong.append (FibresCong.append ?_ ?_) ?_
      · have h := ihf (armCL v f g) (WalkVisits.compL hv hc hni) (hnCL v f g) tq start (by rw [tk₁, htq])
          (by rw [st₁, hst]) hF
        rw [eo, el, et] at h
        exact h
      · rw [hlenF]
        rw [hrF] at hG
        have h := ihg (armCR v f g) (WalkVisits.compR hv hc hni) (hnCR v f g) (tq + f.tokens.length) _
          (by rw [tk₂, htq]) (by rw [st₂, hst]) hG
        rw [eo', el', et'] at h
        exact h
      · rw [hlenF, length_siteDefs (coreWidth nb nP nC) inProgram outP carries island blkC blkT blkL hlenC hlenT hlenL g]
        have h1 := hW f
        have h2 := hW g
        set W := coreWidth nb nP nC
        set a := W * evalVisits carries island f
        set b := W * evalVisits carries island g
        have e : start + a + b - W + W = start + (a + b) := by omega
        exact hcomp v f g hv hc hni _ _ (by rw [hst]) (by rw [e]; exact bB)
  | tensor f g ihf ihg =>
      intro v hv hc tq start htq hst hrels
      rw [walkRels_tensor] at hrels
      obtain ⟨hFG, hB⟩ := relsAt_append.mp hrels
      obtain ⟨hF, hG⟩ := relsAt_append.mp hFG
      have hrF := length_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc f (armTL v f g)
      have hrG := length_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc g (armTR v f g)
      have bB := block3Rel_of_relsAt nb nP nC nz dr oc v hB
      rw [List.length_append, hrF, hrG] at bB
      obtain ⟨eo, el, et⟩ := hTL v f g
      obtain ⟨eo', el', et'⟩ := hTR v f g
      obtain ⟨-, -, tk₃, tk₄⟩ := hTok v f g
      obtain ⟨-, -, st₃, st₄⟩ := hSt v f g
      rw [siteDefs_tensor]
      unfold armsDefsG
      have hlenF := length_siteDefs (coreWidth nb nP nC) inProgram outP carries island blkC blkT blkL hlenC hlenT hlenL f
        tq (offV v) (permLift (outP g) (liftV v)) (permTwist (inProgram g) (outP g) (liftV v) * twV v) start
      refine FibresCong.append (FibresCong.append ?_ ?_) ?_
      · have h := ihf (armTL v f g) (WalkVisits.tensorL hv hc) (hnTL v f g) tq start (by rw [tk₃, htq])
          (by rw [st₃, hst]) hF
        rw [eo, el, et] at h
        exact h
      · rw [hlenF]
        rw [hrF] at hG
        have h := ihg (armTR v f g) (WalkVisits.tensorR hv hc) (hnTR v f g) (tq + f.tokens.length) _
          (by rw [tk₄, htq]) (by rw [st₄, hst]) hG
        rw [eo', el', et'] at h
        exact h
      · rw [hlenF, length_siteDefs (coreWidth nb nP nC) inProgram outP carries island blkC blkT blkL hlenC hlenT hlenL g]
        have h1 := hW f
        have h2 := hW g
        set W := coreWidth nb nP nC
        set a := W * evalVisits carries island f
        set b := W * evalVisits carries island g
        have e : start + a + b - W + W = start + (a + b) := by omega
        exact htens v f g hv hc _ _ (by rw [e]; exact bB)
  | _ =>
      intro v hv hc tq start htq _ hrels
      rw [← hc] at hrels ⊢
      rw [siteDefs_of_isEvalLeaf _ _ _ _ _ _ _ _ (by rw [hc]; trivial)]
      have hb := block3Rel_of_relsAt_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc (node v) v hrels
      rw [walkRels_of_isEvalLeaf carries island armCL armCR armTL armTR nb nP nC nz dr oc (by rw [hc]; trivial),
        length_blockRels3, Nat.add_sub_cancel] at hb
      exact hleaf v hv (by rw [hc]; trivial) _ start (by rw [htq]) hb

end WalkDenote

/-! ## Blocks of unions and blocks with fibres of a label -/

section UnionBlocks

variable {nb nP nC : ℕ} {r₀ N q : ℕ} {dom : (Fin N → Fin q) → Prop} {lab : ℕ → (Fin N → Fin q) → Fin r₀}
  {rel : ℕ → (Fin N → Fin q) → Prop}

variable (nb nP nC) in
/-- **A block of unions**: at every definition the union of the pieces naming the given lists of definitions. -/
def unionsBlock (sup : Fin nb → List (List ℕ)) (dir : Fin nb → Fin nP → List (List ℕ))
    (out : Fin nb → Fin nC → List (List ℕ)) : FoldDefs r₀ :=
  block3 nb nP nC (fun col => unionDef (sup col)) (fun col r => unionDef (dir col r))
    (fun col K => unionDef (out col K))

variable (nb nP nC) in
/-- The unions block has the core width. -/
theorem length_unionsBlock (sup : Fin nb → List (List ℕ)) (dir : Fin nb → Fin nP → List (List ℕ))
    (out : Fin nb → Fin nC → List (List ℕ)) :
    (unionsBlock (r₀ := r₀) nb nP nC sup dir out).length = coreWidth nb nP nC :=
  length_block3 nb nP nC _ _ _

/-- **The identities of a block of unions** placed at `B`: the pieces name definitions before `B`, and the relations of
the block are the unions of their pieces on the domain. -/
theorem denotesAt_unionsBlock {B : ℕ} {sup : Fin nb → List (List ℕ)} {dir : Fin nb → Fin nP → List (List ℕ)}
    {out : Fin nb → Fin nC → List (List ℕ)} {nz : Fin nb → (Fin N → Fin q) → Prop}
    {dr : Fin nb → Fin nP → (Fin N → Fin q) → Prop} {oc : Fin nb → Fin nC → (Fin N → Fin q) → Prop}
    (hB : Block3Rel nb nP nC rel B nz dr oc)
    (hlt : (∀ col, ∀ js ∈ sup col, ∀ j ∈ js, j < B) ∧ (∀ col r, ∀ js ∈ dir col r, ∀ j ∈ js, j < B) ∧
      ∀ col K, ∀ js ∈ out col K, ∀ j ∈ js, j < B)
    (hS : ∀ col z, nz col z ↔ dom z ∧ ∃ js ∈ sup col, ∀ j ∈ js, rel j z)
    (hD : ∀ col r z, dr col r z ↔ dom z ∧ ∃ js ∈ dir col r, ∀ j ∈ js, rel j z)
    (hO : ∀ col K z, oc col K z ↔ dom z ∧ ∃ js ∈ out col K, ∀ j ∈ js, rel j z) :
    DenotesAt dom lab B (unionsBlock (r₀ := r₀) nb nP nC sup dir out) rel :=
  denotesAt_block3 hB (fun col => (defDenotes_unionDef (hlt.1 col) (hS col)).mono (Nat.le_add_right _ _))
    (fun col r => (defDenotes_unionDef (hlt.2.1 col r) (hD col r)).mono (by omega))
    (fun col K => (defDenotes_unionDef (hlt.2.2 col K) (hO col K)).mono (by omega))

variable (nb nP nC) in
/-- **A block of unions whose directions are fibres of labels on its supports**, the block placed at `B`: the direction
at a column and a label `r` is the fibre, at the code of `r`, of the label `lb col` read on the support at the
column. -/
def fibresBlock (B : ℕ) (sup : Fin nb → List (List ℕ)) (lb : Fin nb → ℕ) (code : Fin nP → Fin r₀)
    (out : Fin nb → Fin nC → List (List ℕ)) : FoldDefs r₀ :=
  block3 nb nP nC (fun col => unionDef (sup col)) (fun col r => fibreDef (B + col) (lb col) (code r))
    (fun col K => unionDef (out col K))

variable (nb nP nC) in
/-- The fibres block has the core width. -/
theorem length_fibresBlock (B : ℕ) (sup : Fin nb → List (List ℕ)) (lb : Fin nb → ℕ) (code : Fin nP → Fin r₀)
    (out : Fin nb → Fin nC → List (List ℕ)) : (fibresBlock nb nP nC B sup lb code out).length = coreWidth nb nP nC :=
  length_block3 nb nP nC _ _ _

/-- **The identities of a block whose directions are fibres** placed at `B`: the supports and output classes as in
`denotesAt_unionsBlock`, and every direction at a label `r` the fibre, at the code of `r`, of the label read at its
column on the support. -/
theorem denotesAt_fibresBlock {B : ℕ} {sup : Fin nb → List (List ℕ)} {lb : Fin nb → ℕ} {code : Fin nP → Fin r₀}
    {out : Fin nb → Fin nC → List (List ℕ)} {nz : Fin nb → (Fin N → Fin q) → Prop}
    {dr : Fin nb → Fin nP → (Fin N → Fin q) → Prop} {oc : Fin nb → Fin nC → (Fin N → Fin q) → Prop}
    (hB : Block3Rel nb nP nC rel B nz dr oc)
    (hlt : (∀ col, ∀ js ∈ sup col, ∀ j ∈ js, j < B) ∧ ∀ col K, ∀ js ∈ out col K, ∀ j ∈ js, j < B)
    (hS : ∀ col z, nz col z ↔ dom z ∧ ∃ js ∈ sup col, ∀ j ∈ js, rel j z)
    (hD : ∀ col r z, dr col r z ↔ nz col z ∧ lab (lb col) z = code r)
    (hO : ∀ col K z, oc col K z ↔ dom z ∧ ∃ js ∈ out col K, ∀ j ∈ js, rel j z) :
    DenotesAt dom lab B (fibresBlock nb nP nC B sup lb code out) rel :=
  denotesAt_block3 hB (fun col => (defDenotes_unionDef (hlt.1 col) (hS col)).mono (Nat.le_add_right _ _))
    (fun col r => defDenotes_fibreDef (by have := col.isLt; have := mk_lt nb nP col r; omega)
      (fun z => by rw [hB.1 col]; exact hD col r z))
    (fun col K => (defDenotes_unionDef (hlt.2 col K) (hO col K)).mono (by omega))

end UnionBlocks

end SymPlGH.Evaluation.Odd.Record
