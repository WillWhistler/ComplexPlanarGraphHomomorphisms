module

public import SymPlGH.Decision.Even.Product
public import SymPlGH.Decision.Even.EndState

@[expose] public section

attribute [local simp] Function.swap

noncomputable section

/-!
# Plane trees of physical pieces and the rules of the interval calculation

Section 42: a tree is a finite plane tree of COPY vertices, strips and decoders on that strand joined along
the physical legs, with bends allowed; all old ports are kept free. It is rooted at the cut or the first mark,
and a proper subtree has the physical leg to its parent open. At a vertex the conjugated piece entries and the
child columns are inserted in cyclic order from the parent slot and matching parent legs are contracted;
independently the piece's old letters are decomposed and their names concatenated with the children's interval
names in contour order, and each concatenation is compressed by successive `d^*`, with every intermediate name
and multiplicity. Rooting any tree gives such a derivation.

A piece alphabet (`PieceAlphabet`) has physical leg kinds with colour types, old letters with
assignment types and decompositions into names, and pieces: each piece has a parent leg (a kind, or
none at the root corner), a list of slots after the parent slot in cyclic order (a physical leg of a
kind, filled by a child subtree, or an old letter), and a tensor from the colours of its slots to
the colours of its parent leg. A tree (`PieceTree`) is a piece with its slots filled (`PieceFill`). Its state
(`PieceTree.state`) contracts the piece tensor with the Kronecker product of the slot matrices (children
states, identities on old letters); its interval is the product of the slot intervals in contour
order, decomposed by iterating `Decomposition.prod` (`PieceTree.dec`).

The rules (`treeRules`) are: the unit (nullary), appending an old letter at a summand of its
decomposition and a summand of `d` (unary), appending a child at a summand of `d` (binary), and the
contraction with the piece tensor (unary). `PieceTree.comp_mem` proves that every component of every
tree state lies in the closure of the rules: the derivation follows the tree. A tree with no
parent leg (rooted at a vertex corner) gives the spans `U_i`; a tree whose parent leg is a mark of
the left shore gives the spans `R_i`.
-/

namespace SymPlGH.Decision.Even

open Matrix
open scoped Kronecker

variable {K : Type} [Field K] {ι : Type} {Hc : ι → Type} [∀ i, Fintype (Hc i)]
  [∀ i, DecidableEq (Hc i)]

/-- **A piece alphabet** (Section 42, the physical pieces with the old letters). -/
structure PieceAlphabet (K : Type) [Field K] {ι : Type} (Hc : ι → Type) [∀ i, Fintype (Hc i)]
    [∀ i, DecidableEq (Hc i)] where
  /-- The kinds of physical legs. -/
  Kind : Type
  /-- The colours of a physical leg. -/
  P : Kind → Type
  [finP : ∀ k, Fintype (P k)]
  [decP : ∀ k, DecidableEq (P k)]
  /-- The old letters. -/
  Old : Type
  /-- The assignments of an old letter. -/
  OA : Old → Type
  [finOA : ∀ o, Fintype (OA o)]
  [decOA : ∀ o, DecidableEq (OA o)]
  /-- The decomposition of an old letter into names. -/
  odec : ∀ o, Decomposition (K := K) Hc (OA o)
  /-- The pieces. -/
  Piece : Type
  /-- The parent leg of a piece (none at a root corner). -/
  parent : Piece → Option Kind
  /-- The slots after the parent slot in cyclic order. -/
  sig : Piece → List (Kind ⊕ Old)

attribute [instance] PieceAlphabet.finP PieceAlphabet.decP PieceAlphabet.finOA PieceAlphabet.decOA

namespace PieceAlphabet

variable (A : PieceAlphabet K Hc)

/-- The colours of a parent leg (one colour at a root corner). -/
def PO : Option A.Kind → Type
  | none => Unit
  | some k => A.P k

/-- For every `l`, `A.PO l` is finite. -/
instance instFintypePO : ∀ l, Fintype (A.PO l)
  | none => inferInstanceAs (Fintype Unit)
  | some k => inferInstanceAs (Fintype (A.P k))

/-- For every `l`, equality on `A.PO l` is decidable. -/
instance instDecPO : ∀ l, DecidableEq (A.PO l)
  | none => inferInstanceAs (DecidableEq Unit)
  | some k => inferInstanceAs (DecidableEq (A.P k))

/-- The colours of a slot. -/
def SlotCol : A.Kind ⊕ A.Old → Type
  | .inl k => A.P k
  | .inr o => A.OA o

/-- For every `s`, `A.SlotCol s` is finite. -/
instance instFintypeSlotCol : ∀ s, Fintype (A.SlotCol s)
  | .inl k => inferInstanceAs (Fintype (A.P k))
  | .inr o => inferInstanceAs (Fintype (A.OA o))

/-- For every `s`, equality on `A.SlotCol s` is decidable. -/
instance instDecSlotCol : ∀ s, DecidableEq (A.SlotCol s)
  | .inl k => inferInstanceAs (DecidableEq (A.P k))
  | .inr o => inferInstanceAs (DecidableEq (A.OA o))

/-- The colours of a list of slots. -/
def SigCol : List (A.Kind ⊕ A.Old) → Type
  | [] => Unit
  | s :: l => A.SlotCol s × SigCol l

/-- For every `l`, `A.SigCol l` is finite. -/
instance instFintypeSigCol : ∀ l, Fintype (A.SigCol l)
  | [] => inferInstanceAs (Fintype Unit)
  | s :: l => @instFintypeProd _ _ (A.instFintypeSlotCol s) (instFintypeSigCol l)

/-- For every `l`, equality on `A.SigCol l` is decidable. -/
instance instDecSigCol : ∀ l, DecidableEq (A.SigCol l)
  | [] => inferInstanceAs (DecidableEq Unit)
  | s :: l => @instDecidableEqProd _ _ (A.instDecSlotCol s) (instDecSigCol l)

end PieceAlphabet

mutual
/-- A plane tree of pieces with the given parent leg. -/
inductive PieceTree (A : PieceAlphabet K Hc) : Option A.Kind → Type
  | node (π : A.Piece) (f : PieceFill A (A.sig π)) : PieceTree A (A.parent π)

/-- The slots of a piece, filled in cyclic order: an old letter stays a free old port, a physical
leg carries a child subtree. -/
inductive PieceFill (A : PieceAlphabet K Hc) : List (A.Kind ⊕ A.Old) → Type
  | nil : PieceFill A []
  | old (o : A.Old) {l : List (A.Kind ⊕ A.Old)} (rest : PieceFill A l) : PieceFill A (.inr o :: l)
  | child {k : A.Kind} (t : PieceTree A (some k)) {l : List (A.Kind ⊕ A.Old)} (rest : PieceFill A l) :
      PieceFill A (.inl k :: l)
end

variable {A : PieceAlphabet K Hc}

mutual
/-- The assignments of the interval of a tree (its free old ports in contour order). -/
def PieceTree.Y : {l : Option A.Kind} → PieceTree A l → Type
  | _, .node _ f => f.Y
/-- The assignments of the intervals of a fill. -/
def PieceFill.Y : {s : List (A.Kind ⊕ A.Old)} → PieceFill A s → Type
  | _, .nil => Unit
  | _, .old o rest => A.OA o × rest.Y
  | _, .child t rest => t.Y × rest.Y
end

mutual
/-- The leaves of a piece tree are finite. -/
@[instance_reducible] def PieceTree.instFintype : {l : Option A.Kind} → (t : PieceTree A l) → Fintype t.Y
  | _, .node _ f => f.instFintype
/-- The leaves of a piece fill are finite. -/
@[instance_reducible] def PieceFill.instFintype : {s : List (A.Kind ⊕ A.Old)} → (f : PieceFill A s) → Fintype f.Y
  | _, .nil => inferInstanceAs (Fintype Unit)
  | _, .old o rest => @instFintypeProd _ _ _ rest.instFintype
  | _, .child t rest => @instFintypeProd _ _ t.instFintype rest.instFintype
end

mutual
/-- The leaves of a piece tree have decidable equality. -/
@[instance_reducible] def PieceTree.instDec : {l : Option A.Kind} → (t : PieceTree A l) → DecidableEq t.Y
  | _, .node _ f => f.instDec
/-- The leaves of a piece fill have decidable equality. -/
@[instance_reducible] def PieceFill.instDec : {s : List (A.Kind ⊕ A.Old)} → (f : PieceFill A s) → DecidableEq f.Y
  | _, .nil => inferInstanceAs (DecidableEq Unit)
  | _, .old o rest => @instDecidableEqProd _ _ _ rest.instDec
  | _, .child t rest => @instDecidableEqProd _ _ t.instDec rest.instDec
end

attribute [instance] PieceTree.instFintype PieceFill.instFintype PieceTree.instDec PieceFill.instDec

variable (T : ∀ π, Matrix (A.PO (A.parent π)) (A.SigCol (A.sig π)) K) (N : NameData (K := K) Hc)

mutual
/-- **The state of a tree** (Section 42): the piece tensor contracted with the slot matrices. -/
def PieceTree.state : {l : Option A.Kind} → (t : PieceTree A l) → Matrix (A.PO l) t.Y K
  | _, .node π f => T π * f.mat
/-- The slot matrices of a fill: identities on old letters, children states on physical legs. -/
def PieceFill.mat : {s : List (A.Kind ⊕ A.Old)} → (f : PieceFill A s) → Matrix (A.SigCol s) f.Y K
  | _, .nil => (1 : Matrix Unit Unit K)
  | _, .old o rest => (1 : Matrix (A.OA o) (A.OA o) K) ⊗ₖ rest.mat
  | _, .child t rest => t.state ⊗ₖ rest.mat
end

/-- The decomposition of the one-point interval: one summand of name zero. -/
def unitDec : Decomposition (K := K) Hc Unit where
  β := Unit
  name _ := N.zero
  col _ := Matrix.of fun _ _ => 1
  row _ := Matrix.of fun _ _ => 1
  resolve := by ext; simp [Matrix.mul_apply]

mutual
/-- **The decomposition of the interval of a tree** (Section 42: names concatenated in contour order
and compressed by the `d^*`). -/
def PieceTree.dec : {l : Option A.Kind} → (t : PieceTree A l) → Decomposition (K := K) Hc t.Y
  | _, .node _ f => f.dec
/-- The decomposition of the intervals of a fill. -/
def PieceFill.dec : {s : List (A.Kind ⊕ A.Old)} → (f : PieceFill A s) → Decomposition (K := K) Hc f.Y
  | _, .nil => unitDec N
  | _, .old o rest => (A.odec o).prod rest.dec N.dec
  | _, .child t rest => t.dec.prod rest.dec N.dec
end

section RuleShapes

variable {τ : Type*} {V : τ → Type} [∀ t, AddCommGroup (V t)] [∀ t, Module K (V t)]

/-- A nullary rule with a fixed value. -/
abbrev ruleConst {t : τ} (v : V t) : Rule K V t :=
  ⟨0, Fin.elim0, MultilinearMap.constOfIsEmpty (RingHom.id K) _ v⟩

/-- A unary rule from a linear map. -/
abbrev ruleOfLinear {s t : τ} (f : V s →ₗ[K] V t) : Rule K V t :=
  ⟨1, fun _ => s, MultilinearMap.ofSubsingleton (RingHom.id K) (V s) (V t) 0 f⟩

/-- The bilinear map of two inputs as a multilinear map. -/
def bilinMulti {s₁ s₂ t : τ} (f : V s₁ →ₗ[K] V s₂ →ₗ[K] V t) :
    MultilinearMap (RingHom.id K) (fun i : Fin 2 => V (![s₁, s₂] i)) (V t) where
  toFun x := f (x 0) (x 1)
  map_update_add' x i a b := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [Function.update_self, Function.update_self, Function.update_self,
        Function.update_of_ne (show (1 : Fin 2) ≠ 0 by simp),
        Function.update_of_ne (show (1 : Fin 2) ≠ 0 by simp),
        Function.update_of_ne (show (1 : Fin 2) ≠ 0 by simp)]
      exact LinearMap.congr_fun (f.map_add (a : V s₁) b) _
    · rw [Function.update_self, Function.update_self, Function.update_self,
        Function.update_of_ne (show (0 : Fin 2) ≠ 1 by simp),
        Function.update_of_ne (show (0 : Fin 2) ≠ 1 by simp),
        Function.update_of_ne (show (0 : Fin 2) ≠ 1 by simp)]
      exact (f (x 0)).map_add (a : V s₂) b
  map_update_smul' x i c a := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [Function.update_self, Function.update_self,
        Function.update_of_ne (show (1 : Fin 2) ≠ 0 by simp),
        Function.update_of_ne (show (1 : Fin 2) ≠ 0 by simp)]
      exact LinearMap.congr_fun (f.map_smul c (a : V s₁)) _
    · rw [Function.update_self, Function.update_self,
        Function.update_of_ne (show (0 : Fin 2) ≠ 1 by simp),
        Function.update_of_ne (show (0 : Fin 2) ≠ 1 by simp)]
      exact (f (x 0)).map_smul c (a : V s₂)

/-- A binary rule from a bilinear map. -/
abbrev ruleOfBilinear {s₁ s₂ t : τ} (f : V s₁ →ₗ[K] V s₂ →ₗ[K] V t) : Rule K V t :=
  ⟨2, ![s₁, s₂], bilinMulti f⟩

variable {R : ∀ t, Set (Rule K V t)}

/-- A vector given by a constant rule lies in the closure. -/
theorem const_mem_closure {t : τ} {v : V t} (h : ruleConst v ∈ R t) : v ∈ closure R t :=
  by
  have := Derived.rule (ruleConst v) h (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  exact Submodule.subset_span this

/-- If a linear map is a rule, it maps the closure at `s` into the closure at `t`. -/
theorem linear_mem_closure {s t : τ} {f : V s →ₗ[K] V t} (h : ruleOfLinear f ∈ R t) {x : V s}
    (hx : x ∈ closure R s) : f x ∈ closure R t := by
  have := closure_closed (R := R) t (ruleOfLinear f) h (fun _ => x) (fun _ => hx)
  exact this

/-- If a bilinear map is a rule, it maps pairs in the closures into the closure. -/
theorem bilinear_mem_closure {s₁ s₂ t : τ} {f : V s₁ →ₗ[K] V s₂ →ₗ[K] V t}
    (h : ruleOfBilinear f ∈ R t) {x : V s₁} {y : V s₂} (hx : x ∈ closure R s₁)
    (hy : y ∈ closure R s₂) : f x y ∈ closure R t := by
  let z : ∀ i : Fin 2, V (![s₁, s₂] i) := Fin.cases (motive := fun i => V (![s₁, s₂] i)) x
    (fun j => Fin.cases (motive := fun j : Fin 1 => V (![s₁, s₂] j.succ)) y finZeroElim j)
  have hz : ∀ i, z i ∈ closure R (![s₁, s₂] i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hx
    · refine Fin.cases ?_ (fun k => k.elim0) j
      exact hy
  exact closure_closed (R := R) t (ruleOfBilinear f) h z hz

end RuleShapes


variable (A) in
/-- The types of the interval calculation: subtrees by parent leg and name, partial fills by
remaining slot list and name. -/
abbrev TreeType := (Option A.Kind × ι) ⊕ (List (A.Kind ⊕ A.Old) × ι)

variable (A) in
/-- The space of a type: components of subtree states and of fills. -/
@[reducible] def TreeSpace : TreeType A → Type
  | .inl (l, i) => Matrix (A.PO l) (Hc i) K
  | .inr (s, i) => Matrix (A.SigCol s) (Hc i) K

/-- The additive group structure on the space of every tree. -/
instance TreeSpace.instAddCommGroup : ∀ t, AddCommGroup (TreeSpace (K := K) A t)
  | .inl (l, i) => inferInstanceAs (AddCommGroup (Matrix (A.PO l) (Hc i) K))
  | .inr (s, i) => inferInstanceAs (AddCommGroup (Matrix (A.SigCol s) (Hc i) K))

/-- The `K`-module structure on the space of every tree. -/
instance TreeSpace.instModule : ∀ t, Module K (TreeSpace (K := K) A t)
  | .inl (l, i) => inferInstanceAs (Module K (Matrix (A.PO l) (Hc i) K))
  | .inr (s, i) => inferInstanceAs (Module K (Matrix (A.SigCol s) (Hc i) K))

/-- Contraction with the piece tensor. -/
def nodeLin (π : A.Piece) (i : ι) :
    TreeSpace (K := K) A (.inr (A.sig π, i)) →ₗ[K] TreeSpace (K := K) A (.inl (A.parent π, i)) where
  toFun x := T π * (x : Matrix (A.SigCol (A.sig π)) (Hc i) K)
  map_add' x y := Matrix.mul_add (T π) x y
  map_smul' c x := Matrix.mul_smul (T π) c x

/-- `(x, y) ↦ (x ⊗ y) · D` as a bilinear map. -/
def kronMulBil {X₁ X₂ Y₁ Y₂ Z : Type} [Fintype Y₁] [Fintype Y₂] (D : Matrix (Y₁ × Y₂) Z K) :
    Matrix X₁ Y₁ K →ₗ[K] Matrix X₂ Y₂ K →ₗ[K] Matrix (X₁ × X₂) Z K :=
  LinearMap.mk₂ K (fun x y => (x ⊗ₖ y) * D)
    (fun x x' y => by rw [add_kronecker, Matrix.add_mul])
    (fun c x y => by rw [smul_kronecker, Matrix.smul_mul])
    (fun x y y' => by rw [kronecker_add, Matrix.add_mul])
    (fun c x y => by rw [kronecker_smul, Matrix.smul_mul])

/-- Appending an old letter at the summand `b` of its decomposition, compressed at the summand `e`
of `d`. -/
def oldLin (o : A.Old) (l : List (A.Kind ⊕ A.Old)) (b : (A.odec o).β) (j : ι)
    (e : (N.dec ((A.odec o).name b) j).β) :
    TreeSpace (K := K) A (.inr (l, j)) →ₗ[K]
      TreeSpace (K := K) A (.inr (.inr o :: l, (N.dec ((A.odec o).name b) j).name e)) :=
  kronMulBil (X₂ := A.SigCol l) (Y₂ := Hc j) ((N.dec ((A.odec o).name b) j).row e)ᵀ ((A.odec o).row b)ᵀ

/-- Appending a child at the summand `e` of `d`. -/
def childBil (k : A.Kind) (l : List (A.Kind ⊕ A.Old)) (i j : ι) (e : (N.dec i j).β) :
    TreeSpace (K := K) A (.inl (some k, i)) →ₗ[K] TreeSpace (K := K) A (.inr (l, j)) →ₗ[K]
      TreeSpace (K := K) A (.inr (.inl k :: l, (N.dec i j).name e)) :=
  kronMulBil (X₁ := A.P k) (X₂ := A.SigCol l) ((N.dec i j).row e)ᵀ

/-- The value of the unit rule: the component of the empty fill. -/
def unitVal : TreeSpace (K := K) A (.inr ([], N.zero)) :=
  (1 : Matrix Unit Unit K) * ((unitDec N).row ())ᵀ

/-- **The rules of the interval calculation** (Section 42) for a piece alphabet with piece tensors
`T` and names `N`. -/
def treeRuleSet : Set (Σ t : TreeType A, Rule K (TreeSpace (K := K) A) t) :=
  {p | p = ⟨_, ruleConst (unitVal N)⟩ ∨
    (∃ π i, p = ⟨_, ruleOfLinear (nodeLin T π i)⟩) ∨
    (∃ o l b j e, p = ⟨_, ruleOfLinear (oldLin N o l b j e)⟩) ∨
    (∃ k l i j e, p = ⟨_, ruleOfBilinear (childBil N k l i j e)⟩)}

/-- The rules into one type. -/
def treeRules (t : TreeType A) : Set (Rule K (TreeSpace (K := K) A) t) :=
  {r | ⟨t, r⟩ ∈ treeRuleSet T N}

mutual
/-- **Rooting a tree gives a derivation** (Theorem 42.1): every component of the state of a tree, at
every summand of the decomposition of its interval, lies in the closure of the rules. -/
theorem PieceTree.comp_mem : ∀ {l : Option A.Kind} (t : PieceTree A l) (b : (t.dec N).β),
    t.state T * ((t.dec N).row b)ᵀ ∈ closure (treeRules T N) (.inl (l, (t.dec N).name b))
  | _, .node π f, b => by
    have h := PieceFill.comp_mem f b
    have e : (PieceTree.node π f).state T * (((PieceTree.node π f).dec N).row b)ᵀ =
        nodeLin T π ((f.dec N).name b) (f.mat T * ((f.dec N).row b)ᵀ) := by
      change T π * f.mat T * ((f.dec N).row b)ᵀ = T π * (f.mat T * ((f.dec N).row b)ᵀ)
      rw [Matrix.mul_assoc]
    rw [e]
    refine linear_mem_closure ?_ h
    simp only [treeRules, treeRuleSet, Set.mem_ofPred_eq]
    exact Or.inr (Or.inl ⟨π, _, rfl⟩)
/-- The components of the fills lie in the closure of the rules. -/
theorem PieceFill.comp_mem : ∀ {s : List (A.Kind ⊕ A.Old)} (f : PieceFill A s) (q : (f.dec N).β),
    f.mat T * ((f.dec N).row q)ᵀ ∈ closure (treeRules T N) (.inr (s, (f.dec N).name q))
  | _, .nil, q => by
    have e : (PieceFill.nil : PieceFill A []).mat T * (((PieceFill.nil : PieceFill A []).dec N).row q)ᵀ = unitVal N := rfl
    rw [e]
    refine const_mem_closure ?_
    simp only [treeRules, treeRuleSet, Set.mem_ofPred_eq]
    exact Or.inl rfl
  | _, .old o rest, q => by
    rcases q with ⟨⟨b, c⟩, e⟩
    have h := PieceFill.comp_mem rest c
    have eq : (PieceFill.old o rest).mat T * (((PieceFill.old o rest).dec N).row ⟨⟨b, c⟩, e⟩)ᵀ =
        oldLin N o _ b ((rest.dec N).name c) e (rest.mat T * ((rest.dec N).row c)ᵀ) := by
      change ((1 : Matrix (A.OA o) (A.OA o) K) ⊗ₖ rest.mat T) *
          (((A.odec o).prod (rest.dec N) N.dec).row ⟨⟨b, c⟩, e⟩)ᵀ = _
      refine (prod_component (A.odec o) (rest.dec N) N.dec
        ((1 : Matrix (A.OA o) (A.OA o) K) ⊗ₖ rest.mat T) ⟨⟨b, c⟩, e⟩).trans ?_
      rw [← Matrix.kroneckerMap_transpose, ← mul_kronecker_mul, Matrix.one_mul]
      rfl
    rw [eq]
    refine linear_mem_closure ?_ h
    simp only [treeRules, treeRuleSet, Set.mem_ofPred_eq]
    exact Or.inr (Or.inr (Or.inl ⟨o, _, b, _, e, rfl⟩))
  | _, .child t rest, q => by
    rcases q with ⟨⟨b, c⟩, e⟩
    have h₁ := PieceTree.comp_mem t b
    have h₂ := PieceFill.comp_mem rest c
    have eq : (PieceFill.child t rest).mat T * (((PieceFill.child t rest).dec N).row ⟨⟨b, c⟩, e⟩)ᵀ =
        childBil N _ _ ((t.dec N).name b) ((rest.dec N).name c) e
          (t.state T * ((t.dec N).row b)ᵀ) (rest.mat T * ((rest.dec N).row c)ᵀ) := by
      change (t.state T ⊗ₖ rest.mat T) * (((t.dec N).prod (rest.dec N) N.dec).row ⟨⟨b, c⟩, e⟩)ᵀ = _
      refine (prod_component (t.dec N) (rest.dec N) N.dec (t.state T ⊗ₖ rest.mat T)
        ⟨⟨b, c⟩, e⟩).trans ?_
      rw [← Matrix.kroneckerMap_transpose, ← mul_kronecker_mul]
      rfl
    rw [eq]
    refine bilinear_mem_closure ?_ h₁ h₂
    simp only [treeRules, treeRuleSet, Set.mem_ofPred_eq]
    exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, e, rfl⟩))
end

end SymPlGH.Decision.Even
