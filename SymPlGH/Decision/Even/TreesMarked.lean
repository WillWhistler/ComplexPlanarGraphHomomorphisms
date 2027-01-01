module

public import SymPlGH.Decision.Even.Trees

@[expose] public section

attribute [local simp] Function.swap

noncomputable section

/-!
# Plane trees with a mark inside

Section 42: every physical leg is closed by a tree edge except for zero, one or two marks, and a marked tree
begins at its first mark. A proper subtree has the physical leg to its parent open; its contour, cut there,
has either no mark or just the second mark, so consists of one old word or two separated by that mark, and one
keeps its parent leg, any mark, and one name per word.

A marked tree (`MTree`) is a tree of pieces in which one physical slot of the mark kind `mk` is left
open as a mark (`MFill.mark`), either at the piece or inside a child. Its interval splits at the
mark into the part before (`Yb`) and after (`Ya`), each decomposed into names (`Db`, `Da`); its
state is a matrix from the parent colours to `Yb × (mark colours × Ya)`. The joint rules
(`jointRules`) are the rules of the unmarked trees, lifted, and the marked rules: starting at the
mark, appending an old letter or an unmarked child before the mark, appending an unmarked rest after
a marked child, and the contraction with the piece tensor. `MTree.comp_mem` proves that every split
component of every marked tree state lies in the closure of the joint rules.
-/

namespace SymPlGH.Decision.Even

open Matrix
open scoped Kronecker

variable {K : Type} [Field K] {ι : Type} {Hc : ι → Type} [∀ i, Fintype (Hc i)]
  [∀ i, DecidableEq (Hc i)] {A : PieceAlphabet K Hc}

variable (A) in
/-- The types of marked subtrees and fills: parent leg or remaining slots, the name before the
mark and the name after it. -/
abbrev MType := (Option A.Kind × ι × ι) ⊕ (List (A.Kind ⊕ A.Old) × ι × ι)

variable (A) in
/-- The joint types. -/
abbrev JType := TreeType A ⊕ MType A

variable (A) in
/-- The joint spaces; on marked types the columns are a name, a mark colour and a name. -/
@[reducible] def JSpace (mk : A.Kind) : JType A → Type
  | .inl t => TreeSpace (K := K) A t
  | .inr (.inl (l, i, j)) => Matrix (A.PO l) (Hc i × (A.P mk × Hc j)) K
  | .inr (.inr (s, i, j)) => Matrix (A.SigCol s) (Hc i × (A.P mk × Hc j)) K

/-- The additive group structure on the space of every marked tree. -/
instance JSpace.instAddCommGroup (mk : A.Kind) : ∀ t, AddCommGroup (JSpace (K := K) A mk t)
  | .inl t => TreeSpace.instAddCommGroup t
  | .inr (.inl (l, i, j)) => inferInstanceAs (AddCommGroup (Matrix (A.PO l) (Hc i × (A.P mk × Hc j)) K))
  | .inr (.inr (s, i, j)) =>
    inferInstanceAs (AddCommGroup (Matrix (A.SigCol s) (Hc i × (A.P mk × Hc j)) K))

/-- The `K`-module structure on the space of every marked tree. -/
instance JSpace.instModule (mk : A.Kind) : ∀ t, Module K (JSpace (K := K) A mk t)
  | .inl t => TreeSpace.instModule t
  | .inr (.inl (l, i, j)) => inferInstanceAs (Module K (Matrix (A.PO l) (Hc i × (A.P mk × Hc j)) K))
  | .inr (.inr (s, i, j)) =>
    inferInstanceAs (Module K (Matrix (A.SigCol s) (Hc i × (A.P mk × Hc j)) K))

/-- An unmarked rule as a joint rule. -/
def liftRule (mk : A.Kind) {t : TreeType A} (r : Rule K (TreeSpace (K := K) A) t) :
    Rule K (JSpace (K := K) A mk) (.inl t) :=
  ⟨r.arity, fun i => .inl (r.input i), r.map⟩

/-- Vectors derived by the tree rules are derived by the lifted joint rules. -/
theorem derived_lift (mk : A.Kind) {R : ∀ t, Set (Rule K (TreeSpace (K := K) A) t)}
    {R' : ∀ t, Set (Rule K (JSpace (K := K) A mk) t)}
    (hR : ∀ t, ∀ r ∈ R t, liftRule mk r ∈ R' (.inl t)) {t : TreeType A} {v : TreeSpace (K := K) A t}
    (h : Derived R t v) : Derived R' (.inl t) v := by
  induction h with
  | rule r hr x _ ih => exact Derived.rule (liftRule mk r) (hR _ r hr) x ih

/-- The closure of the tree rules lies in the closure of the lifted joint rules. -/
theorem closure_lift (mk : A.Kind) {R : ∀ t, Set (Rule K (TreeSpace (K := K) A) t)}
    {R' : ∀ t, Set (Rule K (JSpace (K := K) A mk) t)}
    (hR : ∀ t, ∀ r ∈ R t, liftRule mk r ∈ R' (.inl t)) {t : TreeType A} {v : TreeSpace (K := K) A t}
    (h : v ∈ closure R t) : v ∈ closure R' (.inl t) := by
  refine Submodule.span_induction (fun x hx => Submodule.subset_span (derived_lift mk hR hx))
    (zero_mem _) (fun x y _ _ hx hy => add_mem hx hy) (fun c x _ hx => Submodule.smul_mem _ c hx) h


mutual
/-- A plane tree of pieces with one mark of the kind `mk` inside. -/
inductive MTree (A : PieceAlphabet K Hc) (mk : A.Kind) : Option A.Kind → Type
  | node (π : A.Piece) (f : MFill A mk (A.sig π)) : MTree A mk (A.parent π)

/-- The slots of a piece with one mark inside: at this slot, before it (an old letter or an
unmarked child), or inside a child (followed by unmarked slots). -/
inductive MFill (A : PieceAlphabet K Hc) (mk : A.Kind) : List (A.Kind ⊕ A.Old) → Type
  | mark {l : List (A.Kind ⊕ A.Old)} (rest : PieceFill A l) : MFill A mk (.inl mk :: l)
  | old (o : A.Old) {l : List (A.Kind ⊕ A.Old)} (rest : MFill A mk l) : MFill A mk (.inr o :: l)
  | childU {k : A.Kind} (t : PieceTree A (some k)) {l : List (A.Kind ⊕ A.Old)} (rest : MFill A mk l) :
      MFill A mk (.inl k :: l)
  | childM {k : A.Kind} (t : MTree A mk (some k)) {l : List (A.Kind ⊕ A.Old)} (rest : PieceFill A l) :
      MFill A mk (.inl k :: l)
end

variable {mk : A.Kind}

mutual
/-- The assignments of the interval before the mark. -/
def MTree.Yb : {l : Option A.Kind} → MTree A mk l → Type
  | _, .node _ f => f.Yb
/-- The assignments of the intervals before the mark of a fill. -/
def MFill.Yb : {s : List (A.Kind ⊕ A.Old)} → MFill A mk s → Type
  | _, .mark _ => Unit
  | _, .old o rest => A.OA o × rest.Yb
  | _, .childU t rest => t.Y × rest.Yb
  | _, .childM t _ => t.Yb
end

mutual
/-- The assignments of the interval after the mark. -/
def MTree.Ya : {l : Option A.Kind} → MTree A mk l → Type
  | _, .node _ f => f.Ya
/-- The assignments of the intervals after the mark of a fill. -/
def MFill.Ya : {s : List (A.Kind ⊕ A.Old)} → MFill A mk s → Type
  | _, .mark rest => rest.Y
  | _, .old _ rest => rest.Ya
  | _, .childU _ rest => rest.Ya
  | _, .childM t rest => t.Ya × rest.Y
end

mutual
/-- The `b`-leaves of a marked tree are finite. -/
@[instance_reducible] def MTree.finYb : {l : Option A.Kind} → (t : MTree A mk l) → Fintype t.Yb
  | _, .node _ f => f.finYb
/-- The `b`-leaves of a marked fill are finite. -/
@[instance_reducible] def MFill.finYb : {s : List (A.Kind ⊕ A.Old)} → (f : MFill A mk s) → Fintype f.Yb
  | _, .mark _ => inferInstanceAs (Fintype Unit)
  | _, .old _ rest => @instFintypeProd _ _ _ rest.finYb
  | _, .childU _ rest => @instFintypeProd _ _ _ rest.finYb
  | _, .childM t _ => t.finYb
end

mutual
/-- The `b`-leaves of a marked tree have decidable equality. -/
@[instance_reducible] def MTree.decYb : {l : Option A.Kind} → (t : MTree A mk l) → DecidableEq t.Yb
  | _, .node _ f => f.decYb
/-- The `b`-leaves of a marked fill have decidable equality. -/
@[instance_reducible] def MFill.decYb : {s : List (A.Kind ⊕ A.Old)} → (f : MFill A mk s) →
    DecidableEq f.Yb
  | _, .mark _ => inferInstanceAs (DecidableEq Unit)
  | _, .old _ rest => @instDecidableEqProd _ _ _ rest.decYb
  | _, .childU _ rest => @instDecidableEqProd _ _ _ rest.decYb
  | _, .childM t _ => t.decYb
end

mutual
/-- The `a`-leaves of a marked tree are finite. -/
@[instance_reducible] def MTree.finYa : {l : Option A.Kind} → (t : MTree A mk l) → Fintype t.Ya
  | _, .node _ f => f.finYa
/-- The `a`-leaves of a marked fill are finite. -/
@[instance_reducible] def MFill.finYa : {s : List (A.Kind ⊕ A.Old)} → (f : MFill A mk s) → Fintype f.Ya
  | _, .mark rest => rest.instFintype
  | _, .old _ rest => rest.finYa
  | _, .childU _ rest => rest.finYa
  | _, .childM t _ => @instFintypeProd _ _ t.finYa _
end

mutual
/-- The `a`-leaves of a marked tree have decidable equality. -/
@[instance_reducible] def MTree.decYa : {l : Option A.Kind} → (t : MTree A mk l) → DecidableEq t.Ya
  | _, .node _ f => f.decYa
/-- The `a`-leaves of a marked fill have decidable equality. -/
@[instance_reducible] def MFill.decYa : {s : List (A.Kind ⊕ A.Old)} → (f : MFill A mk s) →
    DecidableEq f.Ya
  | _, .mark rest => rest.instDec
  | _, .old _ rest => rest.decYa
  | _, .childU _ rest => rest.decYa
  | _, .childM t _ => @instDecidableEqProd _ _ t.decYa _
end

attribute [instance] MTree.finYb MFill.finYb MTree.decYb MFill.decYb MTree.finYa MFill.finYa
  MTree.decYa MFill.decYa

variable (T : ∀ π, Matrix (A.PO (A.parent π)) (A.SigCol (A.sig π)) K) (N : NameData (K := K) Hc)

mutual
/-- The state of a marked tree: columns before the mark, mark colour, after the mark. -/
def MTree.state : {l : Option A.Kind} → (t : MTree A mk l) → Matrix (A.PO l) (t.Yb × (A.P mk × t.Ya)) K
  | _, .node π f => T π * f.mat
/-- The slot matrix of a marked fill. -/
def MFill.mat : {s : List (A.Kind ⊕ A.Old)} → (f : MFill A mk s) →
    Matrix (A.SigCol s) (f.Yb × (A.P mk × f.Ya)) K
  | _, .mark rest => Matrix.of fun c y =>
      @ite _ ((c.1 : A.P mk) = y.2.1) (A.decP mk _ _) (rest.mat T c.2 y.2.2) 0
  | _, .old o rest => Matrix.of fun c y =>
      @ite _ ((c.1 : A.OA o) = y.1.1) (A.decOA o _ _) (rest.mat c.2 (y.1.2, y.2)) 0
  | _, .childU t rest => Matrix.of fun c y => t.state T c.1 y.1.1 * rest.mat c.2 (y.1.2, y.2)
  | _, .childM t rest => Matrix.of fun c y => t.state c.1 (y.1, (y.2.1, y.2.2.1)) * rest.mat T c.2 y.2.2.2
end

mutual
/-- The decomposition of the interval before the mark. -/
def MTree.Db : {l : Option A.Kind} → (t : MTree A mk l) → Decomposition (K := K) Hc t.Yb
  | _, .node _ f => f.Db
/-- The decomposition of the `b`-leaves of a marked fill. -/
def MFill.Db : {s : List (A.Kind ⊕ A.Old)} → (f : MFill A mk s) → Decomposition (K := K) Hc f.Yb
  | _, .mark _ => unitDec N
  | _, .old o rest => (A.odec o).prod rest.Db N.dec
  | _, .childU t rest => (t.dec N).prod rest.Db N.dec
  | _, .childM t _ => t.Db
end

mutual
/-- The decomposition of the interval after the mark. -/
def MTree.Da : {l : Option A.Kind} → (t : MTree A mk l) → Decomposition (K := K) Hc t.Ya
  | _, .node _ f => f.Da
/-- The decomposition of the `a`-leaves of a marked fill. -/
def MFill.Da : {s : List (A.Kind ⊕ A.Old)} → (f : MFill A mk s) → Decomposition (K := K) Hc f.Ya
  | _, .mark rest => rest.dec N
  | _, .old _ rest => rest.Da
  | _, .childU _ rest => rest.Da
  | _, .childM t rest => t.Da.prod (rest.dec N) N.dec
end



section Plain

/-- A fourfold sum may be reordered. -/
theorem sum4_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A five-fold sum can move its first summation variable to the end. -/
theorem sum_first_last5 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] (f : α → β → γ → δ → ε → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ b, ∑ a, ∑ c, ∑ d, ∑ e, f a b c d e := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, ∑ e, f a b c d e := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, ∑ e, f a b c d e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A threefold sum may be rotated. -/
theorem sum_rot3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → K) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {P S X O Hb Hi Hi' Ho R : Type} [Fintype Hb] [Fintype Hi] [Fintype Hi'] [DecidableEq P]

/-- The identity on a mark colour beside a matrix. -/
def markLinM (Hz : Type) : Matrix S R K →ₗ[K] Matrix (P × S) (Hz × (P × R)) K where
  toFun x := Matrix.of fun c h => if c.1 = h.2.1 then x c.2 h.2.2 else 0
  map_add' x y := by ext c h; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c x := by
    ext c' h; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- Compression of a row component and a split matrix before the mark. -/
def preLinM (D : Matrix Ho (Hb × Hi) K) (rb : Matrix Hb O K) :
    Matrix S (Hi × R) K →ₗ[K] Matrix (O × S) (Ho × R) K where
  toFun y := Matrix.of fun c h => ∑ h₁, ∑ h₂, D h.1 (h₁, h₂) * rb h₁ c.1 * y c.2 (h₂, h.2)
  map_add' x y := by
    ext c h; simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext c' h; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Compression of a component and a split matrix before the mark, bilinearly. -/
def preBilM (D : Matrix Ho (Hi × Hi') K) :
    Matrix X Hi K →ₗ[K] Matrix S (Hi' × R) K →ₗ[K] Matrix (X × S) (Ho × R) K :=
  LinearMap.mk₂ K (fun x y => Matrix.of fun c h => ∑ h₁, ∑ h₂, D h.1 (h₁, h₂) * x c.1 h₁ * y c.2 (h₂, h.2))
    (fun x x' y => by
      ext c h; simp only [Matrix.of_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      ext c' h; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun x y y' => by
      ext c h; simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      ext c' h; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- Compression after the mark of a split matrix and a component, bilinearly. -/
def postBilM (D : Matrix Ho (Hi × Hi') K) :
    Matrix X (Hb × (P × Hi)) K →ₗ[K] Matrix S Hi' K →ₗ[K] Matrix (X × S) (Hb × (P × Ho)) K :=
  LinearMap.mk₂ K (fun x y => Matrix.of fun c h => ∑ h₁, ∑ h₂, D h.2.2 (h₁, h₂) *
      x c.1 (h.1, (h.2.1, h₁)) * y c.2 h₂)
    (fun x x' y => by
      ext c h; simp only [Matrix.of_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      ext c' h; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun x y y' => by
      ext c h; simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      ext c' h; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- The split component of a matrix at rows `Rb` before and `Ra` after the mark. -/
def splitCompM {Yb Ya Hb' Ha' : Type} [Fintype Yb] [Fintype Ya] (Sm : Matrix X (Yb × (P × Ya)) K)
    (Rb : Matrix Hb' Yb K) (Ra : Matrix Ha' Ya K) : Matrix X (Hb' × (P × Ha')) K :=
  Matrix.of fun x h => ∑ yb, ∑ ya, Sm x (yb, (h.2.1, ya)) * Rb h.1 yb * Ra h.2.2 ya

omit [DecidableEq P] in
/-- The split composite commutes with multiplication on the left. -/
theorem splitCompM_mul {C Yb Ya Hb' Ha' : Type} [Fintype C] [Fintype Yb] [Fintype Ya]
    (T' : Matrix O C K) (Sm : Matrix C (Yb × (P × Ya)) K) (Rb : Matrix Hb' Yb K) (Ra : Matrix Ha' Ya K) :
    splitCompM (T' * Sm) Rb Ra = T' * splitCompM Sm Rb Ra := by
  ext x h
  simp only [splitCompM, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- The split composite of the mark table is the mark linear map of the composite. -/
theorem splitCompM_mark {Ya Ha' Hz : Type} [Fintype Ya] [Unique Hz] (Mt : Matrix S Ya K)
    (Ra : Matrix Ha' Ya K) :
    splitCompM (X := P × S) (Yb := Unit) (Matrix.of fun c y => if c.1 = y.2.1 then Mt c.2 y.2.2 else 0)
      (Matrix.of fun (_ : Hz) (_ : Unit) => (1 : K)) Ra = markLinM Hz (Mt * Raᵀ) := by
  ext c h
  simp only [splitCompM, markLinM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Fintype.sum_unique, mul_one, Matrix.mul_apply, Matrix.transpose_apply]
  split_ifs <;> simp

omit [DecidableEq P] in
/-- The split composite of an old letter table is the pre-composition by the decomposition. -/
theorem splitCompM_old {Yb Ya Ha' : Type} [Fintype Yb] [Fintype Ya] [Fintype O] [DecidableEq O]
    (Sm : Matrix S (Yb × (P × Ya)) K) (D : Matrix Ho (Hb × Hi) K) (rb : Matrix Hb O K)
    (Rb : Matrix Hi Yb K) (Ra : Matrix Ha' Ya K) :
    splitCompM (X := O × S) (Yb := O × Yb)
      (Matrix.of fun c y => if c.1 = y.1.1 then Sm c.2 (y.1.2, y.2) else 0) (D * (rb ⊗ₖ Rb)) Ra =
      preLinM D rb (splitCompM Sm Rb Ra) := by
  ext c h
  simp only [splitCompM, preLinM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c.1 (fun a _ ha => by simp [Ne.symm ha])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [sum4_swap]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
/-- The split composite of an unmarked child table is the pre-bilinear map of the child state. -/
theorem splitCompM_childU {Yt Yb Ya Ha' : Type} [Fintype Yt] [Fintype Yb] [Fintype Ya]
    (St : Matrix X Yt K) (Sm : Matrix S (Yb × (P × Ya)) K) (D : Matrix Ho (Hi × Hi') K)
    (rt : Matrix Hi Yt K) (Rb : Matrix Hi' Yb K) (Ra : Matrix Ha' Ya K) :
    splitCompM (X := X × S) (Yb := Yt × Yb)
      (Matrix.of fun c y => St c.1 y.1.1 * Sm c.2 (y.1.2, y.2)) (D * (rt ⊗ₖ Rb)) Ra =
      preBilM D (St * rtᵀ) (splitCompM Sm Rb Ra) := by
  ext c h
  simp only [splitCompM, preBilM, LinearMap.mk₂_apply, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kronecker_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_first_last5]
  rw [sum4_swap (fun yb ya h₁ h₂ => ∑ yt, _)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
/-- The split composite of a marked child table is the post-bilinear map of the child state. -/
theorem splitCompM_childM {Yb Ya Yr Hb' : Type} [Fintype Yb] [Fintype Ya] [Fintype Yr]
    (Sm : Matrix X (Yb × (P × Ya)) K) (Mt : Matrix S Yr K) (D : Matrix Ho (Hi × Hi') K)
    (Rb : Matrix Hb' Yb K) (ra : Matrix Hi Ya K) (rr : Matrix Hi' Yr K) :
    splitCompM (X := X × S) (Ya := Ya × Yr)
      (Matrix.of fun c y => Sm c.1 (y.1, (y.2.1, y.2.2.1)) * Mt c.2 y.2.2.2) Rb (D * (ra ⊗ₖ rr)) =
      postBilM D (splitCompM Sm Rb ra) (Mt * rrᵀ) := by
  ext c h
  simp only [splitCompM, postBilM, LinearMap.mk₂_apply, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kronecker_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun yb _ => sum4_swap (fun yta yr h₁ h₂ => _)]
  rw [sum_rot3 (fun yb h₁ h₂ => _)]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_congr rfl fun yb _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Plain

/-- Starting at the mark: the identity on the mark colour beside a fill component. -/
def markLin (l : List (A.Kind ⊕ A.Old)) (j : ι) :
    JSpace (K := K) A mk (.inl (.inr (l, j))) →ₗ[K]
      JSpace (K := K) A mk (.inr (.inr (.inl mk :: l, N.zero, j))) :=
  markLinM (P := A.P mk) (S := A.SigCol l) (R := Hc j) (Hc N.zero)

/-- Appending an old letter before the mark. -/
def oldMLin (o : A.Old) (l : List (A.Kind ⊕ A.Old)) (b : (A.odec o).β) (i j : ι)
    (e : (N.dec ((A.odec o).name b) i).β) :
    JSpace (K := K) A mk (.inr (.inr (l, i, j))) →ₗ[K]
      JSpace (K := K) A mk (.inr (.inr (.inr o :: l, (N.dec ((A.odec o).name b) i).name e, j))) :=
  preLinM (S := A.SigCol l) (R := A.P mk × Hc j) ((N.dec ((A.odec o).name b) i).row e) ((A.odec o).row b)

/-- Appending an unmarked child before the mark. -/
def childUBil (k : A.Kind) (l : List (A.Kind ⊕ A.Old)) (i i' j : ι) (e : (N.dec i i').β) :
    JSpace (K := K) A mk (.inl (.inl (some k, i))) →ₗ[K] JSpace (K := K) A mk (.inr (.inr (l, i', j))) →ₗ[K]
      JSpace (K := K) A mk (.inr (.inr (.inl k :: l, (N.dec i i').name e, j))) :=
  preBilM (X := A.P k) (S := A.SigCol l) (R := A.P mk × Hc j) ((N.dec i i').row e)

/-- Appending an unmarked rest after a marked child. -/
def childMBil (k : A.Kind) (l : List (A.Kind ⊕ A.Old)) (i j j' : ι) (e : (N.dec j j').β) :
    JSpace (K := K) A mk (.inr (.inl (some k, i, j))) →ₗ[K] JSpace (K := K) A mk (.inl (.inr (l, j'))) →ₗ[K]
      JSpace (K := K) A mk (.inr (.inr (.inl k :: l, i, (N.dec j j').name e))) :=
  postBilM (X := A.P k) (S := A.SigCol l) (Hb := Hc i) (P := A.P mk) ((N.dec j j').row e)

/-- Contraction of a marked fill with the piece tensor. -/
def mnodeLin (π : A.Piece) (i j : ι) :
    JSpace (K := K) A mk (.inr (.inr (A.sig π, i, j))) →ₗ[K]
      JSpace (K := K) A mk (.inr (.inl (A.parent π, i, j))) where
  toFun x := T π * (x : Matrix (A.SigCol (A.sig π)) (Hc i × (A.P mk × Hc j)) K)
  map_add' x y := Matrix.mul_add (T π) x y
  map_smul' c x := Matrix.mul_smul (T π) c x

variable (mk) in
/-- **The joint rules** of the interval calculation (Section 42): the unmarked rules, lifted, and the
marked rules. -/
def jointRuleSet : Set (Σ t : JType A, Rule K (JSpace (K := K) A mk) t) :=
  {p | (∃ t, ∃ r ∈ treeRules T N t, p = ⟨_, liftRule mk r⟩) ∨
    (∃ l j, p = ⟨_, ruleOfLinear (markLin (mk := mk) N l j)⟩) ∨
    (∃ o l b i j e, p = ⟨_, ruleOfLinear (oldMLin (mk := mk) N o l b i j e)⟩) ∨
    (∃ k l i i' j e, p = ⟨_, ruleOfBilinear (childUBil (mk := mk) N k l i i' j e)⟩) ∨
    (∃ k l i j j' e, p = ⟨_, ruleOfBilinear (childMBil (mk := mk) N k l i j j' e)⟩) ∨
    (∃ π i j, p = ⟨_, ruleOfLinear (mnodeLin (mk := mk) T π i j)⟩)}

variable (mk) in
/-- The joint rules into one type. -/
def jointRules (t : JType A) : Set (Rule K (JSpace (K := K) A mk) t) :=
  {r | ⟨t, r⟩ ∈ jointRuleSet mk T N}

/-- The state of a piece tree composed with a decomposition row lies in the closure of the joint
    rules. -/
theorem tree_comp_mem_joint {l : Option A.Kind} (t : PieceTree A l) (b : (t.dec N).β) :
    t.state T * ((t.dec N).row b)ᵀ ∈ closure (jointRules mk T N) (.inl (.inl (l, (t.dec N).name b))) :=
  closure_lift mk (fun t r hr => Or.inl ⟨t, r, hr, rfl⟩) (PieceTree.comp_mem T N t b)

/-- The matrix of a piece fill applied to a decoder row lies in the closure of the joint rules. -/
theorem fill_comp_mem_joint {s : List (A.Kind ⊕ A.Old)} (f : PieceFill A s) (q : (f.dec N).β) :
    f.mat T * ((f.dec N).row q)ᵀ ∈ closure (jointRules mk T N) (.inl (.inr (s, (f.dec N).name q))) :=
  closure_lift mk (fun t r hr => Or.inl ⟨t, r, hr, rfl⟩) (PieceFill.comp_mem T N f q)


/-- A rule listed in the joint rule set is a joint rule. -/
theorem mem_joint {t : JType A} {r : Rule K (JSpace (K := K) A mk) t}
    (h : (⟨t, r⟩ : Σ t : JType A, Rule K (JSpace (K := K) A mk) t) ∈ jointRuleSet mk T N) :
    r ∈ jointRules mk T N t := h

mutual
/-- **Rooting a marked tree gives a derivation** (Theorem 42.1): every split component of the state of
a marked tree lies in the closure of the joint rules. -/
theorem MTree.comp_mem : ∀ {l : Option A.Kind} (t : MTree A mk l) (b : (t.Db N).β) (c : (t.Da N).β),
    splitCompM (t.state T) ((t.Db N).row b) ((t.Da N).row c) ∈
      closure (jointRules mk T N) (.inr (.inl (l, (t.Db N).name b, (t.Da N).name c)))
  | _, .node π f, b, c => by
    have h := MFill.comp_mem f b c
    have e := splitCompM_mul (T π) (f.mat T) ((f.Db N).row b) ((f.Da N).row c)
    exact e ▸ linear_mem_closure (f := mnodeLin (mk := mk) T π _ _)
      (mem_joint T N (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨π, _, _, rfl⟩)))))) h
/-- The split components of the marked fills lie in the closure of the joint rules. -/
theorem MFill.comp_mem : ∀ {s : List (A.Kind ⊕ A.Old)} (f : MFill A mk s) (b : (f.Db N).β)
    (c : (f.Da N).β),
    splitCompM (f.mat T) ((f.Db N).row b) ((f.Da N).row c) ∈
      closure (jointRules mk T N) (.inr (.inr (s, (f.Db N).name b, (f.Da N).name c)))
  | _, .mark rest, b, c => by
    have h := fill_comp_mem_joint (mk := mk) T N rest c
    have e := splitCompM_mark (P := A.P mk) (Hz := Hc N.zero) (rest.mat T) ((rest.dec N).row c)
    exact e ▸ linear_mem_closure (f := markLin (mk := mk) N _ _)
      (mem_joint T N (Or.inr (Or.inl ⟨_, _, rfl⟩))) h
  | _, .old o rest, b, c => by
    rcases b with ⟨⟨b₁, b₂⟩, e⟩
    have h := MFill.comp_mem rest b₂ c
    have eq : splitCompM ((MFill.old o rest).mat T) (((MFill.old o rest).Db N).row ⟨⟨b₁, b₂⟩, e⟩)
        (((MFill.old o rest).Da N).row c) = oldMLin (mk := mk) N o _ b₁ _ _ e
          (splitCompM (rest.mat T) ((rest.Db N).row b₂) ((rest.Da N).row c)) :=
      splitCompM_old (P := A.P mk) (rest.mat T) ((N.dec ((A.odec o).name b₁) _).row e)
        ((A.odec o).row b₁) ((rest.Db N).row b₂) ((rest.Da N).row c)
    rw [eq]
    exact linear_mem_closure (mem_joint T N (Or.inr (Or.inr (Or.inl ⟨o, _, b₁, _, _, e, rfl⟩)))) h
  | _, .childU t rest, b, c => by
    rcases b with ⟨⟨b₁, b₂⟩, e⟩
    have h₁ := tree_comp_mem_joint (mk := mk) T N t b₁
    have h₂ := MFill.comp_mem rest b₂ c
    have eq : splitCompM ((MFill.childU t rest).mat T)
        (((MFill.childU t rest).Db N).row ⟨⟨b₁, b₂⟩, e⟩) (((MFill.childU t rest).Da N).row c) =
        childUBil (mk := mk) N _ _ _ _ _ e (t.state T * ((t.dec N).row b₁)ᵀ)
          (splitCompM (rest.mat T) ((rest.Db N).row b₂) ((rest.Da N).row c)) :=
      splitCompM_childU (P := A.P mk) (t.state T) (rest.mat T)
        ((N.dec ((t.dec N).name b₁) _).row e) ((t.dec N).row b₁) ((rest.Db N).row b₂) ((rest.Da N).row c)
    rw [eq]
    exact bilinear_mem_closure
      (mem_joint T N (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, e, rfl⟩))))) h₁ h₂
  | _, .childM t rest, b, c => by
    rcases c with ⟨⟨c₁, c₂⟩, e⟩
    have h₁ := MTree.comp_mem t b c₁
    have h₂ := fill_comp_mem_joint (mk := mk) T N rest c₂
    have eq : splitCompM ((MFill.childM t rest).mat T) (((MFill.childM t rest).Db N).row b)
        (((MFill.childM t rest).Da N).row ⟨⟨c₁, c₂⟩, e⟩) =
        childMBil (mk := mk) N _ _ _ _ _ e (splitCompM (t.state T) ((t.Db N).row b) ((t.Da N).row c₁))
          (rest.mat T * ((rest.dec N).row c₂)ᵀ) :=
      splitCompM_childM (P := A.P mk) (t.state T) (rest.mat T)
        ((N.dec ((t.Da N).name c₁) _).row e) ((t.Db N).row b) ((t.Da N).row c₁) ((rest.dec N).row c₂)
    rw [eq]
    exact bilinear_mem_closure
      (mem_joint T N (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, e, rfl⟩)))))) h₁ h₂
end


variable (mk) in
/-- Reading a split component at the first mark as a matrix on the two marks. -/
def readSplit (i j : ι) :
    JSpace (K := K) A mk (.inr (.inl (some mk, i, j))) →ₗ[K]
      Matrix (A.P mk × Hc i) (A.P mk × Hc j) K where
  toFun x := Matrix.of fun p p' => (x : Matrix (A.P mk) (Hc i × (A.P mk × Hc j)) K) p.1 (p.2, (p'.1, p'.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (mk) in
/-- **The frame of the interval calculation** (for Theorem 42.1): the joint types, with `R_i` the subtrees
whose parent leg is the first mark and `R_{ij}` the marked subtrees whose parent leg is the first
mark. -/
def jointFrame : IntervalFrame (K := K) (A.P mk) Hc where
  τ := JType A
  V := JSpace (K := K) A mk
  r i := .inl (.inl (some mk, i))
  rr i j := .inr (.inl (some mk, i, j))
  readR _ := LinearMap.id
  readRR i j := readSplit mk i j

/-- **One-mark trees give the spans `R_i`**: the components of a tree whose parent leg is the mark
lie in the required spans of the joint frame. -/
theorem tree_mem_reqR (t : PieceTree A (some mk)) (b : (t.dec N).β) :
    t.state T * ((t.dec N).row b)ᵀ ∈ (jointFrame mk).reqR (jointRules mk T N) ((t.dec N).name b) :=
  ⟨_, tree_comp_mem_joint (mk := mk) T N t b, rfl⟩

/-- The state of a marked tree with parent leg the first mark, as a matrix on the two marks and the
two intervals. -/
def MTree.twoMark (t : MTree A mk (some mk)) : Matrix (A.P mk × t.Yb) (A.P mk × t.Ya) K :=
  Matrix.of fun p p' => t.state T p.1 (p.2, (p'.1, p'.2))

/-- **Two-mark trees give the spans `R_{ij}`**: the decomposed components of a marked tree whose
parent leg is the first mark lie in the required spans of the joint frame. -/
theorem MTree.twoMark_mem_reqRR (t : MTree A mk (some mk)) (b : (t.Db N).β) (c : (t.Da N).β) :
    comp₂ (t.Db N) (t.Da N) (t.twoMark T) b c ∈
      (jointFrame mk).reqRR (jointRules mk T N) ((t.Db N).name b) ((t.Da N).name c) := by
  refine ⟨_, MTree.comp_mem T N t b c, ?_⟩
  ext ⟨m, h⟩ ⟨m', h'⟩
  simp only [jointFrame, readSplit, Matrix.of_apply, splitCompM,
    comp₂, MTree.twoMark, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.transpose_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_mul]
  change (∑ yb, ∑ ya, t.state T m (yb, (m', ya)) * (t.Db N).row b h yb * (t.Da N).row c h' ya) = _
  rw [sum4_swap, Finset.sum_eq_single m (fun x _ hx => by simp [Ne.symm hx])
    (fun hm => absurd (Finset.mem_univ m) hm)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun yb _ => ?_
  rw [Finset.sum_eq_single m' (fun x _ hx => by simp [Ne.symm hx])
    (fun hm => absurd (Finset.mem_univ m') hm)]
  simp only [ite_true]
  exact Finset.sum_congr rfl fun ya _ => by ring

end SymPlGH.Decision.Even
