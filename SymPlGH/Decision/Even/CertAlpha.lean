module

public import SymPlGH.Decision.Even.CertRep
public import SymPlGH.Decision.Even.TreesMarked

@[expose] public section

attribute [local simp] Function.swap

/-!
# The rules of the interval calculation on flat matrices

Section 42 (finite multilinear rules on finite spaces) and Theorem 42.2 (for the
interval step one takes at each type a list of vectors of length its dimension, and all rule
values on tuples from the lists are required to lie in the receiving span, with unknown coefficients). With
numberings of the colours of the names, the physical legs and the old letters (`AlphaNum`), a vector
of a type of the joint frame of Section 42 is stored as the flat matrix of its **transpose** (`St`).
In this storage every rule of the joint rules is a product of flat Kronecker products of the stored
inputs with the stored rows of the decompositions, the identities and the stored transposed piece
tensors, with no transposition:

* the unit (`st_unit`), the contraction with a piece tensor (`st_node`, `st_mnode`);
* appending an old letter (`st_old`, `st_oldM`), an unmarked child (`st_child`, `st_childU`), a marked
  child (`st_childM`), and starting at the mark (`st_mark`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Even.Cert

open Matrix Finset SymPlGH.Decision.Compile SymPlGH.Decision.Even
open scoped Kronecker

/-- A numbering of a one-element type has one coordinate. -/
theorem Num.n_eq_one {X : Type} [Fintype X] [Unique X] (a : Num X) : a.n = 1 := by
  have := Fintype.card_congr a.e
  simp only [Fintype.card_unique, Fintype.card_fin] at this
  exact this.symm

/-- A numbering of a one-element type numbers its element `0`. -/
theorem Num.idx_eq_zero {X : Type} [Fintype X] [Unique X] (a : Num X) (x : X) : a.idx x = 0 := by
  have := a.idx_lt x; rw [a.n_eq_one] at this; omega

variable {ι : Type} {Hc : ι → Type} [∀ i, Fintype (Hc i)] [∀ i, DecidableEq (Hc i)]

/-- **Numberings of an alphabet**: of the colours of every name, of every physical leg and of the
assignments of every old letter. -/
structure AlphaNum (A : PieceAlphabet ℂ Hc) where
  hn : ∀ i, Num (Hc i)
  pn : ∀ k, Num (A.P k)
  on : ∀ o, Num (A.OA o)

variable {A : PieceAlphabet ℂ Hc} (Q : AlphaNum A)

/-- The numbering of the colours of a parent leg. -/
def AlphaNum.po : ∀ l, Num (A.PO l)
  | none => Num.unit
  | some k => Q.pn k

/-- The numbering of the colours of a slot. -/
def AlphaNum.slot : ∀ s, Num (A.SlotCol s)
  | .inl k => Q.pn k
  | .inr o => Q.on o

/-- The row-major numbering of the colours of a list of slots. -/
def AlphaNum.sig : ∀ l, Num (A.SigCol l)
  | [] => Num.unit
  | s :: l => (Q.slot s).prod (AlphaNum.sig l)

variable (mk : A.Kind)

/-- The numbering of the columns of a marked type: a name, a mark colour and a name. -/
def AlphaNum.mcols (i j : ι) : Num (Hc i × (A.P mk × Hc j)) := (Q.hn i).prod ((Q.pn mk).prod (Q.hn j))

/-- **The stored flat matrix of a vector of the joint frame**: the flat matrix of its transpose. -/
def St : (t : JType A) → JSpace (K := ℂ) A mk t → FM → Prop
  | .inl (.inl (l, i)), v, F => Rep (Q.hn i) (Q.po l) (v : Matrix (A.PO l) (Hc i) ℂ)ᵀ F
  | .inl (.inr (s, i)), v, F => Rep (Q.hn i) (Q.sig s) (v : Matrix (A.SigCol s) (Hc i) ℂ)ᵀ F
  | .inr (.inl (l, i, j)), v, F =>
      Rep (Q.mcols mk i j) (Q.po l) (v : Matrix (A.PO l) (Hc i × (A.P mk × Hc j)) ℂ)ᵀ F
  | .inr (.inr (s, i, j)), v, F =>
      Rep (Q.mcols mk i j) (Q.sig s) (v : Matrix (A.SigCol s) (Hc i × (A.P mk × Hc j)) ℂ)ᵀ F

/-- A stored flat matrix determines the vector. -/
theorem St.unique : ∀ {t : JType A} {v w : JSpace (K := ℂ) A mk t} {F : FM},
    St Q mk t v F → St Q mk t w F → v = w
  | .inl (.inl _), _, _, _, hv, hw => by
    have := Rep.unique hv hw; simpa using congrArg Matrix.transpose this
  | .inl (.inr _), _, _, _, hv, hw => by
    have := Rep.unique hv hw; simpa using congrArg Matrix.transpose this
  | .inr (.inl _), _, _, _, hv, hw => by
    have := Rep.unique hv hw; simpa using congrArg Matrix.transpose this
  | .inr (.inr _), _, _, _, hv, hw => by
    have := Rep.unique hv hw; simpa using congrArg Matrix.transpose this

/-- Stored flat matrices of sums and scalar multiples. -/
theorem St.add : ∀ {t : JType A} {v w : JSpace (K := ℂ) A mk t} {F G : FM},
    St Q mk t v F → St Q mk t w G → St Q mk t (v + w) (F + G)
  | .inl (.inl _), _, _, _, _, hv, hw => by simpa [St, transpose_add] using Rep.add hv hw
  | .inl (.inr _), _, _, _, _, hv, hw => by simpa [St, transpose_add] using Rep.add hv hw
  | .inr (.inl _), _, _, _, _, hv, hw => by simpa [St, transpose_add] using Rep.add hv hw
  | .inr (.inr _), _, _, _, _, hv, hw => by simpa [St, transpose_add] using Rep.add hv hw

/-- The state relation is closed under scalar multiplication. -/
theorem St.smul (c : ℂ) : ∀ {t : JType A} {v : JSpace (K := ℂ) A mk t} {F : FM},
    St Q mk t v F → St Q mk t (c • v) (c • F)
  | .inl (.inl _), _, _, hv => by simpa [St, transpose_smul] using Rep.smul c hv
  | .inl (.inr _), _, _, hv => by simpa [St, transpose_smul] using Rep.smul c hv
  | .inr (.inl _), _, _, hv => by simpa [St, transpose_smul] using Rep.smul c hv
  | .inr (.inr _), _, _, hv => by simpa [St, transpose_smul] using Rep.smul c hv

/-- The zero vector is in state relation with zero. -/
theorem St.zero : ∀ {t : JType A}, St Q mk t 0 0
  | .inl (.inl _) => by simpa [St] using (Rep.zero : Rep _ _ (0 : Matrix _ _ ℂ) 0)
  | .inl (.inr _) => by simpa [St] using (Rep.zero : Rep _ _ (0 : Matrix _ _ ℂ) 0)
  | .inr (.inl _) => by simpa [St] using (Rep.zero : Rep _ _ (0 : Matrix _ _ ℂ) 0)
  | .inr (.inr _) => by simpa [St] using (Rep.zero : Rep _ _ (0 : Matrix _ _ ℂ) 0)

/-! ### Generic forms of the marked rules -/

section Generic

variable {Ho Hb Hi Hi' O S R P X : Type} [Fintype Ho] [Fintype Hb] [Fintype Hi] [Fintype Hi']
  [Fintype O] [Fintype S] [Fintype R] [Fintype P] [Fintype X] [DecidableEq R] [DecidableEq Hb]
  [DecidableEq P]
  {ho : Num Ho} {hb : Num Hb} {hi : Num Hi} {hi' : Num Hi'} {o : Num O} {s : Num S} {r : Num R}
  {p : Num P} {x : Num X}

/-- The compression before the mark: `(h₀, r), (o, s) ↦ Σ D(h₀, (h₁, h₂)) B(h₁, o) Y((h₂, r), s)` is
represented by `(D ⊗ 1)(B ⊗ Y)`. -/
theorem rep_pre {D : Matrix Ho (Hb × Hi) ℂ} {B : Matrix Hb O ℂ} {Y : Matrix (Hi × R) S ℂ}
    {DF BF YF : FM} (hD : Rep ho (hb.prod hi) D DF) (hB : Rep hb o B BF) (hY : Rep (hi.prod r) s Y YF) :
    Rep (ho.prod r) (o.prod s)
      (Matrix.of fun q c => ∑ h₁, ∑ h₂, D q.1 (h₁, h₂) * B h₁ c.1 * Y (h₂, q.2) c.2)
      (fmul (ho.n * r.n) (hb.n * hi.n * r.n) (o.n * s.n)
        (fkron ho.n (hb.n * hi.n) r.n r.n DF (fid r.n)) (fkron hb.n o.n (hi.n * r.n) s.n BF YF)) := by
  have h1 := hD.kron (rep_one r)
  have h2 := hB.kron hY
  have h := h1.mul' h2 (Equiv.prodAssoc Hb Hi R) (by simp [Num.prod, Nat.mul_assoc])
    (fun ⟨⟨_, _⟩, _⟩ => by simp only [Equiv.prodAssoc_apply, Num.idx_prod]; simp only [Num.prod]; ring)
  refine h.congr ?_
  ext ⟨q₁, q₂⟩ ⟨c₁, c₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, submatrix_apply, Equiv.prodAssoc_apply, id,
    kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
  rw [Finset.sum_eq_single q₂ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true, mul_one]
  ring

/-- The compression after the mark: `(b, (p, h₀)), (x, s) ↦ Σ D(h₀, (h₁, h₂)) X((b, (p, h₁)), x) Y(h₂, s)`
is represented by `(1 ⊗ D)(X ⊗ Y)`. -/
theorem rep_post {D : Matrix Ho (Hi × Hi') ℂ} {Xm : Matrix (Hb × (P × Hi)) X ℂ} {Y : Matrix Hi' S ℂ}
    {DF XF YF : FM} (hD : Rep ho (hi.prod hi') D DF) (hX : Rep (hb.prod (p.prod hi)) x Xm XF)
    (hY : Rep hi' s Y YF) :
    Rep (hb.prod (p.prod ho)) (x.prod s)
      (Matrix.of fun q c => ∑ h₁, ∑ h₂, D q.2.2 (h₁, h₂) * Xm (q.1, (q.2.1, h₁)) c.1 * Y h₂ c.2)
      (fmul (hb.n * p.n * ho.n) (hb.n * p.n * (hi.n * hi'.n)) (x.n * s.n)
        (fkron (hb.n * p.n) (hb.n * p.n) ho.n (hi.n * hi'.n) (fid (hb.n * p.n)) DF)
        (fkron (hb.n * (p.n * hi.n)) x.n hi'.n s.n XF YF)) := by
  have h1 := (rep_one (hb.prod p)).kron hD
  have h2 := hX.kron hY
  let σ : (Hb × P) × (Hi × Hi') ≃ (Hb × (P × Hi)) × Hi' :=
    { toFun := fun z => ((z.1.1, (z.1.2, z.2.1)), z.2.2)
      invFun := fun z => ((z.1.1, z.1.2.1), (z.1.2.2, z.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := h1.mul' h2 σ (by simp [Num.prod, Nat.mul_assoc])
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by simp only [σ, Equiv.coe_fn_mk, Num.idx_prod]; simp only [Num.prod]; ring)
  have h' := h.assoc_rows
  refine (h'.renum (by simp [Num.prod, Nat.mul_assoc]) rfl (fun _ => rfl) (fun _ => rfl)).congr ?_
  ext ⟨q₁, q₂, q₃⟩ ⟨c₁, c₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, submatrix_apply, Equiv.prodAssoc_symm_apply, id, σ,
    Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single q₁ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single q₂ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [and_self, ite_true, one_mul]
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
  ring

end Generic

/-! ### The rules in the stored form -/

/-- The transpose of `(B ⊗ x) Dᵀ` is `D (Bᵀ ⊗ xᵀ)`. -/
theorem transpose_kronMul {Z Y₁ Y₂ X₁ X₂ : Type} [Fintype Y₁] [Fintype Y₂] (D : Matrix Z (Y₁ × Y₂) ℂ)
    (B : Matrix X₁ Y₁ ℂ) (x : Matrix X₂ Y₂ ℂ) : ((B ⊗ₖ x) * Dᵀ)ᵀ = D * (Bᵀ ⊗ₖ xᵀ) := by
  rw [transpose_mul, transpose_transpose, kroneckerMap_transpose]

variable (T : ∀ π, Matrix (A.PO (A.parent π)) (A.SigCol (A.sig π)) ℂ) (N : NameData (K := ℂ) Hc)

/-- **The unit rule**: its value is stored as the identity of size one. -/
theorem st_unit : St Q mk (.inl (.inr ([], N.zero))) (unitVal N) (fid 1) := by
  show Rep (Q.hn N.zero) Num.unit (unitVal N : Matrix Unit (Hc N.zero) ℂ)ᵀ (fid 1)
  refine ⟨(boxed_fid 1).mono (Q.hn N.zero).n_eq_one.symm rfl, fun a u => ?_⟩
  rw [Num.idx_eq_zero, Num.idx_unit]
  show ((1 : Matrix Unit Unit ℂ) * (Matrix.of fun (_ : Hc N.zero) (_ : Unit) => (1 : ℂ))ᵀ) u a = fid 1 0 0
  rw [Matrix.one_mul]
  simp [fid]

/-- **Contraction with a piece tensor**: stored as the product of the stored input with the stored
transposed tensor. -/
theorem st_node (π : A.Piece) (i : ι) {v : JSpace (K := ℂ) A mk (.inl (.inr (A.sig π, i)))} {V TF : FM}
    (hv : St Q mk _ v V) (hT : Rep (Q.sig (A.sig π)) (Q.po (A.parent π)) (T π)ᵀ TF) :
    St Q mk (.inl (.inl (A.parent π, i))) (nodeLin T π i v)
      (fmul (Q.hn i).n (Q.sig (A.sig π)).n (Q.po (A.parent π)).n V TF) := by
  show Rep _ _ (T π * (v : Matrix (A.SigCol (A.sig π)) (Hc i) ℂ))ᵀ _
  rw [transpose_mul]
  exact Rep.mul hv hT

/-- **Contraction of a marked fill with a piece tensor.** -/
theorem st_mnode (π : A.Piece) (i j : ι) {v : JSpace (K := ℂ) A mk (.inr (.inr (A.sig π, i, j)))}
    {V TF : FM} (hv : St Q mk _ v V) (hT : Rep (Q.sig (A.sig π)) (Q.po (A.parent π)) (T π)ᵀ TF) :
    St Q mk (.inr (.inl (A.parent π, i, j))) (mnodeLin (mk := mk) T π i j v)
      (fmul (Q.mcols mk i j).n (Q.sig (A.sig π)).n (Q.po (A.parent π)).n V TF) := by
  show Rep _ _ (T π * (v : Matrix (A.SigCol (A.sig π)) (Hc i × (A.P mk × Hc j)) ℂ))ᵀ _
  rw [transpose_mul]
  exact Rep.mul hv hT

/-- **Appending an old letter**: stored as `D (B ⊗ V)` for the stored rows `D` of the name product and
`B` of the decomposition of the letter. -/
theorem st_old (o : A.Old) (l : List (A.Kind ⊕ A.Old)) (b : (A.odec o).β) (j : ι)
    (e : (N.dec ((A.odec o).name b) j).β) {v : JSpace (K := ℂ) A mk (.inl (.inr (l, j)))} {V DF BF : FM}
    (hv : St Q mk _ v V)
    (hD : Rep (Q.hn ((N.dec ((A.odec o).name b) j).name e)) ((Q.hn ((A.odec o).name b)).prod (Q.hn j))
      ((N.dec ((A.odec o).name b) j).row e) DF)
    (hB : Rep (Q.hn ((A.odec o).name b)) (Q.on o) ((A.odec o).row b) BF) :
    St Q mk (.inl (.inr (.inr o :: l, (N.dec ((A.odec o).name b) j).name e))) (oldLin N o l b j e v)
      (fmul (Q.hn ((N.dec ((A.odec o).name b) j).name e)).n
        ((Q.hn ((A.odec o).name b)).n * (Q.hn j).n) ((Q.on o).n * (Q.sig l).n) DF
        (fkron (Q.hn ((A.odec o).name b)).n (Q.on o).n (Q.hn j).n (Q.sig l).n BF V)) := by
  have h := Rep.mul hD (Rep.kron hB hv)
  rw [← transpose_transpose ((A.odec o).row b), ← transpose_kronMul] at h
  exact h

/-- **Appending an unmarked child**: stored as `D (V ⊗ W)`. -/
theorem st_child (k : A.Kind) (l : List (A.Kind ⊕ A.Old)) (i j : ι) (e : (N.dec i j).β)
    {v : JSpace (K := ℂ) A mk (.inl (.inl (some k, i)))} {w : JSpace (K := ℂ) A mk (.inl (.inr (l, j)))}
    {V W DF : FM} (hv : St Q mk _ v V) (hw : St Q mk _ w W)
    (hD : Rep (Q.hn ((N.dec i j).name e)) ((Q.hn i).prod (Q.hn j)) ((N.dec i j).row e) DF) :
    St Q mk (.inl (.inr (.inl k :: l, (N.dec i j).name e))) (childBil N k l i j e v w)
      (fmul (Q.hn ((N.dec i j).name e)).n ((Q.hn i).n * (Q.hn j).n) ((Q.pn k).n * (Q.sig l).n) DF
        (fkron (Q.hn i).n (Q.pn k).n (Q.hn j).n (Q.sig l).n V W)) := by
  have h := Rep.mul hD (Rep.kron hv hw)
  rw [← transpose_kronMul] at h
  exact h

/-- **Starting at the mark**: stored as `1 ⊗ V`. -/
theorem st_mark (l : List (A.Kind ⊕ A.Old)) (j : ι) {v : JSpace (K := ℂ) A mk (.inl (.inr (l, j)))}
    {V : FM} (hv : St Q mk _ v V) :
    St Q mk (.inr (.inr (.inl mk :: l, N.zero, j))) (markLin (mk := mk) N l j v)
      (fkron (Q.pn mk).n (Q.pn mk).n (Q.hn j).n (Q.sig l).n (fid (Q.pn mk).n) V) := by
  have h := (rep_one (Q.pn mk)).kron (show Rep (Q.hn j) (Q.sig l) (v : Matrix (A.SigCol l) (Hc j) ℂ)ᵀ V
    from hv)
  have h' := h.reindex (Equiv.uniqueProd (A.P mk × Hc j) (Hc N.zero)) (Equiv.refl _)
    (a₂ := Q.mcols mk N.zero j) (b₂ := Q.sig (.inl mk :: l))
    (by simp [AlphaNum.mcols, Num.prod, (Q.hn N.zero).n_eq_one])
    (by simp [AlphaNum.sig, AlphaNum.slot, Num.prod])
    (fun ⟨z, _, _⟩ => by simp [AlphaNum.mcols, Num.idx_eq_zero])
    (fun _ => rfl)
  refine h'.congr ?_
  ext ⟨z, p, h₂⟩ ⟨(p' : A.P mk), s'⟩
  change ((1 : Matrix (A.P mk) (A.P mk) ℂ) ⊗ₖ (v : Matrix (A.SigCol l) (Hc j) ℂ)ᵀ) (p, h₂) (p', s') =
    (if p' = p then (v : Matrix (A.SigCol l) (Hc j) ℂ) s' h₂ else 0)
  rw [kroneckerMap_apply, Matrix.one_apply, transpose_apply]
  by_cases hp : p = p'
  · simp [hp]
  · simp [hp, Ne.symm hp]

/-- **Appending an old letter before the mark.** -/
theorem st_oldM (o : A.Old) (l : List (A.Kind ⊕ A.Old)) (b : (A.odec o).β) (i j : ι)
    (e : (N.dec ((A.odec o).name b) i).β) {v : JSpace (K := ℂ) A mk (.inr (.inr (l, i, j)))}
    {V DF BF : FM} (hv : St Q mk _ v V)
    (hD : Rep (Q.hn ((N.dec ((A.odec o).name b) i).name e)) ((Q.hn ((A.odec o).name b)).prod (Q.hn i))
      ((N.dec ((A.odec o).name b) i).row e) DF)
    (hB : Rep (Q.hn ((A.odec o).name b)) (Q.on o) ((A.odec o).row b) BF) :
    St Q mk (.inr (.inr (.inr o :: l, (N.dec ((A.odec o).name b) i).name e, j)))
      (oldMLin (mk := mk) N o l b i j e v)
      (fmul ((Q.hn ((N.dec ((A.odec o).name b) i).name e)).n * ((Q.pn mk).prod (Q.hn j)).n)
        ((Q.hn ((A.odec o).name b)).n * (Q.hn i).n * ((Q.pn mk).prod (Q.hn j)).n)
        ((Q.on o).n * (Q.sig l).n)
        (fkron (Q.hn ((N.dec ((A.odec o).name b) i).name e)).n ((Q.hn ((A.odec o).name b)).n * (Q.hn i).n)
          ((Q.pn mk).prod (Q.hn j)).n ((Q.pn mk).prod (Q.hn j)).n DF (fid ((Q.pn mk).prod (Q.hn j)).n))
        (fkron (Q.hn ((A.odec o).name b)).n (Q.on o).n ((Q.hn i).n * ((Q.pn mk).prod (Q.hn j)).n)
          (Q.sig l).n BF V)) := by
  have h := rep_pre (r := (Q.pn mk).prod (Q.hn j)) hD hB
    (show Rep ((Q.hn i).prod ((Q.pn mk).prod (Q.hn j))) (Q.sig l)
      (v : Matrix (A.SigCol l) (Hc i × (A.P mk × Hc j)) ℂ)ᵀ V from hv)
  refine h.congr ?_
  ext q c
  rfl

/-- **Appending an unmarked child before the mark.** -/
theorem st_childU (k : A.Kind) (l : List (A.Kind ⊕ A.Old)) (i i' j : ι) (e : (N.dec i i').β)
    {v : JSpace (K := ℂ) A mk (.inl (.inl (some k, i)))} {w : JSpace (K := ℂ) A mk (.inr (.inr (l, i', j)))}
    {V W DF : FM} (hv : St Q mk _ v V) (hw : St Q mk _ w W)
    (hD : Rep (Q.hn ((N.dec i i').name e)) ((Q.hn i).prod (Q.hn i')) ((N.dec i i').row e) DF) :
    St Q mk (.inr (.inr (.inl k :: l, (N.dec i i').name e, j))) (childUBil (mk := mk) N k l i i' j e v w)
      (fmul ((Q.hn ((N.dec i i').name e)).n * ((Q.pn mk).prod (Q.hn j)).n)
        ((Q.hn i).n * (Q.hn i').n * ((Q.pn mk).prod (Q.hn j)).n) ((Q.pn k).n * (Q.sig l).n)
        (fkron (Q.hn ((N.dec i i').name e)).n ((Q.hn i).n * (Q.hn i').n)
          ((Q.pn mk).prod (Q.hn j)).n ((Q.pn mk).prod (Q.hn j)).n DF (fid ((Q.pn mk).prod (Q.hn j)).n))
        (fkron (Q.hn i).n (Q.pn k).n ((Q.hn i').n * ((Q.pn mk).prod (Q.hn j)).n) (Q.sig l).n V W)) := by
  have h := rep_pre (r := (Q.pn mk).prod (Q.hn j)) hD
    (show Rep (Q.hn i) (Q.pn k) (v : Matrix (A.P k) (Hc i) ℂ)ᵀ V from hv)
    (show Rep ((Q.hn i').prod ((Q.pn mk).prod (Q.hn j))) (Q.sig l)
      (w : Matrix (A.SigCol l) (Hc i' × (A.P mk × Hc j)) ℂ)ᵀ W from hw)
  refine h.congr ?_
  ext q c
  rfl

/-- **Appending an unmarked rest after a marked child.** -/
theorem st_childM (k : A.Kind) (l : List (A.Kind ⊕ A.Old)) (i j j' : ι) (e : (N.dec j j').β)
    {v : JSpace (K := ℂ) A mk (.inr (.inl (some k, i, j)))} {w : JSpace (K := ℂ) A mk (.inl (.inr (l, j')))}
    {V W DF : FM} (hv : St Q mk _ v V) (hw : St Q mk _ w W)
    (hD : Rep (Q.hn ((N.dec j j').name e)) ((Q.hn j).prod (Q.hn j')) ((N.dec j j').row e) DF) :
    St Q mk (.inr (.inr (.inl k :: l, i, (N.dec j j').name e))) (childMBil (mk := mk) N k l i j j' e v w)
      (fmul ((Q.hn i).n * (Q.pn mk).n * (Q.hn ((N.dec j j').name e)).n)
        ((Q.hn i).n * (Q.pn mk).n * ((Q.hn j).n * (Q.hn j').n)) ((Q.pn k).n * (Q.sig l).n)
        (fkron ((Q.hn i).n * (Q.pn mk).n) ((Q.hn i).n * (Q.pn mk).n) (Q.hn ((N.dec j j').name e)).n
          ((Q.hn j).n * (Q.hn j').n) (fid ((Q.hn i).n * (Q.pn mk).n)) DF)
        (fkron ((Q.hn i).n * ((Q.pn mk).n * (Q.hn j).n)) (Q.pn k).n (Q.hn j').n (Q.sig l).n V W)) := by
  have h := rep_post (p := Q.pn mk) hD
    (show Rep ((Q.hn i).prod ((Q.pn mk).prod (Q.hn j))) (Q.pn k)
      (v : Matrix (A.P k) (Hc i × (A.P mk × Hc j)) ℂ)ᵀ V from hv)
    (show Rep (Q.hn j') (Q.sig l) (w : Matrix (A.SigCol l) (Hc j') ℂ)ᵀ W from hw)
  refine h.congr ?_
  ext q c
  rfl

end SymPlGH.Decision.Even.Cert
