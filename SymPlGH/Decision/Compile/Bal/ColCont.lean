module

public import SymPlGH.Decision.Diagram.ColStar
public import SymPlGH.Decision.Compile.Bal.RowsLit

/-!
# Passing opened columns through literal prefixes

Section 43: for any prefix word `P` and any listed `c`, there are physical maps `D_a : F(T_a P) → F(P T_c)`
such that simultaneously for all literal `p` on `P`, `j(p) ⋆ r_c = Σ_a D_a (r_a ⋆ j(p))`. For the empty prefix
take the identity; for one letter multiply the last test on the right by `j(p)` and cap `Y^∨ Y`, and the snake
gives the left side of this identity; for `P = Y P'` apply the identity first to `p'` and then, in their
inputs, the one-letter case to `j(y) ⋆ r_a`.

In a flat reading of the opened category, the columns `r_a` are flat columns fixed by the projections of the words
`T_a` (`IsCol`), `j(p) = J_P p` with the word encoding `J_P`, and `⋆` is the balanced Kronecker encoding. The
identity for all literal `p` at once is the identity of matrices `J_P ⋆ r_c = Σ_a D_a (r_a ⋆ J_P)`:

* `ColSpan W`: the span of the vectors `A r_a` with `A` generated (the row tests);
* `PassTo P V`: the span of the matrices `D_a (r_a ⋆ J_P)` with `D_a : T_a P → V` generated; it is closed under
  generated maps (`PassTo.read_mem`) and under tensoring with the encoding of a word on the right
  (`PassTo.tensor_right`), and applied to a literal column whose encoding lies in the span of the columns it gives a
  vector of that span (`PassTo.col_mem`, with the join test);
* `prefix_mem`: `J_P ⋆ r_c ∈ PassTo P (P T_c)` for every literal word `P`, from the unit laws at the words of the
  columns (empty prefix), the opened caps intertwining with the literal caps, the snake identity of the literal
  duals and the third test (one letter, `letter_mem`), and the two factors in turn (tensor products).

Section 43 continues: `j(f) = Σ_b A_b r_b` with physical `A_b` is maintained during the sweep; the empty state
starts it, a cap just postcomposes, an insertion of `σ` in `P Q` is handled by the previous identity, and the
join test finishes the induction. Decoding then gives the containment.

* `sweep_mem`: the encoding `J_W f` of every state of the sweep of literal states lies in `ColSpan W`
  (`insert_mem` for an insertion);
* `colState_mem_span`: when `Π t` is a literal state at the tested word and `M_ℓ J Π = 1`, `t` is `M_ℓ J f` for the
  state `f = Π t`, hence in the span of the decoded columns `M_ℓ A r_a` (the decoded span with the pull back `Π`);
* `snake_flat`: the snake identity of literal coordinate duals in the flat form used by `ColPass`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Cols

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Rows SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Decision.Spaces.Pair (wmap)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Generated maps are closed -/

section Gen

variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- The inverse associator lies in the generated maps. -/
theorem gen_assoc_inv (X Y Z : Word (Λ ⊕ κ)) :
    Generated d G (X := .tensor X (.tensor Y Z)) (Y := .tensor (.tensor X Y) Z)
      (α_ (real (gl R D) X) (real (gl R D) Y) (real (gl R D) Z)).inv := by
  have h := Generated.adjoint (d := d) (G := G) (Generated.assoc X Y Z)
  rwa [d.adjoint_associator] at h

/-- The inverse left unitor lies in the generated maps. -/
theorem gen_lunitor_inv (X : Word (Λ ⊕ κ)) :
    Generated d G (X := X) (Y := .tensor .empty X) (λ_ (real (gl R D) X)).inv := by
  have h := Generated.adjoint (d := d) (G := G) (Generated.leftUnitor X)
  rwa [d.adjoint_leftUnitor] at h

/-- The inverse right unitor lies in the generated maps. -/
theorem gen_runitor_inv (X : Word (Λ ⊕ κ)) :
    Generated d G (X := X) (Y := .tensor X .empty) (ρ_ (real (gl R D) X)).inv := by
  have h := Generated.adjoint (d := d) (G := G) (Generated.rightUnitor X)
  rwa [d.adjoint_rightUnitor] at h

end Gen

/-! ### The spans -/

section Defs

variable (r : FlatCat d) {κ Λ : Type} (R : κ → C) (D : Λ → C)
  (G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y))
  {ι : Type} (T : ι → Word (Λ ⊕ κ)) (rc : ι → FM)

/-- **The span of the columns after generated maps** at a word (the row tests): the vectors `A r_a` with `A`
generated. -/
def ColSpan (W : Word (Λ ⊕ κ)) : Submodule ℂ FM :=
  Submodule.span ℂ {v | ∃ a, ∃ A : real (gl R D) (T a) ⟶ real (gl R D) W, Generated d G A ∧
    v = fmul (r.osz (real (gl R D) W)) (r.osz (real (gl R D) (T a))) 1 (r.read A) (rc a)}

variable (nL : Λ ⊕ κ → ℕ) (jL : Λ ⊕ κ → FM) (η : FM)

/-- **The passages of the columns through a word `P` into a word `V`** (the containment through prefixes): the
matrices `D_a (r_a ⋆ J_P)` with `D_a : T_a P → V` generated. -/
def PassTo (P V : Word (Λ ⊕ κ)) : Submodule ℂ FM :=
  Submodule.span ℂ {M | ∃ a, ∃ Dm : real (gl R D) (.tensor (T a) P) ⟶ real (gl R D) V, Generated d G Dm ∧
    M = fmul (r.osz (real (gl R D) V)) (r.osz (real (gl R D) (.tensor (T a) P)))
      (SymPlGH.Decision.Diagram.wsize nL P) (r.read Dm)
      (tensorEnc r (real (gl R D) (T a)) (real (gl R D) P) 1 (SymPlGH.Decision.Diagram.wsize nL P) (rc a)
        (wenc r (gl R D) nL jL η P))}

variable {L : Type} (φ : L → Λ ⊕ κ) (dual : L → L)
  (capO : ∀ x, real (gl R D) (.tensor (.letter (φ (dual x))) (.letter (φ x))) ⟶ real (gl R D) .empty)

/-- **The cap closing a bent column** (Section 43, the cap `Y^∨ Y`): `(Y (T_c Y^∨)) Y → Y T_c` with
the opened cap of the
literal letter `x`, `Y = φ x`. -/
abbrev capK (x : L) (c : ι) :
    real (gl R D) (.tensor (.tensor (.letter (φ x)) (.tensor (T c) (.letter (φ (dual x))))) (.letter (φ x))) ⟶
      real (gl R D) (.tensor (.letter (φ x)) (T c)) :=
  (α_ (gl R D (φ x)) (real (gl R D) (T c) ⊗ gl R D (φ (dual x))) (gl R D (φ x))).hom ≫
    (𝟙 (gl R D (φ x)) ⊗ₘ (α_ (real (gl R D) (T c)) (gl R D (φ (dual x))) (gl R D (φ x))).hom) ≫
    (𝟙 (gl R D (φ x)) ⊗ₘ (𝟙 (real (gl R D) (T c)) ⊗ₘ capO x)) ≫
    (𝟙 (gl R D (φ x)) ⊗ₘ (ρ_ (real (gl R D) (T c))).hom)

variable (tcup tcap : L → FM)

/-- **The data passing the columns through literal prefixes** (Section 43): word encodings of the letters, the
columns fixed by the projections of their words, the unit laws at these words, opened caps of the literal letters,
generated and intertwining with the literal caps `tcap`, the snake identity of the literal cups `tcup` and caps, and
the third row test: the bent columns `Σ_i j(e_i) ⋆ r_c ⋆ j(e_i^∨)` lie in the span of the columns after generated
maps. -/
structure ColPass : Prop where
  enc : WordEnc r (gl R D) nL jL η
  col : ∀ a, IsCol r (real (gl R D) (T a)) (rc a)
  unitL : ∀ a, UnitL r η (real (gl R D) (T a))
  unitR : ∀ a, UnitR r η (real (gl R D) (T a))
  capG : ∀ x, Generated d G (capO x)
  capI : ∀ x, Intw r (nL (φ (dual x)) * nL (φ x)) 1
    (tensorEnc r (gl R D (φ (dual x))) (gl R D (φ x)) (nL (φ (dual x))) (nL (φ x)) (jL (φ (dual x))) (jL (φ x)))
    η (capO x) (tcap x)
  snake : ∀ x, fmul (nL (φ x)) (nL (φ x) * (nL (φ (dual x)) * nL (φ x))) (nL (φ x))
    (fkron (nL (φ x)) (nL (φ x)) 1 (nL (φ (dual x)) * nL (φ x)) (fid (nL (φ x))) (tcap x))
    (fkron (nL (φ x) * nL (φ (dual x))) 1 (nL (φ x)) (nL (φ x)) (tcup x) (fid (nL (φ x)))) = fid (nL (φ x))
  bend : ∀ x c, fmul (r.osz (gl R D (φ x) ⊗ (real (gl R D) (T c) ⊗ gl R D (φ (dual x)))))
    (nL (φ x) * nL (φ (dual x))) 1
    (tensorEnc r (gl R D (φ x)) (real (gl R D) (T c) ⊗ gl R D (φ (dual x))) (nL (φ x)) (nL (φ (dual x)))
      (jL (φ x)) (tensorEnc r (real (gl R D) (T c)) (gl R D (φ (dual x))) 1 (nL (φ (dual x))) (rc c)
        (jL (φ (dual x)))))
    (tcup x) ∈ ColSpan r R D G T rc (.tensor (.letter (φ x)) (.tensor (T c) (.letter (φ (dual x)))))

end Defs

section Lemmas

variable {r : FlatCat d} {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {ι : Type} {T : ι → Word (Λ ⊕ κ)} {rc : ι → FM} {nL : Λ ⊕ κ → ℕ} {jL : Λ ⊕ κ → FM} {η : FM}

local notation "Gw" => real (gl R D)
local notation "Jw" => wenc r (gl R D) nL jL η
local notation "ws" => SymPlGH.Decision.Diagram.wsize nL

/-- **Generated maps act on the span of the columns.** -/
theorem ColSpan.read_mem {U V : Word (Λ ⊕ κ)} {v : FM} (hv : v ∈ ColSpan r R D G T rc U)
    {g : Gw U ⟶ Gw V} (hg : Generated d G g) :
    fmul (r.osz (Gw V)) (r.osz (Gw U)) 1 (r.read g) v ∈ ColSpan r R D G T rc V := by
  refine map_span_mem (fmulL (r.osz (Gw V)) (r.osz (Gw U)) 1 (r.read g)) (fun x hx => ?_) hv
  obtain ⟨a, A, hA, rfl⟩ := hx
  refine Submodule.subset_span ⟨a, A ≫ g, Generated.comp hA hg, ?_⟩
  show fmul _ _ 1 (r.read g) (fmul _ _ 1 (r.read A) (rc a)) = _
  rw [read_comp_fmul]

/-- **Generated maps act on the passages.** -/
theorem PassTo.read_mem {P V V' : Word (Λ ⊕ κ)} {M : FM} (hM : M ∈ PassTo r R D G T rc nL jL η P V)
    {g : Gw V ⟶ Gw V'} (hg : Generated d G g) :
    fmul (r.osz (Gw V')) (r.osz (Gw V)) (ws P) (r.read g) M ∈ PassTo r R D G T rc nL jL η P V' := by
  refine map_span_mem (fmulL (r.osz (Gw V')) (r.osz (Gw V)) (ws P) (r.read g)) (fun x hx => ?_) hM
  obtain ⟨a, Dm, hDm, rfl⟩ := hx
  refine Submodule.subset_span ⟨a, Dm ≫ g, Generated.comp hDm hg, ?_⟩
  show fmul _ _ _ (r.read g) (fmul _ _ _ (r.read Dm) _) = _
  rw [read_comp_fmul]

/-- **A column times the span of the columns** (with the join row test): `r_a ⋆ w` lies in the span at
`T_a U` for `w` in the span at `U`. -/
theorem ColSpan.tensorEnc_left (hcol : ∀ a, IsCol r (Gw (T a)) (rc a))
    (join : ∀ a b, tensorEnc r (Gw (T a)) (Gw (T b)) 1 1 (rc a) (rc b) ∈
      ColSpan r R D G T rc (.tensor (T a) (T b)))
    (a : ι) {U : Word (Λ ⊕ κ)} {w : FM} (hw : w ∈ ColSpan r R D G T rc U) :
    tensorEnc r (Gw (T a)) (Gw U) 1 1 (rc a) w ∈ ColSpan r R D G T rc (.tensor (T a) U) := by
  refine map_span_mem (tensorEncL r (Gw (T a)) (Gw U) 1 1 (rc a)) (fun x hx => ?_) hw
  obtain ⟨b, A, hA, rfl⟩ := hx
  have e := read_tensorEnc (r := r) (𝟙 (Gw (T a))) A (n := 1) (n' := 1) (rc a) (rc b)
  rw [r.read_id, (hcol a).fix] at e
  show tensorEnc r (Gw (T a)) (Gw U) 1 1 (rc a) (fmul _ _ 1 (r.read A) (rc b)) ∈ _
  rw [← e]
  exact ColSpan.read_mem (join a b) (Generated.tensor (Generated.id (T a)) hA)

/-- **Passages tensored on the right with the encoding of a word.** -/
theorem PassTo.tensor_right (hW : WordEnc r (gl R D) nL jL η) (hcol : ∀ a, IsCol r (Gw (T a)) (rc a))
    {P V : Word (Λ ⊕ κ)} {M : FM} (hM : M ∈ PassTo r R D G T rc nL jL η P V) (Q : Word (Λ ⊕ κ)) :
    tensorEnc r (Gw V) (Gw Q) (ws P) (ws Q) M (Jw Q) ∈
      PassTo r R D G T rc nL jL η (.tensor P Q) (.tensor V Q) := by
  refine map_span_mem (tensorEncR r (Gw V) (Gw Q) (ws P) (ws Q) (Jw Q)) (fun x hx => ?_) hM
  obtain ⟨a, Dm, hDm, rfl⟩ := hx
  refine Submodule.subset_span ⟨a, (α_ (Gw (T a)) (Gw P) (Gw Q)).inv ≫ (Dm ⊗ₘ 𝟙 (Gw Q)),
    Generated.comp (gen_assoc_inv (T a) P Q) (Generated.tensor hDm (Generated.id Q)), ?_⟩
  have e1 := read_tensorEnc (r := r) Dm (𝟙 (Gw Q)) (n := ws P) (n' := ws Q)
    (tensorEnc r (Gw (T a)) (Gw P) 1 (ws P) (rc a) (Jw P)) (Jw Q)
  rw [r.read_id, hW.fix Q] at e1
  have e2 := assoc_inv_tensorEnc (r := r) (Gw (T a)) (Gw P) (Gw Q) (nX := 1) (nY := ws P) (nZ := ws Q)
    (JY := Jw P) (hcol a).fix (hW.fix Q)
  simp only [Nat.one_mul] at e2
  show tensorEnc r (Gw V) (Gw Q) (ws P) (ws Q)
      (fmul _ _ (ws P) (r.read Dm) (tensorEnc r (Gw (T a)) (Gw P) 1 (ws P) (rc a) (Jw P))) (Jw Q) =
    fmul _ _ (ws P * ws Q) (r.read ((α_ (Gw (T a)) (Gw P) (Gw Q)).inv ≫ (Dm ⊗ₘ 𝟙 (Gw Q))))
      (tensorEnc r (Gw (T a)) (Gw P ⊗ Gw Q) 1 (ws P * ws Q) (rc a)
        (tensorEnc r (Gw P) (Gw Q) (ws P) (ws Q) (Jw P) (Jw Q)))
  rw [read_comp_fmul, e2, e1]

/-- **Passages applied to a literal column whose encoding lies in the span of the columns** (with the join test):
`D_a (r_a ⋆ J_P) t = D_a (r_a ⋆ J_P t)`. -/
theorem PassTo.col_mem (hcol : ∀ a, IsCol r (Gw (T a)) (rc a))
    (join : ∀ a b, tensorEnc r (Gw (T a)) (Gw (T b)) 1 1 (rc a) (rc b) ∈
      ColSpan r R D G T rc (.tensor (T a) (T b)))
    {P V : Word (Λ ⊕ κ)} {M t : FM} (hM : M ∈ PassTo r R D G T rc nL jL η P V) (ht : Boxed (ws P) 1 t)
    (hJt : fmul (r.osz (Gw P)) (ws P) 1 (Jw P) t ∈ ColSpan r R D G T rc P) :
    fmul (r.osz (Gw V)) (ws P) 1 M t ∈ ColSpan r R D G T rc V := by
  refine map_span_mem (fmulR (r.osz (Gw V)) (ws P) 1 t) (fun x hx => ?_) hM
  obtain ⟨a, Dm, hDm, rfl⟩ := hx
  have e := tensorEnc_fmul (r := r) (Gw (T a)) (Gw P) (n := 1) (n' := ws P) (m := 1) (m' := 1) (rc a) (Jw P)
    (fid 1) t
  rw [fmul_fid_right (hcol a).boxed, fkron_one_left ht] at e
  simp only [Nat.one_mul] at e
  show fmul _ (ws P) 1 (fmul _ _ (ws P) (r.read Dm) _) t ∈ _
  rw [fmul_assoc, e]
  exact ColSpan.read_mem (ColSpan.tensorEnc_left hcol join a hJt) hDm

end Lemmas

/-! ### The prefix identity -/

section Prefix

variable {r : FlatCat d} {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {ι : Type} {T : ι → Word (Λ ⊕ κ)} {rc : ι → FM} {nL : Λ ⊕ κ → ℕ} {jL : Λ ⊕ κ → FM} {η : FM}
  {L : Type} {φ : L → Λ ⊕ κ} {dual : L → L}
  {capO : ∀ x, real (gl R D) (.tensor (.letter (φ (dual x))) (.letter (φ x))) ⟶ real (gl R D) .empty}
  {tcup tcap : L → FM}

local notation "Gw" => real (gl R D)
local notation "Jw" => wenc r (gl R D) nL jL η
local notation "ws" => SymPlGH.Decision.Diagram.wsize nL

/-- When every cap is generated, so is every map `capK` built from it. -/
theorem gen_capK (hcap : ∀ x, Generated d G (capO x)) (x : L) (c : ι) :
    Generated d G (capK R D T φ dual capO x c) :=
  Generated.comp (Generated.assoc (.letter (φ x)) (.tensor (T c) (.letter (φ (dual x)))) (.letter (φ x)))
    (Generated.comp
      (Generated.tensor (Generated.id (.letter (φ x))) (Generated.assoc (T c) (.letter (φ (dual x))) (.letter (φ x))))
      (Generated.comp (Generated.tensor (Generated.id (.letter (φ x))) (Generated.tensor (Generated.id (T c)) (hcap x)))
        (Generated.tensor (Generated.id (.letter (φ x))) (Generated.rightUnitor (T c)))))

variable (h : ColPass r R D G T rc nL jL η φ dual capO tcup tcap)
include h

/-- **The empty prefix** (Section 43: for the empty prefix the identity is used): `η ⋆ r_c = λ⁻¹ ρ (r_c ⋆ η)`. -/
theorem PassTo.empty_mem (c : ι) :
    tensorEnc r (𝟙_ C) (Gw (T c)) 1 1 η (rc c) ∈ PassTo r R D G T rc nL jL η .empty (.tensor .empty (T c)) := by
  refine Submodule.subset_span ⟨c, (ρ_ (Gw (T c))).hom ≫ (λ_ (Gw (T c))).inv,
    Generated.comp (Generated.rightUnitor (T c)) (gen_lunitor_inv (T c)), ?_⟩
  show _ = fmul _ _ 1 _ (tensorEnc r (Gw (T c)) (𝟙_ C) 1 1 (rc c) η)
  rw [read_comp_fmul, UnitR.col h.enc.boxed_unit (h.unitR c) (h.col c),
    UnitL.col_inv h.enc.boxed_unit (h.unitL c) (h.col c)]

/-- **One letter** (Section 43: for one letter the last test is multiplied on the right by `j(p)` and capped
by `Y^∨ Y`, and the snake gives the left side of the identity). -/
theorem PassTo.letter_mem (x : L) (c : ι) :
    tensorEnc r (gl R D (φ x)) (Gw (T c)) (nL (φ x)) 1 (jL (φ x)) (rc c) ∈
      PassTo r R D G T rc nL jL η (.letter (φ x)) (.tensor (.letter (φ x)) (T c)) := by
  have hW := h.enc
  have hv := h.col c
  have i1 := Intw.assoc_p (r := r) (X := gl R D (φ x)) (Y := Gw (T c) ⊗ gl R D (φ (dual x))) (Z := gl R D (φ x))
    (nY := nL (φ (dual x)))
    (JY := tensorEnc r (Gw (T c)) (gl R D (φ (dual x))) 1 (nL (φ (dual x))) (rc c) (jL (φ (dual x))))
    (hW.fix_letter (φ x)) (hW.fix_letter (φ x))
  have i2a := Intw.assoc_p (r := r) (X := Gw (T c)) (Y := gl R D (φ (dual x))) (Z := gl R D (φ x))
    (nY := nL (φ (dual x))) (JY := jL (φ (dual x))) hv.fix (hW.fix_letter (φ x))
  simp only [Nat.one_mul] at i2a
  have i2 := (Intw.idF (hW.boxed_letter (φ x)) (hW.fix_letter (φ x))).tensorP i2a
  have i3a := (Intw.idF hv.boxed hv.fix).tensorP (h.capI x)
  simp only [Nat.one_mul] at i3a
  have i3 := (Intw.idF (hW.boxed_letter (φ x)) (hW.fix_letter (φ x))).tensorP i3a
  have i4 := (Intw.idF (hW.boxed_letter (φ x)) (hW.fix_letter (φ x))).tensorP
    (UnitR.intw hW.boxed_unit (h.unitR c) hv)
  have hK := (i1.comp (i2.comp (i3.comp i4))).2.1
  rw [Nat.mul_assoc (nL (φ x)) (nL (φ (dual x))) (nL (φ x))] at hK
  simp only [fkron_fid] at hK
  rw [fkron_one_left (h.capI x).1, fmul_fid_left (boxed_fkron _ _ _ _ _ _),
    fmul_fid_right (boxed_fkron _ _ _ _ _ _), fmul_fid_right (boxed_fkron _ _ _ _ _ _)] at hK
  have e1 := tensorEnc_fmul (r := r) (gl R D (φ x) ⊗ (Gw (T c) ⊗ gl R D (φ (dual x)))) (gl R D (φ x))
    (n := nL (φ x) * nL (φ (dual x))) (n' := nL (φ x)) (m := 1) (m' := nL (φ x))
    (tensorEnc r (gl R D (φ x)) (Gw (T c) ⊗ gl R D (φ (dual x))) (nL (φ x)) (nL (φ (dual x))) (jL (φ x))
      (tensorEnc r (Gw (T c)) (gl R D (φ (dual x))) 1 (nL (φ (dual x))) (rc c) (jL (φ (dual x)))))
    (jL (φ x)) (tcup x) (fid (nL (φ x)))
  rw [fmul_fid_right (hW.boxed_letter (φ x)), Nat.one_mul, Nat.mul_assoc] at e1
  have key := map_span_mem
    (fmulL (r.osz (gl R D (φ x) ⊗ Gw (T c)))
      (r.osz ((gl R D (φ x) ⊗ (Gw (T c) ⊗ gl R D (φ (dual x)))) ⊗ gl R D (φ x))) (nL (φ x))
      (r.read (capK R D T φ dual capO x c)) ∘ₗ
      tensorEncR r (gl R D (φ x) ⊗ (Gw (T c) ⊗ gl R D (φ (dual x)))) (gl R D (φ x)) 1 (nL (φ x)) (jL (φ x)))
    (Q := PassTo r R D G T rc nL jL η (.letter (φ x)) (.tensor (.letter (φ x)) (T c))) (fun w hw => ?_)
    (h.bend x c)
  · convert key using 1
    simp only [LinearMap.comp_apply, fmulL, tensorEncR, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← e1, ← fmul_assoc, hK, fmul_assoc, Nat.mul_one, h.snake x,
      fmul_fid_right ((boxed_tensorEnc _ _ _ _ _ _).mono rfl (Nat.mul_one _))]
  · obtain ⟨a, A, hA, rfl⟩ := hw
    refine Submodule.subset_span ⟨a, (A ⊗ₘ 𝟙 (gl R D (φ x))) ≫ capK R D T φ dual capO x c,
      Generated.comp (Generated.tensor hA (Generated.id (.letter (φ x)))) (gen_capK h.capG x c), ?_⟩
    have e := read_tensorEnc (r := r) A (𝟙 (gl R D (φ x))) (n := 1) (n' := nL (φ x)) (rc a) (jL (φ x))
    rw [r.read_id, hW.fix_letter, Nat.one_mul] at e
    simp only [LinearMap.comp_apply, fmulL, tensorEncR, LinearMap.coe_mk, AddHom.coe_mk]
    show _ = fmul _ _ (nL (φ x)) _ (tensorEnc r (Gw (T a)) (gl R D (φ x)) 1 (nL (φ x)) (rc a) (jL (φ x)))
    rw [read_comp_fmul (A ⊗ₘ 𝟙 (gl R D (φ x))) (capK R D T φ dual capO x c), e]

omit h in
/-- **The prefix identity** (Section 43): for every literal word `P` and listed `c`, `J_P ⋆ r_c` is a sum of
generated maps after `r_a ⋆ J_P`. -/
theorem prefix_mem (h : ColPass r R D G T rc nL jL η φ dual capO tcup tcap) :
    ∀ (P : Word L) (c : ι), tensorEnc r (Gw (wmap φ P)) (Gw (T c)) (ws (wmap φ P)) 1 (Jw (wmap φ P)) (rc c) ∈
      PassTo r R D G T rc nL jL η (wmap φ P) (.tensor (wmap φ P) (T c))
  | .empty, c => PassTo.empty_mem h c
  | .letter x, c => PassTo.letter_mem h x c
  | .tensor P₁ P₂, c => by
    have h₂ := prefix_mem h P₂ c
    have e := assoc_inv_tensorEnc (r := r) (Gw (wmap φ P₁)) (Gw (wmap φ P₂)) (Gw (T c))
      (nX := ws (wmap φ P₁)) (nY := ws (wmap φ P₂)) (nZ := 1) (JY := Jw (wmap φ P₂)) (h.enc.fix _) (h.col c).fix
    simp only [Nat.mul_one] at e
    show tensorEnc r (Gw (wmap φ P₁) ⊗ Gw (wmap φ P₂)) (Gw (T c)) (ws (wmap φ P₁) * ws (wmap φ P₂)) 1
        (tensorEnc r (Gw (wmap φ P₁)) (Gw (wmap φ P₂)) (ws (wmap φ P₁)) (ws (wmap φ P₂)) (Jw (wmap φ P₁))
          (Jw (wmap φ P₂))) (rc c) ∈
      PassTo r R D G T rc nL jL η (.tensor (wmap φ P₁) (wmap φ P₂))
        (.tensor (.tensor (wmap φ P₁) (wmap φ P₂)) (T c))
    rw [← e]
    refine map_span_mem (fmulL (r.osz ((Gw (wmap φ P₁) ⊗ Gw (wmap φ P₂)) ⊗ Gw (T c)))
      (r.osz (Gw (wmap φ P₁) ⊗ (Gw (wmap φ P₂) ⊗ Gw (T c)))) (ws (wmap φ P₁) * ws (wmap φ P₂))
      (r.read (α_ (Gw (wmap φ P₁)) (Gw (wmap φ P₂)) (Gw (T c))).inv) ∘ₗ
      tensorEncL r (Gw (wmap φ P₁)) (Gw (wmap φ P₂) ⊗ Gw (T c)) (ws (wmap φ P₁)) (ws (wmap φ P₂))
        (Jw (wmap φ P₁))) (fun w hw => ?_) h₂
    obtain ⟨b, Db, hDb, rfl⟩ := hw
    have h₃ := PassTo.read_mem (PassTo.tensor_right h.enc h.col (prefix_mem h P₁ b) (wmap φ P₂))
      (Generated.comp (Generated.assoc (wmap φ P₁) (T b) (wmap φ P₂))
        (Generated.comp (Generated.tensor (Generated.id (wmap φ P₁)) hDb)
          (gen_assoc_inv (wmap φ P₁) (wmap φ P₂) (T c))))
    convert h₃ using 1
    have ea := assoc_tensorEnc (r := r) (Gw (wmap φ P₁)) (Gw (T b)) (Gw (wmap φ P₂))
      (nX := ws (wmap φ P₁)) (nY := 1) (nZ := ws (wmap φ P₂)) (JY := rc b) (h.enc.fix _) (h.enc.fix _)
    simp only [Nat.mul_one, Nat.one_mul] at ea
    have eb := read_tensorEnc (r := r) (𝟙 (Gw (wmap φ P₁))) Db (n := ws (wmap φ P₁)) (n' := ws (wmap φ P₂))
      (Jw (wmap φ P₁)) (tensorEnc r (Gw (T b)) (Gw (wmap φ P₂)) 1 (ws (wmap φ P₂)) (rc b) (Jw (wmap φ P₂)))
    rw [r.read_id, h.enc.fix] at eb
    simp only [LinearMap.comp_apply, fmulL, tensorEncL, LinearMap.coe_mk, AddHom.coe_mk]
    show _ = fmul _ _ (ws (wmap φ P₁) * ws (wmap φ P₂)) _
      (tensorEnc r (Gw (wmap φ P₁) ⊗ Gw (T b)) (Gw (wmap φ P₂)) (ws (wmap φ P₁)) (ws (wmap φ P₂))
        (tensorEnc r (Gw (wmap φ P₁)) (Gw (T b)) (ws (wmap φ P₁)) 1 (Jw (wmap φ P₁)) (rc b)) (Jw (wmap φ P₂)))
    rw [read_comp_fmul, read_comp_fmul, ea, eb]

end Prefix

/-! ### The sweep and the decoded span -/

section Sweep

variable {r : FlatCat d} {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {ι : Type} {T : ι → Word (Λ ⊕ κ)} {rc : ι → FM} {nL : Λ ⊕ κ → ℕ} {jL : Λ ⊕ κ → FM} {η : FM}
  {Λl κl : Type} {nLl : Λl ⊕ κl → ℕ} {φ : Λl ⊕ κl → Λ ⊕ κ} {dual : Λl ⊕ κl → Λl ⊕ κl}
  {capO : ∀ x, real (gl R D) (.tensor (.letter (φ (dual x))) (.letter (φ x))) ⟶ real (gl R D) .empty}
  {tcup tcap : Λl ⊕ κl → FM}

local notation "Gw" => real (gl R D)
local notation "Jw" => wenc r (gl R D) nL jL η
local notation "ws" => SymPlGH.Decision.Diagram.wsize nL
local notation "Ob" => Obj (fullOn (Λl ⊕ κl) nLl)
local notation "Lt" => letterOn (Λl ⊕ κl) nLl

/-- The size of the realized literal word is the size of its mapped letter word. -/
theorem osize_lit (hn : ∀ x, nL (φ x) = nLl x) (W : Word (Λl ⊕ κl)) :
    osize (real Lt W) = ws (wmap φ W) := by
  rw [osize_real, RowsLit.wsize_wmap φ hn]

/-- **The snake identity of literal duals in flat form**, at the sizes of the model letters: the `snake` field of
`ColPass` for the literal cups and caps of coordinate duals. -/
theorem snake_flat (hn : ∀ x, nL (φ x) = nLl x) (Du : LetterDuals Lt) (x : Λl ⊕ κl) :
    fmul (nL (φ x)) (nL (φ x) * (nL (φ (Du.dual x)) * nL (φ x))) (nL (φ x))
      (fkron (nL (φ x)) (nL (φ x)) 1 (nL (φ (Du.dual x)) * nL (φ x)) (fid (nL (φ x))) (toFM (Du.cap x)))
      (fkron (nL (φ x) * nL (φ (Du.dual x))) 1 (nL (φ x)) (nL (φ x)) (toFM (Du.cup x)) (fid (nL (φ x)))) =
    fid (nL (φ x)) := by
  have e := congrArg toFM (Du.snake x)
  simp only [toFM_comp, toFM_leftUnitor_inv, toFM_whiskerRight, toFM_associator_hom, toFM_whiskerLeft,
    toFM_rightUnitor_hom, toFM_id, osize_tensor, osize_unit, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] at e
  rw [fmul_fid_left ((boxed_fkron _ _ _ _ _ _).mono (Nat.mul_one _) rfl),
    fmul_fid_right ((boxed_fkron _ _ _ _ _ _).mono (Nat.mul_one _) rfl),
    fmul_fid_right (boxed_fmul _ _ _ _ _)] at e
  have h1 : osize (Lt x) = nL (φ x) := (hn x).symm
  have h2 : osize (Lt (Du.dual x)) = nL (φ (Du.dual x)) := (hn (Du.dual x)).symm
  simp only [h1, h2] at e
  exact e

variable (h : ColPass r R D G T rc nL jL η φ dual capO tcup tcap)
include h

/-- **Inserting a column of the span into a gap of a literal state** (Section 43: to insert `σ` in `P Q`, the
new column is `Σ_a (D_a ⊗_K 1_Q)(r_a ⋆ j(f))`, and the join test finishes the induction): if the encoding of the state
`t` on `P Q` and the column `w` lie in the spans of the columns, so does `(J_P ⋆ w ⋆ J_Q) t`. -/
theorem insert_mem (join : ∀ a b, tensorEnc r (Gw (T a)) (Gw (T b)) 1 1 (rc a) (rc b) ∈
      ColSpan r R D G T rc (.tensor (T a) (T b)))
    (P : Word (Λl ⊕ κl)) (X Q : Word (Λ ⊕ κ)) {t w : FM} (ht : Boxed (ws (wmap φ P) * ws Q) 1 t)
    (hft : fmul (r.osz (Gw (wmap φ P) ⊗ Gw Q)) (ws (wmap φ P) * ws Q) 1
      (tensorEnc r (Gw (wmap φ P)) (Gw Q) (ws (wmap φ P)) (ws Q) (Jw (wmap φ P)) (Jw Q)) t ∈
        ColSpan r R D G T rc (.tensor (wmap φ P) Q))
    (hw : w ∈ ColSpan r R D G T rc X) :
    fmul (r.osz (Gw (wmap φ P) ⊗ (Gw X ⊗ Gw Q))) (ws (wmap φ P) * ws Q) 1
      (tensorEnc r (Gw (wmap φ P)) (Gw X ⊗ Gw Q) (ws (wmap φ P)) (ws Q) (Jw (wmap φ P))
        (tensorEnc r (Gw X) (Gw Q) 1 (ws Q) w (Jw Q))) t ∈
      ColSpan r R D G T rc (.tensor (wmap φ P) (.tensor X Q)) := by
  refine map_span_mem (fmulR (r.osz (Gw (wmap φ P) ⊗ (Gw X ⊗ Gw Q))) (ws (wmap φ P) * ws Q) 1 t ∘ₗ
    tensorEncL r (Gw (wmap φ P)) (Gw X ⊗ Gw Q) (ws (wmap φ P)) (ws Q) (Jw (wmap φ P)) ∘ₗ
    tensorEncR r (Gw X) (Gw Q) 1 (ws Q) (Jw Q)) (fun x hx => ?_) hw
  obtain ⟨a, B, hB, rfl⟩ := hx
  have hP := PassTo.col_mem h.col join
    (PassTo.read_mem (PassTo.tensor_right h.enc h.col (prefix_mem h P a) Q)
      (Generated.comp (Generated.assoc (wmap φ P) (T a) Q)
        (Generated.tensor (Generated.id (wmap φ P)) (Generated.tensor hB (Generated.id Q))))) ht hft
  convert hP using 1
  have e1 := read_tensorEnc (r := r) B (𝟙 (Gw Q)) (n := 1) (n' := ws Q) (rc a) (Jw Q)
  rw [r.read_id, h.enc.fix Q, Nat.one_mul] at e1
  have e2 := read_tensorEnc (r := r) (𝟙 (Gw (wmap φ P))) (B ⊗ₘ 𝟙 (Gw Q)) (n := ws (wmap φ P)) (n' := ws Q)
    (Jw (wmap φ P)) (tensorEnc r (Gw (T a)) (Gw Q) 1 (ws Q) (rc a) (Jw Q))
  rw [r.read_id, h.enc.fix] at e2
  have e3 := assoc_tensorEnc (r := r) (Gw (wmap φ P)) (Gw (T a)) (Gw Q) (nX := ws (wmap φ P)) (nY := 1)
    (nZ := ws Q) (JY := rc a) (h.enc.fix _) (h.enc.fix Q)
  simp only [Nat.mul_one, Nat.one_mul] at e3
  simp only [LinearMap.comp_apply, fmulR, tensorEncL, tensorEncR, LinearMap.coe_mk, AddHom.coe_mk]
  show _ = fmul _ (ws (wmap φ P) * ws Q) 1 (fmul _ _ (ws (wmap φ P) * ws Q)
    (r.read ((α_ (Gw (wmap φ P)) (Gw (T a)) (Gw Q)).hom ≫ (𝟙 (Gw (wmap φ P)) ⊗ₘ (B ⊗ₘ 𝟙 (Gw Q)))))
    (tensorEnc r (Gw (wmap φ P) ⊗ Gw (T a)) (Gw Q) (ws (wmap φ P)) (ws Q)
      (tensorEnc r (Gw (wmap φ P)) (Gw (T a)) (ws (wmap φ P)) 1 (Jw (wmap φ P)) (rc a)) (Jw Q))) t
  rw [read_comp_fmul (α_ (Gw (wmap φ P)) (Gw (T a)) (Gw Q)).hom (𝟙 (Gw (wmap φ P)) ⊗ₘ (B ⊗ₘ 𝟙 (Gw Q))), e3, e2,
    e1]

/-- **The sweep in the flat model** (Section 43: `j(f) = Σ_b A_b r_b` with physical `A_b` is maintained during
the sweep; the empty state starts it and a cap just postcomposes): the encoding `J_W f` of every state `f` of
the sweep of literal states lies in the span of the columns after generated maps, given the tests of the shape
(`hempty` and `leaf`:
`j(σ)` for the primitive states including the empty one; `join`: `r_b ⋆ r_c`; the bend test in `ColPass`) and
generated maps of the model intertwining with the physical literals (`hbase`). -/
theorem sweep_mem (hn : ∀ x, nL (φ x) = nLl x)
    {basePh : Word (Λl ⊕ κl) → Word (Λl ⊕ κl) → FM → Prop} {primL : Word (Λl ⊕ κl) → Set FM}
    (hbase : ∀ X Y t, basePh X Y t → ∃ g : Gw (wmap φ X) ⟶ Gw (wmap φ Y), Generated d G g ∧
      Intw r (ws (wmap φ X)) (ws (wmap φ Y)) (Jw (wmap φ X)) (Jw (wmap φ Y)) g t)
    (join : ∀ a b, tensorEnc r (Gw (T a)) (Gw (T b)) 1 1 (rc a) (rc b) ∈
      ColSpan r R D G T rc (.tensor (T a) (T b)))
    (hempty : η ∈ ColSpan r R D G T rc .empty)
    (leaf : ∀ X, ∀ p ∈ primL X,
      fmul (r.osz (Gw (wmap φ X))) (ws (wmap φ X)) 1 (Jw (wmap φ X)) p ∈ ColSpan r R D G T rc (wmap φ X))
    {W : Word (Λl ⊕ κl)} {F : 𝟙_ Ob ⟶ real Lt W} (hF : Sweep (LPh nLl basePh) (primsOn nLl primL) W F) :
    fmul (r.osz (Gw (wmap φ W))) (ws (wmap φ W)) 1 (Jw (wmap φ W)) (toFM F) ∈
      ColSpan r R D G T rc (wmap φ W) := by
  induction hF with
  | empty =>
    rw [toFM_id, osize_unit]
    show fmul _ 1 1 η (fid 1) ∈ _
    rw [fmul_fid_right h.enc.boxed_unit]
    exact hempty
  | @insert P Q X f σ _ hσ ih =>
    have ht : Boxed (ws (wmap φ P) * ws (wmap φ Q)) 1 (toFM f) := by
      have hb := boxed_toFM f
      rwa [osize_tensor, osize_unit, osize_lit hn, osize_lit hn] at hb
    have eF : toFM (f ≫ real Lt P ◁ ((λ_ (real Lt Q)).inv ≫ σ ▷ real Lt Q)) =
        fmul (ws (wmap φ P) * (ws (wmap φ X) * ws (wmap φ Q))) (ws (wmap φ P) * ws (wmap φ Q)) 1
          (fkron (ws (wmap φ P)) (ws (wmap φ P)) (ws (wmap φ X) * ws (wmap φ Q)) (ws (wmap φ Q))
            (fid (ws (wmap φ P))) (fkron (ws (wmap φ X)) 1 (ws (wmap φ Q)) (ws (wmap φ Q)) (toFM σ)
              (fid (ws (wmap φ Q))))) (toFM f) := by
      rw [toFM_comp, toFM_whiskerLeft, toFM_comp, toFM_whiskerRight, toFM_leftUnitor_inv]
      simp only [osize_tensor, osize_unit, osize_lit hn, Nat.one_mul]
      rw [fmul_fid_right ((boxed_fkron _ _ _ _ _ _).mono rfl (Nat.one_mul _))]
    have e4 := tensorEnc_fmul (r := r) (Gw (wmap φ X)) (Gw (wmap φ Q)) (n := ws (wmap φ X))
      (n' := ws (wmap φ Q)) (m := 1) (m' := ws (wmap φ Q)) (Jw (wmap φ X)) (Jw (wmap φ Q)) (toFM σ)
      (fid (ws (wmap φ Q)))
    rw [fmul_fid_right (h.enc.boxed _)] at e4
    simp only [Nat.one_mul] at e4
    have e5 := tensorEnc_fmul (r := r) (Gw (wmap φ P)) (Gw (wmap φ X) ⊗ Gw (wmap φ Q)) (n := ws (wmap φ P))
      (n' := ws (wmap φ X) * ws (wmap φ Q)) (m := ws (wmap φ P)) (m' := ws (wmap φ Q)) (Jw (wmap φ P))
      (tensorEnc r (Gw (wmap φ X)) (Gw (wmap φ Q)) (ws (wmap φ X)) (ws (wmap φ Q)) (Jw (wmap φ X))
        (Jw (wmap φ Q)))
      (fid (ws (wmap φ P))) (fkron (ws (wmap φ X)) 1 (ws (wmap φ Q)) (ws (wmap φ Q)) (toFM σ)
        (fid (ws (wmap φ Q))))
    rw [fmul_fid_right (h.enc.boxed _), e4] at e5
    show fmul (r.osz (Gw (wmap φ P) ⊗ (Gw (wmap φ X) ⊗ Gw (wmap φ Q))))
        (ws (wmap φ P) * (ws (wmap φ X) * ws (wmap φ Q))) 1
        (tensorEnc r (Gw (wmap φ P)) (Gw (wmap φ X) ⊗ Gw (wmap φ Q)) (ws (wmap φ P))
          (ws (wmap φ X) * ws (wmap φ Q)) (Jw (wmap φ P))
          (tensorEnc r (Gw (wmap φ X)) (Gw (wmap φ Q)) (ws (wmap φ X)) (ws (wmap φ Q)) (Jw (wmap φ X))
            (Jw (wmap φ Q))))
        (toFM (f ≫ real Lt P ◁ ((λ_ (real Lt Q)).inv ≫ σ ▷ real Lt Q))) ∈
      ColSpan r R D G T rc (.tensor (wmap φ P) (.tensor (wmap φ X) (wmap φ Q)))
    rw [eF, ← fmul_assoc, e5]
    exact insert_mem h join P (wmap φ X) (wmap φ Q) ht ih (leaf X (toFM σ) hσ)
  | @post U V f g _ hg ih =>
    have hb' : ∀ (X Y : Word (Λ ⊕ κ)) t, RowsLit.RelBase φ basePh X Y t →
        ∃ g ∈ (fun (X Y : Word (Λ ⊕ κ)) => {g : Gw X ⟶ Gw Y | Generated d G g}) X Y,
          Intw r (ws X) (ws Y) (Jw X) (Jw Y) g t := by
      rintro _ _ t ⟨X, Y, rfl, rfl, hXY⟩
      exact hbase X Y t hXY
    obtain ⟨g', hg'G, hg'I⟩ := exists_generated_of_lit h.enc hb' (RowsLit.litGen_wmap φ hn hg)
    have hm := ColSpan.read_mem ih (RowsLit.Generated.flatten hg'G)
    convert hm using 1
    rw [toFM_comp, osize_lit hn, osize_lit hn, osize_unit, ← fmul_assoc, ← hg'I.2.1, fmul_assoc]

/-- **Literal states at a tested word lie in the decoded span of the columns** (Section 43): when `Π t` is a
literal state over physical literals and primitive states (as in `RowsLit.litState_mem_span`) and the decoding slot
`M_ℓ` satisfies `M_ℓ J Π = 1` (the pull back `Π`, `(η^*/‖η‖² ⊗ ι_β^*)`), then `t` lies in the span of
`S` when the columns pass the tests and every decoded column `M_ℓ A r_a`, `A` generated into the tested word,
lies in the span of `S`. -/
theorem colState_mem_span (hn : ∀ x, nL (φ x) = nLl x)
    (basePh : Word (Λl ⊕ κl) → Word (Λl ⊕ κl) → FM → Prop) (primL : Word (Λl ⊕ κl) → Set FM)
    (hsym : ∀ X Y t, basePh X Y t → basePh Y X
      (fadj (SymPlGH.Decision.Diagram.wsize nLl Y) (SymPlGH.Decision.Diagram.wsize nLl X) t))
    (hbox : ∀ X Y t, basePh X Y t →
      Boxed (SymPlGH.Decision.Diagram.wsize nLl Y) (SymPlGH.Decision.Diagram.wsize nLl X) t)
    (hboxP : ∀ W, ∀ p ∈ primL W, Boxed (SymPlGH.Decision.Diagram.wsize nLl W) 1 p)
    (hadj : ∀ W, ∀ p ∈ primL W, GenL nLl (LPh nLl basePh) (primsOn nLl primL) W .empty
      (fadj (SymPlGH.Decision.Diagram.wsize nLl W) 1 p))
    (hbase : ∀ X Y t, basePh X Y t → ∃ g : Gw (wmap φ X) ⟶ Gw (wmap φ Y), Generated d G g ∧
      Intw r (ws (wmap φ X)) (ws (wmap φ Y)) (Jw (wmap φ X)) (Jw (wmap φ Y)) g t)
    (join : ∀ a b, tensorEnc r (Gw (T a)) (Gw (T b)) 1 1 (rc a) (rc b) ∈
      ColSpan r R D G T rc (.tensor (T a) (T b)))
    (hempty : η ∈ ColSpan r R D G T rc .empty)
    (leaf : ∀ X, ∀ p ∈ primL X,
      fmul (r.osz (Gw (wmap φ X))) (ws (wmap φ X)) 1 (Jw (wmap φ X)) p ∈ ColSpan r R D G T rc (wmap φ X))
    {W₀ : Word (Λl ⊕ κl)} (Ml : FM) {n : ℕ} (Pm : FM)
    (hMl : fmul n (r.osz (Gw (wmap φ W₀))) n Ml
      (fmul (r.osz (Gw (wmap φ W₀))) (ws (wmap φ W₀)) n (Jw (wmap φ W₀)) Pm) = fid n)
    (S : Set FM)
    (hdec : ∀ a (A : Gw (T a) ⟶ Gw (wmap φ W₀)), Generated d G A →
      fmul n (r.osz (Gw (wmap φ W₀))) 1 Ml
        (fmul (r.osz (Gw (wmap φ W₀))) (r.osz (Gw (T a))) 1 (r.read A) (rc a)) ∈ Submodule.span ℂ S)
    {t : FM} (htb : Boxed n 1 t) (ht : LitGen nLl (BaseP basePh primL) .empty W₀ (fmul (ws (wmap φ W₀)) n 1 Pm t)) :
    t ∈ Submodule.span ℂ S := by
  obtain ⟨⟨F, hF, hFv⟩, -⟩ := genL_of_litGen basePh primL hsym hbox hboxP hadj ht
  have hs := genS_state_mem (prims := primsOn nLl primL) (wordClosed_LPh basePh) hF
  have hC : fmul (r.osz (Gw (wmap φ W₀))) (ws (wmap φ W₀)) 1 (Jw (wmap φ W₀)) (toFM F) ∈
      ColSpan r R D G T rc (wmap φ W₀) :=
    map_span_mem (fmulL (r.osz (Gw (wmap φ W₀))) (ws (wmap φ W₀)) 1 (Jw (wmap φ W₀)) ∘ₗ RowsLit.toFMLin _ _)
      (fun x hx => sweep_mem h hn hbase join hempty leaf hx) hs
  have e : t = fmul n (r.osz (Gw (wmap φ W₀))) 1 Ml
      (fmul (r.osz (Gw (wmap φ W₀))) (ws (wmap φ W₀)) 1 (Jw (wmap φ W₀)) (fmul (ws (wmap φ W₀)) n 1 Pm t)) := by
    rw [← fmul_assoc _ _ _ _ (Jw (wmap φ W₀)), ← fmul_assoc _ _ _ _ Ml, hMl, fmul_fid_left htb]
  rw [e, ← hFv]
  refine map_span_mem (fmulL n (r.osz (Gw (wmap φ W₀))) 1 Ml) (fun x hx => ?_) hC
  obtain ⟨a, A, hA, rfl⟩ := hx
  exact hdec a A hA

end Sweep

end SymPlGH.Decision.Compile.Bal.Cols
