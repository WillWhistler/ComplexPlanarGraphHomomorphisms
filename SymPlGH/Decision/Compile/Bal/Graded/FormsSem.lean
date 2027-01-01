module

public import SymPlGH.Decision.Compile.Bal.Graded.Forms
public import SymPlGH.Decision.Compile.Bal.Read

@[expose] public section

attribute [local simp] Function.swap

/-!
# The matrix forms read the maps they describe

Section 43. The token
expressions of `Forms` are evaluated by the stack machine of further identities (`mres`, with the flat
operations `fOps`). A token list *pushes* a matrix `e` (`Pushes`) when from every stack it leaves `e` on
top of that stack; then its value is `e` (`mres_of_pushes`), and pushing is preserved by the operations
(`Pushes.mul`, `Pushes.kron`, `Pushes.adj`, `Pushes.add`, `Pushes.neg`).

A typed form *reads* a map `f : X ⟶ Y` of a flat reading `r` (`Reads`) when its letter lists are those of
`X` and `Y` and its tokens push the reading of `f` with its sizes. Given the facts of the model on the
letter table (`ModelTab`: the sizes of the codes, the projection `fP` and the two unitors pushed by their
token forms, at the objects read by letters of the table, `GoodOb`), every constructor of `Forms` reads the
corresponding map: identities, associators,
composition, adjoints, tensor products, whiskerings, unitors and their inverses, and scalar multiples
(`Reads.tid`, `Reads.tcomp`, `Reads.tadj`, `Reads.ttens`, `Reads.twl`, `Reads.twr`, `Reads.tlam`,
`Reads.trho`, `Reads.tassoc`, `Reads.tsmul`). Consequently a further identity `teq f g` between two reading
forms gives equal readings, hence equal maps (`Reads.eq_of_extra`).
-/

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal

/-! ### Pushing a matrix -/

section Push

variable (mat : ℕ → FM) (rows cols : ℕ → ℕ)

/-- **A token list pushes a matrix** with its sizes, from every stack. -/
def Pushes (ts : List MTok) (e : ℕ × ℕ × FM) : Prop :=
  ∀ st, ts.foldl (mstep (fOps mat) rows cols) (some st) = some (e :: st)

variable {mat rows cols}

/-- If a token expression pushes to `e`, evaluating it with the matrix stack machine gives `e`. -/
theorem mres_of_pushes {ts : List MTok} {e : ℕ × ℕ × FM} (h : Pushes mat rows cols ts e) :
    mres (fOps mat) rows cols ts = some e := by
  unfold mres; rw [h []]

/-- A slot token pushes the matrix of the slot with its dimensions. -/
theorem Pushes.slot (k z : ℕ) : Pushes mat rows cols [(0, k, z)] (rows k, cols k, mat k) := fun _ => rfl

/-- An identity token pushes the `n × n` identity. -/
theorem Pushes.idm (n z : ℕ) : Pushes mat rows cols [(1, n, z)] (n, n, fid n) := fun _ => rfl

/-- Running the tokens of two pushing expressions in sequence pushes both results onto the stack. -/
theorem Pushes.app {a b : List MTok} {A B : ℕ × ℕ × FM} (ha : Pushes mat rows cols a A)
    (hb : Pushes mat rows cols b B) (st : List (ℕ × ℕ × FM)) :
    (a ++ b).foldl (mstep (fOps mat) rows cols) (some st) = some (B :: A :: st) := by
  rw [List.foldl_append, ha st, hb (A :: st)]

/-- If `a` and `b` push composable matrices, `a ++ b` followed by a product token pushes their
    product. -/
theorem Pushes.mul {a b : List MTok} {A B : ℕ × ℕ × FM} (ha : Pushes mat rows cols a A)
    (hb : Pushes mat rows cols b B) (h : A.2.1 = B.1) (z₁ z₂ : ℕ) :
    Pushes mat rows cols (a ++ b ++ [(2, z₁, z₂)]) (A.1, B.2.1, fmul A.1 A.2.1 B.2.1 A.2.2 B.2.2) := by
  intro st
  rw [List.foldl_append, ha.app hb st]
  simp [mstep, fOps, h]

/-- If `a` and `b` push matrices, `a ++ b` followed by a Kronecker token pushes their Kronecker
    product. -/
theorem Pushes.kron {a b : List MTok} {A B : ℕ × ℕ × FM} (ha : Pushes mat rows cols a A)
    (hb : Pushes mat rows cols b B) (z₁ z₂ : ℕ) :
    Pushes mat rows cols (a ++ b ++ [(3, z₁, z₂)])
      (A.1 * B.1, A.2.1 * B.2.1, fkron A.1 A.2.1 B.1 B.2.1 A.2.2 B.2.2) := by
  intro st
  rw [List.foldl_append, ha.app hb st]
  simp [mstep, fOps]

/-- If `a` pushes a matrix, `a` followed by an adjoint token pushes its conjugate transpose. -/
theorem Pushes.adj {a : List MTok} {A : ℕ × ℕ × FM} (ha : Pushes mat rows cols a A) (z₁ z₂ : ℕ) :
    Pushes mat rows cols (a ++ [(4, z₁, z₂)]) (A.2.1, A.1, fadj A.1 A.2.1 A.2.2) := by
  intro st
  rw [List.foldl_append, ha st]
  simp [mstep, fOps]

end Push

/-! ### Reading a map -/

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : SymPlGH.MonoidalDagger C} (r : FlatCat d) (mat : ℕ → FM) (rows cols : ℕ → ℕ)

/-- **A typed form reads a map**: its letter lists are those of the source and target, and its tokens push
the reading of the map with the sizes of the lists. -/
def Reads (t : TM) {X Y : C} (f : X ⟶ Y) : Prop :=
  t.1 = r.ol X ∧ t.2.1 = r.ol Y ∧
    Pushes mat rows cols t.2.2 (szL r.dim (r.ol Y), szL r.dim (r.ol X), r.read f)

/-- An object read as a nonempty list of codes at most `N` (the letters of a shape with `N` letters). -/
def GoodOb (N : ℕ) (X : C) : Prop := r.ol X ≠ [] ∧ ∀ c ∈ r.ol X, c ≤ N

/-- **The facts of the model on a letter table** for the objects read by letters of the table: the sizes of
the codes, and the token forms of the projections and of the two unitors push their readings. -/
structure ModelTab (V : LTab) (N : ℕ) : Prop where
  unit : r.u = 0
  dim : ∀ c ≤ N, V.dimC c = r.dim c
  proj : ∀ X : C, GoodOb r N X →
    Pushes mat rows cols (V.fPT (r.ol X)) (szL r.dim (r.ol X), szL r.dim (r.ol X), r.fP (r.ol X))
  lam : ∀ X : C, GoodOb r N X → Pushes mat rows cols (V.tlam (r.ol X)).2.2
    (szL r.dim (r.ol X), szL r.dim (r.ol (𝟙_ C ⊗ X)), r.read (λ_ X).hom)
  rho : ∀ X : C, GoodOb r N X → Pushes mat rows cols (V.trho (r.ol X)).2.2
    (szL r.dim (r.ol X), szL r.dim (r.ol (X ⊗ 𝟙_ C)), r.read (ρ_ X).hom)

variable {r mat rows cols} {V : LTab} {N : ℕ}

/-- The sizes of the codes of a letter table read by a model are those of the flat reading. -/
theorem ModelTab.szL_dimC (hV : ModelTab r mat rows cols V N) {l : List ℕ} (hl : ∀ c ∈ l, c ≤ N) :
    szL V.dimC l = szL r.dim l := by
  unfold szL
  congr 1
  exact List.map_congr_left fun c hc => hV.dim c (hl c hc)

/-- The tensor of two good objects is good. -/
theorem GoodOb.tensor {X Y : C} (hX : GoodOb r N X) (hY : GoodOb r N Y) : GoodOb r N (X ⊗ Y) := by
  refine ⟨by simp [r.ol_tensor, hX.1], fun c hc => ?_⟩
  rw [r.ol_tensor] at hc
  rcases List.mem_append.1 hc with h | h
  · exact hX.2 c h
  · exact hY.2 c h

/-- When the unit has code `0`, the unit object is good. -/
theorem GoodOb.unit (hu : r.u = 0) : GoodOb r N (𝟙_ C) := by
  refine ⟨by simp [r.ol_unit], fun c hc => ?_⟩
  rw [r.ol_unit, hu] at hc
  simp at hc; omega

/-- The composite form reads the composite of the maps read by the two forms. -/
theorem Reads.tcomp {f g : TM} {X Y Z : C} {φ : X ⟶ Y} {ψ : Y ⟶ Z} (hf : Reads r mat rows cols f φ)
    (hg : Reads r mat rows cols g ψ) : Reads r mat rows cols (Graded.tcomp f g) (φ ≫ ψ) := by
  refine ⟨hf.1, hg.2.1, ?_⟩
  have h := Pushes.mul hg.2.2 hf.2.2 rfl 0 0
  rw [r.read_comp]
  exact h

/-- The adjoint form reads the adjoint of the map read by the form. -/
theorem Reads.tadj {f : TM} {X Y : C} {φ : X ⟶ Y} (hf : Reads r mat rows cols f φ) :
    Reads r mat rows cols (Graded.tadj f) (d.adjoint φ) := by
  refine ⟨hf.2.1, hf.1, ?_⟩
  have h := Pushes.adj hf.2.2 0 0
  rw [r.read_adjoint]
  exact h

/-- The identity form of a good object reads its identity. -/
theorem Reads.tid (hV : ModelTab r mat rows cols V N) {X : C} (hX : GoodOb r N X) :
    Reads r mat rows cols (V.tid (r.ol X)) (𝟙 X) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [r.read_id]
  exact hV.proj X hX

/-- The tensor form reads the tensor of the maps read by the two forms. -/
theorem Reads.ttens (hV : ModelTab r mat rows cols V N) {f g : TM} {X Y X' Y' : C} {φ : X ⟶ Y} {ψ : X' ⟶ Y'}
    (hf : Reads r mat rows cols f φ) (hg : Reads r mat rows cols g ψ) (hY : GoodOb r N Y) (hY' : GoodOb r N Y') :
    Reads r mat rows cols (V.ttens f g) (φ ⊗ₘ ψ) := by
  refine ⟨by simp [LTab.ttens, hf.1, hg.1, r.ol_tensor], by simp [LTab.ttens, hf.2.1, hg.2.1, r.ol_tensor], ?_⟩
  have hk := Pushes.kron hf.2.2 hg.2.2 0 0
  have hp := hV.proj (Y ⊗ Y') (hY.tensor hY')
  rw [r.ol_tensor] at hp
  have h := Pushes.mul hp hk (by simp [szL_append]) 0 0
  simp only [LTab.ttens, hf.2.1, hg.2.1]
  rw [r.read_tensor, r.ol_tensor, r.ol_tensor]
  have e1 : szL r.dim (r.ol Y ++ r.ol Y') = szL r.dim (r.ol Y) * szL r.dim (r.ol Y') := szL_append _ _
  have e2 : szL r.dim (r.ol X ++ r.ol X') = szL r.dim (r.ol X) * szL r.dim (r.ol X') := szL_append _ _
  convert h using 3
  simp only [mL, kL, e1, e2]

/-- The left whiskering form reads the left whiskering of a read map by a good object. -/
theorem Reads.twl (hV : ModelTab r mat rows cols V N) {X : C} (hX : GoodOb r N X) {g : TM} {Y Z : C}
    {ψ : Y ⟶ Z} (hg : Reads r mat rows cols g ψ) (hZ : GoodOb r N Z) :
    Reads r mat rows cols (V.twl (r.ol X) g) (X ◁ ψ) := by
  rw [← MonoidalCategory.id_tensorHom]
  exact Reads.ttens hV (Reads.tid hV hX) hg hX hZ

/-- The right whiskering form reads the right whiskering of a read map by a good object. -/
theorem Reads.twr (hV : ModelTab r mat rows cols V N) {f : TM} {X Y : C} {φ : X ⟶ Y}
    (hf : Reads r mat rows cols f φ) (hY : GoodOb r N Y) {Z : C} (hZ : GoodOb r N Z) :
    Reads r mat rows cols (V.twr f (r.ol Z)) (φ ▷ Z) := by
  rw [← MonoidalCategory.tensorHom_id]
  exact Reads.ttens hV hf (Reads.tid hV hZ) hY hZ

/-- The associator form reads the associator of three good objects. -/
theorem Reads.tassoc (hV : ModelTab r mat rows cols V N) {X Y Z : C} (hX : GoodOb r N X) (hY : GoodOb r N Y)
    (hZ : GoodOb r N Z) : Reads r mat rows cols (V.tassoc (r.ol X) (r.ol Y) (r.ol Z)) (α_ X Y Z).hom := by
  have h := hV.proj ((X ⊗ Y) ⊗ Z) ((hX.tensor hY).tensor hZ)
  refine ⟨by simp [LTab.tassoc, r.ol_tensor], by simp [LTab.tassoc, r.ol_tensor], ?_⟩
  simp only [LTab.tassoc]
  rw [r.read_assoc]
  simp only [r.ol_tensor, List.append_assoc] at h ⊢
  exact h

/-- The left unitor form reads the left unitor of a good object. -/
theorem Reads.tlam (hV : ModelTab r mat rows cols V N) {X : C} (hX : GoodOb r N X) :
    Reads r mat rows cols (V.tlam (r.ol X)) (λ_ X).hom :=
  ⟨by simp [LTab.tlam, r.ol_tensor, r.ol_unit, hV.unit], rfl, hV.lam X hX⟩

/-- The right unitor form reads the right unitor of a good object. -/
theorem Reads.trho (hV : ModelTab r mat rows cols V N) {X : C} (hX : GoodOb r N X) :
    Reads r mat rows cols (V.trho (r.ol X)) (ρ_ X).hom :=
  ⟨by simp [LTab.trho, r.ol_tensor, r.ol_unit, hV.unit], rfl, hV.rho X hX⟩

/-- A listed map reads the map whose reading is the listed matrix. -/
theorem Reads.tslot {X Y : C} {φ : X ⟶ Y} {k : ℕ} (hr : rows k = szL r.dim (r.ol Y))
    (hc : cols k = szL r.dim (r.ol X)) (hm : mat k = r.read φ) :
    Reads r mat rows cols (LTab.tslot (r.ol X) (r.ol Y) k) φ := by
  refine ⟨rfl, rfl, ?_⟩
  have h := Pushes.slot (mat := mat) (rows := rows) (cols := cols) k 0
  rw [hr, hc, hm] at h
  exact h

/-- A scalar slot (a `1 × 1` matrix with entry `c`) times a reading form reads `c • φ`. -/
theorem Reads.tsmul {f : TM} {X Y : C} {φ : X ⟶ Y} {k : ℕ} {c : ℂ} (hr : rows k = 1) (hc : cols k = 1)
    (hm : mat k = fun i j => if i = 0 ∧ j = 0 then c else 0) (hf : Reads r mat rows cols f φ) :
    Reads r mat rows cols (Graded.tsmul k f) (c • φ) := by
  refine ⟨hf.1, hf.2.1, ?_⟩
  have h := Pushes.kron (Pushes.slot (mat := mat) (rows := rows) (cols := cols) k 0) hf.2.2 0 0
  rw [hr, hc, hm, one_mul, one_mul] at h
  have e : fkron 1 1 (szL r.dim (r.ol Y)) (szL r.dim (r.ol X)) (fun i j => if i = 0 ∧ j = 0 then c else 0)
      (r.read φ) = r.read (c • φ) := by
    rw [LinearMap.map_smul]
    funext i j
    have hb := r.boxed φ
    simp only [fkron, one_mul, Pi.smul_apply, smul_eq_mul]
    split_ifs with h1 h2
    · rw [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h1.2]
    · exact absurd ⟨Nat.div_eq_of_lt h1.1, Nat.div_eq_of_lt h1.2⟩ h2
    · rw [hb i j h1, mul_zero]
  simp only [Graded.tsmul]
  rw [← e]
  exact h

/-- **A further identity between two reading forms gives equal maps.** -/
theorem Reads.eq_of_extra {f g : TM} {X Y : C} {φ ψ : X ⟶ Y} (hf : Reads r mat rows cols f φ)
    (hg : Reads r mat rows cols g ψ)
    (he : ∃ (a b : ℕ) (F G : FM), mres (fOps mat) rows cols (teq f g).1 = some (a, b, F) ∧
      mres (fOps mat) rows cols (teq f g).2 = some (a, b, G) ∧ fbox a b F = fbox a b G) :
    φ = ψ := by
  obtain ⟨a, b, F, G, h1, h2, h3⟩ := he
  rw [teq, mres_of_pushes hf.2.2] at h1
  rw [teq, mres_of_pushes hg.2.2] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := h1
  obtain ⟨-, -, rfl⟩ := h2
  apply r.read_injective
  have b1 := r.boxed φ
  have b2 := r.boxed ψ
  rw [fbox_of_boxed b1, fbox_of_boxed b2] at h3
  exact h3

end SymPlGH.Decision.Compile.Bal.Graded
