module

public import SymPlGH.Paper.Section31SeveralArgumentsCompile
public import SymPlGH.Hardness.Ordinary.MomentAtomAccess
public import SymPlGH.Hardness.Sorted.PaletteScale
public import SymPlGH.Hardness.Ordinary.AccessNeutral
public import PlanarHom.FixedPowerMachines
public import PlanarHom.FixedFieldArithmeticMachines
public import PlanarHom.BooleanFieldCollisionMachines

/-!
# Atom access from neutral gadgets on a part (Section 31.6)

The setting of the component test with several arguments: an insertable list
of binary labels on the colours, vanishing between the parts of a partition of
the colours that comes from a partition of the indices, and a bijection of the
indices of one part with the cube, each index being the index of `t` colours
(`PartSetting`). A function of several bit vectors is *read on the part* by a
plane gadget over the list when, read on the colours of the part, it is a
nonzero multiple of the value of the gadget on the part (`PartSetting.Reads`).

If every member of a signature set closed under conjugate mirror images is
read on the part by a gadget, then the plane Holant problems of the atoms,
their mirrors, the ternary equality and the zero binary, with the identity on
the right, reduce to the host (`atomAccess_of_part`). An input is drawn on the
colours of the part: each atom by its gadget, the equality by the equality
star and the identity by an edge of the identity, which Lemma 18.1 adds to
the list (`binaryPaletteAccessOn_extTables`); the drawn graph is evaluated on
the part by Lemma 31.6 (`binaryPaletteAccessU_block`). Its value is `t` to
the number of the variables of the input times the value on the bit vectors
(`holant_colours_eq`); the number of the variables, and of the rows of the zero
binary, are read in polynomial time from the classes of the identity edges of
two further drawings (`allOnes_value`).
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.SeveralArguments

open PlanarCounting.Statement SymPlGH.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.HolantNetwork SymPlGH.Hardness.Sorted.ShoreRewrite SymPlGH.Hardness.Ordinary
open SymPlGH.MixedRootedClass
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles SymPlGH.Hardness.Ordinary.Moments
open scoped Classical BigOperators Matrix ComplexConjugate

local notation "Cube" => PlanarHom.Boolean.Cube

/-! ### The setting -/

/-- **A part of an insertable list.** A list `M` of binary labels on the
colours `C` with access to the host for all its plane graphs (an insertable
list), vanishing between different parts of the partition `part ∘ idx` of the
colours, where `idx` gives the index of a colour and `part` the part of an
index; and a bijection of the indices of the part `β` with the cube, each of
these indices being the index of `t` colours. -/
structure PartSetting {h : ℕ} (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation)
    (e : ℕ) where
  C : Type
  [fin : Fintype C]
  b : ℕ
  M : Fin b → Matrix C C F.K
  I : Type
  P : Type
  idx : C → I
  part : I → P
  β : P
  insertable : BinaryPaletteAccessOn (AllPlane b) host F M
  vanish : ∀ l x y, part (idx x) ≠ part (idx y) → M l x y = 0
  cubeOf : {i : I // part i = β} ≃ Cube e
  t : ℕ
  t_pos : 0 < t
  twins : ∀ i : {i : I // part i = β}, Nat.card {x : C // idx x = i.val} = t

attribute [instance] PartSetting.fin

namespace PartSetting

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}
variable (S : PartSetting host F e)

/-- The part of a colour. -/
def blk (x : S.C) : S.P := S.part (S.idx x)

/-- The colours of the part. -/
abbrev Col := {x : S.C // S.blk x = S.β}

/-- The bit vector of a colour of the part. -/
def κ (x : S.Col) : Cube e := S.cubeOf ⟨S.idx x.1, x.2⟩

/-- The list on the colours of the part. -/
def Mp : Fin S.b → Matrix S.Col S.Col F.K := supportComponentTables S.M S.blk S.β

/-- The list with the identity, on the colours of the part. -/
def L : Fin (S.b + 1) → Matrix S.Col S.Col F.K := supportComponentTables (extTables S.M) S.blk S.β

theorem L_castSucc (l : Fin S.b) : S.L l.castSucc = S.Mp l := by
  ext x y
  simp [L, Mp, supportComponentTables, extTables]

theorem L_diag (x : S.Col) : S.L (Fin.last S.b) x x = 1 := by
  simp [L, supportComponentTables, extTables]

theorem L_off (x y : S.Col) (hxy : x ≠ y) : S.L (Fin.last S.b) x y = 0 := by
  have : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  simp [L, supportComponentTables, extTables, Matrix.one_apply_ne this]

/-- Each bit vector is the bit vector of `t` colours of the part. -/
theorem fibre_κ (z : Cube e) : Nat.card {x : S.Col // S.κ x = z} = S.t := by
  rw [← S.twins (S.cubeOf.symm z)]
  apply Nat.card_congr
  refine
    { toFun := fun x => ⟨x.1.1, ?_⟩
      invFun := fun y => ⟨⟨y.1, ?_⟩, ?_⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  · have hx := x.2
    unfold κ at hx
    exact congrArg Subtype.val ((S.cubeOf.eq_symm_apply).mpr hx)
  · show S.part (S.idx y.1) = S.β
    rw [y.2]
    exact (S.cubeOf.symm z).2
  · unfold κ
    exact (S.cubeOf.eq_symm_apply).mp (Subtype.ext y.2)

/-- **The list with the identity has access on the part** (Lemmas 18.1 and
31.6). -/
theorem accessL : BinaryPaletteAccessOn (AllPlane (S.b + 1)) host F S.L := by
  have a1 := binaryPaletteAccessOn_extTables host F S.M S.insertable
  have a2 : BinaryPaletteAccessU host F (extTables S.M) (fun _ => 0) :=
    binaryPaletteAccessOn_mono _ _ (fun g hg => hg.1) host F _ a1
  have vanish : ∀ l x y, S.blk x ≠ S.blk y → extTables S.M l x y = 0 := by
    intro l x y hxy
    unfold extTables
    split_ifs
    · exact S.vanish _ x y hxy
    · exact Matrix.one_apply_ne fun h => hxy (congrArg S.blk h)
  have a3 := binaryPaletteAccessU_block host F (extTables S.M) (fun _ => 0) a2 S.blk vanish
    (Fin.last S.b) (fun x y => by simp [extTables, Matrix.one_apply]) rfl S.β
  refine binaryPaletteAccessOn_mono _ _ (fun g hg => ⟨hg, fun v => ?_⟩) host F _ a3
  simp [undirectedTally, PlanarHom.Complexity.MixedCode.encodedEdgeCharge]

/-- **A function of several bit vectors read on the part by a gadget**: read on
the colours of the part, it is a nonzero multiple of the value on the part of a
plane gadget over the list. -/
def Reads {n : ℕ} (f : Cycles.Tensor e) (G : RawDrawing S.b n) : Prop :=
  ∃ c : F.K, c ≠ 0 ∧ ∀ x : Fin n → S.Col,
    f (List.ofFn fun j => S.κ (x j)) = F.complexEmbedding (c * G.value S.Mp x)

end PartSetting

/-- A gadget over the list, drawn over the list with the identity. -/
def _root_.SymPlGH.RawDrawing.liftKinds {b n : ℕ} (G : RawDrawing b n) : RawDrawing (b + 1) n :=
  { G with kind := fun ε => Fin.castSucc (G.kind ε) }

theorem PartSetting.value_liftKinds {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h}
    {F : ExactFieldPresentation} (S : PartSetting host F e) {n : ℕ} (G : RawDrawing S.b n)
    (x : Fin n → S.Col) : G.liftKinds.value S.L x = G.value S.Mp x := by
  unfold RawDrawing.value RawDrawing.liftKinds
  simp only [S.L_castSucc]

/-! ### Rows of palettes built by `List.ofFn` -/

theorem table_congr {K : Type} {n E : ℕ} (a : Fin E → Fin n) (ports : List (Fin E))
    (σ : SymPlGH.Statement.Signature K n) (A : ℕ) (Tt : (Fin A → Fin n) → K)
    (hσ : σ = ⟨A, Tt⟩) (h1 : ports.length = σ.arity) (h2 : ports.length = A) :
    (σ.table fun i => a (ports.get ⟨i.val, by rw [h1]; exact i.isLt⟩)) =
      Tt (fun j => a (ports.get ⟨j.val, by rw [h2]; exact j.isLt⟩)) := by
  subst hσ
  rfl

theorem rowValue_ofFn {K : Type} [Zero K] {n m E : ℕ} (ar : Fin m → ℕ)
    (T : (i : Fin m) → (Fin (ar i) → Fin n) → K) (a : Fin E → Fin n) (row : Row E)
    (h : row.label < m) (hp : row.ports.length = ar ⟨row.label, h⟩) :
    rowValue (List.ofFn fun i => (⟨ar i, T i⟩ : SymPlGH.Statement.Signature K n)) a row =
      T ⟨row.label, h⟩ (fun j => a (row.ports.get ⟨j.val, by rw [hp]; exact j.isLt⟩)) := by
  unfold rowValue
  have hl : row.label < (List.ofFn fun i => (⟨ar i, T i⟩ : SymPlGH.Statement.Signature K n)).length := by
    simpa using h
  have hσ : (List.ofFn fun i => (⟨ar i, T i⟩ : SymPlGH.Statement.Signature K n)).get ⟨row.label, hl⟩ =
      ⟨ar ⟨row.label, h⟩, T ⟨row.label, h⟩⟩ := by
    rw [List.get_ofFn]
    rfl
  have h1 : row.ports.length =
      ((List.ofFn fun i => (⟨ar i, T i⟩ : SymPlGH.Statement.Signature K n)).get ⟨row.label, hl⟩).arity := by
    rw [hσ]
    exact hp
  rw [dite_pos' hl]
  dsimp only
  rw [dite_pos' h1]
  exact table_congr a row.ports _ _ _ hσ h1 hp

/-- The product of a function taking one value on the members of a sublist and
one elsewhere. -/
theorem prod_map_ite_one {α K : Type} [CommMonoid K] (l : List α) (p : α → Prop) (c : K) :
    (l.map fun x => if p x then c else 1).prod = c ^ (l.filter fun x => p x).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, List.filter_cons]
    by_cases hx : p x
    · simp [hx, pow_succ, mul_comm]
    · simp [hx]

/-! ### Signatures recognised from their tensors -/

theorem isEqSig_of_eq3 {K : Type} [Field K] {d e : ℕ} (emb : K →+* ℂ) (cube : Fin d ≃ Cube e)
    (σ : SymPlGH.Statement.Signature K d) (h3 : σ.arity = 3)
    (hσ : ∀ l : List (Cube e), l.length = σ.arity → eq3 l = signatureTensor emb cube σ l) :
    IsEqSig σ := by
  obtain ⟨n, table⟩ := σ
  dsimp only at h3
  subst h3
  intro x
  have hx := hσ (List.ofFn fun j => cube (x j)) (by simp)
  unfold signatureTensor at hx
  rw [dite_pos' (by simp)] at hx
  have arg : (fun i : Fin 3 => cube.symm ((List.ofFn fun j => cube (x j)).get
      ⟨i.val, by simp⟩)) = x := by
    funext i
    fin_cases i <;> simp
  simp only [arg] at hx
  apply emb.injective
  rw [← hx]
  simp only [eq3, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ,
    EmbeddingLike.apply_eq_iff_eq]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  by_cases hc : ∀ i j : Fin 3, x i = x j
  · rw [ite_pos' ⟨hc 0 1, hc 1 2⟩, ite_pos' (by exact hc), map_one]
  · have hn : ¬ (x 0 = x 1 ∧ x 1 = x 2) := by
      rintro ⟨h01, h12⟩
      apply hc
      intro i j
      fin_cases i <;> fin_cases j <;> simp_all
    rw [ite_neg' hn, ite_neg' (by exact hc), map_zero]

theorem zero_of_zero {K : Type} [Field K] {d e : ℕ} (emb : K →+* ℂ) (cube : Fin d ≃ Cube e)
    (σ : SymPlGH.Statement.Signature K d)
    (hσ : ∀ l : List (Cube e), l.length = σ.arity →
      (fun _ : List (Cube e) => (0 : ℂ)) l = signatureTensor emb cube σ l) (x : Fin σ.arity → Fin d) :
    σ.table x = 0 := by
  have hx := hσ (List.ofFn fun j => cube (x j)) (by simp)
  unfold signatureTensor at hx
  rw [dite_pos' (by simp)] at hx
  have arg : (fun i : Fin σ.arity => cube.symm ((List.ofFn fun j => cube (x j)).get
      ⟨i.val, by simp⟩)) = x := by
    funext i
    simp
  simp only [arg] at hx
  exact (map_eq_zero emb).mp hx.symm

theorem isEqSig_binary {K : Type} [Field K] {d : ℕ} (σ : SymPlGH.Statement.Signature K d)
    (h2 : σ.arity = 2)
    (read : ∀ x, σ.table x = if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0) : IsEqSig σ := by
  obtain ⟨n, table⟩ := σ
  dsimp only at h2
  subst h2
  intro x
  rw [read]
  by_cases hc : ∀ i j : Fin 2, x i = x j
  · rw [ite_pos' (hc _ _), ite_pos' (by exact hc)]
  · rw [ite_neg', ite_neg' (by exact hc)]
    intro h01
    apply hc
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all

end SymPlGH.Paper.SeveralArguments
